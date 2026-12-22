module

public import PaperLib.Probability.Queueing.HypoexponentialRate
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Minpoly

import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Eigenspace.Matrix
import Mathlib.LinearAlgebra.Eigenspace.Minpoly
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable

/-!
# Minimal-Polynomial Spanning and Asymptotic Root Limits of Matrix Powers

Finite-dimensional Krylov spanning bounds from the minimal polynomial and pointwise $t$-th root
convergence of Euclidean matrix-vector power norms $\|(M^t) x\|_2^{1/t}$ for real square matrices
under standard Lean axioms, following R. A. Horn and C. R. Johnson, *Matrix Analysis*, 2nd ed.,
Cambridge University Press, 2013 (Chapter 3 and Theorem 5.6.9):

1. **Minimal-polynomial degree and power span**: Cayley–Hamilton degree bound
   $\deg(\mu_W) \le |V|$, positive degree $1 \le \deg(\mu_W)$ on nonempty index types, and linear
   spanning of every power $W^t$ by $\{W^s : 0 \le s < \deg(\mu_W)\}$.
2. **Pointwise Euclidean root limit**: for every finite real square matrix $M \in \mathbb{R}^{V
   \times V}$ and every initial vector $x \in \mathbb{R}^V$, the sequence $\|(M^t) x\|_2^{1/t}$
   converges as $t \to \infty$ to a limit $L \in [0, \rho(M)]$ (the maximum modulus among nonzero
   complex eigenvalues whose generalized-eigenspace projection of $x$ is nonzero, or $0$ when the
   projection lies wholly in the nilpotent generalized kernel).
3. **Two-dimensional Jordan and nilpotent benchmarks**: explicit convergence to $2$ on the
   non-diagonalizable $2 \times 2$ Jordan block $\bigl(\begin{smallmatrix} 2 & 1 \\ 0 & 2
   \end{smallmatrix}\bigr)$ at $(0, 1)^\top$, and convergence to $0$ on the strictly
   upper-triangular nilpotent matrix $\bigl(\begin{smallmatrix} 0 & 1 \\ 0 & 0
   \end{smallmatrix}\bigr)$.

## Main declarations

* `Matrix.natDegree_minpoly_le_card`: `(minpoly ℝ W).natDegree ≤ Fintype.card V`.
* `Matrix.one_le_natDegree_minpoly`: `1 ≤ (minpoly ℝ W).natDegree` when `[Nonempty V]`.
* `Matrix.pow_mem_span_range_natDegree_minpoly`: `W ^ t` belongs to the `ℝ`-span of
  `{W ^ s | s < (minpoly ℝ W).natDegree}`.
* `Matrix.exists_tendsto_norm_pow_mulVec_rpow`: existence of `L ∈ [0, M.realSpectralRadius]`
  such that `‖WithLp.toLp 2 ((M ^ t) *ᵥ x)‖ ^ (1 / (t : ℝ)) → L` as `t → ∞`.
* `Matrix.tendsto_norm_pow_mulVec_rpow_jordanTwo`: concrete $2 \times 2$ Jordan-block benchmark
  converging to `2`.
* `Matrix.tendsto_norm_pow_mulVec_rpow_nilpotentTwo`: concrete $2 \times 2$ nilpotent benchmark
  converging to `0`.

## References

* Mohammad Fereydounian, Aryan Mokhtari, Ramtin Pedarsani, Hamed Hassani, *Provably Private
  Distributed Averaging Consensus: An Information-Theoretic Approach*, arXiv:2202.09398 (2022)
  (source licensed under CC BY 4.0).
-/

public section

namespace Matrix

/-! ### 1. Minimal-Polynomial Degree Bounds and Matrix Power Span -/

section MinpolySpan

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- By the Cayley–Hamilton divisibility `minpoly ℝ W ∣ W.charpoly`, the degree of the minimal
polynomial of a finite real square matrix `W` is at most `Fintype.card V`. -/
theorem natDegree_minpoly_le_card (W : Matrix V V ℝ) :
    (minpoly ℝ W).natDegree ≤ Fintype.card V :=
  (Polynomial.natDegree_le_of_dvd (minpoly_dvd_charpoly W)
    (charpoly_monic W).ne_zero).trans_eq (charpoly_natDegree_eq_dim W)

/-- On a nonempty finite index type `V`, the minimal polynomial of `W : Matrix V V ℝ` has degree
at least `1`. -/
theorem one_le_natDegree_minpoly [Nonempty V] (W : Matrix V V ℝ) :
    1 ≤ (minpoly ℝ W).natDegree :=
  minpoly.natDegree_pos (Matrix.isIntegral W)

/-- Every power `W ^ t` of `W : Matrix V V ℝ` lies in the `ℝ`-linear span of
`{W ^ s | s < (minpoly ℝ W).natDegree}`. -/
theorem pow_mem_span_range_natDegree_minpoly (W : Matrix V V ℝ) (t : ℕ) :
    W ^ t ∈ Submodule.span ℝ
      ((fun s : ℕ ↦ W ^ s) '' ↑(Finset.range (minpoly ℝ W).natDegree)) := by
  let μ := minpoly ℝ W
  let r := (Polynomial.X ^ t) %ₘ μ
  have hpow_eq : W ^ t = Polynomial.aeval W r := by
    have hae :=
      congrArg (Polynomial.aeval W) (Polynomial.modByMonic_add_div (Polynomial.X ^ t) μ).symm
    rwa [map_pow, Polynomial.aeval_X, map_add, map_mul, minpoly.aeval ℝ W, zero_mul, add_zero]
      at hae
  rw [hpow_eq]
  rcases eq_or_ne r 0 with hr0 | hr0
  · rw [hr0, map_zero]
    exact Submodule.zero_mem _
  · rw [r.as_sum_range_C_mul_X_pow' (Polynomial.natDegree_lt_natDegree hr0
      (Polynomial.degree_modByMonic_lt _ (minpoly.monic (Matrix.isIntegral W)))), map_sum]
    refine Submodule.sum_mem _ fun s hs ↦ ?_
    rw [map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X, Algebra.algebraMap_eq_smul_one,
      smul_mul_assoc, one_mul]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨s, hs, rfl⟩)

end MinpolySpan

/-! ### 2. Pointwise Asymptotic Root Limits of Matrix Powers -/

section AsymptoticRootLimit

open Filter Topology
open scoped NNReal ENNReal Matrix.Norms.Operator

private lemma exists_pos_mul_norm_le_linearComb {V S : Type*} [Fintype V] [Fintype S]
    (w : S → V → ℂ) (hli : LinearIndependent ℂ w) :
    ∃ c : ℝ, 0 < c ∧ ∀ (α : S → ℂ), c * ‖α‖ ≤ ‖WithLp.toLp 2 (∑ s : S, α s • w s)‖ := by
  let L : (S → ℂ) →ₗ[ℂ] EuclideanSpace ℂ V :=
    { toFun := fun α ↦ WithLp.toLp 2 (∑ s : S, α s • w s)
      map_add' := fun α β ↦ by ext i; simp [Pi.add_apply, add_smul, Finset.sum_add_distrib]
      map_smul' := fun r α ↦ by ext i; simp [Pi.smul_apply, smul_smul, Finset.smul_sum] }
  have hker : LinearMap.ker L = ⊥ := LinearMap.ker_eq_bot'.mpr fun α hα ↦
    funext (Fintype.linearIndependent_iff.mp hli α (by simpa [L] using congrArg WithLp.ofLp hα))
  obtain ⟨K, hK_pos, hK_anti⟩ := L.exists_antilipschitzWith hker
  have hK_nn : (0 : ℝ) < (K : ℝ) := NNReal.coe_pos.mpr hK_pos
  refine ⟨(K : ℝ)⁻¹, inv_pos.mpr hK_nn, fun α ↦ ?_⟩
  have hbound := ZeroHomClass.bound_of_antilipschitz L hK_anti α
  calc (K : ℝ)⁻¹ * ‖α‖ ≤ (K : ℝ)⁻¹ * ((K : ℝ) * ‖L α‖) := by gcongr
    _ = ‖L α‖ := inv_mul_cancel_left₀ hK_nn.ne' _

private lemma norm_toLp_ofReal (V : Type*) [Fintype V] (y : V → ℝ) :
    ‖WithLp.toLp 2 (fun i : V ↦ (y i : ℂ))‖ = ‖WithLp.toLp 2 y‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
  exact Finset.sum_congr rfl fun i _ ↦ by simp [Complex.norm_real]

private lemma norm_toLp_finset_sum_le {V α : Type*} [Fintype V]
    (s : Finset α) (g : α → V → ℂ) :
    ‖WithLp.toLp 2 (∑ a ∈ s, g a)‖ ≤ ∑ a ∈ s, ‖WithLp.toLp 2 (g a)‖ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    refine (norm_add_le (WithLp.toLp 2 (g a)) (WithLp.toLp 2 (∑ b ∈ s, g b))).trans ?_
    gcongr

private lemma tendsto_const_rpow_one_div {c : ℝ} (hc : 0 < c) :
    Tendsto (fun t : ℕ ↦ c ^ (1 / (t : ℝ))) atTop (nhds 1) := by
  have hcomp := (Real.continuousAt_const_rpow hc.ne').tendsto.comp
    (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop (a := (1 : ℝ)))
  rw [Real.rpow_zero] at hcomp
  exact hcomp.congr fun _ ↦ rfl

private lemma tendsto_const_mul_pow_mul_pow_rpow {c L : ℝ} (hc : 0 < c) (hL : 0 < L) (k : ℕ) :
    Tendsto (fun t : ℕ ↦ (c * (t : ℝ) ^ k * L ^ t) ^ (1 / (t : ℝ))) atTop (nhds L) := by
  have htn : Tendsto (fun t : ℕ ↦ (t : ℝ) ^ (1 / (t : ℝ))) atTop (nhds 1) :=
    tendsto_rpow_div.comp tendsto_natCast_atTop_atTop
  have hmul := ((tendsto_const_rpow_one_div hc).mul (htn.pow k)).mul_const L
  simp only [one_pow, one_mul] at hmul
  refine hmul.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with t ht
  have ht_pos : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr ht
  have hk_rpow : ((t : ℝ) ^ k) ^ (1 / (t : ℝ)) = ((t : ℝ) ^ (1 / (t : ℝ))) ^ k := by
    rw [← Real.rpow_natCast ((t : ℝ) ^ (1 / (t : ℝ))) k, ← Real.rpow_natCast (t : ℝ) k,
      ← Real.rpow_mul ht_pos.le, ← Real.rpow_mul ht_pos.le, mul_comm]
  have hL_rpow : (L ^ t) ^ (1 / (t : ℝ)) = L := by
    rw [← Real.rpow_natCast L t, ← Real.rpow_mul hL.le, mul_one_div_cancel ht_pos.ne',
      Real.rpow_one]
  rw [Real.mul_rpow (by positivity) (pow_nonneg hL.le t),
    Real.mul_rpow hc.le (pow_nonneg ht_pos.le k), hk_rpow, hL_rpow]

private lemma end_pow_apply_binom {V : Type*} (f : Module.End ℂ (V → ℂ))
    (μ : ℂ) (x : V → ℂ) {d : ℕ} (hd : ∀ l : ℕ, d < l → ((f - μ • 1) ^ l) x = 0)
    {t : ℕ} (hdt : d ≤ t) :
    (f ^ t) x = ∑ j ∈ Finset.range (d + 1),
      ((t.choose j : ℂ) * μ ^ (t - j)) • (((f - μ • 1) ^ j) x) := by
  let N := f - μ • (1 : Module.End ℂ (V → ℂ))
  have hsplit : f = N + algebraMap ℂ (Module.End ℂ (V → ℂ)) μ := by
    ext v i; simp [N, Module.algebraMap_end_apply]
  have hcomm : Commute N (algebraMap ℂ (Module.End ℂ (V → ℂ)) μ) :=
    Algebra.commute_algebraMap_right μ N
  have heval := congrArg (fun g : Module.End ℂ (V → ℂ) ↦ g x) (hsplit ▸ hcomm.add_pow' t)
  rw [LinearMap.coe_sum, Finset.sum_apply, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun j p ↦ (t.choose j • (N ^ j * (algebraMap ℂ (Module.End ℂ (V → ℂ)) μ) ^ p)) x)] at heval
  rw [heval]
  have htrunc : ∑ j ∈ Finset.range (t + 1),
      (t.choose j • (N ^ j * (algebraMap ℂ (Module.End ℂ (V → ℂ)) μ) ^ (t - j))) x =
      ∑ j ∈ Finset.range (d + 1),
        (t.choose j • (N ^ j * (algebraMap ℂ (Module.End ℂ (V → ℂ)) μ) ^ (t - j))) x := by
    refine (Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hdt)) ?_).symm
    intro j hj hj_not
    rw [Finset.mem_range] at hj hj_not
    have hcomm_j := (hcomm.pow_left j).pow_right (t - j)
    rw [LinearMap.smul_apply, hcomm_j.eq, mul_apply_eq_comp, hd j (by omega), map_zero, smul_zero]
  rw [htrunc]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [LinearMap.smul_apply, ← map_pow, mul_apply_eq_comp,
    Module.algebraMap_end_apply, map_smul, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul]

private lemma norm_toLp_choose_pow_smul {V : Type*} [Fintype V] (t j : ℕ) (μ : ℂ) (v : V → ℂ) :
    ‖WithLp.toLp 2 (((t.choose j : ℂ) * μ ^ (t - j)) • v)‖ =
      (t.choose j : ℝ) * ‖μ‖ ^ (t - j) * ‖WithLp.toLp 2 v‖ := by
  have hs : WithLp.toLp 2 (((t.choose j : ℂ) * μ ^ (t - j)) • v) =
    ((t.choose j : ℂ) * μ ^ (t - j)) • WithLp.toLp 2 v := rfl
  rw [hs, norm_smul, Complex.norm_mul, Complex.norm_natCast, Complex.norm_pow]

private lemma tendsto_term_div_of_deg_lt {V : Type*} [Fintype V] {μ : ℂ} {L : ℝ}
    (hL : 0 < L) (hμL : ‖μ‖ = L) {d j : ℕ} (hj : j < d) (v : V → ℂ) :
    Tendsto (fun t : ℕ ↦
      ‖WithLp.toLp 2 (((t.choose j : ℂ) * μ ^ (t - j)) • v)‖ / ((t : ℝ) ^ d * L ^ t))
      atTop (nhds 0) := by
  let C₀ := (L ^ j)⁻¹ * ‖WithLp.toLp 2 v‖
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop (a := C₀))
    (Filter.Eventually.of_forall fun _ ↦ by positivity) ?_
  filter_upwards [eventually_ge_atTop (max d 1)] with t ht
  have ht1 : 1 ≤ t := (le_max_right d 1).trans ht
  have ht_pos : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr ht1
  have hchoose : (t.choose j : ℝ) / (t : ℝ) ^ d ≤ 1 / (t : ℝ) := by
    have hc : (t.choose j : ℝ) ≤ (t : ℝ) ^ j := by exact_mod_cast Nat.choose_le_pow t j
    refine (div_le_div_of_nonneg_right hc (pow_nonneg ht_pos.le d)).trans ?_
    rw [div_le_div_iff₀ (pow_pos ht_pos d) ht_pos, one_mul, ← pow_succ]
    exact pow_le_pow_right₀ (by exact_mod_cast ht1) hj
  have hpowL : ‖μ‖ ^ (t - j) / L ^ t = (L ^ j)⁻¹ := by
    have hsplit : L ^ t = L ^ (t - j) * L ^ j := by
      rw [← pow_add, Nat.sub_add_cancel (hj.le.trans ((le_max_left d 1).trans ht))]
    rw [hμL, hsplit]
    field_simp [pow_ne_zero (t - j) hL.ne', pow_ne_zero j hL.ne']
  calc ‖WithLp.toLp 2 (((t.choose j : ℂ) * μ ^ (t - j)) • v)‖ / ((t : ℝ) ^ d * L ^ t)
      = ((t.choose j : ℝ) / (t : ℝ) ^ d) * (‖μ‖ ^ (t - j) / L ^ t) * ‖WithLp.toLp 2 v‖ := by
          rw [norm_toLp_choose_pow_smul]; ring
    _ ≤ (1 / (t : ℝ)) * (L ^ j)⁻¹ * ‖WithLp.toLp 2 v‖ := by rw [hpowL]; gcongr
    _ = C₀ / (t : ℝ) := by simp only [C₀]; ring

private lemma tendsto_term_div_of_norm_lt {V : Type*} [Fintype V] {μ : ℂ} {L : ℝ}
    (hL : 0 < L) (hμ0 : μ ≠ 0) (hμL : ‖μ‖ < L) (d j : ℕ) (v : V → ℂ) :
    Tendsto (fun t : ℕ ↦
      ‖WithLp.toLp 2 (((t.choose j : ℂ) * μ ^ (t - j)) • v)‖ / ((t : ℝ) ^ d * L ^ t))
      atTop (nhds 0) := by
  have hμ_pos : 0 < ‖μ‖ := norm_pos_iff.mpr hμ0
  let C₀ := (‖μ‖ ^ j)⁻¹ * ‖WithLp.toLp 2 v‖
  have hlim : Tendsto (fun t : ℕ ↦ C₀ * ((t : ℝ) ^ j * (‖μ‖ / L) ^ t)) atTop (nhds 0) := by
    simpa using (tendsto_pow_const_mul_const_pow_of_lt_one j
      (div_nonneg (norm_nonneg μ) hL.le) ((div_lt_one hL).mpr hμL)).const_mul C₀
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Filter.Eventually.of_forall fun _ ↦ by positivity) ?_
  filter_upwards [eventually_ge_atTop (max j 1)] with t ht
  have ht1 : 1 ≤ t := (le_max_right j 1).trans ht
  have htj : j ≤ t := (le_max_left j 1).trans ht
  have hchoose : (t.choose j : ℝ) ≤ (t : ℝ) ^ j := by exact_mod_cast Nat.choose_le_pow t j
  have hpow_ge1 : (1 : ℝ) ≤ (t : ℝ) ^ d := one_le_pow₀ (by exact_mod_cast ht1)
  have hpowμ : ‖μ‖ ^ (t - j) / L ^ t = (‖μ‖ ^ j)⁻¹ * (‖μ‖ / L) ^ t := by
    have hsplit : ‖μ‖ ^ t = ‖μ‖ ^ (t - j) * ‖μ‖ ^ j := by rw [← pow_add, Nat.sub_add_cancel htj]
    rw [div_pow, hsplit]
    field_simp [pow_ne_zero j hμ_pos.ne', pow_ne_zero t hL.ne']
  calc ‖WithLp.toLp 2 (((t.choose j : ℂ) * μ ^ (t - j)) • v)‖ / ((t : ℝ) ^ d * L ^ t)
      = ((t.choose j : ℝ) * ‖μ‖ ^ (t - j) * ‖WithLp.toLp 2 v‖) / ((t : ℝ) ^ d * L ^ t) := by
          rw [norm_toLp_choose_pow_smul]
    _ ≤ ((t.choose j : ℝ) * ‖μ‖ ^ (t - j) * ‖WithLp.toLp 2 v‖) / (1 * L ^ t) := by gcongr
    _ = (t.choose j : ℝ) * (‖μ‖ ^ (t - j) / L ^ t) * ‖WithLp.toLp 2 v‖ := by ring
    _ ≤ (t : ℝ) ^ j * ((‖μ‖ ^ j)⁻¹ * (‖μ‖ / L) ^ t) * ‖WithLp.toLp 2 v‖ := by rw [hpowμ]; gcongr
    _ = C₀ * ((t : ℝ) ^ j * (‖μ‖ / L) ^ t) := by simp only [C₀]; ring

private lemma norm_toLp_dominant_sum_ge {V : Type*} [Fintype V] {S_dom : Finset ℂ}
    (hS_dom : S_dom.Nonempty) {L : ℝ} (hL_pos : 0 < L) (hnorm_L : ∀ μ ∈ S_dom, ‖μ‖ = L)
    (d : ℕ) (w : S_dom → V → ℂ) (hli : LinearIndependent ℂ w) :
    ∃ c_dom : ℝ, 0 < c_dom ∧ ∀ t : ℕ, 2 * d ≤ t →
      c_dom * (t : ℝ) ^ d * L ^ t ≤
        ‖WithLp.toLp 2 (∑ μ : S_dom, ((t.choose d : ℂ) * μ.val ^ (t - d)) • w μ)‖ := by
  obtain ⟨c_low, hc_low_pos, hc_low⟩ := exists_pos_mul_norm_le_linearComb w hli
  let c_dom : ℝ := c_low / (2 ^ d * (Nat.factorial d : ℝ) * L ^ d)
  refine ⟨c_dom, by positivity, fun t htd ↦ ?_⟩
  have htd' : d ≤ t := by omega
  let α : S_dom → ℂ := fun μ ↦ (μ.val / (L : ℂ)) ^ (t - d)
  have hα_norm : 1 ≤ ‖α‖ := by
    obtain ⟨μ₀, hμ₀⟩ := hS_dom
    have hunit : ‖α ⟨μ₀, hμ₀⟩‖ = 1 := by
      simp [α, norm_pow, Complex.norm_real, Real.norm_of_nonneg hL_pos.le,
        hnorm_L μ₀ hμ₀, div_self hL_pos.ne']
    exact hunit.symm.trans_le (norm_le_pi_norm α ⟨μ₀, hμ₀⟩)
  have hsum_eq : WithLp.toLp 2 (∑ μ : S_dom, ((t.choose d : ℂ) * μ.val ^ (t - d)) • w μ) =
      ((t.choose d : ℂ) * (L : ℂ) ^ (t - d)) • WithLp.toLp 2 (∑ μ : S_dom, α μ • w μ) := by
    change WithLp.toLp 2 (∑ μ : S_dom, ((t.choose d : ℂ) * μ.val ^ (t - d)) • w μ) =
      WithLp.toLp 2 (((t.choose d : ℂ) * (L : ℂ) ^ (t - d)) • ∑ μ : S_dom, α μ • w μ)
    congr 1
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun μ _ ↦ ?_
    dsimp only [α]
    rw [smul_smul, div_pow, ← Complex.ofReal_pow]
    congr 1
    have hL0 : ((L : ℂ) ^ (t - d)) ≠ 0 := pow_ne_zero _ (Complex.ofReal_ne_zero.mpr hL_pos.ne')
    field_simp [hL0]
  have hnorm_eq : ‖WithLp.toLp 2 (∑ μ : S_dom, ((t.choose d : ℂ) * μ.val ^ (t - d)) • w μ)‖ =
      (t.choose d : ℝ) * L ^ (t - d) * ‖WithLp.toLp 2 (∑ μ : S_dom, α μ • w μ)‖ := by
    rw [hsum_eq, norm_smul, Complex.norm_mul, Complex.norm_natCast, Complex.norm_pow,
      Complex.norm_real, Real.norm_of_nonneg hL_pos.le]
  have hchoose_low : ((t : ℝ) / 2) ^ d / (Nat.factorial d : ℝ) ≤ (t.choose d : ℝ) := by
    refine le_trans ?_ (Nat.pow_le_choose (α := ℝ) d t)
    gcongr
    rw [Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_one]
    have : (2 * d : ℝ) ≤ (t : ℝ) := by exact_mod_cast htd
    linarith
  have hL_split : L ^ (t - d) = L ^ t / L ^ d := by
    rw [eq_div_iff (pow_ne_zero d hL_pos.ne'), ← pow_add, Nat.sub_add_cancel htd']
  rw [hnorm_eq]
  calc c_dom * (t : ℝ) ^ d * L ^ t
      = (((t : ℝ) / 2) ^ d / (Nat.factorial d : ℝ)) * (L ^ t / L ^ d) * c_low := by
          simp only [c_dom, div_pow]; ring
    _ ≤ (t.choose d : ℝ) * L ^ (t - d) * (c_low * ‖α‖) := by
          rw [hL_split]; gcongr; exact le_mul_of_one_le_right hc_low_pos.le hα_norm
    _ ≤ (t.choose d : ℝ) * L ^ (t - d) * ‖WithLp.toLp 2 (∑ μ : S_dom, α μ • w μ)‖ := by
          gcongr; exact hc_low α

private lemma complex_pow_mulVec_tendsto_of_finsupp {V : Type*} [Fintype V] [DecidableEq V]
    (T : Matrix V V ℂ) (c : ℂ →₀ (V → ℂ))
    (hc_mem : ∀ μ : ℂ, c μ ∈ Module.End.maxGenEigenspace T.mulVecLin μ)
    (hS_nz : (c.support.filter fun μ ↦ μ ≠ 0).Nonempty) :
    Tendsto (fun t : ℕ ↦
      ‖WithLp.toLp 2 ((T ^ t) *ᵥ (c.sum fun _ v ↦ v))‖ ^ (1 / (t : ℝ)))
      atTop (nhds ((c.support.filter fun μ ↦ μ ≠ 0).sup' hS_nz fun μ ↦ ‖μ‖)) := by
  classical
  let f : Module.End ℂ (V → ℂ) := T.mulVecLin
  let y : V → ℂ := c.sum fun _ v ↦ v
  have hf_pow : ∀ (t : ℕ) (v : V → ℂ), (f ^ t) v = (T ^ t) *ᵥ v := fun t v ↦ by
    rw [← Matrix.mulVecLin_pow]; rfl
  let S : Finset ℂ := c.support
  let S_nz : Finset ℂ := S.filter fun μ ↦ μ ≠ 0
  let N : ℂ → Module.End ℂ (V → ℂ) := fun μ ↦ f - μ • 1
  have hdeg : ∀ μ ∈ S, ∃ k : ℕ, 1 ≤ k ∧ ((N μ) ^ k) (c μ) = 0 := fun μ hμ ↦ by
    obtain ⟨k, hk⟩ := (Module.End.mem_maxGenEigenspace _ _ _).mp (hc_mem μ)
    exact ⟨max k 1, le_max_right _ _, Module.End.pow_map_zero_of_le (le_max_left k 1) hk⟩
  choose k_fn hk_pos hk_zero using hdeg
  let f_s : ∀ μ ∈ S, Finset ℕ := fun μ hμ ↦
    (Finset.range (k_fn μ hμ)).filter fun l ↦ ((N μ) ^ l) (c μ) ≠ 0
  have hf_s_ne : ∀ μ (hμ : μ ∈ S), (f_s μ hμ).Nonempty := fun μ hμ ↦
    ⟨0, Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (hk_pos μ hμ), by simpa using Finsupp.mem_support_iff.mp hμ⟩⟩
  let d_fn : ℂ → ℕ := fun μ ↦ if hμ : μ ∈ S then (f_s μ hμ).max' (hf_s_ne μ hμ) else 0
  have hd_nonzero : ∀ μ ∈ S, ((N μ) ^ d_fn μ) (c μ) ≠ 0 := fun μ hμ ↦ by
    dsimp only [d_fn]; rw [dite_eq_left hμ]
    exact (Finset.mem_filter.mp (Finset.max'_mem (f_s μ hμ) (hf_s_ne μ hμ))).2
  have hd_zero : ∀ μ ∈ S, ∀ l : ℕ, d_fn μ < l → ((N μ) ^ l) (c μ) = 0 := fun μ hμ l hl ↦ by
    by_cases hlk : l < k_fn μ hμ
    · by_contra hne
      have hle : l ≤ d_fn μ := by
        dsimp only [d_fn]; rw [dite_eq_left hμ]
        exact Finset.le_max' (f_s μ hμ) l (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hlk, hne⟩)
      omega
    · exact Module.End.pow_map_zero_of_le (Nat.not_lt.mp hlk) (hk_zero μ hμ)
  let term : ℂ → ℕ → ℕ → (V → ℂ) := fun μ t j ↦
    ((t.choose j : ℂ) * μ ^ (t - j)) • (((N μ) ^ j) (c μ))
  have hS_split : ∀ t : ℕ, S.sup d_fn + 1 ≤ t →
      (T ^ t) *ᵥ y = ∑ μ ∈ S_nz, ∑ j ∈ Finset.range (d_fn μ + 1), term μ t j := by
    intro t ht
    have hy_sum : y = ∑ μ ∈ S, c μ := by simp [y, S, Finsupp.sum]
    rw [← hf_pow, hy_sum, map_sum, ← Finset.sum_filter_add_sum_filter_not S (fun μ ↦ μ ≠ 0)]
    have hzero : ∑ μ ∈ S.filter (fun μ ↦ ¬ μ ≠ 0), (f ^ t) (c μ) = 0 :=
      Finset.sum_eq_zero fun μ hμ ↦ by
        have hμ_S := (Finset.mem_filter.mp hμ).1
        have hμ_0 : μ = 0 := not_not.mp (Finset.mem_filter.mp hμ).2
        have hdt_lt : d_fn μ < t := lt_of_le_of_lt (Finset.le_sup hμ_S) (by omega)
        rw [end_pow_apply_binom f μ (c μ) (hd_zero μ hμ_S) hdt_lt.le]
        exact Finset.sum_eq_zero fun j hj ↦ by
          have hj_lt := Finset.mem_range.mp hj
          simp [hμ_0, zero_pow (by omega : t - j ≠ 0)]
    rw [hzero, add_zero]
    exact Finset.sum_congr rfl fun μ hμ ↦ end_pow_apply_binom f μ (c μ)
      (hd_zero μ (Finset.mem_filter.mp hμ).1)
      ((Finset.le_sup (Finset.mem_filter.mp hμ).1).trans (by omega))
  let L : ℝ := S_nz.sup' hS_nz fun μ ↦ ‖μ‖
  have hL_pos : 0 < L := lt_of_lt_of_le
    (norm_pos_iff.mpr (Finset.mem_filter.mp hS_nz.choose_spec).2)
    (Finset.le_sup' (f := fun μ ↦ ‖μ‖) hS_nz.choose_spec)
  let S_top := S_nz.filter fun μ ↦ ‖μ‖ = L
  have hS_top : S_top.Nonempty :=
    let ⟨μ₀, hm, he⟩ := Finset.exists_mem_eq_sup' hS_nz fun μ ↦ ‖μ‖
    ⟨μ₀, Finset.mem_filter.mpr ⟨hm, he.symm⟩⟩
  let d : ℕ := S_top.sup d_fn
  let S_dom := S_top.filter fun μ ↦ d_fn μ = d
  have hS_dom : S_dom.Nonempty :=
    let ⟨μ₀, hm, he⟩ := Finset.exists_mem_eq_sup' hS_top d_fn
    ⟨μ₀, Finset.mem_filter.mpr ⟨hm, he.symm.trans (Finset.sup'_eq_sup hS_top _)⟩⟩
  let w : S_dom → (V → ℂ) := fun μ ↦ ((N μ.val) ^ d) (c μ.val)
  have hw_eig : ∀ μ : S_dom, f.HasEigenvector μ.val (w μ) := fun μ ↦ by
    obtain ⟨h_top, h_d⟩ := Finset.mem_filter.mp μ.property
    have hS_mem := (Finset.mem_filter.mp (Finset.mem_filter.mp h_top).1).1
    have h0 := hd_zero μ.val hS_mem (d + 1) (by omega)
    rw [pow_succ', mul_apply_eq_comp] at h0
    exact ⟨Module.End.mem_eigenspace_iff.mpr (sub_eq_zero.mp (by simpa [N] using h0)),
      by simpa only [w, ← h_d] using hd_nonzero μ.val hS_mem⟩
  obtain ⟨c_dom, hc_dom_pos, hA_low⟩ := norm_toLp_dominant_sum_ge hS_dom hL_pos
    (fun μ hμ ↦ (Finset.mem_filter.mp (Finset.mem_filter.mp hμ).1).2) d w
    (f.eigenvectors_linearIndependent' Subtype.val Subtype.coe_injective w hw_eig)
  let rem : ℕ → (V → ℂ) := fun t ↦ (∑ μ ∈ S_dom, ∑ j ∈ Finset.range d, term μ t j) +
    (∑ μ ∈ S_top \ S_dom, ∑ j ∈ Finset.range (d_fn μ + 1), term μ t j) +
    (∑ μ ∈ S_nz \ S_top, ∑ j ∈ Finset.range (d_fn μ + 1), term μ t j)
  let M_d : ℕ := max d (S.sup d_fn)
  have hpow_decomp : ∀ t : ℕ, M_d + 1 ≤ t →
      (T ^ t) *ᵥ y = (∑ μ : S_dom, ((t.choose d : ℂ) * μ.val ^ (t - d)) • w μ) + rem t :=
    fun t ht ↦ by
    rw [Finset.sum_coe_sort S_dom (fun μ ↦ term μ t d),
      hS_split t ((Nat.succ_le_succ (le_max_right _ _)).trans ht),
      ← Finset.sum_sdiff (Finset.filter_subset (fun μ ↦ ‖μ‖ = L) S_nz),
      ← Finset.sum_sdiff (Finset.filter_subset (fun μ ↦ d_fn μ = d) S_top)]
    have hdom : ∑ μ ∈ S_dom, ∑ j ∈ Finset.range (d_fn μ + 1), term μ t j =
        (∑ μ ∈ S_dom, term μ t d) + ∑ μ ∈ S_dom, ∑ j ∈ Finset.range d, term μ t j := by
      calc ∑ μ ∈ S_dom, ∑ j ∈ Finset.range (d_fn μ + 1), term μ t j
          = ∑ μ ∈ S_dom, (term μ t d + ∑ j ∈ Finset.range d, term μ t j) :=
              Finset.sum_congr rfl fun μ hμ ↦ by
                rw [(Finset.mem_filter.mp hμ).2, Finset.sum_range_succ, add_comm]
        _ = _ := Finset.sum_add_distrib
    rw [hdom]
    dsimp only [rem]
    abel
  have ht1 : Tendsto (fun t : ℕ ↦ ∑ μ ∈ S_dom, ∑ j ∈ Finset.range d,
      ‖WithLp.toLp 2 (term μ t j)‖ / ((t : ℝ) ^ d * L ^ t)) atTop (nhds 0) := by
    simpa [term, N] using tendsto_finsetSum S_dom fun μ hμ ↦
      tendsto_finsetSum (Finset.range d) fun j hj ↦ tendsto_term_div_of_deg_lt hL_pos
        (Finset.mem_filter.mp (Finset.mem_filter.mp hμ).1).2
        (Finset.mem_range.mp hj) (((N μ) ^ j) (c μ))
  have ht2 : Tendsto (fun t : ℕ ↦ ∑ μ ∈ S_top \ S_dom, ∑ j ∈ Finset.range (d_fn μ + 1),
      ‖WithLp.toLp 2 (term μ t j)‖ / ((t : ℝ) ^ d * L ^ t)) atTop (nhds 0) := by
    simpa [term, N] using tendsto_finsetSum (S_top \ S_dom) fun μ hμ ↦
      tendsto_finsetSum (Finset.range (d_fn μ + 1)) fun j hj ↦
        let ⟨hμ_top, hμ_ndom⟩ := Finset.mem_sdiff.mp hμ
        have hd_lt : d_fn μ < d := lt_of_le_of_ne (Finset.le_sup hμ_top)
          fun heq ↦ hμ_ndom (Finset.mem_filter.mpr ⟨hμ_top, heq⟩)
        tendsto_term_div_of_deg_lt hL_pos (Finset.mem_filter.mp hμ_top).2
          (Nat.lt_of_lt_of_le (Finset.mem_range.mp hj) hd_lt) (((N μ) ^ j) (c μ))
  have ht3 : Tendsto (fun t : ℕ ↦ ∑ μ ∈ S_nz \ S_top, ∑ j ∈ Finset.range (d_fn μ + 1),
      ‖WithLp.toLp 2 (term μ t j)‖ / ((t : ℝ) ^ d * L ^ t)) atTop (nhds 0) := by
    simpa [term, N] using tendsto_finsetSum (S_nz \ S_top) fun μ hμ ↦
      tendsto_finsetSum (Finset.range (d_fn μ + 1)) fun j _ ↦
        let ⟨hμ_nz, hμ_ntop⟩ := Finset.mem_sdiff.mp hμ
        have hμ_lt : ‖μ‖ < L := lt_of_le_of_ne (Finset.le_sup' (f := fun z ↦ ‖z‖) hμ_nz)
          fun heq ↦ hμ_ntop (Finset.mem_filter.mpr ⟨hμ_nz, heq⟩)
        tendsto_term_div_of_norm_lt hL_pos (Finset.mem_filter.mp hμ_nz).2 hμ_lt d j
          (((N μ) ^ j) (c μ))
  have hrem_tendsto :
      Tendsto (fun t : ℕ ↦ ‖WithLp.toLp 2 (rem t)‖ / ((t : ℝ) ^ d * L ^ t)) atTop (nhds 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa using (ht1.add ht2).add ht3) (fun _ ↦ by positivity) fun t ↦ ?_
    have hle_num : ‖WithLp.toLp 2 (rem t)‖ ≤
        (∑ μ ∈ S_dom, ∑ j ∈ Finset.range d, ‖WithLp.toLp 2 (term μ t j)‖) +
          (∑ μ ∈ S_top \ S_dom, ∑ j ∈ Finset.range (d_fn μ + 1), ‖WithLp.toLp 2 (term μ t j)‖) +
          (∑ μ ∈ S_nz \ S_top, ∑ j ∈ Finset.range (d_fn μ + 1), ‖WithLp.toLp 2 (term μ t j)‖) :=
      (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add
        ((norm_toLp_finset_sum_le _ _).trans
          (Finset.sum_le_sum fun _ _ ↦ norm_toLp_finset_sum_le _ _))
        ((norm_toLp_finset_sum_le _ _).trans
          (Finset.sum_le_sum fun _ _ ↦ norm_toLp_finset_sum_le _ _))))
        ((norm_toLp_finset_sum_le _ _).trans
          (Finset.sum_le_sum fun _ _ ↦ norm_toLp_finset_sum_le _ _)))
    exact (div_le_div_of_nonneg_right hle_num (by positivity)).trans_eq
      (by simp only [add_div, Finset.sum_div])
  have hlow_ev : ∀ᶠ t : ℕ in atTop,
      (c_dom / 2) * (t : ℝ) ^ d * L ^ t ≤ ‖WithLp.toLp 2 ((T ^ t) *ᵥ y)‖ := by
    filter_upwards [hrem_tendsto.eventually (gt_mem_nhds (half_pos hc_dom_pos)),
      eventually_ge_atTop (max (M_d + 1) (max (2 * d) 1))] with t hrem ht
    have hden_pos : 0 < (t : ℝ) ^ d * L ^ t := mul_pos
      (pow_pos (Nat.cast_pos.mpr (((le_max_right _ _).trans (le_max_right _ _)).trans ht)) d)
      (pow_pos hL_pos t)
    have hB_le := ((div_lt_iff₀ hden_pos).mp hrem).le
    rw [hpow_decomp t ((le_max_left _ _).trans ht)]
    have hrev := norm_sub_norm_le
      (WithLp.toLp 2 (∑ μ : S_dom, ((t.choose d : ℂ) * μ.val ^ (t - d)) • w μ))
      (-WithLp.toLp 2 (rem t))
    have hsub_eq : WithLp.toLp 2 (∑ μ : S_dom, ((t.choose d : ℂ) * μ.val ^ (t - d)) • w μ) -
        (-WithLp.toLp 2 (rem t)) =
        WithLp.toLp 2 ((∑ μ : S_dom, ((t.choose d : ℂ) * μ.val ^ (t - d)) • w μ) + rem t) := by
      rw [sub_neg_eq_add]; rfl
    rw [hsub_eq, norm_neg] at hrev
    linarith [hA_low t (((le_max_left _ _).trans (le_max_right _ _)).trans ht)]
  let C_hi : ℝ := 1 + ∑ μ ∈ S_nz, ∑ j ∈ Finset.range (d_fn μ + 1),
    (‖μ‖ ^ j)⁻¹ * ‖WithLp.toLp 2 (((N μ) ^ j) (c μ))‖
  have hC_hi_pos : 0 < C_hi := by
    have hnn : 0 ≤ ∑ μ ∈ S_nz, ∑ j ∈ Finset.range (d_fn μ + 1),
        (‖μ‖ ^ j)⁻¹ * ‖WithLp.toLp 2 (((N μ) ^ j) (c μ))‖ :=
      Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity
    linarith
  have hhi_ev : ∀ᶠ t : ℕ in atTop,
      ‖WithLp.toLp 2 ((T ^ t) *ᵥ y)‖ ≤ C_hi * (t : ℝ) ^ M_d * L ^ t := by
    filter_upwards [eventually_ge_atTop (M_d + 1)] with t ht
    have ht1 : 1 ≤ t := by omega
    rw [hS_split t ((Nat.succ_le_succ (le_max_right _ _)).trans ht)]
    have hterm_le : ∀ μ ∈ S_nz, ∀ j ∈ Finset.range (d_fn μ + 1),
        ‖WithLp.toLp 2 (term μ t j)‖ ≤
          (‖μ‖ ^ j)⁻¹ * ‖WithLp.toLp 2 (((N μ) ^ j) (c μ))‖ * (t : ℝ) ^ M_d * L ^ t := by
      intro μ hμ j hj
      have hμ_S := (Finset.mem_filter.mp hμ).1
      have hμ_pos := norm_pos_iff.mpr (Finset.mem_filter.mp hμ).2
      have hμ_le_L := Finset.le_sup' (f := fun z ↦ ‖z‖) hμ
      have hj_le_M : j ≤ M_d := le_trans (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))
        (le_trans (Finset.le_sup hμ_S) (le_max_right d (S.sup d_fn)))
      have hchoose : (t.choose j : ℝ) ≤ (t : ℝ) ^ M_d :=
        (by exact_mod_cast Nat.choose_le_pow t j : (t.choose j : ℝ) ≤ (t : ℝ) ^ j).trans
          (pow_le_pow_right₀ (by exact_mod_cast ht1) hj_le_M)
      have hpow_le : ‖μ‖ ^ (t - j) ≤ (‖μ‖ ^ j)⁻¹ * L ^ t := by
        have hsplit : ‖μ‖ ^ t = ‖μ‖ ^ (t - j) * ‖μ‖ ^ j := by
          rw [← pow_add, Nat.sub_add_cancel (hj_le_M.trans (by omega))]
        rw [show ‖μ‖ ^ (t - j) = (‖μ‖ ^ j)⁻¹ * ‖μ‖ ^ t by
          rw [hsplit]; field_simp [pow_ne_zero j hμ_pos.ne']]
        exact mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (norm_nonneg μ) hμ_le_L t) (by positivity)
      rw [norm_toLp_choose_pow_smul]
      calc (t.choose j : ℝ) * ‖μ‖ ^ (t - j) * ‖WithLp.toLp 2 (((N μ) ^ j) (c μ))‖
          ≤ (t : ℝ) ^ M_d * ((‖μ‖ ^ j)⁻¹ * L ^ t) *
              ‖WithLp.toLp 2 (((N μ) ^ j) (c μ))‖ := by gcongr
        _ = (‖μ‖ ^ j)⁻¹ * ‖WithLp.toLp 2 (((N μ) ^ j) (c μ))‖ *
              (t : ℝ) ^ M_d * L ^ t := by ring
    calc ‖WithLp.toLp 2 (∑ μ ∈ S_nz, ∑ j ∈ Finset.range (d_fn μ + 1), term μ t j)‖
        ≤ ∑ μ ∈ S_nz, ‖WithLp.toLp 2 (∑ j ∈ Finset.range (d_fn μ + 1), term μ t j)‖ :=
            norm_toLp_finset_sum_le _ _
      _ ≤ ∑ μ ∈ S_nz, ∑ j ∈ Finset.range (d_fn μ + 1), ‖WithLp.toLp 2 (term μ t j)‖ :=
            Finset.sum_le_sum fun _ _ ↦ norm_toLp_finset_sum_le _ _
      _ ≤ ∑ μ ∈ S_nz, ∑ j ∈ Finset.range (d_fn μ + 1),
            (‖μ‖ ^ j)⁻¹ * ‖WithLp.toLp 2 (((N μ) ^ j) (c μ))‖ * (t : ℝ) ^ M_d * L ^ t :=
            Finset.sum_le_sum fun μ hμ ↦ Finset.sum_le_sum fun j hj ↦ hterm_le μ hμ j hj
      _ = (∑ μ ∈ S_nz, ∑ j ∈ Finset.range (d_fn μ + 1),
            (‖μ‖ ^ j)⁻¹ * ‖WithLp.toLp 2 (((N μ) ^ j) (c μ))‖) * (t : ℝ) ^ M_d * L ^ t := by
            simp_rw [← Finset.sum_mul]
      _ ≤ C_hi * (t : ℝ) ^ M_d * L ^ t := by
            have hle_Chi : (∑ μ ∈ S_nz, ∑ j ∈ Finset.range (d_fn μ + 1),
                (‖μ‖ ^ j)⁻¹ * ‖WithLp.toLp 2 (((N μ) ^ j) (c μ))‖) ≤ C_hi := by
              simp only [C_hi]; linarith
            gcongr
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (tendsto_const_mul_pow_mul_pow_rpow (half_pos hc_dom_pos) hL_pos d)
    (tendsto_const_mul_pow_mul_pow_rpow hC_hi_pos hL_pos M_d) ?_ ?_
  · filter_upwards [hlow_ev, eventually_ge_atTop 1] with t hle _
    exact Real.rpow_le_rpow (by positivity) hle (one_div_nonneg.mpr (Nat.cast_nonneg t))
  · filter_upwards [hhi_ev, eventually_ge_atTop 1] with t hle _
    exact Real.rpow_le_rpow (norm_nonneg _) hle (one_div_nonneg.mpr (Nat.cast_nonneg t))

private lemma complex_pow_mulVec_decomp {V : Type*} [Fintype V] [DecidableEq V]
    (T : Matrix V V ℂ) (y : V → ℂ) :
    ∃ L : ℝ, 0 ≤ L ∧ ENNReal.ofReal L ≤ spectralRadius ℂ T ∧
      Tendsto (fun t : ℕ ↦ ‖WithLp.toLp 2 ((T ^ t) *ᵥ y)‖ ^ (1 / (t : ℝ))) atTop (nhds L) := by
  classical
  let f : Module.End ℂ (V → ℂ) := T.mulVecLin
  have htop : y ∈ ⨆ μ : ℂ, f.maxGenEigenspace μ := by
    rw [Module.End.iSup_maxGenEigenspace_eq_top]
    exact Submodule.mem_top
  obtain ⟨c, hc_mem, hc_sum⟩ := (Submodule.mem_iSup_iff_exists_finsupp _ _).mp htop
  let S_nz := c.support.filter fun μ ↦ μ ≠ 0
  by_cases hS_nz : S_nz.Nonempty
  · let L : ℝ := S_nz.sup' hS_nz fun μ ↦ ‖μ‖
    have hL_spec : ENNReal.ofReal L ≤ spectralRadius ℂ T := by
      obtain ⟨μ₀, hμ₀_mem, hμ₀_eq⟩ := Finset.exists_mem_eq_sup' hS_nz fun μ ↦ ‖μ‖
      have hgen : f.HasUnifEigenvalue μ₀ ⊤ := by
        rw [Module.End.HasUnifEigenvalue, Submodule.ne_bot_iff]
        exact ⟨c μ₀, hc_mem μ₀, Finsupp.mem_support_iff.mp (Finset.mem_filter.mp hμ₀_mem).1⟩
      have hmem_spec : μ₀ ∈ spectrum ℂ T :=
        T.spectrum_mulVecLin ▸ (hgen.lt zero_lt_one).mem_spectrum
      dsimp only [L]
      rw [hμ₀_eq, ← coe_nnNorm, ENNReal.ofReal_coe_nnreal, spectralRadius_eq_of_unital]
      exact le_iSup₂ (f := fun z (_ : z ∈ spectrum ℂ T) ↦ (‖z‖₊ : ℝ≥0∞)) μ₀ hmem_spec
    exact ⟨L, (norm_nonneg _).trans (Finset.le_sup' (f := fun μ ↦ ‖μ‖) hS_nz.choose_spec),
      hL_spec, hc_sum ▸ complex_pow_mulVec_tendsto_of_finsupp T c hc_mem hS_nz⟩
  · refine ⟨0, le_rfl, by simp, ?_⟩
    have hy0 : y ∈ f.maxGenEigenspace 0 := by
      rw [← hc_sum, Finsupp.sum]
      refine Submodule.sum_mem _ fun μ hμ ↦ ?_
      have hμ0 : μ = 0 := by
        by_contra hne
        exact hS_nz ⟨μ, Finset.mem_filter.mpr ⟨hμ, hne⟩⟩
      exact hμ0 ▸ hc_mem μ
    obtain ⟨k, hk⟩ := (Module.End.mem_maxGenEigenspace _ _ _).mp hy0
    simp only [zero_smul, sub_zero] at hk
    have hev : ∀ᶠ t : ℕ in atTop, ‖WithLp.toLp 2 ((T ^ t) *ᵥ y)‖ ^ (1 / (t : ℝ)) = 0 := by
      filter_upwards [eventually_ge_atTop (max k 1)] with t ht
      have h0 : (T ^ t) *ᵥ y = 0 := by
        rw [← Matrix.mulVecLin_apply, Matrix.mulVecLin_pow]
        exact Module.End.pow_map_zero_of_le ((le_max_left k 1).trans ht) hk
      rw [h0, WithLp.toLp_zero, norm_zero, Real.zero_rpow]
      exact one_div_ne_zero (Nat.cast_ne_zero.mpr (by omega))
    exact tendsto_const_nhds.congr' (hev.mono fun _ h ↦ h.symm)

/-- For every finite real square matrix `M` and every initial vector `x : V → ℝ`, the $t$-th root
sequence `‖WithLp.toLp 2 ((M ^ t) *ᵥ x)‖ ^ (1 / (t : ℝ))` converges as `t → ∞` to a limit `L`
satisfying `0 ≤ L ≤ M.realSpectralRadius`. -/
theorem exists_tendsto_norm_pow_mulVec_rpow {V : Type*} [Fintype V] [DecidableEq V]
    (M : Matrix V V ℝ) (x : V → ℝ) :
    ∃ L : ℝ, 0 ≤ L ∧ L ≤ M.realSpectralRadius ∧
      Tendsto (fun t : ℕ ↦ ‖WithLp.toLp 2 ((M ^ t) *ᵥ x)‖ ^ (1 / (t : ℝ))) atTop (nhds L) := by
  let Mℂ : Matrix V V ℂ := M.map Complex.ofRealHom
  let xℂ : V → ℂ := fun i ↦ (x i : ℂ)
  obtain ⟨L, hL0, hL_spec, htend⟩ := complex_pow_mulVec_decomp Mℂ xℂ
  have hL_le : L ≤ M.realSpectralRadius := by
    rw [← ofReal_realSpectralRadius_eq] at hL_spec
    exact (ENNReal.ofReal_le_ofReal_iff M.realSpectralRadius_nonneg).mp hL_spec
  refine ⟨L, hL0, hL_le, htend.congr fun t ↦ ?_⟩
  have hpow : Mℂ ^ t = (M ^ t).map Complex.ofRealHom :=
    ((RingHom.mapMatrix (m := V) Complex.ofRealHom).map_pow M t).symm
  have hvec : (Mℂ ^ t) *ᵥ xℂ = fun i ↦ (((M ^ t) *ᵥ x) i : ℂ) := by
    ext i; simp [hpow, mulVec, dotProduct, xℂ]
  rw [hvec, norm_toLp_ofReal]

/-! ### 3. Two-Dimensional Jordan-Block and Nilpotent Benchmarks -/

private lemma jordanTwo_pow_mulVec (t : ℕ) (ht : 1 ≤ t) :
    ((Matrix.of fun i j : Fin 2 ↦
      if i = j then (2 : ℝ) else if i = 0 ∧ j = 1 then 1 else 0) ^ t) *ᵥ ![0, 1] =
      ![(t : ℝ) * 2 ^ (t - 1), 2 ^ t] := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' ht
  induction k with
  | zero =>
    ext i
    fin_cases i <;> simp [mulVec, dotProduct, Fin.sum_univ_two]
  | succ k ih =>
    rw [pow_succ', ← mulVec_mulVec, ih (Nat.succ_pos k)]
    ext i
    fin_cases i <;>
      simp [mulVec, dotProduct, Fin.sum_univ_two, pow_succ] <;>
      ring

/-- On the non-diagonalizable $2 \times 2$ Jordan block with eigenvalue `2` and superdiagonal `1`
evaluated at `![0, 1]`, the $t$-th root Euclidean norm sequence converges to `2`. -/
theorem tendsto_norm_pow_mulVec_rpow_jordanTwo :
    Tendsto (fun t : ℕ ↦
      ‖WithLp.toLp 2
        (((Matrix.of fun i j : Fin 2 ↦
          if i = j then (2 : ℝ) else if i = 0 ∧ j = 1 then 1 else 0) ^ t) *ᵥ
          ![0, 1])‖ ^ (1 / (t : ℝ)))
      atTop (nhds 2) := by
  have hlow_lim : Tendsto (fun _ : ℕ ↦ (2 : ℝ)) atTop (nhds 2) := tendsto_const_nhds
  have hhi_lim : Tendsto (fun t : ℕ ↦ (2 * (t : ℝ) ^ 1 * (2 : ℝ) ^ t) ^ (1 / (t : ℝ)))
      atTop (nhds 2) :=
    tendsto_const_mul_pow_mul_pow_rpow zero_lt_two zero_lt_two 1
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow_lim hhi_lim ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with t ht
    have ht_pos : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr ht
    have hnorm_ge : (2 : ℝ) ^ t ≤
        ‖WithLp.toLp 2 (![(t : ℝ) * 2 ^ (t - 1), 2 ^ t] : Fin 2 → ℝ)‖ := by
      have hsq : ((2 : ℝ) ^ t) ^ 2 ≤
          ‖WithLp.toLp 2 (![(t : ℝ) * 2 ^ (t - 1), 2 ^ t] : Fin 2 → ℝ)‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs, sq_abs]
        exact le_add_of_nonneg_left (sq_nonneg _)
      exact (sq_le_sq₀ (by positivity) (norm_nonneg _)).mp hsq
    have hpow2 : (2 : ℝ) = ((2 : ℝ) ^ t) ^ (1 / (t : ℝ)) := by
      rw [← Real.rpow_natCast 2 t, ← Real.rpow_mul zero_le_two,
        mul_one_div_cancel ht_pos.ne', Real.rpow_one]
    rw [jordanTwo_pow_mulVec t ht]
    exact hpow2.trans_le (Real.rpow_le_rpow (by positivity) hnorm_ge (by positivity))
  · filter_upwards [eventually_ge_atTop 1] with t ht
    have hnorm_le :
        ‖WithLp.toLp 2 (![(t : ℝ) * 2 ^ (t - 1), 2 ^ t] : Fin 2 → ℝ)‖ ≤
          2 * (t : ℝ) ^ 1 * (2 : ℝ) ^ t := by
      have h0 : (t : ℝ) * 2 ^ (t - 1) ≤ (t : ℝ) * 2 ^ t :=
        mul_le_mul_of_nonneg_left
          (pow_le_pow_right₀ one_le_two (Nat.sub_le t 1)) (Nat.cast_nonneg t)
      have h1 : (2 : ℝ) ^ t ≤ (t : ℝ) * 2 ^ t :=
        le_mul_of_one_le_left (by positivity) (by exact_mod_cast ht)
      have hsq :
          ‖WithLp.toLp 2 (![(t : ℝ) * 2 ^ (t - 1), 2 ^ t] : Fin 2 → ℝ)‖ ^ 2 ≤
            (2 * (t : ℝ) ^ 1 * (2 : ℝ) ^ t) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs, sq_abs, pow_one]
        nlinarith [(by positivity : (0 : ℝ) ≤ (t : ℝ) * 2 ^ (t - 1)),
          (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ t)]
      exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hsq
    rw [jordanTwo_pow_mulVec t ht]
    exact Real.rpow_le_rpow (norm_nonneg _) hnorm_le (one_div_nonneg.mpr (Nat.cast_nonneg t))

/-- On the strictly upper-triangular nilpotent $2 \times 2$ matrix with superdiagonal `1`, the
$t$-th root Euclidean norm sequence converges to `0` for every initial vector `x : Fin 2 → ℝ`. -/
theorem tendsto_norm_pow_mulVec_rpow_nilpotentTwo (x : Fin 2 → ℝ) :
    Tendsto (fun t : ℕ ↦
      ‖WithLp.toLp 2
        (((Matrix.of fun i j : Fin 2 ↦
          if i = 0 ∧ j = 1 then (1 : ℝ) else 0) ^ t) *ᵥ x)‖ ^ (1 / (t : ℝ)))
      atTop (nhds 0) := by
  let N₂ : Matrix (Fin 2) (Fin 2) ℝ :=
    Matrix.of fun i j : Fin 2 ↦ if i = 0 ∧ j = 1 then (1 : ℝ) else 0
  have hsq : N₂ ^ 2 = 0 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [N₂, sq, Matrix.mul_apply]
  have hev : ∀ᶠ t : ℕ in atTop,
      ‖WithLp.toLp 2 ((N₂ ^ t) *ᵥ x)‖ ^ (1 / (t : ℝ)) = 0 := by
    filter_upwards [eventually_ge_atTop 2] with t ht
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le ht
    rw [pow_add, hsq, zero_mul, zero_mulVec, WithLp.toLp_zero, norm_zero, Real.zero_rpow]
    exact one_div_ne_zero (Nat.cast_ne_zero.mpr (by omega))
  exact tendsto_const_nhds.congr' (hev.mono fun _ h ↦ h.symm)

end AsymptoticRootLimit

end Matrix
