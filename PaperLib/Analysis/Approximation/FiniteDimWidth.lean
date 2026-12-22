module

public import PaperLib.Analysis.Approximation.KolmogorovWidth
public import PaperLib.Analysis.BanachLocalTheory.BanachMazur

import Mathlib.Analysis.MeanInequalities

/-!
# Kolmogorov $n$-Widths of Finite-Dimensional $\ell^p$ Identity Operators

This module establishes the deterministic Gluskin--Maiorov lower bound for the Kolmogorov
$n$-width of the image of the $\ell^p$ unit ball under the canonical coordinate identity
`PiLp.idCLM` into $\ell^q$ (`2 ≤ q`), together with exact Hilbert and $\ell^p$ unit-ball widths,
operator-norm upper bounds, and dimensional sharpness witnesses.

Specifically, let `T := PiLp.idCLM ℝ (Fin M) p (ENNReal.ofReal q)` be the formal identity from
$\ell^p_M(\mathbb{R})$ (`1 ≤ p ≤ ∞`) into $\ell^q_M(\mathbb{R})$ (`2 ≤ q < ∞`). Whenever `1 ≤ n`
and `4 * (n : ℝ) ^ (q / 2) ≤ (M : ℝ)`, the Kolmogorov $n$-width of `T '' Metric.closedBall 0 1`
satisfies `1 / 4 < Metric.kolmogorovWidth ℝ (T '' Metric.closedBall 0 1) n`. The proof is completely
deterministic and elementary: pulling any low-rank approximating subspace back to
`EuclideanSpace ℝ (Fin M)`, expanding the trace of the coordinatewise approximants in an
orthonormal basis, and combining Cauchy--Schwarz with Hölder's inequality for `q / 2 ≥ 1` yields a
quadratic contradiction when `worstApproxError ≤ 1 / 4 + 1 / 64`.

## Main declarations

* `Metric.kolmogorovWidth_piLp_closedBall_zero_one`: exact Kolmogorov $n$-width of the closed unit
  ball in `PiLp p (fun _ : ι ↦ 𝕜)` over a complete densely normed field (`1` if
  `n < Fintype.card ι`, else `0`).
* `Metric.kolmogorovWidth_euclideanSpace_closedBall_zero_one`,
  `Metric.kolmogorovWidth_euclideanSpace_closedBall_lt`: exact unit-ball Kolmogorov $n$-width on
  `EuclideanSpace 𝕜 ι` and Hilbert-space lower witness when `n < M`.
* `Metric.kolmogorovWidth_piLp_idCLM_eq_zero_of_le`, `Metric.kolmogorovWidth_piLp_idCLM_self`,
  `Metric.kolmogorovWidth_piLp_idCLM_zero`, `Metric.kolmogorovWidth_piLp_idCLM_le_one`,
  `Metric.kolmogorovWidth_piLp_idCLM_le_rpow`: vanishing when `Fintype.card ι ≤ n` (sharpness of
  dimensional separation), exact $p = q$ evaluation, $0$-width evaluation via operator norm, and
  upper bounds from `PiLp.norm_idCLM_of_le` / `PiLp.norm_idCLM_of_lt`.
* `Metric.lt_kolmogorovWidth_piLp_idCLM_ennreal`, `Metric.lt_kolmogorovWidth_piLp_idCLM`,
  `Metric.lt_kolmogorovWidth_piLp_idCLM_one_two`: deterministic Gluskin--Maiorov lower bound
  `1 / 4 < Metric.kolmogorovWidth ℝ (T '' Metric.closedBall 0 1) n` for `1 ≤ n`, `2 ≤ q`, and
  `4 * (n : ℝ) ^ (q / 2) ≤ (M : ℝ)`.
* `Metric.lt_kolmogorovWidth_piLp_idCLM_witness`,
  `Metric.kolmogorovWidth_piLp_idCLM_sharp_zero_witness`: non-vacuous concrete finite-dimensional
  witnesses (`n = 1, M = 4` for `(p, q) = (1, 2)` and `(⊤, 2)`, plus matching `M = n = 4` collapse
  to `0`).

## References

* Alexander Kushpel, *Optimal linear approximation and isometric extensions*, arXiv:2402.05475
  (2024) (source licensed under CC0 1.0).
-/

public section

open scoped NNReal ENNReal RealInnerProductSpace

namespace Metric

/-! ### Exact Finite-Dimensional Unit-Ball Widths and Elementary Identity Bounds -/

section FiniteDimClosedBall

private lemma rank_piLp_const (𝕜 : Type*) {ι : Type*} [DivisionRing 𝕜] [Fintype ι]
    (p : ℝ≥0∞) :
    Module.rank 𝕜 (PiLp p (fun _ : ι ↦ 𝕜)) = Fintype.card ι := by
  have heq : (PiLp p (fun _ : ι ↦ 𝕜)) ≃ₗ[𝕜] (ι → 𝕜) := WithLp.linearEquiv p 𝕜 (ι → 𝕜)
  rw [heq.rank_eq, rank_fun']

private lemma finrank_piLp_const (𝕜 : Type*) {ι : Type*} [DivisionRing 𝕜] [Fintype ι]
    (p : ℝ≥0∞) :
    Module.finrank 𝕜 (PiLp p (fun _ : ι ↦ 𝕜)) = Fintype.card ι := by
  convert (WithLp.linearEquiv p 𝕜 (ι → 𝕜)).finrank_eq
  simp

/-- Over a complete densely normed field, the Kolmogorov $n$-width of the closed unit ball in
`PiLp p (fun _ : ι ↦ 𝕜)` equals `1` if `n < Fintype.card ι` and `0` otherwise. -/
theorem kolmogorovWidth_piLp_closedBall_zero_one (𝕜 : Type*) {ι : Type*}
    [DenselyNormedField 𝕜] [CompleteSpace 𝕜] [Fintype ι] (p : ℝ≥0∞) [Fact (1 ≤ p)] (n : ℕ) :
    kolmogorovWidth 𝕜 (Metric.closedBall (0 : PiLp p (fun _ : ι ↦ 𝕜)) 1) n =
      if n < Fintype.card ι then 1 else 0 := by
  rw [kolmogorovWidth_closedBall_zero_one, rank_piLp_const]
  simp [Nat.cast_lt]

/-- Over a complete densely normed field, the Kolmogorov $n$-width of the closed unit ball in
`EuclideanSpace 𝕜 ι` equals `1` if `n < Fintype.card ι` and `0` otherwise. -/
theorem kolmogorovWidth_euclideanSpace_closedBall_zero_one (𝕜 : Type*) {ι : Type*}
    [DenselyNormedField 𝕜] [CompleteSpace 𝕜] [Fintype ι] (n : ℕ) :
    kolmogorovWidth 𝕜 (Metric.closedBall (0 : EuclideanSpace 𝕜 ι) 1) n =
      if n < Fintype.card ι then 1 else 0 :=
  kolmogorovWidth_piLp_closedBall_zero_one 𝕜 2 n

/-- Exact Hilbert-space unit-ball witness: whenever `n < M`, the Kolmogorov $n$-width of the
closed unit ball in `EuclideanSpace 𝕜 (Fin M)` equals `1` (and in particular exceeds `1 / 4`). -/
theorem kolmogorovWidth_euclideanSpace_closedBall_lt (𝕜 : Type*)
    [DenselyNormedField 𝕜] [CompleteSpace 𝕜] {M n : ℕ} (hnM : n < M) :
    kolmogorovWidth 𝕜 (Metric.closedBall (0 : EuclideanSpace 𝕜 (Fin M)) 1) n = 1 := by
  rw [kolmogorovWidth_euclideanSpace_closedBall_zero_one, Fintype.card_fin]
  exact ite_eq_left_iff.mpr fun h ↦ absurd hnM h

end FiniteDimClosedBall

section PiLpIdCLMBounds

/-- **Negative dimensional sharpness witness:** whenever `Fintype.card ι ≤ n` (in particular
`M ≤ n` for `ι = Fin M`), the Kolmogorov $n$-width of the image of the $\ell^p$ unit ball under
`PiLp.idCLM 𝕜 ι p q` vanishes. -/
theorem kolmogorovWidth_piLp_idCLM_eq_zero_of_le (𝕜 : Type*) {ι : Type*}
    [NontriviallyNormedField 𝕜] [Fintype ι] (p q : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    {n : ℕ} (hdim : Fintype.card ι ≤ n) :
    kolmogorovWidth 𝕜
        ((PiLp.idCLM 𝕜 ι p q) '' Metric.closedBall 0 1) n = 0 := by
  refine kolmogorovWidth_eq_zero_of_finrank_le 𝕜 _ ?_
  simpa [finrank_piLp_const] using hdim

/-- When `p = q`, the Kolmogorov $n$-width of `(PiLp.idCLM 𝕜 ι p p) '' Metric.closedBall 0 1`
equals `1` for `n < Fintype.card ι` and `0` otherwise. -/
theorem kolmogorovWidth_piLp_idCLM_self (𝕜 : Type*) {ι : Type*}
    [DenselyNormedField 𝕜] [CompleteSpace 𝕜] [Fintype ι] (p : ℝ≥0∞) [Fact (1 ≤ p)] (n : ℕ) :
    kolmogorovWidth 𝕜
        ((PiLp.idCLM 𝕜 ι p p) '' Metric.closedBall 0 1) n =
      if n < Fintype.card ι then 1 else 0 := by
  have himg : (PiLp.idCLM 𝕜 ι p p) '' Metric.closedBall (0 : PiLp p (fun _ : ι ↦ 𝕜)) 1 =
      Metric.closedBall 0 1 := by
    simp [PiLp.idCLM_self]
  rw [himg, kolmogorovWidth_piLp_closedBall_zero_one]

/-- The $0$-th Kolmogorov width of `(PiLp.idCLM 𝕜 ι p q) '' Metric.closedBall 0 1` equals the
operator norm `‖PiLp.idCLM 𝕜 ι p q‖`. -/
theorem kolmogorovWidth_piLp_idCLM_zero (𝕜 : Type*) {ι : Type*}
    [DenselyNormedField 𝕜] [Fintype ι] (p q : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ q)] :
    kolmogorovWidth 𝕜
        ((PiLp.idCLM 𝕜 ι p q) '' Metric.closedBall 0 1) 0 =
      ‖PiLp.idCLM 𝕜 ι p q‖ := by
  rw [kolmogorovWidth_image_closedBall_eq_kolmogorovNumber,
    ContinuousLinearMap.kolmogorovNumber_zero, coe_nnNorm]

/-- Whenever `p ≤ q`, the Kolmogorov $n$-width of `(PiLp.idCLM 𝕜 ι p q) '' Metric.closedBall 0 1`
is at most `1`. -/
theorem kolmogorovWidth_piLp_idCLM_le_one (𝕜 : Type*) {ι : Type*}
    [NontriviallyNormedField 𝕜] [Fintype ι] [Nonempty ι]
    (p q : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ q)] (hpq : p ≤ q) (n : ℕ) :
    kolmogorovWidth 𝕜
        ((PiLp.idCLM 𝕜 ι p q) '' Metric.closedBall 0 1) n ≤ 1 := by
  have hball_le :
      kolmogorovWidth 𝕜 (Metric.closedBall (0 : PiLp p (fun _ : ι ↦ 𝕜)) 1) n ≤ 1 :=
    kolmogorovWidth_le_of_forall_infDist_le (V := (⊥ : Submodule 𝕜 _)) (by simp) zero_le_one
      fun x hx ↦ by simpa [Metric.infDist_singleton, dist_zero_right] using hx
  calc
    kolmogorovWidth 𝕜 ((PiLp.idCLM 𝕜 ι p q) '' Metric.closedBall 0 1) n
        ≤ ‖PiLp.idCLM 𝕜 ι p q‖ *
            kolmogorovWidth 𝕜 (Metric.closedBall (0 : PiLp p (fun _ : ι ↦ 𝕜)) 1) n :=
          kolmogorovWidth_image_clm_le _ Metric.isBounded_closedBall n
    _ = kolmogorovWidth 𝕜 (Metric.closedBall (0 : PiLp p (fun _ : ι ↦ 𝕜)) 1) n := by
          rw [PiLp.norm_idCLM_of_le hpq, one_mul]
    _ ≤ 1 := hball_le

/-- Whenever `q < p`, the Kolmogorov $n$-width of `(PiLp.idCLM 𝕜 ι p q) '' Metric.closedBall 0 1`
is bounded above by `(Fintype.card ι : ℝ) ^ ((q⁻¹).toReal - (p⁻¹).toReal)`. -/
theorem kolmogorovWidth_piLp_idCLM_le_rpow (𝕜 : Type*) {ι : Type*}
    [NontriviallyNormedField 𝕜] [Fintype ι] [Nonempty ι]
    (p q : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ q)] (hqp : q < p) (n : ℕ) :
    kolmogorovWidth 𝕜
        ((PiLp.idCLM 𝕜 ι p q) '' Metric.closedBall 0 1) n ≤
      (Fintype.card ι : ℝ) ^ ((q⁻¹).toReal - (p⁻¹).toReal) := by
  have hnonneg : 0 ≤ (Fintype.card ι : ℝ) ^ ((q⁻¹).toReal - (p⁻¹).toReal) :=
    Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hball_le :
      kolmogorovWidth 𝕜 (Metric.closedBall (0 : PiLp p (fun _ : ι ↦ 𝕜)) 1) n ≤ 1 :=
    kolmogorovWidth_le_of_forall_infDist_le (V := (⊥ : Submodule 𝕜 _)) (by simp) zero_le_one
      fun x hx ↦ by simpa [Metric.infDist_singleton, dist_zero_right] using hx
  calc
    kolmogorovWidth 𝕜 ((PiLp.idCLM 𝕜 ι p q) '' Metric.closedBall 0 1) n
        ≤ ‖PiLp.idCLM 𝕜 ι p q‖ *
            kolmogorovWidth 𝕜 (Metric.closedBall (0 : PiLp p (fun _ : ι ↦ 𝕜)) 1) n :=
          kolmogorovWidth_image_clm_le _ Metric.isBounded_closedBall n
    _ = (Fintype.card ι : ℝ) ^ ((q⁻¹).toReal - (p⁻¹).toReal) *
            kolmogorovWidth 𝕜 (Metric.closedBall (0 : PiLp p (fun _ : ι ↦ 𝕜)) 1) n := by
          rw [PiLp.norm_idCLM_of_lt hqp]
    _ ≤ (Fintype.card ι : ℝ) ^ ((q⁻¹).toReal - (p⁻¹).toReal) * 1 :=
          mul_le_mul_of_nonneg_left hball_le hnonneg
    _ = (Fintype.card ι : ℝ) ^ ((q⁻¹).toReal - (p⁻¹).toReal) := mul_one _

end PiLpIdCLMBounds

/-! ### Deterministic Gluskin–Maiorov Lower Bound -/

section GluskinMaiorov

private lemma trace_sq_le_finrank_mul_sum_norm_sq {M n : ℕ}
    (W : Submodule ℝ (EuclideanSpace ℝ (Fin M))) (hW : Module.finrank ℝ W ≤ n)
    (y : Fin M → EuclideanSpace ℝ (Fin M)) (hy : ∀ j, y j ∈ W) :
    (∑ j : Fin M, (y j) j) ^ 2 ≤ (n : ℝ) * ∑ j : Fin M, ‖y j‖ ^ 2 := by
  let k : ℕ := Module.finrank ℝ W
  let b : OrthonormalBasis (Fin k) ℝ W := stdOrthonormalBasis ℝ W
  let u : Fin k → EuclideanSpace ℝ (Fin M) := fun i ↦ (b i : EuclideanSpace ℝ (Fin M))
  let e : Fin M → EuclideanSpace ℝ (Fin M) := fun j ↦ EuclideanSpace.single j (1 : ℝ)
  have hu_norm : ∀ i : Fin k, ‖u i‖ = 1 := fun i ↦
    (Submodule.norm_coe (b i)).trans (b.norm_eq_one i)
  have htr : ∑ j : Fin M, (y j) j =
      ∑ i : Fin k, ∑ j : Fin M, ⟪u i, y j⟫ * ⟪u i, e j⟫ := by
    calc
      ∑ j : Fin M, (y j) j
          = ∑ j : Fin M, ⟪y j, e j⟫ := by
              refine Finset.sum_congr rfl fun j _ ↦ ?_
              simp [e, EuclideanSpace.inner_single_right]
      _ = ∑ j : Fin M, ⟪∑ i : Fin k, ⟪u i, y j⟫ • u i, e j⟫ := by
              refine Finset.sum_congr rfl fun j _ ↦ ?_
              let w : W := ⟨y j, hy j⟩
              have hw : ∑ i : Fin k, ⟪b i, w⟫ • b i = w := b.sum_repr' w
              have hcoe : (∑ i : Fin k, ⟪u i, y j⟫ • u i) = y j := by
                have hsub := congrArg W.subtype hw
                simpa [u, w, Submodule.coe_inner] using hsub
              rw [hcoe]
      _ = ∑ j : Fin M, ∑ i : Fin k, ⟪u i, y j⟫ * ⟪u i, e j⟫ := by
              refine Finset.sum_congr rfl fun j _ ↦ ?_
              simp [sum_inner, inner_smul_left]
      _ = ∑ i : Fin k, ∑ j : Fin M, ⟪u i, y j⟫ * ⟪u i, e j⟫ :=
              Finset.sum_comm
  let A : Fin k → ℝ := fun i ↦ ∑ j : Fin M, ⟪u i, y j⟫ * ⟪u i, e j⟫
  have hcs1 : (∑ i : Fin k, A i) ^ 2 ≤ (k : ℝ) * ∑ i : Fin k, A i ^ 2 := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin k)) (fun _ ↦ (1 : ℝ)) A
    simpa using h
  have hcs2 : ∀ i : Fin k, A i ^ 2 ≤ ∑ j : Fin M, ⟪u i, y j⟫ ^ 2 := fun i ↦ by
    have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin M))
      (fun j ↦ ⟪u i, y j⟫) (fun j ↦ ⟪u i, e j⟫)
    have he_norm : ∑ j : Fin M, ⟪u i, e j⟫ ^ 2 = 1 := by
      calc
        ∑ j : Fin M, ⟪u i, e j⟫ ^ 2
            = ∑ j : Fin M, ⟪EuclideanSpace.basisFun (Fin M) ℝ j, u i⟫ ^ 2 := by
                refine Finset.sum_congr rfl fun j _ ↦ ?_
                rw [real_inner_comm]
                simp [e]
        _ = ‖u i‖ ^ 2 := (EuclideanSpace.basisFun (Fin M) ℝ).sum_sq_inner_right (u i)
        _ = 1 := by rw [hu_norm i, one_pow]
    simpa [A, he_norm, mul_one] using h
  have hsum_A : ∑ i : Fin k, A i ^ 2 ≤ ∑ j : Fin M, ‖y j‖ ^ 2 := by
    calc
      ∑ i : Fin k, A i ^ 2
          ≤ ∑ i : Fin k, ∑ j : Fin M, ⟪u i, y j⟫ ^ 2 :=
            Finset.sum_le_sum fun i _ ↦ hcs2 i
      _ = ∑ j : Fin M, ∑ i : Fin k, ⟪u i, y j⟫ ^ 2 := Finset.sum_comm
      _ = ∑ j : Fin M, ‖y j‖ ^ 2 := by
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            let w : W := ⟨y j, hy j⟩
            calc
              ∑ i : Fin k, ⟪u i, y j⟫ ^ 2 = ∑ i : Fin k, ⟪b i, w⟫ ^ 2 := by
                  refine Finset.sum_congr rfl fun i _ ↦ ?_
                  simp [u, w, Submodule.coe_inner]
              _ = ‖w‖ ^ 2 := b.sum_sq_inner_right w
              _ = ‖y j‖ ^ 2 := by simp [w]
  have hsum_norm_nonneg : 0 ≤ ∑ j : Fin M, ‖y j‖ ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  calc
    (∑ j : Fin M, (y j) j) ^ 2
        = (∑ i : Fin k, A i) ^ 2 := by rw [htr]
    _ ≤ (k : ℝ) * ∑ i : Fin k, A i ^ 2 := hcs1
    _ ≤ (k : ℝ) * ∑ j : Fin M, ‖y j‖ ^ 2 :=
          mul_le_mul_of_nonneg_left hsum_A (Nat.cast_nonneg k)
    _ ≤ (n : ℝ) * ∑ j : Fin M, ‖y j‖ ^ 2 :=
          mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hW) hsum_norm_nonneg

private lemma l2_sq_le_of_dist_single_lt {M : ℕ} {q : ℝ≥0∞} [Fact (1 ≤ q)]
    (hq2 : 2 ≤ q) (hq_top : q ≠ ⊤) {ε : ℝ} (hε_pos : 0 < ε) (j : Fin M)
    (y : PiLp q (fun _ : Fin M ↦ ℝ))
    (hdist : ‖(PiLp.single q j (1 : ℝ) : PiLp q (fun _ : Fin M ↦ ℝ)) - y‖ < ε) :
    (∑ i : Fin M, (y i) ^ 2) ≤ (1 + ε) ^ 2 + (M : ℝ) ^ (1 - 2 / q.toReal) * ε ^ 2 ∧
      1 - ε < y j := by
  have hq_ge2 : 2 ≤ q.toReal := by
    simpa using ENNReal.toReal_mono hq_top hq2
  have hq_nonneg : 0 ≤ q.toReal := by linarith
  have hq_pos : 0 < q.toReal := by linarith
  let e_q : PiLp q (fun _ : Fin M ↦ ℝ) := PiLp.single q j (1 : ℝ)
  have hj_coord : |1 - y j| < ε := by
    have hle := PiLp.norm_apply_le (e_q - y) j
    rw [PiLp.sub_apply, Real.norm_eq_abs] at hle
    simpa [e_q, PiLp.single_eq_same] using hle.trans_lt hdist
  have hj_lower : 1 - ε < y j := by linarith [(abs_lt.mp hj_coord).2]
  have hj_abs : |y j| ≤ 1 + ε := by
    have hy1 : |y j - 1| < ε := by rwa [abs_sub_comm]
    have htri : |y j| ≤ |y j - 1| + |1| := by
      have := abs_add_le (y j - 1) 1
      simpa using this
    linarith [hy1, show |(1 : ℝ)| = 1 by norm_num]
  have hj_sq : (y j) ^ 2 ≤ (1 + ε) ^ 2 := by
    rw [← sq_abs (y j)]
    exact sq_le_sq' (by linarith [abs_nonneg (y j), hε_pos]) hj_abs
  let s : Finset (Fin M) := Finset.univ.erase j
  have hsplit : ∑ i : Fin M, (y i) ^ 2 = (y j) ^ 2 + ∑ i ∈ s, (y i) ^ 2 := by
    symm
    exact Finset.add_sum_erase Finset.univ (fun i ↦ (y i) ^ 2) (Finset.mem_univ j)
  have hsum_q : ∑ i ∈ s, |y i| ^ q.toReal ≤ ε ^ q.toReal := by
    have hnorm_q : ∑ i : Fin M, |y i - e_q i| ^ q.toReal ≤ ε ^ q.toReal := by
      have hnorm_eq : ‖e_q - y‖ =
          (∑ i : Fin M, |y i - e_q i| ^ q.toReal) ^ (1 / q.toReal) := by
        rw [PiLp.norm_eq_sum hq_pos]
        congr 1
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [PiLp.sub_apply, Real.norm_eq_abs, abs_sub_comm]
      have hpow_le : ‖e_q - y‖ ^ q.toReal ≤ ε ^ q.toReal :=
        Real.rpow_le_rpow (norm_nonneg _) hdist.le hq_nonneg
      have hsum_nn : 0 ≤ ∑ i : Fin M, |y i - e_q i| ^ q.toReal :=
        Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _
      calc
        ∑ i : Fin M, |y i - e_q i| ^ q.toReal
            = ((∑ i : Fin M, |y i - e_q i| ^ q.toReal) ^ (1 / q.toReal)) ^ q.toReal := by
              rw [← Real.rpow_mul hsum_nn, one_div_mul_cancel hq_pos.ne', Real.rpow_one]
        _ = ‖e_q - y‖ ^ q.toReal := by rw [hnorm_eq]
        _ ≤ ε ^ q.toReal := hpow_le
    calc
      ∑ i ∈ s, |y i| ^ q.toReal
          = ∑ i ∈ s, |y i - e_q i| ^ q.toReal := by
              refine Finset.sum_congr rfl fun i hi ↦ ?_
              have hij : i ≠ j := (Finset.mem_erase.mp hi).1
              simp [e_q, hij]
      _ ≤ ∑ i : Fin M, |y i - e_q i| ^ q.toReal :=
            Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _
      _ ≤ ε ^ q.toReal := hnorm_q
  have hholder : (∑ i ∈ s, (y i) ^ 2) ^ (q.toReal / 2) ≤
      (s.card : ℝ) ^ (q.toReal / 2 - 1) * ∑ i ∈ s, |y i| ^ q.toReal := by
    have h := Real.rpow_sum_le_const_mul_sum_rpow s (fun i ↦ (y i) ^ 2)
      (by linarith : 1 ≤ q.toReal / 2)
    have hlhs : ∑ i ∈ s, |(y i) ^ 2| = ∑ i ∈ s, (y i) ^ 2 :=
      Finset.sum_congr rfl fun i _ ↦ abs_of_nonneg (sq_nonneg _)
    have hrhs : ∑ i ∈ s, |(y i) ^ 2| ^ (q.toReal / 2) = ∑ i ∈ s, |y i| ^ q.toReal := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [abs_of_nonneg (sq_nonneg _), ← sq_abs (y i), ← Real.rpow_natCast (|y i|) 2,
        ← Real.rpow_mul (abs_nonneg _), Nat.cast_ofNat, mul_div_cancel₀ _ two_ne_zero]
    rwa [hlhs, hrhs] at h
  have hcard_le : (s.card : ℝ) ≤ (M : ℝ) := by
    exact_mod_cast (s.card_le_univ.trans_eq (Fintype.card_fin M))
  have hs_rpow : (∑ i ∈ s, (y i) ^ 2) ^ (q.toReal / 2) ≤
      (M : ℝ) ^ (q.toReal / 2 - 1) * (ε ^ 2) ^ (q.toReal / 2) := by
    have hcard_rpow : (s.card : ℝ) ^ (q.toReal / 2 - 1) ≤ (M : ℝ) ^ (q.toReal / 2 - 1) :=
      Real.rpow_le_rpow (Nat.cast_nonneg _) hcard_le (by linarith)
    have hε_eq : ε ^ q.toReal = (ε ^ 2) ^ (q.toReal / 2) := by
      rw [← Real.rpow_natCast ε 2, ← Real.rpow_mul hε_pos.le, Nat.cast_ofNat,
        mul_div_cancel₀ _ two_ne_zero]
    calc
      (∑ i ∈ s, (y i) ^ 2) ^ (q.toReal / 2)
          ≤ (s.card : ℝ) ^ (q.toReal / 2 - 1) * ∑ i ∈ s, |y i| ^ q.toReal := hholder
      _ ≤ (M : ℝ) ^ (q.toReal / 2 - 1) * ε ^ q.toReal :=
            mul_le_mul hcard_rpow hsum_q (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg
              (abs_nonneg _) _) (Real.rpow_nonneg (Nat.cast_nonneg M) _)
      _ = (M : ℝ) ^ (q.toReal / 2 - 1) * (ε ^ 2) ^ (q.toReal / 2) := by rw [hε_eq]
  have hs_l2 : ∑ i ∈ s, (y i) ^ 2 ≤ (M : ℝ) ^ (1 - 2 / q.toReal) * ε ^ 2 := by
    have hs_nn : 0 ≤ ∑ i ∈ s, (y i) ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have hpow := Real.rpow_le_rpow (Real.rpow_nonneg hs_nn _) hs_rpow
      (by positivity : 0 ≤ 2 / q.toReal)
    have hlhs : ((∑ i ∈ s, (y i) ^ 2) ^ (q.toReal / 2)) ^ (2 / q.toReal) = ∑ i ∈ s, (y i) ^ 2 := by
      rw [← Real.rpow_mul hs_nn]
      have hmul : (q.toReal / 2) * (2 / q.toReal) = 1 := by field_simp [hq_pos.ne']
      rw [hmul, Real.rpow_one]
    have hrhs : ((M : ℝ) ^ (q.toReal / 2 - 1) * (ε ^ 2) ^ (q.toReal / 2)) ^ (2 / q.toReal) =
        (M : ℝ) ^ (1 - 2 / q.toReal) * ε ^ 2 := by
      rw [Real.mul_rpow (Real.rpow_nonneg (Nat.cast_nonneg M) _) (Real.rpow_nonneg (sq_nonneg ε) _),
        ← Real.rpow_mul (Nat.cast_nonneg M), ← Real.rpow_mul (sq_nonneg ε)]
      have hexp1 : (q.toReal / 2 - 1) * (2 / q.toReal) = 1 - 2 / q.toReal := by
        field_simp [hq_pos.ne']
      have hexp2 : (q.toReal / 2) * (2 / q.toReal) = 1 := by field_simp [hq_pos.ne']
      rw [hexp1, hexp2, Real.rpow_one]
    rwa [hlhs, hrhs] at hpow
  exact ⟨by linarith [hsplit, hj_sq, hs_l2], hj_lower⟩

/-- **Deterministic Gluskin--Maiorov lower bound (`ℝ≥0∞` exponent form):** for `1 ≤ n`,
`1 ≤ p ≤ ∞`, `2 ≤ q < ∞`, and `4 * (n : ℝ) ^ (q.toReal / 2) ≤ (M : ℝ)`, the Kolmogorov $n$-width
of `(PiLp.idCLM ℝ (Fin M) p q) '' Metric.closedBall 0 1` strictly exceeds `1 / 4`. -/
theorem lt_kolmogorovWidth_piLp_idCLM_ennreal {n M : ℕ} (hn : 1 ≤ n) (p q : ℝ≥0∞)
    [Fact (1 ≤ p)] [Fact (1 ≤ q)] (hq2 : 2 ≤ q) (hq_top : q ≠ ⊤)
    (hM : (4 : ℝ) * (n : ℝ) ^ (q.toReal / 2) ≤ (M : ℝ)) :
    (1 / 4 : ℝ) <
      kolmogorovWidth ℝ ((PiLp.idCLM ℝ (Fin M) p q) '' Metric.closedBall 0 1) n := by
  classical
  have hS_bdd : Bornology.IsBounded
      ((PiLp.idCLM ℝ (Fin M) p q) '' Metric.closedBall (0 : PiLp p (fun _ : Fin M ↦ ℝ)) 1) :=
    (PiLp.idCLM ℝ (Fin M) p q).lipschitzWith.isBounded_image Metric.isBounded_closedBall
  let ε : ℝ := 17 / 64
  have hε_pos : 0 < ε := by norm_num [ε]
  have h14_lt : (1 / 4 : ℝ) < ε := by norm_num [ε]
  suffices hε_le : ε ≤
      kolmogorovWidth ℝ ((PiLp.idCLM ℝ (Fin M) p q) '' Metric.closedBall 0 1) n from
    h14_lt.trans_le hε_le
  refine (le_kolmogorovWidth_iff hS_bdd).mpr fun V hV ↦ ?_
  by_contra hlt
  push Not at hlt
  have hq_ge2 : 2 ≤ q.toReal := by
    simpa using ENNReal.toReal_mono hq_top hq2
  have hq_pos : 0 < q.toReal := by linarith
  have hn_real : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have hnq_ge : (n : ℝ) ≤ (n : ℝ) ^ (q.toReal / 2) := by
    calc
      (n : ℝ) = (n : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ ≤ (n : ℝ) ^ (q.toReal / 2) := Real.rpow_le_rpow_of_exponent_le hn_real (by linarith)
  have h4n_le_M : (4 : ℝ) * (n : ℝ) ≤ (M : ℝ) :=
    (by linarith : (4 : ℝ) * (n : ℝ) ≤ (4 : ℝ) * (n : ℝ) ^ (q.toReal / 2)).trans hM
  have hM_pos : (0 : ℝ) < (M : ℝ) := by linarith
  have hbddV : BddAbove
      ((fun x ↦ Metric.infDist x (V : Set _)) ''
        ((PiLp.idCLM ℝ (Fin M) p q) '' Metric.closedBall 0 1)) :=
    bddAbove_image_infDist_of_isBounded hS_bdd V
  have hVne : (V : Set (PiLp q (fun _ : Fin M ↦ ℝ))).Nonempty := ⟨0, V.zero_mem⟩
  have happrox : ∀ j : Fin M,
      ∃ y ∈ V, ‖(PiLp.single q j (1 : ℝ) : PiLp q (fun _ : Fin M ↦ ℝ)) - y‖ < ε := by
    intro j
    let e_p : PiLp p (fun _ : Fin M ↦ ℝ) := PiLp.single p j (1 : ℝ)
    let e_q : PiLp q (fun _ : Fin M ↦ ℝ) := PiLp.single q j (1 : ℝ)
    have he_mem : e_p ∈ Metric.closedBall (0 : PiLp p (fun _ : Fin M ↦ ℝ)) 1 := by
      simp [e_p, Metric.mem_closedBall, dist_zero_right]
    have hTe_eq : PiLp.idCLM ℝ (Fin M) p q e_p = e_q := by
      ext i
      simp [e_p, e_q, PiLp.idCLM_apply]
    have hTe_mem : e_q ∈ (PiLp.idCLM ℝ (Fin M) p q) '' Metric.closedBall 0 1 :=
      ⟨e_p, he_mem, hTe_eq⟩
    have hinf_lt : Metric.infDist e_q (V : Set _) < ε :=
      (infDist_le_worstApproxError hbddV hTe_mem).trans_lt hlt
    obtain ⟨y, hyV, hydist⟩ := (Metric.infDist_lt_iff hVne).mp hinf_lt
    exact ⟨y, hyV, by simpa [dist_eq_norm] using hydist⟩
  choose y hyV hydist using happrox
  let Φ : PiLp q (fun _ : Fin M ↦ ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin M) :=
    PiLp.idCLE ℝ (Fin M) q 2
  let W : Submodule ℝ (EuclideanSpace ℝ (Fin M)) := V.map Φ.toLinearMap
  have hW_rank : Module.rank ℝ W ≤ n := by
    have h := (lift_rank_map_le Φ.toLinearMap V).trans (Cardinal.lift_le.mpr hV)
    simpa only [Cardinal.lift_natCast, Cardinal.lift_le_natCast_iff] using h
  have hW_finrank : Module.finrank ℝ W ≤ n := by
    rw [← Nat.cast_le (α := Cardinal), Module.finrank_eq_rank]
    exact hW_rank
  let y₂ : Fin M → EuclideanSpace ℝ (Fin M) := fun j ↦ Φ (y j)
  have hy₂_mem : ∀ j, y₂ j ∈ W := fun j ↦ ⟨y j, hyV j, rfl⟩
  have hcoord : ∀ j i, y₂ j i = y j i := fun j i ↦ by
    simp [y₂, Φ, PiLp.idCLE_apply]
  have hnorms : ∀ j, ‖y₂ j‖ ^ 2 ≤ (1 + ε) ^ 2 + (M : ℝ) ^ (1 - 2 / q.toReal) * ε ^ 2 ∧
      1 - ε < y₂ j j := fun j ↦ by
    have h := l2_sq_le_of_dist_single_lt hq2 hq_top hε_pos j (y j) (hydist j)
    have hnorm2 : ‖y₂ j‖ ^ 2 = ∑ i : Fin M, (y j i) ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [hcoord j i]
    rw [hnorm2, hcoord j j]
    exact h
  have hcs := trace_sq_le_finrank_mul_sum_norm_sq W hW_finrank y₂ hy₂_mem
  have htr_lower : (M : ℝ) * (1 - ε) ≤ ∑ j : Fin M, y₂ j j := by
    calc
      (M : ℝ) * (1 - ε) = ∑ _j : Fin M, (1 - ε) := by
          rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
      _ ≤ ∑ j : Fin M, y₂ j j := Finset.sum_le_sum fun j _ ↦ (hnorms j).2.le
  have htr_sq_lower : (M : ℝ) ^ 2 * (1 - ε) ^ 2 ≤ (∑ j : Fin M, y₂ j j) ^ 2 := by
    have hM1ε_nonneg : 0 ≤ (M : ℝ) * (1 - ε) := by
      have : 0 ≤ 1 - ε := by norm_num [ε]
      exact mul_nonneg hM_pos.le this
    calc
      (M : ℝ) ^ 2 * (1 - ε) ^ 2 = ((M : ℝ) * (1 - ε)) ^ 2 := by ring
      _ ≤ (∑ j : Fin M, y₂ j j) ^ 2 := sq_le_sq' (by linarith) htr_lower
  have hsum_norm_upper :
      ∑ j : Fin M, ‖y₂ j‖ ^ 2 ≤
        (M : ℝ) * ((1 + ε) ^ 2 + (M : ℝ) ^ (1 - 2 / q.toReal) * ε ^ 2) := by
    calc
      ∑ j : Fin M, ‖y₂ j‖ ^ 2
          ≤ ∑ _j : Fin M, ((1 + ε) ^ 2 + (M : ℝ) ^ (1 - 2 / q.toReal) * ε ^ 2) :=
            Finset.sum_le_sum fun j _ ↦ (hnorms j).1
      _ = (M : ℝ) * ((1 + ε) ^ 2 + (M : ℝ) ^ (1 - 2 / q.toReal) * ε ^ 2) := by
            rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
  have hmain_M :
      (M : ℝ) ^ 2 * (1 - ε) ^ 2 ≤
        (n : ℝ) * ((M : ℝ) * ((1 + ε) ^ 2 + (M : ℝ) ^ (1 - 2 / q.toReal) * ε ^ 2)) :=
    htr_sq_lower.trans (hcs.trans (mul_le_mul_of_nonneg_left hsum_norm_upper (Nat.cast_nonneg n)))
  have hmain :
      (M : ℝ) * (1 - ε) ^ 2 ≤
        (n : ℝ) * (1 + ε) ^ 2 + (n : ℝ) * (M : ℝ) ^ (1 - 2 / q.toReal) * ε ^ 2 := by
    refine le_of_mul_le_mul_left ?_ hM_pos
    calc
      (M : ℝ) * ((M : ℝ) * (1 - ε) ^ 2) = (M : ℝ) ^ 2 * (1 - ε) ^ 2 := by ring
      _ ≤ (n : ℝ) * ((M : ℝ) * ((1 + ε) ^ 2 + (M : ℝ) ^ (1 - 2 / q.toReal) * ε ^ 2)) := hmain_M
      _ = (M : ℝ) * ((n : ℝ) * (1 + ε) ^ 2 + (n : ℝ) * (M : ℝ) ^ (1 - 2 / q.toReal) * ε ^ 2) :=
            by ring
  have hn_le_M_2q : (n : ℝ) ≤ (M : ℝ) ^ (2 / q.toReal) := by
    have h2q_pos : 0 ≤ 2 / q.toReal := by positivity
    have hpow := Real.rpow_le_rpow (by positivity) hM h2q_pos
    have hrhs_ge : (n : ℝ) ≤ ((4 : ℝ) * (n : ℝ) ^ (q.toReal / 2)) ^ (2 / q.toReal) := by
      rw [Real.mul_rpow (by norm_num) (Real.rpow_nonneg hn_pos.le _),
        ← Real.rpow_mul hn_pos.le]
      have hmul : (q.toReal / 2) * (2 / q.toReal) = 1 := by field_simp [hq_pos.ne']
      have h4_ge : 1 ≤ (4 : ℝ) ^ (2 / q.toReal) :=
        Real.one_le_rpow (by norm_num) (by positivity)
      rw [hmul, Real.rpow_one]
      exact le_mul_of_one_le_left hn_pos.le h4_ge
    exact hrhs_ge.trans hpow
  have hn_M12q : (n : ℝ) * (M : ℝ) ^ (1 - 2 / q.toReal) ≤ (M : ℝ) := by
    have hsplit_M : (M : ℝ) ^ (1 - 2 / q.toReal) * (M : ℝ) ^ (2 / q.toReal) = (M : ℝ) := by
      rw [← Real.rpow_add hM_pos]
      norm_num
    calc
      (n : ℝ) * (M : ℝ) ^ (1 - 2 / q.toReal)
          ≤ (M : ℝ) ^ (2 / q.toReal) * (M : ℝ) ^ (1 - 2 / q.toReal) :=
            mul_le_mul_of_nonneg_right hn_le_M_2q (Real.rpow_nonneg hM_pos.le _)
      _ = (M : ℝ) := by rw [mul_comm, hsplit_M]
  have hfinal_M : (M : ℝ) * (1 - ε) ^ 2 ≤ (M : ℝ) * ((1 + ε) ^ 2 / 4 + ε ^ 2) := by
    calc
      (M : ℝ) * (1 - ε) ^ 2
          ≤ (n : ℝ) * (1 + ε) ^ 2 + (n : ℝ) * (M : ℝ) ^ (1 - 2 / q.toReal) * ε ^ 2 := hmain
      _ ≤ ((M : ℝ) / 4) * (1 + ε) ^ 2 + (M : ℝ) * ε ^ 2 := by
            have h1 : (n : ℝ) * (1 + ε) ^ 2 ≤ ((M : ℝ) / 4) * (1 + ε) ^ 2 :=
              mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
            have h2 : (n : ℝ) * (M : ℝ) ^ (1 - 2 / q.toReal) * ε ^ 2 ≤ (M : ℝ) * ε ^ 2 :=
              mul_le_mul_of_nonneg_right hn_M12q (sq_nonneg _)
            linarith
      _ = (M : ℝ) * ((1 + ε) ^ 2 / 4 + ε ^ 2) := by ring
  have hcontra : (1 - ε) ^ 2 ≤ (1 + ε) ^ 2 / 4 + ε ^ 2 :=
    (mul_le_mul_iff_right₀ hM_pos).mp (by simpa [mul_comm] using hfinal_M)
  norm_num [ε] at hcontra

/-- **Deterministic Gluskin--Maiorov lower bound:** for `1 ≤ n`, real exponents `p, q` with
`1 ≤ ENNReal.ofReal p`, `2 ≤ q`, and `4 * (n : ℝ) ^ (q / 2) ≤ (M : ℝ)`, the Kolmogorov
$n$-width of `(PiLp.idCLM ℝ (Fin M) (ENNReal.ofReal p) (ENNReal.ofReal q)) '' Metric.closedBall 0 1`
strictly exceeds `1 / 4`. -/
theorem lt_kolmogorovWidth_piLp_idCLM {n M : ℕ} (hn : 1 ≤ n) {p q : ℝ}
    [Fact (1 ≤ ENNReal.ofReal p)] [Fact (1 ≤ ENNReal.ofReal q)] (hq : 2 ≤ q)
    (hM : (4 : ℝ) * (n : ℝ) ^ (q / 2) ≤ (M : ℝ)) :
    (1 / 4 : ℝ) <
      kolmogorovWidth ℝ
        ((PiLp.idCLM ℝ (Fin M) (ENNReal.ofReal p) (ENNReal.ofReal q)) ''
          Metric.closedBall 0 1)
        n := by
  have hq_nonneg : 0 ≤ q := by linarith
  have hq2 : (2 : ℝ≥0∞) ≤ ENNReal.ofReal q := by
    simpa [ENNReal.ofReal_ofNat] using ENNReal.ofReal_le_ofReal hq
  have hM' : (4 : ℝ) * (n : ℝ) ^ ((ENNReal.ofReal q).toReal / 2) ≤ (M : ℝ) := by
    simpa [ENNReal.toReal_ofReal hq_nonneg] using hM
  exact lt_kolmogorovWidth_piLp_idCLM_ennreal hn (ENNReal.ofReal p) (ENNReal.ofReal q)
    hq2 ENNReal.ofReal_ne_top hM'

/-- Specialization of `Metric.lt_kolmogorovWidth_piLp_idCLM` to the $\ell^1 \to \ell^2$
embedding: whenever `1 ≤ n` and `4 * n ≤ M`, the Kolmogorov $n$-width of the $\ell^1_M$ ball
inside $\ell^2_M$ strictly exceeds `1 / 4`. -/
theorem lt_kolmogorovWidth_piLp_idCLM_one_two {n M : ℕ} (hn : 1 ≤ n) (hM : 4 * n ≤ M) :
    (1 / 4 : ℝ) <
      kolmogorovWidth ℝ
        ((PiLp.idCLM ℝ (Fin M) 1 2) '' Metric.closedBall 0 1) n := by
  have h2_top : (2 : ℝ≥0∞) ≠ ⊤ := by simp
  have hM' : (4 : ℝ) * (n : ℝ) ^ ((2 : ℝ≥0∞).toReal / 2) ≤ (M : ℝ) := by
    have : (4 * n : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
    simpa using this
  exact lt_kolmogorovWidth_piLp_idCLM_ennreal hn 1 2 le_rfl h2_top hM'

end GluskinMaiorov

/-! ### Non-Vacuous Witnesses and Dimensional Sharpness -/

section Witnesses

/-- Non-vacuity witness for `Metric.lt_kolmogorovWidth_piLp_idCLM`: for `(n, M) = (1, 4)` with
`(p, q) = (1, 2)` and `(p, q) = (∞, 2)`, the Kolmogorov $1$-width strictly exceeds `1 / 4`. -/
theorem lt_kolmogorovWidth_piLp_idCLM_witness :
    (1 / 4 : ℝ) <
        kolmogorovWidth ℝ ((PiLp.idCLM ℝ (Fin 4) 1 2) '' Metric.closedBall 0 1) 1 ∧
      (1 / 4 : ℝ) <
        kolmogorovWidth ℝ ((PiLp.idCLM ℝ (Fin 4) ⊤ 2) '' Metric.closedBall 0 1) 1 := by
  refine ⟨lt_kolmogorovWidth_piLp_idCLM_one_two le_rfl le_rfl, ?_⟩
  have h2_top : (2 : ℝ≥0∞) ≠ ⊤ := by simp
  exact lt_kolmogorovWidth_piLp_idCLM_ennreal le_rfl ⊤ 2 le_rfl h2_top (by norm_num)

/-- Negative sharpness witness: when the ambient dimension fails to exceed `n` (`M = n = 4`), the
Kolmogorov $4$-width of the $\ell^1_4 \to \ell^2_4$ image of the unit ball collapses to `0`. -/
theorem kolmogorovWidth_piLp_idCLM_sharp_zero_witness :
    kolmogorovWidth ℝ ((PiLp.idCLM ℝ (Fin 4) 1 2) '' Metric.closedBall 0 1) 4 = 0 :=
  kolmogorovWidth_piLp_idCLM_eq_zero_of_le ℝ 1 2 (by simp)

end Witnesses

end Metric
