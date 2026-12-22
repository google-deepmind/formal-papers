module

public import PaperLib.NumericalAnalysis.TimeIntegration.Multistep.Basic
public import PaperLib.NumericalAnalysis.TimeIntegration.Multistep.FejerRiesz
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.LinearAlgebra.Matrix.PosDef

import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Matrix.PosDef

/-!
# Dahlquist $G$-Stability, $G$-Norms, and Implicit Discrete Grönwall Bounds

Quadratic-form $G$-norm infrastructure, Dahlquist's $G$-stability theorem on arbitrary real
inner product spaces, implicit discrete Grönwall inequalities with dissipation sums, and positive /
sharpness witnesses on $\mathbb{R}$.

## Main declarations

- `LinearMultistep.gNormSq`, `LinearMultistep.gNormSq_def`, `LinearMultistep.gNormSq_zero`,
  `LinearMultistep.gNormSq_neg`, `LinearMultistep.gNormSq_smul`,
  `LinearMultistep.gNormSq_nonneg_of_posDef`, `LinearMultistep.gNormSq_eq_zero_iff_of_posDef`,
  `LinearMultistep.exists_pos_le_gNormSq_of_posDef`,
  `LinearMultistep.exists_gNormSq_le_of_posDef`: $G$-norm quadratic form and spectral bounds.
- `LinearMultistep.dahlquist_g_stability`: Dahlquist's $G$-stability theorem.
- `LinearMultistep.discrete_gronwall_dissipation_implicit_Icc`,
  `LinearMultistep.discrete_gronwall_dissipation_implicit`,
  `LinearMultistep.discrete_gronwall_cumulative_implicit`: implicit discrete Grönwall bounds.
- `LinearMultistep.exists_gStability_witness_bdf1`,
  `LinearMultistep.not_exists_posDef_gStability_of_neg_bdf1`: non-vacuity and sharpness witnesses.

## References

* Fukeng Huang, Jie Shen, *On a new class of BDF and IMEX schemes for parabolic type equations*,
  arXiv:2405.00300 (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Polynomial
open scoped Matrix

namespace LinearMultistep

section GNorm

/-- Quadratic form $\|v\|_G^2 = \sum_{i, j} G_{ij} \langle v_i, v_j \rangle_H$ induced by a
real $k \times k$ matrix $G$ on tuples $v \in H^k$ in any real inner product space $H$. -/
def gNormSq {k : ℕ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (G : Matrix (Fin k) (Fin k) ℝ) (v : Fin k → H) : ℝ :=
  ∑ i : Fin k, ∑ j : Fin k, G i j * inner ℝ (v i) (v j)

/-- Definitional unfolding of `gNormSq`. -/
lemma gNormSq_def {k : ℕ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (G : Matrix (Fin k) (Fin k) ℝ) (v : Fin k → H) :
    gNormSq G v = ∑ i : Fin k, ∑ j : Fin k, G i j * inner ℝ (v i) (v j) := rfl

/-- The $G$-norm quadratic form vanishes at $v = 0$. -/
@[simp, grind =] lemma gNormSq_zero {k : ℕ} {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (G : Matrix (Fin k) (Fin k) ℝ) : gNormSq G (0 : Fin k → H) = 0 := by
  simp [gNormSq]

/-- The $G$-norm quadratic form is even: $\|-v\|_G^2 = \|v\|_G^2$. -/
@[simp, grind =] lemma gNormSq_neg {k : ℕ} {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (G : Matrix (Fin k) (Fin k) ℝ) (v : Fin k → H) :
    gNormSq G (-v) = gNormSq G v := by simp [gNormSq]

/-- Homogeneous scaling of the $G$-norm quadratic form: $\|c \cdot v\|_G^2 = c^2 \|v\|_G^2$. -/
@[simp, grind =] lemma gNormSq_smul {k : ℕ} {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (G : Matrix (Fin k) (Fin k) ℝ) (c : ℝ) (v : Fin k → H) :
    gNormSq G (c • v) = c ^ 2 * gNormSq G v := by
  simp only [gNormSq, Pi.smul_apply, inner_smul_left, inner_smul_right, RCLike.conj_to_real,
    Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma gNormSq_spectral_eq {k : ℕ} {G : Matrix (Fin k) (Fin k) ℝ} (hG : G.IsHermitian)
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] (v : Fin k → H) :
    let U : Matrix (Fin k) (Fin k) ℝ := hG.eigenvectorUnitary
    let w : Fin k → H := fun r ↦ ∑ i : Fin k, U i r • v i
    gNormSq G v = ∑ r : Fin k, hG.eigenvalues r * ‖w r‖ ^ 2 ∧
      ∑ r : Fin k, ‖w r‖ ^ 2 = ∑ i : Fin k, ‖v i‖ ^ 2 := by
  intro U w
  have hG_entry (i j : Fin k) : G i j = ∑ r : Fin k, U i r * hG.eigenvalues r * U j r := by
    have h1 := congr_fun (congr_fun hG.spectral_theorem i) j
    rw [Unitary.conjStarAlgAut_apply] at h1
    simpa [U, Matrix.mul_apply, Matrix.diagonal_apply, Matrix.star_apply,
      RCLike.ofReal_real_eq_id, Function.comp_def] using h1
  have hU_orth (i j : Fin k) : ∑ r : Fin k, U i r * U j r = if i = j then 1 else 0 := by
    simpa [U, Matrix.mul_apply, Matrix.star_apply, Matrix.one_apply] using
      congr_fun (congr_fun (Matrix.mem_unitaryGroup_iff.mp hG.eigenvectorUnitary.prop) i) j
  have hw_norm (r : Fin k) : ‖w r‖ ^ 2 = ∑ i, ∑ j, (U i r * U j r) * inner ℝ (v i) (v j) := by
    rw [← real_inner_self_eq_norm_sq]
    simp only [w, sum_inner, inner_sum, inner_smul_left, inner_smul_right, RCLike.conj_to_real,
      Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by
      rw [real_inner_comm (v _) (v _)]; ring
  refine ⟨?_, ?_⟩
  · calc gNormSq G v
        = ∑ i, ∑ j, (∑ r, U i r * hG.eigenvalues r * U j r) * inner ℝ (v i) (v j) :=
          Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by rw [hG_entry i j]
      _ = ∑ i, ∑ r, hG.eigenvalues r * ∑ j, (U i r * U j r) * inner ℝ (v i) (v j) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_; simp only [Finset.sum_mul]; rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun r _ ↦ by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
      _ = ∑ r, hG.eigenvalues r * ‖w r‖ ^ 2 := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun r _ ↦ by rw [hw_norm r, Finset.mul_sum]
  · calc ∑ r : Fin k, ‖w r‖ ^ 2
        = ∑ r, ∑ i, ∑ j, (U i r * U j r) * inner ℝ (v i) (v j) :=
          Finset.sum_congr rfl fun r _ ↦ hw_norm r
      _ = ∑ i, ∑ j, (∑ r, U i r * U j r) * inner ℝ (v i) (v j) := by
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun j _ ↦ by rw [Finset.sum_mul]
      _ = ∑ i, ‖v i‖ ^ 2 := Finset.sum_congr rfl fun i _ ↦ by
          simp only [hU_orth, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
            ↓reduceIte, real_inner_self_eq_norm_sq]

/-- Spectral lower bound for a positive-definite $G$-norm on any real inner product space $H$:
there exists $c > 0$ depending only on $G$ such that $c \sum_i \|v_i\|^2 \le \|v\|_G^2$. -/
theorem exists_pos_le_gNormSq_of_posDef {k : ℕ} {G : Matrix (Fin k) (Fin k) ℝ} (hG : G.PosDef) :
    ∃ c > 0, ∀ {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] (v : Fin k → H),
      c * ∑ i : Fin k, ‖v i‖ ^ 2 ≤ gNormSq G v := by
  classical
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · exact ⟨1, zero_lt_one, fun v ↦ by simp [gNormSq]⟩
  let r₀ : Fin k := ⟨0, hk⟩
  let c : ℝ := Finset.univ.inf' ⟨r₀, Finset.mem_univ r₀⟩ hG.1.eigenvalues
  refine ⟨c, (Finset.lt_inf'_iff _).mpr fun r _ ↦ hG.eigenvalues_pos r, fun {H} _ _ v ↦ ?_⟩
  obtain ⟨h1, h2⟩ := gNormSq_spectral_eq hG.1 v
  rw [h1, ← h2, Finset.mul_sum]
  exact Finset.sum_le_sum fun r _ ↦
    mul_le_mul_of_nonneg_right (Finset.inf'_le _ (Finset.mem_univ r)) (sq_nonneg _)

/-- Spectral upper bound for a positive-definite $G$-norm on any real inner product space $H$:
there exists $C > 0$ depending only on $G$ such that $\|v\|_G^2 \le C \sum_i \|v_i\|^2$. -/
theorem exists_gNormSq_le_of_posDef {k : ℕ} {G : Matrix (Fin k) (Fin k) ℝ} (hG : G.PosDef) :
    ∃ C > 0, ∀ {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] (v : Fin k → H),
      gNormSq G v ≤ C * ∑ i : Fin k, ‖v i‖ ^ 2 := by
  classical
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · exact ⟨1, zero_lt_one, fun v ↦ by simp [gNormSq]⟩
  let r₀ : Fin k := ⟨0, hk⟩
  let C : ℝ := Finset.univ.sup' ⟨r₀, Finset.mem_univ r₀⟩ hG.1.eigenvalues
  refine ⟨C, (hG.eigenvalues_pos r₀).trans_le (Finset.le_sup' _ (Finset.mem_univ r₀)),
    fun {H} _ _ v ↦ ?_⟩
  obtain ⟨h1, h2⟩ := gNormSq_spectral_eq hG.1 v
  rw [h1, ← h2, Finset.mul_sum]
  exact Finset.sum_le_sum fun r _ ↦
    mul_le_mul_of_nonneg_right (Finset.le_sup' _ (Finset.mem_univ r)) (sq_nonneg _)

/-- Non-negativity of `gNormSq G v` for positive-definite $G$ on any real inner product space. -/
theorem gNormSq_nonneg_of_posDef {k : ℕ} {G : Matrix (Fin k) (Fin k) ℝ} (hG : G.PosDef)
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] (v : Fin k → H) :
    0 ≤ gNormSq G v := by
  obtain ⟨c, hc, hle⟩ := exists_pos_le_gNormSq_of_posDef hG
  exact le_trans (mul_nonneg hc.le (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)) (hle v)

/-- Positive-definiteness characterization: for $G \succ 0$, $\|v\|_G^2 = 0 \iff v = 0$. -/
@[simp, grind =] theorem gNormSq_eq_zero_iff_of_posDef {k : ℕ} {G : Matrix (Fin k) (Fin k) ℝ}
    (hG : G.PosDef) {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] (v : Fin k → H) :
    gNormSq G v = 0 ↔ v = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by simp [h]⟩
  obtain ⟨c, hc, hle⟩ := exists_pos_le_gNormSq_of_posDef hG
  have hsum0 : ∑ i : Fin k, ‖v i‖ ^ 2 = 0 := by
    have h1 := hle v; rw [h] at h1
    exact le_antisymm (nonpos_of_mul_nonpos_right h1 hc) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)] at hsum0
  ext i; exact norm_eq_zero.mp (sq_eq_zero_iff.mp (hsum0 i (Finset.mem_univ i)))

end GNorm

section DahlquistGStability

private def shiftEnd (𝕜 : Type*) [Field 𝕜] : Module.End 𝕜 (ℕ → 𝕜) where
  toFun y n := y (n + 1)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private lemma aeval_shiftEnd_apply {𝕜 : Type*} [Field 𝕜] (P : 𝕜[X]) (y : ℕ → 𝕜) (n : ℕ) :
    aeval (shiftEnd 𝕜) P y n = ∑ j ∈ Finset.range (P.natDegree + 1), P.coeff j * y (n + j) := by
  have hP : P = ∑ j ∈ Finset.range (P.natDegree + 1), C (P.coeff j) * X ^ j := by
    simpa [C_mul_X_pow_eq_monomial] using as_sum_range' P (P.natDegree + 1) (Nat.lt_succ_self _)
  conv_lhs => rw [hP]
  simp only [map_sum, map_mul, aeval_C, map_pow, aeval_X, LinearMap.coe_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hpow : ∀ (m : ℕ) (z : ℕ → 𝕜) (r : ℕ), ((shiftEnd 𝕜) ^ m) z r = z (r + m) := by
    intro m; induction m with
    | zero => intro z r; simp
    | succ m ih => intro z r; rw [pow_succ, mul_apply_eq_comp, ih]; exact congr_arg z (by omega)
  rw [mul_apply_eq_comp, Module.algebraMap_end_apply, Pi.smul_apply, hpow, smul_eq_mul]

private lemma tendsto_zero_of_step_rec {ζ : ℂ} (hζ : ‖ζ‖ < 1) {y z : ℕ → ℂ}
    (hstep : ∀ n : ℕ, y (n + 1) = ζ * y n + z n) (hz : Filter.Tendsto z Filter.atTop (nhds 0)) :
    Filter.Tendsto y Filter.atTop (nhds 0) := by
  rw [Metric.tendsto_atTop] at hz ⊢; intro ε hε
  have h1ζ : 0 < 1 - ‖ζ‖ := sub_pos.mpr hζ
  obtain ⟨N, hN⟩ := hz ((1 - ‖ζ‖) * (ε / 2)) (by positivity)
  have hm_bd : ∀ m : ℕ, ‖y (N + m)‖ ≤ ‖ζ‖ ^ m * ‖y N‖ + ε / 2 := fun m ↦ by
    induction m with
    | zero => simp; linarith
    | succ m ih =>
      rw [← add_assoc, hstep (N + m), pow_succ']
      have hz_le : ‖z (N + m)‖ ≤ (1 - ‖ζ‖) * (ε / 2) := by
        simpa [dist_zero_right] using (hN (N + m) (by omega)).le
      calc ‖ζ * y (N + m) + z (N + m)‖
          ≤ ‖ζ‖ * ‖y (N + m)‖ + ‖z (N + m)‖ := (norm_add_le _ _).trans (by rw [norm_mul])
        _ ≤ ‖ζ‖ * (‖ζ‖ ^ m * ‖y N‖ + ε / 2) + (1 - ‖ζ‖) * (ε / 2) :=
            add_le_add (mul_le_mul_of_nonneg_left ih (norm_nonneg _)) hz_le
        _ = ‖ζ‖ * ‖ζ‖ ^ m * ‖y N‖ + ε / 2 := by ring
  have hpow : Filter.Tendsto (fun m : ℕ ↦ ‖ζ‖ ^ m * ‖y N‖) Filter.atTop (nhds 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg ζ) hζ).mul_const ‖y N‖
  obtain ⟨M, hM⟩ := (Metric.tendsto_atTop.mp hpow) (ε / 2) (by positivity)
  refine ⟨N + M, fun n hn ↦ ?_⟩
  rw [dist_zero_right, show n = N + (n - N) by omega]
  have h1 : ‖ζ‖ ^ (n - N) * ‖y N‖ < ε / 2 := by
    have hnn : 0 ≤ ‖ζ‖ ^ (n - N) * ‖y N‖ :=
      mul_nonneg (pow_nonneg (norm_nonneg _) _) (norm_nonneg _)
    simpa [Real.norm_eq_abs, abs_of_nonneg hnn] using hM (n - N) (by omega)
  linarith [hm_bd (n - N)]

private lemma aeval_shiftEnd_tendsto_zero :
    ∀ (d : ℕ) (P : ℂ[X]), P.Monic → P.natDegree = d → (∀ ζ : ℂ, P.eval ζ = 0 → ‖ζ‖ < 1) →
      ∀ y : ℕ → ℂ, aeval (shiftEnd ℂ) P y = 0 → Filter.Tendsto y Filter.atTop (nhds 0)
  | 0, P, hmon, hdeg, _, y, hy => by
    rw [eq_one_of_monic_natDegree_zero hmon hdeg, map_one, one_apply_eq_self] at hy
    rw [hy]; exact tendsto_const_nhds
  | d + 1, P, hmon, hdeg, hroots, y, hy => by
    have hPdeg : 0 < P.degree := by
      rw [degree_eq_natDegree hmon.ne_zero, hdeg]; exact_mod_cast Nat.succ_pos d
    obtain ⟨ζ, hζroot⟩ := Complex.exists_root hPdeg
    obtain ⟨Q, hPQ⟩ := dvd_iff_isRoot.mpr hζroot
    have hQ_mon : Q.Monic := (monic_X_sub_C ζ).of_mul_monic_left (hPQ ▸ hmon)
    have hQ_deg : Q.natDegree = d := by
      have h1 := congr_arg natDegree hPQ
      rw [hdeg, (monic_X_sub_C ζ).natDegree_mul hQ_mon, natDegree_X_sub_C] at h1; omega
    let z : ℕ → ℂ := aeval (shiftEnd ℂ) (X - C ζ) y
    have hz_ann : aeval (shiftEnd ℂ) Q z = 0 := by
      dsimp [z]; rw [← mul_apply_eq_comp, ← map_mul, mul_comm, ← hPQ, hy]
    have hz_tend := aeval_shiftEnd_tendsto_zero d Q hQ_mon hQ_deg
      (fun ξ hξ ↦ hroots ξ (by simp [hPQ, hξ])) z hz_ann
    have hstep : ∀ n : ℕ, y (n + 1) = ζ * y n + z n := fun n ↦ by
      have hz_eq : z n = y (n + 1) - ζ * y n := by
        simp [z, map_sub, aeval_X, aeval_C, shiftEnd, Module.algebraMap_end_apply]
      linear_combination -hz_eq
    exact tendsto_zero_of_step_rec (hroots ζ hζroot) hstep hz_tend

private noncomputable def gRecSeq (k : ℕ) (γ : ℝ[X]) (x : Fin k → ℝ) : ℕ → ℝ
  | m => if hm : m < k then x ⟨m, hm⟩
         else -(γ.coeff k)⁻¹ * ∑ j : Fin k, γ.coeff j * gRecSeq k γ x (m - k + (j : ℕ))
termination_by m => m
decreasing_by have := j.isLt; omega

private lemma gRecSeq_lt (k : ℕ) (γ : ℝ[X]) (x : Fin k → ℝ) {m : ℕ} (hm : m < k) :
    gRecSeq k γ x m = x ⟨m, hm⟩ := by rw [gRecSeq, dite_eq_left hm]

private lemma gRecSeq_add (k : ℕ) (γ : ℝ[X]) (x : Fin k → ℝ) (hγ_deg : γ.natDegree = k)
    (hγ_nz : γ.coeff k ≠ 0) (n : ℕ) : aeval (shiftEnd ℝ) γ (gRecSeq k γ x) n = 0 := by
  rw [aeval_shiftEnd_apply, hγ_deg, Finset.sum_range_succ, ← Fin.sum_univ_eq_sum_range]
  have hstep : gRecSeq k γ x (n + k) =
      -(γ.coeff k)⁻¹ * ∑ j : Fin k, γ.coeff j * gRecSeq k γ x (n + (j : ℕ)) := by
    rw [gRecSeq, dite_eq_right (by omega : ¬ n + k < k)]; congr 2; ext j
    rw [show n + k - k + (j : ℕ) = n + (j : ℕ) by omega]
  rw [hstep, show γ.coeff k * (-(γ.coeff k)⁻¹ * ∑ j : Fin k, γ.coeff j * gRecSeq k γ x (n + j)) =
    -∑ j : Fin k, γ.coeff j * gRecSeq k γ x (n + j) by field_simp [hγ_nz], add_neg_cancel]

private def gStabilityMatrix (k : ℕ) (c : ℕ → ℕ → ℝ) : Matrix (Fin k) (Fin k) ℝ :=
  Matrix.of fun i j ↦
    -∑ t ∈ Finset.range (min (i : ℕ) (j : ℕ) + 1), c ((i : ℕ) - t) ((j : ℕ) - t)

private lemma gStabilityMatrix_symm {k : ℕ} {c : ℕ → ℕ → ℝ} (hc : ∀ i j, c i j = c j i) :
    (gStabilityMatrix k c).IsHermitian := by
  ext i j
  simp only [Matrix.conjTranspose_apply, star_trivial, gStabilityMatrix, Matrix.of_apply,
    min_comm (j : ℕ) (i : ℕ)]
  congr 1; exact Finset.sum_congr rfl fun t _ ↦ hc _ _

private lemma gNormSq_diff_telescoping {k : ℕ} {c : ℕ → ℕ → ℝ}
    (hc_diag : ∀ p q : ℕ, p ≤ k → q ≤ k → (p = k ∨ q = k) →
      (if 0 < p ∧ 0 < q then
        -∑ t ∈ Finset.range (min (p - 1) (q - 1) + 1), c (p - 1 - t) (q - 1 - t)
      else 0) = c p q)
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] (v : Fin (k + 1) → H) :
    gNormSq (gStabilityMatrix k c) (fun i : Fin k ↦ v i.succ) -
        gNormSq (gStabilityMatrix k c) (fun i : Fin k ↦ v i.castSucc) =
      ∑ p : Fin (k + 1), ∑ q : Fin (k + 1), c p q * inner ℝ (v p) (v q) := by
  let G := gStabilityMatrix k c
  have hG_step (p q : ℕ) (hp : p ≤ k) (hq : q ≤ k) :
      (if h : 0 < p ∧ 0 < q then G ⟨p - 1, by omega⟩ ⟨q - 1, by omega⟩ else 0) -
        (if h : p < k ∧ q < k then G ⟨p, h.1⟩ ⟨q, h.2⟩ else 0) = c p q := by
    by_cases hpq_k : p = k ∨ q = k
    · rw [dite_eq_right (by omega : ¬ (p < k ∧ q < k)), sub_zero]
      by_cases hpos : 0 < p ∧ 0 < q
      · rw [dite_eq_left hpos]
        simpa [G, gStabilityMatrix, ite_eq_left hpos] using hc_diag p q hp hq hpq_k
      · rw [dite_eq_right hpos]; simpa [ite_eq_right hpos] using hc_diag p q hp hq hpq_k
    · rw [dite_eq_left (by omega : p < k ∧ q < k)]
      by_cases hpos : 0 < p ∧ 0 < q
      · rw [dite_eq_left hpos]
        have hsum2 : ∑ t ∈ Finset.range (min p q + 1), c (p - t) (q - t) =
            ∑ t ∈ Finset.range (min (p - 1) (q - 1) + 1), c (p - 1 - t) (q - 1 - t) + c p q := by
          rw [show min p q = min (p - 1) (q - 1) + 1 by omega, Finset.sum_range_succ']
          simp only [Nat.sub_zero, add_left_inj]
          exact Finset.sum_congr rfl fun t _ ↦ by
            rw [Nat.sub_sub p 1 t, Nat.sub_sub q 1 t, add_comm 1 t]
        simp only [G, gStabilityMatrix, Matrix.of_apply, hsum2]; ring
      · rw [dite_eq_right hpos]; simp [G, gStabilityMatrix, show min p q = 0 by omega]
  have h1 : gNormSq G (fun i : Fin k ↦ v i.succ) = ∑ p : Fin (k + 1), ∑ q : Fin (k + 1),
      (if h : 0 < (p : ℕ) ∧ 0 < (q : ℕ) then
        G ⟨(p : ℕ) - 1, by have := p.isLt; omega⟩ ⟨(q : ℕ) - 1, by have := q.isLt; omega⟩
      else 0) * inner ℝ (v p) (v q) := by
    rw [gNormSq, Fin.sum_univ_succ]
    simp only [Fin.val_zero, Nat.lt_irrefl, false_and, ↓reduceDIte, zero_mul, Finset.sum_const_zero,
      zero_add]
    refine Finset.sum_congr rfl fun p _ ↦ ?_; rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, Fin.val_succ, Nat.lt_irrefl, and_false, ↓reduceDIte, zero_mul,
      zero_add, Nat.zero_lt_succ, and_self, Nat.add_sub_cancel, Fin.eta]
  have h2 : gNormSq G (fun i : Fin k ↦ v i.castSucc) = ∑ p : Fin (k + 1), ∑ q : Fin (k + 1),
      (if h : (p : ℕ) < k ∧ (q : ℕ) < k then G ⟨p, h.1⟩ ⟨q, h.2⟩ else 0) *
        inner ℝ (v p) (v q) := by
    rw [gNormSq, Fin.sum_univ_castSucc]
    simp only [Fin.val_last, Nat.lt_irrefl, false_and, ↓reduceDIte, zero_mul,
      Finset.sum_const_zero, add_zero]
    refine Finset.sum_congr rfl fun p _ ↦ ?_; rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last, Nat.lt_irrefl, and_false, ↓reduceDIte, zero_mul,
      add_zero, p.isLt, true_and, Fin.eta]
    exact Finset.sum_congr rfl fun q _ ↦ by simp [q.isLt]
  rw [h1, h2, ← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun q _ ↦ by
    rw [← sub_mul, hG_step (p : ℕ) (q : ℕ) (Nat.lt_succ_iff.mp p.isLt) (Nat.lt_succ_iff.mp q.isLt)]

private lemma tendsto_sum_finset {ι α : Type*} {l : Filter α} (s : Finset ι) {f : ι → α → ℝ}
    {g : ι → ℝ} (hf : ∀ i ∈ s, Filter.Tendsto (f i) l (nhds (g i))) :
    Filter.Tendsto (fun a ↦ ∑ i ∈ s, f i a) l (nhds (∑ i ∈ s, g i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [tendsto_const_nhds]
  | insert i s his ih =>
    simpa [Finset.sum_insert his] using (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma tendsto_eval_div_pow_atTop (P : ℝ[X]) (k : ℕ) (hP : P.natDegree ≤ k) :
    Filter.Tendsto (fun R : ℝ ↦ P.eval R / R ^ k) Filter.atTop (nhds (P.coeff k)) := by
  have hPsum : P = ∑ j ∈ Finset.range (k + 1), C (P.coeff j) * X ^ j := by
    simpa [C_mul_X_pow_eq_monomial] using as_sum_range' P (k + 1) (Nat.lt_succ_of_le hP)
  have heq : ∀ᶠ R : ℝ in Filter.atTop,
      P.eval R / R ^ k = ∑ j ∈ Finset.range (k + 1), P.coeff j * (R⁻¹ ^ (k - j)) := by
    filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with R hR
    conv_lhs => rw [hPsum, eval_finsetSum, Finset.sum_div]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    simp only [eval_mul, eval_C, eval_pow, eval_X, mul_div_assoc]; congr 1
    rw [inv_pow, show R ^ k = R ^ j * R ^ (k - j) by rw [← pow_add, Nat.add_sub_cancel' hjk]]
    field_simp [hR.ne']
  refine Filter.Tendsto.congr' (heq.mono fun _ h ↦ h.symm) ?_
  have hsum_tend : Filter.Tendsto
      (fun R : ℝ ↦ ∑ j ∈ Finset.range (k + 1), P.coeff j * (R⁻¹ ^ (k - j)))
      Filter.atTop (nhds (∑ j ∈ Finset.range (k + 1), if j = k then P.coeff j else 0)) := by
    refine tendsto_sum_finset _ fun j hj ↦ ?_
    have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    by_cases hjk_eq : j = k
    · subst hjk_eq; simp
    · rw [ite_eq_right hjk_eq]
      have h0 : Filter.Tendsto (fun R : ℝ ↦ R⁻¹ ^ (k - j)) Filter.atTop (nhds 0) := by
        simpa [zero_pow (by omega : k - j ≠ 0)] using
          ((tendsto_inv_atTop_zero (𝕜 := ℝ)).pow (k - j))
      simpa [mul_zero] using tendsto_const_nhds.mul h0
  simpa using hsum_tend

private lemma tendsto_add_right_atTop (d : ℕ) :
    Filter.Tendsto (fun n : ℕ ↦ n + d) Filter.atTop Filter.atTop :=
  Filter.tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun n hn ↦ by omega⟩

private lemma gStability_posDef_core {k : ℕ} {α μ : ℝ[X]}
    (hα_deg : α.natDegree ≤ k) (hμ_deg : μ.natDegree ≤ k)
    (hdeg_max : α.natDegree = k ∨ μ.natDegree = k) (hcop : IsCoprime α μ)
    (hpos : ∀ ζ : ℂ, 1 < ‖ζ‖ → 0 < (aeval ζ α / aeval ζ μ).re)
    (hcirc : ∀ θ : ℝ, 0 ≤ (aeval (Complex.exp (θ * Complex.I)) α *
      star (aeval (Complex.exp (θ * Complex.I)) μ)).re)
    {G : Matrix (Fin k) (Fin k) ℝ} {δ : Fin (k + 1) → ℝ} (hG_symm : G.IsHermitian)
    (hid_real : ∀ v : Fin (k + 1) → ℝ,
      inner ℝ (∑ i : Fin (k + 1), α.coeff i • v i) (∑ j : Fin (k + 1), μ.coeff j • v j) =
        gNormSq G (fun i : Fin k ↦ v i.succ) - gNormSq G (fun i : Fin k ↦ v i.castSucc) +
          ‖∑ i : Fin (k + 1), δ i • v i‖ ^ 2) :
    G.PosDef := by
  have hμ_ne : μ ≠ 0 := fun h0 ↦ by have := hpos 2 (by norm_num); simp [h0] at this
  have hα_ne : α ≠ 0 := fun h0 ↦ by have := hpos 2 (by norm_num); simp [h0] at this
  have hμ_ext_nz : ∀ ζ : ℂ, 1 < ‖ζ‖ → aeval ζ μ ≠ 0 := fun ζ hζ h0 ↦ by
    have := hpos ζ hζ; simp [h0] at this
  rw [Matrix.posDef_iff_dotProduct_mulVec]; refine ⟨hG_symm, fun x hx ↦ ?_⟩
  let γ : ℝ[X] := α + μ
  have hγ_deg_le : γ.natDegree ≤ k := (natDegree_add_le α μ).trans (max_le hα_deg hμ_deg)
  have hγ_coeff_k : γ.coeff k ≠ 0 := by
    rw [coeff_add]; by_cases hαk : α.natDegree = k
    · by_cases hμk : μ.natDegree = k
      · have hαc : α.coeff k ≠ 0 := hαk ▸ leadingCoeff_ne_zero.mpr hα_ne
        have hμc : μ.coeff k ≠ 0 := hμk ▸ leadingCoeff_ne_zero.mpr hμ_ne
        have hsame_sign : 0 < α.coeff k / μ.coeff k := by
          have hlim_ratio : Filter.Tendsto (fun R : ℝ ↦ α.eval R / μ.eval R)
              Filter.atTop (nhds (α.coeff k / μ.coeff k)) := by
            refine ((tendsto_eval_div_pow_atTop α k hα_deg).div
              (tendsto_eval_div_pow_atTop μ k hμ_deg) hμc).congr' ?_
            filter_upwards [Filter.eventually_gt_atTop (1 : ℝ)] with R hR
            have hR0 : R ^ k ≠ 0 := pow_ne_zero k (by linarith)
            dsimp only [Pi.div_apply]; field_simp [hR0]
          have hnonneg : ∀ᶠ R : ℝ in Filter.atTop, 0 ≤ α.eval R / μ.eval R := by
            filter_upwards [Filter.eventually_gt_atTop (1 : ℝ)] with R hR
            have hR1 : 1 < ‖(R : ℂ)‖ := by
              rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]; exact hR
            have hp := hpos (R : ℂ) hR1
            have heq : (aeval (R : ℂ) α / aeval (R : ℂ) μ).re = α.eval R / μ.eval R := by
              have hc (P : ℝ[X]) : aeval (R : ℂ) P = ((P.eval R : ℝ) : ℂ) := by
                simp [aeval_def, eval₂_eq_sum_range, eval_eq_sum_range]
              rw [hc α, hc μ, ← Complex.ofReal_div, Complex.ofReal_re]
            linarith
          exact lt_of_le_of_ne (ge_of_tendsto hlim_ratio hnonneg) (Ne.symm (div_ne_zero hαc hμc))
        intro hadd; have : α.coeff k = -μ.coeff k := eq_neg_of_add_eq_zero_left hadd
        rw [this, neg_div, div_self hμc] at hsame_sign; linarith
      · rw [coeff_eq_zero_of_natDegree_lt (lt_of_le_of_ne hμ_deg hμk), add_zero]
        exact hαk ▸ leadingCoeff_ne_zero.mpr hα_ne
    · have hμk : μ.natDegree = k := hdeg_max.resolve_left hαk
      rw [coeff_eq_zero_of_natDegree_lt (lt_of_le_of_ne hα_deg hαk), zero_add]
      exact hμk ▸ leadingCoeff_ne_zero.mpr hμ_ne
  have hγ_deg : γ.natDegree = k := le_antisymm hγ_deg_le (le_natDegree_of_ne_zero hγ_coeff_k)
  have hγ_roots : ∀ ζ : ℂ, aeval ζ γ = 0 → ‖ζ‖ < 1 := by
    intro ζ hζ; by_contra! hge
    have hadd : aeval ζ α + aeval ζ μ = 0 := by simpa [γ] using hζ
    rcases lt_or_eq_of_le hge with hgt | h1
    · have hrat : aeval ζ α / aeval ζ μ = -1 := by
        rw [div_eq_iff (hμ_ext_nz ζ hgt)]; linear_combination hadd
      have := hpos ζ hgt; rw [hrat] at this; simp at this; linarith
    · have hz_exp : Complex.exp (ζ.arg * Complex.I) = ζ := by
        simpa [← h1] using Complex.norm_mul_exp_arg_mul_I ζ
      have hc := hcirc ζ.arg
      rw [hz_exp, show aeval ζ α = -aeval ζ μ from eq_neg_of_add_eq_zero_left hadd,
        neg_mul, Complex.neg_re, Complex.star_def, Complex.mul_conj, Complex.ofReal_re] at hc
      have hμz0 : aeval ζ μ = 0 := Complex.normSq_eq_zero.mp <|
        le_antisymm (by linarith) (Complex.normSq_nonneg _)
      have hαz0 : aeval ζ α = 0 := by
        rw [show aeval ζ α = -aeval ζ μ from eq_neg_of_add_eq_zero_left hadd, hμz0, neg_zero]
      obtain ⟨A, B, hAB⟩ := hcop; have h1 := congr_arg (aeval ζ) hAB; simp [hαz0, hμz0] at h1
  let y : ℕ → ℝ := gRecSeq k γ x
  have hy_ann : aeval (shiftEnd ℝ) γ y = 0 := funext (gRecSeq_add k γ x hγ_deg hγ_coeff_k)
  let γ_mon : ℂ[X] := C ((γ.coeff k : ℂ)⁻¹) * γ.map (algebraMap ℝ ℂ)
  have hγ_mon : γ_mon.Monic := by
    rw [Monic, leadingCoeff, natDegree_C_mul (inv_ne_zero (Complex.ofReal_ne_zero.mpr hγ_coeff_k)),
      natDegree_map_eq_of_injective (RingHom.injective _), hγ_deg, coeff_C_mul, coeff_map,
      Complex.coe_algebraMap, inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr hγ_coeff_k)]
  have hγ_mon_deg : γ_mon.natDegree = k := by
    rw [natDegree_C_mul (inv_ne_zero (Complex.ofReal_ne_zero.mpr hγ_coeff_k)),
      natDegree_map_eq_of_injective (RingHom.injective _), hγ_deg]
  have hyℂ_ann : aeval (shiftEnd ℂ) γ_mon (fun n ↦ (y n : ℂ)) = 0 := by
    ext n; rw [aeval_shiftEnd_apply, hγ_mon_deg]
    have hy_r := congr_fun hy_ann n; rw [aeval_shiftEnd_apply, hγ_deg] at hy_r
    simp only [γ_mon, coeff_C_mul, coeff_map, Complex.coe_algebraMap, Pi.zero_apply]
    have hsum_c : ∑ j ∈ Finset.range (k + 1), (γ.coeff j : ℂ) * (y (n + j) : ℂ) = 0 := by
      exact_mod_cast hy_r
    have hmul_sum : ∑ j ∈ Finset.range (k + 1), (γ.coeff k : ℂ)⁻¹ * (γ.coeff j : ℂ) *
        (y (n + j) : ℂ) =
        (γ.coeff k : ℂ)⁻¹ * ∑ j ∈ Finset.range (k + 1), (γ.coeff j : ℂ) * (y (n + j) : ℂ) := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hmul_sum, hsum_c, mul_zero]
  have hy_tend : Filter.Tendsto y Filter.atTop (nhds 0) := by
    have hinv_nz : (γ.coeff k : ℂ)⁻¹ ≠ 0 := inv_ne_zero (Complex.ofReal_ne_zero.mpr hγ_coeff_k)
    have hyℂ := aeval_shiftEnd_tendsto_zero k γ_mon hγ_mon hγ_mon_deg
      (fun ζ hζ ↦ hγ_roots ζ <| by
        simp only [γ_mon, eval_mul, eval_C, eval_map, ← aeval_def] at hζ
        exact (mul_eq_zero.mp hζ).resolve_left hinv_nz) (fun n ↦ (y n : ℂ)) hyℂ_ann
    simpa [Function.comp_def] using Complex.continuous_re.continuousAt.tendsto.comp hyℂ
  let Y : ℕ → Fin k → ℝ := fun n i ↦ y (n + (i : ℕ))
  have hY0 : Y 0 = x := by ext i; simp [Y, y, gRecSeq_lt k γ x i.isLt]
  have hGN_tend : Filter.Tendsto (fun N ↦ gNormSq G (Y N)) Filter.atTop (nhds 0) := by
    have hlim : Filter.Tendsto (fun N ↦ ∑ i : Fin k, ∑ j : Fin k, G i j * (y (N + i) * y (N + j)))
        Filter.atTop (nhds 0) := by
      rw [show (0 : ℝ) = ∑ _i : Fin k, ∑ _j : Fin k, G _i _j * ((0 : ℝ) * 0) by simp]
      exact tendsto_sum_finset _ fun i _ ↦ tendsto_sum_finset _ fun j _ ↦
        tendsto_const_nhds.mul
          ((hy_tend.comp (tendsto_add_right_atTop i)).mul
            (hy_tend.comp (tendsto_add_right_atTop j)))
    exact hlim.congr fun N ↦ by simp [gNormSq, Y, mul_comm]
  have hstep_energy (n : ℕ) : gNormSq G (Y n) - gNormSq G (Y (n + 1)) =
      (∑ j : Fin (k + 1), μ.coeff j * y (n + (j : ℕ))) ^ 2 +
        (∑ i : Fin (k + 1), δ i * y (n + (i : ℕ))) ^ 2 := by
    let v : Fin (k + 1) → ℝ := fun i ↦ y (n + (i : ℕ))
    have hid_n := hid_real v
    rw [show (fun i : Fin k ↦ v i.succ) = Y (n + 1) by ext i; simp [v, Y, add_assoc, add_comm 1],
      show (fun i : Fin k ↦ v i.castSucc) = Y n by ext i; simp [v, Y]] at hid_n
    have hsum_ann : ∑ i : Fin (k + 1), α.coeff i * v i +
        ∑ j : Fin (k + 1), μ.coeff j * v j = 0 := by
      have hy_r := congr_fun hy_ann n
      rw [aeval_shiftEnd_apply, hγ_deg, ← Fin.sum_univ_eq_sum_range] at hy_r
      simpa [γ, v, add_mul, Finset.sum_add_distrib] using hy_r
    have hL : inner ℝ (∑ i : Fin (k + 1), α.coeff i • v i) (∑ j : Fin (k + 1), μ.coeff j • v j) =
        -(∑ j : Fin (k + 1), μ.coeff j * v j) ^ 2 := by
      simp only [smul_eq_mul, RCLike.inner_apply, conj_trivial]
      rw [eq_neg_of_add_eq_zero_left hsum_ann]; ring
    rw [hL] at hid_n; simp only [smul_eq_mul, Real.norm_eq_abs, sq_abs] at hid_n; linarith
  have htel_sum (N : ℕ) : gNormSq G (Y 0) - gNormSq G (Y N) =
      ∑ n ∈ Finset.range N, ((∑ j : Fin (k + 1), μ.coeff j * y (n + (j : ℕ))) ^ 2 +
        (∑ i : Fin (k + 1), δ i * y (n + (i : ℕ))) ^ 2) := by
    induction N with
    | zero => simp
    | succ N ih => rw [Finset.sum_range_succ, ← ih, ← hstep_energy N]; ring
  have hdot_eq : star x ⬝ᵥ (G *ᵥ x) = gNormSq G (Y 0) := by
    rw [hY0, gNormSq]; simp only [dotProduct, star_trivial, RCLike.inner_apply, conj_trivial]
    refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [Matrix.mulVec, dotProduct, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hG_tail_nn (m : ℕ) : 0 ≤ gNormSq G (Y m) := by
    have ht : Filter.Tendsto (fun N ↦ gNormSq G (Y m) - gNormSq G (Y (m + N)))
        Filter.atTop (nhds (gNormSq G (Y m))) := by
      have h1 : Filter.Tendsto (fun N ↦ gNormSq G (Y m) - gNormSq G (Y (N + m)))
          Filter.atTop (nhds (gNormSq G (Y m) - 0)) :=
        Filter.Tendsto.sub tendsto_const_nhds (hGN_tend.comp (tendsto_add_right_atTop m))
      rw [sub_zero] at h1; exact h1.congr fun N ↦ by rw [add_comm N m]
    refine ge_of_tendsto ht (Filter.Eventually.of_forall fun N ↦ ?_)
    induction N with
    | zero => simp
    | succ N ihN =>
      have hs := hstep_energy (m + N); rw [show m + (N + 1) = m + N + 1 by omega]
      linarith [sq_nonneg (∑ j : Fin (k + 1), μ.coeff j * y (m + N + (j : ℕ))),
        sq_nonneg (∑ i : Fin (k + 1), δ i * y (m + N + (i : ℕ)))]
  rw [hdot_eq]; refine lt_of_le_of_ne (hG_tail_nn 0) (fun h0 ↦ ?_)
  have hterm0 (n : ℕ) : ∑ j : Fin (k + 1), μ.coeff j * y (n + (j : ℕ)) = 0 := by
    have hbd : (∑ j : Fin (k + 1), μ.coeff j * y (n + (j : ℕ))) ^ 2 ≤
        gNormSq G (Y 0) - gNormSq G (Y (n + 1)) := by
      rw [htel_sum (n + 1)]
      let f : ℕ → ℝ := fun m ↦ (∑ j : Fin (k + 1), μ.coeff j * y (m + (j : ℕ))) ^ 2 +
        (∑ i : Fin (k + 1), δ i * y (m + (i : ℕ))) ^ 2
      exact (le_add_of_nonneg_right (sq_nonneg (∑ i : Fin (k + 1), δ i * y (n + (i : ℕ))))).trans
        (Finset.single_le_sum (f := f) (fun _ _ ↦ add_nonneg (sq_nonneg _) (sq_nonneg _))
          (Finset.mem_range.mpr (Nat.lt_succ_self n)))
    exact sq_eq_zero_iff.mp <| le_antisymm (hbd.trans (by linarith [hG_tail_nn (n + 1)]))
      (sq_nonneg _)
  have hμ_ann : aeval (shiftEnd ℝ) μ y = 0 := by
    ext n; rw [aeval_shiftEnd_apply]
    have heq : ∑ j ∈ Finset.range (μ.natDegree + 1), μ.coeff j * y (n + j) =
        ∑ j : Fin (k + 1), μ.coeff j * y (n + (j : ℕ)) := by
      rw [Fin.sum_univ_eq_sum_range (fun j ↦ μ.coeff j * y (n + j))]
      refine Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hμ_deg)) fun j _ hj ↦ ?_
      simp only [Finset.mem_range, not_lt] at hj
      rw [coeff_eq_zero_of_natDegree_lt hj, zero_mul]
    rw [heq, hterm0 n]; rfl
  have hα_ann : aeval (shiftEnd ℝ) α y = 0 := by
    have h := hy_ann; dsimp [γ] at h; rw [map_add, LinearMap.add_apply, hμ_ann, add_zero] at h
    exact h
  obtain ⟨A, B, hAB⟩ := hcop
  have hy0 : y = 0 := by
    have h1 := congr_arg (fun P ↦ aeval (shiftEnd ℝ) P y) hAB
    simp only [map_add, map_mul, map_one, LinearMap.add_apply, mul_apply_eq_comp,
      one_apply_eq_self, hα_ann, hμ_ann, map_zero, add_zero] at h1
    exact h1.symm
  apply hx; ext i; simpa [y, gRecSeq_lt k γ x i.isLt] using congr_fun hy0 (i : ℕ)

private lemma gStability_id_of_diag {k : ℕ} {α μ δPoly : ℝ[X]} {c : ℕ → ℕ → ℝ}
    (hc_def : ∀ p q, c p q = (1 / 2 : ℝ) * (α.coeff p * μ.coeff q + μ.coeff p * α.coeff q) -
      δPoly.coeff p * δPoly.coeff q)
    (hc_diag : ∀ p q : ℕ, p ≤ k → q ≤ k → (p = k ∨ q = k) →
      (if 0 < p ∧ 0 < q then
        -∑ t ∈ Finset.range (min (p - 1) (q - 1) + 1), c (p - 1 - t) (q - 1 - t)
      else 0) = c p q)
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] (v : Fin (k + 1) → H) :
    inner ℝ (∑ i : Fin (k + 1), α.coeff i • v i) (∑ j : Fin (k + 1), μ.coeff j • v j) =
      gNormSq (gStabilityMatrix k c) (fun i : Fin k ↦ v i.succ) -
        gNormSq (gStabilityMatrix k c) (fun i : Fin k ↦ v i.castSucc) +
        ‖∑ i : Fin (k + 1), δPoly.coeff i • v i‖ ^ 2 := by
  rw [gNormSq_diff_telescoping hc_diag v]
  have hLHS : inner ℝ (∑ i : Fin (k + 1), α.coeff i • v i)
      (∑ j : Fin (k + 1), μ.coeff j • v j) = ∑ p : Fin (k + 1), ∑ q : Fin (k + 1),
        ((1 / 2 : ℝ) * (α.coeff p * μ.coeff q + μ.coeff p * α.coeff q)) *
          inner ℝ (v p) (v q) := by
    have hexp : inner ℝ (∑ i : Fin (k + 1), α.coeff i • v i)
        (∑ j : Fin (k + 1), μ.coeff j • v j) = ∑ p : Fin (k + 1), ∑ q : Fin (k + 1),
          (α.coeff p * μ.coeff q) * inner ℝ (v p) (v q) := by
      simp only [sum_inner, inner_sum, inner_smul_left, inner_smul_right, RCLike.conj_to_real,
        Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
    have hcomm : ∑ p : Fin (k + 1), ∑ q : Fin (k + 1),
        (α.coeff p * μ.coeff q) * inner ℝ (v p) (v q) = ∑ p : Fin (k + 1), ∑ q : Fin (k + 1),
          (μ.coeff p * α.coeff q) * inner ℝ (v p) (v q) := by
      rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun q _ ↦ Finset.sum_congr rfl fun p _ ↦ by
        rw [real_inner_comm (v q) (v p)]; ring
    have hsplit : ∑ p : Fin (k + 1), ∑ q : Fin (k + 1),
        ((1 / 2 : ℝ) * (α.coeff p * μ.coeff q + μ.coeff p * α.coeff q)) * inner ℝ (v p) (v q) =
        (1 / 2 : ℝ) * (∑ p : Fin (k + 1), ∑ q : Fin (k + 1),
          (α.coeff p * μ.coeff q) * inner ℝ (v p) (v q)) +
        (1 / 2 : ℝ) * (∑ p : Fin (k + 1), ∑ q : Fin (k + 1),
          (μ.coeff p * α.coeff q) * inner ℝ (v p) (v q)) := by
      simp only [Finset.mul_sum]; rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ by
        rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hexp, hsplit, ← hcomm]; ring
  have hnorm : ‖∑ i : Fin (k + 1), δPoly.coeff i • v i‖ ^ 2 = ∑ p : Fin (k + 1), ∑ q : Fin (k + 1),
      (δPoly.coeff p * δPoly.coeff q) * inner ℝ (v p) (v q) := by
    rw [← real_inner_self_eq_norm_sq]
    simp only [sum_inner, inner_sum, inner_smul_left, inner_smul_right, RCLike.conj_to_real,
      Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by
      rw [real_inner_comm (v _) (v _)]; ring
  rw [hLHS, hnorm, ← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun q _ ↦ by rw [hc_def]; ring

/-- **Dahlquist's $G$-stability theorem:** if $\alpha, \mu \in \mathbb{R}[X]$ have degree at most
$k$ (with $\max(\deg \alpha, \deg \mu) = k$), are coprime, and satisfy
$\mathrm{Re}(\alpha(\zeta) / \mu(\zeta)) > 0$ for all $|\zeta| > 1$, then there exist a symmetric
positive-definite matrix $G \in \mathbb{R}^{k \times k}$ and coefficients
$\delta \in \mathbb{R}^{k+1}$ such that for every real inner product space $H$ and every
$v \in H^{k+1}$,
$$\left\langle \sum_{i=0}^k \alpha_i v_i, \sum_{j=0}^k \mu_j v_j \right\rangle_H =
\|(v_1, \dots, v_k)\|_G^2 - \|(v_0, \dots, v_{k-1})\|_G^2 +
\left\|\sum_{i=0}^k \delta_i v_i\right\|_H^2.$$ -/
theorem dahlquist_g_stability {k : ℕ} {α μ : ℝ[X]} (hα_deg : α.natDegree ≤ k)
    (hμ_deg : μ.natDegree ≤ k) (hdeg_max : α.natDegree = k ∨ μ.natDegree = k)
    (hcop : IsCoprime α μ)
    (hpos : ∀ ζ : ℂ, 1 < ‖ζ‖ → 0 < (aeval ζ α / aeval ζ μ).re) :
    ∃ (G : Matrix (Fin k) (Fin k) ℝ) (δ : Fin (k + 1) → ℝ), G.PosDef ∧
      ∀ {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] (v : Fin (k + 1) → H),
        inner ℝ (∑ i : Fin (k + 1), α.coeff i • v i) (∑ j : Fin (k + 1), μ.coeff j • v j) =
          gNormSq G (fun i : Fin k ↦ v i.succ) - gNormSq G (fun i : Fin k ↦ v i.castSucc) +
            ‖∑ i : Fin (k + 1), δ i • v i‖ ^ 2 := by
  have hμ_ext_nz : ∀ ζ : ℂ, 1 < ‖ζ‖ → aeval ζ μ ≠ 0 := fun ζ hζ h0 ↦ by
    have := hpos ζ hζ; simp [h0] at this
  have hcirc : ∀ θ : ℝ, 0 ≤
      (aeval (Complex.exp (θ * Complex.I)) α *
        star (aeval (Complex.exp (θ * Complex.I)) μ)).re := fun θ ↦ by
    let f : ℝ → ℝ := fun r ↦
      (aeval ((r : ℂ) * Complex.exp (θ * Complex.I)) α *
        star (aeval ((r : ℂ) * Complex.exp (θ * Complex.I)) μ)).re
    have hcont : Continuous f := by
      have hp (P : ℝ[X]) : Continuous (fun r : ℝ ↦
          aeval ((r : ℂ) * Complex.exp (θ * Complex.I)) P) := by
        have h1 : (fun r : ℝ ↦ aeval ((r : ℂ) * Complex.exp (θ * Complex.I)) P) =
            (fun z : ℂ ↦ (P.map (algebraMap ℝ ℂ)).eval z) ∘
              (fun r : ℝ ↦ (r : ℂ) * Complex.exp (θ * Complex.I)) := by
          ext r; rw [Function.comp_apply, eval_map, ← aeval_def]
        rw [h1]; exact (P.map (algebraMap ℝ ℂ)).continuous.comp (by fun_prop)
      exact Complex.continuous_re.comp <| (hp α).mul (continuous_star.comp (hp μ))
    have hseq : ∀ n : ℕ, 0 ≤ f (1 + 1 / ((n : ℝ) + 1)) := fun n ↦ by
      let r : ℝ := 1 + 1 / ((n : ℝ) + 1)
      have hr : 1 < r := lt_add_of_pos_right 1 (by positivity)
      let ζ : ℂ := (r : ℂ) * Complex.exp (θ * Complex.I)
      have hζ_norm : 1 < ‖ζ‖ := by
        simpa [ζ, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith : 0 < r),
          Complex.norm_exp_ofReal_mul_I] using hr
      have hre : 0 < (aeval ζ α / aeval ζ μ).re := hpos ζ hζ_norm
      have hnz : 0 < Complex.normSq (aeval ζ μ) := Complex.normSq_pos.mpr (hμ_ext_nz ζ hζ_norm)
      have hdiv_eq : (aeval ζ α / aeval ζ μ).re =
          (aeval ζ α * star (aeval ζ μ)).re / Complex.normSq (aeval ζ μ) := by
        rw [Complex.div_re, ← add_div]; congr 1; simp
      rw [hdiv_eq] at hre; by_contra! hle
      linarith [div_nonpos_of_nonpos_of_nonneg hle.le hnz.le]
    have hlim1 : Filter.Tendsto (fun n : ℕ ↦ (1 : ℝ) + 1 / ((n : ℝ) + 1))
        Filter.atTop (nhds (1 + 0)) :=
      Filter.Tendsto.add tendsto_const_nhds tendsto_one_div_add_atTop_nhds_zero_nat
    rw [add_zero] at hlim1
    simpa [f] using ge_of_tendsto ((hcont.tendsto 1).comp hlim1) (Filter.Eventually.of_forall hseq)
  obtain ⟨δPoly, hδ_deg, hδ_circ⟩ :=
    Polynomial.exists_real_fejerRiesz_factorization hα_deg hμ_deg hcirc
  let δ : Fin (k + 1) → ℝ := fun i ↦ δPoly.coeff i
  let c : ℕ → ℕ → ℝ := fun p q ↦
    (1 / 2 : ℝ) * (α.coeff p * μ.coeff q + μ.coeff p * α.coeff q) - δPoly.coeff p * δPoly.coeff q
  let G : Matrix (Fin k) (Fin k) ℝ := gStabilityMatrix k c
  have hc_symm : ∀ p q, c p q = c q p := fun p q ↦ by dsimp [c]; ring
  have hc_poly_zero : C (1 / 2 : ℝ) * (α * Polynomial.revPoly k μ + μ * Polynomial.revPoly k α) -
      δPoly * Polynomial.revPoly k δPoly = 0 := by
    let Z : ℝ[X] := C (1 / 2 : ℝ) * (α * Polynomial.revPoly k μ + μ * Polynomial.revPoly k α) -
      δPoly * Polynomial.revPoly k δPoly
    have hZ_eval : ∀ θ : ℝ, aeval (Complex.exp (θ * Complex.I)) Z = 0 := fun θ ↦ by
      have hmul : Complex.exp (-(k : ℂ) * θ * Complex.I) *
          aeval (Complex.exp (θ * Complex.I)) Z = 0 := by
        dsimp [Z]; rw [map_sub, mul_sub, Polynomial.exp_phase_symm_form k α μ hα_deg hμ_deg θ,
          Polynomial.aeval_mul_revPoly_exp_I k δPoly hδ_deg θ, ← Complex.ofReal_sub,
          hδ_circ θ, sub_self, Complex.ofReal_zero]
      exact (mul_eq_zero.mp hmul).resolve_left (Complex.exp_ne_zero _)
    have hZℂ : Z.map (algebraMap ℝ ℂ) = 0 := by
      refine Polynomial.eq_zero_of_infinite_isRoot _
        (((Set.Ioo_infinite zero_lt_one).image
          (Polynomial.injOn_exp_Ioo 0 |>.mono (by simp))).mono ?_)
      rintro _ ⟨θ, _, rfl⟩
      rw [Set.mem_ofPred_eq, IsRoot.def, eval_map, ← aeval_def]; exact hZ_eval θ
    exact Polynomial.map_injective (algebraMap ℝ ℂ) (RingHom.injective _)
      (by rw [Polynomial.map_zero]; exact hZℂ)
  have hc_diag_sum : ∀ d : ℤ, ∑ p ∈ Finset.range (k + 1), ∑ q ∈ Finset.range (k + 1),
      (if (p : ℤ) - (q : ℤ) = d then c p q else 0) = 0 := fun d ↦ by
    by_cases hd : -(k : ℤ) ≤ d
    · have hZ := congr_arg (fun P : ℝ[X] ↦ P.coeff (d + k).toNat) hc_poly_zero
      rw [coeff_zero, coeff_sub, coeff_C_mul, coeff_add,
        ← Polynomial.sum_diag_coeff_eq_coeff_mul_revPoly hα_deg hd,
        ← Polynomial.sum_diag_coeff_eq_coeff_mul_revPoly hμ_deg hd,
        ← Polynomial.sum_diag_coeff_eq_coeff_mul_revPoly hδ_deg hd] at hZ
      refine Eq.trans ?_ hZ
      rw [← Finset.sum_add_distrib, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [← Finset.sum_add_distrib, Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun q _ ↦ by split_ifs <;> simp [c]
    · exact Finset.sum_eq_zero fun p hp ↦ Finset.sum_eq_zero fun q hq ↦ by
        have := Nat.lt_succ_iff.mp (Finset.mem_range.mp hp)
        have := Nat.lt_succ_iff.mp (Finset.mem_range.mp hq); rw [ite_eq_right (by omega)]
  have hc_diag : ∀ p q : ℕ, p ≤ k → q ≤ k → (p = k ∨ q = k) →
      (if 0 < p ∧ 0 < q then
        -∑ t ∈ Finset.range (min (p - 1) (q - 1) + 1), c (p - 1 - t) (q - 1 - t)
      else 0) = c p q := fun p q hp hq hpq_k ↦ by
    have hsum := hc_diag_sum ((p : ℤ) - (q : ℤ))
    have hrew : ∑ i ∈ Finset.range (k + 1), ∑ j ∈ Finset.range (k + 1),
        (if (i : ℤ) - (j : ℤ) = (p : ℤ) - (q : ℤ) then c i j else 0) =
        ∑ s ∈ Finset.range (min p q + 1), c (p - s) (q - s) := by
      have hinner : ∀ i ∈ Finset.range (k + 1),
          (∑ j ∈ Finset.range (k + 1),
            if (i : ℤ) - (j : ℤ) = (p : ℤ) - (q : ℤ) then c i j else 0) =
            if i ≤ p ∧ p - i ≤ min p q then c i (q - (p - i)) else 0 := fun i hi ↦ by
        have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        by_cases hip : i ≤ p ∧ p - i ≤ min p q
        · rw [ite_eq_left hip, Finset.sum_eq_single (q - (p - i))]
          · rw [ite_eq_left (by omega)]
          · intro _ _ _; rw [ite_eq_right (by omega)]
          · intro hmem; exact False.elim (hmem (Finset.mem_range.mpr (by omega)))
        · rw [ite_eq_right hip]; exact Finset.sum_eq_zero fun j hj ↦ by
            have := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj); rw [ite_eq_right (by omega)]
      rw [Finset.sum_congr rfl hinner, ← Finset.sum_filter]; symm
      refine Finset.sum_bij (fun s _ ↦ p - s) ?_ ?_ ?_ ?_
      · intro s hs; have := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
        exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by omega, by omega⟩
      · intro s₁ hs₁ s₂ hs₂ _; have := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs₁)
        have := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs₂); omega
      · intro i hi; obtain ⟨_, hip, hmin⟩ := Finset.mem_filter.mp hi
        exact ⟨p - i, Finset.mem_range.mpr (by omega), by omega⟩
      · intro s hs; have := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
        rw [Nat.sub_sub_self (by omega)]
    rw [hrew] at hsum
    by_cases hpos_pq : 0 < p ∧ 0 < q
    · rw [ite_eq_left hpos_pq]
      rw [show min p q = min (p - 1) (q - 1) + 1 by omega, Finset.sum_range_succ'] at hsum
      simp only [Nat.sub_zero] at hsum
      have heq : ∑ x ∈ Finset.range (min (p - 1) (q - 1) + 1), c (p - (x + 1)) (q - (x + 1)) =
          ∑ t ∈ Finset.range (min (p - 1) (q - 1) + 1), c (p - 1 - t) (q - 1 - t) :=
        Finset.sum_congr rfl fun t _ ↦ by rw [Nat.sub_sub p 1 t, Nat.sub_sub q 1 t, add_comm 1 t]
      rw [heq] at hsum; linarith
    · rw [ite_eq_right hpos_pq]
      rw [show min p q = 0 by omega, zero_add, Finset.sum_range_one] at hsum; simpa using hsum.symm
  refine ⟨G, δ, ?_, fun v ↦ gStability_id_of_diag (fun _ _ ↦ rfl) hc_diag v⟩
  exact gStability_posDef_core hα_deg hμ_deg hdeg_max hcop hpos hcirc
    (gStabilityMatrix_symm hc_symm) (fun v ↦ gStability_id_of_diag (fun _ _ ↦ rfl) hc_diag v)

end DahlquistGStability

section ImplicitDiscreteGronwall

/-- **Implicit discrete Grönwall lemma with dissipation sum (finite-horizon uniform form):**
if $(1 - a_m) E_{m+1} + D_m \le (1 + b_m) E_m + r_m$ holds for all $m \in [n_0, N)$ with
$0 \le a_m < 1$, $0 \le a_m + b_m$, $0 \le D_m$, $0 \le r_m$, and $0 \le E_{n_0}$, then for every
$n \in [n_0, N]$,
$$E_n + \sum_{j \in [n_0, n)} D_j \le
  \left(E_{n_0} + \sum_{j \in [n_0, N)} \frac{r_j}{1 - a_j}\right)
  \exp\!\left(\sum_{j \in [n_0, N)} \frac{a_j + b_j}{1 - a_j}\right).$$ -/
theorem discrete_gronwall_dissipation_implicit_Icc {n₀ N : ℕ} {E D a b r : ℕ → ℝ}
    (hE0 : 0 ≤ E n₀) (ha0 : ∀ m ∈ Finset.Ico n₀ N, 0 ≤ a m)
    (ha1 : ∀ m ∈ Finset.Ico n₀ N, a m < 1) (hab : ∀ m ∈ Finset.Ico n₀ N, 0 ≤ a m + b m)
    (hD : ∀ m ∈ Finset.Ico n₀ N, 0 ≤ D m) (hr : ∀ m ∈ Finset.Ico n₀ N, 0 ≤ r m)
    (hstep : ∀ m ∈ Finset.Ico n₀ N, (1 - a m) * E (m + 1) + D m ≤ (1 + b m) * E m + r m) :
    ∀ n ∈ Set.Icc n₀ N, E n + ∑ j ∈ Finset.Ico n₀ n, D j ≤
      (E n₀ + ∑ j ∈ Finset.Ico n₀ N, r j / (1 - a j)) *
        Real.exp (∑ j ∈ Finset.Ico n₀ N, (a j + b j) / (1 - a j)) := by
  let S : ℕ → ℝ := fun m ↦ E m + ∑ j ∈ Finset.Ico n₀ m, D j
  let c : ℕ → ℝ := fun m ↦ if m ∈ Finset.Ico n₀ N then (a m + b m) / (1 - a m) else 0
  let ρ : ℕ → ℝ := fun m ↦ if m ∈ Finset.Ico n₀ N then r m / (1 - a m) else 0
  have hS0 : 0 ≤ S n₀ := by simpa [S] using hE0
  have hc0 : ∀ m ≥ n₀, 0 ≤ c m := fun m _ ↦ by
    dsimp [c]; split_ifs with hm
    · exact div_nonneg (hab m hm) (sub_pos.mpr (ha1 m hm)).le
    · exact le_rfl
  have hρ0 : ∀ m ≥ n₀, 0 ≤ ρ m := fun m _ ↦ by
    dsimp [ρ]; split_ifs with hm
    · exact div_nonneg (hr m hm) (sub_pos.mpr (ha1 m hm)).le
    · exact le_rfl
  have hS_step : ∀ m ≥ n₀, m < N → S (m + 1) ≤ (1 + c m) * S m + ρ m := fun m hm hlt ↦ by
    have hm_mem : m ∈ Finset.Ico n₀ N := Finset.mem_Ico.mpr ⟨hm, hlt⟩
    have h1a_pos : 0 < 1 - a m := sub_pos.mpr (ha1 m hm_mem)
    have h1a_le : 1 - a m ≤ 1 := by linarith [ha0 m hm_mem]
    have hsum_nn : 0 ≤ ∑ j ∈ Finset.Ico n₀ m, D j := Finset.sum_nonneg fun j hj ↦
      hD j (Finset.mem_Ico.mpr ⟨(Finset.mem_Ico.mp hj).1, (Finset.mem_Ico.mp hj).2.trans hlt⟩)
    have hdiv : E (m + 1) + D m / (1 - a m) ≤ (1 + c m) * E m + r m / (1 - a m) := by
      have hfrac : (1 + b m) / (1 - a m) = 1 + c m := by
        simp only [c, ite_eq_left hm_mem]; field_simp [h1a_pos.ne']; ring
      rw [← hfrac]
      calc E (m + 1) + D m / (1 - a m)
          = ((1 - a m) * E (m + 1) + D m) / (1 - a m) := by field_simp [h1a_pos.ne']
        _ ≤ ((1 + b m) * E m + r m) / (1 - a m) :=
            div_le_div_of_nonneg_right (hstep m hm_mem) h1a_pos.le
        _ = ((1 + b m) / (1 - a m)) * E m + r m / (1 - a m) := by ring
    have hDm : D m ≤ D m / (1 - a m) := le_div_self (hD m hm_mem) h1a_pos h1a_le
    have hsum_le : ∑ j ∈ Finset.Ico n₀ m, D j ≤ (1 + c m) * ∑ j ∈ Finset.Ico n₀ m, D j :=
      le_mul_of_one_le_left hsum_nn (by linarith [hc0 m hm])
    calc S (m + 1) = E (m + 1) + D m + ∑ j ∈ Finset.Ico n₀ m, D j := by
          simp only [S, Finset.sum_Ico_succ_top hm]; ring
      _ ≤ (1 + c m) * E m + ρ m + (1 + c m) * ∑ j ∈ Finset.Ico n₀ m, D j := by
          simp only [ρ, ite_eq_left hm_mem]; linarith
      _ = (1 + c m) * S m + ρ m := by dsimp [S]; ring
  have hS_bound : ∀ n ∈ Set.Icc n₀ N,
      S n ≤ (S n₀ + ∑ j ∈ Finset.Ico n₀ n, ρ j) * Real.exp (∑ j ∈ Finset.Ico n₀ n, c j) := by
    intro n hn; induction n, hn.1 using Nat.le_induction with
    | base => simp
    | succ m hm ih =>
      have ih' := ih ⟨hm, (Nat.le_succ m).trans hn.2⟩
      have hst := hS_step m hm hn.2
      have h1c_pos : 0 ≤ 1 + c m := by linarith [hc0 m hm]
      have hexp_le : 1 + c m ≤ Real.exp (c m) := by linarith [Real.add_one_le_exp (c m)]
      have hrhs_nn : 0 ≤ S n₀ + ∑ j ∈ Finset.Ico n₀ m, ρ j :=
        add_nonneg hS0 (Finset.sum_nonneg fun j hj ↦ hρ0 j (Finset.mem_Ico.mp hj).1)
      have hρ_le : ρ m ≤ ρ m * Real.exp (∑ j ∈ Finset.Ico n₀ (m + 1), c j) :=
        le_mul_of_one_le_right (hρ0 m hm) (Real.one_le_exp
          (Finset.sum_nonneg fun j hj ↦ hc0 j (Finset.mem_Ico.mp hj).1))
      calc S (m + 1) ≤ (1 + c m) * S m + ρ m := hst
        _ ≤ (1 + c m) * ((S n₀ + ∑ j ∈ Finset.Ico n₀ m, ρ j) *
              Real.exp (∑ j ∈ Finset.Ico n₀ m, c j)) + ρ m := by gcongr
        _ ≤ Real.exp (c m) * ((S n₀ + ∑ j ∈ Finset.Ico n₀ m, ρ j) *
              Real.exp (∑ j ∈ Finset.Ico n₀ m, c j)) +
              ρ m * Real.exp (∑ j ∈ Finset.Ico n₀ (m + 1), c j) := by gcongr
        _ = (S n₀ + ∑ j ∈ Finset.Ico n₀ (m + 1), ρ j) *
              Real.exp (∑ j ∈ Finset.Ico n₀ (m + 1), c j) := by
            rw [Finset.sum_Ico_succ_top hm, Finset.sum_Ico_succ_top hm, Real.exp_add]; ring
  intro n hn
  have h1 := hS_bound n hn
  have hsub : Finset.Ico n₀ n ⊆ Finset.Ico n₀ N := Finset.Ico_subset_Ico_right hn.2
  have hρ_sum : ∑ j ∈ Finset.Ico n₀ n, ρ j ≤ ∑ j ∈ Finset.Ico n₀ N, r j / (1 - a j) :=
    (Finset.sum_le_sum_of_subset_of_nonneg hsub fun j hj _ ↦
      hρ0 j (Finset.mem_Ico.mp hj).1).trans_eq (Finset.sum_congr rfl fun j hj ↦ ite_eq_left hj)
  have hc_sum : ∑ j ∈ Finset.Ico n₀ n, c j ≤ ∑ j ∈ Finset.Ico n₀ N, (a j + b j) / (1 - a j) :=
    (Finset.sum_le_sum_of_subset_of_nonneg hsub fun j hj _ ↦
      hc0 j (Finset.mem_Ico.mp hj).1).trans_eq (Finset.sum_congr rfl fun j hj ↦ ite_eq_left hj)
  have hSn₀ : S n₀ = E n₀ := by simp [S]
  have hbase_N_nn : 0 ≤ E n₀ + ∑ j ∈ Finset.Ico n₀ N, r j / (1 - a j) :=
    add_nonneg hE0 (Finset.sum_nonneg fun j hj ↦
      div_nonneg (hr j hj) (sub_pos.mpr (ha1 j hj)).le)
  rw [hSn₀] at h1
  exact h1.trans <| mul_le_mul (add_le_add_right hρ_sum (E n₀)) (Real.exp_le_exp.mpr hc_sum)
    (Real.exp_pos _).le hbase_N_nn

/-- **Implicit discrete Grönwall lemma with dissipation sum (pointwise form):**
if $(1 - a_m) E_{m+1} + D_m \le (1 + b_m) E_m + r_m$ holds for all $m \ge n_0$ with
$0 \le a_m < 1$, $0 \le a_m + b_m$, $0 \le D_m$, $0 \le r_m$, and $0 \le E_{n_0}$, then for every
$n \ge n_0$,
$$E_n + \sum_{j \in [n_0, n)} D_j \le
  \left(E_{n_0} + \sum_{j \in [n_0, n)} \frac{r_j}{1 - a_j}\right)
  \exp\!\left(\sum_{j \in [n_0, n)} \frac{a_j + b_j}{1 - a_j}\right).$$ -/
theorem discrete_gronwall_dissipation_implicit {n₀ : ℕ} {E D a b r : ℕ → ℝ}
    (hE0 : 0 ≤ E n₀) (ha0 : ∀ m ≥ n₀, 0 ≤ a m) (ha1 : ∀ m ≥ n₀, a m < 1)
    (hab : ∀ m ≥ n₀, 0 ≤ a m + b m) (hD : ∀ m ≥ n₀, 0 ≤ D m) (hr : ∀ m ≥ n₀, 0 ≤ r m)
    (hstep : ∀ m ≥ n₀, (1 - a m) * E (m + 1) + D m ≤ (1 + b m) * E m + r m)
    {n : ℕ} (hn : n₀ ≤ n) :
    E n + ∑ j ∈ Finset.Ico n₀ n, D j ≤
      (E n₀ + ∑ j ∈ Finset.Ico n₀ n, r j / (1 - a j)) *
        Real.exp (∑ j ∈ Finset.Ico n₀ n, (a j + b j) / (1 - a j)) :=
  discrete_gronwall_dissipation_implicit_Icc hE0
    (fun m hm ↦ ha0 m (Finset.mem_Ico.mp hm).1) (fun m hm ↦ ha1 m (Finset.mem_Ico.mp hm).1)
    (fun m hm ↦ hab m (Finset.mem_Ico.mp hm).1) (fun m hm ↦ hD m (Finset.mem_Ico.mp hm).1)
    (fun m hm ↦ hr m (Finset.mem_Ico.mp hm).1) (fun m hm ↦ hstep m (Finset.mem_Ico.mp hm).1)
    n ⟨hn, le_rfl⟩

/-- **Quarteroni's cumulative implicit discrete Grönwall lemma:** if for all $n \le N$,
$y_n + \Delta t \sum_{k=0}^n h_k \le B + \Delta t \sum_{k=0}^n (g_k y_k + f_k)$ with
$\Delta t \ge 0$, $y_k, h_k, g_k, f_k \ge 0$, $\Delta t g_k < 1$,
$(1 - \Delta t g_k)^{-1} \le \sigma$, and $\Delta t \sum_{k=0}^N g_k \le M$, then for all $n \le N$,
$$y_n + \Delta t \sum_{k=0}^n h_k \le
  \exp(\sigma M) \left(B + \Delta t \sum_{k=0}^n f_k\right).$$ -/
theorem discrete_gronwall_cumulative_implicit {N : ℕ} {Δt B σ M : ℝ} {y h g f : ℕ → ℝ}
    (hΔt : 0 ≤ Δt) (hy : ∀ k ≤ N, 0 ≤ y k) (hh : ∀ k ≤ N, 0 ≤ h k)
    (hg : ∀ k ≤ N, 0 ≤ g k) (hf : ∀ k ≤ N, 0 ≤ f k)
    (hsmall : ∀ k ≤ N, Δt * g k < 1) (hσ : ∀ k ≤ N, (1 - Δt * g k)⁻¹ ≤ σ)
    (hM : Δt * ∑ k ∈ Finset.range (N + 1), g k ≤ M)
    (hineq : ∀ n ≤ N, y n + Δt * ∑ k ∈ Finset.range (n + 1), h k ≤
      B + Δt * ∑ k ∈ Finset.range (n + 1), (g k * y k + f k)) :
    ∀ n ≤ N, y n + Δt * ∑ k ∈ Finset.range (n + 1), h k ≤
      Real.exp (σ * M) * (B + Δt * ∑ k ∈ Finset.range (n + 1), f k) := by
  let u : ℕ → ℝ := fun k ↦ (1 - Δt * g k)⁻¹
  let P : ℕ → ℝ := fun n ↦ ∏ k ∈ Finset.range (n + 1), u k
  let F : ℕ → ℝ := fun n ↦ B + Δt * ∑ k ∈ Finset.range (n + 1), f k
  let H : ℕ → ℝ := fun n ↦ Δt * ∑ k ∈ Finset.range (n + 1), h k
  have hu_pos : ∀ k ≤ N, 0 < u k := fun k hk ↦ inv_pos.mpr (sub_pos.mpr (hsmall k hk))
  have hP_pos : ∀ n ≤ N, 0 < P n := fun n hn ↦
    Finset.prod_pos fun k hk ↦ hu_pos k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk) |>.trans hn)
  have hH_nn : ∀ n ≤ N, 0 ≤ H n := fun n hn ↦ mul_nonneg hΔt
    (Finset.sum_nonneg fun k hk ↦ hh k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk) |>.trans hn))
  have hF0 : 0 ≤ F 0 := by
    have h0 := hineq 0 (Nat.zero_le N)
    have hy0 : 0 ≤ (1 - Δt * g 0) * y 0 :=
      mul_nonneg (sub_pos.mpr (hsmall 0 (Nat.zero_le N))).le (hy 0 (Nat.zero_le N))
    simp only [F, zero_add, Finset.sum_range_one] at h0 ⊢
    linarith [mul_nonneg hΔt (hh 0 (Nat.zero_le N))]
  have hF_mono : ∀ {m n : ℕ}, m ≤ n → n ≤ N → F m ≤ F n := fun hmn hn ↦
    add_le_add_right (mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.succ_le_succ hmn))
        fun k hk _ ↦ hf k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk) |>.trans hn)) hΔt) B
  have htel : ∀ n ≤ N, 1 + ∑ k ∈ Finset.range n, (Δt * g k) * P k = ∏ j ∈ Finset.range n, u j := by
    intro n _; induction n with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, ← add_assoc, ih (Nat.le_of_succ_le ‹_›), Finset.prod_range_succ]
      have hPm : P m = (∏ j ∈ Finset.range m, u j) * u m := Finset.prod_range_succ u m
      have hne : 1 - Δt * g m ≠ 0 := (sub_pos.mpr (hsmall m (by omega))).ne'
      have hu_eq : 1 + (Δt * g m) * u m = u m := by dsimp [u]; field_simp [hne]; ring
      rw [hPm, show (∏ j ∈ Finset.range m, u j) + Δt * g m * ((∏ j ∈ Finset.range m, u j) * u m) =
        (∏ j ∈ Finset.range m, u j) * (1 + (Δt * g m) * u m) by ring, hu_eq]
  have hmain : ∀ n ≤ N, y n + H n ≤ P n * F n := by
    intro n hn; induction n using Nat.strong_induction_on with
    | ind n ih =>
      have hin := hineq n hn
      have hsplit : B + Δt * ∑ k ∈ Finset.range (n + 1), (g k * y k + f k) =
          F n + Δt * g n * y n + ∑ k ∈ Finset.range n, (Δt * g k) * y k := by
        simp only [F, Finset.sum_add_distrib, mul_add, Finset.sum_range_succ, Finset.mul_sum,
          mul_assoc]; ring
      have hsum_le : ∑ k ∈ Finset.range n, (Δt * g k) * y k ≤
          F n * ∑ k ∈ Finset.range n, (Δt * g k) * P k := by
        rw [Finset.mul_sum]; refine Finset.sum_le_sum fun k hk ↦ ?_
        have hkn : k < n := Finset.mem_range.mp hk
        have hkN : k ≤ N := hkn.le.trans hn
        have hyk : y k ≤ P k * F n := (le_add_of_nonneg_right (hH_nn k hkN)).trans <|
          (ih k hkn hkN).trans (mul_le_mul_of_nonneg_left (hF_mono hkn.le hn) (hP_pos k hkN).le)
        exact (mul_le_mul_of_nonneg_left hyk (mul_nonneg hΔt (hg k hkN))).trans_eq (by ring)
      have h1n_pos : 0 < 1 - Δt * g n := sub_pos.mpr (hsmall n hn)
      have hmul_lhs : (1 - Δt * g n) * (y n + H n) ≤
          F n * (1 + ∑ k ∈ Finset.range n, (Δt * g k) * P k) := by
        have : (1 - Δt * g n) * (y n + H n) ≤ (1 - Δt * g n) * y n + H n := by
          nlinarith [hH_nn n hn, mul_nonneg hΔt (hg n hn)]
        linarith [hin, hsplit, hsum_le]
      rw [htel n hn] at hmul_lhs
      calc y n + H n = u n * ((1 - Δt * g n) * (y n + H n)) := by
            dsimp [u]; field_simp [h1n_pos.ne']
        _ ≤ u n * (F n * ∏ j ∈ Finset.range n, u j) :=
            mul_le_mul_of_nonneg_left hmul_lhs (hu_pos n hn).le
        _ = P n * F n := by dsimp [P]; rw [Finset.prod_range_succ]; ring
  have hσ_nn : 0 ≤ σ := (hu_pos 0 (Nat.zero_le N)).le.trans (hσ 0 (Nat.zero_le N))
  have hu_exp : ∀ k ≤ N, u k ≤ Real.exp (σ * (Δt * g k)) := fun k hk ↦ by
    have h1k_pos : 0 < 1 - Δt * g k := sub_pos.mpr (hsmall k hk)
    have hgk_nn : 0 ≤ Δt * g k := mul_nonneg hΔt (hg k hk)
    calc u k = 1 + (Δt * g k) * u k := by dsimp [u]; field_simp [h1k_pos.ne']; ring
      _ ≤ 1 + (Δt * g k) * σ := by gcongr; exact hσ k hk
      _ = σ * (Δt * g k) + 1 := by ring
      _ ≤ Real.exp (σ * (Δt * g k)) := Real.add_one_le_exp _
  intro n hn
  have hPn : P n ≤ Real.exp (σ * M) := by
    have hprod_le : ∀ m ≤ N + 1,
        ∏ k ∈ Finset.range m, u k ≤ ∏ k ∈ Finset.range m, Real.exp (σ * (Δt * g k)) := by
      intro m hm; induction m with
      | zero => simp
      | succ m ih =>
        rw [Finset.prod_range_succ, Finset.prod_range_succ]
        exact mul_le_mul (ih (Nat.le_of_succ_le hm)) (hu_exp m (by omega)) (hu_pos m (by omega)).le
          (Finset.prod_nonneg fun _ _ ↦ (Real.exp_pos _).le)
    refine (hprod_le (n + 1) (by omega)).trans ((Real.exp_sum _ _).symm.trans_le ?_)
    refine Real.exp_le_exp.mpr ?_; rw [← Finset.mul_sum, ← Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.succ_le_succ hn))
        fun k hk _ ↦ hg k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))) hΔt).trans hM) hσ_nn
  exact (hmain n hn).trans (mul_le_mul_of_nonneg_right hPn (hF0.trans (hF_mono (Nat.zero_le n) hn)))

end ImplicitDiscreteGronwall

section GStabilityWitnesses

/-- Positive non-vacuity witness on $\mathbb{R}$ for Dahlquist's $G$-stability theorem: the
$\mathrm{BDF}1$ pair $\alpha(\zeta) = \zeta - 1$, $\mu(\zeta) = \zeta$ ($k = 1$) satisfies all
hypotheses and admits a positive-definite $G$ and $\delta$ verifying the $G$-stability identity. -/
theorem exists_gStability_witness_bdf1 :
    ∃ (G : Matrix (Fin 1) (Fin 1) ℝ) (δ : Fin 2 → ℝ), G.PosDef ∧
      ∀ (v : Fin 2 → ℝ), inner ℝ (∑ i : Fin 2, (X - 1 : ℝ[X]).coeff i • v i)
          (∑ j : Fin 2, (X : ℝ[X]).coeff j • v j) =
        gNormSq G (fun i : Fin 1 ↦ v i.succ) - gNormSq G (fun i : Fin 1 ↦ v i.castSucc) +
          ‖∑ i : Fin 2, δ i • v i‖ ^ 2 := by
  have hpos : ∀ ζ : ℂ, 1 < ‖ζ‖ → 0 < (aeval ζ (X - 1 : ℝ[X]) / aeval ζ (X : ℝ[X])).re := by
    intro ζ hζ; have hζ0 : ζ ≠ 0 := norm_pos_iff.mp (by linarith)
    rw [show aeval ζ (X - 1 : ℝ[X]) / aeval ζ (X : ℝ[X]) = 1 - ζ⁻¹ by simp [sub_div, div_self hζ0],
      Complex.sub_re, Complex.one_re, Complex.inv_re, sub_pos,
      div_lt_one (Complex.normSq_pos.mpr hζ0), Complex.normSq_eq_norm_sq]
    nlinarith [Complex.re_le_norm ζ]
  obtain ⟨G, δ, hG, hid⟩ := dahlquist_g_stability (by compute_degree!) (by compute_degree!)
    (Or.inr (by compute_degree!)) ⟨-1, 1, by ring⟩ hpos
  exact ⟨G, δ, hG, fun v ↦ hid v⟩

/-- Negative sharpness witness on $\mathbb{R}$: dropping the exterior positive-real condition
$\mathrm{Re}(\alpha(\zeta)/\mu(\zeta)) > 0$ on $|\zeta| > 1$ for $\alpha(\zeta) = -(\zeta - 1)$,
$\mu(\zeta) = \zeta$ ($k = 1$) refutes existence of a positive-definite $G$ and $\delta \in
\mathbb{R}^2$ satisfying the $G$-stability identity. -/
theorem not_exists_posDef_gStability_of_neg_bdf1 :
    ¬ ∃ (G : Matrix (Fin 1) (Fin 1) ℝ) (δ : Fin 2 → ℝ), G.PosDef ∧
      ∀ (v : Fin 2 → ℝ), inner ℝ (∑ i : Fin 2, (-(X - 1) : ℝ[X]).coeff i • v i)
          (∑ j : Fin 2, (X : ℝ[X]).coeff j • v j) =
        gNormSq G (fun i : Fin 1 ↦ v i.succ) - gNormSq G (fun i : Fin 1 ↦ v i.castSucc) +
          ‖∑ i : Fin 2, δ i • v i‖ ^ 2 := by
  rintro ⟨G, δ, hG, hid⟩
  have hv := hid ![0, 1]; simp [Fin.sum_univ_two, gNormSq, coeff_one] at hv
  linarith [hG.diag_pos (i := 0), sq_nonneg (δ 1)]

end GStabilityWitnesses

end LinearMultistep
