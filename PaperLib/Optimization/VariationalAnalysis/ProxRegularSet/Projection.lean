module

public import PaperLib.Optimization.VariationalAnalysis.ProxRegularSet.Basic

import Mathlib.Analysis.Calculus.FDeriv.Basic

/-!
# Borwein–Preiss Variational Principle and Tubular Projection Theory

Hilbert-space Borwein–Preiss quadratic variational principle and tubular projection regularity for
subsets with $(1/\rho)$-hypomonotone truncated proximal normal maps and uniformly
$\rho$-prox-regular sets, without finite-dimensional or properness assumptions
(`PaperLib.Optimization` namespace):

1. **Hilbert-space Borwein–Preiss quadratic variational principle**
   (`PaperLib.Optimization.exists_perturbed_metricProjSet_hilbert`): for any nonempty closed
   `S ⊆ H`, `w : H`, and `ε > 0`, recursive quadratic perturbations with dyadic weights
   `λ_n = 2^{-(n + 1)}` and Hilbert completing-the-square produce `z'` within `ε` of `w` and a
   nearest point `p ∈ Metric.metricProjSet S z'` with `‖w - p‖ < Metric.infDist w S + ε`.
2. **Convexity at `ρ = ⊤`**
   (`PaperLib.Optimization.IsUniformlyProxRegular.top_iff_convex`): a closed set `S` in a
   complete real inner product space is `⊤`-uniformly prox-regular if and only if it is convex.
3. **Tubular projection regularity under `(ρ⁻¹).toReal`-hypomonotonicity**: for nonempty closed `S`
   and `0 < ρ : ℝ≥0∞` whose truncated proximal normal map `N^P(S; ·) ∩ closedBall 0 1` is
   `(ρ⁻¹).toReal`-hypomonotone, every point `w` with `ENNReal.ofReal (Metric.infDist w S) < ρ`
   admits a unique nearest point (`w ∈ Metric.unpSet S`) with `w - π_S(w) ∈ N^P(S; π_S(w))`,
   `Metric.nearestPointProj S` is `(1 - (ρ⁻¹).toReal * θ)⁻¹`-Lipschitz on
   `{w | Metric.infDist w S ≤ θ}` whenever `ENNReal.ofReal θ < ρ`, and `y ↦ Metric.infDist y S ^ 2`
   has Fréchet derivative `(2 : ℝ) • innerSL ℝ (w - Metric.nearestPointProj S w)` at `w`.
4. **Corollaries for uniformly prox-regular sets**: specialization of uniqueness, proximal normal
   inclusion, tubular Lipschitz regularity, squared-distance Fréchet differentiability, and exact
   proximal-ray projection `Metric.metricProjSet S (x + v) = {x}` to `IsUniformlyProxRegular S ρ`.

## Main declarations

- `PaperLib.Optimization.exists_perturbed_metricProjSet_hilbert`.
- `PaperLib.Optimization.IsUniformlyProxRegular.convex_of_top`,
  `PaperLib.Optimization.IsUniformlyProxRegular.top_iff_convex`.
- `PaperLib.Optimization.norm_sub_le_of_mem_metricProjSet_of_hypomonotone`,
  `PaperLib.Optimization.mem_unpSet_of_infDist_lt_of_hypomonotone`,
  `PaperLib.Optimization.sub_nearestPointProj_mem_proximalNormalCone_of_hypomonotone`,
  `PaperLib.Optimization.norm_nearestPointProj_sub_le_of_hypomonotone`,
  `PaperLib.Optimization.lipschitzOnWith_nearestPointProj_of_hypomonotone`,
  `PaperLib.Optimization.hasFDerivAt_infDist_sq_of_hypomonotone`.
- `PaperLib.Optimization.IsUniformlyProxRegular.mem_unpSet_of_infDist_lt`,
  `PaperLib.Optimization.IsUniformlyProxRegular.sub_nearestPointProj_mem_proximalNormalCone`,
  `PaperLib.Optimization.IsUniformlyProxRegular.norm_nearestPointProj_sub_le`,
  `PaperLib.Optimization.IsUniformlyProxRegular.lipschitzOnWith_nearestPointProj`,
  `PaperLib.Optimization.IsUniformlyProxRegular.hasFDerivAt_infDist_sq`,
  `PaperLib.Optimization.IsUniformlyProxRegular.metricProjSet_add_eq_singleton`,
  `PaperLib.Optimization.IsUniformlyProxRegular.nearestPointProj_add_eq_self`.

## References

* Emilio Vilches, *Well-posedness for integro-differential sweeping processes of Volterra type*,
  arXiv:2404.07279 (2024) (source licensed under CC BY 4.0).
-/

public section

open Filter Set
open scoped ENNReal NNReal InnerProductSpace Topology

namespace PaperLib.Optimization

section BorweinPreissHilbert

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

private lemma tsum_dyadic_half :
    Summable (fun k : ℕ ↦ (1 / 2 : ℝ) ^ (k + 1)) ∧
      ∑' k : ℕ, (1 / 2 : ℝ) ^ (k + 1) = 1 := by
  have hpow : (fun k : ℕ ↦ (1 / 2 : ℝ) ^ (k + 1)) =
      fun k : ℕ ↦ (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ k := by
    ext k
    rw [pow_succ']
  rw [hpow]
  refine ⟨summable_geometric_two.mul_left (1 / 2), ?_⟩
  rw [tsum_mul_left, tsum_geometric_two]
  norm_num

private lemma hilbert_complete_square_tsum {v : ℕ → H} {B α : ℝ} (hα : 0 < α)
    (hB : ∀ k, ‖v k‖ ≤ B) (w : H) :
    let lam : ℕ → ℝ := fun k ↦ (1 / 2 : ℝ) ^ (k + 1)
    let c : H := ∑' k : ℕ, lam k • v k
    let z' : H := (1 + α)⁻¹ • (w + α • c)
    Summable (fun k ↦ lam k • v k) ∧
      (∀ y : H, Summable (fun k ↦ lam k * ‖y - v k‖ ^ 2)) ∧
      ∃ C₀ : ℝ, ∀ y : H,
        ‖y - w‖ ^ 2 + α * ∑' k : ℕ, lam k * ‖y - v k‖ ^ 2 = (1 + α) * ‖y - z'‖ ^ 2 + C₀ := by
  intro lam c z'
  obtain ⟨hlam_sum, hlam_tsum⟩ := tsum_dyadic_half
  have hlam_nn : ∀ k, 0 ≤ lam k := fun k ↦ by dsimp [lam]; positivity
  have hsum_v : Summable (fun k ↦ lam k • v k) := by
    refine Summable.of_norm_bounded (hlam_sum.mul_right B) fun k ↦ ?_
    rw [norm_smul, Real.norm_of_nonneg (hlam_nn k)]
    exact mul_le_mul_of_nonneg_left (hB k) (hlam_nn k)
  have hsum_v_sq : Summable (fun k ↦ lam k * ‖v k‖ ^ 2) := by
    refine Summable.of_norm_bounded (hlam_sum.mul_right (B ^ 2)) fun k ↦ ?_
    have hnn : 0 ≤ lam k * ‖v k‖ ^ 2 := mul_nonneg (hlam_nn k) (sq_nonneg _)
    rw [Real.norm_of_nonneg hnn]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hB k) 2) (hlam_nn k)
  have hsum_y : ∀ y : H, Summable (fun k ↦ lam k * ‖y - v k‖ ^ 2) := fun y ↦ by
    refine Summable.of_norm_bounded (hlam_sum.mul_right ((‖y‖ + B) ^ 2)) fun k ↦ ?_
    have hnn : 0 ≤ lam k * ‖y - v k‖ ^ 2 := mul_nonneg (hlam_nn k) (sq_nonneg _)
    rw [Real.norm_of_nonneg hnn]
    have htri : ‖y - v k‖ ≤ ‖y‖ + B := (norm_sub_le y (v k)).trans (by linarith [hB k])
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) htri 2) (hlam_nn k)
  refine ⟨hsum_v, hsum_y,
    α * ((∑' k : ℕ, lam k * ‖v k‖ ^ 2) - ‖c‖ ^ 2) +
      (‖w‖ ^ 2 + α * ‖c‖ ^ 2 - (1 + α) * ‖z'‖ ^ 2), fun y ↦ ?_⟩
  have hsum_inner : Summable (fun k ↦ lam k * ⟪y, v k⟫_ℝ) := by
    refine Summable.of_norm_bounded (hlam_sum.mul_right (‖y‖ * B)) fun k ↦ ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hlam_nn k)]
    refine mul_le_mul_of_nonneg_left ?_ (hlam_nn k)
    exact (abs_real_inner_le_norm y (v k)).trans
      (mul_le_mul_of_nonneg_left (hB k) (norm_nonneg y))
  have htsum_inner : ∑' k : ℕ, lam k * ⟪y, v k⟫_ℝ = ⟪y, c⟫_ℝ := by
    have heq : (fun k : ℕ ↦ lam k * ⟪y, v k⟫_ℝ) = fun k ↦ (innerSL ℝ y) (lam k • v k) := by
      ext k
      simp [innerSL_apply_apply]
    rw [heq, ← (innerSL ℝ y).map_tsum hsum_v]
    rfl
  have hsplit_term : ∀ k : ℕ,
      lam k * ‖y - v k‖ ^ 2 = lam k * ‖y‖ ^ 2 + (-2 * (lam k * ⟪y, v k⟫_ℝ) + lam k * ‖v k‖ ^ 2) :=
    fun k ↦ by rw [norm_sub_sq_real]; ring
  have hsum_two : Summable (fun k : ℕ ↦ -2 * (lam k * ⟪y, v k⟫_ℝ) + lam k * ‖v k‖ ^ 2) :=
    (hsum_inner.mul_left (-2 : ℝ)).add hsum_v_sq
  have htsum_sq : ∑' k : ℕ, lam k * ‖y - v k‖ ^ 2 =
      ‖y - c‖ ^ 2 + (∑' k : ℕ, lam k * ‖v k‖ ^ 2 - ‖c‖ ^ 2) := by
    simp_rw [hsplit_term]
    rw [Summable.tsum_add (hlam_sum.mul_right _) hsum_two,
      Summable.tsum_add (hsum_inner.mul_left (-2 : ℝ)) hsum_v_sq,
      tsum_mul_right, hlam_tsum, one_mul, tsum_mul_left, htsum_inner, norm_sub_sq_real]
    ring
  have hz'_mul : (1 + α) • z' = w + α • c := by
    have h1α : (1 + α) ≠ 0 := by positivity
    dsimp [z']
    rw [smul_smul, mul_inv_cancel₀ h1α, one_smul]
  have hinner_z' : (1 + α) * ⟪y, z'⟫_ℝ = ⟪y, w⟫_ℝ + α * ⟪y, c⟫_ℝ := by
    rw [← real_inner_smul_right, hz'_mul, inner_add_right, real_inner_smul_right]
  rw [htsum_sq, norm_sub_sq_real, norm_sub_sq_real, norm_sub_sq_real]
  linarith

end BorweinPreissHilbert

section BorweinPreissSeq

variable {H : Type*} [NormedAddCommGroup H]

private lemma borweinPreiss_step {S : Set H} {w x₀ : H} {α : ℝ} (hα : 0 < α)
    (δ : ℕ → ℝ) (hδ : ∀ n, 0 < δ n) (k : ℕ) (v : H) (Sfn : H → ℝ)
    (hvS : v ∈ S) (hSnn : ∀ y, 0 ≤ Sfn y) (hbd : ‖v - w‖ ^ 2 + Sfn v ≤ ‖x₀ - w‖ ^ 2) :
    let S' : H → ℝ := fun y ↦ Sfn y + α * (1 / 2 : ℝ) ^ (k + 1) * ‖y - v‖ ^ 2
    ∃ v' ∈ S, ‖v' - w‖ ^ 2 + S' v' ≤ ‖v - w‖ ^ 2 + Sfn v ∧
      (∀ y, 0 ≤ S' y) ∧ ‖v' - w‖ ^ 2 + S' v' ≤ ‖x₀ - w‖ ^ 2 ∧
        ∀ y ∈ S, ‖v' - w‖ ^ 2 + S' v' ≤ ‖y - w‖ ^ 2 + S' y + δ (k + 1) := by
  let S' : H → ℝ := fun y ↦ Sfn y + α * (1 / 2 : ℝ) ^ (k + 1) * ‖y - v‖ ^ 2
  let φ' : H → ℝ := fun y ↦ ‖y - w‖ ^ 2 + S' y
  have hlam : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (k + 1) := by positivity
  have hS'_nn : ∀ y, 0 ≤ S' y := fun y ↦
    add_nonneg (hSnn y) (mul_nonneg (mul_nonneg hα.le hlam) (sq_nonneg _))
  have hS'_v : S' v = Sfn v := by simp [S']
  have hφ'_v : φ' v = ‖v - w‖ ^ 2 + Sfn v := by simp [φ', hS'_v]
  have hne : (φ' '' S).Nonempty := ⟨φ' v, v, hvS, rfl⟩
  have hbdd : BddBelow (φ' '' S) :=
    ⟨0, by rintro _ ⟨y, _, rfl⟩; exact add_nonneg (sq_nonneg _) (hS'_nn y)⟩
  let m : ℝ := sInf (φ' '' S)
  by_cases hcase : φ' v ≤ m + δ (k + 1)
  · refine ⟨v, hvS, hφ'_v.le, hS'_nn, by simpa [hS'_v] using hbd, fun y hy ↦ ?_⟩
    have hm_le_y : m ≤ φ' y := csInf_le hbdd ⟨y, hy, rfl⟩
    change φ' v ≤ φ' y + δ (k + 1)
    linarith
  · push Not at hcase
    have hlt_m : m < m + δ (k + 1) := lt_add_of_pos_right m (hδ (k + 1))
    obtain ⟨_, ⟨v', hv'S, rfl⟩, hv'_lt⟩ := exists_lt_of_csInf_lt hne hlt_m
    have hv'_le_v : φ' v' ≤ φ' v := hv'_lt.le.trans hcase.le
    refine ⟨v', hv'S, hv'_le_v.trans_eq hφ'_v, hS'_nn,
      hv'_le_v.trans (hφ'_v.le.trans hbd), fun y hy ↦ ?_⟩
    have hm_le_y : m ≤ φ' y := csInf_le hbdd ⟨y, hy, rfl⟩
    change φ' v' ≤ φ' y + δ (k + 1)
    linarith

private lemma borweinPreiss_seq {S : Set H} {w x₀ : H} {α : ℝ} (hα : 0 < α)
    (hx₀ : x₀ ∈ S) (h0 : ∀ y ∈ S, ‖x₀ - w‖ ^ 2 ≤ ‖y - w‖ ^ 2 + α * (1 / 2 : ℝ) * 1) :
    let lam : ℕ → ℝ := fun k ↦ (1 / 2 : ℝ) ^ (k + 1)
    let δ : ℕ → ℝ := fun n ↦ α * lam n * (1 / 4 : ℝ) ^ n
    ∃ (v : ℕ → H) (Sfn : ℕ → H → ℝ),
      (∀ k, v k ∈ S) ∧
      (∀ k y, 0 ≤ Sfn k y) ∧
      (∀ k, ‖v k - w‖ ^ 2 + Sfn k (v k) ≤ ‖x₀ - w‖ ^ 2) ∧
      (∀ k, ∀ y ∈ S, ‖v k - w‖ ^ 2 + Sfn k (v k) ≤ ‖y - w‖ ^ 2 + Sfn k y + δ k) ∧
      (∀ k y, Sfn k y = α * ∑ i ∈ Finset.range k, lam i * ‖y - v i‖ ^ 2) ∧
      (∀ k, dist (v (k + 1)) (v k) ≤ (1 / 2 : ℝ) ^ k) := by
  intro lam δ
  have hδ_pos : ∀ n, 0 < δ n := fun n ↦ by dsimp [δ, lam]; positivity
  let Inv (k : ℕ) (v : H) (Sfn : H → ℝ) : Prop :=
    v ∈ S ∧ (∀ y, 0 ≤ Sfn y) ∧ ‖v - w‖ ^ 2 + Sfn v ≤ ‖x₀ - w‖ ^ 2 ∧
      ∀ y ∈ S, ‖v - w‖ ^ 2 + Sfn v ≤ ‖y - w‖ ^ 2 + Sfn y + δ k
  have hInv0 : Inv 0 x₀ (fun _ ↦ 0) := by
    refine ⟨hx₀, fun _ ↦ le_rfl, by simp, fun y hy ↦ ?_⟩
    have hδ0 : δ 0 = α * (1 / 2 : ℝ) * 1 := by simp [δ, lam]
    simpa [hδ0] using h0 y hy
  let stepFn (k : ℕ) (prev : { p : H × (H → ℝ) // Inv k p.1 p.2 }) :
      { p : H × (H → ℝ) // Inv (k + 1) p.1 p.2 } :=
    let h := borweinPreiss_step hα δ hδ_pos k prev.val.1 prev.val.2 prev.property.1
        prev.property.2.1 prev.property.2.2.1
    ⟨(h.choose, fun y ↦ prev.val.2 y + α * lam k * ‖y - prev.val.1‖ ^ 2), h.choose_spec.1,
      h.choose_spec.2.2.1, h.choose_spec.2.2.2.1, h.choose_spec.2.2.2.2⟩
  let st : (k : ℕ) → { p : H × (H → ℝ) // Inv k p.1 p.2 } := Nat.rec ⟨(x₀, fun _ ↦ 0), hInv0⟩ stepFn
  let v : ℕ → H := fun k ↦ (st k).val.1
  let Sfn : ℕ → H → ℝ := fun k ↦ (st k).val.2
  have hv_decr : ∀ k,
      ‖v (k + 1) - w‖ ^ 2 + Sfn (k + 1) (v (k + 1)) ≤ ‖v k - w‖ ^ 2 + Sfn k (v k) := fun k ↦
    (borweinPreiss_step hα δ hδ_pos k (st k).val.1 (st k).val.2 (st k).property.1
        (st k).property.2.1
      (st k).property.2.2.1).choose_spec.2.1
  refine ⟨v, Sfn, fun k ↦ (st k).property.1, fun k ↦ (st k).property.2.1, fun k ↦
      (st k).property.2.2.1,
    fun k ↦ (st k).property.2.2.2, ?_, ?_⟩
  · intro k y
    induction k with
    | zero =>
      change (0 : ℝ) = α * ∑ i ∈ Finset.range 0, lam i * ‖y - v i‖ ^ 2
      simp
    | succ k ih =>
      have hrec : Sfn (k + 1) y = Sfn k y + α * lam k * ‖y - v k‖ ^ 2 := rfl
      rw [hrec, ih, Finset.sum_range_succ, mul_add]
      ring
  · intro k
    have hdec := hv_decr k
    have hinv_k := (st k).property.2.2.2 (v (k + 1)) (st (k + 1)).property.1
    have hmul_le : α * lam k * ‖v (k + 1) - v k‖ ^ 2 ≤ δ k := by linarith
    have hdiv_pos : 0 < α * lam k := by dsimp [lam]; positivity
    have hsq_le : ‖v (k + 1) - v k‖ ^ 2 ≤ ((1 / 2 : ℝ) ^ k) ^ 2 := by
      have hδ_eq : δ k = (α * lam k) * ((1 / 2 : ℝ) ^ k) ^ 2 := by
        dsimp [δ]
        rw [show (1 / 4 : ℝ) ^ k = ((1 / 2 : ℝ) ^ k) ^ 2 by
          rw [← pow_mul, mul_comm, pow_mul]; norm_num]
      rw [hδ_eq] at hmul_le
      exact le_of_mul_le_mul_left hmul_le hdiv_pos
    rw [dist_eq_norm]
    nlinarith [norm_nonneg (v (k + 1) - v k), show (0 : ℝ) ≤ (1 / 2 : ℝ) ^ k by positivity]

end BorweinPreissSeq

section BorweinPreissPrinciple

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- **Hilbert-space Borwein–Preiss quadratic variational principle**: for any nonempty closed
subset `S ⊆ H`, `w : H`, and `ε > 0`, there exist a perturbed point `z' : H` and a nearest point
`p ∈ Metric.metricProjSet S z'` (`p ∈ S`) such that `‖z' - w‖ < ε` and
`‖w - p‖ < Metric.infDist w S + ε`. -/
theorem exists_perturbed_metricProjSet_hilbert {S : Set H} (hS_ne : S.Nonempty)
    (hS_cl : IsClosed S) (w : H) {ε : ℝ} (hε : 0 < ε) :
    ∃ (z' p : H), p ∈ S ∧ ‖z' - w‖ < ε ∧ p ∈ Metric.metricProjSet S z' ∧
      ‖w - p‖ < Metric.infDist w S + ε := by
  let d : ℝ := Metric.infDist w S
  have hd_nn : 0 ≤ d := Metric.infDist_nonneg
  let α : ℝ := ε / (2 * (d + ε + 1))
  have hα_pos : 0 < α := by dsimp [α]; positivity
  let lam : ℕ → ℝ := fun k ↦ (1 / 2 : ℝ) ^ (k + 1)
  have hlam_pos : ∀ k, 0 < lam k := fun k ↦ by dsimp [lam]; positivity
  let δ : ℕ → ℝ := fun n ↦ α * lam n * (1 / 4 : ℝ) ^ n
  have hδ_lim : Tendsto δ atTop (𝓝 0) := by
    have hpow : ∀ n : ℕ, δ n = (α / 2) * (1 / 8 : ℝ) ^ n := fun n ↦ by
      dsimp [δ, lam]
      rw [pow_succ, show (1 / 8 : ℝ) ^ n = (1 / 2 : ℝ) ^ n * (1 / 4 : ℝ) ^ n by
        rw [← mul_pow]; norm_num]
      ring
    rw [show δ = fun n ↦ (α / 2) * (1 / 8 : ℝ) ^ n from funext hpow]
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num)
      (by norm_num : (1 / 8 : ℝ) < 1)).const_mul (α / 2)
  have hlt_sqrt : d < Real.sqrt (d ^ 2 + α / 2) := by
    conv_lhs => rw [← Real.sqrt_sq hd_nn]
    exact Real.sqrt_lt_sqrt (sq_nonneg d) (by linarith)
  let η : ℝ := min ε (Real.sqrt (d ^ 2 + α / 2) - d)
  have hη_pos : 0 < η := lt_min hε (sub_pos.mpr hlt_sqrt)
  obtain ⟨x₀, hx₀_mem, hx₀_dist⟩ :=
    (Metric.infDist_lt_iff hS_ne).mp (by linarith : Metric.infDist w S < d + η)
  have hx₀_norm : ‖x₀ - w‖ < d + ε := by
    rw [norm_sub_rev, ← dist_eq_norm]
    exact hx₀_dist.trans_le (by linarith [min_le_left ε (Real.sqrt (d ^ 2 + α / 2) - d)])
  have hx₀_sq : ‖x₀ - w‖ ^ 2 < d ^ 2 + α * (1 / 2 : ℝ) * 1 := by
    have h1 : ‖x₀ - w‖ < Real.sqrt (d ^ 2 + α / 2) := by
      rw [norm_sub_rev, ← dist_eq_norm]
      exact hx₀_dist.trans_le (by linarith [min_le_right ε (Real.sqrt (d ^ 2 + α / 2) - d)])
    have h2 : ‖x₀ - w‖ ^ 2 < (Real.sqrt (d ^ 2 + α / 2)) ^ 2 :=
      sq_lt_sq' (by linarith [norm_nonneg (x₀ - w)]) h1
    rw [Real.sq_sqrt (by positivity)] at h2
    linarith
  have h0_bound : ∀ y ∈ S, ‖x₀ - w‖ ^ 2 ≤ ‖y - w‖ ^ 2 + α * (1 / 2 : ℝ) * 1 := fun y hy ↦ by
    have hdy : d ≤ ‖y - w‖ := by
      rw [norm_sub_rev, ← dist_eq_norm]
      exact Metric.infDist_le_dist_of_mem hy
    have hsqy : d ^ 2 ≤ ‖y - w‖ ^ 2 := by gcongr
    linarith
  obtain ⟨v, Sfn, hvS, hSnn, hv_bd, hInv_min, hSfn_eq, hv_step⟩ :=
    borweinPreiss_seq hα_pos hx₀_mem h0_bound
  have hcauchy : CauchySeq v :=
    cauchySeq_of_le_geometric (1 / 2) 1 (by norm_num) fun k ↦ by
      rw [dist_comm, one_mul]
      exact hv_step k
  obtain ⟨p, hp_lim⟩ := cauchySeq_tendsto_of_complete hcauchy
  have hpS : p ∈ S := hS_cl.mem_of_tendsto hp_lim (Eventually.of_forall hvS)
  have hvk_bd : ∀ k, ‖v k - w‖ ≤ ‖x₀ - w‖ := fun k ↦ by
    have h1 := hv_bd k
    have h2 : 0 ≤ Sfn k (v k) := hSnn k (v k)
    nlinarith [norm_nonneg (v k - w), norm_nonneg (x₀ - w)]
  have hp_bd : ‖w - p‖ < d + ε := by
    have hlim_norm : Tendsto (fun k ↦ ‖v k - w‖) atTop (𝓝 ‖p - w‖) :=
      (continuous_norm.comp (continuous_id.sub continuous_const)).continuousAt.tendsto.comp hp_lim
    have hle : ‖p - w‖ ≤ ‖x₀ - w‖ := le_of_tendsto hlim_norm (Eventually.of_forall hvk_bd)
    rw [norm_sub_rev]
    exact hle.trans_lt hx₀_norm
  let B : ℝ := ‖w‖ + ‖x₀ - w‖
  have hB : ∀ k, ‖v k‖ ≤ B := fun k ↦ by
    calc
      ‖v k‖ = ‖(v k - w) + w‖ := by abel_nf
      _ ≤ ‖v k - w‖ + ‖w‖ := norm_add_le _ _
      _ ≤ B := by dsimp [B]; linarith [hvk_bd k]
  obtain ⟨hsum_v, hsum_y, C₀, hcsq⟩ := hilbert_complete_square_tsum hα_pos hB w
  let c : H := ∑' k : ℕ, lam k • v k
  let z' : H := (1 + α)⁻¹ • (w + α • c)
  obtain ⟨hlam_sum, hlam_tsum⟩ := tsum_dyadic_half
  have hz'_dist : ‖z' - w‖ < ε := by
    have hsum_w : Summable (fun k : ℕ ↦ lam k • w) := hlam_sum.smul_const w
    have htsum_w : ∑' k : ℕ, lam k • w = w := by
      rw [hlam_sum.tsum_smul_const w, hlam_tsum, one_smul]
    have hcw : c - w = ∑' k : ℕ, lam k • (v k - w) := by
      change ∑' k, lam k • v k - w = _
      conv_lhs => rw [← htsum_w]
      rw [← hsum_v.tsum_sub hsum_w]
      congr 1
      ext k
      rw [smul_sub]
    have hcw_sum : Summable (fun k : ℕ ↦ ‖lam k • (v k - w)‖) := by
      refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ ?_)
        (hlam_sum.mul_right ‖x₀ - w‖)
      rw [norm_smul, Real.norm_of_nonneg (hlam_pos k).le]
      exact mul_le_mul_of_nonneg_left (hvk_bd k) (hlam_pos k).le
    have hcw_norm : ‖c - w‖ ≤ ‖x₀ - w‖ := by
      rw [hcw]
      calc
        ‖∑' k : ℕ, lam k • (v k - w)‖ ≤ ∑' k : ℕ, ‖lam k • (v k - w)‖ :=
          norm_tsum_le_tsum_norm hcw_sum
        _ ≤ ∑' k : ℕ, lam k * ‖x₀ - w‖ := by
          refine hcw_sum.tsum_le_tsum (fun k ↦ ?_) (hlam_sum.mul_right _)
          rw [norm_smul, Real.norm_of_nonneg (hlam_pos k).le]
          exact mul_le_mul_of_nonneg_left (hvk_bd k) (hlam_pos k).le
        _ = ‖x₀ - w‖ := by rw [tsum_mul_right, hlam_tsum, one_mul]
    have hz'_sub : z' - w = (α * (1 + α)⁻¹) • (c - w) := by
      have h1α : 1 + α ≠ 0 := by positivity
      have hw1 : (1 + α)⁻¹ - 1 = -(α * (1 + α)⁻¹) := by
        field_simp [h1α]
        ring
      dsimp [z']
      rw [smul_add, smul_smul, smul_sub]
      calc
        (1 + α)⁻¹ • w + ((1 + α)⁻¹ * α) • c - w
            = ((1 + α)⁻¹ - 1) • w + (α * (1 + α)⁻¹) • c := by
              rw [sub_smul, one_smul, mul_comm (1 + α)⁻¹ α]
              abel
        _ = (α * (1 + α)⁻¹) • c - (α * (1 + α)⁻¹) • w := by
              rw [hw1, neg_smul]
              abel
    have hz'_norm : ‖z' - w‖ ≤ α * ‖x₀ - w‖ := by
      rw [hz'_sub, norm_smul, Real.norm_of_nonneg (by positivity)]
      have hdiv_le : α * (1 + α)⁻¹ ≤ α := by
        rw [← div_eq_mul_inv, div_le_iff₀ (by positivity)]
        nlinarith
      exact (mul_le_mul_of_nonneg_right hdiv_le (norm_nonneg _)).trans
        (mul_le_mul_of_nonneg_left hcw_norm hα_pos.le)
    calc
      ‖z' - w‖ ≤ α * ‖x₀ - w‖ := hz'_norm
      _ < α * (d + ε) := mul_lt_mul_of_pos_left hx₀_norm hα_pos
      _ = ε * ((d + ε) / (2 * (d + ε + 1))) := by dsimp [α]; ring
      _ < ε * 1 := by
        refine mul_lt_mul_of_pos_left ?_ hε
        rw [div_lt_one (by positivity)]
        linarith
      _ = ε := mul_one ε
  have hp_min_tsum : ∀ y ∈ S,
      ‖p - w‖ ^ 2 + α * ∑' k : ℕ, lam k * ‖p - v k‖ ^ 2 ≤
        ‖y - w‖ ^ 2 + α * ∑' k : ℕ, lam k * ‖y - v k‖ ^ 2 := by
    intro y hy
    let M : ℝ := ‖y - w‖ ^ 2 + α * ∑' k : ℕ, lam k * ‖y - v k‖ ^ 2
    have hN_bound : ∀ N : ℕ,
        ‖p - w‖ ^ 2 + α * ∑ k ∈ Finset.range N, lam k * ‖p - v k‖ ^ 2 ≤ M := fun N ↦ by
      have hle_ev : ∀ᶠ n in atTop,
          ‖v n - w‖ ^ 2 + α * ∑ k ∈ Finset.range N, lam k * ‖v n - v k‖ ^ 2 ≤ M + δ n := by
        filter_upwards [eventually_ge_atTop N] with n hn
        have hsum_le : ∑ k ∈ Finset.range N, lam k * ‖v n - v k‖ ^ 2 ≤
            ∑ k ∈ Finset.range n, lam k * ‖v n - v k‖ ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hn)
            fun k _ _ ↦ mul_nonneg (hlam_pos k).le (sq_nonneg _)
        have hSfn_n_le : Sfn n y ≤ α * ∑' k : ℕ, lam k * ‖y - v k‖ ^ 2 := by
          rw [hSfn_eq]
          exact mul_le_mul_of_nonneg_left
            ((hsum_y y).sum_le_tsum (Finset.range n) fun k _ ↦
              mul_nonneg (hlam_pos k).le (sq_nonneg _))
            hα_pos.le
        have hinv_n := hInv_min n y hy
        calc
          ‖v n - w‖ ^ 2 + α * ∑ k ∈ Finset.range N, lam k * ‖v n - v k‖ ^ 2
              ≤ ‖v n - w‖ ^ 2 + Sfn n (v n) := by
            rw [hSfn_eq]
            gcongr
          _ ≤ ‖y - w‖ ^ 2 + Sfn n y + δ n := hinv_n
          _ ≤ M + δ n := by dsimp [M]; linarith
      have hlhs_lim : Tendsto
          (fun n ↦ ‖v n - w‖ ^ 2 + α * ∑ k ∈ Finset.range N, lam k * ‖v n - v k‖ ^ 2)
          atTop (𝓝 (‖p - w‖ ^ 2 + α * ∑ k ∈ Finset.range N, lam k * ‖p - v k‖ ^ 2)) := by
        have hcont_sq : Continuous (fun z : H ↦ ‖z - w‖ ^ 2) :=
          (continuous_norm.comp (continuous_id.sub continuous_const)).pow 2
        have h1 : Tendsto (fun n ↦ ‖v n - w‖ ^ 2) atTop (𝓝 (‖p - w‖ ^ 2)) :=
          hcont_sq.continuousAt.tendsto.comp hp_lim
        have h2 : Tendsto (fun n ↦ ∑ k ∈ Finset.range N, lam k * ‖v n - v k‖ ^ 2) atTop
            (𝓝 (∑ k ∈ Finset.range N, lam k * ‖p - v k‖ ^ 2)) := by
          refine tendsto_finsetSum (Finset.range N) fun k _ ↦ ?_
          have hck : Continuous (fun z : H ↦ ‖z - v k‖ ^ 2) :=
            (continuous_norm.comp (continuous_id.sub continuous_const)).pow 2
          exact (hck.continuousAt.tendsto.comp hp_lim).const_mul (lam k)
        exact h1.add (h2.const_mul α)
      have hrhs_lim : Tendsto (fun n ↦ M + δ n) atTop (𝓝 M) := by
        simpa using (tendsto_const_nhds (x := M)).add hδ_lim
      exact le_of_tendsto_of_tendsto hlhs_lim hrhs_lim hle_ev
    have htsum_lim : Tendsto
        (fun N : ℕ ↦ ‖p - w‖ ^ 2 + α * ∑ k ∈ Finset.range N, lam k * ‖p - v k‖ ^ 2)
        atTop (𝓝 (‖p - w‖ ^ 2 + α * ∑' k : ℕ, lam k * ‖p - v k‖ ^ 2)) :=
      tendsto_const_nhds.add (((hsum_y p).tendsto_sum_tsum_nat).const_mul α)
    exact le_of_tendsto htsum_lim (Eventually.of_forall hN_bound)
  refine ⟨z', p, hpS, hz'_dist, Metric.mem_metricProjSet_iff_norm.mpr ⟨hpS, fun y hy ↦ ?_⟩, hp_bd⟩
  have h1 := hp_min_tsum y hy
  rw [hcsq p, hcsq y] at h1
  have hsq : ‖z' - p‖ ^ 2 ≤ ‖z' - y‖ ^ 2 := by
    rw [norm_sub_rev z' p, norm_sub_rev z' y]
    have hle' : (1 + α) * ‖p - z'‖ ^ 2 ≤ (1 + α) * ‖y - z'‖ ^ 2 := by linarith
    exact le_of_mul_le_mul_left hle' (by positivity)
  nlinarith [norm_nonneg (z' - p), norm_nonneg (z' - y)]

/-- Every `⊤`-uniformly prox-regular set in a complete real inner product space is convex. -/
theorem IsUniformlyProxRegular.convex_of_top {S : Set H} (hS : IsUniformlyProxRegular S ⊤) :
    Convex ℝ S := by
  intro x hx y hy a b ha hb hab
  by_contra hm
  let m : H := a • x + b • y
  have hm_not : m ∉ S := hm
  let d : ℝ := Metric.infDist m S
  have hd_pos : 0 < d := (hS.isClosed.notMem_iff_infDist_pos ⟨x, hx⟩).mp hm_not
  obtain ⟨z', p, hpS, hz'_lt, hp_proj, -⟩ :=
    exists_perturbed_metricProjSet_hilbert ⟨x, hx⟩ hS.isClosed m (by positivity : 0 < d / 3)
  have hmp_ge : d ≤ ‖m - p‖ := by
    rw [← dist_eq_norm]
    exact Metric.infDist_le_dist_of_mem hpS
  have hz'p_gt : (2 * d / 3) < ‖z' - p‖ := by
    have htri : ‖m - p‖ ≤ ‖m - z'‖ + ‖z' - p‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
    rw [norm_sub_rev m z'] at htri
    linarith
  have hv_mem : z' - p ∈ proximalNormalCone S p :=
    sub_mem_proximalNormalCone_of_mem_metricProjSet hp_proj
  have hx_le : ⟪z' - p, x - p⟫_ℝ ≤ 0 := by
    simpa using hS.inner_le hpS hv_mem hx
  have hy_le : ⟪z' - p, y - p⟫_ℝ ≤ 0 := by
    simpa using hS.inner_le hpS hv_mem hy
  have hm_sub : m - p = a • (x - p) + b • (y - p) := by
    have hp1 : p = (a + b) • p := by rw [hab, one_smul]
    calc
      m - p = (a • x + b • y) - (a + b) • p := by dsimp [m]; rw [← hp1]
      _ = a • (x - p) + b • (y - p) := by rw [add_smul, smul_sub, smul_sub]; abel
  have hinner_nonpos : ⟪z' - p, m - p⟫_ℝ ≤ 0 := by
    rw [hm_sub, inner_add_right, real_inner_smul_right, real_inner_smul_right]
    exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos ha hx_le)
      (mul_nonpos_of_nonneg_of_nonpos hb hy_le)
  have hinner_pos : 0 < ⟪z' - p, m - p⟫_ℝ := by
    have hsplit : m - p = (z' - p) - (z' - m) := by abel
    have hcs : ⟪z' - p, z' - m⟫_ℝ ≤ ‖z' - p‖ * ‖z' - m‖ := real_inner_le_norm _ _
    rw [hsplit, inner_sub_right, real_inner_self_eq_norm_sq]
    nlinarith [norm_nonneg (z' - p)]
  linarith

/-- A closed subset `S` of a complete real inner product space is uniformly `⊤`-prox-regular if
and only if `S` is convex. -/
theorem IsUniformlyProxRegular.top_iff_convex {S : Set H} (hclosed : IsClosed S) :
    IsUniformlyProxRegular S ⊤ ↔ Convex ℝ S :=
  ⟨fun h ↦ IsUniformlyProxRegular.convex_of_top h,
    fun hconv ↦ isUniformlyProxRegular_of_convex hclosed hconv (by simp)⟩

end BorweinPreissPrinciple

section HypomonotoneProjection

private lemma one_sub_inv_toReal_mul_pos {ρ : ℝ≥0∞} {θ : ℝ} (hρ : 0 < ρ)
    (hθ : ENNReal.ofReal θ < ρ) : 0 < 1 - (ρ⁻¹).toReal * θ := by
  by_cases htop : ρ = ⊤
  · subst htop
    simp
  · have hρ_pos : 0 < ρ.toReal := ENNReal.toReal_pos hρ.ne' htop
    have hlt : θ < ρ.toReal := by
      rw [← ENNReal.ofReal_lt_ofReal_iff hρ_pos]
      conv_rhs => rw [ENNReal.ofReal_toReal htop]
      exact hθ
    have hdiv : (ρ⁻¹).toReal * θ < 1 := by
      rw [ENNReal.toReal_inv, inv_mul_eq_div, div_lt_one hρ_pos]
      exact hlt
    linarith

private lemma exists_between_infDist_of_lt {H : Type*} [PseudoMetricSpace H]
    (S : Set H) {ρ : ℝ≥0∞} (hρ : 0 < ρ) {w : H}
    (hw : ENNReal.ofReal (Metric.infDist w S) < ρ) :
    ∃ θ : ℝ, Metric.infDist w S < θ ∧ ENNReal.ofReal θ < ρ := by
  by_cases htop : ρ = ⊤
  · subst htop
    exact ⟨Metric.infDist w S + 1, by linarith, ENNReal.ofReal_lt_top⟩
  · have hρ_pos : 0 < ρ.toReal := ENNReal.toReal_pos hρ.ne' htop
    have hlt : Metric.infDist w S < ρ.toReal := by
      rw [← ENNReal.ofReal_lt_ofReal_iff hρ_pos]
      conv_rhs => rw [ENNReal.ofReal_toReal htop]
      exact hw
    refine ⟨(Metric.infDist w S + ρ.toReal) / 2, by linarith, ?_⟩
    conv_rhs => rw [← ENNReal.ofReal_toReal htop]
    rw [ENNReal.ofReal_lt_ofReal_iff hρ_pos]
    linarith

section GeneralInner

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Two-point coercivity estimate for metric projections under `(ρ⁻¹).toReal`-hypomonotonicity of
the truncated proximal normal cone. -/
theorem norm_sub_le_of_mem_metricProjSet_of_hypomonotone {S : Set H} {ρ : ℝ≥0∞}
    (hhypo : ∀ x₁ ∈ S, ∀ v₁ ∈ proximalNormalCone S x₁ ∩ Metric.closedBall 0 1,
      ∀ x₂ ∈ S, ∀ v₂ ∈ proximalNormalCone S x₂ ∩ Metric.closedBall 0 1,
        -((ρ⁻¹).toReal * ‖x₁ - x₂‖ ^ 2) ≤ ⟪v₁ - v₂, x₁ - x₂⟫_ℝ)
    {z₁ z₂ p₁ p₂ : H} (hp₁ : p₁ ∈ Metric.metricProjSet S z₁)
    (hp₂ : p₂ ∈ Metric.metricProjSet S z₂) {θ : ℝ} (_hθ : ENNReal.ofReal θ < ρ)
    (hz₁ : ‖z₁ - p₁‖ ≤ θ) (hz₂ : ‖z₂ - p₂‖ ≤ θ) :
    (1 - (ρ⁻¹).toReal * θ) * ‖p₁ - p₂‖ ≤ ‖z₁ - z₂‖ := by
  have hθ0 : 0 ≤ θ := (norm_nonneg (z₁ - p₁)).trans hz₁
  rcases eq_or_lt_of_le hθ0 with rfl | hθ_pos
  · have hp₁z₁ : z₁ = p₁ := sub_eq_zero.mp (norm_le_zero_iff.mp hz₁)
    have hp₂z₂ : z₂ = p₂ := sub_eq_zero.mp (norm_le_zero_iff.mp hz₂)
    rw [hp₁z₁, hp₂z₂, mul_zero, sub_zero, one_mul]
  · let v₁ : H := θ⁻¹ • (z₁ - p₁)
    let v₂ : H := θ⁻¹ • (z₂ - p₂)
    have hv₁_cone : v₁ ∈ proximalNormalCone S p₁ :=
      smul_mem_proximalNormalCone (inv_nonneg.mpr hθ_pos.le)
        (sub_mem_proximalNormalCone_of_mem_metricProjSet hp₁)
    have hv₂_cone : v₂ ∈ proximalNormalCone S p₂ :=
      smul_mem_proximalNormalCone (inv_nonneg.mpr hθ_pos.le)
        (sub_mem_proximalNormalCone_of_mem_metricProjSet hp₂)
    have hv₁_ball : v₁ ∈ Metric.closedBall 0 1 := by
      rw [Metric.mem_closedBall, dist_zero_right, norm_smul,
        Real.norm_of_nonneg (inv_nonneg.mpr hθ_pos.le)]
      calc
        θ⁻¹ * ‖z₁ - p₁‖ ≤ θ⁻¹ * θ := mul_le_mul_of_nonneg_left hz₁ (inv_nonneg.mpr hθ_pos.le)
        _ = 1 := inv_mul_cancel₀ hθ_pos.ne'
    have hv₂_ball : v₂ ∈ Metric.closedBall 0 1 := by
      rw [Metric.mem_closedBall, dist_zero_right, norm_smul,
        Real.norm_of_nonneg (inv_nonneg.mpr hθ_pos.le)]
      calc
        θ⁻¹ * ‖z₂ - p₂‖ ≤ θ⁻¹ * θ := mul_le_mul_of_nonneg_left hz₂ (inv_nonneg.mpr hθ_pos.le)
        _ = 1 := inv_mul_cancel₀ hθ_pos.ne'
    have hhy := hhypo p₁ (Metric.metricProjSet_subset S z₁ hp₁) v₁ ⟨hv₁_cone, hv₁_ball⟩
      p₂ (Metric.metricProjSet_subset S z₂ hp₂) v₂ ⟨hv₂_cone, hv₂_ball⟩
    have hsplit : ⟪v₁ - v₂, p₁ - p₂⟫_ℝ =
        θ⁻¹ * (⟪z₁ - z₂, p₁ - p₂⟫_ℝ - ‖p₁ - p₂‖ ^ 2) := by
      dsimp [v₁, v₂]
      rw [← smul_sub, real_inner_smul_left]
      congr 1
      have hvec : (z₁ - p₁) - (z₂ - p₂) = (z₁ - z₂) - (p₁ - p₂) := by abel
      rw [hvec, inner_sub_left, real_inner_self_eq_norm_sq]
    rw [hsplit] at hhy
    have hmul := mul_le_mul_of_nonneg_left hhy hθ_pos.le
    rw [← mul_assoc, mul_inv_cancel₀ hθ_pos.ne', one_mul] at hmul
    have hcoerc : (1 - (ρ⁻¹).toReal * θ) * ‖p₁ - p₂‖ ^ 2 ≤ ‖z₁ - z₂‖ * ‖p₁ - p₂‖ :=
      (by linarith : (1 - (ρ⁻¹).toReal * θ) * ‖p₁ - p₂‖ ^ 2 ≤ ⟪z₁ - z₂, p₁ - p₂⟫_ℝ).trans
        (real_inner_le_norm _ _)
    by_cases hp : p₁ = p₂
    · simp [hp, norm_nonneg]
    · have hp_pos : 0 < ‖p₁ - p₂‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hp)
      rw [sq, ← mul_assoc] at hcoerc
      exact le_of_mul_le_mul_right hcoerc hp_pos

end GeneralInner

section CompleteTubular

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- **Tubular unique-nearest-point theorem under hypomonotonicity**: in a complete real inner
product space, if `S` is nonempty and closed, `0 < ρ : ℝ≥0∞`, and `N^P(S; ·) ∩ closedBall 0 1`
is `(ρ⁻¹).toReal`-hypomonotone, then every `w` with `ENNReal.ofReal (Metric.infDist w S) < ρ`
belongs to `Metric.unpSet S`. -/
theorem mem_unpSet_of_infDist_lt_of_hypomonotone {S : Set H} (hS_ne : S.Nonempty)
    (hS_cl : IsClosed S) {ρ : ℝ≥0∞} (hρ : 0 < ρ)
    (hhypo : ∀ x₁ ∈ S, ∀ v₁ ∈ proximalNormalCone S x₁ ∩ Metric.closedBall 0 1,
      ∀ x₂ ∈ S, ∀ v₂ ∈ proximalNormalCone S x₂ ∩ Metric.closedBall 0 1,
        -((ρ⁻¹).toReal * ‖x₁ - x₂‖ ^ 2) ≤ ⟪v₁ - v₂, x₁ - x₂⟫_ℝ)
    {w : H} (hw : ENNReal.ofReal (Metric.infDist w S) < ρ) :
    w ∈ Metric.unpSet S := by
  let d : ℝ := Metric.infDist w S
  obtain ⟨θ, hd_lt, hθ_lt⟩ := exists_between_infDist_of_lt S hρ hw
  have hc_pos : 0 < 1 - (ρ⁻¹).toReal * θ := one_sub_inv_toReal_mul_pos hρ hθ_lt
  let δ₀ : ℝ := (θ - d) / 2
  have hδ₀_pos : 0 < δ₀ := by dsimp [δ₀]; linarith
  let ε : ℕ → ℝ := fun n ↦ δ₀ / ((n : ℝ) + 1)
  have hε_pos : ∀ n, 0 < ε n := fun n ↦ by dsimp [ε]; positivity
  have hstep : ∀ n : ℕ, ∃ z p : H, p ∈ S ∧ ‖z - w‖ < ε n ∧
      p ∈ Metric.metricProjSet S z ∧ ‖w - p‖ < d + ε n :=
    fun n ↦ exists_perturbed_metricProjSet_hilbert hS_ne hS_cl w (hε_pos n)
  choose z p hpS hz_lt hp_proj hwp_lt using hstep
  have hzp_le : ∀ n : ℕ, ‖z n - p n‖ ≤ θ := fun n ↦ by
    have hdist_eq : ‖z n - p n‖ = Metric.infDist (z n) S := by
      rw [← dist_eq_norm]
      exact (Metric.mem_metricProjSet_iff_dist_eq_infDist.mp (hp_proj n)).2
    have hinf_le : Metric.infDist (z n) S ≤ d + ‖z n - w‖ := by
      simpa [d, dist_eq_norm] using Metric.infDist_le_infDist_add_dist (x := z n) (y := w) (s := S)
    have hε_le : ε n ≤ δ₀ := by
      dsimp [ε]
      exact div_le_self hδ₀_pos.le (by linarith [Nat.cast_nonneg (α := ℝ) n])
    have hz_n := hz_lt n
    dsimp [δ₀] at hε_le
    rw [hdist_eq]
    linarith
  have hz_tend : Tendsto z atTop (𝓝 w) := by
    rw [Metric.tendsto_atTop]
    intro η hη
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt (div_pos hη hδ₀_pos)
    refine ⟨N, fun n hn ↦ ?_⟩
    rw [dist_eq_norm]
    have hN' : δ₀ / ((N : ℝ) + 1) < η := by
      calc
        δ₀ / ((N : ℝ) + 1) = δ₀ * (1 / ((N : ℝ) + 1)) := by ring
        _ < δ₀ * (η / δ₀) := mul_lt_mul_of_pos_left hN hδ₀_pos
        _ = η := mul_div_cancel₀ η hδ₀_pos.ne'
    refine (hz_lt n).trans (lt_of_le_of_lt ?_ hN')
    dsimp [ε]
    have h1 : (N : ℝ) + 1 ≤ (n : ℝ) + 1 := by gcongr
    exact div_le_div_of_nonneg_left hδ₀_pos.le (by positivity) h1
  have hp_cauchy : CauchySeq p := by
    rw [Metric.cauchySeq_iff]
    intro η hη
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hz_tend.cauchySeq ((1 - (ρ⁻¹).toReal * θ) * η)
      (mul_pos hc_pos hη)
    refine ⟨N, fun m hm n hn ↦ ?_⟩
    have hco := norm_sub_le_of_mem_metricProjSet_of_hypomonotone hhypo (hp_proj m) (hp_proj n)
      hθ_lt (hzp_le m) (hzp_le n)
    have hzmzn : ‖z m - z n‖ < (1 - (ρ⁻¹).toReal * θ) * η := by
      rw [← dist_eq_norm]
      exact hN m hm n hn
    rw [dist_eq_norm]
    exact lt_of_mul_lt_mul_left (hco.trans_lt hzmzn) hc_pos.le
  obtain ⟨p₀, hp₀_lim⟩ := cauchySeq_tendsto_of_complete hp_cauchy
  have hp₀S : p₀ ∈ S := hS_cl.mem_of_tendsto hp₀_lim (Eventually.of_forall hpS)
  have hε_lim : Tendsto ε atTop (𝓝 0) := by
    simpa [ε, div_eq_mul_inv] using tendsto_one_div_add_atTop_nhds_zero_nat.const_mul δ₀
  have hwp₀_le : ‖w - p₀‖ ≤ d := by
    have hlhs : Tendsto (fun n ↦ ‖w - p n‖) atTop (𝓝 ‖w - p₀‖) :=
      (continuous_norm.comp (continuous_const.sub continuous_id)).continuousAt.tendsto.comp hp₀_lim
    have hrhs : Tendsto (fun n ↦ d + ε n) atTop (𝓝 d) := by
      simpa using (tendsto_const_nhds (x := d)).add hε_lim
    exact le_of_tendsto_of_tendsto hlhs hrhs (Eventually.of_forall fun n ↦ (hwp_lt n).le)
  have hp₀_proj : p₀ ∈ Metric.metricProjSet S w := by
    rw [Metric.mem_metricProjSet_iff_dist_eq_infDist]
    refine ⟨hp₀S, le_antisymm ?_ (Metric.infDist_le_dist_of_mem hp₀S)⟩
    rw [dist_eq_norm]
    exact hwp₀_le
  rw [Metric.mem_unpSet_iff, Metric.hasUniqueNearestPoint_iff]
  refine ⟨p₀, hp₀_proj, fun q hq ↦ ?_⟩
  have hq_norm : ‖w - q‖ ≤ θ := by
    rw [← dist_eq_norm, (Metric.mem_metricProjSet_iff_dist_eq_infDist.mp hq).2]
    exact hd_lt.le
  have hp₀_norm : ‖w - p₀‖ ≤ θ := hwp₀_le.trans hd_lt.le
  have hco := norm_sub_le_of_mem_metricProjSet_of_hypomonotone hhypo hq hp₀_proj hθ_lt
    hq_norm hp₀_norm
  rw [sub_self, norm_zero] at hco
  have hq0 : ‖q - p₀‖ ≤ 0 := by nlinarith
  exact sub_eq_zero.mp (norm_le_zero_iff.mp hq0)

/-- Under `(ρ⁻¹).toReal`-hypomonotonicity, the projection residual `w - Metric.nearestPointProj S w`
belongs to `proximalNormalCone S (Metric.nearestPointProj S w)` whenever
`ENNReal.ofReal (Metric.infDist w S) < ρ`. -/
theorem sub_nearestPointProj_mem_proximalNormalCone_of_hypomonotone {S : Set H}
    (hS_ne : S.Nonempty) (hS_cl : IsClosed S) {ρ : ℝ≥0∞} (hρ : 0 < ρ)
    (hhypo : ∀ x₁ ∈ S, ∀ v₁ ∈ proximalNormalCone S x₁ ∩ Metric.closedBall 0 1,
      ∀ x₂ ∈ S, ∀ v₂ ∈ proximalNormalCone S x₂ ∩ Metric.closedBall 0 1,
        -((ρ⁻¹).toReal * ‖x₁ - x₂‖ ^ 2) ≤ ⟪v₁ - v₂, x₁ - x₂⟫_ℝ)
    {w : H} (hw : ENNReal.ofReal (Metric.infDist w S) < ρ) :
    w - Metric.nearestPointProj S w ∈ proximalNormalCone S (Metric.nearestPointProj S w) :=
  sub_mem_proximalNormalCone_of_mem_metricProjSet <|
    Metric.nearestPointProj_mem_metricProjSet_of_mem_unpSet <|
      mem_unpSet_of_infDist_lt_of_hypomonotone hS_ne hS_cl hρ hhypo hw

/-- Explicit norm Lipschitz estimate for `Metric.nearestPointProj S` on the closed tubular
neighborhood `{w : H | Metric.infDist w S ≤ θ}` (`ENNReal.ofReal θ < ρ`) under
`(ρ⁻¹).toReal`-hypomonotonicity. -/
theorem norm_nearestPointProj_sub_le_of_hypomonotone {S : Set H} (hS_ne : S.Nonempty)
    (hS_cl : IsClosed S) {ρ : ℝ≥0∞} (hρ : 0 < ρ)
    (hhypo : ∀ x₁ ∈ S, ∀ v₁ ∈ proximalNormalCone S x₁ ∩ Metric.closedBall 0 1,
      ∀ x₂ ∈ S, ∀ v₂ ∈ proximalNormalCone S x₂ ∩ Metric.closedBall 0 1,
        -((ρ⁻¹).toReal * ‖x₁ - x₂‖ ^ 2) ≤ ⟪v₁ - v₂, x₁ - x₂⟫_ℝ)
    {θ : ℝ} (hθ : ENNReal.ofReal θ < ρ)
    {x y : H} (hx : Metric.infDist x S ≤ θ) (hy : Metric.infDist y S ≤ θ) :
    ‖Metric.nearestPointProj S x - Metric.nearestPointProj S y‖ ≤
      (1 - (ρ⁻¹).toReal * θ)⁻¹ * ‖x - y‖ := by
  have hc_pos : 0 < 1 - (ρ⁻¹).toReal * θ := one_sub_inv_toReal_mul_pos hρ hθ
  have hx_lt : ENNReal.ofReal (Metric.infDist x S) < ρ :=
    (ENNReal.ofReal_le_ofReal hx).trans_lt hθ
  have hy_lt : ENNReal.ofReal (Metric.infDist y S) < ρ :=
    (ENNReal.ofReal_le_ofReal hy).trans_lt hθ
  have hx_unp : x ∈ Metric.unpSet S :=
    mem_unpSet_of_infDist_lt_of_hypomonotone hS_ne hS_cl hρ hhypo hx_lt
  have hy_unp : y ∈ Metric.unpSet S :=
    mem_unpSet_of_infDist_lt_of_hypomonotone hS_ne hS_cl hρ hhypo hy_lt
  have hpx := Metric.nearestPointProj_mem_metricProjSet_of_mem_unpSet hx_unp
  have hpy := Metric.nearestPointProj_mem_metricProjSet_of_mem_unpSet hy_unp
  have hx_norm : ‖x - Metric.nearestPointProj S x‖ ≤ θ := by
    rw [← dist_eq_norm, Metric.dist_nearestPointProj_of_mem_unpSet hx_unp]
    exact hx
  have hy_norm : ‖y - Metric.nearestPointProj S y‖ ≤ θ := by
    rw [← dist_eq_norm, Metric.dist_nearestPointProj_of_mem_unpSet hy_unp]
    exact hy
  have hco := norm_sub_le_of_mem_metricProjSet_of_hypomonotone hhypo hpx hpy hθ hx_norm hy_norm
  calc
    ‖Metric.nearestPointProj S x - Metric.nearestPointProj S y‖
        = (1 - (ρ⁻¹).toReal * θ)⁻¹ * ((1 - (ρ⁻¹).toReal * θ) *
            ‖Metric.nearestPointProj S x - Metric.nearestPointProj S y‖) := by
          rw [← mul_assoc, inv_mul_cancel₀ hc_pos.ne', one_mul]
    _ ≤ (1 - (ρ⁻¹).toReal * θ)⁻¹ * ‖x - y‖ :=
      mul_le_mul_of_nonneg_left hco (inv_nonneg.mpr hc_pos.le)

/-- Bundled `LipschitzOnWith` regularity of `Metric.nearestPointProj S` on
`{w : H | Metric.infDist w S ≤ θ}` (`ENNReal.ofReal θ < ρ`) under
`(ρ⁻¹).toReal`-hypomonotonicity. -/
theorem lipschitzOnWith_nearestPointProj_of_hypomonotone {S : Set H} (hS_ne : S.Nonempty)
    (hS_cl : IsClosed S) {ρ : ℝ≥0∞} (hρ : 0 < ρ)
    (hhypo : ∀ x₁ ∈ S, ∀ v₁ ∈ proximalNormalCone S x₁ ∩ Metric.closedBall 0 1,
      ∀ x₂ ∈ S, ∀ v₂ ∈ proximalNormalCone S x₂ ∩ Metric.closedBall 0 1,
        -((ρ⁻¹).toReal * ‖x₁ - x₂‖ ^ 2) ≤ ⟪v₁ - v₂, x₁ - x₂⟫_ℝ)
    {θ : ℝ} (hθ : ENNReal.ofReal θ < ρ) :
    LipschitzOnWith (Real.toNNReal (1 - (ρ⁻¹).toReal * θ)⁻¹)
      (Metric.nearestPointProj S) {w : H | Metric.infDist w S ≤ θ} := by
  refine LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ ?_
  have hc_pos : 0 < 1 - (ρ⁻¹).toReal * θ := one_sub_inv_toReal_mul_pos hρ hθ
  rw [Real.coe_toNNReal _ (inv_nonneg.mpr hc_pos.le), dist_eq_norm, dist_eq_norm]
  exact norm_nearestPointProj_sub_le_of_hypomonotone hS_ne hS_cl hρ hhypo hθ hx hy

/-- Fréchet differentiability of `y ↦ Metric.infDist y S ^ 2` at `w` with
`ENNReal.ofReal (Metric.infDist w S) < ρ` under `(ρ⁻¹).toReal`-hypomonotonicity, in general
complete real inner product spaces without properness. -/
theorem hasFDerivAt_infDist_sq_of_hypomonotone {S : Set H} (hS_ne : S.Nonempty)
    (hS_cl : IsClosed S) {ρ : ℝ≥0∞} (hρ : 0 < ρ)
    (hhypo : ∀ x₁ ∈ S, ∀ v₁ ∈ proximalNormalCone S x₁ ∩ Metric.closedBall 0 1,
      ∀ x₂ ∈ S, ∀ v₂ ∈ proximalNormalCone S x₂ ∩ Metric.closedBall 0 1,
        -((ρ⁻¹).toReal * ‖x₁ - x₂‖ ^ 2) ≤ ⟪v₁ - v₂, x₁ - x₂⟫_ℝ)
    {w : H} (hw : ENNReal.ofReal (Metric.infDist w S) < ρ) :
    HasFDerivAt (fun y ↦ Metric.infDist y S ^ 2)
      ((2 : ℝ) • innerSL ℝ (w - Metric.nearestPointProj S w)) w := by
  obtain ⟨θ, hw_lt, hθ_lt⟩ := exists_between_infDist_of_lt S hρ hw
  let δ : ℝ := θ - Metric.infDist w S
  have hδ_pos : 0 < δ := sub_pos.mpr hw_lt
  have hc_pos : 0 < 1 - (ρ⁻¹).toReal * θ := one_sub_inv_toReal_mul_pos hρ hθ_lt
  let L : ℝ := (1 - (ρ⁻¹).toReal * θ)⁻¹
  have hw_unp : w ∈ Metric.unpSet S :=
    mem_unpSet_of_infDist_lt_of_hypomonotone hS_ne hS_cl hρ hhypo hw
  set p := Metric.nearestPointProj S w
  have hwp : ‖w - p‖ = Metric.infDist w S := by
    rw [← dist_eq_norm]
    exact Metric.dist_nearestPointProj_of_mem_unpSet hw_unp
  rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
  intro ε hε
  let η : ℝ := min δ (ε / (2 * L + 2))
  have hη_pos : 0 < η := lt_min hδ_pos (div_pos hε (by positivity))
  filter_upwards [Metric.ball_mem_nhds (0 : H) hη_pos] with h hh
  have hh_norm : ‖h‖ < η := by simpa [Metric.mem_ball, dist_zero_right] using hh
  have hh_δ : ‖h‖ < δ := hh_norm.trans_le (min_le_left _ _)
  have hwh_le : Metric.infDist (w + h) S ≤ θ := by
    have h1 : Metric.infDist (w + h) S ≤ Metric.infDist w S + dist (w + h) w :=
      Metric.infDist_le_infDist_add_dist
    rw [dist_eq_norm, add_sub_cancel_left] at h1
    linarith
  have hwh_lt : ENNReal.ofReal (Metric.infDist (w + h) S) < ρ :=
    (ENNReal.ofReal_le_ofReal hwh_le).trans_lt hθ_lt
  have hwh_unp : w + h ∈ Metric.unpSet S :=
    mem_unpSet_of_infDist_lt_of_hypomonotone hS_ne hS_cl hρ hhypo hwh_lt
  set q := Metric.nearestPointProj S (w + h)
  have hwhq : ‖w + h - q‖ = Metric.infDist (w + h) S := by
    rw [← dist_eq_norm]
    exact Metric.dist_nearestPointProj_of_mem_unpSet hwh_unp
  have hpq_le : ‖p - q‖ ≤ L * ‖h‖ := by
    have hlip := norm_nearestPointProj_sub_le_of_hypomonotone hS_ne hS_cl hρ hhypo hθ_lt
      hw_lt.le hwh_le
    simpa [p, q, L] using hlip
  have hupper : Metric.infDist (w + h) S ^ 2 - Metric.infDist w S ^ 2 - 2 * ⟪w - p, h⟫_ℝ ≤
      ‖h‖ ^ 2 := by
    have hle : Metric.infDist (w + h) S ≤ ‖w + h - p‖ := by
      rw [← dist_eq_norm]
      exact Metric.infDist_le_dist_of_mem (Metric.nearestPointProj_mem_of_mem_unpSet hw_unp)
    have hsq1 : Metric.infDist (w + h) S ^ 2 ≤ ‖w + h - p‖ ^ 2 := by
      have hd_nn := Metric.infDist_nonneg (x := w + h) (s := S)
      gcongr
    rw [← hwp]
    linarith [show ‖w + h - p‖ ^ 2 = ‖w - p‖ ^ 2 + 2 * ⟪w - p, h⟫_ℝ + ‖h‖ ^ 2 by
      rw [show w + h - p = (w - p) + h by abel, norm_add_sq_real]]
  have hlower : 2 * ⟪p - q, h⟫_ℝ + ‖h‖ ^ 2 ≤
      Metric.infDist (w + h) S ^ 2 - Metric.infDist w S ^ 2 - 2 * ⟪w - p, h⟫_ℝ := by
    have hle : Metric.infDist w S ≤ ‖w - q‖ := by
      rw [← dist_eq_norm]
      exact Metric.infDist_le_dist_of_mem (Metric.nearestPointProj_mem_of_mem_unpSet hwh_unp)
    have hsq1 : Metric.infDist w S ^ 2 ≤ ‖w - q‖ ^ 2 := by
      have hd_nn := Metric.infDist_nonneg (x := w) (s := S)
      gcongr
    have hinner_split : ⟪w - q, h⟫_ℝ - ⟪w - p, h⟫_ℝ = ⟪p - q, h⟫_ℝ := by
      rw [← inner_sub_left]
      congr 1
      abel
    rw [← hwhq]
    linarith [show ‖w + h - q‖ ^ 2 = ‖w - q‖ ^ 2 + 2 * ⟪w - q, h⟫_ℝ + ‖h‖ ^ 2 by
      rw [show w + h - q = (w - q) + h by abel, norm_add_sq_real]]
  have hcs : -2 * ‖p - q‖ * ‖h‖ ≤ 2 * ⟪p - q, h⟫_ℝ := by
    linarith [neg_abs_le ⟪p - q, h⟫_ℝ, abs_real_inner_le_norm (p - q) h]
  set Δ := Metric.infDist (w + h) S ^ 2 - Metric.infDist w S ^ 2 -
    ((2 : ℝ) • innerSL ℝ (w - p)) h
  have hΔ_eq : Δ = Metric.infDist (w + h) S ^ 2 - Metric.infDist w S ^ 2 - 2 * ⟪w - p, h⟫_ℝ := by
    simp [Δ, inner_sub_left]
  have habs : |Δ| ≤ (2 * ‖p - q‖ + ‖h‖) * ‖h‖ := abs_le.mpr
    ⟨by nlinarith [hΔ_eq, hlower, hcs, sq_nonneg ‖h‖],
      by nlinarith [hΔ_eq, hupper, norm_nonneg (p - q), norm_nonneg h]⟩
  have hbd : 2 * ‖p - q‖ + ‖h‖ ≤ ε := by
    have hη_le : η ≤ ε / (2 * L + 2) := min_le_right _ _
    have h1 : (2 * L + 1) * ‖h‖ ≤ (2 * L + 2) * (ε / (2 * L + 2)) := by
      have hle1 : (2 * L + 1) * ‖h‖ ≤ (2 * L + 2) * ‖h‖ := by
        nlinarith [norm_nonneg h]
      exact hle1.trans (mul_le_mul_of_nonneg_left (hh_norm.le.trans hη_le) (by positivity))
    rw [mul_div_cancel₀ ε (by positivity)] at h1
    nlinarith
  rw [Real.norm_eq_abs]
  exact habs.trans (mul_le_mul_of_nonneg_right hbd (norm_nonneg h))

end CompleteTubular

end HypomonotoneProjection

section ProxRegularCorollaries

section CompleteProxRegular

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Every point within distance `< ρ` of a nonempty uniformly `ρ`-prox-regular set `S` admits a
unique nearest point in `S`. -/
theorem IsUniformlyProxRegular.mem_unpSet_of_infDist_lt {S : Set H} {ρ : ℝ≥0∞}
    (hS : IsUniformlyProxRegular S ρ) (hne : S.Nonempty) {w : H}
    (hw : ENNReal.ofReal (Metric.infDist w S) < ρ) : w ∈ Metric.unpSet S :=
  mem_unpSet_of_infDist_lt_of_hypomonotone hne hS.isClosed hS.pos hS.hypomonotone hw

/-- For a nonempty uniformly `ρ`-prox-regular set `S` and `ENNReal.ofReal (Metric.infDist w S) < ρ`,
`w - Metric.nearestPointProj S w` lies in `proximalNormalCone S (Metric.nearestPointProj S w)`. -/
theorem IsUniformlyProxRegular.sub_nearestPointProj_mem_proximalNormalCone {S : Set H} {ρ : ℝ≥0∞}
    (hS : IsUniformlyProxRegular S ρ) (hne : S.Nonempty) {w : H}
    (hw : ENNReal.ofReal (Metric.infDist w S) < ρ) :
    w - Metric.nearestPointProj S w ∈ proximalNormalCone S (Metric.nearestPointProj S w) :=
  sub_nearestPointProj_mem_proximalNormalCone_of_hypomonotone hne hS.isClosed hS.pos
    hS.hypomonotone hw

/-- Explicit norm Lipschitz estimate for `Metric.nearestPointProj S` on
`{w : H | Metric.infDist w S ≤ θ}` (`ENNReal.ofReal θ < ρ`) when `S` is nonempty and uniformly
`ρ`-prox-regular. -/
theorem IsUniformlyProxRegular.norm_nearestPointProj_sub_le {S : Set H} {ρ : ℝ≥0∞}
    (hS : IsUniformlyProxRegular S ρ) (hne : S.Nonempty) {θ : ℝ} (hθ : ENNReal.ofReal θ < ρ)
    {x y : H} (hx : Metric.infDist x S ≤ θ) (hy : Metric.infDist y S ≤ θ) :
    ‖Metric.nearestPointProj S x - Metric.nearestPointProj S y‖ ≤
      (1 - (ρ⁻¹).toReal * θ)⁻¹ * ‖x - y‖ :=
  norm_nearestPointProj_sub_le_of_hypomonotone hne hS.isClosed hS.pos hS.hypomonotone hθ hx hy

/-- Bundled `LipschitzOnWith` regularity of `Metric.nearestPointProj S` on
`{w : H | Metric.infDist w S ≤ θ}` (`ENNReal.ofReal θ < ρ`) when `S` is nonempty and uniformly
`ρ`-prox-regular. -/
theorem IsUniformlyProxRegular.lipschitzOnWith_nearestPointProj {S : Set H} {ρ : ℝ≥0∞}
    (hS : IsUniformlyProxRegular S ρ) (hne : S.Nonempty) {θ : ℝ} (hθ : ENNReal.ofReal θ < ρ) :
    LipschitzOnWith (Real.toNNReal (1 - (ρ⁻¹).toReal * θ)⁻¹)
      (Metric.nearestPointProj S) {w : H | Metric.infDist w S ≤ θ} :=
  lipschitzOnWith_nearestPointProj_of_hypomonotone hne hS.isClosed hS.pos hS.hypomonotone hθ

/-- Fréchet differentiability of `y ↦ Metric.infDist y S ^ 2` at `w` with
`ENNReal.ofReal (Metric.infDist w S) < ρ` when `S` is nonempty and uniformly `ρ`-prox-regular. -/
theorem IsUniformlyProxRegular.hasFDerivAt_infDist_sq {S : Set H} {ρ : ℝ≥0∞}
    (hS : IsUniformlyProxRegular S ρ) (hne : S.Nonempty) {w : H}
    (hw : ENNReal.ofReal (Metric.infDist w S) < ρ) :
    HasFDerivAt (fun y ↦ Metric.infDist y S ^ 2)
      ((2 : ℝ) • innerSL ℝ (w - Metric.nearestPointProj S w)) w :=
  hasFDerivAt_infDist_sq_of_hypomonotone hne hS.isClosed hS.pos hS.hypomonotone hw

end CompleteProxRegular

section InnerProxRegular

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- If `S` is uniformly `ρ`-prox-regular, `x ∈ S`, and `v ∈ proximalNormalCone S x` satisfies
`ENNReal.ofReal ‖v‖ < ρ`, then `x` is the unique nearest point to `x + v` in `S`. -/
theorem IsUniformlyProxRegular.metricProjSet_add_eq_singleton {S : Set H} {ρ : ℝ≥0∞}
    (hS : IsUniformlyProxRegular S ρ) {x v : H} (hx : x ∈ S)
    (hv : v ∈ proximalNormalCone S x) (hlt : ENNReal.ofReal ‖v‖ < ρ) :
    Metric.metricProjSet S (x + v) = {x} := by
  have hc_pos : 0 < 1 - (ρ⁻¹).toReal * ‖v‖ := one_sub_inv_toReal_mul_pos hS.pos hlt
  have hdiff : ∀ q ∈ S, (1 - (ρ⁻¹).toReal * ‖v‖) * ‖q - x‖ ^ 2 ≤ ‖(x + v) - q‖ ^ 2 - ‖v‖ ^ 2 := by
    intro q hq
    have hsq : ‖(x + v) - q‖ ^ 2 = ‖v‖ ^ 2 - 2 * ⟪v, q - x⟫_ℝ + ‖q - x‖ ^ 2 := by
      rw [show (x + v) - q = v - (q - x) by abel, norm_sub_sq_real]
    have hle := hS.inner_le hx hv hq
    linarith
  have hx_mem : x ∈ Metric.metricProjSet S (x + v) := by
    rw [Metric.mem_metricProjSet_iff_norm]
    refine ⟨hx, fun q hq ↦ ?_⟩
    rw [add_sub_cancel_left]
    nlinarith [hdiff q hq, mul_nonneg hc_pos.le (sq_nonneg ‖q - x‖),
      norm_nonneg v, norm_nonneg ((x + v) - q)]
  ext q
  simp only [mem_singleton_iff]
  refine ⟨fun hq ↦ ?_, fun hq ↦ hq ▸ hx_mem⟩
  obtain ⟨hqS, hle⟩ := Metric.mem_metricProjSet_iff_norm.mp hq
  have hqx := hle x hx
  rw [add_sub_cancel_left] at hqx
  have hsq_le : ‖(x + v) - q‖ ^ 2 ≤ ‖v‖ ^ 2 := by gcongr
  have hzero : ‖q - x‖ ^ 2 ≤ 0 := by nlinarith [hdiff q hqS]
  exact sub_eq_zero.mp (norm_eq_zero.mp (by nlinarith [norm_nonneg (q - x), sq_nonneg ‖q - x‖]))

/-- If `S` is uniformly `ρ`-prox-regular, `x ∈ S`, and `v ∈ proximalNormalCone S x` satisfies
`ENNReal.ofReal ‖v‖ < ρ`, then `Metric.nearestPointProj S (x + v) = x`. -/
theorem IsUniformlyProxRegular.nearestPointProj_add_eq_self {S : Set H} {ρ : ℝ≥0∞}
    (hS : IsUniformlyProxRegular S ρ) {x v : H} (hx : x ∈ S)
    (hv : v ∈ proximalNormalCone S x) (hlt : ENNReal.ofReal ‖v‖ < ρ) :
    Metric.nearestPointProj S (x + v) = x := by
  have hunp : x + v ∈ Metric.unpSet S := by
    rw [Metric.mem_unpSet_iff, Metric.hasUniqueNearestPoint_iff,
      IsUniformlyProxRegular.metricProjSet_add_eq_singleton hS hx hv hlt]
    exact ⟨x, rfl, fun _ h ↦ h⟩
  have hmem : x ∈ Metric.metricProjSet S (x + v) := by
    rw [IsUniformlyProxRegular.metricProjSet_add_eq_singleton hS hx hv hlt]
    exact mem_singleton x
  exact (Metric.eq_nearestPointProj_of_mem_unpSet hunp hmem).symm

end InnerProxRegular

end ProxRegularCorollaries

end PaperLib.Optimization
