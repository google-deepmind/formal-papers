module

public import PaperLib.Analysis.Variational.HistoryDependent.Operator
public import PaperLib.Optimization.VariationalAnalysis.HilbertClarke

import PaperLib.Optimization.GameTheory.VariationalInequality
import Mathlib.Topology.MetricSpace.Contracting

/-!
# History-Dependent Variational Inequalities, Normal-Cone Inclusions, and Problem Duality

Stationary and evolutionary history-dependent variational inequalities of the second kind,
history-dependent outward normal-cone inclusions for translating closed convex constraint sets, and
topological duality of abstract variational problems on $C([0, T], X)$.

## Main declarations

* `PaperLib.VariationalAnalysis.exists_affine_minorant_of_convexOn_lowerSemicontinuous`,
  `PaperLib.VariationalAnalysis.existsUnique_stationary_variationalInequality`,
  `PaperLib.VariationalAnalysis.stationaryVISol`,
  `PaperLib.VariationalAnalysis.stationaryVISol_mem`,
  `PaperLib.VariationalAnalysis.stationaryVISol_spec`,
  `PaperLib.VariationalAnalysis.stationaryVISol_eq`,
  `PaperLib.VariationalAnalysis.norm_sub_le_of_stationary_variationalInequality`,
  `PaperLib.VariationalAnalysis.norm_stationaryVISol_sub_le_add`,
  `PaperLib.VariationalAnalysis.norm_stationaryVISol_sub_le`,
  `PaperLib.VariationalAnalysis.lipschitzWith_stationaryVISol`,
  `PaperLib.VariationalAnalysis.bijective_of_stronglyMonotone_lipschitz`,
  `PaperLib.VariationalAnalysis.stronglyMonotoneHomeomorph`,
  `PaperLib.VariationalAnalysis.norm_stronglyMonotoneHomeomorph_symm_sub_le`,
  `PaperLib.VariationalAnalysis.lipschitzWith_stronglyMonotoneHomeomorph_symm`,
  `PaperLib.VariationalAnalysis.le_inner_stronglyMonotoneHomeomorph_symm_sub`,
  `PaperLib.VariationalAnalysis.le_inner_stronglyMonotoneHomeomorph_symm_sub_of_pos`.
* `PaperLib.ContinuousMap.existsUnique_historyDependentVISol`,
  `PaperLib.ContinuousMap.existsUnique_historyDependent_variationalInequality`,
  `PaperLib.ContinuousMap.historyDependentVISol`,
  `PaperLib.ContinuousMap.historyDependentVISol_mem`,
  `PaperLib.ContinuousMap.historyDependentVISol_spec`,
  `PaperLib.ContinuousMap.historyDependentVISol_eq`,
  `PaperLib.ContinuousMap.norm_historyDependentVISol_sub_le`,
  `PaperLib.ContinuousMap.existsUnique_historyDependentNormalConeSol`,
  `PaperLib.ContinuousMap.existsUnique_historyDependent_normalConeInclusion`,
  `PaperLib.ContinuousMap.historyDependentNormalConeSol`,
  `PaperLib.ContinuousMap.historyDependentNormalConeSol_spec`,
  `PaperLib.ContinuousMap.historyDependentNormalConeSol_eq`,
  `PaperLib.ContinuousMap.norm_historyDependentNormalConeSol_sub_le`.
* `PaperLib.VariationalAnalysis.IsProblemDualityOp`,
  `PaperLib.VariationalAnalysis.isProblemDualityOp_of_homeomorph`,
  `PaperLib.VariationalAnalysis.IsProblemDualityOp.toHomeomorph`,
  `PaperLib.VariationalAnalysis.AreDualProblems`,
  `PaperLib.VariationalAnalysis.areDualProblems_iff_exists_homeomorph`,
  `PaperLib.VariationalAnalysis.AreDualProblems.refl`,
  `PaperLib.VariationalAnalysis.AreDualProblems.symm`,
  `PaperLib.VariationalAnalysis.AreDualProblems.trans`,
  `PaperLib.VariationalAnalysis.IsProblemDualityOp.image_eq`,
  `PaperLib.VariationalAnalysis.IsProblemDualityOp.preimage_eq`,
  `PaperLib.VariationalAnalysis.IsProblemDualityOp.nonempty_iff`,
  `PaperLib.VariationalAnalysis.IsProblemDualityOp.existsUnique_iff`,
  `PaperLib.VariationalAnalysis.AreDualProblems.nonempty_iff`,
  `PaperLib.VariationalAnalysis.AreDualProblems.existsUnique_iff`,
  `PaperLib.ContinuousMap.isProblemDualityOp_addPointwiseCLM`,
  `PaperLib.ContinuousMap.areDualProblems_of_addPointwiseCLM`.

## References

* W. Han, S. Migórski, and M. Sofonea, *A Class of Variational-Hemivariational Inequalities with
  Applications to Frictional Contact Problems*, SIAM Journal on Mathematical Analysis (2014),
  DOI `10.1137/140963248`.
* M. Sofonea and A. Matei, *History-dependent quasi-variational inequalities arising in contact
  mechanics*, European Journal of Applied Mathematics (2011), DOI `10.1017/s0956792511000192`.
* K. Bartosz and M. Sofonea, *The Rothe Method for Variational-Hemivariational Inequalities with
  Applications to Contact Mechanics*, SIAM Journal on Mathematical Analysis (2016),
  DOI `10.1137/151005610`.
* H. Attouch, G. Buttazzo, and G. Michaille, *Variational Analysis in Sobolev and BV Spaces*,
  Society for Industrial and Applied Mathematics (2006), DOI `10.1137/1.9780898718782`.
* H. Brezis, *Functional Analysis, Sobolev Spaces and Partial Differential Equations*,
  Springer (2010), DOI `10.1007/978-0-387-70914-7`.
* Piotr Bartman, Anna Ochal, Mircea Sofonea, *Duality Arguments in the Analysis of a
  Viscoelastic Contact Problem*, arXiv:2309.04356 (2023) (source licensed under CC BY 4.0).
-/

public section

open Filter Set Real Topology
open scoped NNReal InnerProductSpace

/-! ### 1. Stationary Elliptic Variational Inequalities of the Second Kind -/

namespace PaperLib.VariationalAnalysis

section AffineMinorant
variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]

/-- Every convex lower semicontinuous functional $j \colon X \to \mathbb{R}$ on a real Hilbert space
admits a continuous affine minorant $v \mapsto \langle \xi_0, v \rangle + c_0 \le j(v)$. -/
theorem exists_affine_minorant_of_convexOn_lowerSemicontinuous {j : X → ℝ}
    (hj_conv : ConvexOn ℝ Set.univ j) (hj_lsc : LowerSemicontinuous j) :
    ∃ (ξ₀ : X) (c₀ : ℝ), ∀ v : X, ⟪ξ₀, v⟫_ℝ + c₀ ≤ j v := by
  let E : Set (WithLp 2 (X × ℝ)) := {p : WithLp 2 (X × ℝ) | j p.fst ≤ p.snd}
  have hE_ne : E.Nonempty := ⟨WithLp.toLp 2 ((0 : X), j 0), by simp [E]⟩
  have hfst_cont : Continuous (fun p : WithLp 2 (X × ℝ) ↦ p.fst) :=
    continuous_fst.comp (WithLp.prodContinuousLinearEquiv 2 ℝ X ℝ).continuous
  have hsnd_cont : Continuous (fun p : WithLp 2 (X × ℝ) ↦ p.snd) :=
    continuous_snd.comp (WithLp.prodContinuousLinearEquiv 2 ℝ X ℝ).continuous
  have hE_closed : IsClosed E := by
    rw [← isOpen_compl_iff, Metric.isOpen_iff]; intro p hp
    have hlt : p.snd < j p.fst := lt_of_not_ge hp
    let c := (p.snd + j p.fst) / 2
    have hU : IsOpen {q : WithLp 2 (X × ℝ) | c < j q.fst ∧ q.snd < c} :=
      ((hj_lsc.isOpen_preimage c).preimage hfst_cont).inter (isOpen_gt' c |>.preimage hsnd_cont)
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hU p ⟨by dsimp [c]; linarith,
      by dsimp [c]; linarith⟩
    exact ⟨ε, hε, fun q hq hqE ↦ by
      have ⟨h1, h2⟩ := hball hq; have hqE' : j q.fst ≤ q.snd := hqE; linarith⟩
  have hE_conv : Convex ℝ E := fun p₁ hp₁ p₂ hp₂ a b ha hb hab ↦
    (hj_conv.2 trivial trivial ha hb hab).trans
      (add_le_add (mul_le_mul_of_nonneg_left hp₁ ha) (mul_le_mul_of_nonneg_left hp₂ hb))
  let q₀ : WithLp 2 (X × ℝ) := WithLp.toLp 2 ((0 : X), j 0 - 1)
  let p := GameTheory.hilbertProjection E hE_ne hE_closed.isComplete hE_conv q₀
  have hp_mem : j p.fst ≤ p.snd :=
    GameTheory.hilbertProjection_mem E hE_ne hE_closed.isComplete hE_conv q₀
  have hp_vi : ∀ z ∈ E, ⟪q₀ - p, z - p⟫_ℝ ≤ 0 := fun z hz ↦
    GameTheory.inner_hilbertProjection_le_zero hE_ne hE_closed.isComplete hE_conv q₀ hz
  have hp_inner (x : X) (r : ℝ) : ⟪q₀ - p, WithLp.toLp 2 (x, r) - p⟫_ℝ =
      ⟪-p.fst, x - p.fst⟫_ℝ + (j 0 - 1 - p.snd) * (r - p.snd) := by
    rw [WithLp.prod_inner_apply]; simp [q₀, RCLike.inner_apply, mul_comm]
  let δ : ℝ := p.snd - (j 0 - 1)
  have hδ_nonneg : 0 ≤ δ := by
    have h1 := hp_vi (WithLp.toLp 2 (p.fst, p.snd + 1)) (by change j p.fst ≤ p.snd + 1; linarith)
    rw [hp_inner] at h1
    simp only [sub_self, inner_zero_right, zero_add, add_sub_cancel_left, mul_one] at h1
    dsimp [δ]; linarith
  have hδ_pos : 0 < δ := lt_of_le_of_ne hδ_nonneg fun h0 ↦ by
    have h0' : p.snd = j 0 - 1 := by dsimp [δ] at h0; linarith
    have h2 := hp_vi (WithLp.toLp 2 ((0 : X), j 0)) (by simp [E])
    rw [hp_inner, h0'] at h2
    simp only [zero_sub, inner_neg_left, inner_neg_right, neg_neg, sub_self, zero_mul, add_zero,
      real_inner_self_nonpos] at h2
    rw [h2] at hp_mem; linarith
  refine ⟨-(δ⁻¹ • p.fst), p.snd + δ⁻¹ * ⟪p.fst, p.fst⟫_ℝ, fun v ↦ ?_⟩
  have hvi := hp_vi (WithLp.toLp 2 (v, j v)) (by simp [E])
  rw [hp_inner] at hvi
  have hrew : ⟪-p.fst, v - p.fst⟫_ℝ + (j 0 - 1 - p.snd) * (j v - p.snd) =
      -⟪p.fst, v⟫_ℝ + ⟪p.fst, p.fst⟫_ℝ - δ * (j v - p.snd) := by
    rw [inner_neg_left, inner_sub_right]; dsimp [δ]; ring
  rw [hrew] at hvi
  have hmul := mul_le_mul_of_nonneg_left
    (show -⟪p.fst, v⟫_ℝ + ⟪p.fst, p.fst⟫_ℝ ≤ δ * (j v - p.snd) by linarith)
    (inv_nonneg.mpr hδ_pos.le)
  have hlin : δ⁻¹ * (-⟪p.fst, v⟫_ℝ + ⟪p.fst, p.fst⟫_ℝ) =
      ⟪-(δ⁻¹ • p.fst), v⟫_ℝ + δ⁻¹ * ⟪p.fst, p.fst⟫_ℝ := by
    rw [inner_neg_left, real_inner_smul_left]; ring
  linarith [inv_mul_cancel_left₀ hδ_pos.ne' (j v - p.snd)]
end AffineMinorant

section StationaryVIStability
variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]

/-- Quantitative forcing-and-functional perturbation stability for solutions of stationary
variational inequalities of the second kind (valid in any real inner product space). -/
theorem norm_sub_le_of_stationary_variationalInequality {K : Set X} {A : X → X} {m_A : ℝ}
    (hm_A : 0 < m_A) (hA_mono : ∀ u₁ u₂ : X, m_A * ‖u₁ - u₂‖ ^ 2 ≤ ⟪A u₁ - A u₂, u₁ - u₂⟫_ℝ)
    {j₁ j₂ : X → ℝ} {δ : ℝ} (hδ : 0 ≤ δ)
    (hj_diff : ∀ v₁ ∈ K, ∀ v₂ ∈ K, |(j₁ v₂ - j₁ v₁) - (j₂ v₂ - j₂ v₁)| ≤ δ * ‖v₂ - v₁‖)
    {f₁ f₂ u₁ u₂ : X} (hu₁K : u₁ ∈ K)
    (hu₁ : ∀ v ∈ K, ⟪f₁, v - u₁⟫_ℝ ≤ ⟪A u₁, v - u₁⟫_ℝ + j₁ v - j₁ u₁) (hu₂K : u₂ ∈ K)
    (hu₂ : ∀ v ∈ K, ⟪f₂, v - u₂⟫_ℝ ≤ ⟪A u₂, v - u₂⟫_ℝ + j₂ v - j₂ u₂) :
    ‖u₁ - u₂‖ ≤ m_A⁻¹ * (‖f₁ - f₂‖ + δ) := by
  by_cases h0 : ‖u₁ - u₂‖ = 0
  · rw [h0]; positivity
  · have hpos : 0 < ‖u₁ - u₂‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
    have h1 := hu₁ u₂ hu₂K; have h2 := hu₂ u₁ hu₁K
    rw [show u₂ - u₁ = -(u₁ - u₂) by abel, inner_neg_right, inner_neg_right] at h1
    have hA_diff : ⟪A u₁ - A u₂, u₁ - u₂⟫_ℝ ≤
        ⟪f₁ - f₂, u₁ - u₂⟫_ℝ + ((j₁ u₂ - j₁ u₁) - (j₂ u₂ - j₂ u₁)) := by
      rw [inner_sub_left, inner_sub_left]; linarith
    have habs := hj_diff u₁ hu₁K u₂ hu₂K; rw [norm_sub_rev u₂ u₁] at habs
    have hmono : m_A * ‖u₁ - u₂‖ * ‖u₁ - u₂‖ ≤ (‖f₁ - f₂‖ + δ) * ‖u₁ - u₂‖ := calc
      m_A * ‖u₁ - u₂‖ * ‖u₁ - u₂‖ = m_A * ‖u₁ - u₂‖ ^ 2 := by ring
      _ ≤ ⟪A u₁ - A u₂, u₁ - u₂⟫_ℝ := hA_mono u₁ u₂
      _ ≤ ⟪f₁ - f₂, u₁ - u₂⟫_ℝ + ((j₁ u₂ - j₁ u₁) - (j₂ u₂ - j₂ u₁)) := hA_diff
      _ ≤ ‖f₁ - f₂‖ * ‖u₁ - u₂‖ + δ * ‖u₁ - u₂‖ :=
          add_le_add (real_inner_le_norm _ _) ((le_abs_self _).trans habs)
      _ = (‖f₁ - f₂‖ + δ) * ‖u₁ - u₂‖ := by ring
    exact (le_inv_mul_iff₀ hm_A).mpr (le_of_mul_le_mul_right hmono hpos)

private noncomputable def proxObj {j : X → ℝ} (ρ : ℝ) (w v : X) : ℝ :=
  (1 / 2 : ℝ) * ‖v - w‖ ^ 2 + ρ * j v

private theorem quarter_norm_sub_sq_le_proxObj {j : X → ℝ} (hj_conv : ConvexOn ℝ Set.univ j)
    {ρ : ℝ} (hρ : 0 < ρ) (w v₁ v₂ : X) :
    (1 / 8 : ℝ) * ‖v₁ - v₂‖ ^ 2 ≤
      (1 / 2 : ℝ) * proxObj (j := j) ρ w v₁ + (1 / 2 : ℝ) * proxObj (j := j) ρ w v₂ -
        proxObj (j := j) ρ w ((1 / 2 : ℝ) • v₁ + (1 / 2 : ℝ) • v₂) := by
  let m := (1 / 2 : ℝ) • v₁ + (1 / 2 : ℝ) • v₂
  have hdiff : (v₁ - w) - (v₂ - w) = v₁ - v₂ := by abel
  have hsum : (v₁ - w) + (v₂ - w) = (2 : ℝ) • (m - w) := by
    dsimp [m]; rw [smul_sub, smul_add, smul_smul, smul_smul]; norm_num; rw [two_smul]; abel
  have hnorm_sum : ‖(v₁ - w) + (v₂ - w)‖ ^ 2 = 4 * ‖m - w‖ ^ 2 := by
    rw [hsum, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]; ring
  have hpar_sq : ‖v₁ - v₂‖ ^ 2 + 4 * ‖m - w‖ ^ 2 = 2 * ‖v₁ - w‖ ^ 2 + 2 * ‖v₂ - w‖ ^ 2 := by
    rw [← hdiff, ← hnorm_sum, norm_add_sq_real, norm_sub_sq_real]; ring
  have hj_mid : j m ≤ (1 / 2 : ℝ) * j v₁ + (1 / 2 : ℝ) * j v₂ := by
    simpa [m, smul_eq_mul] using
      hj_conv.2 trivial trivial (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num)
  dsimp [proxObj]; linarith [mul_le_mul_of_nonneg_left hj_mid hρ.le]
end StationaryVIStability

section StationaryVIExistence
variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]

private theorem bddBelow_proxObj {K : Set X} {j : X → ℝ} (hj_conv : ConvexOn ℝ Set.univ j)
    (hj_lsc : LowerSemicontinuous j) {ρ : ℝ} (hρ : 0 < ρ) (w : X) :
    BddBelow (proxObj (j := j) ρ w '' K) := by
  obtain ⟨ξ₀, c₀, hmin⟩ := exists_affine_minorant_of_convexOn_lowerSemicontinuous hj_conv hj_lsc
  refine ⟨ρ * c₀ + (1 / 2 : ℝ) * ‖w‖ ^ 2 - (1 / 2 : ℝ) * ‖w - ρ • ξ₀‖ ^ 2, ?_⟩
  rintro _ ⟨v, _, rfl⟩
  have hjv := mul_le_mul_of_nonneg_left (hmin v) hρ.le
  have hsq1 : ‖v - w‖ ^ 2 = ‖v‖ ^ 2 - 2 * ⟪v, w⟫_ℝ + ‖w‖ ^ 2 := norm_sub_sq_real v w
  have hsq2 : ‖v - (w - ρ • ξ₀)‖ ^ 2 =
      ‖v‖ ^ 2 - 2 * ⟪v, w⟫_ℝ + 2 * ρ * ⟪ξ₀, v⟫_ℝ + ‖w - ρ • ξ₀‖ ^ 2 := by
    rw [norm_sub_sq_real, inner_sub_right, real_inner_smul_right, real_inner_comm v ξ₀]; ring
  dsimp [proxObj]; linarith [show 0 ≤ (1 / 2 : ℝ) * ‖v - (w - ρ • ξ₀)‖ ^ 2 by positivity]

private theorem existsUnique_proxResolvent {K : Set X} (hK_ne : K.Nonempty)
    (hK_closed : IsClosed K) (hK_conv : Convex ℝ K) {j : X → ℝ}
    (hj_conv : ConvexOn ℝ Set.univ j) (hj_lsc : LowerSemicontinuous j) {ρ : ℝ} (hρ : 0 < ρ)
    (w : X) :
    ∃! u : X, u ∈ K ∧ ∀ v ∈ K, 0 ≤ ⟪u - w, v - u⟫_ℝ + ρ * (j v - j u) := by
  let Φ := proxObj (j := j) ρ w
  have hρj_lsc : LowerSemicontinuous (fun v : X ↦ ρ * j v) := by
    rw [lowerSemicontinuous_iff_isOpen_preimage]; intro y
    have heq : (fun v : X ↦ ρ * j v) ⁻¹' Ioi y = j ⁻¹' Ioi (y / ρ) := by
      ext v; simp [div_lt_iff₀ hρ, mul_comm ρ]
    rw [heq]; exact hj_lsc.isOpen_preimage (y / ρ)
  have hΦ_lsc : LowerSemicontinuous Φ :=
    (by fun_prop : Continuous fun v : X ↦ (1 / 2 : ℝ) * ‖v - w‖ ^ 2).lowerSemicontinuous.add
      hρj_lsc
  have hbdd : BddBelow (Φ '' K) := bddBelow_proxObj hj_conv hj_lsc hρ w
  let μ := sInf (Φ '' K)
  have hex_seq : ∀ n : ℕ, ∃ v ∈ K, Φ v < μ + 1 / ((n : ℝ) + 1) := fun n ↦ by
    obtain ⟨_, ⟨v, hvK, rfl⟩, hy⟩ := exists_lt_of_csInf_lt (hK_ne.image Φ)
      (lt_add_of_pos_right μ (by positivity : 0 < 1 / ((n : ℝ) + 1)))
    exact ⟨v, hvK, hy⟩
  choose seq hseq_mem hseq_lt using hex_seq
  have hseq_bound : ∀ v₁ ∈ K, ∀ v₂ ∈ K,
      (1 / 8 : ℝ) * ‖v₁ - v₂‖ ^ 2 ≤ (1 / 2 : ℝ) * (Φ v₁ - μ) + (1 / 2 : ℝ) * (Φ v₂ - μ) := by
    intro v₁ hv₁ v₂ hv₂
    have hμ_le : μ ≤ Φ ((1 / 2 : ℝ) • v₁ + (1 / 2 : ℝ) • v₂) :=
      csInf_le hbdd ⟨_, hK_conv hv₁ hv₂ (by norm_num) (by norm_num) (by norm_num), rfl⟩
    have hq := quarter_norm_sub_sq_le_proxObj hj_conv hρ w v₁ v₂
    dsimp [Φ] at hμ_le ⊢; linarith
  have hcauchy : CauchySeq seq := by
    rw [Metric.cauchySeq_iff]; intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_gt (8 / ε ^ 2)
    refine ⟨N, fun m hm n hn ↦ ?_⟩; rw [dist_eq_norm]
    have hN_pos : (0 : ℝ) < (N : ℝ) + 1 := by positivity
    have hm_le : 1 / ((m : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) :=
      one_div_le_one_div_of_le hN_pos (by exact_mod_cast Nat.add_le_add_right hm 1)
    have hn_le : 1 / ((n : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) :=
      one_div_le_one_div_of_le hN_pos (by exact_mod_cast Nat.add_le_add_right hn 1)
    have hsq_le : ‖seq m - seq n‖ ^ 2 ≤ 8 * (1 / ((N : ℝ) + 1)) := by
      linarith [hseq_bound (seq m) (hseq_mem m) (seq n) (hseq_mem n), hseq_lt m, hseq_lt n]
    have h8_lt : 8 * (1 / ((N : ℝ) + 1)) < ε ^ 2 := by
      rw [mul_one_div]
      have hN' : 8 / ε ^ 2 < (N : ℝ) + 1 := hN.trans (lt_add_one (N : ℝ))
      rwa [div_lt_iff₀ (sq_pos_of_pos hε), mul_comm, ← div_lt_iff₀ hN_pos] at hN'
    nlinarith [norm_nonneg (seq m - seq n), hsq_le.trans_lt h8_lt]
  obtain ⟨u, hu_tend⟩ := cauchySeq_tendsto_of_complete hcauchy
  have huK : u ∈ K := hK_closed.mem_of_tendsto hu_tend (Eventually.of_forall hseq_mem)
  have hu_min : ∀ v ∈ K, Φ u ≤ Φ v := by
    have hΦu_le : Φ u ≤ μ := by
      by_contra hgt; push Not at hgt; let c := (μ + Φ u) / 2
      obtain ⟨N₁, hN₁⟩ := Filter.eventually_atTop.mp (hu_tend.eventually
        ((hΦ_lsc.isOpen_preimage c).mem_nhds (show c < Φ u by dsimp [c]; linarith)))
      obtain ⟨N₂, hN₂⟩ := exists_nat_gt (1 / (c - μ)); let n := max N₁ N₂
      have hpos_cm : 0 < c - μ := by dsimp [c]; linarith
      have hn_gt : 1 / (c - μ) < (n : ℝ) + 1 :=
        (hN₂.trans_le (by exact_mod_cast le_max_right N₁ N₂)).trans (lt_add_one _)
      have hinv : 1 / ((n : ℝ) + 1) < c - μ := by
        rwa [div_lt_iff₀ hpos_cm, mul_comm, ← div_lt_iff₀ (by positivity)] at hn_gt
      have hc1 : c < Φ (seq n) := hN₁ n (le_max_left _ _)
      linarith [hseq_lt n]
    exact fun v hvK ↦ hΦu_le.trans (csInf_le hbdd ⟨v, hvK, rfl⟩)
  have hu_vi : ∀ v ∈ K, 0 ≤ ⟪u - w, v - u⟫_ℝ + ρ * (j v - j u) := by
    intro v hvK; by_contra hneg; push Not at hneg
    set S := ⟪u - w, v - u⟫_ℝ + ρ * (j v - j u)
    by_cases hv_eq : ‖v - u‖ = 0
    · have hvu : v = u := sub_eq_zero.mp (norm_eq_zero.mp hv_eq)
      subst hvu; simp [S] at hneg
    · have hv_pos : 0 < ‖v - u‖ ^ 2 :=
        sq_pos_of_pos (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hv_eq))
      let θ := min ((1 / 2 : ℝ)) ((-S) / ‖v - u‖ ^ 2)
      have hθ_pos : 0 < θ := lt_min (by norm_num) (div_pos (by linarith) hv_pos)
      have hθ_lt1 : θ < 1 := (min_le_left _ _).trans_lt (by norm_num)
      let z := (1 - θ) • u + θ • v
      have hmin_z : Φ u ≤ Φ z := hu_min z (hK_conv huK hvK (by linarith) hθ_pos.le (by ring))
      have hj_z : j z ≤ (1 - θ) * j u + θ * j v := by
        simpa [z, smul_eq_mul] using
          hj_conv.2 trivial trivial (by linarith : 0 ≤ 1 - θ) hθ_pos.le (by ring)
      have hsub_z : z - w = (u - w) + θ • (v - u) := by
        dsimp [z]; rw [sub_smul, one_smul, smul_sub]; abel
      have hnorm_z : ‖z - w‖ ^ 2 =
          ‖u - w‖ ^ 2 + 2 * θ * ⟪u - w, v - u⟫_ℝ + θ ^ 2 * ‖v - u‖ ^ 2 := by
        rw [hsub_z, norm_add_sq_real, real_inner_smul_right, norm_smul,
          Real.norm_of_nonneg hθ_pos.le]; ring
      have hineq : 0 ≤ θ * S + (1 / 2 : ℝ) * θ ^ 2 * ‖v - u‖ ^ 2 := by
        dsimp [Φ, proxObj] at hmin_z; dsimp [S]; rw [hnorm_z] at hmin_z
        linarith [mul_le_mul_of_nonneg_left hj_z hρ.le]
      have hdiv_θ : 0 ≤ S + (1 / 2 : ℝ) * θ * ‖v - u‖ ^ 2 :=
        nonneg_of_mul_nonneg_right (by linarith : 0 ≤ θ * (S + (1 / 2 : ℝ) * θ * ‖v - u‖ ^ 2))
          hθ_pos
      have hθ_le : θ * ‖v - u‖ ^ 2 ≤ -S :=
        (le_div_iff₀ hv_pos).mp (min_le_right ((1 / 2 : ℝ)) ((-S) / ‖v - u‖ ^ 2))
      linarith
  refine ⟨u, ⟨huK, hu_vi⟩, fun u' ⟨hu'K, hu'_vi⟩ ↦ ?_⟩
  have h1 := hu_vi u' hu'K; have h2 := hu'_vi u huK
  rw [show u' - u = -(u - u') by abel, inner_neg_right] at h1
  have hself : ⟪u - u', u - u'⟫_ℝ ≤ 0 := by
    have hdiff : (u - w) - (u' - w) = u - u' := by abel
    have hip := inner_sub_left (𝕜 := ℝ) (u - w) (u' - w) (u - u')
    nth_rw 1 [← hdiff]; linarith
  exact (sub_eq_zero.mp (real_inner_self_nonpos.mp hself)).symm

/-- **Stationary Elliptic Variational Inequality of the Second Kind**: for a nonempty closed convex
subset $K \subset X$ of a real Hilbert space $X$, an $m_A$-strongly monotone $L_A$-Lipschitz
operator $A \colon X \to X$, a convex lower semicontinuous functional $j \colon X \to \mathbb{R}$,
and any forcing vector $f \in X$, there exists a unique $u \in K$ satisfying
$\langle f, v - u \rangle \le \langle A u, v - u \rangle + j(v) - j(u)$ for all $v \in K$. -/
theorem existsUnique_stationary_variationalInequality {K : Set X} (hK_ne : K.Nonempty)
    (hK_closed : IsClosed K) (hK_conv : Convex ℝ K) {A : X → X} {m_A : ℝ} (hm_A : 0 < m_A)
    (hA_mono : ∀ u₁ u₂ : X, m_A * ‖u₁ - u₂‖ ^ 2 ≤ ⟪A u₁ - A u₂, u₁ - u₂⟫_ℝ) {L_A : ℝ≥0}
    (hA_lip : LipschitzWith L_A A) {j : X → ℝ} (hj_conv : ConvexOn ℝ Set.univ j)
    (hj_lsc : LowerSemicontinuous j) (f : X) :
    ∃! u : X, u ∈ K ∧ ∀ v ∈ K, ⟪f, v - u⟫_ℝ ≤ ⟪A u, v - u⟫_ℝ + j v - j u := by
  let L_tilde : ℝ := max (L_A : ℝ) (m_A + 1)
  have hL_gt_m : m_A < L_tilde := (lt_add_one m_A).trans_le (le_max_right _ _)
  have hL_pos : 0 < L_tilde := hm_A.trans hL_gt_m
  let ρ : ℝ := m_A / L_tilde ^ 2; have hρ : 0 < ρ := by positivity
  let J : X → X := fun w ↦
    (existsUnique_proxResolvent hK_ne hK_closed hK_conv hj_conv hj_lsc hρ w).choose
  have hJ_mem : ∀ w, J w ∈ K := fun w ↦
    (existsUnique_proxResolvent hK_ne hK_closed hK_conv hj_conv hj_lsc hρ w).choose_spec.1.1
  have hJ_vi : ∀ w, ∀ v ∈ K, 0 ≤ ⟪J w - w, v - J w⟫_ℝ + ρ * (j v - j (J w)) := fun w ↦
    (existsUnique_proxResolvent hK_ne hK_closed hK_conv hj_conv hj_lsc hρ w).choose_spec.1.2
  have hJ_eq : ∀ w u, u ∈ K → (∀ v ∈ K, 0 ≤ ⟪u - w, v - u⟫_ℝ + ρ * (j v - j u)) → J w = u :=
    fun w u huK hu ↦
      ((existsUnique_proxResolvent hK_ne hK_closed hK_conv hj_conv hj_lsc hρ w).choose_spec.2
        u ⟨huK, hu⟩).symm
  have hJ_nonexp : ∀ w₁ w₂ : X, ‖J w₁ - J w₂‖ ≤ ‖w₁ - w₂‖ := by
    intro w₁ w₂; by_cases h0 : ‖J w₁ - J w₂‖ = 0
    · rw [h0]; exact norm_nonneg _
    · have hpos : 0 < ‖J w₁ - J w₂‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
      have h1 := hJ_vi w₁ (J w₂) (hJ_mem w₂); have h2 := hJ_vi w₂ (J w₁) (hJ_mem w₁)
      rw [show J w₂ - J w₁ = -(J w₁ - J w₂) by abel, inner_neg_right] at h1
      have hip : ⟪(J w₁ - w₁) - (J w₂ - w₂), J w₁ - J w₂⟫_ℝ ≤ 0 := by
        rw [inner_sub_left]; linarith
      rw [show (J w₁ - w₁) - (J w₂ - w₂) = (J w₁ - J w₂) - (w₁ - w₂) by abel,
        inner_sub_left, real_inner_self_eq_norm_sq] at hip
      have hmul : ‖J w₁ - J w₂‖ * ‖J w₁ - J w₂‖ ≤ ‖w₁ - w₂‖ * ‖J w₁ - J w₂‖ := calc
        ‖J w₁ - J w₂‖ * ‖J w₁ - J w₂‖ = ‖J w₁ - J w₂‖ ^ 2 := by ring
        _ ≤ ⟪w₁ - w₂, J w₁ - J w₂⟫_ℝ := by linarith
        _ ≤ ‖w₁ - w₂‖ * ‖J w₁ - J w₂‖ := real_inner_le_norm _ _
      exact le_of_mul_le_mul_right hmul hpos
  let T_map : X → X := fun u ↦ J (u - ρ • A u + ρ • f)
  let k_real : ℝ := Real.sqrt (1 - m_A ^ 2 / L_tilde ^ 2)
  have hfrac_pos : 0 < m_A ^ 2 / L_tilde ^ 2 := by positivity
  have hfrac_lt1 : m_A ^ 2 / L_tilde ^ 2 < 1 :=
    (div_lt_one (sq_pos_of_pos hL_pos)).mpr (pow_lt_pow_left₀ hL_gt_m hm_A.le (by decide))
  have hk_nonneg : 0 ≤ k_real := Real.sqrt_nonneg _
  have hk_lt1 : (Real.toNNReal k_real : ℝ) < 1 := by
    rw [Real.coe_toNNReal k_real hk_nonneg]
    exact (Real.sqrt_lt' zero_lt_one).mpr (by rw [one_pow]; linarith)
  have hT_contr : ContractingWith (Real.toNNReal k_real) T_map := by
    refine ⟨by exact_mod_cast hk_lt1, LipschitzWith.of_dist_le_mul fun u₁ u₂ ↦ ?_⟩
    rw [Real.coe_toNNReal k_real hk_nonneg, dist_eq_norm, dist_eq_norm]
    have hA_le : ‖A u₁ - A u₂‖ ≤ L_tilde * ‖u₁ - u₂‖ :=
      (hA_lip.norm_sub_le u₁ u₂).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
    have hA_sq : ‖A u₁ - A u₂‖ ^ 2 ≤ L_tilde ^ 2 * ‖u₁ - u₂‖ ^ 2 := by
      simpa only [mul_pow] using pow_le_pow_left₀ (norm_nonneg _) hA_le 2
    have hstep_sub : (u₁ - ρ • A u₁ + ρ • f) - (u₂ - ρ • A u₂ + ρ • f) =
        (u₁ - u₂) - ρ • (A u₁ - A u₂) := by rw [smul_sub]; abel
    have hsq : ‖T_map u₁ - T_map u₂‖ ^ 2 ≤ (k_real * ‖u₁ - u₂‖) ^ 2 := calc
      ‖T_map u₁ - T_map u₂‖ ^ 2
        ≤ ‖(u₁ - ρ • A u₁ + ρ • f) - (u₂ - ρ • A u₂ + ρ • f)‖ ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) (hJ_nonexp _ _) 2
      _ = ‖(u₁ - u₂) - ρ • (A u₁ - A u₂)‖ ^ 2 := by rw [hstep_sub]
      _ = ‖u₁ - u₂‖ ^ 2 - 2 * ρ * ⟪A u₁ - A u₂, u₁ - u₂⟫_ℝ + ρ ^ 2 * ‖A u₁ - A u₂‖ ^ 2 := by
          rw [norm_sub_sq_real, real_inner_smul_right, real_inner_comm (u₁ - u₂),
            norm_smul, Real.norm_of_nonneg hρ.le]; ring
      _ ≤ ‖u₁ - u₂‖ ^ 2 - 2 * ρ * (m_A * ‖u₁ - u₂‖ ^ 2) +
            ρ ^ 2 * (L_tilde ^ 2 * ‖u₁ - u₂‖ ^ 2) := by
          have hm1 := mul_le_mul_of_nonneg_left (hA_mono u₁ u₂) (by positivity : 0 ≤ 2 * ρ)
          have hm2 := mul_le_mul_of_nonneg_left hA_sq (sq_nonneg ρ)
          linarith
      _ = (1 - m_A ^ 2 / L_tilde ^ 2) * ‖u₁ - u₂‖ ^ 2 := by dsimp [ρ]; field_simp; ring
      _ = (k_real * ‖u₁ - u₂‖) ^ 2 := by rw [mul_pow, Real.sq_sqrt (by linarith)]
    exact le_of_sq_le_sq hsq (mul_nonneg hk_nonneg (norm_nonneg _))
  have hT_iff (u : X) : T_map u = u ↔
      (u ∈ K ∧ ∀ v ∈ K, ⟪f, v - u⟫_ℝ ≤ ⟪A u, v - u⟫_ℝ + j v - j u) := by
    refine ⟨fun hfp ↦ ⟨hfp ▸ hJ_mem _, fun v hvK ↦ ?_⟩, fun ⟨huK, hu_vi⟩ ↦ ?_⟩
    · have hvi := hJ_vi (u - ρ • A u + ρ • f) v hvK
      rw [show J (u - ρ • A u + ρ • f) = u from hfp,
        show u - (u - ρ • A u + ρ • f) = ρ • A u - ρ • f by abel,
        inner_sub_left, real_inner_smul_left, real_inner_smul_left] at hvi
      have hnn := nonneg_of_mul_nonneg_right
        (by linarith : 0 ≤ ρ * (⟪A u, v - u⟫_ℝ - ⟪f, v - u⟫_ℝ + j v - j u)) hρ
      linarith
    · refine hJ_eq (u - ρ • A u + ρ • f) u huK fun v hvK ↦ ?_
      rw [show u - (u - ρ • A u + ρ • f) = ρ • A u - ρ • f by abel,
        inner_sub_left, real_inner_smul_left, real_inner_smul_left]
      have hmul := mul_nonneg hρ.le
        (show 0 ≤ ⟪A u, v - u⟫_ℝ - ⟪f, v - u⟫_ℝ + j v - j u by linarith [hu_vi v hvK])
      linarith
  let u_star := ContractingWith.fixedPoint T_map hT_contr
  exact ⟨u_star, (hT_iff u_star).mp hT_contr.fixedPoint_isFixedPt,
    fun u' hu' ↦ hT_contr.fixedPoint_unique ((hT_iff u').mpr hu')⟩

/-- Solution operator $\mathcal{G}(f) \in K$ of the stationary variational inequality of the second
kind associated with forcing $f \in X$. -/
noncomputable def stationaryVISol {K : Set X} (hK_ne : K.Nonempty) (hK_closed : IsClosed K)
    (hK_conv : Convex ℝ K) {A : X → X} {m_A : ℝ} (hm_A : 0 < m_A)
    (hA_mono : ∀ u₁ u₂ : X, m_A * ‖u₁ - u₂‖ ^ 2 ≤ ⟪A u₁ - A u₂, u₁ - u₂⟫_ℝ) {L_A : ℝ≥0}
    (hA_lip : LipschitzWith L_A A) {j : X → ℝ} (hj_conv : ConvexOn ℝ Set.univ j)
    (hj_lsc : LowerSemicontinuous j) (f : X) : X :=
  (existsUnique_stationary_variationalInequality hK_ne hK_closed hK_conv hm_A hA_mono hA_lip
    hj_conv hj_lsc f).choose

/-- Definitional unfolding of `PaperLib.VariationalAnalysis.stationaryVISol`. -/
theorem stationaryVISol_def {K : Set X} (hK_ne : K.Nonempty) (hK_closed : IsClosed K)
    (hK_conv : Convex ℝ K) {A : X → X} {m_A : ℝ} (hm_A : 0 < m_A)
    (hA_mono : ∀ u₁ u₂ : X, m_A * ‖u₁ - u₂‖ ^ 2 ≤ ⟪A u₁ - A u₂, u₁ - u₂⟫_ℝ) {L_A : ℝ≥0}
    (hA_lip : LipschitzWith L_A A) {j : X → ℝ} (hj_conv : ConvexOn ℝ Set.univ j)
    (hj_lsc : LowerSemicontinuous j) (f : X) :
    stationaryVISol hK_ne hK_closed hK_conv hm_A hA_mono hA_lip hj_conv hj_lsc f =
      (existsUnique_stationary_variationalInequality hK_ne hK_closed hK_conv hm_A hA_mono hA_lip
        hj_conv hj_lsc f).choose := by rfl

/-- Constraint membership `stationaryVISol ... f ∈ K`. -/
theorem stationaryVISol_mem {K : Set X} (hK_ne : K.Nonempty) (hK_closed : IsClosed K)
    (hK_conv : Convex ℝ K) {A : X → X} {m_A : ℝ} (hm_A : 0 < m_A)
    (hA_mono : ∀ u₁ u₂ : X, m_A * ‖u₁ - u₂‖ ^ 2 ≤ ⟪A u₁ - A u₂, u₁ - u₂⟫_ℝ) {L_A : ℝ≥0}
    (hA_lip : LipschitzWith L_A A) {j : X → ℝ} (hj_conv : ConvexOn ℝ Set.univ j)
    (hj_lsc : LowerSemicontinuous j) (f : X) :
    stationaryVISol hK_ne hK_closed hK_conv hm_A hA_mono hA_lip hj_conv hj_lsc f ∈ K :=
  (existsUnique_stationary_variationalInequality hK_ne hK_closed hK_conv hm_A hA_mono hA_lip
    hj_conv hj_lsc f).choose_spec.1.1

/-- Variational inequality specification satisfied by
`PaperLib.VariationalAnalysis.stationaryVISol`. -/
theorem stationaryVISol_spec {K : Set X} (hK_ne : K.Nonempty) (hK_closed : IsClosed K)
    (hK_conv : Convex ℝ K) {A : X → X} {m_A : ℝ} (hm_A : 0 < m_A)
    (hA_mono : ∀ u₁ u₂ : X, m_A * ‖u₁ - u₂‖ ^ 2 ≤ ⟪A u₁ - A u₂, u₁ - u₂⟫_ℝ) {L_A : ℝ≥0}
    (hA_lip : LipschitzWith L_A A) {j : X → ℝ} (hj_conv : ConvexOn ℝ Set.univ j)
    (hj_lsc : LowerSemicontinuous j) (f : X) {v : X} (hv : v ∈ K) :
    let u := stationaryVISol hK_ne hK_closed hK_conv hm_A hA_mono hA_lip hj_conv hj_lsc f
    ⟪f, v - u⟫_ℝ ≤ ⟪A u, v - u⟫_ℝ + j v - j u :=
  (existsUnique_stationary_variationalInequality hK_ne hK_closed hK_conv hm_A hA_mono hA_lip
    hj_conv hj_lsc f).choose_spec.1.2 v hv

/-- Uniqueness characterization of `PaperLib.VariationalAnalysis.stationaryVISol`. -/
theorem stationaryVISol_eq {K : Set X} (hK_ne : K.Nonempty) (hK_closed : IsClosed K)
    (hK_conv : Convex ℝ K) {A : X → X} {m_A : ℝ} (hm_A : 0 < m_A)
    (hA_mono : ∀ u₁ u₂ : X, m_A * ‖u₁ - u₂‖ ^ 2 ≤ ⟪A u₁ - A u₂, u₁ - u₂⟫_ℝ) {L_A : ℝ≥0}
    (hA_lip : LipschitzWith L_A A) {j : X → ℝ} (hj_conv : ConvexOn ℝ Set.univ j)
    (hj_lsc : LowerSemicontinuous j) {f u : X} (huK : u ∈ K)
    (hu : ∀ v ∈ K, ⟪f, v - u⟫_ℝ ≤ ⟪A u, v - u⟫_ℝ + j v - j u) :
    stationaryVISol hK_ne hK_closed hK_conv hm_A hA_mono hA_lip hj_conv hj_lsc f = u :=
  ((existsUnique_stationary_variationalInequality hK_ne hK_closed hK_conv hm_A hA_mono hA_lip
    hj_conv hj_lsc f).choose_spec.2 u ⟨huK, hu⟩).symm

/-- Joint forcing-and-functional perturbation bound for
`PaperLib.VariationalAnalysis.stationaryVISol`. -/
theorem norm_stationaryVISol_sub_le_add {K : Set X} (hK_ne : K.Nonempty) (hK_closed : IsClosed K)
    (hK_conv : Convex ℝ K) {A : X → X} {m_A : ℝ} (hm_A : 0 < m_A)
    (hA_mono : ∀ u₁ u₂ : X, m_A * ‖u₁ - u₂‖ ^ 2 ≤ ⟪A u₁ - A u₂, u₁ - u₂⟫_ℝ) {L_A : ℝ≥0}
    (hA_lip : LipschitzWith L_A A) {j₁ j₂ : X → ℝ} (hj₁_conv : ConvexOn ℝ Set.univ j₁)
    (hj₁_lsc : LowerSemicontinuous j₁) (hj₂_conv : ConvexOn ℝ Set.univ j₂)
    (hj₂_lsc : LowerSemicontinuous j₂) {δ : ℝ} (hδ : 0 ≤ δ)
    (hj_diff : ∀ v₁ ∈ K, ∀ v₂ ∈ K, |(j₁ v₂ - j₁ v₁) - (j₂ v₂ - j₂ v₁)| ≤ δ * ‖v₂ - v₁‖)
    (f₁ f₂ : X) :
    ‖stationaryVISol hK_ne hK_closed hK_conv hm_A hA_mono hA_lip hj₁_conv hj₁_lsc f₁ -
      stationaryVISol hK_ne hK_closed hK_conv hm_A hA_mono hA_lip hj₂_conv hj₂_lsc f₂‖ ≤
        m_A⁻¹ * (‖f₁ - f₂‖ + δ) :=
  norm_sub_le_of_stationary_variationalInequality hm_A hA_mono hδ hj_diff
    (stationaryVISol_mem hK_ne hK_closed hK_conv hm_A hA_mono hA_lip hj₁_conv hj₁_lsc f₁)
    (fun _ hv ↦ stationaryVISol_spec hK_ne hK_closed hK_conv hm_A hA_mono hA_lip
      hj₁_conv hj₁_lsc f₁ hv)
    (stationaryVISol_mem hK_ne hK_closed hK_conv hm_A hA_mono hA_lip hj₂_conv hj₂_lsc f₂)
    (fun _ hv ↦ stationaryVISol_spec hK_ne hK_closed hK_conv hm_A hA_mono hA_lip
      hj₂_conv hj₂_lsc f₂ hv)

/-- Lipschitz bound $\|\mathcal{G}(f_1) - \mathcal{G}(f_2)\| \le m_A^{-1} \|f_1 - f_2\|$ for the
stationary variational inequality solution operator. -/
theorem norm_stationaryVISol_sub_le {K : Set X} (hK_ne : K.Nonempty) (hK_closed : IsClosed K)
    (hK_conv : Convex ℝ K) {A : X → X} {m_A : ℝ} (hm_A : 0 < m_A)
    (hA_mono : ∀ u₁ u₂ : X, m_A * ‖u₁ - u₂‖ ^ 2 ≤ ⟪A u₁ - A u₂, u₁ - u₂⟫_ℝ) {L_A : ℝ≥0}
    (hA_lip : LipschitzWith L_A A) {j : X → ℝ} (hj_conv : ConvexOn ℝ Set.univ j)
    (hj_lsc : LowerSemicontinuous j) (f₁ f₂ : X) :
    ‖stationaryVISol hK_ne hK_closed hK_conv hm_A hA_mono hA_lip hj_conv hj_lsc f₁ -
      stationaryVISol hK_ne hK_closed hK_conv hm_A hA_mono hA_lip hj_conv hj_lsc f₂‖ ≤
        m_A⁻¹ * ‖f₁ - f₂‖ := by
  simpa only [add_zero] using norm_stationaryVISol_sub_le_add hK_ne hK_closed hK_conv hm_A hA_mono
    hA_lip hj_conv hj_lsc hj_conv hj_lsc le_rfl (fun _ _ _ _ ↦ by simp) f₁ f₂

/-- The stationary variational inequality solution operator
`PaperLib.VariationalAnalysis.stationaryVISol` is $m_A^{-1}$-Lipschitz continuous. -/
theorem lipschitzWith_stationaryVISol {K : Set X} (hK_ne : K.Nonempty) (hK_closed : IsClosed K)
    (hK_conv : Convex ℝ K) {A : X → X} {m_A : ℝ} (hm_A : 0 < m_A)
    (hA_mono : ∀ u₁ u₂ : X, m_A * ‖u₁ - u₂‖ ^ 2 ≤ ⟪A u₁ - A u₂, u₁ - u₂⟫_ℝ) {L_A : ℝ≥0}
    (hA_lip : LipschitzWith L_A A) {j : X → ℝ} (hj_conv : ConvexOn ℝ Set.univ j)
    (hj_lsc : LowerSemicontinuous j) :
    LipschitzWith (Real.toNNReal m_A⁻¹)
      (stationaryVISol hK_ne hK_closed hK_conv hm_A hA_mono hA_lip hj_conv hj_lsc) :=
  LipschitzWith.of_dist_le_mul fun f₁ f₂ ↦ by
    rw [Real.coe_toNNReal m_A⁻¹ (inv_nonneg.mpr hm_A.le), dist_eq_norm, dist_eq_norm]
    exact norm_stationaryVISol_sub_le hK_ne hK_closed hK_conv hm_A hA_mono hA_lip hj_conv hj_lsc
      f₁ f₂
end StationaryVIExistence

section BrowderMinty
variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]

private theorem apply_stationaryVISol_univ_zero {A : X → X} {m_A : ℝ} (hm_A : 0 < m_A)
    (hA_mono : ∀ u₁ u₂ : X, m_A * ‖u₁ - u₂‖ ^ 2 ≤ ⟪A u₁ - A u₂, u₁ - u₂⟫_ℝ) {L_A : ℝ≥0}
    (hA_lip : LipschitzWith L_A A) (y : X) :
    A (stationaryVISol Set.univ_nonempty isClosed_univ convex_univ hm_A hA_mono hA_lip
      (convexOn_const 0 convex_univ) lowerSemicontinuous_const y) = y := by
  set u := stationaryVISol Set.univ_nonempty isClosed_univ convex_univ hm_A hA_mono hA_lip
    (convexOn_const 0 convex_univ) lowerSemicontinuous_const y
  have hspec : ⟪y, (u - (A u - y)) - u⟫_ℝ ≤ ⟪A u, (u - (A u - y)) - u⟫_ℝ + 0 - 0 :=
    stationaryVISol_spec Set.univ_nonempty isClosed_univ convex_univ hm_A hA_mono hA_lip
      (convexOn_const 0 convex_univ) lowerSemicontinuous_const y (Set.mem_univ _)
  have hsub : (u - (A u - y)) - u = -(A u - y) := by abel
  rw [hsub, inner_neg_right, inner_neg_right, add_zero, sub_zero] at hspec
  have hle : ⟪A u - y, A u - y⟫_ℝ ≤ 0 := by rw [inner_sub_left]; linarith
  exact sub_eq_zero.mp (real_inner_self_nonpos.mp hle)

private theorem stationaryVISol_univ_zero_apply {A : X → X} {m_A : ℝ} (hm_A : 0 < m_A)
    (hA_mono : ∀ u₁ u₂ : X, m_A * ‖u₁ - u₂‖ ^ 2 ≤ ⟪A u₁ - A u₂, u₁ - u₂⟫_ℝ) {L_A : ℝ≥0}
    (hA_lip : LipschitzWith L_A A) (u : X) :
    stationaryVISol Set.univ_nonempty isClosed_univ convex_univ hm_A hA_mono hA_lip
      (convexOn_const 0 convex_univ) lowerSemicontinuous_const (A u) = u :=
  stationaryVISol_eq Set.univ_nonempty isClosed_univ convex_univ hm_A hA_mono hA_lip
    (convexOn_const 0 convex_univ) lowerSemicontinuous_const (Set.mem_univ u) fun _ _ ↦ by simp

/-- **Browder–Minty Surjectivity and Bijectivity Specialization**: every strongly monotone Lipschitz
operator $A \colon X \to X$ on a real Hilbert space is bijective. -/
theorem bijective_of_stronglyMonotone_lipschitz {A : X → X} {m_A : ℝ} (hm_A : 0 < m_A)
    (hA_mono : ∀ u₁ u₂ : X, m_A * ‖u₁ - u₂‖ ^ 2 ≤ ⟪A u₁ - A u₂, u₁ - u₂⟫_ℝ) {L_A : ℝ≥0}
    (hA_lip : LipschitzWith L_A A) : Function.Bijective A :=
  ⟨Function.LeftInverse.injective (stationaryVISol_univ_zero_apply hm_A hA_mono hA_lip),
    Function.RightInverse.surjective (apply_stationaryVISol_univ_zero hm_A hA_mono hA_lip)⟩

/-- **Browder–Minty Homeomorphism** $X \simeq_t X$ induced by an $m_A$-strongly monotone
$L_A$-Lipschitz operator $A \colon X \to X$ on a real Hilbert space. -/
noncomputable def stronglyMonotoneHomeomorph {A : X → X} {m_A : ℝ} (hm_A : 0 < m_A)
    (hA_mono : ∀ u₁ u₂ : X, m_A * ‖u₁ - u₂‖ ^ 2 ≤ ⟪A u₁ - A u₂, u₁ - u₂⟫_ℝ) {L_A : ℝ≥0}
    (hA_lip : LipschitzWith L_A A) : X ≃ₜ X where
  toFun := A
  invFun := stationaryVISol Set.univ_nonempty isClosed_univ convex_univ hm_A hA_mono hA_lip
    (convexOn_const 0 convex_univ) lowerSemicontinuous_const
  left_inv := stationaryVISol_univ_zero_apply hm_A hA_mono hA_lip
  right_inv := apply_stationaryVISol_univ_zero hm_A hA_mono hA_lip
  continuous_toFun := hA_lip.continuous
  continuous_invFun := (lipschitzWith_stationaryVISol Set.univ_nonempty isClosed_univ convex_univ
    hm_A hA_mono hA_lip (convexOn_const 0 convex_univ) lowerSemicontinuous_const).continuous

@[simp, grind =] theorem stronglyMonotoneHomeomorph_apply {A : X → X} {m_A : ℝ} (hm_A : 0 < m_A)
    (hA_mono : ∀ u₁ u₂ : X, m_A * ‖u₁ - u₂‖ ^ 2 ≤ ⟪A u₁ - A u₂, u₁ - u₂⟫_ℝ) {L_A : ℝ≥0}
    (hA_lip : LipschitzWith L_A A) (u : X) :
    stronglyMonotoneHomeomorph hm_A hA_mono hA_lip u = A u := by rfl

@[simp, grind =] theorem stronglyMonotoneHomeomorph_symm_apply {A : X → X} {m_A : ℝ}
    (hm_A : 0 < m_A) (hA_mono : ∀ u₁ u₂ : X, m_A * ‖u₁ - u₂‖ ^ 2 ≤ ⟪A u₁ - A u₂, u₁ - u₂⟫_ℝ)
    {L_A : ℝ≥0} (hA_lip : LipschitzWith L_A A) (y : X) :
    (stronglyMonotoneHomeomorph hm_A hA_mono hA_lip).symm y =
      stationaryVISol Set.univ_nonempty isClosed_univ convex_univ hm_A hA_mono hA_lip
        (convexOn_const 0 convex_univ) lowerSemicontinuous_const y := by rfl

/-- Right-inverse cancellation $A(A^{-1} y) = y$ for `stronglyMonotoneHomeomorph`. -/
theorem apply_stronglyMonotoneHomeomorph_symm {A : X → X} {m_A : ℝ} (hm_A : 0 < m_A)
    (hA_mono : ∀ u₁ u₂ : X, m_A * ‖u₁ - u₂‖ ^ 2 ≤ ⟪A u₁ - A u₂, u₁ - u₂⟫_ℝ) {L_A : ℝ≥0}
    (hA_lip : LipschitzWith L_A A) (y : X) :
    A ((stronglyMonotoneHomeomorph hm_A hA_mono hA_lip).symm y) = y :=
  (stronglyMonotoneHomeomorph hm_A hA_mono hA_lip).apply_symm_apply y

/-- Left-inverse cancellation $A^{-1}(A u) = u$ for `stronglyMonotoneHomeomorph`. -/
theorem stronglyMonotoneHomeomorph_symm_apply_apply {A : X → X} {m_A : ℝ} (hm_A : 0 < m_A)
    (hA_mono : ∀ u₁ u₂ : X, m_A * ‖u₁ - u₂‖ ^ 2 ≤ ⟪A u₁ - A u₂, u₁ - u₂⟫_ℝ) {L_A : ℝ≥0}
    (hA_lip : LipschitzWith L_A A) (u : X) :
    (stronglyMonotoneHomeomorph hm_A hA_mono hA_lip).symm (A u) = u :=
  (stronglyMonotoneHomeomorph hm_A hA_mono hA_lip).symm_apply_apply u

/-- Inverse Lipschitz bound $\|A^{-1} y_1 - A^{-1} y_2\| \le m_A^{-1} \|y_1 - y_2\|$ for
`PaperLib.VariationalAnalysis.stronglyMonotoneHomeomorph`. -/
theorem norm_stronglyMonotoneHomeomorph_symm_sub_le {A : X → X} {m_A : ℝ} (hm_A : 0 < m_A)
    (hA_mono : ∀ u₁ u₂ : X, m_A * ‖u₁ - u₂‖ ^ 2 ≤ ⟪A u₁ - A u₂, u₁ - u₂⟫_ℝ) {L_A : ℝ≥0}
    (hA_lip : LipschitzWith L_A A) (y₁ y₂ : X) :
    ‖(stronglyMonotoneHomeomorph hm_A hA_mono hA_lip).symm y₁ -
      (stronglyMonotoneHomeomorph hm_A hA_mono hA_lip).symm y₂‖ ≤ m_A⁻¹ * ‖y₁ - y₂‖ :=
  norm_stationaryVISol_sub_le Set.univ_nonempty isClosed_univ convex_univ hm_A hA_mono hA_lip
    (convexOn_const 0 convex_univ) lowerSemicontinuous_const y₁ y₂

/-- The inverse of `PaperLib.VariationalAnalysis.stronglyMonotoneHomeomorph` is
$m_A^{-1}$-Lipschitz. -/
theorem lipschitzWith_stronglyMonotoneHomeomorph_symm {A : X → X} {m_A : ℝ} (hm_A : 0 < m_A)
    (hA_mono : ∀ u₁ u₂ : X, m_A * ‖u₁ - u₂‖ ^ 2 ≤ ⟪A u₁ - A u₂, u₁ - u₂⟫_ℝ) {L_A : ℝ≥0}
    (hA_lip : LipschitzWith L_A A) :
    LipschitzWith (Real.toNNReal m_A⁻¹)
      (stronglyMonotoneHomeomorph hm_A hA_mono hA_lip).symm :=
  lipschitzWith_stationaryVISol Set.univ_nonempty isClosed_univ convex_univ hm_A hA_mono hA_lip
    (convexOn_const 0 convex_univ) lowerSemicontinuous_const

/-- Unconditional strong monotonicity of $A^{-1}$ with strictly positive constant
$m_A / \max(L_A, m_A)^2 > 0$. -/
theorem le_inner_stronglyMonotoneHomeomorph_symm_sub {A : X → X} {m_A : ℝ} (hm_A : 0 < m_A)
    (hA_mono : ∀ u₁ u₂ : X, m_A * ‖u₁ - u₂‖ ^ 2 ≤ ⟪A u₁ - A u₂, u₁ - u₂⟫_ℝ) {L_A : ℝ≥0}
    (hA_lip : LipschitzWith L_A A) (y₁ y₂ : X) :
    (m_A / max (L_A : ℝ) m_A ^ 2) * ‖y₁ - y₂‖ ^ 2 ≤
      ⟪(stronglyMonotoneHomeomorph hm_A hA_mono hA_lip).symm y₁ -
        (stronglyMonotoneHomeomorph hm_A hA_mono hA_lip).symm y₂, y₁ - y₂⟫_ℝ := by
  let e := stronglyMonotoneHomeomorph hm_A hA_mono hA_lip
  set u₁ := e.symm y₁; set u₂ := e.symm y₂; set M := max (L_A : ℝ) m_A
  have hM : 0 < M := lt_of_lt_of_le hm_A (le_max_right _ _)
  have hy1 : A u₁ = y₁ := apply_stronglyMonotoneHomeomorph_symm hm_A hA_mono hA_lip y₁
  have hy2 : A u₂ = y₂ := apply_stronglyMonotoneHomeomorph_symm hm_A hA_mono hA_lip y₂
  have hy : ‖y₁ - y₂‖ ≤ M * ‖u₁ - u₂‖ := by
    rw [← hy1, ← hy2]
    exact (hA_lip.norm_sub_le u₁ u₂).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
  have hsq : ‖y₁ - y₂‖ ^ 2 ≤ M ^ 2 * ‖u₁ - u₂‖ ^ 2 := by
    simpa only [mul_pow] using pow_le_pow_left₀ (norm_nonneg _) hy 2
  calc (m_A / M ^ 2) * ‖y₁ - y₂‖ ^ 2
    _ ≤ (m_A / M ^ 2) * (M ^ 2 * ‖u₁ - u₂‖ ^ 2) := mul_le_mul_of_nonneg_left hsq (by positivity)
    _ = m_A * ‖u₁ - u₂‖ ^ 2 := by field_simp
    _ ≤ ⟪A u₁ - A u₂, u₁ - u₂⟫_ℝ := hA_mono u₁ u₂
    _ = ⟪u₁ - u₂, y₁ - y₂⟫_ℝ := by rw [real_inner_comm, hy1, hy2]

/-- Strong monotonicity of $A^{-1}$ with constant $m_A / L_A^2$ whenever $L_A > 0$. -/
theorem le_inner_stronglyMonotoneHomeomorph_symm_sub_of_pos {A : X → X} {m_A : ℝ} (hm_A : 0 < m_A)
    (hA_mono : ∀ u₁ u₂ : X, m_A * ‖u₁ - u₂‖ ^ 2 ≤ ⟪A u₁ - A u₂, u₁ - u₂⟫_ℝ) {L_A : ℝ≥0}
    (hA_lip : LipschitzWith L_A A) (hL_A : 0 < (L_A : ℝ)) (y₁ y₂ : X) :
    (m_A / (L_A : ℝ) ^ 2) * ‖y₁ - y₂‖ ^ 2 ≤
      ⟪(stronglyMonotoneHomeomorph hm_A hA_mono hA_lip).symm y₁ -
        (stronglyMonotoneHomeomorph hm_A hA_mono hA_lip).symm y₂, y₁ - y₂⟫_ℝ := by
  let e := stronglyMonotoneHomeomorph hm_A hA_mono hA_lip
  set u₁ := e.symm y₁; set u₂ := e.symm y₂
  have hy1 : A u₁ = y₁ := apply_stronglyMonotoneHomeomorph_symm hm_A hA_mono hA_lip y₁
  have hy2 : A u₂ = y₂ := apply_stronglyMonotoneHomeomorph_symm hm_A hA_mono hA_lip y₂
  have hy : ‖y₁ - y₂‖ ≤ (L_A : ℝ) * ‖u₁ - u₂‖ := by rw [← hy1, ← hy2]; exact hA_lip.norm_sub_le _ _
  have hsq : ‖y₁ - y₂‖ ^ 2 ≤ (L_A : ℝ) ^ 2 * ‖u₁ - u₂‖ ^ 2 := by
    simpa only [mul_pow] using pow_le_pow_left₀ (norm_nonneg _) hy 2
  calc (m_A / (L_A : ℝ) ^ 2) * ‖y₁ - y₂‖ ^ 2
    _ ≤ (m_A / (L_A : ℝ) ^ 2) * ((L_A : ℝ) ^ 2 * ‖u₁ - u₂‖ ^ 2) :=
        mul_le_mul_of_nonneg_left hsq (by positivity)
    _ = m_A * ‖u₁ - u₂‖ ^ 2 := by field_simp
    _ ≤ ⟪A u₁ - A u₂, u₁ - u₂⟫_ℝ := hA_mono u₁ u₂
    _ = ⟪u₁ - u₂, y₁ - y₂⟫_ℝ := by rw [real_inner_comm, hy1, hy2]
end BrowderMinty

end PaperLib.VariationalAnalysis

/-! ### 2. History-Dependent Variational Inequality and Outward Normal-Cone Inclusion -/

namespace PaperLib.ContinuousMap

section HistoryDependentFeedback
variable {T : ℝ} {hT : 0 ≤ T} {X : Type*} [NormedAddCommGroup X]

private def feedbackMap {Φ : X → X} (hΦ : Continuous Φ)
    (S : C(Icc (0 : ℝ) T, X) → C(Icc (0 : ℝ) T, X)) (h u : C(Icc (0 : ℝ) T, X)) :
    C(Icc (0 : ℝ) T, X) :=
  (ContinuousMap.mk Φ hΦ).comp (h - S u)

private theorem isHistoryDependentWith_feedbackMap {Φ : X → X} {m_A : ℝ} (hm_A : 0 < m_A)
    (hΦ_lip : ∀ x₁ x₂ : X, ‖Φ x₁ - Φ x₂‖ ≤ m_A⁻¹ * ‖x₁ - x₂‖) (hΦ_cont : Continuous Φ)
    {S : C(Icc (0 : ℝ) T, X) → C(Icc (0 : ℝ) T, X)} {L_S : ℝ}
    (hSL : IsHistoryDependentWith hT L_S S) (h : C(Icc (0 : ℝ) T, X)) :
    IsHistoryDependentWith hT (L_S / m_A) (feedbackMap hΦ_cont S h) := by
  refine (isHistoryDependentWith_iff hT (L_S / m_A) _).mpr fun u w t ↦ ?_
  have hS_bound := (isHistoryDependentWith_iff hT L_S S).mp hSL u w t
  calc ‖feedbackMap hΦ_cont S h u t - feedbackMap hΦ_cont S h w t‖
    _ = ‖Φ (h t - S u t) - Φ (h t - S w t)‖ := rfl
    _ ≤ m_A⁻¹ * ‖(h t - S u t) - (h t - S w t)‖ := hΦ_lip _ _
    _ = m_A⁻¹ * ‖S u t - S w t‖ := by
        rw [show (h t - S u t) - (h t - S w t) = -(S u t - S w t) by abel, norm_neg]
    _ ≤ m_A⁻¹ * (L_S * ∫ s in (0 : ℝ)..(t : ℝ), ‖u (projIcc 0 T hT s) - w (projIcc 0 T hT s)‖) :=
        mul_le_mul_of_nonneg_left hS_bound (inv_nonneg.mpr hm_A.le)
    _ = (L_S / m_A) * ∫ s in (0 : ℝ)..(t : ℝ), ‖u (projIcc 0 T hT s) - w (projIcc 0 T hT s)‖ := by
        ring

private theorem isHistoryDependent_feedbackMap {Φ : X → X} {m_A : ℝ} (hm_A : 0 < m_A)
    (hΦ_lip : ∀ x₁ x₂ : X, ‖Φ x₁ - Φ x₂‖ ≤ m_A⁻¹ * ‖x₁ - x₂‖) (hΦ_cont : Continuous Φ)
    {S : C(Icc (0 : ℝ) T, X) → C(Icc (0 : ℝ) T, X)} (hS : IsHistoryDependent hT S)
    (h : C(Icc (0 : ℝ) T, X)) : IsHistoryDependent hT (feedbackMap hΦ_cont S h) := by
  obtain ⟨L_S, hL_S, hSL⟩ := (isHistoryDependent_iff hT S).mp hS
  exact (isHistoryDependent_iff hT _).mpr
    ⟨L_S / m_A, div_pos hL_S hm_A, isHistoryDependentWith_feedbackMap hm_A hΦ_lip hΦ_cont hSL h⟩

private theorem norm_fixedPoint_feedbackMap_sub_le [NormedSpace ℝ X] [CompleteSpace X]
    {Φ : X → X} {m_A : ℝ} (hm_A : 0 < m_A)
    (hΦ_lip : ∀ x₁ x₂ : X, ‖Φ x₁ - Φ x₂‖ ≤ m_A⁻¹ * ‖x₁ - x₂‖) (hΦ_cont : Continuous Φ)
    {S : C(Icc (0 : ℝ) T, X) → C(Icc (0 : ℝ) T, X)} (hS : IsHistoryDependent hT S)
    {L_S : ℝ} (hL_S : 0 ≤ L_S) (hSL : IsHistoryDependentWith hT L_S S)
    (h₁ h₂ : C(Icc (0 : ℝ) T, X)) :
    ‖fixedPoint (isHistoryDependent_feedbackMap hm_A hΦ_lip hΦ_cont hS h₁) -
      fixedPoint (isHistoryDependent_feedbackMap hm_A hΦ_lip hΦ_cont hS h₂)‖ ≤
        m_A⁻¹ * Real.exp (L_S / m_A * T) * ‖h₁ - h₂‖ := by
  set hΛ₁ := isHistoryDependent_feedbackMap hm_A hΦ_lip hΦ_cont hS h₁
  set hΛ₂ := isHistoryDependent_feedbackMap hm_A hΦ_lip hΦ_cont hS h₂
  have hpert : ‖feedbackMap hΦ_cont S h₁ (fixedPoint hΛ₂) -
      feedbackMap hΦ_cont S h₂ (fixedPoint hΛ₂)‖ ≤ m_A⁻¹ * ‖h₁ - h₂‖ := by
    refine (ContinuousMap.norm_le _ (by positivity)).mpr fun t ↦ ?_
    have hsub : (h₁ t - S (fixedPoint hΛ₂) t) - (h₂ t - S (fixedPoint hΛ₂) t) = (h₁ - h₂) t := by
      change _ = h₁ t - h₂ t; abel
    calc ‖Φ (h₁ t - S (fixedPoint hΛ₂) t) - Φ (h₂ t - S (fixedPoint hΛ₂) t)‖
      _ ≤ m_A⁻¹ * ‖(h₁ t - S (fixedPoint hΛ₂) t) - (h₂ t - S (fixedPoint hΛ₂) t)‖ := hΦ_lip _ _
      _ = m_A⁻¹ * ‖(h₁ - h₂) t‖ := by rw [hsub]
      _ ≤ m_A⁻¹ * ‖h₁ - h₂‖ :=
          mul_le_mul_of_nonneg_left ((h₁ - h₂).norm_coe_le_norm t) (inv_nonneg.mpr hm_A.le)
  calc ‖fixedPoint hΛ₁ - fixedPoint hΛ₂‖
    _ ≤ Real.exp (L_S / m_A * T) *
          ‖feedbackMap hΦ_cont S h₁ (fixedPoint hΛ₂) -
            feedbackMap hΦ_cont S h₂ (fixedPoint hΛ₂)‖ :=
        norm_fixedPoint_sub_le (div_nonneg hL_S hm_A.le)
          (isHistoryDependentWith_feedbackMap hm_A hΦ_lip hΦ_cont hSL h₁) hΛ₁ hΛ₂
    _ ≤ Real.exp (L_S / m_A * T) * (m_A⁻¹ * ‖h₁ - h₂‖) :=
        mul_le_mul_of_nonneg_left hpert (Real.exp_nonneg _)
    _ = m_A⁻¹ * Real.exp (L_S / m_A * T) * ‖h₁ - h₂‖ := by ring
end HistoryDependentFeedback

section HistoryDependentVI
variable {T : ℝ} (hT : 0 ≤ T) {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [CompleteSpace X]

/-- **History-Dependent Variational Inequality of the Second Kind** (quantitative form): for a
nonempty closed convex subset $K \subset X$, an $m_A$-strongly monotone $L_A$-Lipschitz operator
$A \colon X \to X$, a history-dependent operator $S$ on $C([0, T], X)$, a convex lower
semicontinuous functional $j \colon X \to \mathbb{R}$, and $f \in C([0, T], X)$, there exists a
unique trajectory $u \in C([0, T], X)$ satisfying $u(t) \in K$ and
$\langle f(t), v - u(t) \rangle \le \langle A(u(t)), v - u(t) \rangle +
\langle S u(t), v - u(t) \rangle + j(v) - j(u(t))$ for all $t \in [0, T]$ and $v \in K$. -/
theorem existsUnique_historyDependentVISol {K : Set X} (hK_ne : K.Nonempty)
    (hK_closed : IsClosed K) (hK_conv : Convex ℝ K) {A : X → X} {m_A : ℝ} (hm_A : 0 < m_A)
    (hA_mono : ∀ u₁ u₂ : X, m_A * ‖u₁ - u₂‖ ^ 2 ≤ ⟪A u₁ - A u₂, u₁ - u₂⟫_ℝ) {L_A : ℝ≥0}
    (hA_lip : LipschitzWith L_A A) {S : C(Icc (0 : ℝ) T, X) → C(Icc (0 : ℝ) T, X)}
    (hS : IsHistoryDependent hT S) {j : X → ℝ} (hj_conv : ConvexOn ℝ Set.univ j)
    (hj_lsc : LowerSemicontinuous j) (f : C(Icc (0 : ℝ) T, X)) :
    ∃! u : C(Icc (0 : ℝ) T, X), ∀ t : Icc (0 : ℝ) T, u t ∈ K ∧ ∀ v ∈ K,
      ⟪f t, v - u t⟫_ℝ ≤ ⟪A (u t), v - u t⟫_ℝ + ⟪S u t, v - u t⟫_ℝ + j v - j (u t) := by
  let G := VariationalAnalysis.stationaryVISol hK_ne hK_closed hK_conv hm_A hA_mono hA_lip
    hj_conv hj_lsc
  have hG_lip := VariationalAnalysis.norm_stationaryVISol_sub_le hK_ne hK_closed hK_conv hm_A
    hA_mono hA_lip hj_conv hj_lsc
  have hG_cont : Continuous G :=
    (VariationalAnalysis.lipschitzWith_stationaryVISol hK_ne hK_closed hK_conv hm_A hA_mono hA_lip
      hj_conv hj_lsc).continuous
  have hΛ : IsHistoryDependent hT (feedbackMap hG_cont S f) :=
    isHistoryDependent_feedbackMap hm_A hG_lip hG_cont hS f
  have hiff : ∀ u : C(Icc (0 : ℝ) T, X), feedbackMap hG_cont S f u = u ↔
      ∀ t : Icc (0 : ℝ) T, u t ∈ K ∧ ∀ v ∈ K,
        ⟪f t, v - u t⟫_ℝ ≤ ⟪A (u t), v - u t⟫_ℝ + ⟪S u t, v - u t⟫_ℝ + j v - j (u t) := by
    intro u; rw [DFunLike.ext_iff]
    refine forall_congr' fun t ↦ ⟨fun ht ↦ ?_, fun ⟨hutK, hut_vi⟩ ↦ ?_⟩
    · change G (f t - S u t) = u t at ht; rw [← ht]
      refine ⟨VariationalAnalysis.stationaryVISol_mem hK_ne hK_closed hK_conv hm_A hA_mono hA_lip
        hj_conv hj_lsc (f t - S u t), fun v hv ↦ ?_⟩
      have hspec : ⟪f t - S u t, v - G (f t - S u t)⟫_ℝ ≤
          ⟪A (G (f t - S u t)), v - G (f t - S u t)⟫_ℝ + j v - j (G (f t - S u t)) :=
        VariationalAnalysis.stationaryVISol_spec hK_ne hK_closed hK_conv hm_A hA_mono hA_lip
          hj_conv hj_lsc (f t - S u t) hv
      rw [inner_sub_left] at hspec; linarith
    · exact VariationalAnalysis.stationaryVISol_eq hK_ne hK_closed hK_conv hm_A hA_mono hA_lip
        hj_conv hj_lsc hutK fun v hv ↦ by
          change ⟪f t - S u t, v - u t⟫_ℝ ≤ _; rw [inner_sub_left]; linarith [hut_vi v hv]
  exact ⟨fixedPoint hΛ, (hiff _).mp (fixedPoint_spec hΛ),
    fun u hu ↦ (fixedPoint_eq hΛ ((hiff u).mpr hu)).symm⟩

/-- **History-Dependent Variational Inequality of the Second Kind** (unbundled existential form):
under nonempty closed convex $K \subset X$, strongly monotone Lipschitz $A \colon X \to X$,
history-dependent $S \colon C([0, T], X) \to C([0, T], X)$, convex lower semicontinuous
$j \colon X \to \mathbb{R}$, and $f \in C([0, T], X)$, there exists a unique continuous trajectory
$u \in C([0, T], X)$ solving the history-dependent variational inequality on $[0, T]$. -/
theorem existsUnique_historyDependent_variationalInequality {K : Set X} (hK_ne : K.Nonempty)
    (hK_closed : IsClosed K) (hK_conv : Convex ℝ K) {A : X → X}
    (hA_mono : ∃ m : ℝ, 0 < m ∧ ∀ u₁ u₂ : X, m * ‖u₁ - u₂‖ ^ 2 ≤ ⟪A u₁ - A u₂, u₁ - u₂⟫_ℝ)
    (hA_lip : ∃ L : ℝ≥0, LipschitzWith L A)
    {S : C(Icc (0 : ℝ) T, X) → C(Icc (0 : ℝ) T, X)} (hS : IsHistoryDependent hT S)
    {j : X → ℝ} (hj_conv : ConvexOn ℝ Set.univ j) (hj_lsc : LowerSemicontinuous j)
    (f : C(Icc (0 : ℝ) T, X)) :
    ∃! u : C(Icc (0 : ℝ) T, X), ∀ t : Icc (0 : ℝ) T, u t ∈ K ∧ ∀ v ∈ K,
      ⟪f t, v - u t⟫_ℝ ≤ ⟪A (u t), v - u t⟫_ℝ + ⟪S u t, v - u t⟫_ℝ + j v - j (u t) := by
  rcases hA_mono with ⟨m_A, hm_A, hA_m⟩; rcases hA_lip with ⟨L_A, hA_l⟩
  exact existsUnique_historyDependentVISol hT hK_ne hK_closed hK_conv hm_A hA_m hA_l hS
    hj_conv hj_lsc f

/-- Solution trajectory $u \in C([0, T], X)$ of the history-dependent variational inequality of the
second kind associated with forcing $f \in C([0, T], X)$. -/
noncomputable def historyDependentVISol {K : Set X} (hK_ne : K.Nonempty) (hK_closed : IsClosed K)
    (hK_conv : Convex ℝ K) {A : X → X} {m_A : ℝ} (hm_A : 0 < m_A)
    (hA_mono : ∀ u₁ u₂ : X, m_A * ‖u₁ - u₂‖ ^ 2 ≤ ⟪A u₁ - A u₂, u₁ - u₂⟫_ℝ) {L_A : ℝ≥0}
    (hA_lip : LipschitzWith L_A A) {S : C(Icc (0 : ℝ) T, X) → C(Icc (0 : ℝ) T, X)}
    (hS : IsHistoryDependent hT S) {j : X → ℝ} (hj_conv : ConvexOn ℝ Set.univ j)
    (hj_lsc : LowerSemicontinuous j) (f : C(Icc (0 : ℝ) T, X)) : C(Icc (0 : ℝ) T, X) :=
  (existsUnique_historyDependentVISol hT hK_ne hK_closed hK_conv hm_A hA_mono hA_lip hS
    hj_conv hj_lsc f).choose

/-- Definitional unfolding of `PaperLib.ContinuousMap.historyDependentVISol`. -/
theorem historyDependentVISol_def {K : Set X} (hK_ne : K.Nonempty) (hK_closed : IsClosed K)
    (hK_conv : Convex ℝ K) {A : X → X} {m_A : ℝ} (hm_A : 0 < m_A)
    (hA_mono : ∀ u₁ u₂ : X, m_A * ‖u₁ - u₂‖ ^ 2 ≤ ⟪A u₁ - A u₂, u₁ - u₂⟫_ℝ) {L_A : ℝ≥0}
    (hA_lip : LipschitzWith L_A A) {S : C(Icc (0 : ℝ) T, X) → C(Icc (0 : ℝ) T, X)}
    (hS : IsHistoryDependent hT S) {j : X → ℝ} (hj_conv : ConvexOn ℝ Set.univ j)
    (hj_lsc : LowerSemicontinuous j) (f : C(Icc (0 : ℝ) T, X)) :
    historyDependentVISol hT hK_ne hK_closed hK_conv hm_A hA_mono hA_lip hS hj_conv hj_lsc f =
      (existsUnique_historyDependentVISol hT hK_ne hK_closed hK_conv hm_A hA_mono hA_lip hS
        hj_conv hj_lsc f).choose := by rfl

/-- Pointwise constraint membership `u t ∈ K` of `PaperLib.ContinuousMap.historyDependentVISol`. -/
theorem historyDependentVISol_mem {K : Set X} (hK_ne : K.Nonempty) (hK_closed : IsClosed K)
    (hK_conv : Convex ℝ K) {A : X → X} {m_A : ℝ} (hm_A : 0 < m_A)
    (hA_mono : ∀ u₁ u₂ : X, m_A * ‖u₁ - u₂‖ ^ 2 ≤ ⟪A u₁ - A u₂, u₁ - u₂⟫_ℝ) {L_A : ℝ≥0}
    (hA_lip : LipschitzWith L_A A) {S : C(Icc (0 : ℝ) T, X) → C(Icc (0 : ℝ) T, X)}
    (hS : IsHistoryDependent hT S) {j : X → ℝ} (hj_conv : ConvexOn ℝ Set.univ j)
    (hj_lsc : LowerSemicontinuous j) (f : C(Icc (0 : ℝ) T, X)) (t : Icc (0 : ℝ) T) :
    historyDependentVISol hT hK_ne hK_closed hK_conv hm_A hA_mono hA_lip hS hj_conv hj_lsc f t ∈
      K :=
  ((existsUnique_historyDependentVISol hT hK_ne hK_closed hK_conv hm_A hA_mono hA_lip hS
    hj_conv hj_lsc f).choose_spec.1 t).1

/-- Pointwise variational inequality specification of
`PaperLib.ContinuousMap.historyDependentVISol`. -/
theorem historyDependentVISol_spec {K : Set X} (hK_ne : K.Nonempty) (hK_closed : IsClosed K)
    (hK_conv : Convex ℝ K) {A : X → X} {m_A : ℝ} (hm_A : 0 < m_A)
    (hA_mono : ∀ u₁ u₂ : X, m_A * ‖u₁ - u₂‖ ^ 2 ≤ ⟪A u₁ - A u₂, u₁ - u₂⟫_ℝ) {L_A : ℝ≥0}
    (hA_lip : LipschitzWith L_A A) {S : C(Icc (0 : ℝ) T, X) → C(Icc (0 : ℝ) T, X)}
    (hS : IsHistoryDependent hT S) {j : X → ℝ} (hj_conv : ConvexOn ℝ Set.univ j)
    (hj_lsc : LowerSemicontinuous j) (f : C(Icc (0 : ℝ) T, X)) (t : Icc (0 : ℝ) T) {v : X}
    (hv : v ∈ K) :
    let u := historyDependentVISol hT hK_ne hK_closed hK_conv hm_A hA_mono hA_lip hS
      hj_conv hj_lsc f
    ⟪f t, v - u t⟫_ℝ ≤ ⟪A (u t), v - u t⟫_ℝ + ⟪S u t, v - u t⟫_ℝ + j v - j (u t) :=
  ((existsUnique_historyDependentVISol hT hK_ne hK_closed hK_conv hm_A hA_mono hA_lip hS
    hj_conv hj_lsc f).choose_spec.1 t).2 v hv

/-- Uniqueness characterization of `PaperLib.ContinuousMap.historyDependentVISol`. -/
theorem historyDependentVISol_eq {K : Set X} (hK_ne : K.Nonempty) (hK_closed : IsClosed K)
    (hK_conv : Convex ℝ K) {A : X → X} {m_A : ℝ} (hm_A : 0 < m_A)
    (hA_mono : ∀ u₁ u₂ : X, m_A * ‖u₁ - u₂‖ ^ 2 ≤ ⟪A u₁ - A u₂, u₁ - u₂⟫_ℝ) {L_A : ℝ≥0}
    (hA_lip : LipschitzWith L_A A) {S : C(Icc (0 : ℝ) T, X) → C(Icc (0 : ℝ) T, X)}
    (hS : IsHistoryDependent hT S) {j : X → ℝ} (hj_conv : ConvexOn ℝ Set.univ j)
    (hj_lsc : LowerSemicontinuous j) {f u : C(Icc (0 : ℝ) T, X)}
    (hu : ∀ t : Icc (0 : ℝ) T, u t ∈ K ∧ ∀ v ∈ K,
      ⟪f t, v - u t⟫_ℝ ≤ ⟪A (u t), v - u t⟫_ℝ + ⟪S u t, v - u t⟫_ℝ + j v - j (u t)) :
    historyDependentVISol hT hK_ne hK_closed hK_conv hm_A hA_mono hA_lip hS hj_conv hj_lsc f = u :=
  ((existsUnique_historyDependentVISol hT hK_ne hK_closed hK_conv hm_A hA_mono hA_lip hS
    hj_conv hj_lsc f).choose_spec.2 u hu).symm

/-- Quantitative Grönwall–Lipschitz dependence of
`PaperLib.ContinuousMap.historyDependentVISol` on the forcing trajectory:
$\|u_1 - u_2\| \le m_A^{-1} e^{(L_S / m_A) T} \|f_1 - f_2\|$. -/
theorem norm_historyDependentVISol_sub_le {K : Set X} (hK_ne : K.Nonempty)
    (hK_closed : IsClosed K) (hK_conv : Convex ℝ K) {A : X → X} {m_A : ℝ} (hm_A : 0 < m_A)
    (hA_mono : ∀ u₁ u₂ : X, m_A * ‖u₁ - u₂‖ ^ 2 ≤ ⟪A u₁ - A u₂, u₁ - u₂⟫_ℝ) {L_A : ℝ≥0}
    (hA_lip : LipschitzWith L_A A) {S : C(Icc (0 : ℝ) T, X) → C(Icc (0 : ℝ) T, X)}
    (hS : IsHistoryDependent hT S) {L_S : ℝ} (hL_S : 0 ≤ L_S)
    (hSL : IsHistoryDependentWith hT L_S S)
    {j : X → ℝ} (hj_conv : ConvexOn ℝ Set.univ j) (hj_lsc : LowerSemicontinuous j)
    (f₁ f₂ : C(Icc (0 : ℝ) T, X)) :
    ‖historyDependentVISol hT hK_ne hK_closed hK_conv hm_A hA_mono hA_lip hS hj_conv hj_lsc f₁ -
      historyDependentVISol hT hK_ne hK_closed hK_conv hm_A hA_mono hA_lip hS hj_conv hj_lsc f₂‖ ≤
        m_A⁻¹ * Real.exp (L_S / m_A * T) * ‖f₁ - f₂‖ := by
  let G := VariationalAnalysis.stationaryVISol hK_ne hK_closed hK_conv hm_A hA_mono hA_lip
    hj_conv hj_lsc
  have hG_lip := VariationalAnalysis.norm_stationaryVISol_sub_le hK_ne hK_closed hK_conv hm_A
    hA_mono hA_lip hj_conv hj_lsc
  have hG_cont : Continuous G :=
    (VariationalAnalysis.lipschitzWith_stationaryVISol hK_ne hK_closed hK_conv hm_A hA_mono hA_lip
      hj_conv hj_lsc).continuous
  have heq (f : C(Icc (0 : ℝ) T, X)) :
      historyDependentVISol hT hK_ne hK_closed hK_conv hm_A hA_mono hA_lip hS hj_conv hj_lsc f =
        fixedPoint (isHistoryDependent_feedbackMap hm_A hG_lip hG_cont hS f) := by
    symm; refine fixedPoint_eq _ ?_; ext t
    set u := historyDependentVISol hT hK_ne hK_closed hK_conv hm_A hA_mono hA_lip hS
      hj_conv hj_lsc f
    exact VariationalAnalysis.stationaryVISol_eq hK_ne hK_closed hK_conv hm_A hA_mono hA_lip
      hj_conv hj_lsc
      (historyDependentVISol_mem hT hK_ne hK_closed hK_conv hm_A hA_mono hA_lip hS
        hj_conv hj_lsc f t)
      fun v hv ↦ by
        change ⟪f t - S u t, v - u t⟫_ℝ ≤ _; rw [inner_sub_left]
        linarith [historyDependentVISol_spec hT hK_ne hK_closed hK_conv hm_A hA_mono hA_lip hS
          hj_conv hj_lsc f t hv]
  rw [heq f₁, heq f₂]
  exact norm_fixedPoint_feedbackMap_sub_le hm_A hG_lip hG_cont hS hL_S hSL f₁ f₂
end HistoryDependentVI

section HistoryDependentNormalCone
variable {T : ℝ} (hT : 0 ≤ T) {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [CompleteSpace X]

private theorem invShift_mono {A : X → X} {m_A : ℝ} (hm_A : 0 < m_A)
    (hA_mono : ∀ u₁ u₂ : X, m_A * ‖u₁ - u₂‖ ^ 2 ≤ ⟪A u₁ - A u₂, u₁ - u₂⟫_ℝ) {L_A : ℝ≥0}
    (hA_lip : LipschitzWith L_A A) (ξ z₁ z₂ : X) :
    (m_A / max (L_A : ℝ) m_A ^ 2) * ‖z₁ - z₂‖ ^ 2 ≤
      ⟪(VariationalAnalysis.stronglyMonotoneHomeomorph hm_A hA_mono hA_lip).symm (z₁ + ξ) -
        (VariationalAnalysis.stronglyMonotoneHomeomorph hm_A hA_mono hA_lip).symm (z₂ + ξ),
        z₁ - z₂⟫_ℝ := by
  have hsub : (z₁ + ξ) - (z₂ + ξ) = z₁ - z₂ := by abel
  simpa only [hsub] using
    VariationalAnalysis.le_inner_stronglyMonotoneHomeomorph_symm_sub hm_A hA_mono hA_lip
      (z₁ + ξ) (z₂ + ξ)

private theorem invShift_lip {A : X → X} {m_A : ℝ} (hm_A : 0 < m_A)
    (hA_mono : ∀ u₁ u₂ : X, m_A * ‖u₁ - u₂‖ ^ 2 ≤ ⟪A u₁ - A u₂, u₁ - u₂⟫_ℝ) {L_A : ℝ≥0}
    (hA_lip : LipschitzWith L_A A) (ξ : X) :
    LipschitzWith (Real.toNNReal m_A⁻¹) (fun z : X ↦
      (VariationalAnalysis.stronglyMonotoneHomeomorph hm_A hA_mono hA_lip).symm (z + ξ)) :=
  LipschitzWith.of_dist_le_mul fun z₁ z₂ ↦ by
    rw [Real.coe_toNNReal m_A⁻¹ (inv_nonneg.mpr hm_A.le), dist_eq_norm, dist_eq_norm]
    simpa only [add_sub_add_right_eq_sub] using
      VariationalAnalysis.norm_stronglyMonotoneHomeomorph_symm_sub_le hm_A hA_mono hA_lip
        (z₁ + ξ) (z₂ + ξ)

private noncomputable def normalConeAuxH {A : X → X} {m_A : ℝ} (hm_A : 0 < m_A)
    (hA_mono : ∀ u₁ u₂ : X, m_A * ‖u₁ - u₂‖ ^ 2 ≤ ⟪A u₁ - A u₂, u₁ - u₂⟫_ℝ) {L_A : ℝ≥0}
    (hA_lip : LipschitzWith L_A A) {C₀ : Set X} (hC₀_ne : C₀.Nonempty) (hC₀_closed : IsClosed C₀)
    (hC₀_conv : Convex ℝ C₀) (ξ : X) : X :=
  have _ : 0 < max (L_A : ℝ) m_A := lt_of_lt_of_le hm_A (le_max_right _ _)
  VariationalAnalysis.stationaryVISol hC₀_ne hC₀_closed hC₀_conv
    (by positivity : 0 < m_A / max (L_A : ℝ) m_A ^ 2)
    (invShift_mono hm_A hA_mono hA_lip ξ) (invShift_lip hm_A hA_mono hA_lip ξ)
    (convexOn_const 0 convex_univ) lowerSemicontinuous_const 0

private noncomputable def normalConeResolvent {A : X → X} {m_A : ℝ} (hm_A : 0 < m_A)
    (hA_mono : ∀ u₁ u₂ : X, m_A * ‖u₁ - u₂‖ ^ 2 ≤ ⟪A u₁ - A u₂, u₁ - u₂⟫_ℝ) {L_A : ℝ≥0}
    (hA_lip : LipschitzWith L_A A) {C₀ : Set X} (hC₀_ne : C₀.Nonempty) (hC₀_closed : IsClosed C₀)
    (hC₀_conv : Convex ℝ C₀) (ξ : X) : X :=
  (VariationalAnalysis.stronglyMonotoneHomeomorph hm_A hA_mono hA_lip).symm
    (normalConeAuxH hm_A hA_mono hA_lip hC₀_ne hC₀_closed hC₀_conv ξ + ξ)

private theorem neg_mem_convexNormalCone_translate_iff {A : X → X} {m_A : ℝ} (hm_A : 0 < m_A)
    (hA_mono : ∀ u₁ u₂ : X, m_A * ‖u₁ - u₂‖ ^ 2 ≤ ⟪A u₁ - A u₂, u₁ - u₂⟫_ℝ) {L_A : ℝ≥0}
    (hA_lip : LipschitzWith L_A A) {C₀ : Set X} (hC₀_ne : C₀.Nonempty) (hC₀_closed : IsClosed C₀)
    (hC₀_conv : Convex ℝ C₀) (x η g₀ : X) :
    -x ∈ VariationalAnalysis.convexNormalCone ((· + g₀) '' C₀) (A x + η) ↔
      x = normalConeResolvent hm_A hA_mono hA_lip hC₀_ne hC₀_closed hC₀_conv (g₀ - η) := by
  let ξ := g₀ - η
  let eA := VariationalAnalysis.stronglyMonotoneHomeomorph hm_A hA_mono hA_lip
  have hm_inv : 0 < m_A / max (L_A : ℝ) m_A ^ 2 := by positivity
  rw [VariationalAnalysis.mem_convexNormalCone_iff]
  have hmem_iff : A x + η ∈ (· + g₀) '' C₀ ↔ A x - ξ ∈ C₀ :=
    ⟨fun ⟨v₀, hv₀, hv₀_eq⟩ ↦
      (show A x - ξ = v₀ from calc
        A x - ξ = (A x + η) - g₀ := by dsimp only [ξ]; abel
        _ = (v₀ + g₀) - g₀ := by dsimp only at hv₀_eq; rw [← hv₀_eq]
        _ = v₀ := add_sub_cancel_right v₀ g₀) ▸ hv₀,
      fun hz ↦ ⟨A x - ξ, hz, by dsimp only [ξ]; abel⟩⟩
  have hvi_iff : (∀ y ∈ (· + g₀) '' C₀, ⟪-x, y - (A x + η)⟫_ℝ ≤ 0) ↔
      ∀ v₀ ∈ C₀, ⟪(0 : X), v₀ - (A x - ξ)⟫_ℝ ≤
        ⟪eA.symm ((A x - ξ) + ξ), v₀ - (A x - ξ)⟫_ℝ + (0 : ℝ) - 0 := by
    simp only [Set.forall_mem_image, inner_zero_left, add_zero, sub_zero]
    refine forall₂_congr fun v₀ _ ↦ ?_
    have hsub : v₀ + g₀ - (A x + η) = v₀ - (A x - ξ) := by dsimp only [ξ]; abel
    have hx_eq : eA.symm ((A x - ξ) + ξ) = x := by
      rw [sub_add_cancel]; exact VariationalAnalysis.stronglyMonotoneHomeomorph_symm_apply_apply
        hm_A hA_mono hA_lip x
    rw [hsub, hx_eq, inner_neg_left]; exact neg_nonpos
  rw [hmem_iff, hvi_iff]
  refine ⟨fun ⟨hz, hvi⟩ ↦ ?_, ?_⟩
  · have hz_eq : normalConeAuxH hm_A hA_mono hA_lip hC₀_ne hC₀_closed hC₀_conv ξ = A x - ξ :=
      VariationalAnalysis.stationaryVISol_eq hC₀_ne hC₀_closed hC₀_conv hm_inv
        (invShift_mono hm_A hA_mono hA_lip ξ) (invShift_lip hm_A hA_mono hA_lip ξ)
        (convexOn_const 0 convex_univ) lowerSemicontinuous_const hz hvi
    dsimp only [normalConeResolvent]; rw [hz_eq, sub_add_cancel]
    exact (VariationalAnalysis.stronglyMonotoneHomeomorph_symm_apply_apply hm_A hA_mono hA_lip
      x).symm
  · rintro rfl
    have hAx : A (normalConeResolvent hm_A hA_mono hA_lip hC₀_ne hC₀_closed hC₀_conv ξ) - ξ =
        normalConeAuxH hm_A hA_mono hA_lip hC₀_ne hC₀_closed hC₀_conv ξ := by
      dsimp only [normalConeResolvent]
      rw [VariationalAnalysis.apply_stronglyMonotoneHomeomorph_symm hm_A hA_mono hA_lip,
        add_sub_cancel_right]
    rw [hAx]
    exact ⟨VariationalAnalysis.stationaryVISol_mem hC₀_ne hC₀_closed hC₀_conv hm_inv
        (invShift_mono hm_A hA_mono hA_lip ξ) (invShift_lip hm_A hA_mono hA_lip ξ)
        (convexOn_const 0 convex_univ) lowerSemicontinuous_const 0,
      fun v₀ hv₀ ↦ VariationalAnalysis.stationaryVISol_spec hC₀_ne hC₀_closed hC₀_conv hm_inv
        (invShift_mono hm_A hA_mono hA_lip ξ) (invShift_lip hm_A hA_mono hA_lip ξ)
        (convexOn_const 0 convex_univ) lowerSemicontinuous_const 0 hv₀⟩

private theorem norm_normalConeResolvent_sub_le {A : X → X} {m_A : ℝ} (hm_A : 0 < m_A)
    (hA_mono : ∀ u₁ u₂ : X, m_A * ‖u₁ - u₂‖ ^ 2 ≤ ⟪A u₁ - A u₂, u₁ - u₂⟫_ℝ) {L_A : ℝ≥0}
    (hA_lip : LipschitzWith L_A A) {C₀ : Set X} (hC₀_ne : C₀.Nonempty) (hC₀_closed : IsClosed C₀)
    (hC₀_conv : Convex ℝ C₀) (ξ₁ ξ₂ : X) :
    ‖normalConeResolvent hm_A hA_mono hA_lip hC₀_ne hC₀_closed hC₀_conv ξ₁ -
      normalConeResolvent hm_A hA_mono hA_lip hC₀_ne hC₀_closed hC₀_conv ξ₂‖ ≤
        m_A⁻¹ * ‖ξ₁ - ξ₂‖ := by
  set z₁ := normalConeAuxH hm_A hA_mono hA_lip hC₀_ne hC₀_closed hC₀_conv ξ₁
  set z₂ := normalConeAuxH hm_A hA_mono hA_lip hC₀_ne hC₀_closed hC₀_conv ξ₂
  set x₁ := normalConeResolvent hm_A hA_mono hA_lip hC₀_ne hC₀_closed hC₀_conv ξ₁
  set x₂ := normalConeResolvent hm_A hA_mono hA_lip hC₀_ne hC₀_closed hC₀_conv ξ₂
  by_cases h0 : ‖x₁ - x₂‖ = 0
  · rw [h0]; positivity
  · have hpos : 0 < ‖x₁ - x₂‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
    have hm_inv : 0 < m_A / max (L_A : ℝ) m_A ^ 2 := by positivity
    have hz₁_mem : z₁ ∈ C₀ :=
      VariationalAnalysis.stationaryVISol_mem hC₀_ne hC₀_closed hC₀_conv hm_inv
        (invShift_mono hm_A hA_mono hA_lip ξ₁) (invShift_lip hm_A hA_mono hA_lip ξ₁)
        (convexOn_const 0 convex_univ) lowerSemicontinuous_const 0
    have hz₂_mem : z₂ ∈ C₀ :=
      VariationalAnalysis.stationaryVISol_mem hC₀_ne hC₀_closed hC₀_conv hm_inv
        (invShift_mono hm_A hA_mono hA_lip ξ₂) (invShift_lip hm_A hA_mono hA_lip ξ₂)
        (convexOn_const 0 convex_univ) lowerSemicontinuous_const 0
    have h1 : ⟪(0 : X), z₂ - z₁⟫_ℝ ≤ ⟪x₁, z₂ - z₁⟫_ℝ + 0 - 0 :=
      VariationalAnalysis.stationaryVISol_spec hC₀_ne hC₀_closed hC₀_conv hm_inv
        (invShift_mono hm_A hA_mono hA_lip ξ₁) (invShift_lip hm_A hA_mono hA_lip ξ₁)
        (convexOn_const 0 convex_univ) lowerSemicontinuous_const 0 hz₂_mem
    have h2 : ⟪(0 : X), z₁ - z₂⟫_ℝ ≤ ⟪x₂, z₁ - z₂⟫_ℝ + 0 - 0 :=
      VariationalAnalysis.stationaryVISol_spec hC₀_ne hC₀_closed hC₀_conv hm_inv
        (invShift_mono hm_A hA_mono hA_lip ξ₂) (invShift_lip hm_A hA_mono hA_lip ξ₂)
        (convexOn_const 0 convex_univ) lowerSemicontinuous_const 0 hz₁_mem
    simp only [inner_zero_left, add_zero, sub_zero] at h1 h2
    have hxz_le : ⟪z₁ - z₂, x₁ - x₂⟫_ℝ ≤ 0 := by
      have hsub : z₂ - z₁ = -(z₁ - z₂) := by abel
      rw [hsub, inner_neg_right] at h1; rw [real_inner_comm]
      have hdiff : ⟪x₁ - x₂, z₁ - z₂⟫_ℝ = ⟪x₁, z₁ - z₂⟫_ℝ - ⟪x₂, z₁ - z₂⟫_ℝ :=
        inner_sub_left x₁ x₂ (z₁ - z₂)
      linarith
    have hz_diff : z₁ - z₂ = (A x₁ - A x₂) - (ξ₁ - ξ₂) := by
      have hx₁ : A x₁ = z₁ + ξ₁ :=
        VariationalAnalysis.apply_stronglyMonotoneHomeomorph_symm hm_A hA_mono hA_lip (z₁ + ξ₁)
      have hx₂ : A x₂ = z₂ + ξ₂ :=
        VariationalAnalysis.apply_stronglyMonotoneHomeomorph_symm hm_A hA_mono hA_lip (z₂ + ξ₂)
      rw [hx₁, hx₂]; abel
    rw [hz_diff, inner_sub_left] at hxz_le
    have hmono : m_A * ‖x₁ - x₂‖ * ‖x₁ - x₂‖ ≤ ‖ξ₁ - ξ₂‖ * ‖x₁ - x₂‖ := by
      calc m_A * ‖x₁ - x₂‖ * ‖x₁ - x₂‖ = m_A * ‖x₁ - x₂‖ ^ 2 := by ring
        _ ≤ ⟪A x₁ - A x₂, x₁ - x₂⟫_ℝ := hA_mono x₁ x₂
        _ ≤ ⟪ξ₁ - ξ₂, x₁ - x₂⟫_ℝ := by linarith
        _ ≤ ‖ξ₁ - ξ₂‖ * ‖x₁ - x₂‖ := real_inner_le_norm _ _
    exact (le_inv_mul_iff₀ hm_A).mpr (le_of_mul_le_mul_right hmono hpos)

private theorem continuous_normalConeResolvent {A : X → X} {m_A : ℝ} (hm_A : 0 < m_A)
    (hA_mono : ∀ u₁ u₂ : X, m_A * ‖u₁ - u₂‖ ^ 2 ≤ ⟪A u₁ - A u₂, u₁ - u₂⟫_ℝ) {L_A : ℝ≥0}
    (hA_lip : LipschitzWith L_A A) {C₀ : Set X} (hC₀_ne : C₀.Nonempty) (hC₀_closed : IsClosed C₀)
    (hC₀_conv : Convex ℝ C₀) :
    Continuous (normalConeResolvent hm_A hA_mono hA_lip hC₀_ne hC₀_closed hC₀_conv) :=
  (LipschitzWith.of_dist_le_mul (K := Real.toNNReal m_A⁻¹) fun ξ₁ ξ₂ ↦ by
    rw [Real.coe_toNNReal m_A⁻¹ (inv_nonneg.mpr hm_A.le), dist_eq_norm, dist_eq_norm]
    exact norm_normalConeResolvent_sub_le hm_A hA_mono hA_lip hC₀_ne hC₀_closed hC₀_conv
      ξ₁ ξ₂).continuous

/-- **History-Dependent Outward Normal-Cone Inclusion** (explicit translation form): for an
$m_A$-strongly monotone $L_A$-Lipschitz operator $A \colon X \to X$, a history-dependent operator
$S$ on $C([0, T], X)$, a nonempty closed convex set $C_0 \subset X$, and a continuous translation
$g \in C([0, T], X)$, there exists a unique trajectory $u \in C([0, T], X)$ such that
$-u(t) \in N_{C_0 + g(t)}(A(u(t)) + S u(t))$ for all $t \in [0, T]$. -/
theorem existsUnique_historyDependentNormalConeSol {A : X → X} {m_A : ℝ} (hm_A : 0 < m_A)
    (hA_mono : ∀ u₁ u₂ : X, m_A * ‖u₁ - u₂‖ ^ 2 ≤ ⟪A u₁ - A u₂, u₁ - u₂⟫_ℝ) {L_A : ℝ≥0}
    (hA_lip : LipschitzWith L_A A) {S : C(Icc (0 : ℝ) T, X) → C(Icc (0 : ℝ) T, X)}
    (hS : IsHistoryDependent hT S) {C₀ : Set X} (hC₀_ne : C₀.Nonempty) (hC₀_closed : IsClosed C₀)
    (hC₀_conv : Convex ℝ C₀) (g : C(Icc (0 : ℝ) T, X)) :
    ∃! u : C(Icc (0 : ℝ) T, X), ∀ t : Icc (0 : ℝ) T,
      -u t ∈ VariationalAnalysis.convexNormalCone ((· + g t) '' C₀) (A (u t) + S u t) := by
  have hF_lip := norm_normalConeResolvent_sub_le hm_A hA_mono hA_lip hC₀_ne hC₀_closed hC₀_conv
  have hF_cont := continuous_normalConeResolvent hm_A hA_mono hA_lip hC₀_ne hC₀_closed hC₀_conv
  have hΛ : IsHistoryDependent hT (feedbackMap hF_cont S g) :=
    isHistoryDependent_feedbackMap hm_A hF_lip hF_cont hS g
  have hiff : ∀ u : C(Icc (0 : ℝ) T, X), feedbackMap hF_cont S g u = u ↔
      ∀ t : Icc (0 : ℝ) T,
        -u t ∈ VariationalAnalysis.convexNormalCone ((· + g t) '' C₀) (A (u t) + S u t) := by
    intro u; rw [DFunLike.ext_iff]
    refine forall_congr' fun t ↦ ?_
    rw [neg_mem_convexNormalCone_translate_iff hm_A hA_mono hA_lip hC₀_ne hC₀_closed hC₀_conv]
    exact eq_comm
  exact ⟨fixedPoint hΛ, (hiff _).mp (fixedPoint_spec hΛ),
    fun u hu ↦ (fixedPoint_eq hΛ ((hiff u).mpr hu)).symm⟩

/-- **History-Dependent Outward Normal-Cone Inclusion** (unbundled existential form): if
$A \colon X \to X$ is strongly monotone and Lipschitz continuous, $S$ is history-dependent on
$C([0, T], X)$, and $C(t) = C_0 + g(t)$ for some nonempty closed convex $C_0 \subset X$ and
$g \in C([0, T], X)$, then there exists a unique $u \in C([0, T], X)$ satisfying
$-u(t) \in N_{C(t)}(A(u(t)) + S u(t))$ on $[0, T]$. -/
theorem existsUnique_historyDependent_normalConeInclusion {A : X → X}
    (hA_mono : ∃ m : ℝ, 0 < m ∧ ∀ u₁ u₂ : X, m * ‖u₁ - u₂‖ ^ 2 ≤ ⟪A u₁ - A u₂, u₁ - u₂⟫_ℝ)
    (hA_lip : ∃ L : ℝ≥0, LipschitzWith L A)
    {S : C(Icc (0 : ℝ) T, X) → C(Icc (0 : ℝ) T, X)} (hS : IsHistoryDependent hT S)
    {C_set : Icc (0 : ℝ) T → Set X}
    (hC : ∃ (C₀ : Set X) (g : C(Icc (0 : ℝ) T, X)),
      C₀.Nonempty ∧ IsClosed C₀ ∧ Convex ℝ C₀ ∧ ∀ t : Icc (0 : ℝ) T, C_set t = (· + g t) '' C₀) :
    ∃! u : C(Icc (0 : ℝ) T, X), ∀ t : Icc (0 : ℝ) T,
      -u t ∈ VariationalAnalysis.convexNormalCone (C_set t) (A (u t) + S u t) := by
  rcases hA_mono with ⟨m_A, hm_A, hA_m⟩; rcases hA_lip with ⟨L_A, hA_l⟩
  rcases hC with ⟨C₀, g, hC₀_ne, hC₀_closed, hC₀_conv, hC_eq⟩
  simp_rw [hC_eq]
  exact existsUnique_historyDependentNormalConeSol hT hm_A hA_m hA_l hS hC₀_ne hC₀_closed
    hC₀_conv g

/-- Unique solution trajectory $u \in C([0, T], X)$ of the history-dependent outward normal-cone
inclusion $-u(t) \in N_{C_0 + g(t)}(A(u(t)) + S u(t))$. -/
noncomputable def historyDependentNormalConeSol {A : X → X} {m_A : ℝ} (hm_A : 0 < m_A)
    (hA_mono : ∀ u₁ u₂ : X, m_A * ‖u₁ - u₂‖ ^ 2 ≤ ⟪A u₁ - A u₂, u₁ - u₂⟫_ℝ) {L_A : ℝ≥0}
    (hA_lip : LipschitzWith L_A A) {S : C(Icc (0 : ℝ) T, X) → C(Icc (0 : ℝ) T, X)}
    (hS : IsHistoryDependent hT S) {C₀ : Set X} (hC₀_ne : C₀.Nonempty) (hC₀_closed : IsClosed C₀)
    (hC₀_conv : Convex ℝ C₀) (g : C(Icc (0 : ℝ) T, X)) : C(Icc (0 : ℝ) T, X) :=
  (existsUnique_historyDependentNormalConeSol hT hm_A hA_mono hA_lip hS hC₀_ne hC₀_closed
    hC₀_conv g).choose

/-- Definitional unfolding of `PaperLib.ContinuousMap.historyDependentNormalConeSol`. -/
theorem historyDependentNormalConeSol_def {A : X → X} {m_A : ℝ} (hm_A : 0 < m_A)
    (hA_mono : ∀ u₁ u₂ : X, m_A * ‖u₁ - u₂‖ ^ 2 ≤ ⟪A u₁ - A u₂, u₁ - u₂⟫_ℝ) {L_A : ℝ≥0}
    (hA_lip : LipschitzWith L_A A) {S : C(Icc (0 : ℝ) T, X) → C(Icc (0 : ℝ) T, X)}
    (hS : IsHistoryDependent hT S) {C₀ : Set X} (hC₀_ne : C₀.Nonempty) (hC₀_closed : IsClosed C₀)
    (hC₀_conv : Convex ℝ C₀) (g : C(Icc (0 : ℝ) T, X)) :
    historyDependentNormalConeSol hT hm_A hA_mono hA_lip hS hC₀_ne hC₀_closed hC₀_conv g =
      (existsUnique_historyDependentNormalConeSol hT hm_A hA_mono hA_lip hS hC₀_ne hC₀_closed
        hC₀_conv g).choose := by rfl

/-- Pointwise outward normal-cone inclusion satisfied by
`PaperLib.ContinuousMap.historyDependentNormalConeSol`. -/
theorem historyDependentNormalConeSol_spec {A : X → X} {m_A : ℝ} (hm_A : 0 < m_A)
    (hA_mono : ∀ u₁ u₂ : X, m_A * ‖u₁ - u₂‖ ^ 2 ≤ ⟪A u₁ - A u₂, u₁ - u₂⟫_ℝ) {L_A : ℝ≥0}
    (hA_lip : LipschitzWith L_A A) {S : C(Icc (0 : ℝ) T, X) → C(Icc (0 : ℝ) T, X)}
    (hS : IsHistoryDependent hT S) {C₀ : Set X} (hC₀_ne : C₀.Nonempty) (hC₀_closed : IsClosed C₀)
    (hC₀_conv : Convex ℝ C₀) (g : C(Icc (0 : ℝ) T, X)) (t : Icc (0 : ℝ) T) :
    let u := historyDependentNormalConeSol hT hm_A hA_mono hA_lip hS hC₀_ne hC₀_closed hC₀_conv g;
    -u t ∈ VariationalAnalysis.convexNormalCone ((· + g t) '' C₀) (A (u t) + S u t) :=
  (existsUnique_historyDependentNormalConeSol hT hm_A hA_mono hA_lip hS hC₀_ne hC₀_closed
    hC₀_conv g).choose_spec.1 t

/-- Uniqueness characterization of `PaperLib.ContinuousMap.historyDependentNormalConeSol`. -/
theorem historyDependentNormalConeSol_eq {A : X → X} {m_A : ℝ} (hm_A : 0 < m_A)
    (hA_mono : ∀ u₁ u₂ : X, m_A * ‖u₁ - u₂‖ ^ 2 ≤ ⟪A u₁ - A u₂, u₁ - u₂⟫_ℝ) {L_A : ℝ≥0}
    (hA_lip : LipschitzWith L_A A) {S : C(Icc (0 : ℝ) T, X) → C(Icc (0 : ℝ) T, X)}
    (hS : IsHistoryDependent hT S) {C₀ : Set X} (hC₀_ne : C₀.Nonempty) (hC₀_closed : IsClosed C₀)
    (hC₀_conv : Convex ℝ C₀) {g u : C(Icc (0 : ℝ) T, X)}
    (hu : ∀ t : Icc (0 : ℝ) T,
      -u t ∈ VariationalAnalysis.convexNormalCone ((· + g t) '' C₀) (A (u t) + S u t)) :
    historyDependentNormalConeSol hT hm_A hA_mono hA_lip hS hC₀_ne hC₀_closed hC₀_conv g = u :=
  ((existsUnique_historyDependentNormalConeSol hT hm_A hA_mono hA_lip hS hC₀_ne hC₀_closed
    hC₀_conv g).choose_spec.2 u hu).symm

/-- Quantitative Grönwall–Lipschitz stability of
`PaperLib.ContinuousMap.historyDependentNormalConeSol` with respect to the translation trajectory:
$\|u_1 - u_2\| \le m_A^{-1} e^{(L_S / m_A) T} \|g_1 - g_2\|$. -/
theorem norm_historyDependentNormalConeSol_sub_le {A : X → X} {m_A : ℝ} (hm_A : 0 < m_A)
    (hA_mono : ∀ u₁ u₂ : X, m_A * ‖u₁ - u₂‖ ^ 2 ≤ ⟪A u₁ - A u₂, u₁ - u₂⟫_ℝ) {L_A : ℝ≥0}
    (hA_lip : LipschitzWith L_A A) {S : C(Icc (0 : ℝ) T, X) → C(Icc (0 : ℝ) T, X)}
    (hS : IsHistoryDependent hT S) {L_S : ℝ} (hL_S : 0 ≤ L_S)
    (hSL : IsHistoryDependentWith hT L_S S)
    {C₀ : Set X} (hC₀_ne : C₀.Nonempty) (hC₀_closed : IsClosed C₀) (hC₀_conv : Convex ℝ C₀)
    (g₁ g₂ : C(Icc (0 : ℝ) T, X)) :
    ‖historyDependentNormalConeSol hT hm_A hA_mono hA_lip hS hC₀_ne hC₀_closed hC₀_conv g₁ -
      historyDependentNormalConeSol hT hm_A hA_mono hA_lip hS hC₀_ne hC₀_closed hC₀_conv g₂‖ ≤
        m_A⁻¹ * Real.exp (L_S / m_A * T) * ‖g₁ - g₂‖ := by
  have hF_lip := norm_normalConeResolvent_sub_le hm_A hA_mono hA_lip hC₀_ne hC₀_closed hC₀_conv
  have hF_cont := continuous_normalConeResolvent hm_A hA_mono hA_lip hC₀_ne hC₀_closed hC₀_conv
  have heq (g : C(Icc (0 : ℝ) T, X)) :
      historyDependentNormalConeSol hT hm_A hA_mono hA_lip hS hC₀_ne hC₀_closed hC₀_conv g =
        fixedPoint (isHistoryDependent_feedbackMap hm_A hF_lip hF_cont hS g) := by
    symm; refine fixedPoint_eq _ ?_; ext t
    exact ((neg_mem_convexNormalCone_translate_iff hm_A hA_mono hA_lip hC₀_ne hC₀_closed hC₀_conv
      _ _ _).mp (historyDependentNormalConeSol_spec hT hm_A hA_mono hA_lip hS hC₀_ne hC₀_closed
        hC₀_conv g t)).symm
  rw [heq g₁, heq g₂]
  exact norm_fixedPoint_feedbackMap_sub_le hm_A hF_lip hF_cont hS hL_S hSL g₁ g₂
end HistoryDependentNormalCone

end PaperLib.ContinuousMap

/-! ### 3. Topological Duality of Abstract Variational Problems -/

namespace PaperLib.VariationalAnalysis

section ProblemDuality
variable {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

/-- A map $D \colon X \to Y$ between topological spaces is a problem-duality operator (duality
homeomorphism) from problem $\mathcal{P} \subset X$ to problem $\mathcal{Q} \subset Y$ if $D$ is
bijective, continuous, admits a continuous two-sided inverse, and satisfies
$u \in \mathcal{P} \iff D(u) \in \mathcal{Q}$ for all $u \in X$. -/
def IsProblemDualityOp (P : Set X) (Q : Set Y) (D : X → Y) : Prop :=
  Function.Bijective D ∧ Continuous D ∧
    (∃ D_inv : Y → X, Function.LeftInverse D_inv D ∧ Function.RightInverse D_inv D ∧
      Continuous D_inv) ∧
    ∀ u : X, u ∈ P ↔ D u ∈ Q

/-- Definitional unfolding of `PaperLib.VariationalAnalysis.IsProblemDualityOp`. -/
theorem isProblemDualityOp_def (P : Set X) (Q : Set Y) (D : X → Y) :
    IsProblemDualityOp P Q D =
      (Function.Bijective D ∧ Continuous D ∧
        (∃ D_inv : Y → X, Function.LeftInverse D_inv D ∧ Function.RightInverse D_inv D ∧
          Continuous D_inv) ∧ ∀ u : X, u ∈ P ↔ D u ∈ Q) := by rfl

@[grind =] theorem isProblemDualityOp_iff {P : Set X} {Q : Set Y} {D : X → Y} :
    IsProblemDualityOp P Q D ↔
      Function.Bijective D ∧ Continuous D ∧
        (∃ D_inv : Y → X, Function.LeftInverse D_inv D ∧ Function.RightInverse D_inv D ∧
          Continuous D_inv) ∧ ∀ u : X, u ∈ P ↔ D u ∈ Q := by rfl

/-- Any homeomorphism $e \colon X \simeq_t Y$ satisfying
$u \in \mathcal{P} \iff e(u) \in \mathcal{Q}$ is a problem-duality operator from $\mathcal{P}$ to
$\mathcal{Q}$. -/
theorem isProblemDualityOp_of_homeomorph (e : X ≃ₜ Y) {P : Set X} {Q : Set Y}
    (hPQ : ∀ u : X, u ∈ P ↔ e u ∈ Q) : IsProblemDualityOp P Q e :=
  ⟨e.bijective, e.continuous, ⟨e.symm, e.left_inv, e.right_inv, e.continuous_symm⟩, hPQ⟩

/-- Homeomorphism $X \simeq_t Y$ extracted from a problem-duality operator
`PaperLib.VariationalAnalysis.IsProblemDualityOp`. -/
noncomputable def IsProblemDualityOp.toHomeomorph {P : Set X} {Q : Set Y} {D : X → Y}
    (hD : IsProblemDualityOp P Q D) : X ≃ₜ Y where
  toFun := D
  invFun := hD.2.2.1.choose
  left_inv := hD.2.2.1.choose_spec.1
  right_inv := hD.2.2.1.choose_spec.2.1
  continuous_toFun := hD.2.1
  continuous_invFun := hD.2.2.1.choose_spec.2.2

@[simp, grind =] theorem IsProblemDualityOp.toHomeomorph_apply {P : Set X} {Q : Set Y} {D : X → Y}
    (hD : IsProblemDualityOp P Q D) (u : X) : hD.toHomeomorph u = D u := by rfl

/-- Two abstract problems $\mathcal{P} \subset X$ and $\mathcal{Q} \subset Y$ are dual to each other
if there exists a problem-duality operator $D \colon X \to Y$ from $\mathcal{P}$ to
$\mathcal{Q}$. -/
def AreDualProblems (P : Set X) (Q : Set Y) : Prop := ∃ D : X → Y, IsProblemDualityOp P Q D

/-- Definitional unfolding of `PaperLib.VariationalAnalysis.AreDualProblems`. -/
theorem areDualProblems_def (P : Set X) (Q : Set Y) :
    AreDualProblems P Q = (∃ D : X → Y, IsProblemDualityOp P Q D) := by rfl

@[grind =] theorem areDualProblems_iff {P : Set X} {Q : Set Y} :
    AreDualProblems P Q ↔ ∃ D : X → Y, IsProblemDualityOp P Q D := by rfl

/-- Characterization of `PaperLib.VariationalAnalysis.AreDualProblems` via bundled homeomorphisms
$X \simeq_t Y$. -/
theorem areDualProblems_iff_exists_homeomorph {P : Set X} {Q : Set Y} :
    AreDualProblems P Q ↔ ∃ e : X ≃ₜ Y, ∀ u : X, u ∈ P ↔ e u ∈ Q :=
  ⟨fun ⟨_, hD⟩ ↦ ⟨hD.toHomeomorph, hD.2.2.2⟩,
    fun ⟨e, hPQ⟩ ↦ ⟨e, isProblemDualityOp_of_homeomorph e hPQ⟩⟩

/-- The identity map on $X$ is a problem-duality operator from $\mathcal{P}$ to $\mathcal{P}$. -/
theorem isProblemDualityOp_id (P : Set X) : IsProblemDualityOp P P id :=
  isProblemDualityOp_of_homeomorph (Homeomorph.refl X) fun _ ↦ Iff.rfl

/-- Any continuous two-sided inverse $D_{\mathrm{inv}}$ of a problem-duality operator $D$ from
$\mathcal{P}$ to $\mathcal{Q}$ is a problem-duality operator from $\mathcal{Q}$ to $\mathcal{P}$. -/
theorem IsProblemDualityOp.symm_of_inverse {P : Set X} {Q : Set Y} {D : X → Y}
    (hD : IsProblemDualityOp P Q D) {D_inv : Y → X} (hleft : Function.LeftInverse D_inv D)
    (hright : Function.RightInverse D_inv D) (hcont : Continuous D_inv) :
    IsProblemDualityOp Q P D_inv :=
  ⟨⟨hright.injective, hleft.surjective⟩, hcont, ⟨D, hright, hleft, hD.2.1⟩, fun σ ↦ by
    have h1 := hD.2.2.2 (D_inv σ); rw [hright σ] at h1; exact h1.symm⟩

/-- Composition of problem-duality operators is a problem-duality operator. -/
theorem IsProblemDualityOp.comp {P : Set X} {Q : Set Y} {R : Set Z} {D₁ : X → Y} {D₂ : Y → Z}
    (hD₁ : IsProblemDualityOp P Q D₁) (hD₂ : IsProblemDualityOp Q R D₂) :
    IsProblemDualityOp P R (D₂ ∘ D₁) :=
  isProblemDualityOp_of_homeomorph (hD₁.toHomeomorph.trans hD₂.toHomeomorph) fun u ↦
    (hD₁.2.2.2 u).trans (hD₂.2.2.2 (D₁ u))

/-- Problem duality is reflexive. -/
theorem AreDualProblems.refl (P : Set X) : AreDualProblems P P := ⟨id, isProblemDualityOp_id P⟩

/-- Problem duality is symmetric. -/
theorem AreDualProblems.symm {P : Set X} {Q : Set Y} (h : AreDualProblems P Q) :
    AreDualProblems Q P := by
  rcases h with ⟨_, hD⟩; rcases hD.2.2.1 with ⟨D_inv, hleft, hright, hcont⟩
  exact ⟨D_inv, hD.symm_of_inverse hleft hright hcont⟩

/-- Problem duality is transitive. -/
theorem AreDualProblems.trans {P : Set X} {Q : Set Y} {R : Set Z}
    (h₁ : AreDualProblems P Q) (h₂ : AreDualProblems Q R) : AreDualProblems P R := by
  rcases h₁ with ⟨D₁, hD₁⟩; rcases h₂ with ⟨D₂, hD₂⟩; exact ⟨D₂ ∘ D₁, hD₁.comp hD₂⟩

/-- Under a problem-duality operator $D$, the image $D(\mathcal{P})$ equals $\mathcal{Q}$. -/
theorem IsProblemDualityOp.image_eq {P : Set X} {Q : Set Y} {D : X → Y}
    (hD : IsProblemDualityOp P Q D) : D '' P = Q := by
  ext σ; refine ⟨fun ⟨u, hu, hEq⟩ ↦ hEq ▸ (hD.2.2.2 u).mp hu, fun hσ ↦ ?_⟩
  obtain ⟨u, rfl⟩ := hD.1.2 σ; exact ⟨u, (hD.2.2.2 u).mpr hσ, rfl⟩

/-- Under a problem-duality operator $D$, the preimage $D^{-1}(\mathcal{Q})$ yields
$\mathcal{P}$. -/
theorem IsProblemDualityOp.preimage_eq {P : Set X} {Q : Set Y} {D : X → Y}
    (hD : IsProblemDualityOp P Q D) : D ⁻¹' Q = P :=
  Set.ext fun u ↦ (hD.2.2.2 u).symm

/-- Equivalence of solvability (`Set.Nonempty`) under a problem-duality operator. -/
theorem IsProblemDualityOp.nonempty_iff {P : Set X} {Q : Set Y} {D : X → Y}
    (hD : IsProblemDualityOp P Q D) : P.Nonempty ↔ Q.Nonempty := by
  rw [← hD.image_eq, Set.image_nonempty]

/-- Pointwise correspondence of unique solutions: $u$ is the unique solution of $\mathcal{P}$ if and
only if $D(u)$ is the unique solution of $\mathcal{Q}$. -/
theorem IsProblemDualityOp.unique_mem_iff {P : Set X} {Q : Set Y} {D : X → Y}
    (hD : IsProblemDualityOp P Q D) (u : X) :
    (u ∈ P ∧ ∀ u' ∈ P, u' = u) ↔ (D u ∈ Q ∧ ∀ σ ∈ Q, σ = D u) := by
  refine ⟨fun ⟨hu, hunique⟩ ↦ ⟨(hD.2.2.2 u).mp hu, fun σ hσ ↦ ?_⟩,
    fun ⟨hDu, hunique⟩ ↦ ⟨(hD.2.2.2 u).mpr hDu, fun u' hu' ↦ ?_⟩⟩
  · obtain ⟨u', rfl⟩ := hD.1.2 σ; exact congrArg D (hunique u' ((hD.2.2.2 u').mpr hσ))
  · exact hD.1.1 (hunique (D u') ((hD.2.2.2 u').mp hu'))

/-- Equivalence of unique solvability (`ExistsUnique`) under a problem-duality operator. -/
theorem IsProblemDualityOp.existsUnique_iff {P : Set X} {Q : Set Y} {D : X → Y}
    (hD : IsProblemDualityOp P Q D) : (∃! u, u ∈ P) ↔ (∃! σ, σ ∈ Q) := by
  refine ⟨fun ⟨u, hu⟩ ↦ ⟨D u, (hD.unique_mem_iff u).mp hu⟩, fun ⟨σ, hσ⟩ ↦ ?_⟩
  obtain ⟨u, rfl⟩ := hD.1.2 σ; exact ⟨u, (hD.unique_mem_iff u).mpr hσ⟩

/-- Dual problems have equivalent solvability (`Set.Nonempty`). -/
theorem AreDualProblems.nonempty_iff {P : Set X} {Q : Set Y} (h : AreDualProblems P Q) :
    P.Nonempty ↔ Q.Nonempty := let ⟨_, hD⟩ := h; hD.nonempty_iff

/-- Dual problems have equivalent unique solvability (`ExistsUnique`). -/
theorem AreDualProblems.existsUnique_iff {P : Set X} {Q : Set Y} (h : AreDualProblems P Q) :
    (∃! u, u ∈ P) ↔ (∃! σ, σ ∈ Q) := let ⟨_, hD⟩ := h; hD.existsUnique_iff
end ProblemDuality

end PaperLib.VariationalAnalysis

namespace PaperLib.ContinuousMap

section ConstitutiveDuality
variable {T : ℝ} {hT : 0 ≤ T} {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [CompleteSpace X]

/-- **Constitutive Problem Duality via Sofonea–Migórski Inversion**: for coercive
$A \in \mathcal{L}(X)$ and history-dependent $S$ on $C([0, T], X)$, if
$u \in \mathcal{P} \iff (A + S) u \in \mathcal{Q}$ for all $u \in C([0, T], X)$, then $A + S$ is a
problem-duality operator from $\mathcal{P}$ to $\mathcal{Q}$. -/
theorem isProblemDualityOp_addPointwiseCLM
    {A : X →L[ℝ] X} (hm : ∃ m : ℝ, 0 < m ∧ ∀ u : X, m * ‖u‖ ^ 2 ≤ ⟪A u, u⟫_ℝ)
    {S : C(Icc (0 : ℝ) T, X) → C(Icc (0 : ℝ) T, X)} (hS : IsHistoryDependent hT S)
    {P Q : Set C(Icc (0 : ℝ) T, X)}
    (hPQ : ∀ u : C(Icc (0 : ℝ) T, X), u ∈ P ↔ addPointwiseCLM T A S u ∈ Q) :
    VariationalAnalysis.IsProblemDualityOp P Q (addPointwiseCLM T A S) := by
  have heq : ⇑(addPointwiseHomeomorph hm hS) = addPointwiseCLM T A S :=
    funext (addPointwiseHomeomorph_apply hm hS)
  rw [← heq]
  exact VariationalAnalysis.isProblemDualityOp_of_homeomorph (addPointwiseHomeomorph hm hS)
    fun u ↦ by
    rw [addPointwiseHomeomorph_apply]; exact hPQ u

/-- Any two trajectory problems $\mathcal{P}, \mathcal{Q} \subset C([0, T], X)$ intertwined by a
coercive-plus-history-dependent constitutive operator $A + S$ are dual problems. -/
theorem areDualProblems_of_addPointwiseCLM
    {A : X →L[ℝ] X} (hm : ∃ m : ℝ, 0 < m ∧ ∀ u : X, m * ‖u‖ ^ 2 ≤ ⟪A u, u⟫_ℝ)
    {S : C(Icc (0 : ℝ) T, X) → C(Icc (0 : ℝ) T, X)} (hS : IsHistoryDependent hT S)
    {P Q : Set C(Icc (0 : ℝ) T, X)}
    (hPQ : ∀ u : C(Icc (0 : ℝ) T, X), u ∈ P ↔ addPointwiseCLM T A S u ∈ Q) :
    VariationalAnalysis.AreDualProblems P Q :=
  ⟨addPointwiseCLM T A S, isProblemDualityOp_addPointwiseCLM hm hS hPQ⟩
end ConstitutiveDuality

end PaperLib.ContinuousMap

/-! ### 4. Concrete Benchmark Witnesses on $\mathbb{R}$ and $C([0, T], \mathbb{R})$ -/

namespace PaperLib.VariationalAnalysis

/-- Concrete nonsmooth stationary variational inequality witness on $\mathbb{R}$: on
$K = [0, \infty)$ with $A = \mathrm{id}$, nonsmooth convex potential $j(v) = |v|$, and forcing
$f = 2$, the unique solution is $u = 1$. -/
theorem stationaryVISol_real_Ici_abs_eq_one :
    stationaryVISol (Set.nonempty_Ici (a := (0 : ℝ))) isClosed_Ici (convex_Ici (0 : ℝ))
      zero_lt_one (fun u₁ u₂ ↦ by simp [sq]) LipschitzWith.id
      ⟨convex_univ, fun x _ y _ a b ha hb _ ↦
        (abs_add_le (a * x) (b * y)).trans_eq
          (congrArg₂ (· + ·) ((abs_mul a x).trans (congrArg (· * |x|) (abs_of_nonneg ha)))
            ((abs_mul b y).trans (congrArg (· * |y|) (abs_of_nonneg hb))))⟩
      continuous_abs.lowerSemicontinuous (2 : ℝ) = 1 := by
  refine stationaryVISol_eq (Set.nonempty_Ici (a := (0 : ℝ))) isClosed_Ici (convex_Ici (0 : ℝ))
    zero_lt_one (fun u₁ u₂ ↦ by simp [sq]) LipschitzWith.id _
    continuous_abs.lowerSemicontinuous (by simp : (1 : ℝ) ∈ Set.Ici 0) ?_
  intro v hv; have hv0 : 0 ≤ v := hv
  simp only [id_eq, RCLike.inner_apply, conj_trivial, abs_of_nonneg hv0, abs_one]; linarith

/-- Concrete positive duality witness on $\mathbb{R}$: singleton solution sets $\{1\}$ and $\{3\}$
are dual problems via translation $x \mapsto x + 2$. -/
theorem areDualProblems_singleton_real :
    AreDualProblems ({(1 : ℝ)} : Set ℝ) ({(3 : ℝ)} : Set ℝ) :=
  areDualProblems_iff_exists_homeomorph.mpr
    ⟨Homeomorph.addRight (2 : ℝ), fun u ↦ by
      simp only [Set.mem_singleton_iff, Homeomorph.coe_addRight]
      constructor <;> intro h <;> linarith⟩

/-- Concrete negative duality witness on $\mathbb{R}$: a two-solution problem $\{0, 1\}$ is not dual
to a uniquely solvable problem $\{0\}$. -/
theorem not_areDualProblems_pair_singleton_real :
    ¬ AreDualProblems ({(0 : ℝ), 1} : Set ℝ) ({(0 : ℝ)} : Set ℝ) := by
  intro h
  obtain ⟨u, _, hunique⟩ := h.existsUnique_iff.mpr ⟨0, rfl, fun _ hσ ↦ hσ⟩
  have h0 : (0 : ℝ) = u := hunique 0 (by simp)
  have h1 : (1 : ℝ) = u := hunique 1 (by simp)
  linarith

end PaperLib.VariationalAnalysis

namespace PaperLib.ContinuousMap

/-- Concrete instantiation of the history-dependent variational inequality of the second kind on
$C([0, T], \mathbb{R})$ with constraint $K = [0, \infty)$, Volterra integral memory
$(\mathcal{V} u)(t) = \int_0^t u(s)\,\mathrm{d}s$, and nonsmooth friction potential $j(v) = |v|$. -/
theorem existsUnique_realVolterra_variationalInequality {T : ℝ} (hT : 0 ≤ T)
    (f : C(Icc (0 : ℝ) T, ℝ)) :
    ∃! u : C(Icc (0 : ℝ) T, ℝ), ∀ t : Icc (0 : ℝ) T, u t ∈ Set.Ici (0 : ℝ) ∧
      ∀ v ∈ Set.Ici (0 : ℝ), ⟪f t, v - u t⟫_ℝ ≤
        ⟪u t, v - u t⟫_ℝ + ⟪realVolterraIntegral hT u t, v - u t⟫_ℝ + |v| - |u t| :=
  existsUnique_historyDependent_variationalInequality hT (Set.nonempty_Ici (a := (0 : ℝ)))
    isClosed_Ici (convex_Ici (0 : ℝ)) ⟨1, zero_lt_one, fun u₁ u₂ ↦ by simp [sq]⟩
    ⟨1, LipschitzWith.id⟩ (isHistoryDependent_realVolterraIntegral hT)
    ⟨convex_univ, fun x _ y _ a b ha hb _ ↦ by
      simpa only [smul_eq_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb] using
        abs_add_le (a * x) (b * y)⟩
    continuous_abs.lowerSemicontinuous f

/-- Concrete instantiation of the history-dependent outward normal-cone inclusion on
$C([0, T], \mathbb{R})$ with Volterra memory and translating interval $[-1, 1] + g(t)$. -/
theorem existsUnique_realVolterra_normalConeInclusion {T : ℝ} (hT : 0 ≤ T)
    (g : C(Icc (0 : ℝ) T, ℝ)) :
    ∃! u : C(Icc (0 : ℝ) T, ℝ), ∀ t : Icc (0 : ℝ) T,
      -u t ∈ VariationalAnalysis.convexNormalCone
        ((· + g t) '' Set.Icc (-1 : ℝ) 1) (u t + realVolterraIntegral hT u t) :=
  existsUnique_historyDependentNormalConeSol hT zero_lt_one (fun u₁ u₂ ↦ by simp [sq])
    LipschitzWith.id (isHistoryDependent_realVolterraIntegral hT)
    (Set.nonempty_Icc.mpr (by norm_num)) isClosed_Icc (convex_Icc (-1 : ℝ) 1) g

end PaperLib.ContinuousMap
