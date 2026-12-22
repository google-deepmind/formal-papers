module

public import PaperLib.NumericalAnalysis.DeepOperator.SmoothRectPolynomial

import Mathlib.Analysis.Calculus.ContDiff.WithLp
import TauCeti.Analysis.SpecialFunctions.Hyperbolic

/-!
# Smooth Rectangular DeepONet Approximation (`C^{1,1}` and `C^{0,1}`)

This module lifts the rectangular single-hidden-layer $C^{1,1}$ and $C^{0,1}$ theorems of
`PaperLib.NumericalAnalysis.DeepOperator.SmoothRectPolynomial` to full Deep Operator Networks
(`DeepOperator.DeepONet`) via a continuous sensor partition of unity on compact function sets:

1. **`DeepOperator.exists_deepONet_c11_approx_compact`**: simultaneous uniform approximation of
   $(G(u), \partial_x G(u), \partial_\nu G(u), \partial_\nu \partial_x G(u),
   \partial_x \partial_\nu G(u))$ on compact `U ⊆ C(X, ℝ^{d_u})` and `rectBox a b c d`
   (`a < b`, `c < d`).
2. **`DeepOperator.exists_deepONet_c01_approx_compact`**: simultaneous uniform approximation of
   $(G(u), \partial_\nu G(u))$ on compact `U` and `rectBox a b c d` without needing $\partial_x$
   or $\partial_{x\nu}$ hypotheses.
3. **Witnesses (`DeepOperator.exists_deepONet_c11_bilinear_witness`,
   `DeepOperator.not_exists_deepONet_c11_affine_approx`)**: an explicit `p = 1` bilinear
   `Real.tanh` DeepONet witness with nonzero mixed derivative and failure of affine-activation
   single-hidden-layer DeepONets on `(x, ν) ↦ x * ν`.

## Main declarations

- `DeepOperator.exists_deepONet_c11_approx_compact`
- `DeepOperator.exists_deepONet_c01_approx_compact`
- `DeepOperator.exists_deepONet_c11_bilinear_witness`
- `DeepOperator.not_exists_deepONet_c11_affine_approx`

## References

* Maxence Lamarque, Luke Bhan, Rafael Vazquez, Miroslav Krstic, *Gain Scheduling with a Neural
  Operator for a Transport PDE with Nonlinear Recirculation*, arXiv:2401.02511 (2024) (source
  licensed under CC BY 4.0).
-/

public section

open Filter Metric Set Topology
open scoped ContDiff

namespace DeepOperator

section Helpers

private def rectPt (x ν : ℝ) : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![x, ν]

private lemma rectPt_mem_rectBox {a b c d x ν : ℝ} (hx : x ∈ Icc a b) (hν : ν ∈ Icc c d) :
    rectPt x ν ∈ rectBox a b c d := by
  simp only [mem_rectBox_iff, rectPt]
  exact ⟨by simpa using hx, by simpa using hν⟩

private lemma continuous_sensorEnc {d_x d_u mStar : ℕ}
    {X : Set (EuclideanSpace ℝ (Fin d_x))} [CompactSpace X]
    (sensors : Fin mStar → EuclideanSpace ℝ (Fin d_x))
    (hsensors_mem : ∀ k, sensors k ∈ X) :
    Continuous (fun u : C(X, EuclideanSpace ℝ (Fin d_u)) ↦
      WithLp.toLp 2 (sensorEncode sensors (Function.extend Subtype.val u 0))) := by
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun q ↦ ?_)
  let k := (finProdFinEquiv.symm q).1
  let j := (finProdFinEquiv.symm q).2
  have heq : (fun u : C(X, EuclideanSpace ℝ (Fin d_u)) ↦
      sensorEncode sensors (Function.extend Subtype.val u 0) q) =
      fun u ↦ (u ⟨sensors k, hsensors_mem k⟩).ofLp j := by
    ext u; simp only [sensorEncode_apply, k, j]
    rw [Subtype.val_injective.extend_apply (⇑u) 0 ⟨sensors k, hsensors_mem k⟩]
  rw [heq]
  have hev : Continuous (fun u : C(X, EuclideanSpace ℝ (Fin d_u)) ↦
      u ⟨sensors k, hsensors_mem k⟩) :=
    (LipschitzWith.mk_one fun _ _ ↦ ContinuousMap.dist_apply_le_dist _).continuous
  exact ((continuous_apply j).comp (PiLp.continuous_ofLp 2 _)).comp hev

private lemma contDiff_rectPt {n : WithTop ℕ∞} :
    ContDiff ℝ n (fun p : ℝ × ℝ ↦ rectPt p.1 p.2) := by
  refine (PiLp.contDiff_toLp (p := 2)).comp (contDiff_pi.mpr fun i ↦ ?_)
  fin_cases i
  · exact contDiff_fst
  · exact contDiff_snd

private lemma differentiableAt_uncurry_fst' {g : ℝ → ℝ → ℝ}
    (hg : ContDiff ℝ ∞ (Function.uncurry g)) (ξ η : ℝ) :
    DifferentiableAt ℝ (fun r ↦ g r η) ξ := by
  change DifferentiableAt ℝ ((Function.uncurry g) ∘ fun r ↦ (r, η)) ξ
  exact (hg.differentiable (by simp) (ξ, η)).comp ξ
    (differentiableAt_id.prodMk (differentiableAt_const η))

private lemma differentiableAt_uncurry_snd' {g : ℝ → ℝ → ℝ}
    (hg : ContDiff ℝ ∞ (Function.uncurry g)) (ξ η : ℝ) :
    DifferentiableAt ℝ (fun r ↦ g ξ r) η := by
  change DifferentiableAt ℝ ((Function.uncurry g) ∘ fun r ↦ (ξ, r)) η
  exact (hg.differentiable (by simp) (ξ, η)).comp η
    ((differentiableAt_const ξ).prodMk differentiableAt_id)

private lemma differentiableAt_uncurry_dx_snd' {g : ℝ → ℝ → ℝ}
    (hg : ContDiff ℝ ∞ (Function.uncurry g)) (x ν : ℝ) :
    DifferentiableAt ℝ (fun η ↦ deriv (fun ξ ↦ g ξ η) x) ν := by
  have heq : (fun η ↦ deriv (fun ξ ↦ g ξ η) x) =
      fun η ↦ fderiv ℝ (Function.uncurry g) (x, η) (1, 0) := funext fun η ↦
    (TauCeti.hasDerivAt_parameterCurve_uncurry (hg.differentiable (by simp) (x, η))).deriv
  rw [heq]
  have hd : DifferentiableAt ℝ (fun η ↦ fderiv ℝ (Function.uncurry g) (x, η)) ν :=
    ((hg.fderiv_right (m := ∞) le_rfl).differentiable (by simp) (x, ν)).comp ν
      ((differentiableAt_const x).prodMk differentiableAt_id)
  exact hd.clm_apply (differentiableAt_const (1, 0))

private lemma differentiableAt_uncurry_dy_fst' {g : ℝ → ℝ → ℝ}
    (hg : ContDiff ℝ ∞ (Function.uncurry g)) (x ν : ℝ) :
    DifferentiableAt ℝ (fun ξ ↦ deriv (fun η ↦ g ξ η) ν) x := by
  have heq : (fun ξ ↦ deriv (fun η ↦ g ξ η) ν) =
      fun ξ ↦ fderiv ℝ (Function.uncurry g) (ξ, ν) (0, 1) := funext fun ξ ↦
    (TauCeti.hasDerivAt_timeSlice_uncurry (hg.differentiable (by simp) (ξ, ν))).deriv
  rw [heq]
  have hd : DifferentiableAt ℝ (fun ξ ↦ fderiv ℝ (Function.uncurry g) (ξ, ν)) x :=
    ((hg.fderiv_right (m := ∞) le_rfl).differentiable (by simp) (x, ν)).comp x
      (differentiableAt_id.prodMk (differentiableAt_const ν))
  exact hd.clm_apply (differentiableAt_const (0, 1))

private lemma exists_finset_ball_cover' {α : Type*} [PseudoMetricSpace α]
    {s : Set α} (hs : IsCompact s) {r : ℝ} (hr : 0 < r) :
    ∃ (N : ℕ) (x : Fin N → α), (∀ j, x j ∈ s) ∧ s ⊆ ⋃ j, Metric.ball (x j) r := by
  classical
  obtain ⟨t, ht_sub, ht_fin, ht_cov⟩ := hs.elim_finite_subcover_image
    (fun _ _ ↦ Metric.isOpen_ball)
    (fun x hx ↦ Set.mem_iUnion₂.mpr ⟨x, hx, Metric.mem_ball_self hr⟩)
  let e := ht_fin.toFinset.equivFin
  refine ⟨ht_fin.toFinset.card, fun j ↦ (e.symm j).val, fun j ↦ ?_, fun y hy ↦ ?_⟩
  · have hmem := (e.symm j).property
    rw [Set.Finite.mem_toFinset] at hmem
    exact ht_sub hmem
  · obtain ⟨x₀, hx₀t, hyb⟩ := Set.mem_iUnion₂.mp (ht_cov hy)
    refine Set.mem_iUnion.mpr ⟨e ⟨x₀, ht_fin.mem_toFinset.mpr hx₀t⟩, ?_⟩
    simpa using hyb

private lemma exists_sensor_partition_approx_rect {d_x d_u : ℕ}
    {X : Set (EuclideanSpace ℝ (Fin d_x))} [CompactSpace X] (hX_ne : X.Nonempty)
    {U : Set C(X, EuclideanSpace ℝ (Fin d_u))} (hU : IsCompact U) (hU_ne : U.Nonempty)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ (mStar A : ℕ), 1 ≤ mStar ∧ 1 ≤ A ∧
      ∃ (sensors : Fin mStar → EuclideanSpace ℝ (Fin d_x))
        (u_net : Fin A → C(X, EuclideanSpace ℝ (Fin d_u)))
        (φ : Fin A → EuclideanSpace ℝ (Fin (mStar * d_u)) → ℝ),
        (∀ k, sensors k ∈ X) ∧ (∀ a, u_net a ∈ U) ∧
        (∀ a, Continuous (φ a)) ∧
        (∀ a ξ, 0 ≤ φ a ξ) ∧
        (∀ u ∈ U, ∑ a : Fin A,
          φ a (WithLp.toLp 2 (sensorEncode sensors (Function.extend Subtype.val u 0))) = 1) ∧
        (∀ u ∈ U, ∀ a : Fin A,
          0 < φ a (WithLp.toLp 2 (sensorEncode sensors (Function.extend Subtype.val u 0))) →
          dist u (u_net a) < δ) := by
  classical
  have hX : IsCompact X := isCompact_iff_compactSpace.mpr inferInstance
  obtain ⟨M, u_cov, _, hu_cov⟩ := exists_finset_ball_cover' hU (r := δ / 9) (by linarith)
  have hM_pos : 0 < M := by
    by_contra h0; have hM0 : M = 0 := Nat.eq_zero_of_not_pos h0; subst hM0
    obtain ⟨u₀, hu₀⟩ := hU_ne; simpa using hu_cov hu₀
  have hex_r : ∃ r > 0, ∀ m : Fin M, ∀ x y : X, dist x y < r →
      dist (u_cov m x) (u_cov m y) < δ / 9 := by
    have : Nonempty (Fin M) := ⟨⟨0, hM_pos⟩⟩
    have h_each : ∀ m : Fin M, ∃ r_m > 0, ∀ x y : X, dist x y < r_m →
        dist (u_cov m x) (u_cov m y) < δ / 9 :=
      fun m ↦ Metric.uniformContinuous_iff.mp
        (CompactSpace.uniformContinuous_of_continuous (u_cov m).continuous) (δ / 9) (by linarith)
    choose r_m hr_m_pos hr_m using h_each
    refine ⟨Finset.univ.inf' Finset.univ_nonempty r_m, ?_, fun m x y hxy ↦
      hr_m m x y (lt_of_lt_of_le hxy (Finset.inf'_le _ (Finset.mem_univ m)))⟩
    rw [gt_iff_lt, Finset.lt_inf'_iff]; exact fun m _ ↦ hr_m_pos m
  obtain ⟨r, hr_pos, hr_equi⟩ := hex_r
  obtain ⟨mStar, sensors, hsensors_mem, hX_cov⟩ := exists_finset_ball_cover' hX (r := r) hr_pos
  have hmStar_pos : 0 < mStar := by
    by_contra h0; have hm0 : mStar = 0 := Nat.eq_zero_of_not_pos h0; subst hm0
    obtain ⟨x₀, hx₀⟩ := hX_ne; simpa using hX_cov hx₀
  let enc : C(X, EuclideanSpace ℝ (Fin d_u)) → EuclideanSpace ℝ (Fin (mStar * d_u)) :=
    fun u ↦ WithLp.toLp 2 (sensorEncode sensors (Function.extend Subtype.val u 0))
  have hdist_u : ∀ u ∈ U, ∀ v ∈ U, dist (enc u) (enc v) < δ / 9 → dist u v < δ := by
    intro u hu v hv henc
    rw [ContinuousMap.dist_lt_iff hδ]
    intro x
    obtain ⟨m, hm_ball⟩ := Set.mem_iUnion.mp (hu_cov hu)
    obtain ⟨n, hn_ball⟩ := Set.mem_iUnion.mp (hu_cov hv)
    obtain ⟨k, hk_ball⟩ := Set.mem_iUnion.mp (hX_cov x.property)
    rw [Metric.mem_ball] at hm_ball hn_ball hk_ball
    let sk : X := ⟨sensors k, hsensors_mem k⟩
    have hu_osc : dist (u x) (u sk) < δ / 3 := by
      have h1 := (ContinuousMap.dist_apply_le_dist x).trans_lt hm_ball
      have h2 := hr_equi m x sk hk_ball
      have h3 : dist (u_cov m sk) (u sk) < δ / 9 := by
        rw [dist_comm]; exact (ContinuousMap.dist_apply_le_dist sk).trans_lt hm_ball
      linarith [dist_triangle (u x) (u_cov m x) (u sk),
        dist_triangle (u_cov m x) (u_cov m sk) (u sk)]
    have hv_osc : dist (v sk) (v x) < δ / 3 := by
      have h1 := (ContinuousMap.dist_apply_le_dist sk).trans_lt hn_ball
      have h2 : dist (u_cov n sk) (u_cov n x) < δ / 9 := by
        rw [dist_comm]; exact hr_equi n x sk hk_ball
      have h3 : dist (u_cov n x) (v x) < δ / 9 := by
        rw [dist_comm]; exact (ContinuousMap.dist_apply_le_dist x).trans_lt hn_ball
      linarith [dist_triangle (v sk) (u_cov n sk) (v x),
        dist_triangle (u_cov n sk) (u_cov n x) (v x)]
    have h_sens : dist (u sk) (v sk) < δ / 9 := by
      let f := Function.extend Subtype.val (⇑u) 0 - Function.extend Subtype.val (⇑v) 0
      have hnorm_sq : ‖f (sensors k)‖ ^ 2 ≤ ‖enc u - enc v‖ ^ 2 := by
        have h1 : ‖f (sensors k)‖ ^ 2 ≤ ∑ j : Fin mStar, ‖f (sensors j)‖ ^ 2 :=
          Finset.single_le_sum (fun j _ ↦ sq_nonneg ‖f (sensors j)‖) (Finset.mem_univ k)
        rw [← sensorEncode_norm_sq sensors f] at h1
        have hsub : enc u - enc v = WithLp.toLp 2 (sensorEncode sensors f) := by
          ext q; simp [enc, f]
        have henc_norm : ‖WithLp.toLp 2 (sensorEncode sensors f)‖ ^ 2 =
            ∑ q : Fin (mStar * d_u), (sensorEncode sensors f q) ^ 2 :=
          EuclideanSpace.real_norm_sq_eq _
        rw [hsub, henc_norm]; exact h1
      have hnorm_le : ‖f (sensors k)‖ ≤ ‖enc u - enc v‖ := by
        nlinarith [norm_nonneg (f (sensors k)), norm_nonneg (enc u - enc v)]
      have hfk : f (sensors k) = u sk - v sk := by
        simp only [f, Pi.sub_apply, sk]
        rw [Subtype.val_injective.extend_apply u 0 sk, Subtype.val_injective.extend_apply v 0 sk]
      rw [dist_eq_norm, ← hfk]
      exact hnorm_le.trans_lt (dist_eq_norm (enc u) (enc v) ▸ henc)
    linarith [dist_triangle (u x) (u sk) (v x), dist_triangle (u sk) (v sk) (v x)]
  have henc_cont : Continuous enc := continuous_sensorEnc sensors hsensors_mem
  obtain ⟨A, ξ_cov, hξ_mem, hξ_cov⟩ :=
    exists_finset_ball_cover' (hU.image henc_cont) (r := δ / 18) (by linarith)
  have hA_pos : 0 < A := by
    by_contra h0; have hA0 : A = 0 := Nat.eq_zero_of_not_pos h0; subst hA0
    obtain ⟨u₀, hu₀⟩ := hU_ne; simpa using hξ_cov ⟨u₀, hu₀, rfl⟩
  choose u_net hu_net_mem hu_net_eq using fun a : Fin A ↦ hξ_mem a
  let ψ : Fin A → EuclideanSpace ℝ (Fin (mStar * d_u)) → ℝ :=
    fun a ξ ↦ max 0 (δ / 9 - dist ξ (ξ_cov a))
  have hψ_cont : ∀ a, Continuous (ψ a) :=
    fun a ↦ continuous_const.max (continuous_const.sub (continuous_id.dist continuous_const))
  let denom : EuclideanSpace ℝ (Fin (mStar * d_u)) → ℝ :=
    fun ξ ↦ max (∑ a : Fin A, ψ a ξ) (δ / 18)
  have hdenom_pos : ∀ ξ, 0 < denom ξ := fun ξ ↦ lt_of_lt_of_le (by positivity) (le_max_right _ _)
  let φ : Fin A → EuclideanSpace ℝ (Fin (mStar * d_u)) → ℝ := fun a ξ ↦ ψ a ξ / denom ξ
  refine ⟨mStar, A, hmStar_pos, hA_pos, sensors, u_net, φ, hsensors_mem, hu_net_mem,
    fun a ↦ (hψ_cont a).div ((continuous_finsetSum _ fun a _ ↦ hψ_cont a).max continuous_const)
      fun ξ ↦ (hdenom_pos ξ).ne',
    fun a ξ ↦ div_nonneg (le_max_left _ _) (hdenom_pos ξ).le, ?_, ?_⟩
  · intro u hu
    obtain ⟨a₀, ha₀⟩ := Set.mem_iUnion.mp (hξ_cov ⟨u, hu, rfl⟩)
    rw [Metric.mem_ball] at ha₀
    have hψa : δ / 18 < ψ a₀ (enc u) := lt_max_of_lt_right (by linarith)
    have hsum_ge : δ / 18 ≤ ∑ a : Fin A, ψ a (enc u) :=
      hψa.le.trans (Finset.single_le_sum (fun a _ ↦ (le_max_left (0 : ℝ) _ : 0 ≤ ψ a (enc u)))
        (Finset.mem_univ a₀))
    change ∑ a : Fin A, ψ a (enc u) / denom (enc u) = 1
    dsimp only [denom]
    rw [← Finset.sum_div, max_eq_left hsum_ge]
    exact div_self (by linarith)
  · intro u hu a ha_pos
    have hψ_pos : 0 < ψ a (enc u) :=
      pos_of_mul_pos_left ha_pos (inv_nonneg.mpr (hdenom_pos (enc u)).le)
    have hdist_enc : dist (enc u) (ξ_cov a) < δ / 9 := by
      by_contra! hle
      have h0 : ψ a (enc u) = 0 := max_eq_left (by linarith); linarith
    rw [← hu_net_eq a] at hdist_enc
    exact hdist_u u hu (u_net a) (hu_net_mem a) hdist_enc

private noncomputable def padSensorsRect {d_x mStar : ℕ} (m : ℕ)
    (sensors : Fin mStar → EuclideanSpace ℝ (Fin d_x))
    (x₀ : EuclideanSpace ℝ (Fin d_x)) : Fin m → EuclideanSpace ℝ (Fin d_x) :=
  fun k ↦ if hk : k.val < mStar then sensors ⟨k.val, hk⟩ else x₀

private noncomputable def padBranchANNRect {mStar m d_u outDim A p N : ℕ}
    (W₁ : Matrix (Fin N) (Fin (mStar * d_u)) ℝ) (b₁ : Fin N → ℝ)
    (W₂ : Matrix (Fin (outDim * A)) (Fin N) ℝ) : NeuralNetwork.ANN :=
  let W₁' : Matrix (Fin N) (Fin (m * d_u)) ℝ := Matrix.of fun r q ↦
    let kj := finProdFinEquiv.symm q
    if hk : kj.1.val < mStar then W₁ r (finProdFinEquiv (⟨kj.1.val, hk⟩, kj.2)) else 0
  let W₂' : Matrix (Fin (outDim * p)) (Fin N) ℝ := Matrix.of fun q r ↦
    let ij := finProdFinEquiv.symm q
    if hj : ij.2.val < A then W₂ (finProdFinEquiv (ij.1, ⟨ij.2.val, hj⟩)) r else 0
  NeuralNetwork.ANN.singleHiddenLayerMulti W₁' b₁ W₂'

private noncomputable def padTrunkANNRect {d_y outDim A p N : ℕ}
    (W₁ : Matrix (Fin N) (Fin d_y) ℝ) (b₁ : Fin N → ℝ)
    (W₂ : Matrix (Fin (outDim * A)) (Fin N) ℝ) : NeuralNetwork.ANN :=
  let W₂' : Matrix (Fin (outDim * p)) (Fin N) ℝ := Matrix.of fun q r ↦
    let ij := finProdFinEquiv.symm q
    if hj : ij.2.val < A then W₂ (finProdFinEquiv (ij.1, ⟨ij.2.val, hj⟩)) r else 0
  NeuralNetwork.ANN.singleHiddenLayerMulti W₁ b₁ W₂'

private lemma realizeAt_padBranchANNRect {mStar m d_x d_u outDim A p N : ℕ} (hm : mStar ≤ m)
    (W₁ : Matrix (Fin N) (Fin (mStar * d_u)) ℝ) (b₁ : Fin N → ℝ)
    (W₂ : Matrix (Fin (outDim * A)) (Fin N) ℝ) (σ : ℝ → ℝ)
    (sensors : Fin mStar → EuclideanSpace ℝ (Fin d_x))
    (x₀ : EuclideanSpace ℝ (Fin d_x))
    (g : EuclideanSpace ℝ (Fin d_x) → EuclideanSpace ℝ (Fin d_u))
    (i : Fin outDim) (j : Fin p) :
    (padBranchANNRect (m := m) (p := p) W₁ b₁ W₂).realizeAt σ rfl rfl
        (sensorEncode (padSensorsRect m sensors x₀) g) (finProdFinEquiv (i, j)) =
      if hj : j.val < A then
        (NeuralNetwork.ANN.singleHiddenLayerMulti W₁ b₁ W₂).realize σ
          (sensorEncode sensors g) (finProdFinEquiv (i, ⟨j.val, hj⟩))
      else 0 := by
  change (NeuralNetwork.ANN.singleHiddenLayerMulti _ b₁ _).realize σ
    (sensorEncode (padSensorsRect m sensors x₀) g) (finProdFinEquiv (i, j)) = _
  rw [NeuralNetwork.ANN.realize_singleHiddenLayerMulti_apply]
  have hmul : ∀ r : Fin N,
      ((Matrix.of fun r q ↦
          let kj := finProdFinEquiv.symm q
          if hk : kj.1.val < mStar then W₁ r (finProdFinEquiv (⟨kj.1.val, hk⟩, kj.2)) else 0
        : Matrix (Fin N) (Fin (m * d_u)) ℝ).mulVec
          (sensorEncode (padSensorsRect m sensors x₀) g)) r =
        (W₁.mulVec (sensorEncode sensors g)) r := fun r ↦ by
    simp only [Matrix.mulVec, dotProduct, Matrix.of_apply]
    rw [← finProdFinEquiv.sum_comp, ← finProdFinEquiv.sum_comp,
      Fintype.sum_prod_type, Fintype.sum_prod_type]
    have hsplit : ∀ k : Fin m,
        ∑ c : Fin d_u,
          (let kj := finProdFinEquiv.symm (finProdFinEquiv (k, c))
           if hk : kj.1.val < mStar then W₁ r (finProdFinEquiv (⟨kj.1.val, hk⟩, kj.2)) else 0) *
          sensorEncode (padSensorsRect m sensors x₀) g (finProdFinEquiv (k, c)) =
        if hk : k.val < mStar then
          ∑ c : Fin d_u, W₁ r (finProdFinEquiv (⟨k.val, hk⟩, c)) *
            sensorEncode sensors g (finProdFinEquiv (⟨k.val, hk⟩, c))
        else 0 := fun k ↦ by
      by_cases hk : k.val < mStar
      · simp only [hk, ↓reduceDIte, Equiv.symm_apply_apply]
        refine Finset.sum_congr rfl fun c _ ↦ ?_
        simp only [sensorEncode_finProdFinEquiv, padSensorsRect, hk, ↓reduceDIte]
      · simp [hk, Equiv.symm_apply_apply]
    simp_rw [hsplit]
    let e : Fin mStar ↪ Fin m := ⟨fun k ↦ ⟨k.val, k.isLt.trans_le hm⟩, fun a b h ↦ by
      ext; simpa using congrArg Fin.val h⟩
    let f : Fin m → ℝ := fun k ↦
      if hk : k.val < mStar then
        ∑ c : Fin d_u, W₁ r (finProdFinEquiv (⟨k.val, hk⟩, c)) *
          sensorEncode sensors g (finProdFinEquiv (⟨k.val, hk⟩, c))
      else 0
    have hf_sub : ∀ k ∈ Finset.univ, k ∉ Finset.univ.map e → f k = 0 := fun k _ hnot ↦ by
      have hk : ¬ k.val < mStar := fun hlt ↦ hnot (Finset.mem_map.mpr
        ⟨⟨k.val, hlt⟩, Finset.mem_univ _, by ext; rfl⟩)
      simp [f, hk]
    change ∑ k : Fin m, f k = _
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.map e)) hf_sub, Finset.sum_map]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    dsimp only [f]; split_ifs with hk <;> [rfl; exact absurd k.isLt hk]
  simp_rw [hmul, Matrix.of_apply, Equiv.symm_apply_apply]
  by_cases hj : j.val < A
  · simp [hj, NeuralNetwork.ANN.realize_singleHiddenLayerMulti_apply]
  · simp [hj]

private lemma realizeAt_padTrunkANNRect {d_y outDim A p N : ℕ}
    (W₁ : Matrix (Fin N) (Fin d_y) ℝ) (b₁ : Fin N → ℝ)
    (W₂ : Matrix (Fin (outDim * A)) (Fin N) ℝ) (σ : ℝ → ℝ)
    (y : EuclideanSpace ℝ (Fin d_y)) (i : Fin outDim) (j : Fin p) :
    (padTrunkANNRect (p := p) W₁ b₁ W₂).realizeAt σ rfl rfl y.ofLp (finProdFinEquiv (i, j)) =
      if hj : j.val < A then
        (NeuralNetwork.ANN.singleHiddenLayerMulti W₁ b₁ W₂).realize σ y.ofLp
          (finProdFinEquiv (i, ⟨j.val, hj⟩))
      else 0 := by
  change (NeuralNetwork.ANN.singleHiddenLayerMulti W₁ b₁ _).realize σ y.ofLp
    (finProdFinEquiv (i, j)) = _
  rw [NeuralNetwork.ANN.realize_singleHiddenLayerMulti_apply]
  simp only [Matrix.of_apply, Equiv.symm_apply_apply]
  by_cases hj : j.val < A
  · simp [hj, NeuralNetwork.ANN.realize_singleHiddenLayerMulti_apply]
  · simp [hj]

private lemma exists_singleHiddenLayerMulti_c11_approx_rect {a b c d : ℝ} (hab : a < b)
    (hcd : c < d) {σ : ℝ → ℝ} (hσ : ContDiff ℝ ∞ σ) (hσ_np : ¬ NeuralNetwork.IsPolynomialFun σ)
    {ℓ : ℕ} (f f_x f_nu f_xnu : Fin ℓ → ℝ → ℝ → ℝ)
    (hfx : ∀ j, ContinuousOn (Function.uncurry (f_x j)) (Icc a b ×ˢ Icc c d))
    (hfnu : ∀ j, ContinuousOn (Function.uncurry (f_nu j)) (Icc a b ×ˢ Icc c d))
    (hfxnu : ∀ j, ContinuousOn (Function.uncurry (f_xnu j)) (Icc a b ×ˢ Icc c d))
    (hdx : ∀ j, ∀ x ∈ Icc a b, ∀ ν ∈ Icc c d,
      HasDerivWithinAt (fun ξ ↦ f j ξ ν) (f_x j x ν) (Icc a b) x)
    (hdnu : ∀ j, ∀ x ∈ Icc a b, ∀ ν ∈ Icc c d,
      HasDerivWithinAt (fun η ↦ f j x η) (f_nu j x ν) (Icc c d) ν)
    (hdxnu : ∀ j, ∀ x ∈ Icc a b, ∀ ν ∈ Icc c d,
      HasDerivWithinAt (fun η ↦ f_x j x η) (f_xnu j x ν) (Icc c d) ν)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (N : ℕ) (W₁ : Matrix (Fin N) (Fin 2) ℝ) (b₁ : Fin N → ℝ) (W₂ : Matrix (Fin ℓ) (Fin N) ℝ),
      let h : EuclideanSpace ℝ (Fin 2) → (Fin ℓ → ℝ) :=
        fun z ↦ (NeuralNetwork.ANN.singleHiddenLayerMulti W₁ b₁ W₂).realize σ z.ofLp
      ∀ j : Fin ℓ, ∀ x ∈ Icc a b, ∀ ν ∈ Icc c d,
        |h (WithLp.toLp 2 ![x, ν]) j - f j x ν| < ε ∧
        |deriv (fun ξ ↦ h (WithLp.toLp 2 ![ξ, ν]) j) x - f_x j x ν| < ε ∧
        |deriv (fun η ↦ h (WithLp.toLp 2 ![x, η]) j) ν - f_nu j x ν| < ε ∧
        |deriv (fun η ↦ deriv (fun ξ ↦ h (WithLp.toLp 2 ![ξ, η]) j) x) ν - f_xnu j x ν| < ε ∧
        |deriv (fun ξ ↦ deriv (fun η ↦ h (WithLp.toLp 2 ![ξ, η]) j) ν) x - f_xnu j x ν| < ε := by
  classical
  have hcoord : ∀ j : Fin ℓ, ∃ (N_j : ℕ) (W₁_j : Matrix (Fin N_j) (Fin 2) ℝ)
      (b₁_j w₂_j : Fin N_j → ℝ),
      let h_j := (NeuralNetwork.ANN.singleHiddenLayerZeroBias W₁_j b₁_j w₂_j).realizeEuclidScalar
        σ rfl rfl
      ∀ x ∈ Icc a b, ∀ ν ∈ Icc c d,
        |h_j (WithLp.toLp 2 ![x, ν]) - f j x ν| < ε ∧
        |deriv (fun ξ ↦ h_j (WithLp.toLp 2 ![ξ, ν])) x - f_x j x ν| < ε ∧
        |deriv (fun η ↦ h_j (WithLp.toLp 2 ![x, η])) ν - f_nu j x ν| < ε ∧
        |deriv (fun η ↦ deriv (fun ξ ↦ h_j (WithLp.toLp 2 ![ξ, η])) x) ν - f_xnu j x ν| < ε ∧
        |deriv (fun ξ ↦ deriv (fun η ↦ h_j (WithLp.toLp 2 ![ξ, η])) ν) x - f_xnu j x ν| < ε :=
    fun j ↦ exists_singleHiddenLayerZeroBias_c11_approx_rect hab hcd hσ hσ_np
      (hfx j) (hfnu j) (hfxnu j) (hdx j) (hdnu j) (hdxnu j) hε
  choose N_j W₁_j b₁_j w₂_j h_j_bd using hcoord
  let e : (Σ j : Fin ℓ, Fin (N_j j)) ≃ Fin (∑ j : Fin ℓ, N_j j) := finSigmaFinEquiv
  let N := ∑ j : Fin ℓ, N_j j
  let W₁ : Matrix (Fin N) (Fin 2) ℝ := Matrix.of fun k i ↦ W₁_j (e.symm k).1 (e.symm k).2 i
  let b₁ : Fin N → ℝ := fun k ↦ b₁_j (e.symm k).1 (e.symm k).2
  let W₂ : Matrix (Fin ℓ) (Fin N) ℝ := Matrix.of fun j k ↦
    if (e.symm k).1 = j then w₂_j (e.symm k).1 (e.symm k).2 else 0
  refine ⟨N, W₁, b₁, W₂, fun j x hx ν hν ↦ ?_⟩
  have heq : (fun z : EuclideanSpace ℝ (Fin 2) ↦
      (NeuralNetwork.ANN.singleHiddenLayerMulti W₁ b₁ W₂).realize σ z.ofLp j) =
      (NeuralNetwork.ANN.singleHiddenLayerZeroBias (W₁_j j) (b₁_j j)
        (w₂_j j)).realizeEuclidScalar σ rfl rfl := by
    ext z
    rw [NeuralNetwork.ANN.realize_singleHiddenLayerMulti_apply,
      NeuralNetwork.ANN.realizeEuclidScalar_singleHiddenLayerZeroBias,
      ← e.sum_comp, Fintype.sum_sigma]
    have hsplit : ∀ j' : Fin ℓ,
        (∑ k : Fin (N_j j'), W₂ j (e ⟨j', k⟩) *
            σ ((W₁.mulVec z.ofLp) (e ⟨j', k⟩) + b₁ (e ⟨j', k⟩))) =
          if j' = j then
            ∑ k : Fin (N_j j), w₂_j j k * σ (((W₁_j j).mulVec z.ofLp) k + b₁_j j k)
          else 0 := fun j' ↦ by
      by_cases hj : j' = j
      · subst hj; simp only [↓reduceIte]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        have hmv : (W₁.mulVec z.ofLp) (e ⟨j', k⟩) = ((W₁_j j').mulVec z.ofLp) k := by
          simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, W₁, Matrix.of_apply]
          have hfn : ∀ p : Σ j, Fin (N_j j), p = ⟨j', k⟩ →
              W₁_j p.1 p.2 0 * z.ofLp 0 + W₁_j p.1 p.2 1 * z.ofLp 1 =
              W₁_j j' k 0 * z.ofLp 0 + W₁_j j' k 1 * z.ofLp 1 := by rintro _ rfl; rfl
          exact hfn _ (e.symm_apply_apply _)
        simp only [W₂, b₁, Matrix.of_apply, hmv]
        have hfn : ∀ p : Σ j, Fin (N_j j), p = ⟨j', k⟩ →
            (if p.1 = j' then w₂_j p.1 p.2 else 0) *
              σ (((W₁_j j').mulVec z.ofLp) k + b₁_j p.1 p.2) =
            w₂_j j' k * σ (((W₁_j j').mulVec z.ofLp) k + b₁_j j' k) := by
          rintro _ rfl; simp
        exact hfn _ (e.symm_apply_apply _)
      · simp only [hj, ↓reduceIte]
        refine Finset.sum_eq_zero fun k _ ↦ ?_
        have hsymm : e.symm (e ⟨j', k⟩) = ⟨j', k⟩ := e.symm_apply_apply _
        simp [W₂, hsymm, hj]
    simp_rw [hsplit]
    rw [Finset.sum_ite_eq' Finset.univ j]
    simp
  have hpt : ∀ ξ η,
      (NeuralNetwork.ANN.singleHiddenLayerMulti W₁ b₁ W₂).realize σ ![ξ, η] j =
        (NeuralNetwork.ANN.singleHiddenLayerZeroBias (W₁_j j) (b₁_j j)
          (w₂_j j)).realizeEuclidScalar σ rfl rfl (WithLp.toLp 2 ![ξ, η]) :=
    fun ξ η ↦ congrFun heq (WithLp.toLp 2 ![ξ, η])
  simp only [hpt]
  exact h_j_bd j x hx ν hν

private lemma exists_singleHiddenLayerMulti_c01_approx_rect {a b c d : ℝ} (hab : a < b)
    (hcd : c < d) {σ : ℝ → ℝ} (hσ : ContDiff ℝ ∞ σ) (hσ_np : ¬ NeuralNetwork.IsPolynomialFun σ)
    {ℓ : ℕ} (f f_nu : Fin ℓ → ℝ → ℝ → ℝ)
    (hf : ∀ j, ContinuousOn (Function.uncurry (f j)) (Icc a b ×ˢ Icc c d))
    (hfnu : ∀ j, ContinuousOn (Function.uncurry (f_nu j)) (Icc a b ×ˢ Icc c d))
    (hdnu : ∀ j, ∀ x ∈ Icc a b, ∀ ν ∈ Icc c d,
      HasDerivWithinAt (fun η ↦ f j x η) (f_nu j x ν) (Icc c d) ν)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (N : ℕ) (W₁ : Matrix (Fin N) (Fin 2) ℝ) (b₁ : Fin N → ℝ) (W₂ : Matrix (Fin ℓ) (Fin N) ℝ),
      let h : EuclideanSpace ℝ (Fin 2) → (Fin ℓ → ℝ) :=
        fun z ↦ (NeuralNetwork.ANN.singleHiddenLayerMulti W₁ b₁ W₂).realize σ z.ofLp
      ∀ j : Fin ℓ, ∀ x ∈ Icc a b, ∀ ν ∈ Icc c d,
        |h (WithLp.toLp 2 ![x, ν]) j - f j x ν| < ε ∧
        |deriv (fun η ↦ h (WithLp.toLp 2 ![x, η]) j) ν - f_nu j x ν| < ε := by
  classical
  have hcoord : ∀ j : Fin ℓ, ∃ (N_j : ℕ) (W₁_j : Matrix (Fin N_j) (Fin 2) ℝ)
      (b₁_j w₂_j : Fin N_j → ℝ),
      let h_j := (NeuralNetwork.ANN.singleHiddenLayerZeroBias W₁_j b₁_j w₂_j).realizeEuclidScalar
        σ rfl rfl
      ∀ x ∈ Icc a b, ∀ ν ∈ Icc c d,
        |h_j (WithLp.toLp 2 ![x, ν]) - f j x ν| < ε ∧
        |deriv (fun η ↦ h_j (WithLp.toLp 2 ![x, η])) ν - f_nu j x ν| < ε :=
    fun j ↦ exists_singleHiddenLayerZeroBias_c01_approx_rect hab hcd hσ hσ_np
      (hf j) (hfnu j) (hdnu j) hε
  choose N_j W₁_j b₁_j w₂_j h_j_bd using hcoord
  let e : (Σ j : Fin ℓ, Fin (N_j j)) ≃ Fin (∑ j : Fin ℓ, N_j j) := finSigmaFinEquiv
  let N := ∑ j : Fin ℓ, N_j j
  let W₁ : Matrix (Fin N) (Fin 2) ℝ := Matrix.of fun k i ↦ W₁_j (e.symm k).1 (e.symm k).2 i
  let b₁ : Fin N → ℝ := fun k ↦ b₁_j (e.symm k).1 (e.symm k).2
  let W₂ : Matrix (Fin ℓ) (Fin N) ℝ := Matrix.of fun j k ↦
    if (e.symm k).1 = j then w₂_j (e.symm k).1 (e.symm k).2 else 0
  refine ⟨N, W₁, b₁, W₂, fun j x hx ν hν ↦ ?_⟩
  have heq : (fun z : EuclideanSpace ℝ (Fin 2) ↦
      (NeuralNetwork.ANN.singleHiddenLayerMulti W₁ b₁ W₂).realize σ z.ofLp j) =
      (NeuralNetwork.ANN.singleHiddenLayerZeroBias (W₁_j j) (b₁_j j)
        (w₂_j j)).realizeEuclidScalar σ rfl rfl := by
    ext z
    rw [NeuralNetwork.ANN.realize_singleHiddenLayerMulti_apply,
      NeuralNetwork.ANN.realizeEuclidScalar_singleHiddenLayerZeroBias,
      ← e.sum_comp, Fintype.sum_sigma]
    have hsplit : ∀ j' : Fin ℓ,
        (∑ k : Fin (N_j j'), W₂ j (e ⟨j', k⟩) *
            σ ((W₁.mulVec z.ofLp) (e ⟨j', k⟩) + b₁ (e ⟨j', k⟩))) =
          if j' = j then
            ∑ k : Fin (N_j j), w₂_j j k * σ (((W₁_j j).mulVec z.ofLp) k + b₁_j j k)
          else 0 := fun j' ↦ by
      by_cases hj : j' = j
      · subst hj; simp only [↓reduceIte]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        have hmv : (W₁.mulVec z.ofLp) (e ⟨j', k⟩) = ((W₁_j j').mulVec z.ofLp) k := by
          simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, W₁, Matrix.of_apply]
          have hfn : ∀ p : Σ j, Fin (N_j j), p = ⟨j', k⟩ →
              W₁_j p.1 p.2 0 * z.ofLp 0 + W₁_j p.1 p.2 1 * z.ofLp 1 =
              W₁_j j' k 0 * z.ofLp 0 + W₁_j j' k 1 * z.ofLp 1 := by rintro _ rfl; rfl
          exact hfn _ (e.symm_apply_apply _)
        simp only [W₂, b₁, Matrix.of_apply, hmv]
        have hfn : ∀ p : Σ j, Fin (N_j j), p = ⟨j', k⟩ →
            (if p.1 = j' then w₂_j p.1 p.2 else 0) *
              σ (((W₁_j j').mulVec z.ofLp) k + b₁_j p.1 p.2) =
            w₂_j j' k * σ (((W₁_j j').mulVec z.ofLp) k + b₁_j j' k) := by
          rintro _ rfl; simp
        exact hfn _ (e.symm_apply_apply _)
      · simp only [hj, ↓reduceIte]
        refine Finset.sum_eq_zero fun k _ ↦ ?_
        have hsymm : e.symm (e ⟨j', k⟩) = ⟨j', k⟩ := e.symm_apply_apply _
        simp [W₂, hsymm, hj]
    simp_rw [hsplit]
    rw [Finset.sum_ite_eq' Finset.univ j]
    simp
  have hpt : ∀ ξ η,
      (NeuralNetwork.ANN.singleHiddenLayerMulti W₁ b₁ W₂).realize σ ![ξ, η] j =
        (NeuralNetwork.ANN.singleHiddenLayerZeroBias (W₁_j j) (b₁_j j)
          (w₂_j j)).realizeEuclidScalar σ rfl rfl (WithLp.toLp 2 ![ξ, η]) :=
    fun ξ η ↦ congrFun heq (WithLp.toLp 2 ![ξ, η])
  simp only [hpt]
  exact h_j_bd j x hx ν hν

private noncomputable def extRect {a b c d : ℝ} (F : C(rectBox a b c d, ℝ)) : ℝ → ℝ → ℝ :=
  fun x ν ↦ Function.extend Subtype.val (⇑F) 0 (rectPt x ν)

private lemma continuousOn_extRect {a b c d : ℝ} (F : C(rectBox a b c d, ℝ)) :
    ContinuousOn (Function.uncurry (extRect F)) (Icc a b ×ˢ Icc c d) := by
  rw [continuousOn_iff_continuous_domRestrict]
  have hmap : Continuous (fun p : (Icc a b ×ˢ Icc c d : Set (ℝ × ℝ)) ↦
      (⟨rectPt p.val.1 p.val.2, rectPt_mem_rectBox p.property.1 p.property.2⟩ : rectBox a b c d)) :=
    Continuous.subtype_mk ((contDiff_rectPt (n := 0)).continuous.comp
      ((continuous_fst.prodMk continuous_snd).comp continuous_subtypeVal)) _
  have heq : (Icc a b ×ˢ Icc c d : Set (ℝ × ℝ)).domRestrict (Function.uncurry (extRect F)) =
      fun p ↦ F ⟨rectPt p.val.1 p.val.2, rectPt_mem_rectBox p.property.1 p.property.2⟩ := by
    ext ⟨⟨x, ν⟩, hx, hν⟩
    exact Subtype.val_injective.extend_apply (⇑F) 0
      ⟨rectPt x ν, rectPt_mem_rectBox hx hν⟩
  rw [heq]
  exact F.continuous.comp hmap

private lemma pou_combine {α γ : Type*} {A : ℕ} {U : Set α} [PseudoMetricSpace α]
    {δ ε M_G η_b η_t : ℝ} {φ : Fin A → γ → ℝ} {enc : α → γ}
    {u_net : Fin A → α} (hφ_nonneg : ∀ a ξ, 0 ≤ φ a ξ) (hφ_sum : ∀ u ∈ U, ∑ a, φ a (enc u) = 1)
    (hφ_supp : ∀ u ∈ U, ∀ a, 0 < φ a (enc u) → dist u (u_net a) < δ)
    (hu_net_mem : ∀ a, u_net a ∈ U) (hA_pos : 0 < A) (hη_b_pos : 0 < η_b) (_hη_t_le : η_t ≤ 1)
    (hη_b_eq : (A : ℝ) * (η_b * (M_G + 1)) = ε / 8)
    (hη_t_le_eps : η_t ≤ ε / 8)
    {u : α} (hu : u ∈ U) (br_net : Fin A → ℝ) (hbr : ∀ a, |br_net a - φ a (enc u)| < η_b)
    (Op : α → ℝ) (hOp_mod : ∀ u₁ ∈ U, ∀ u₂ ∈ U, dist u₁ u₂ < δ → |Op u₁ - Op u₂| < ε / 4)
    (g_net : Fin A → ℝ) (hg_tr : ∀ a, |g_net a - Op (u_net a)| < η_t)
    (hg_bd : ∀ a, |Op (u_net a)| ≤ M_G) :
    |(∑ a : Fin A, br_net a * g_net a) - Op u| < ε := by
  have hA0 : (0 : ℝ) < (A : ℝ) := Nat.cast_pos.mpr hA_pos
  have hM0 : 0 ≤ M_G := (abs_nonneg (Op (u_net ⟨0, hA_pos⟩))).trans (hg_bd ⟨0, hA_pos⟩)
  have hε : 0 < ε := by
    have : 0 < ε / 8 := by rw [← hη_b_eq]; positivity
    linarith
  have hpou : |Op u - ∑ a : Fin A, φ a (enc u) * Op (u_net a)| ≤ ε / 4 := by
    have heq : Op u - ∑ a : Fin A, φ a (enc u) * Op (u_net a) =
        ∑ a : Fin A, φ a (enc u) * (Op u - Op (u_net a)) := by
      have h1 : Op u = ∑ a : Fin A, φ a (enc u) * Op u := by
        rw [← Finset.sum_mul, hφ_sum u hu, one_mul]
      conv_lhs => rw [h1, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun a _ ↦ by ring
    rw [heq]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ a : Fin A, |φ a (enc u) * (Op u - Op (u_net a))|
        ≤ ∑ a : Fin A, φ a (enc u) * (ε / 4) := by
          refine Finset.sum_le_sum fun a _ ↦ ?_
          rw [abs_mul, abs_of_nonneg (hφ_nonneg a (enc u))]
          rcases eq_or_lt_of_le (hφ_nonneg a (enc u)) with hzero | hpos
          · rw [← hzero, zero_mul, zero_mul]
          · have hpt := hOp_mod u hu (u_net a) (hu_net_mem a) (hφ_supp u hu a hpos)
            exact mul_le_mul_of_nonneg_left hpt.le (hφ_nonneg a (enc u))
      _ = (∑ a : Fin A, φ a (enc u)) * (ε / 4) := (Finset.sum_mul _ _ _).symm
      _ = ε / 4 := by rw [hφ_sum u hu, one_mul]
  have hnet_err : |(∑ a : Fin A, br_net a * g_net a) -
      ∑ a : Fin A, φ a (enc u) * Op (u_net a)| ≤ ε / 4 := by
    rw [← Finset.sum_sub_distrib]
    have hterm : ∀ a : Fin A, |br_net a * g_net a - φ a (enc u) * Op (u_net a)| ≤
        η_b * (M_G + 1) + φ a (enc u) * η_t := fun a ↦ by
      have hga_bd : |g_net a| ≤ M_G + 1 := by
        have htri : |g_net a| ≤ |g_net a - Op (u_net a)| + |Op (u_net a)| := by
          simpa [sub_add_cancel] using abs_add_le (g_net a - Op (u_net a)) (Op (u_net a))
        linarith [hg_tr a, hg_bd a]
      have hid : br_net a * g_net a - φ a (enc u) * Op (u_net a) =
          (br_net a - φ a (enc u)) * g_net a + φ a (enc u) * (g_net a - Op (u_net a)) := by ring
      calc |br_net a * g_net a - φ a (enc u) * Op (u_net a)|
          ≤ |(br_net a - φ a (enc u)) * g_net a| +
            |φ a (enc u) * (g_net a - Op (u_net a))| := by rw [hid]; exact abs_add_le _ _
        _ = |br_net a - φ a (enc u)| * |g_net a| +
            φ a (enc u) * |g_net a - Op (u_net a)| := by
            rw [abs_mul, abs_mul, abs_of_nonneg (hφ_nonneg a (enc u))]
        _ ≤ η_b * (M_G + 1) + φ a (enc u) * η_t :=
            add_le_add (mul_le_mul (hbr a).le hga_bd (abs_nonneg _) hη_b_pos.le)
              (mul_le_mul_of_nonneg_left (hg_tr a).le (hφ_nonneg a (enc u)))
    have h1_sum : (∑ _a : Fin A, η_b * (M_G + 1)) = ε / 8 := by
      simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]; exact hη_b_eq
    have h2_sum : (∑ a : Fin A, φ a (enc u) * η_t) ≤ ε / 8 := by
      rw [← Finset.sum_mul, hφ_sum u hu, one_mul]; exact hη_t_le_eps
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ a : Fin A, |br_net a * g_net a - φ a (enc u) * Op (u_net a)|
        ≤ ∑ a : Fin A, (η_b * (M_G + 1) + φ a (enc u) * η_t) :=
          Finset.sum_le_sum fun a _ ↦ hterm a
      _ = (∑ _a : Fin A, η_b * (M_G + 1)) + ∑ a : Fin A, φ a (enc u) * η_t :=
          Finset.sum_add_distrib
      _ ≤ ε / 8 + ε / 8 := add_le_add h1_sum.le h2_sum
      _ = ε / 4 := by ring
  calc |(∑ a : Fin A, br_net a * g_net a) - Op u|
      ≤ |(∑ a : Fin A, br_net a * g_net a) - ∑ a : Fin A, φ a (enc u) * Op (u_net a)| +
        |∑ a : Fin A, φ a (enc u) * Op (u_net a) - Op u| := by
        simpa [sub_add_sub_cancel] using
          abs_add_le
            ((∑ a : Fin A, br_net a * g_net a) - ∑ a : Fin A, φ a (enc u) * Op (u_net a))
            ((∑ a : Fin A, φ a (enc u) * Op (u_net a)) - Op u)
    _ ≤ ε / 4 + ε / 4 := by
        rw [abs_sub_comm (∑ a : Fin A, φ a (enc u) * Op (u_net a)) (Op u)]
        exact add_le_add hnet_err hpou
    _ < ε := by linarith

end Helpers

section PublicTheorems

/-- **Rectangular $C^{1,1}$ DeepONet Universal Approximation Theorem**: for nonempty compact
$X \subseteq \mathbb{R}^{d_x}$, compact rectangle $R = [a, b] \times [c, d]$ (`a < b`, `c < d`),
compact $\mathcal{U} \subseteq C(X, \mathbb{R}^{d_u})$, operators
$\mathcal{G}, \mathcal{G}_x, \mathcal{G}_\nu, \mathcal{G}_{x\nu} : C(X, \mathbb{R}^{d_u}) \to
C(R, \mathbb{R})$ continuous on $\mathcal{U}$ such that $\mathcal{G}_x(u), \mathcal{G}_\nu(u),
\mathcal{G}_{x\nu}(u)$ compute the coordinate partial derivatives $\partial_x \mathcal{G}(u)$,
$\partial_\nu \mathcal{G}(u)$, and $\partial_\nu \partial_x \mathcal{G}(u)$ on `[a, b] × [c, d]`,
and any smooth non-polynomial activation $\sigma : \mathbb{R} \to \mathbb{R}$, every accuracy
$\varepsilon > 0$ is achieved simultaneously for value and all partial derivatives $\partial_x$,
$\partial_\nu$, $\partial_\nu \partial_x$, $\partial_x \partial_\nu$ uniformly over $\mathcal{U}$
and `[a, b] × [c, d]` by a single scalar `DeepONet (m * d_u) 2 1 p` for all $m \ge m^*$ and
$p \ge p^*$. -/
theorem exists_deepONet_c11_approx_compact {d_x d_u : ℕ} {a b c d : ℝ} (hab : a < b) (hcd : c < d)
    {X : Set (EuclideanSpace ℝ (Fin d_x))} (hX : IsCompact X) (hX_ne : X.Nonempty)
    {U : Set C(X, EuclideanSpace ℝ (Fin d_u))} (hU : IsCompact U)
    (G G_x G_nu G_xnu : C(X, EuclideanSpace ℝ (Fin d_u)) → C(rectBox a b c d, ℝ))
    (hG : ContinuousOn G U) (hGx : ContinuousOn G_x U)
    (hGnu : ContinuousOn G_nu U) (hGxnu : ContinuousOn G_xnu U)
    (hdx : ∀ u ∈ U, ∀ (x) (hx : x ∈ Icc a b) (ν) (hν : ν ∈ Icc c d),
      HasDerivWithinAt (fun ξ ↦ Function.extend Subtype.val (⇑(G u)) 0 (WithLp.toLp 2 ![ξ, ν]))
        (G_x u ⟨WithLp.toLp 2 ![x, ν], mem_rectBox_iff.mpr ⟨by simpa using hx, by simpa using hν⟩⟩)
        (Icc a b) x)
    (hdnu : ∀ u ∈ U, ∀ (x) (hx : x ∈ Icc a b) (ν) (hν : ν ∈ Icc c d),
      HasDerivWithinAt (fun η ↦ Function.extend Subtype.val (⇑(G u)) 0 (WithLp.toLp 2 ![x, η]))
        (G_nu u ⟨WithLp.toLp 2 ![x, ν], mem_rectBox_iff.mpr ⟨by simpa using hx, by simpa using hν⟩⟩)
        (Icc c d) ν)
    (hdxnu : ∀ u ∈ U, ∀ (x) (hx : x ∈ Icc a b) (ν) (hν : ν ∈ Icc c d),
      HasDerivWithinAt (fun η ↦ Function.extend Subtype.val (⇑(G_x u)) 0 (WithLp.toLp 2 ![x, η]))
        (G_xnu u ⟨WithLp.toLp 2 ![x, ν],
          mem_rectBox_iff.mpr ⟨by simpa using hx, by simpa using hν⟩⟩)
        (Icc c d) ν)
    {σ : ℝ → ℝ} (hσ : ContDiff ℝ ∞ σ) (hσ_np : ¬ NeuralNetwork.IsPolynomialFun σ)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ mStar pStar : ℕ, 1 ≤ mStar ∧ 1 ≤ pStar ∧
      ∀ m ≥ mStar, ∀ p ≥ pStar,
        ∃ (sensors : Fin m → EuclideanSpace ℝ (Fin d_x))
          (D : DeepONet (m * d_u) 2 1 p),
          (∀ k, sensors k ∈ X) ∧
          ∀ u ∈ U, ∀ (x) (hx : x ∈ Icc a b) (ν) (hν : ν ∈ Icc c d),
            let val := fun ξ η ↦ D.evalScalar σ
              (sensorEncode sensors (Function.extend Subtype.val u 0)) (WithLp.toLp 2 ![ξ, η])
            let z : rectBox a b c d :=
              ⟨WithLp.toLp 2 ![x, ν], mem_rectBox_iff.mpr ⟨by simpa using hx, by simpa using hν⟩⟩
            |val x ν - G u z| < ε ∧
            |deriv (fun ξ ↦ val ξ ν) x - G_x u z| < ε ∧
            |deriv (fun η ↦ val x η) ν - G_nu u z| < ε ∧
            |deriv (fun η ↦ deriv (fun ξ ↦ val ξ η) x) ν - G_xnu u z| < ε ∧
            |deriv (fun ξ ↦ deriv (fun η ↦ val ξ η) ν) x - G_xnu u z| < ε := by
  classical
  have : CompactSpace X := isCompact_iff_compactSpace.mp hX
  have : CompactSpace (rectBox a b c d) := isCompact_iff_compactSpace.mp (isCompact_rectBox a b c d)
  obtain ⟨x₀, hx₀⟩ := hX_ne
  rcases U.eq_empty_or_nonempty with rfl | hU_ne
  · refine ⟨1, 1, le_rfl, le_rfl, fun m _ p _ ↦
      ⟨fun _ ↦ x₀, DeepONet.uniform (m * d_u) 1 1 2 1 1 1 p,
        fun _ ↦ hx₀, fun _ h ↦ False.elim h⟩⟩
  · obtain ⟨δ₀, hδ₀, hG_mod⟩ := Metric.uniformContinuousOn_iff.mp
      (hU.uniformContinuousOn_of_continuous hG) (ε / 4) (by linarith)
    obtain ⟨δ₁, hδ₁, hGx_mod⟩ := Metric.uniformContinuousOn_iff.mp
      (hU.uniformContinuousOn_of_continuous hGx) (ε / 4) (by linarith)
    obtain ⟨δ₂, hδ₂, hGnu_mod⟩ := Metric.uniformContinuousOn_iff.mp
      (hU.uniformContinuousOn_of_continuous hGnu) (ε / 4) (by linarith)
    obtain ⟨δ₃, hδ₃, hGxnu_mod⟩ := Metric.uniformContinuousOn_iff.mp
      (hU.uniformContinuousOn_of_continuous hGxnu) (ε / 4) (by linarith)
    let δ := min (min δ₀ δ₁) (min δ₂ δ₃)
    have hδ : 0 < δ := lt_min (lt_min hδ₀ hδ₁) (lt_min hδ₂ hδ₃)
    obtain ⟨mStar, A, hmStar_pos, hA_pos, sensors, u_net, φ, hsensors_mem, hu_net_mem,
        hφ_cont, hφ_nonneg, hφ_sum, hφ_supp⟩ :=
      exists_sensor_partition_approx_rect ⟨x₀, hx₀⟩ hU hU_ne hδ
    let enc : C(X, EuclideanSpace ℝ (Fin d_u)) → EuclideanSpace ℝ (Fin (mStar * d_u)) :=
      fun u ↦ WithLp.toLp 2 (sensorEncode sensors (Function.extend Subtype.val u 0))
    have henc_cont : Continuous enc := continuous_sensorEnc sensors hsensors_mem
    let K_enc := enc '' U
    have hK_enc : IsCompact K_enc := hU.image henc_cont
    let F_br : EuclideanSpace ℝ (Fin (mStar * d_u)) → (Fin (1 * A) → ℝ) :=
      fun ξ q ↦ φ (finProdFinEquiv.symm q).2 ξ
    let F_val : Fin (1 * A) → ℝ → ℝ → ℝ := fun q ↦ extRect (G (u_net (finProdFinEquiv.symm q).2))
    let F_dx : Fin (1 * A) → ℝ → ℝ → ℝ := fun q ↦ extRect (G_x (u_net (finProdFinEquiv.symm q).2))
    let F_dnu : Fin (1 * A) → ℝ → ℝ → ℝ := fun q ↦ extRect (G_nu (u_net (finProdFinEquiv.symm q).2))
    let F_dxnu : Fin (1 * A) → ℝ → ℝ → ℝ :=
      fun q ↦ extRect (G_xnu (u_net (finProdFinEquiv.symm q).2))
    let M_G : ℝ := 1 + ∑ a : Fin A, (‖G (u_net a)‖ + ‖G_x (u_net a)‖ +
      ‖G_nu (u_net a)‖ + ‖G_xnu (u_net a)‖)
    have hMG_pos : 0 < M_G := by
      have : 0 ≤ ∑ a : Fin A, (‖G (u_net a)‖ + ‖G_x (u_net a)‖ +
          ‖G_nu (u_net a)‖ + ‖G_xnu (u_net a)‖) := Finset.sum_nonneg fun _ _ ↦ by positivity
      linarith
    have hF_bd : ∀ q : Fin (1 * A), ∀ x ∈ Icc a b, ∀ ν ∈ Icc c d,
        |F_val q x ν| ≤ M_G ∧ |F_dx q x ν| ≤ M_G ∧ |F_dnu q x ν| ≤ M_G ∧ |F_dxnu q x ν| ≤ M_G := by
      intro q x hx ν hν
      let k := (finProdFinEquiv.symm q).2
      let z : rectBox a b c d := ⟨rectPt x ν, rectPt_mem_rectBox hx hν⟩
      have he0 : F_val q x ν = G (u_net k) z :=
        Subtype.val_injective.extend_apply (⇑(G (u_net k))) 0 z
      have he1 : F_dx q x ν = G_x (u_net k) z :=
        Subtype.val_injective.extend_apply (⇑(G_x (u_net k))) 0 z
      have he2 : F_dnu q x ν = G_nu (u_net k) z :=
        Subtype.val_injective.extend_apply (⇑(G_nu (u_net k))) 0 z
      have he3 : F_dxnu q x ν = G_xnu (u_net k) z :=
        Subtype.val_injective.extend_apply (⇑(G_xnu (u_net k))) 0 z
      have h0 : |F_val q x ν| ≤ ‖G (u_net k)‖ :=
        he0 ▸ Real.norm_eq_abs _ ▸ ContinuousMap.norm_coe_le_norm (G (u_net k)) z
      have h1 : |F_dx q x ν| ≤ ‖G_x (u_net k)‖ :=
        he1 ▸ Real.norm_eq_abs _ ▸ ContinuousMap.norm_coe_le_norm (G_x (u_net k)) z
      have h2 : |F_dnu q x ν| ≤ ‖G_nu (u_net k)‖ :=
        he2 ▸ Real.norm_eq_abs _ ▸ ContinuousMap.norm_coe_le_norm (G_nu (u_net k)) z
      have h3 : |F_dxnu q x ν| ≤ ‖G_xnu (u_net k)‖ :=
        he3 ▸ Real.norm_eq_abs _ ▸ ContinuousMap.norm_coe_le_norm (G_xnu (u_net k)) z
      have hs : ‖G (u_net k)‖ + ‖G_x (u_net k)‖ + ‖G_nu (u_net k)‖ + ‖G_xnu (u_net k)‖ ≤
          ∑ a : Fin A, (‖G (u_net a)‖ + ‖G_x (u_net a)‖ + ‖G_nu (u_net a)‖ + ‖G_xnu (u_net a)‖) :=
        Finset.single_le_sum
          (f := fun a : Fin A ↦
            ‖G (u_net a)‖ + ‖G_x (u_net a)‖ + ‖G_nu (u_net a)‖ + ‖G_xnu (u_net a)‖)
          (fun _ _ ↦ add_nonneg (add_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))
            (norm_nonneg _)) (norm_nonneg _))
          (Finset.mem_univ k)
      have hn0 : 0 ≤ ‖G (u_net k)‖ := norm_nonneg _
      have hn1 : 0 ≤ ‖G_x (u_net k)‖ := norm_nonneg _
      have hn2 : 0 ≤ ‖G_nu (u_net k)‖ := norm_nonneg _
      have hn3 : 0 ≤ ‖G_xnu (u_net k)‖ := norm_nonneg _
      exact ⟨by linarith, by linarith, by linarith, by linarith⟩
    let η_t : ℝ := min 1 (ε / (8 * (A : ℝ)))
    let η_b : ℝ := ε / (8 * (A : ℝ) * (M_G + 1))
    have hA_r : (0 : ℝ) < (A : ℝ) := Nat.cast_pos.mpr hA_pos
    have hA_ge1 : (1 : ℝ) ≤ (A : ℝ) := by exact_mod_cast hA_pos
    have hη_t_pos : 0 < η_t := lt_min one_pos (div_pos hε (by positivity))
    have hη_b_pos : 0 < η_b := div_pos hε (by positivity)
    obtain ⟨N_b, W₁_b, b₁_b, W₂_b, hbr⟩ :=
      NeuralNetwork.exists_singleHiddenLayerMulti_approx_compact_of_not_polynomial
        hσ.continuous hσ_np hK_enc (fun q ↦ (hφ_cont (finProdFinEquiv.symm q).2).continuousOn)
        hη_b_pos
    obtain ⟨N_t, W₁_t, b₁_t, W₂_t, htr⟩ :=
      exists_singleHiddenLayerMulti_c11_approx_rect hab hcd hσ hσ_np
        F_val F_dx F_dnu F_dxnu
        (fun q ↦ continuousOn_extRect _)
        (fun q ↦ continuousOn_extRect _) (fun q ↦ continuousOn_extRect _)
        (fun q x hx ν hν ↦ by
          have h := hdx (u_net (finProdFinEquiv.symm q).2) (hu_net_mem _) x hx ν hν
          have he : F_dx q x ν = G_x (u_net (finProdFinEquiv.symm q).2)
              ⟨rectPt x ν, rectPt_mem_rectBox hx hν⟩ :=
            Subtype.val_injective.extend_apply
              (⇑(G_x (u_net (finProdFinEquiv.symm q).2))) 0
              ⟨rectPt x ν, rectPt_mem_rectBox hx hν⟩
          dsimp only [F_val, extRect, rectPt]
          rw [he]
          exact h)
        (fun q x hx ν hν ↦ by
          have h := hdnu (u_net (finProdFinEquiv.symm q).2) (hu_net_mem _) x hx ν hν
          have he : F_dnu q x ν = G_nu (u_net (finProdFinEquiv.symm q).2)
              ⟨rectPt x ν, rectPt_mem_rectBox hx hν⟩ :=
            Subtype.val_injective.extend_apply
              (⇑(G_nu (u_net (finProdFinEquiv.symm q).2))) 0
              ⟨rectPt x ν, rectPt_mem_rectBox hx hν⟩
          dsimp only [F_val, extRect, rectPt]
          rw [he]
          exact h)
        (fun q x hx ν hν ↦ by
          have h := hdxnu (u_net (finProdFinEquiv.symm q).2) (hu_net_mem _) x hx ν hν
          have he : F_dxnu q x ν = G_xnu (u_net (finProdFinEquiv.symm q).2)
              ⟨rectPt x ν, rectPt_mem_rectBox hx hν⟩ :=
            Subtype.val_injective.extend_apply
              (⇑(G_xnu (u_net (finProdFinEquiv.symm q).2))) 0
              ⟨rectPt x ν, rectPt_mem_rectBox hx hν⟩
          dsimp only [F_dx, extRect, rectPt]
          rw [he]
          exact h)
        hη_t_pos
    refine ⟨mStar, A, hmStar_pos, hA_pos, fun m hm p hp ↦ ?_⟩
    let sensors' := padSensorsRect m sensors x₀
    let D : DeepONet (m * d_u) 2 1 p :=
      { branch := padBranchANNRect (m := m) (p := p) W₁_b b₁_b W₂_b
        trunk := padTrunkANNRect (p := p) W₁_t b₁_t W₂_t
        branch_inDim := rfl
        trunk_inDim := rfl
        branch_outDim := rfl
        trunk_outDim := rfl }
    refine ⟨sensors', D, fun k ↦ ?_, fun u hu x hx ν hν ↦ ?_⟩
    · dsimp only [sensors', padSensorsRect]
      split_ifs with hk
      · exact hsensors_mem ⟨k.val, hk⟩
      · exact hx₀
    · let val := fun ξ η ↦ D.evalScalar σ
        (sensorEncode sensors' (Function.extend Subtype.val u 0)) (WithLp.toLp 2 ![ξ, η])
      let z : rectBox a b c d :=
        ⟨WithLp.toLp 2 ![x, ν], mem_rectBox_iff.mpr ⟨by simpa using hx, by simpa using hν⟩⟩
      let br_net : Fin A → ℝ := fun a ↦
        (NeuralNetwork.ANN.singleHiddenLayerMulti W₁_b b₁_b W₂_b).realize σ
          (sensorEncode sensors (Function.extend Subtype.val u 0))
          (finProdFinEquiv ((0 : Fin 1), a))
      let tr_net : Fin A → ℝ → ℝ → ℝ := fun a ξ η ↦
        (NeuralNetwork.ANN.singleHiddenLayerMulti W₁_t b₁_t W₂_t).realize σ
          (WithLp.toLp 2 ![ξ, η]).ofLp (finProdFinEquiv ((0 : Fin 1), a))
      have hval_eq : ∀ ξ η, val ξ η = ∑ a : Fin A, br_net a * tr_net a ξ η := fun ξ η ↦ by
        dsimp only [val, D]
        rw [DeepONet.evalScalar_eq_eval_zero, DeepONet.eval_apply]
        have hbr_j : ∀ j : Fin p,
            (padBranchANNRect (m := m) (p := p) W₁_b b₁_b W₂_b).realizeAt σ rfl rfl
              (sensorEncode sensors' (Function.extend Subtype.val u 0))
              (finProdFinEquiv ((0 : Fin 1), j)) =
            if hj : j.val < A then br_net ⟨j.val, hj⟩ else 0 := fun j ↦
          realizeAt_padBranchANNRect hm W₁_b b₁_b W₂_b σ sensors x₀
            (Function.extend Subtype.val u 0) 0 j
        have htr_j : ∀ j : Fin p,
            (padTrunkANNRect (p := p) W₁_t b₁_t W₂_t).realizeAt σ rfl rfl
              (WithLp.toLp 2 ![ξ, η]).ofLp (finProdFinEquiv ((0 : Fin 1), j)) =
            if hj : j.val < A then tr_net ⟨j.val, hj⟩ ξ η else 0 := fun j ↦
          realizeAt_padTrunkANNRect W₁_t b₁_t W₂_t σ (WithLp.toLp 2 ![ξ, η]) 0 j
        change ∑ j : Fin p,
          (padBranchANNRect (m := m) (p := p) W₁_b b₁_b W₂_b).realizeAt σ rfl rfl
            (sensorEncode sensors' (Function.extend Subtype.val u 0))
            (finProdFinEquiv ((0 : Fin 1), j)) *
          (padTrunkANNRect (p := p) W₁_t b₁_t W₂_t).realizeAt σ rfl rfl
            (WithLp.toLp 2 ![ξ, η]).ofLp (finProdFinEquiv ((0 : Fin 1), j)) = _
        simp_rw [hbr_j, htr_j]
        let e : Fin A ↪ Fin p := ⟨fun a ↦ ⟨a.val, a.isLt.trans_le hp⟩, fun a b h ↦ by
          ext; simpa using congrArg Fin.val h⟩
        let g : Fin p → ℝ := fun j ↦
          (if hj : j.val < A then br_net ⟨j.val, hj⟩ else 0) *
          (if hj : j.val < A then tr_net ⟨j.val, hj⟩ ξ η else 0)
        have hg_sub : ∀ j ∈ Finset.univ, j ∉ Finset.univ.map e → g j = 0 := fun j _ hnot ↦ by
          have hj : ¬ j.val < A := fun hlt ↦ hnot (Finset.mem_map.mpr
            ⟨⟨j.val, hlt⟩, Finset.mem_univ _, by ext; rfl⟩)
          simp [g, hj]
        change ∑ j : Fin p, g j = _
        rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.map e)) hg_sub, Finset.sum_map]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        dsimp only [g]; split_ifs with ha <;> [rfl; exact absurd a.isLt ha]
      have htr_sm : ∀ a : Fin A, ContDiff ℝ ∞ (Function.uncurry (tr_net a)) := fun a ↦ by
        have hs := (NeuralNetwork.ANN.contDiff_realize (NeuralNetwork.ANN.singleHiddenLayerMulti
          W₁_t b₁_t W₂_t) hσ (k := ∞))
        have hc := (contDiff_apply ℝ (fun _ : Fin (1 * A) ↦ ℝ)
          (finProdFinEquiv ((0 : Fin 1), a))).comp hs
        have hof : ContDiff ℝ ∞ (fun w : EuclideanSpace ℝ (Fin 2) ↦ w.ofLp) :=
          PiLp.contDiff_ofLp (p := 2)
        exact hc.comp (hof.comp contDiff_rectPt)
      have hval_dx : deriv (fun ξ ↦ val ξ ν) x =
          ∑ a : Fin A, br_net a * deriv (fun ξ ↦ tr_net a ξ ν) x := by
        simp_rw [hval_eq]
        have hd : ∀ a : Fin A, DifferentiableAt ℝ (fun ξ ↦ tr_net a ξ ν) x := fun a ↦
          differentiableAt_uncurry_fst' (htr_sm a) x ν
        have hsum := HasDerivAt.fun_sum fun a (_ : a ∈ Finset.univ) ↦
          (hd a).hasDerivAt.const_mul (br_net a)
        exact hsum.deriv
      have hval_dnu : deriv (fun η ↦ val x η) ν =
          ∑ a : Fin A, br_net a * deriv (fun η ↦ tr_net a x η) ν := by
        simp_rw [hval_eq]
        have hd : ∀ a : Fin A, DifferentiableAt ℝ (fun η ↦ tr_net a x η) ν := fun a ↦
          differentiableAt_uncurry_snd' (htr_sm a) x ν
        have hsum := HasDerivAt.fun_sum fun a (_ : a ∈ Finset.univ) ↦
          (hd a).hasDerivAt.const_mul (br_net a)
        exact hsum.deriv
      have hval_dxnu : deriv (fun η ↦ deriv (fun ξ ↦ val ξ η) x) ν =
          ∑ a : Fin A, br_net a * deriv (fun η ↦ deriv (fun ξ ↦ tr_net a ξ η) x) ν := by
        have heq : (fun η ↦ deriv (fun ξ ↦ val ξ η) x) =
            fun η ↦ ∑ a : Fin A, br_net a * deriv (fun ξ ↦ tr_net a ξ η) x := funext fun η ↦ by
          simp_rw [hval_eq]
          have hd : ∀ a : Fin A, DifferentiableAt ℝ (fun ξ ↦ tr_net a ξ η) x := fun a ↦
            differentiableAt_uncurry_fst' (htr_sm a) x η
          have hsum := HasDerivAt.fun_sum fun a (_ : a ∈ Finset.univ) ↦
            (hd a).hasDerivAt.const_mul (br_net a)
          exact hsum.deriv
        rw [heq]
        have hd : ∀ a : Fin A,
            DifferentiableAt ℝ (fun η ↦ deriv (fun ξ ↦ tr_net a ξ η) x) ν := fun a ↦
          differentiableAt_uncurry_dx_snd' (htr_sm a) x ν
        have hsum := HasDerivAt.fun_sum fun a (_ : a ∈ Finset.univ) ↦
          (hd a).hasDerivAt.const_mul (br_net a)
        exact hsum.deriv
      have hval_dnux : deriv (fun ξ ↦ deriv (fun η ↦ val ξ η) ν) x =
          ∑ a : Fin A, br_net a * deriv (fun ξ ↦ deriv (fun η ↦ tr_net a ξ η) ν) x := by
        have heq : (fun ξ ↦ deriv (fun η ↦ val ξ η) ν) =
            fun ξ ↦ ∑ a : Fin A, br_net a * deriv (fun η ↦ tr_net a ξ η) ν := funext fun ξ ↦ by
          simp_rw [hval_eq]
          have hd : ∀ a : Fin A, DifferentiableAt ℝ (fun η ↦ tr_net a ξ η) ν := fun a ↦
            differentiableAt_uncurry_snd' (htr_sm a) ξ ν
          have hsum := HasDerivAt.fun_sum fun a (_ : a ∈ Finset.univ) ↦
            (hd a).hasDerivAt.const_mul (br_net a)
          exact hsum.deriv
        rw [heq]
        have hd : ∀ a : Fin A,
            DifferentiableAt ℝ (fun ξ ↦ deriv (fun η ↦ tr_net a ξ η) ν) x := fun a ↦
          differentiableAt_uncurry_dy_fst' (htr_sm a) x ν
        have hsum := HasDerivAt.fun_sum fun a (_ : a ∈ Finset.univ) ↦
          (hd a).hasDerivAt.const_mul (br_net a)
        exact hsum.deriv
      have hbr_pt : ∀ a : Fin A, |br_net a - φ a (enc u)| < η_b := fun a ↦ by
        have h := (hbr (enc u) ⟨u, hu, rfl⟩).2 (finProdFinEquiv ((0 : Fin 1), a))
        simpa [br_net, F_br, enc, Equiv.symm_apply_apply] using h
      have hηb_eq : (A : ℝ) * (η_b * (M_G + 1)) = ε / 8 := by
        dsimp only [η_b]; have hMG1 : M_G + 1 ≠ 0 := by linarith
        field_simp [hA_r.ne', hMG1]
      have hηt_le : η_t ≤ ε / 8 := by
        refine (min_le_right _ _).trans ?_
        calc ε / (8 * (A : ℝ)) = (ε / 8) / (A : ℝ) := by field_simp [hA_r.ne']
          _ ≤ (ε / 8) / 1 := div_le_div_of_nonneg_left (by positivity) one_pos hA_ge1
          _ = ε / 8 := div_one _
      have hcomb : ∀ (Op : C(X, EuclideanSpace ℝ (Fin d_u)) → C(rectBox a b c d, ℝ))
          (hOp_mod : ∀ u₁ ∈ U, ∀ u₂ ∈ U, dist u₁ u₂ < δ → dist (Op u₁) (Op u₂) < ε / 4)
          (g_net : Fin A → ℝ) (hg_tr : ∀ a, |g_net a - Op (u_net a) z| < η_t)
          (hg_bd : ∀ a, |Op (u_net a) z| ≤ M_G),
          |(∑ a : Fin A, br_net a * g_net a) - Op u z| < ε :=
        fun Op hOp_mod g_net hg_tr hg_bd ↦
          pou_combine hφ_nonneg hφ_sum hφ_supp hu_net_mem hA_pos hη_b_pos (min_le_left _ _)
            hηb_eq hηt_le hu br_net hbr_pt (fun v ↦ Op v z)
            (fun u₁ h₁ u₂ h₂ hd ↦ by
              simpa [Real.dist_eq] using
                (ContinuousMap.dist_apply_le_dist z).trans_lt (hOp_mod u₁ h₁ u₂ h₂ hd))
            g_net hg_tr hg_bd
      have hmod0 : ∀ u₁ ∈ U, ∀ u₂ ∈ U, dist u₁ u₂ < δ → dist (G u₁) (G u₂) < ε / 4 :=
        fun u₁ h₁ u₂ h₂ hd ↦
          hG_mod u₁ h₁ u₂ h₂ (hd.trans_le ((min_le_left _ _).trans (min_le_left _ _)))
      have hmod1 : ∀ u₁ ∈ U, ∀ u₂ ∈ U, dist u₁ u₂ < δ → dist (G_x u₁) (G_x u₂) < ε / 4 :=
        fun u₁ h₁ u₂ h₂ hd ↦
          hGx_mod u₁ h₁ u₂ h₂ (hd.trans_le ((min_le_left _ _).trans (min_le_right _ _)))
      have hmod2 : ∀ u₁ ∈ U, ∀ u₂ ∈ U, dist u₁ u₂ < δ → dist (G_nu u₁) (G_nu u₂) < ε / 4 :=
        fun u₁ h₁ u₂ h₂ hd ↦
          hGnu_mod u₁ h₁ u₂ h₂ (hd.trans_le ((min_le_right _ _).trans (min_le_left _ _)))
      have hmod3 : ∀ u₁ ∈ U, ∀ u₂ ∈ U, dist u₁ u₂ < δ → dist (G_xnu u₁) (G_xnu u₂) < ε / 4 :=
        fun u₁ h₁ u₂ h₂ hd ↦
          hGxnu_mod u₁ h₁ u₂ h₂ (hd.trans_le ((min_le_right _ _).trans (min_le_right _ _)))
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · change |val x ν - G u z| < ε
        rw [hval_eq x ν]
        exact hcomb G hmod0 (fun a ↦ tr_net a x ν)
          (fun a ↦ by
            have h := (htr (finProdFinEquiv ((0 : Fin 1), a)) x hx ν hν).1
            have hfa : F_val (finProdFinEquiv ((0 : Fin 1), a)) x ν = G (u_net a) z := by
              dsimp only [F_val, extRect]
              rw [Equiv.symm_apply_apply]
              exact Subtype.val_injective.extend_apply (⇑(G (u_net a))) 0 z
            simpa only [tr_net, hfa, rectPt, z] using h)
          (fun a ↦ by
            have hbd := (hF_bd (finProdFinEquiv ((0 : Fin 1), a)) x hx ν hν).1
            have hfa : F_val (finProdFinEquiv ((0 : Fin 1), a)) x ν = G (u_net a) z := by
              dsimp only [F_val, extRect]
              rw [Equiv.symm_apply_apply]
              exact Subtype.val_injective.extend_apply (⇑(G (u_net a))) 0 z
            simpa only [hfa, z] using hbd)
      · rw [hval_dx]
        exact hcomb G_x hmod1 (fun a ↦ deriv (fun ξ ↦ tr_net a ξ ν) x)
          (fun a ↦ by
            have h := (htr (finProdFinEquiv ((0 : Fin 1), a)) x hx ν hν).2.1
            have hfa : F_dx (finProdFinEquiv ((0 : Fin 1), a)) x ν = G_x (u_net a) z := by
              dsimp only [F_dx, extRect]
              rw [Equiv.symm_apply_apply]
              exact Subtype.val_injective.extend_apply (⇑(G_x (u_net a))) 0 z
            simpa only [tr_net, hfa, rectPt, z] using h)
          (fun a ↦ by
            have hbd := (hF_bd (finProdFinEquiv ((0 : Fin 1), a)) x hx ν hν).2.1
            have hfa : F_dx (finProdFinEquiv ((0 : Fin 1), a)) x ν = G_x (u_net a) z := by
              dsimp only [F_dx, extRect]
              rw [Equiv.symm_apply_apply]
              exact Subtype.val_injective.extend_apply (⇑(G_x (u_net a))) 0 z
            simpa only [hfa, z] using hbd)
      · rw [hval_dnu]
        exact hcomb G_nu hmod2 (fun a ↦ deriv (fun η ↦ tr_net a x η) ν)
          (fun a ↦ by
            have h := (htr (finProdFinEquiv ((0 : Fin 1), a)) x hx ν hν).2.2.1
            have hfa : F_dnu (finProdFinEquiv ((0 : Fin 1), a)) x ν = G_nu (u_net a) z := by
              dsimp only [F_dnu, extRect]
              rw [Equiv.symm_apply_apply]
              exact Subtype.val_injective.extend_apply (⇑(G_nu (u_net a))) 0 z
            simpa only [tr_net, hfa, rectPt, z] using h)
          (fun a ↦ by
            have hbd := (hF_bd (finProdFinEquiv ((0 : Fin 1), a)) x hx ν hν).2.2.1
            have hfa : F_dnu (finProdFinEquiv ((0 : Fin 1), a)) x ν = G_nu (u_net a) z := by
              dsimp only [F_dnu, extRect]
              rw [Equiv.symm_apply_apply]
              exact Subtype.val_injective.extend_apply (⇑(G_nu (u_net a))) 0 z
            simpa only [hfa, z] using hbd)
      · rw [hval_dxnu]
        exact hcomb G_xnu hmod3 (fun a ↦ deriv (fun η ↦ deriv (fun ξ ↦ tr_net a ξ η) x) ν)
          (fun a ↦ by
            have h := (htr (finProdFinEquiv ((0 : Fin 1), a)) x hx ν hν).2.2.2.1
            have hfa : F_dxnu (finProdFinEquiv ((0 : Fin 1), a)) x ν = G_xnu (u_net a) z := by
              dsimp only [F_dxnu, extRect]
              rw [Equiv.symm_apply_apply]
              exact Subtype.val_injective.extend_apply (⇑(G_xnu (u_net a))) 0 z
            simpa only [tr_net, hfa, rectPt, z] using h)
          (fun a ↦ by
            have hbd := (hF_bd (finProdFinEquiv ((0 : Fin 1), a)) x hx ν hν).2.2.2
            have hfa : F_dxnu (finProdFinEquiv ((0 : Fin 1), a)) x ν = G_xnu (u_net a) z := by
              dsimp only [F_dxnu, extRect]
              rw [Equiv.symm_apply_apply]
              exact Subtype.val_injective.extend_apply (⇑(G_xnu (u_net a))) 0 z
            simpa only [hfa, z] using hbd)
      · rw [hval_dnux]
        exact hcomb G_xnu hmod3 (fun a ↦ deriv (fun ξ ↦ deriv (fun η ↦ tr_net a ξ η) ν) x)
          (fun a ↦ by
            have h := (htr (finProdFinEquiv ((0 : Fin 1), a)) x hx ν hν).2.2.2.2
            have hfa : F_dxnu (finProdFinEquiv ((0 : Fin 1), a)) x ν = G_xnu (u_net a) z := by
              dsimp only [F_dxnu, extRect]
              rw [Equiv.symm_apply_apply]
              exact Subtype.val_injective.extend_apply (⇑(G_xnu (u_net a))) 0 z
            simpa only [tr_net, hfa, rectPt, z] using h)
          (fun a ↦ by
            have hbd := (hF_bd (finProdFinEquiv ((0 : Fin 1), a)) x hx ν hν).2.2.2
            have hfa : F_dxnu (finProdFinEquiv ((0 : Fin 1), a)) x ν = G_xnu (u_net a) z := by
              dsimp only [F_dxnu, extRect]
              rw [Equiv.symm_apply_apply]
              exact Subtype.val_injective.extend_apply (⇑(G_xnu (u_net a))) 0 z
            simpa only [hfa, z] using hbd)

/-- **Rectangular $C^{0,1}$ DeepONet Universal Approximation Theorem**: for nonempty compact
$X \subseteq \mathbb{R}^{d_x}$, compact rectangle $R = [a, b] \times [c, d]$ (`a < b`, `c < d`),
compact $\mathcal{U} \subseteq C(X, \mathbb{R}^{d_u})$, operators
$\mathcal{G}, \mathcal{G}_\nu : C(X, \mathbb{R}^{d_u}) \to C(R, \mathbb{R})$ continuous on
$\mathcal{U}$ such that $\mathcal{G}_\nu(u)$ computes $\partial_\nu \mathcal{G}(u)$ along
`Icc c d`, and any smooth non-polynomial activation $\sigma : \mathbb{R} \to \mathbb{R}$, every
accuracy $\varepsilon > 0$ is achieved simultaneously for value and $\partial_\nu$ uniformly over
$\mathcal{U}$ and `[a, b] × [c, d]` by a single scalar `DeepONet (m * d_u) 2 1 p` for all
$m \ge m^*$ and $p \ge p^*$. -/
theorem exists_deepONet_c01_approx_compact {d_x d_u : ℕ} {a b c d : ℝ} (hab : a < b) (hcd : c < d)
    {X : Set (EuclideanSpace ℝ (Fin d_x))} (hX : IsCompact X) (hX_ne : X.Nonempty)
    {U : Set C(X, EuclideanSpace ℝ (Fin d_u))} (hU : IsCompact U)
    (G G_nu : C(X, EuclideanSpace ℝ (Fin d_u)) → C(rectBox a b c d, ℝ))
    (hG : ContinuousOn G U) (hGnu : ContinuousOn G_nu U)
    (hdnu : ∀ u ∈ U, ∀ (x) (hx : x ∈ Icc a b) (ν) (hν : ν ∈ Icc c d),
      HasDerivWithinAt (fun η ↦ Function.extend Subtype.val (⇑(G u)) 0 (WithLp.toLp 2 ![x, η]))
        (G_nu u ⟨WithLp.toLp 2 ![x, ν], mem_rectBox_iff.mpr ⟨by simpa using hx, by simpa using hν⟩⟩)
        (Icc c d) ν)
    {σ : ℝ → ℝ} (hσ : ContDiff ℝ ∞ σ) (hσ_np : ¬ NeuralNetwork.IsPolynomialFun σ)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ mStar pStar : ℕ, 1 ≤ mStar ∧ 1 ≤ pStar ∧
      ∀ m ≥ mStar, ∀ p ≥ pStar,
        ∃ (sensors : Fin m → EuclideanSpace ℝ (Fin d_x))
          (D : DeepONet (m * d_u) 2 1 p),
          (∀ k, sensors k ∈ X) ∧
          ∀ u ∈ U, ∀ (x) (hx : x ∈ Icc a b) (ν) (hν : ν ∈ Icc c d),
            let val := fun ξ η ↦ D.evalScalar σ
              (sensorEncode sensors (Function.extend Subtype.val u 0)) (WithLp.toLp 2 ![ξ, η])
            let z : rectBox a b c d :=
              ⟨WithLp.toLp 2 ![x, ν], mem_rectBox_iff.mpr ⟨by simpa using hx, by simpa using hν⟩⟩
            |val x ν - G u z| < ε ∧
            |deriv (fun η ↦ val x η) ν - G_nu u z| < ε := by
  classical
  have : CompactSpace X := isCompact_iff_compactSpace.mp hX
  have : CompactSpace (rectBox a b c d) := isCompact_iff_compactSpace.mp (isCompact_rectBox a b c d)
  obtain ⟨x₀, hx₀⟩ := hX_ne
  rcases U.eq_empty_or_nonempty with rfl | hU_ne
  · refine ⟨1, 1, le_rfl, le_rfl, fun m _ p _ ↦
      ⟨fun _ ↦ x₀, DeepONet.uniform (m * d_u) 1 1 2 1 1 1 p,
        fun _ ↦ hx₀, fun _ h ↦ False.elim h⟩⟩
  · obtain ⟨δ₀, hδ₀, hG_mod⟩ := Metric.uniformContinuousOn_iff.mp
      (hU.uniformContinuousOn_of_continuous hG) (ε / 4) (by linarith)
    obtain ⟨δ₂, hδ₂, hGnu_mod⟩ := Metric.uniformContinuousOn_iff.mp
      (hU.uniformContinuousOn_of_continuous hGnu) (ε / 4) (by linarith)
    let δ := min δ₀ δ₂
    have hδ : 0 < δ := lt_min hδ₀ hδ₂
    obtain ⟨mStar, A, hmStar_pos, hA_pos, sensors, u_net, φ, hsensors_mem, hu_net_mem,
        hφ_cont, hφ_nonneg, hφ_sum, hφ_supp⟩ :=
      exists_sensor_partition_approx_rect ⟨x₀, hx₀⟩ hU hU_ne hδ
    let enc : C(X, EuclideanSpace ℝ (Fin d_u)) → EuclideanSpace ℝ (Fin (mStar * d_u)) :=
      fun u ↦ WithLp.toLp 2 (sensorEncode sensors (Function.extend Subtype.val u 0))
    have henc_cont : Continuous enc := continuous_sensorEnc sensors hsensors_mem
    let K_enc := enc '' U
    have hK_enc : IsCompact K_enc := hU.image henc_cont
    let F_br : EuclideanSpace ℝ (Fin (mStar * d_u)) → (Fin (1 * A) → ℝ) :=
      fun ξ q ↦ φ (finProdFinEquiv.symm q).2 ξ
    let F_val : Fin (1 * A) → ℝ → ℝ → ℝ := fun q ↦ extRect (G (u_net (finProdFinEquiv.symm q).2))
    let F_dnu : Fin (1 * A) → ℝ → ℝ → ℝ := fun q ↦ extRect (G_nu (u_net (finProdFinEquiv.symm q).2))
    let M_G : ℝ := 1 + ∑ a : Fin A, (‖G (u_net a)‖ + ‖G_nu (u_net a)‖)
    have hMG_pos : 0 < M_G := by
      have : 0 ≤ ∑ a : Fin A, (‖G (u_net a)‖ + ‖G_nu (u_net a)‖) :=
        Finset.sum_nonneg fun _ _ ↦ by positivity
      linarith
    have hF_bd : ∀ q : Fin (1 * A), ∀ x ∈ Icc a b, ∀ ν ∈ Icc c d,
        |F_val q x ν| ≤ M_G ∧ |F_dnu q x ν| ≤ M_G := by
      intro q x hx ν hν
      let k := (finProdFinEquiv.symm q).2
      let z : rectBox a b c d := ⟨rectPt x ν, rectPt_mem_rectBox hx hν⟩
      have he0 : F_val q x ν = G (u_net k) z :=
        Subtype.val_injective.extend_apply (⇑(G (u_net k))) 0 z
      have he2 : F_dnu q x ν = G_nu (u_net k) z :=
        Subtype.val_injective.extend_apply (⇑(G_nu (u_net k))) 0 z
      have h0 : |F_val q x ν| ≤ ‖G (u_net k)‖ :=
        he0 ▸ Real.norm_eq_abs _ ▸ ContinuousMap.norm_coe_le_norm (G (u_net k)) z
      have h2 : |F_dnu q x ν| ≤ ‖G_nu (u_net k)‖ :=
        he2 ▸ Real.norm_eq_abs _ ▸ ContinuousMap.norm_coe_le_norm (G_nu (u_net k)) z
      have hs : ‖G (u_net k)‖ + ‖G_nu (u_net k)‖ ≤
          ∑ a : Fin A, (‖G (u_net a)‖ + ‖G_nu (u_net a)‖) :=
        Finset.single_le_sum (fun a _ ↦ add_nonneg (norm_nonneg (G (u_net a)))
          (norm_nonneg (G_nu (u_net a)))) (Finset.mem_univ k)
      have hn0 : 0 ≤ ‖G (u_net k)‖ := norm_nonneg _
      have hn2 : 0 ≤ ‖G_nu (u_net k)‖ := norm_nonneg _
      exact ⟨by linarith, by linarith⟩
    let η_t : ℝ := min 1 (ε / (8 * (A : ℝ)))
    let η_b : ℝ := ε / (8 * (A : ℝ) * (M_G + 1))
    have hA_r : (0 : ℝ) < (A : ℝ) := Nat.cast_pos.mpr hA_pos
    have hA_ge1 : (1 : ℝ) ≤ (A : ℝ) := by exact_mod_cast hA_pos
    have hη_t_pos : 0 < η_t := lt_min one_pos (div_pos hε (by positivity))
    have hη_b_pos : 0 < η_b := div_pos hε (by positivity)
    obtain ⟨N_b, W₁_b, b₁_b, W₂_b, hbr⟩ :=
      NeuralNetwork.exists_singleHiddenLayerMulti_approx_compact_of_not_polynomial
        hσ.continuous hσ_np hK_enc (fun q ↦ (hφ_cont (finProdFinEquiv.symm q).2).continuousOn)
        hη_b_pos
    obtain ⟨N_t, W₁_t, b₁_t, W₂_t, htr⟩ :=
      exists_singleHiddenLayerMulti_c01_approx_rect hab hcd hσ hσ_np
        F_val F_dnu
        (fun q ↦ continuousOn_extRect _) (fun q ↦ continuousOn_extRect _)
        (fun q x hx ν hν ↦ by
          have h := hdnu (u_net (finProdFinEquiv.symm q).2) (hu_net_mem _) x hx ν hν
          have he : F_dnu q x ν = G_nu (u_net (finProdFinEquiv.symm q).2)
              ⟨rectPt x ν, rectPt_mem_rectBox hx hν⟩ :=
            Subtype.val_injective.extend_apply
              (⇑(G_nu (u_net (finProdFinEquiv.symm q).2))) 0
              ⟨rectPt x ν, rectPt_mem_rectBox hx hν⟩
          dsimp only [F_val, extRect, rectPt]
          rw [he]
          exact h)
        hη_t_pos
    refine ⟨mStar, A, hmStar_pos, hA_pos, fun m hm p hp ↦ ?_⟩
    let sensors' := padSensorsRect m sensors x₀
    let D : DeepONet (m * d_u) 2 1 p :=
      { branch := padBranchANNRect (m := m) (p := p) W₁_b b₁_b W₂_b
        trunk := padTrunkANNRect (p := p) W₁_t b₁_t W₂_t
        branch_inDim := rfl
        trunk_inDim := rfl
        branch_outDim := rfl
        trunk_outDim := rfl }
    refine ⟨sensors', D, fun k ↦ ?_, fun u hu x hx ν hν ↦ ?_⟩
    · dsimp only [sensors', padSensorsRect]
      split_ifs with hk
      · exact hsensors_mem ⟨k.val, hk⟩
      · exact hx₀
    · let val := fun ξ η ↦ D.evalScalar σ
        (sensorEncode sensors' (Function.extend Subtype.val u 0)) (WithLp.toLp 2 ![ξ, η])
      let z : rectBox a b c d :=
        ⟨WithLp.toLp 2 ![x, ν], mem_rectBox_iff.mpr ⟨by simpa using hx, by simpa using hν⟩⟩
      let br_net : Fin A → ℝ := fun a ↦
        (NeuralNetwork.ANN.singleHiddenLayerMulti W₁_b b₁_b W₂_b).realize σ
          (sensorEncode sensors (Function.extend Subtype.val u 0))
          (finProdFinEquiv ((0 : Fin 1), a))
      let tr_net : Fin A → ℝ → ℝ → ℝ := fun a ξ η ↦
        (NeuralNetwork.ANN.singleHiddenLayerMulti W₁_t b₁_t W₂_t).realize σ
          (WithLp.toLp 2 ![ξ, η]).ofLp (finProdFinEquiv ((0 : Fin 1), a))
      have hval_eq : ∀ ξ η, val ξ η = ∑ a : Fin A, br_net a * tr_net a ξ η := fun ξ η ↦ by
        dsimp only [val, D]
        rw [DeepONet.evalScalar_eq_eval_zero, DeepONet.eval_apply]
        have hbr_j : ∀ j : Fin p,
            (padBranchANNRect (m := m) (p := p) W₁_b b₁_b W₂_b).realizeAt σ rfl rfl
              (sensorEncode sensors' (Function.extend Subtype.val u 0))
              (finProdFinEquiv ((0 : Fin 1), j)) =
            if hj : j.val < A then br_net ⟨j.val, hj⟩ else 0 := fun j ↦
          realizeAt_padBranchANNRect hm W₁_b b₁_b W₂_b σ sensors x₀
            (Function.extend Subtype.val u 0) 0 j
        have htr_j : ∀ j : Fin p,
            (padTrunkANNRect (p := p) W₁_t b₁_t W₂_t).realizeAt σ rfl rfl
              (WithLp.toLp 2 ![ξ, η]).ofLp (finProdFinEquiv ((0 : Fin 1), j)) =
            if hj : j.val < A then tr_net ⟨j.val, hj⟩ ξ η else 0 := fun j ↦
          realizeAt_padTrunkANNRect W₁_t b₁_t W₂_t σ (WithLp.toLp 2 ![ξ, η]) 0 j
        change ∑ j : Fin p,
          (padBranchANNRect (m := m) (p := p) W₁_b b₁_b W₂_b).realizeAt σ rfl rfl
            (sensorEncode sensors' (Function.extend Subtype.val u 0))
            (finProdFinEquiv ((0 : Fin 1), j)) *
          (padTrunkANNRect (p := p) W₁_t b₁_t W₂_t).realizeAt σ rfl rfl
            (WithLp.toLp 2 ![ξ, η]).ofLp (finProdFinEquiv ((0 : Fin 1), j)) = _
        simp_rw [hbr_j, htr_j]
        let e : Fin A ↪ Fin p := ⟨fun a ↦ ⟨a.val, a.isLt.trans_le hp⟩, fun a b h ↦ by
          ext; simpa using congrArg Fin.val h⟩
        let g : Fin p → ℝ := fun j ↦
          (if hj : j.val < A then br_net ⟨j.val, hj⟩ else 0) *
          (if hj : j.val < A then tr_net ⟨j.val, hj⟩ ξ η else 0)
        have hg_sub : ∀ j ∈ Finset.univ, j ∉ Finset.univ.map e → g j = 0 := fun j _ hnot ↦ by
          have hj : ¬ j.val < A := fun hlt ↦ hnot (Finset.mem_map.mpr
            ⟨⟨j.val, hlt⟩, Finset.mem_univ _, by ext; rfl⟩)
          simp [g, hj]
        change ∑ j : Fin p, g j = _
        rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.map e)) hg_sub, Finset.sum_map]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        dsimp only [g]; split_ifs with ha <;> [rfl; exact absurd a.isLt ha]
      have htr_sm : ∀ a : Fin A, ContDiff ℝ ∞ (Function.uncurry (tr_net a)) := fun a ↦ by
        have hs := (NeuralNetwork.ANN.contDiff_realize (NeuralNetwork.ANN.singleHiddenLayerMulti
          W₁_t b₁_t W₂_t) hσ (k := ∞))
        have hc := (contDiff_apply ℝ (fun _ : Fin (1 * A) ↦ ℝ)
          (finProdFinEquiv ((0 : Fin 1), a))).comp hs
        have hof : ContDiff ℝ ∞ (fun w : EuclideanSpace ℝ (Fin 2) ↦ w.ofLp) :=
          PiLp.contDiff_ofLp (p := 2)
        exact hc.comp (hof.comp contDiff_rectPt)
      have hval_dnu : deriv (fun η ↦ val x η) ν =
          ∑ a : Fin A, br_net a * deriv (fun η ↦ tr_net a x η) ν := by
        simp_rw [hval_eq]
        have hd : ∀ a : Fin A, DifferentiableAt ℝ (fun η ↦ tr_net a x η) ν := fun a ↦
          differentiableAt_uncurry_snd' (htr_sm a) x ν
        have hsum := HasDerivAt.fun_sum fun a (_ : a ∈ Finset.univ) ↦
          (hd a).hasDerivAt.const_mul (br_net a)
        exact hsum.deriv
      have hbr_pt : ∀ a : Fin A, |br_net a - φ a (enc u)| < η_b := fun a ↦ by
        have h := (hbr (enc u) ⟨u, hu, rfl⟩).2 (finProdFinEquiv ((0 : Fin 1), a))
        simpa [br_net, F_br, enc, Equiv.symm_apply_apply] using h
      have hηb_eq : (A : ℝ) * (η_b * (M_G + 1)) = ε / 8 := by
        dsimp only [η_b]; have hMG1 : M_G + 1 ≠ 0 := by linarith
        field_simp [hA_r.ne', hMG1]
      have hηt_le : η_t ≤ ε / 8 := by
        refine (min_le_right _ _).trans ?_
        calc ε / (8 * (A : ℝ)) = (ε / 8) / (A : ℝ) := by field_simp [hA_r.ne']
          _ ≤ (ε / 8) / 1 := div_le_div_of_nonneg_left (by positivity) one_pos hA_ge1
          _ = ε / 8 := div_one _
      have hcomb : ∀ (Op : C(X, EuclideanSpace ℝ (Fin d_u)) → C(rectBox a b c d, ℝ))
          (hOp_mod : ∀ u₁ ∈ U, ∀ u₂ ∈ U, dist u₁ u₂ < δ → dist (Op u₁) (Op u₂) < ε / 4)
          (g_net : Fin A → ℝ) (hg_tr : ∀ a, |g_net a - Op (u_net a) z| < η_t)
          (hg_bd : ∀ a, |Op (u_net a) z| ≤ M_G),
          |(∑ a : Fin A, br_net a * g_net a) - Op u z| < ε :=
        fun Op hOp_mod g_net hg_tr hg_bd ↦
          pou_combine hφ_nonneg hφ_sum hφ_supp hu_net_mem hA_pos hη_b_pos (min_le_left _ _)
            hηb_eq hηt_le hu br_net hbr_pt (fun v ↦ Op v z)
            (fun u₁ h₁ u₂ h₂ hd ↦ by
              simpa [Real.dist_eq] using
                (ContinuousMap.dist_apply_le_dist z).trans_lt (hOp_mod u₁ h₁ u₂ h₂ hd))
            g_net hg_tr hg_bd
      have hmod0 : ∀ u₁ ∈ U, ∀ u₂ ∈ U, dist u₁ u₂ < δ → dist (G u₁) (G u₂) < ε / 4 :=
        fun u₁ h₁ u₂ h₂ hd ↦ hG_mod u₁ h₁ u₂ h₂ (hd.trans_le (min_le_left _ _))
      have hmod2 : ∀ u₁ ∈ U, ∀ u₂ ∈ U, dist u₁ u₂ < δ → dist (G_nu u₁) (G_nu u₂) < ε / 4 :=
        fun u₁ h₁ u₂ h₂ hd ↦ hGnu_mod u₁ h₁ u₂ h₂ (hd.trans_le (min_le_right _ _))
      refine ⟨?_, ?_⟩
      · change |val x ν - G u z| < ε
        rw [hval_eq x ν]
        exact hcomb G hmod0 (fun a ↦ tr_net a x ν)
          (fun a ↦ by
            have h := (htr (finProdFinEquiv ((0 : Fin 1), a)) x hx ν hν).1
            have hfa : F_val (finProdFinEquiv ((0 : Fin 1), a)) x ν = G (u_net a) z := by
              dsimp only [F_val, extRect]
              rw [Equiv.symm_apply_apply]
              exact Subtype.val_injective.extend_apply (⇑(G (u_net a))) 0 z
            simpa only [tr_net, hfa, rectPt, z] using h)
          (fun a ↦ by
            have hbd := (hF_bd (finProdFinEquiv ((0 : Fin 1), a)) x hx ν hν).1
            have hfa : F_val (finProdFinEquiv ((0 : Fin 1), a)) x ν = G (u_net a) z := by
              dsimp only [F_val, extRect]
              rw [Equiv.symm_apply_apply]
              exact Subtype.val_injective.extend_apply (⇑(G (u_net a))) 0 z
            simpa only [hfa, z] using hbd)
      · rw [hval_dnu]
        exact hcomb G_nu hmod2 (fun a ↦ deriv (fun η ↦ tr_net a x η) ν)
          (fun a ↦ by
            have h := (htr (finProdFinEquiv ((0 : Fin 1), a)) x hx ν hν).2
            have hfa : F_dnu (finProdFinEquiv ((0 : Fin 1), a)) x ν = G_nu (u_net a) z := by
              dsimp only [F_dnu, extRect]
              rw [Equiv.symm_apply_apply]
              exact Subtype.val_injective.extend_apply (⇑(G_nu (u_net a))) 0 z
            simpa only [tr_net, hfa, rectPt, z] using h)
          (fun a ↦ by
            have hbd := (hF_bd (finProdFinEquiv ((0 : Fin 1), a)) x hx ν hν).2
            have hfa : F_dnu (finProdFinEquiv ((0 : Fin 1), a)) x ν = G_nu (u_net a) z := by
              dsimp only [F_dnu, extRect]
              rw [Equiv.symm_apply_apply]
              exact Subtype.val_injective.extend_apply (⇑(G_nu (u_net a))) 0 z
            simpa only [hfa, z] using hbd)

/-- **Bilinear mixed-derivative base witness**: there exists a `Real.tanh`-activated
`DeepONet 1 2 1 1` with positive branch and trunk layer dimensions whose output evaluates to
`Real.tanh (g_enc 0) * Real.tanh (x + ν + 1)`, realizing a strictly nonzero mixed derivative
`-2 * (Real.tanh 1) ^ 2 * (1 - (Real.tanh 1) ^ 2)` at `(x, ν) = (0, 0)`. -/
theorem exists_deepONet_c11_bilinear_witness :
    ∃ D : DeepONet 1 2 1 1,
      D.branch.HasPosDims ∧ D.trunk.HasPosDims ∧
      (∀ (g_enc : Fin 1 → ℝ) (x ν : ℝ),
        D.evalScalar Real.tanh g_enc (WithLp.toLp 2 ![x, ν]) =
          Real.tanh (g_enc 0) * Real.tanh (x + ν + 1)) ∧
      deriv (fun η ↦ deriv (fun ξ ↦
        D.evalScalar Real.tanh (fun _ ↦ 1) (WithLp.toLp 2 ![ξ, η])) 0) 0 ≠ 0 := by
  let W₁_b : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ ↦ 1
  let b₁_b : Fin 1 → ℝ := 0
  let W₂_b : Matrix (Fin (1 * 1)) (Fin 1) ℝ := Matrix.of fun _ _ ↦ 1
  let W₁_t : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of fun _ _ ↦ 1
  let b₁_t : Fin 1 → ℝ := fun _ ↦ 1
  let W₂_t : Matrix (Fin (1 * 1)) (Fin 1) ℝ := Matrix.of fun _ _ ↦ 1
  let D : DeepONet 1 2 1 1 :=
    { branch := NeuralNetwork.ANN.singleHiddenLayerMulti W₁_b b₁_b W₂_b
      trunk := NeuralNetwork.ANN.singleHiddenLayerMulti W₁_t b₁_t W₂_t
      branch_inDim := rfl
      trunk_inDim := rfl
      branch_outDim := rfl
      trunk_outDim := rfl }
  have heval : ∀ (g_enc : Fin 1 → ℝ) (x ν : ℝ),
      D.evalScalar Real.tanh g_enc (WithLp.toLp 2 ![x, ν]) =
        Real.tanh (g_enc 0) * Real.tanh (x + ν + 1) := by
    intro g_enc x ν
    rw [DeepONet.evalScalar_def, Fin.sum_univ_one, DeepONet.branchEval_def,
      DeepONet.trunkEval_def]
    have hb : D.branch.realizeAt Real.tanh D.branch_inDim D.branch_outDim g_enc 0 =
        Real.tanh (g_enc 0) := by
      change (NeuralNetwork.ANN.singleHiddenLayerMulti W₁_b b₁_b W₂_b).realize Real.tanh g_enc
        (0 : Fin (1 * 1)) = _
      rw [NeuralNetwork.ANN.realize_singleHiddenLayerMulti_apply, Fin.sum_univ_one]
      simp [W₁_b, b₁_b, W₂_b, Matrix.mulVec, dotProduct]
    have ht : D.trunk.realizeAt Real.tanh D.trunk_inDim D.trunk_outDim
        (WithLp.toLp 2 ![x, ν]).ofLp 0 = Real.tanh (x + ν + 1) := by
      change (NeuralNetwork.ANN.singleHiddenLayerMulti W₁_t b₁_t W₂_t).realize Real.tanh
        (WithLp.toLp 2 ![x, ν]).ofLp (0 : Fin (1 * 1)) = _
      rw [NeuralNetwork.ANN.realize_singleHiddenLayerMulti_apply, Fin.sum_univ_one]
      simp [W₁_t, b₁_t, W₂_t, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    rw [hb, ht]
  refine ⟨D, ?_, ?_, heval, ?_⟩
  · change (NeuralNetwork.ANN.singleHiddenLayerMulti W₁_b b₁_b W₂_b).HasPosDims
    rw [NeuralNetwork.ANN.hasPosDims_def, NeuralNetwork.ANN.dims_singleHiddenLayerMulti]
    intro d hd; simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl <;> norm_num at *
  · change (NeuralNetwork.ANN.singleHiddenLayerMulti W₁_t b₁_t W₂_t).HasPosDims
    rw [NeuralNetwork.ANN.hasPosDims_def, NeuralNetwork.ANN.dims_singleHiddenLayerMulti]
    intro d hd; simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl <;> norm_num at *
  · have hdx : ∀ η : ℝ, deriv (fun ξ ↦ D.evalScalar Real.tanh (fun _ ↦ 1)
        (WithLp.toLp 2 ![ξ, η])) 0 =
        Real.tanh 1 * (1 - Real.tanh (η + 1) ^ 2) := fun η ↦ by
      have hfun : (fun ξ ↦ D.evalScalar Real.tanh (fun _ ↦ 1) (WithLp.toLp 2 ![ξ, η])) =
          fun ξ ↦ Real.tanh 1 * Real.tanh (ξ + η + 1) := funext fun ξ ↦ heval _ ξ η
      rw [hfun]
      have htanh : HasDerivAt (fun ξ ↦ Real.tanh (ξ + η + 1))
          (1 - Real.tanh (0 + η + 1) ^ 2) 0 := by
        have hlin : HasDerivAt (fun ξ : ℝ ↦ ξ + η + 1) 1 0 := by
          simpa using ((hasDerivAt_id (0 : ℝ)).add_const η).add_const (1 : ℝ)
        have h := (Real.hasDerivAt_tanh (0 + η + 1)).comp 0 hlin
        rwa [mul_one, ← Real.one_sub_tanh_sq] at h
      simpa [zero_add] using (htanh.const_mul (Real.tanh 1)).deriv
    simp_rw [hdx]
    have hd_eta : HasDerivAt (fun η ↦ Real.tanh 1 * (1 - Real.tanh (η + 1) ^ 2))
        (Real.tanh 1 * (-(2 * Real.tanh 1 * (1 - Real.tanh 1 ^ 2)))) 0 := by
      have ht1 : HasDerivAt (fun η : ℝ ↦ Real.tanh (η + 1)) (1 - Real.tanh 1 ^ 2) 0 := by
        have hlin : HasDerivAt (fun η : ℝ ↦ η + 1) 1 0 := (hasDerivAt_id (0 : ℝ)).add_const 1
        have h := (Real.hasDerivAt_tanh (0 + 1)).comp 0 hlin
        rw [zero_add, mul_one, ← Real.one_sub_tanh_sq] at h
        exact h
      have hsq : HasDerivAt (fun η : ℝ ↦ Real.tanh (η + 1) ^ 2)
          (2 * Real.tanh 1 * (1 - Real.tanh 1 ^ 2)) 0 := by
        simp_rw [sq]
        exact (ht1.mul ht1).congr_deriv (by rw [zero_add]; ring)
      exact ((hasDerivAt_const (0 : ℝ) (1 : ℝ)).sub hsq).const_mul (Real.tanh 1) |>.congr_deriv
        (by ring)
    rw [hd_eta.deriv]
    have ht1_pos : 0 < Real.tanh 1 := by
      rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq]
      exact div_pos (div_pos (sub_pos.mpr (Real.exp_lt_exp.mpr (by norm_num))) two_pos)
        (Real.cosh_pos 1)
    have ht1_lt : Real.tanh 1 < 1 := by
      rw [Real.tanh_eq_sinh_div_cosh, div_lt_one (Real.cosh_pos 1)]
      exact Real.sinh_lt_cosh 1
    have hsech : 0 < 1 - Real.tanh 1 ^ 2 := by nlinarith
    intro hzero
    nlinarith [mul_pos ht1_pos hsech]

/-- **Affine-activation mixed-derivative impossibility witness**: no scalar `DeepONet` with an
affine activation `σ(z) = a * z + b` and single-hidden-layer trunk approximates `(x, ν) ↦ x * ν`
simultaneously with its mixed derivative `∂_ν ∂_x` within `1/2` on `[0, 1] × [0, 1]`, because any
single-hidden-layer affine trunk has mixed derivative identically zero everywhere. -/
theorem not_exists_deepONet_c11_affine_approx (m p : ℕ) (a b : ℝ) (σ : ℝ → ℝ)
    (hσ : ∀ z, σ z = a * z + b)
    {N : ℕ} (W₁ : Matrix (Fin N) (Fin 2) ℝ) (b₁ : Fin N → ℝ) (W₂ : Matrix (Fin (1 * p)) (Fin N) ℝ)
    (D : DeepONet m 2 1 p) (htrunk : D.trunk = NeuralNetwork.ANN.singleHiddenLayerMulti W₁ b₁ W₂)
    (g_enc : Fin m → ℝ) :
    ¬ ∀ x ∈ Icc (0 : ℝ) 1, ∀ ν ∈ Icc (0 : ℝ) 1,
      |deriv (fun η ↦ deriv (fun ξ ↦
        D.evalScalar σ g_enc (WithLp.toLp 2 ![ξ, η])) x) ν - 1| < 1 / 2 := by
  intro hall
  have hzero : deriv (fun η ↦ deriv (fun ξ ↦
      D.evalScalar σ g_enc (WithLp.toLp 2 ![ξ, η])) 0) 0 = 0 := by
    have heq : (fun ξ η ↦ D.evalScalar σ g_enc (WithLp.toLp 2 ![ξ, η])) =
        fun ξ η ↦ ∑ j : Fin p,
          D.branch.realizeAt σ D.branch_inDim D.branch_outDim g_enc (finProdFinEquiv (0, j)) *
          ∑ k : Fin N, W₂ (finProdFinEquiv (0, j)) k *
            (a * (W₁ k 0 * ξ + W₁ k 1 * η + b₁ k) + b) := by
      ext ξ η
      rw [DeepONet.evalScalar_eq_eval_zero, DeepONet.eval_apply]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      congr 1
      have htr : D.trunk.realizeAt σ D.trunk_inDim D.trunk_outDim (WithLp.toLp 2 ![ξ, η]).ofLp
          (finProdFinEquiv (0, j)) =
          (NeuralNetwork.ANN.singleHiddenLayerMulti W₁ b₁ W₂).realize σ
            (WithLp.toLp 2 ![ξ, η]).ofLp (finProdFinEquiv (0, j)) := by
        cases D with | mk _ _ _ _ _ _ => simp only at htrunk; subst htrunk; rfl
      rw [DeepONet.trunkEval_def, htr, NeuralNetwork.ANN.realize_singleHiddenLayerMulti_apply]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      congr 1
      have hmv : (W₁.mulVec (WithLp.toLp 2 ![ξ, η]).ofLp) k = W₁ k 0 * ξ + W₁ k 1 * η := by
        simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      rw [hmv, hσ]
    have hdx_const : (fun η ↦ deriv (fun ξ ↦
        D.evalScalar σ g_enc (WithLp.toLp 2 ![ξ, η])) 0) =
        fun _ ↦ ∑ j : Fin p,
          D.branch.realizeAt σ D.branch_inDim D.branch_outDim g_enc (finProdFinEquiv (0, j)) *
          ∑ k : Fin N, W₂ (finProdFinEquiv (0, j)) k * (a * W₁ k 0) := by
      ext η
      have hfun : (fun ξ ↦ D.evalScalar σ g_enc (WithLp.toLp 2 ![ξ, η])) =
          fun ξ ↦ ∑ j : Fin p,
            D.branch.realizeAt σ D.branch_inDim D.branch_outDim g_enc (finProdFinEquiv (0, j)) *
            ∑ k : Fin N, W₂ (finProdFinEquiv (0, j)) k *
              (a * (W₁ k 0 * ξ + W₁ k 1 * η + b₁ k) + b) :=
        funext fun ξ ↦ congrFun (congrFun heq ξ) η
      rw [hfun]
      have hd : HasDerivAt (fun ξ ↦ ∑ j : Fin p,
          D.branch.realizeAt σ D.branch_inDim D.branch_outDim g_enc (finProdFinEquiv (0, j)) *
          ∑ k : Fin N, W₂ (finProdFinEquiv (0, j)) k *
            (a * (W₁ k 0 * ξ + W₁ k 1 * η + b₁ k) + b))
          (∑ j : Fin p,
            D.branch.realizeAt σ D.branch_inDim D.branch_outDim g_enc (finProdFinEquiv (0, j)) *
            ∑ k : Fin N, W₂ (finProdFinEquiv (0, j)) k * (a * W₁ k 0)) 0 := by
        refine HasDerivAt.fun_sum fun j _ ↦ HasDerivAt.const_mul _ (HasDerivAt.fun_sum fun k _ ↦ ?_)
        refine HasDerivAt.const_mul _ ?_
        have hlin : HasDerivAt (fun ξ : ℝ ↦ W₁ k 0 * ξ + W₁ k 1 * η + b₁ k) (W₁ k 0) 0 := by
          simpa using
            (((hasDerivAt_id (0 : ℝ)).const_mul (W₁ k 0)).add_const (W₁ k 1 * η)).add_const (b₁ k)
        simpa using (hlin.const_mul a).add_const b
      exact hd.deriv
    rw [hdx_const, deriv_const]
  have hlt := hall 0 (left_mem_Icc.mpr zero_le_one) 0 (left_mem_Icc.mpr zero_le_one)
  rw [hzero, zero_sub, abs_neg, abs_one] at hlt
  linarith

end PublicTheorems

end DeepOperator
