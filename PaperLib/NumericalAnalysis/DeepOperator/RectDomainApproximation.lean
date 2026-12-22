module

public import PaperLib.NumericalAnalysis.DeepOperator.UniversalApproximation
public import Mathlib.Topology.ContinuousMap.Compact

import Mathlib.Topology.Algebra.Polynomial

/-!
# Rectangular Domain DeepONet Approximation and Sharpness Witnesses

This module provides rectangular domain helpers and `ContinuousOn` DeepONet approximation
wrappers on top of `PaperLib.NumericalAnalysis.DeepOperator.UniversalApproximation` under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Hyperbolic tangent non-polynomiality (`DeepOperator.not_isPolynomialFun_tanh`)** and
   compact rectangles (`DeepOperator.rectBox`): `Real.tanh` is bounded and non-constant, hence not
   an algebraic polynomial.
2. **`ContinuousOn` DeepONet Universal Approximation**:
   (`DeepOperator.exists_deepONet_approx_compactOn`) for nonempty compact
   $X \subseteq \mathbb{R}^{d_x}$, compact $Y \subseteq \mathbb{R}^{d_y}$,
   compact $\mathcal{U} \subseteq C(X, \mathbb{R}^{d_u})$, operator
   $\mathcal{G} : C(X, \mathbb{R}^{d_u}) \to C(Y, \mathbb{R}^{d_v})$ continuous on $\mathcal{U}$,
   and continuous non-polynomial activation $\sigma : \mathbb{R} \to \mathbb{R}$, any accuracy
   $\varepsilon > 0$ is uniformly achieved for all $m \ge m^* \ge 1$ sensors and all
   $p \ge p^* \ge 1$ latent channels by a `DeepONet (m * d_u) d_y d_v p`.
3. **Base-case and sharpness witnesses**: exact constant-operator realization with positive
   branch/trunk dimensions (`DeepOperator.exists_deepONet_const_approx`) and failure of
   polynomial-activation DeepONets on monomial operators
   (`DeepOperator.not_exists_deepONet_polynomial_approx`).

## Main declarations

- `DeepOperator.not_isPolynomialFun_tanh`
- `DeepOperator.rectBox`, `DeepOperator.rectBox_def`, `DeepOperator.mem_rectBox_iff`,
  `DeepOperator.isCompact_rectBox`, `DeepOperator.nonempty_rectBox`
- `DeepOperator.exists_deepONet_approx_compactOn`
- `DeepOperator.exists_deepONet_const_approx`
- `DeepOperator.not_exists_deepONet_polynomial_approx`

## References

* Maxence Lamarque, Luke Bhan, Rafael Vazquez, Miroslav Krstic, *Gain Scheduling with a Neural
  Operator for a Transport PDE with Nonlinear Recirculation*, arXiv:2401.02511 (2024) (source
  licensed under CC BY 4.0).
-/

public section

open Filter Metric Set Topology

namespace DeepOperator

/-! ### 1. Hyperbolic Tangent Non-Polynomiality and Rectangular Boxes -/

section Basics

/-- The hyperbolic tangent `Real.tanh` is not an algebraic polynomial function, as it is bounded
in absolute value by `1` while taking distinct values at `0` and `1`. -/
theorem not_isPolynomialFun_tanh : ¬ NeuralNetwork.IsPolynomialFun Real.tanh := by
  rintro ⟨p, hp⟩
  have h0 : Real.tanh 0 = 0 := Real.tanh_zero
  have h1 : 0 < Real.tanh 1 := by
    rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq]
    exact div_pos (div_pos (sub_pos.mpr (Real.exp_lt_exp.mpr (by norm_num))) two_pos)
      (Real.cosh_pos 1)
  have h01 : Real.tanh 0 ≠ Real.tanh 1 := by rw [h0]; exact h1.ne
  have hdeg : p.natDegree ≠ 0 := by
    intro hzero
    rw [Polynomial.natDegree_eq_zero] at hzero
    obtain ⟨c, rfl⟩ := hzero
    have e0 := hp 0
    have e1 := hp 1
    simp only [Polynomial.eval_C] at e0 e1
    exact h01 (e0.symm.trans e1)
  have hdeg_pos : 0 < p.degree :=
    Polynomial.natDegree_pos_iff_degree_pos.mp (Nat.pos_of_ne_zero hdeg)
  obtain ⟨x, hx⟩ := ((p.tendsto_norm_atTop hdeg_pos tendsto_norm_atTop_atTop).eventually
    (Filter.eventually_gt_atTop (1 : ℝ))).exists
  have hbd : |Real.tanh x| ≤ 1 := by
    rw [Real.tanh_eq_sinh_div_cosh, abs_div, abs_of_pos (Real.cosh_pos x)]
    have hlt : |Real.sinh x| < Real.cosh x := abs_lt.mpr
      ⟨by linarith [Real.sinh_lt_cosh (-x), Real.sinh_neg x, Real.cosh_neg x], Real.sinh_lt_cosh x⟩
    exact (div_le_one (Real.cosh_pos x)).mpr hlt.le
  rw [Real.norm_eq_abs, hp x] at hx
  linarith

/-- Closed two-dimensional rectangle `[a, b] × [c, d]` inside `EuclideanSpace ℝ (Fin 2)`. -/
@[expose] def rectBox (a b c d : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {z | z 0 ∈ Icc a b ∧ z 1 ∈ Icc c d}

lemma rectBox_def (a b c d : ℝ) :
    rectBox a b c d = {z | z 0 ∈ Icc a b ∧ z 1 ∈ Icc c d} := rfl

@[simp, grind =]
theorem mem_rectBox_iff {a b c d : ℝ} {z : EuclideanSpace ℝ (Fin 2)} :
    z ∈ rectBox a b c d ↔ z 0 ∈ Icc a b ∧ z 1 ∈ Icc c d := Iff.rfl

/-- Every closed two-dimensional rectangle `rectBox a b c d` is compact. -/
theorem isCompact_rectBox (a b c d : ℝ) : IsCompact (rectBox a b c d) := by
  let S : Set (Fin 2 → ℝ) := {v | v 0 ∈ Icc a b ∧ v 1 ∈ Icc c d}
  have hS_eq : S = Set.pi Set.univ (fun i : Fin 2 ↦ if i = 0 then Icc a b else Icc c d) := by
    ext v
    simp [S, Fin.forall_fin_two]
  have hS_comp : IsCompact S := by
    rw [hS_eq]
    exact isCompact_univ_pi fun i ↦ by fin_cases i <;> exact isCompact_Icc
  have hrect_eq : rectBox a b c d = (WithLp.toLp 2) '' S := by
    ext z
    constructor
    · intro hz
      refine ⟨z.ofLp, ⟨hz.1, hz.2⟩, rfl⟩
    · rintro ⟨v, hv, rfl⟩
      exact hv
  rw [hrect_eq]
  exact hS_comp.image (PiLp.continuous_toLp 2 _)

/-- Whenever `a ≤ b` and `c ≤ d`, `rectBox a b c d` is nonempty. -/
theorem nonempty_rectBox {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d) :
    (rectBox a b c d).Nonempty :=
  ⟨WithLp.toLp 2 ![a, c], ⟨left_mem_Icc.mpr hab, left_mem_Icc.mpr hcd⟩⟩

end Basics

/-! ### 2. `ContinuousOn` DeepONet Universal Approximation Wrapper -/

section ContinuousOnUAT

/-- **DeepONet $C^0$ Universal Approximation (`ContinuousOn` form)**: given nonempty compact
$X \subseteq \mathbb{R}^{d_x}$, compact $Y \subseteq \mathbb{R}^{d_y}$, compact
$\mathcal{U} \subseteq C(X, \mathbb{R}^{d_u})$, operator
$\mathcal{G} : C(X, \mathbb{R}^{d_u}) \to C(Y, \mathbb{R}^{d_v})$ continuous on $\mathcal{U}$,
continuous non-polynomial activation $\sigma : \mathbb{R} \to \mathbb{R}$, and $\varepsilon > 0$,
there exist thresholds $m^*, p^* \ge 1$ such that for every $m \ge m^*$ and $p \ge p^*$, there
exist sensors $x_0, \dots, x_{m-1} \in X$ and a `DeepONet (m * d_u) d_y d_v p` uniformly
approximating $\mathcal{G}$ within $\varepsilon$ on $\mathcal{U} \times Y$. -/
theorem exists_deepONet_approx_compactOn {d_x d_y d_u d_v : ℕ}
    {X : Set (EuclideanSpace ℝ (Fin d_x))} (hX : IsCompact X) (hX_ne : X.Nonempty)
    {Y : Set (EuclideanSpace ℝ (Fin d_y))} (hY : IsCompact Y)
    {U : Set C(X, EuclideanSpace ℝ (Fin d_u))} (hU : IsCompact U)
    {G : C(X, EuclideanSpace ℝ (Fin d_u)) → C(Y, EuclideanSpace ℝ (Fin d_v))}
    (hG : ContinuousOn G U)
    {σ : ℝ → ℝ} (hσ : Continuous σ) (hσ_np : ¬ NeuralNetwork.IsPolynomialFun σ)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ mStar pStar : ℕ, 1 ≤ mStar ∧ 1 ≤ pStar ∧
      ∀ m ≥ mStar, ∀ p ≥ pStar,
        ∃ (sensors : Fin m → EuclideanSpace ℝ (Fin d_x))
          (D : DeepONet (m * d_u) d_y d_v p),
          (∀ k, sensors k ∈ X) ∧
          ∀ u ∈ U, ∀ y : Y,
            ‖D.eval σ (sensorEncode sensors (Function.extend Subtype.val u 0)) y.val -
              G u y‖ < ε := by
  classical
  let G_map : C(U, C(Y, EuclideanSpace ℝ (Fin d_v))) :=
    ⟨U.domRestrict G, continuousOn_iff_continuous_domRestrict.mp hG⟩
  obtain ⟨m₀, p₀, happrox⟩ :=
    exists_deepONet_approx_compact hX hX_ne hY hU G_map hσ hσ_np hε
  refine ⟨max 1 m₀, max 1 p₀, le_max_left 1 m₀, le_max_left 1 p₀, fun m hm p hp ↦ ?_⟩
  obtain ⟨sensors, D, hsens, _, _, hD⟩ :=
    happrox m p ((le_max_right 1 m₀).trans hm) ((le_max_right 1 p₀).trans hp)
  refine ⟨sensors, D, hsens, fun u hu y ↦ ?_⟩
  have henc : sensorEncode sensors (Function.extend Subtype.val u 0) =
      sensorEncode sensors (fun x ↦ @dite _ (x ∈ X) (Classical.propDecidable _)
        (fun hx ↦ u ⟨x, hx⟩) (fun _ ↦ 0)) := by
    rw [sensorEncode_eq_iff]
    intro k
    rw [dite_eq_left (hsens k)]
    exact Subtype.val_injective.extend_apply u 0 ⟨sensors k, hsens k⟩
  rw [henc, norm_sub_rev]
  exact hD ⟨u, hu⟩ y

end ContinuousOnUAT

/-! ### 3. Constant-Operator Base Witness and Polynomial Non-Universality -/

section Witnesses

private lemma tanh_one_pos : 0 < Real.tanh 1 := by
  rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq]
  exact div_pos (div_pos (sub_pos.mpr (Real.exp_lt_exp.mpr (by norm_num))) two_pos)
    (Real.cosh_pos 1)

/-- **Constant-operator base-case witness**: whenever input/query/output dimensions are positive
and `m ≥ 1`, `p ≥ 1`, every constant Euclidean vector `c : EuclideanSpace ℝ (Fin d_v)` is realized
identically by a `Real.tanh`-activated `DeepONet (m * d_u) d_y d_v p` whose branch and trunk
subnetworks both have strictly positive layer dimensions (`HasPosDims`). -/
theorem exists_deepONet_const_approx {d_u d_y d_v m p : ℕ}
    (hd_u : 0 < d_u) (hd_y : 0 < d_y) (hd_v : 0 < d_v) (hm : 1 ≤ m) (hp : 1 ≤ p)
    (c : EuclideanSpace ℝ (Fin d_v)) :
    ∃ D : DeepONet (m * d_u) d_y d_v p,
      D.branch.HasPosDims ∧ D.trunk.HasPosDims ∧
      ∀ (g_enc : Fin (m * d_u) → ℝ) (y : EuclideanSpace ℝ (Fin d_y)),
        D.eval Real.tanh g_enc y = c := by
  have ht_pos : 0 < Real.tanh 1 := tanh_one_pos
  have ht_ne : Real.tanh 1 ≠ 0 := ht_pos.ne'
  let W₁_b : Matrix (Fin 1) (Fin (m * d_u)) ℝ := 0
  let b₁_b : Fin 1 → ℝ := fun _ ↦ 1
  let W₂_b : Matrix (Fin (d_v * p)) (Fin 1) ℝ := Matrix.of fun q _ ↦
    if (finProdFinEquiv.symm q).2.val = 0 then
      c.ofLp (finProdFinEquiv.symm q).1 / (Real.tanh 1) ^ 2
    else 0
  let W₁_t : Matrix (Fin 1) (Fin d_y) ℝ := 0
  let b₁_t : Fin 1 → ℝ := fun _ ↦ 1
  let W₂_t : Matrix (Fin (d_v * p)) (Fin 1) ℝ := Matrix.of fun _ _ ↦ 1
  let D : DeepONet (m * d_u) d_y d_v p :=
    { branch := NeuralNetwork.ANN.singleHiddenLayerMulti W₁_b b₁_b W₂_b
      trunk := NeuralNetwork.ANN.singleHiddenLayerMulti W₁_t b₁_t W₂_t
      branch_inDim := rfl
      trunk_inDim := rfl
      branch_outDim := rfl
      trunk_outDim := rfl }
  have hbp : D.branch.HasPosDims := by
    rw [NeuralNetwork.ANN.hasPosDims_def]
    intro d hd
    change d ∈ [m * d_u, 1, d_v * p] at hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl
    · exact Nat.mul_pos hm hd_u
    · exact one_pos
    · exact Nat.mul_pos hd_v hp
  have htp : D.trunk.HasPosDims := by
    rw [NeuralNetwork.ANN.hasPosDims_def]
    intro d hd
    change d ∈ [d_y, 1, d_v * p] at hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl | rfl
    · exact hd_y
    · exact one_pos
    · exact Nat.mul_pos hd_v hp
  refine ⟨D, hbp, htp, fun g_enc y ↦ ?_⟩
  ext i
  rw [DeepONet.eval_apply]
  have hbr : ∀ j : Fin p,
      D.branchEval Real.tanh g_enc (finProdFinEquiv (i, j)) =
        if j.val = 0 then c.ofLp i / Real.tanh 1 else 0 := fun j ↦ by
    change (NeuralNetwork.ANN.singleHiddenLayerMulti W₁_b b₁_b W₂_b).realize Real.tanh g_enc
      (finProdFinEquiv (i, j)) = _
    rw [NeuralNetwork.ANN.realize_singleHiddenLayerMulti_apply, Fin.sum_univ_one]
    simp only [W₁_b, b₁_b, W₂_b, Matrix.zero_mulVec, Pi.zero_apply, zero_add, Matrix.of_apply,
      Equiv.symm_apply_apply]
    split_ifs with hj0
    · field_simp [ht_ne]
    · simp
  have htr : ∀ j : Fin p,
      D.trunkEval Real.tanh y (finProdFinEquiv (i, j)) = Real.tanh 1 := fun j ↦ by
    change (NeuralNetwork.ANN.singleHiddenLayerMulti W₁_t b₁_t W₂_t).realize Real.tanh y.ofLp
      (finProdFinEquiv (i, j)) = _
    rw [NeuralNetwork.ANN.realize_singleHiddenLayerMulti_apply, Fin.sum_univ_one]
    simp [W₁_t, b₁_t, W₂_t]
  simp_rw [hbr, htr]
  let j₀ : Fin p := ⟨0, hp⟩
  rw [Finset.sum_eq_single j₀]
  · simp only [j₀, ↓reduceIte]
    exact div_mul_cancel₀ _ ht_ne
  · intro j _ hj_ne
    have hj0 : j.val ≠ 0 := fun h0 ↦ hj_ne (Fin.ext h0)
    simp [hj0]
  · intro hmem
    exact False.elim (hmem (Finset.mem_univ j₀))

/-- **Polynomial-activation non-universality for DeepONets (sharpness witness)**: if `σ : ℝ → ℝ`
is an algebraic polynomial function (`NeuralNetwork.IsPolynomialFun σ`), then there exist a degree
`d : ℕ` and positive error margin `ε > 0` such that no scalar `DeepONet (m * 1) 1 1 p` with a
single-hidden-layer trunk network can approximate the constant-monomial operator `u ↦ (y ↦ y ^ d)`
within `ε` uniformly over `y ∈ [0, 1]`. -/
theorem not_exists_deepONet_polynomial_approx {σ : ℝ → ℝ}
    (hσ : NeuralNetwork.IsPolynomialFun σ) :
    ∃ (d : ℕ) (ε : ℝ), 0 < ε ∧
      ∀ (m p N : ℕ) (sensors : Fin m → EuclideanSpace ℝ (Fin 1))
        (branch : NeuralNetwork.ANN) (hbi : branch.inDim = m * 1)
        (hbo : branch.outDim = 1 * p)
        (W₁ : Matrix (Fin N) (Fin 1) ℝ) (b₁ : Fin N → ℝ)
        (W₂ : Matrix (Fin (1 * p)) (Fin N) ℝ)
        (u : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1)),
        ∃ y ∈ Set.Icc (0 : ℝ) 1,
          let D : DeepONet (m * 1) 1 1 p :=
            { branch := branch
              trunk := NeuralNetwork.ANN.singleHiddenLayerMulti W₁ b₁ W₂
              branch_inDim := hbi
              trunk_inDim := rfl
              branch_outDim := hbo
              trunk_outDim := rfl }
          ε ≤ |D.evalScalar σ (sensorEncode sensors u) (WithLp.toLp 2 ![y]) - y ^ d| := by
  obtain ⟨d, ε, hε, hfail⟩ :=
    NeuralNetwork.not_exists_singleHiddenLayer_isPolynomialFun_approx_Icc hσ
  refine ⟨d, ε, hε, fun m p N sensors branch hbi hbo W₁ b₁ W₂ u ↦ ?_⟩
  let D : DeepONet (m * 1) 1 1 p :=
    { branch := branch
      trunk := NeuralNetwork.ANN.singleHiddenLayerMulti W₁ b₁ W₂
      branch_inDim := hbi
      trunk_inDim := rfl
      branch_outDim := hbo
      trunk_outDim := rfl }
  let g_enc := sensorEncode sensors u
  let w₁ : Fin N → ℝ := fun r ↦ W₁ r 0
  let w₂ : Fin N → ℝ := fun r ↦ ∑ k : Fin (1 * p), D.branchEval σ g_enc k * W₂ k r
  obtain ⟨y, hy, hbd⟩ := hfail N w₁ b₁ w₂ 0
  refine ⟨y, hy, ?_⟩
  have heq : D.evalScalar σ g_enc (WithLp.toLp 2 ![y]) =
      (NeuralNetwork.ANN.singleHiddenLayer1D w₁ b₁ w₂ 0).realize σ (fun _ ↦ y) 0 := by
    rw [DeepONet.evalScalar_def, NeuralNetwork.ANN.realize_singleHiddenLayer1D]
    have htr : ∀ k : Fin (1 * p),
        D.trunkEval σ (WithLp.toLp 2 ![y]) k =
          ∑ r : Fin N, W₂ k r * σ (w₁ r * y + b₁ r) := fun k ↦ by
      change (NeuralNetwork.ANN.singleHiddenLayerMulti W₁ b₁ W₂).realize σ
        (WithLp.toLp 2 ![y]).ofLp k = _
      rw [NeuralNetwork.ANN.realize_singleHiddenLayerMulti_apply]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      have hmv : (W₁.mulVec (WithLp.toLp 2 ![y]).ofLp) r = w₁ r * y := by
        simp [Matrix.mulVec, dotProduct, w₁]
      rw [hmv]
    simp_rw [htr, Finset.mul_sum]
    rw [Finset.sum_comm]
    have hsum : (∑ r : Fin N, w₂ r * σ (w₁ r * y + b₁ r)) =
        ∑ r : Fin N, ∑ k : Fin (1 * p),
          D.branchEval σ g_enc k * (W₂ k r * σ (w₁ r * y + b₁ r)) := by
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      simp_rw [w₂, Finset.sum_mul, mul_assoc]
    linarith
  simpa [D, g_enc, heq] using hbd

end Witnesses

end DeepOperator
