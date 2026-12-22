/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumericalAnalysis.NeuralNetwork.Operations

import PaperLib.Analysis.Approximation.ShallowNetwork.PolynomialSynthesis
import PaperLib.NumericalAnalysis.Approximation.FreeKnotSpline
import Mathlib.Topology.ContinuousMap.StoneWeierstrass

/-!
# Compact Universal Approximation for Feedforward ReLU Neural Networks

This module establishes, unconditionally under standard Lean axioms, uniform universal
approximation on compact sets by depth-2 feedforward ReLU artificial neural networks
(`NeuralNetwork.ANN` with activation `NeuralNetwork.relu`):

1. **One-dimensional uniform approximation on `[a, b]`**: `NeuralNetwork.exists_ann_relu_approx_Icc`
   constructs, for every continuous function `g` on a compact interval `Set.Icc a b` (`a ≤ b`) and
   every `ε > 0`, a depth-2 ReLU `ANN` with `inDim = 1`, `outDim = 1`, and strictly positive
   layer dimensions (`HasPosDims`) approximating `g` uniformly within `ε` on `Set.Icc a b`, via
   uniform-mesh polygonal interpolation and `FreeKnotSpline`.
2. **Multivariate compact universal approximation**: combining Stone–Weierstrass polynomial density
   on compact subsets of `EuclideanSpace ℝ (Fin d)`, smooth `Real.tanh` shallow synthesis from
   `ShallowNetwork.exists_eval_tanh_iteratedFDeriv_sub_lt`, 1D depth-2 ReLU approximation of
   `Real.tanh` on a bounding interval `[-R, R]`, and equal-depth linear combination
   (`ANN.linearCombSameLength`) gives:
   - `NeuralNetwork.exists_ann_relu_approx_compact_euclid_scalar`: scalar `EuclideanSpace` UAP.
   - `NeuralNetwork.exists_ann_relu_approx_compact`: scalar coordinate-space (`Fin d → ℝ`) UAP.
   - `NeuralNetwork.exists_ann_relu_approx_compact_vec`: vector-valued (`(Fin d → ℝ) → Fin m → ℝ`)
     depth-2 ReLU UAP via `ANN.parallelizeConstInOut` and `ANN.extensionANN`.
   - `NeuralNetwork.exists_ann_relu_approx_compact_euclid`: vector-valued Euclidean-space UAP.
3. **Witnesses**:
   - `NeuralNetwork.witness_ann_relu_approx_sq`: positive approximation witness for `x ↦ (x 0) ^ 2`
     on `[0, 1]^2` within `1 / 10`.
   - `NeuralNetwork.witness_ann_relu_not_approx_step`: sharpness obstruction showing no ReLU `ANN`
     approximates the discontinuous step `x ↦ if 0 ≤ x 0 then 1 else 0` within `1 / 4` on
     `[-1, 1]`.

## Main results

* `NeuralNetwork.exists_ann_relu_approx_Icc`: 1D depth-2 ReLU uniform approximation on `[a, b]`.
* `NeuralNetwork.exists_ann_relu_approx_compact_euclid_scalar`: scalar compact UAP on
  `EuclideanSpace ℝ (Fin d)`.
* `NeuralNetwork.exists_ann_relu_approx_compact`: scalar compact UAP on `Fin d → ℝ`.
* `NeuralNetwork.exists_ann_relu_approx_compact_vec`: vector-valued compact UAP on `Fin d → ℝ`.
* `NeuralNetwork.exists_ann_relu_approx_compact_euclid`: vector-valued compact UAP on
  `EuclideanSpace ℝ (Fin d)`.
* `NeuralNetwork.witness_ann_relu_approx_sq`, `NeuralNetwork.witness_ann_relu_not_approx_step`:
  positive approximation witness and discontinuity sharpness obstruction.

## References

* L. N. Trefethen, *Approximation Theory and Approximation Practice*, SIAM, Philadelphia, PA
  (2013), Ch. 2, 6, and 7, ISBN 978-1-61197-239-9.
* [W. Rudin, *Functional Analysis*][rudin1991], 2nd ed., McGraw-Hill, New York (1991), Ch. 5
  (Stone–Weierstrass theorem), ISBN 0-07-054236-8, Zbl 0867.46001.
* K. Hornik, *Approximation capabilities of multilayer feedforward networks*, Neural Networks
  **4** (1991), no. 2, 251–257.
* M. Leshno, V. Ya. Lin, A. Pinkus, and S. Schocken, *Multilayer feedforward networks with a
  nonpolynomial activation function can approximate any function*, Neural Networks **6** (1993),
  no. 6, 861–867.
* A. Pinkus, *Approximation theory of the MLP model in neural networks*, Acta Numerica **8**
  (1999), 143–195.
* Davide Murari, Erik Jansson, Chris Budd OBE, Carola-Bibiane Schönlieb, *Learning
  piecewise-smooth dynamical systems*, arXiv:2608.19785 (2026) (source licensed under CC BY
  4.0).

## Tags

neural network, ReLU, universal approximation, Stone-Weierstrass, free-knot spline
-/

public section

namespace NeuralNetwork

open scoped InnerProductSpace

/-! ### 1. One-Dimensional Depth-2 ReLU Approximation on Compact Intervals -/

private noncomputable def depthTwoOneDimReluChain (K : ℕ) (κ w : Fin K → ℝ) (c₀ : ℝ) :
    ANNChain 1 1 :=
  let L₁ : AffineLayer 1 K := ⟨Matrix.of fun _ _ ↦ 1, fun j ↦ -κ j⟩
  let L₂ : AffineLayer K 1 := ⟨Matrix.of fun _ j ↦ w j, fun _ ↦ c₀⟩
  ANNChain.cons L₁ (ANNChain.single L₂)

private lemma realize_depthTwoOneDimReluChain (K : ℕ) (κ w : Fin K → ℝ) (c₀ x : ℝ) :
    (ANN.mk 1 1 (depthTwoOneDimReluChain K κ w c₀)).realize relu ![x] 0 =
      c₀ + ∑ j : Fin K, w j * relu (x - κ j) := by
  rw [ANN.realize_mk]
  dsimp only [depthTwoOneDimReluChain]
  rw [ANNChain.realize_cons, ANNChain.realize_single, AffineLayer.eval_apply,
    Matrix.mulVec, dotProduct]
  have hterm : ∀ j : Fin K,
      (⟨Matrix.of fun _ k ↦ w k, fun _ ↦ c₀⟩ : AffineLayer K 1).weight 0 j *
        multidimAct relu (AffineLayer.eval ⟨Matrix.of fun _ _ ↦ 1, fun i ↦ -κ i⟩ ![x]) j =
      w j * relu (x - κ j) := fun j ↦ by
    rw [multidimAct_apply, AffineLayer.eval_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_one]
    simp only [Matrix.of_apply, Matrix.cons_val_zero, one_mul, ← sub_eq_add_neg]
  rw [Finset.sum_congr rfl fun j _ ↦ hterm j, add_comm]

private lemma hasPosDims_depthTwoOneDimReluChain {K : ℕ} (hK : 0 < K) (κ w : Fin K → ℝ)
    (c₀ : ℝ) : (ANN.mk 1 1 (depthTwoOneDimReluChain K κ w c₀)).HasPosDims := by
  rw [ANN.hasPosDims_iff]
  intro k hk
  have hlen : (ANN.mk 1 1 (depthTwoOneDimReluChain K κ w c₀)).length = 2 := rfl
  rw [hlen] at hk
  match k with
  | 0 => exact Nat.one_pos
  | 1 => exact hK
  | 2 => exact Nat.one_pos
  | _ + 3 => omega

private lemma polygonalInterp_uniformKnots_approx {a b : ℝ} (hlt : a < b) {g : ℝ → ℝ}
    (hg : ContinuousOn g (Set.Icc a b)) {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ x ∈ Set.Icc a b,
      |TauCeti.polygonalInterp (FreeKnotSpline.uniformKnots a b N)
        (fun i ↦ g (FreeKnotSpline.uniformKnots a b N i)) x - g x| < ε := by
  have huc : UniformContinuousOn g (Set.Icc a b) :=
    isCompact_Icc.uniformContinuousOn_of_continuous hg
  obtain ⟨δ, hδpos, hδ⟩ := Metric.uniformContinuousOn_iff.mp huc ε hε
  obtain ⟨N, hN⟩ := exists_nat_gt ((b - a) / δ)
  let knots : Fin (N + 2) → ℝ := FreeKnotSpline.uniformKnots a b N
  have hsub := FreeKnotSpline.isStrictIntervalSubdivision_uniformKnots hlt N
  let u : Fin (N + 2) → ℝ := fun i ↦ g (knots i)
  refine ⟨N, fun x hx ↦ ?_⟩
  have hx_union : x ∈ ⋃ k : Fin (N + 1), Set.Icc (knots k.castSucc) (knots k.succ) := by
    rw [hsub.isIntervalSubdivision.iUnion_Icc_castSucc_succ (Nat.succ_pos N)]
    exact hx
  obtain ⟨k, hxk⟩ := Set.mem_iUnion.mp hx_union
  have hcell : knots k.succ - knots k.castSucc = (b - a) / (N + 1 : ℝ) := by
    dsimp only [knots]
    rw [FreeKnotSpline.uniformKnots_apply, FreeKnotSpline.uniformKnots_apply,
      Fin.val_succ, Fin.val_castSucc]
    push_cast
    ring
  have hstep_lt : knots k.succ - knots k.castSucc < δ := by
    rw [hcell, div_lt_iff₀ (by positivity : (0 : ℝ) < (N + 1 : ℝ))]
    have hlt_N : (b - a) / δ < (N : ℝ) + 1 := hN.trans (lt_add_one _)
    calc b - a = ((b - a) / δ) * δ := (div_mul_cancel₀ _ hδpos.ne').symm
      _ < ((N : ℝ) + 1) * δ := mul_lt_mul_of_pos_right hlt_N hδpos
      _ = δ * (N + 1 : ℝ) := by ring
  have h1 : |g (knots k.castSucc) - g x| < ε := by
    have hd : dist (knots k.castSucc) x < δ := by
      rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hxk.1)]
      exact (sub_le_sub_right hxk.2 _).trans_lt hstep_lt
    simpa [Real.dist_eq] using
      hδ (knots k.castSucc) (hsub.isIntervalSubdivision.mem_Icc k.castSucc) x hx hd
  have h2 : |g (knots k.succ) - g x| < ε := by
    have hd : dist (knots k.succ) x < δ := by
      rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hxk.2)]
      exact (sub_le_sub_left hxk.1 _).trans_lt hstep_lt
    simpa [Real.dist_eq] using
      hδ (knots k.succ) (hsub.isIntervalSubdivision.mem_Icc k.succ) x hx hd
  have hden : 0 < knots k.succ - knots k.castSucc :=
    sub_pos.mpr (hsub.apply_castSucc_lt_succ k)
  let t : ℝ := (knots k.succ - knots k.castSucc)⁻¹ * (x - knots k.castSucc)
  have ht0 : 0 ≤ t := mul_nonneg (inv_nonneg.mpr hden.le) (sub_nonneg.mpr hxk.1)
  have ht1 : t ≤ 1 := by
    dsimp only [t]
    rw [← div_eq_inv_mul]
    exact (div_le_one hden).mpr (sub_le_sub_right hxk.2 _)
  have hsx : TauCeti.polygonalInterp knots u x =
      u k.castSucc + t * (u k.succ - u k.castSucc) := by
    rw [TauCeti.polygonalInterp_eq_secantAffineMap hsub.strictMono u k hxk,
      TauCeti.secantAffineMap_apply]
    rfl
  have hdiff : TauCeti.polygonalInterp knots u x - g x =
      (1 - t) * (g (knots k.castSucc) - g x) + t * (g (knots k.succ) - g x) := by
    rw [hsx]
    dsimp only [u]
    ring
  let M : ℝ := max |g (knots k.castSucc) - g x| |g (knots k.succ) - g x|
  have hM : M < ε := max_lt h1 h2
  calc |TauCeti.polygonalInterp knots u x - g x|
      = |(1 - t) * (g (knots k.castSucc) - g x) + t * (g (knots k.succ) - g x)| := by
        rw [hdiff]
    _ ≤ |(1 - t) * (g (knots k.castSucc) - g x)| + |t * (g (knots k.succ) - g x)| :=
        abs_add_le _ _
    _ = (1 - t) * |g (knots k.castSucc) - g x| + t * |g (knots k.succ) - g x| := by
        rw [abs_mul, abs_mul, abs_of_nonneg (sub_nonneg.mpr ht1), abs_of_nonneg ht0]
    _ ≤ (1 - t) * M + t * M := by
        gcongr
        · exact le_max_left _ _
        · exact le_max_right _ _
    _ = M := by ring
    _ < ε := hM

/-- **One-dimensional depth-2 ReLU universal approximation on `[a, b]`**: for any `a ≤ b`,
`g : ℝ → ℝ` continuous on `Set.Icc a b`, and `ε > 0`, there exists a depth-2 `ANN` with
`inDim = 1`, `outDim = 1`, and strictly positive dimensions (`HasPosDims`) whose ReLU realization
approximates `g` uniformly within `ε` on `Set.Icc a b`. -/
theorem exists_ann_relu_approx_Icc {a b : ℝ} (hab : a ≤ b) {g : ℝ → ℝ}
    (hg : ContinuousOn g (Set.Icc a b)) {ε : ℝ} (hε : 0 < ε) :
    ∃ (Φ : ANN) (hin : Φ.inDim = 1) (hout : Φ.outDim = 1),
      Φ.length = 2 ∧ Φ.HasPosDims ∧
        ∀ x ∈ Set.Icc a b, |Φ.realizeAt relu hin hout ![x] 0 - g x| < ε := by
  rcases eq_or_lt_of_le hab with rfl | hlt
  · let Φ : ANN := ANN.mk 1 1 (depthTwoOneDimReluChain 1 (fun _ ↦ 0) (fun _ ↦ 0) (g a))
    refine ⟨Φ, rfl, rfl, rfl, hasPosDims_depthTwoOneDimReluChain Nat.one_pos _ _ _, fun x hx ↦ ?_⟩
    rw [Set.Icc_self, Set.mem_singleton_iff] at hx
    subst hx
    rw [ANN.realizeAt_rfl]
    change |((ANN.mk 1 1 (depthTwoOneDimReluChain 1 (fun _ ↦ 0) (fun _ ↦ 0) (g x))).realize
      relu ![x] 0) - g x| < ε
    rw [realize_depthTwoOneDimReluChain]
    simpa using hε
  · -- Step 1: Construct a uniform polygonal interpolant within ε of g on [a, b].
    obtain ⟨N, hs_approx⟩ := polygonalInterp_uniformKnots_approx hlt hg hε
    let knots : Fin (N + 2) → ℝ := FreeKnotSpline.uniformKnots a b N
    have hsub := FreeKnotSpline.isStrictIntervalSubdivision_uniformKnots hlt N
    let s : ℝ → ℝ := TauCeti.polygonalInterp knots fun i ↦ g (knots i)
    -- Step 2: Represent the polygonal interpolant in `FreeKnotSpline.shallowReLUNetworkSpace`.
    have hs_mem : s ∈ FreeKnotSpline.shallowReLUNetworkSpace N a b :=
      (FreeKnotSpline.mem_shallowReLUNetworkSpace_iff_exists_polygonalInterp hlt).mpr
        ⟨knots, _, hsub, Set.eqOn_refl _ _⟩
    obtain ⟨c₀, c₁, c, t, _, heq⟩ := (FreeKnotSpline.mem_shallowReLUNetworkSpace_iff).mp hs_mem
    -- Step 3: Realize the shallow ReLU representation as a depth-2 ReLU `ANN`.
    let Φ : ANN := ANN.mk 1 1 (depthTwoOneDimReluChain (N + 1) (Fin.cons a t) (Fin.cons c₁ c) c₀)
    refine ⟨Φ, rfl, rfl, rfl, hasPosDims_depthTwoOneDimReluChain (Nat.succ_pos N) _ _ _,
      fun x hx ↦ ?_⟩
    have hrelu_eq : ∀ z : ℝ, FreeKnotSpline.relu z = relu z := fun z ↦ by
      rw [FreeKnotSpline.relu_def, relu_def, max_comm]
    have hΦx : Φ.realizeAt relu rfl rfl ![x] 0 = s x := by
      rw [ANN.realizeAt_rfl]
      change (ANN.mk 1 1 (depthTwoOneDimReluChain (N + 1)
        (Fin.cons a t) (Fin.cons c₁ c) c₀)).realize relu ![x] 0 = s x
      rw [realize_depthTwoOneDimReluChain, Fin.sum_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ]
      rw [heq hx]
      simp only [hrelu_eq]
      ring
    rw [hΦx]
    exact hs_approx x hx

/-! ### 2. Stone–Weierstrass and Multivariate Depth-2 ReLU Universal Approximation -/

private lemma continuous_mvPolyEval {d : ℕ} (p : MvPolynomial (Fin d) ℝ) :
    Continuous (fun x : EuclideanSpace ℝ (Fin d) ↦ MvPolynomial.eval x.ofLp p) := by
  induction p using MvPolynomial.induction_on with
  | C a => simpa using continuous_const
  | add _ _ h1 h2 =>
    simp only [map_add]
    fun_prop
  | mul_X _ i ih =>
    simp only [map_mul, MvPolynomial.eval_X]
    have hcoord : Continuous fun x : EuclideanSpace ℝ (Fin d) ↦ x.ofLp i :=
      (continuous_apply i).comp (PiLp.continuous_ofLp 2 _)
    fun_prop

private lemma exists_mvPolynomial_approx_compact {d : ℕ}
    {K : Set (EuclideanSpace ℝ (Fin d))} (hK : IsCompact K)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : ContinuousOn f K) {ε : ℝ} (hε : 0 < ε) :
    ∃ p : MvPolynomial (Fin d) ℝ, ∀ x ∈ K, |MvPolynomial.eval x.ofLp p - f x| < ε := by
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let fK : C(K, ℝ) := ⟨fun x : K ↦ f x, continuousOn_iff_continuous_domRestrict.mp hf⟩
  let evalHom : MvPolynomial (Fin d) ℝ →ₐ[ℝ] C(K, ℝ) :=
    { toFun := fun p ↦ ⟨fun x : K ↦ MvPolynomial.eval (x : EuclideanSpace ℝ (Fin d)).ofLp p,
        (continuous_mvPolyEval p).comp continuous_subtypeVal⟩
      map_one' := by ext x; simp
      map_mul' := fun p q ↦ by ext x; simp
      map_zero' := by ext x; simp
      map_add' := fun p q ↦ by ext x; simp
      commutes' := fun r ↦ by ext x; simp }
  let A : Subalgebra ℝ C(K, ℝ) := evalHom.range
  have hsep : A.SeparatesPoints := by
    intro x y hxy
    have hne : (x : EuclideanSpace ℝ (Fin d)).ofLp ≠ (y : EuclideanSpace ℝ (Fin d)).ofLp := by
      intro heq
      apply hxy
      ext i
      exact congrFun heq i
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hne
    refine ⟨evalHom (MvPolynomial.X i),
      ⟨evalHom (MvPolynomial.X i), ⟨MvPolynomial.X i, rfl⟩, rfl⟩, ?_⟩
    simpa [evalHom] using hi
  obtain ⟨⟨g, ⟨p, rfl⟩⟩, hp⟩ :=
    ContinuousMap.exists_mem_subalgebra_near_continuousMap_of_separatesPoints A hsep fK ε hε
  refine ⟨p, fun x hx ↦ ?_⟩
  have hlt := (ContinuousMap.norm_lt_iff _ hε).mp hp ⟨x, hx⟩
  dsimp only [sub_apply, evalHom, fK] at hlt
  simp only [Real.norm_eq_abs] at hlt
  exact hlt

private noncomputable def shallowAffineLayer {d N : ℕ} (P : ShallowNetwork.Params d N)
    (i : Fin N) : AffineLayer d 1 :=
  ⟨Matrix.of fun _ j ↦ (P.dirs i).ofLp j, fun _ ↦ P.biases i⟩

private noncomputable def shallowCompNet {d N : ℕ} (φ : ANN) (hinφ : φ.inDim = 1)
    (P : ShallowNetwork.Params d N) (i : Fin N) : ANN :=
  φ.comp (ANN.single (shallowAffineLayer P i))
    (hinφ.trans (ANN.outDim_single (shallowAffineLayer P i)).symm)

private lemma length_shallowCompNet {d N : ℕ} (φ : ANN) (hinφ : φ.inDim = 1)
    (hlenφ : φ.length = 2) (P : ShallowNetwork.Params d N) (i : Fin N) :
    (shallowCompNet φ hinφ P i).length = 2 := by
  dsimp only [shallowCompNet]
  rw [ANN.length_comp, hlenφ, ANN.length_single]

private lemma inDim_shallowCompNet {d N : ℕ} (φ : ANN) (hinφ : φ.inDim = 1)
    (P : ShallowNetwork.Params d N) (i : Fin N) :
    (shallowCompNet φ hinφ P i).inDim = d := rfl

private lemma outDim_shallowCompNet {d N : ℕ} (φ : ANN) (hinφ : φ.inDim = 1)
    (houtφ : φ.outDim = 1) (P : ShallowNetwork.Params d N) (i : Fin N) :
    (shallowCompNet φ hinφ P i).outDim = 1 := houtφ

private noncomputable def shallowLiftANN {d N : ℕ} (φ : ANN) (hinφ : φ.inDim = 1)
    (hlenφ : φ.length = 2) (houtφ : φ.outDim = 1) (P : ShallowNetwork.Params d N) : ANN :=
  ANN.linearCombSameLength 2 1 d (shallowCompNet φ hinφ P)
    (length_shallowCompNet φ hinφ hlenφ P)
    (inDim_shallowCompNet φ hinφ P)
    (outDim_shallowCompNet φ hinφ houtφ P) P.weights

private lemma inDim_shallowLiftANN {d N : ℕ} (φ : ANN) (hinφ : φ.inDim = 1)
    (hlenφ : φ.length = 2) (houtφ : φ.outDim = 1) (P : ShallowNetwork.Params d N) :
    (shallowLiftANN φ hinφ hlenφ houtφ P).inDim = d := rfl

private lemma outDim_shallowLiftANN {d N : ℕ} (φ : ANN) (hinφ : φ.inDim = 1)
    (hlenφ : φ.length = 2) (houtφ : φ.outDim = 1) (P : ShallowNetwork.Params d N) :
    (shallowLiftANN φ hinφ hlenφ houtφ P).outDim = 1 := rfl

private lemma length_shallowLiftANN {d N : ℕ} (φ : ANN) (hinφ : φ.inDim = 1)
    (hlenφ : φ.length = 2) (houtφ : φ.outDim = 1) (P : ShallowNetwork.Params d N) :
    (shallowLiftANN φ hinφ hlenφ houtφ P).length = 2 :=
  ANN.length_linearCombSameLength 2 1 d (shallowCompNet φ hinφ P)
    (length_shallowCompNet φ hinφ hlenφ P)
    (inDim_shallowCompNet φ hinφ P)
    (outDim_shallowCompNet φ hinφ houtφ P) (by decide : 1 ≤ 2) P.weights

private lemma realizeEuclidScalar_shallowLiftANN {d N : ℕ} (φ : ANN) (hinφ : φ.inDim = 1)
    (hlenφ : φ.length = 2) (houtφ : φ.outDim = 1) (P : ShallowNetwork.Params d N)
    (a : ℝ → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    (shallowLiftANN φ hinφ hlenφ houtφ P).realizeEuclidScalar a
        (inDim_shallowLiftANN φ hinφ hlenφ houtφ P)
        (outDim_shallowLiftANN φ hinφ hlenφ houtφ P) x =
      ∑ i : Fin N, P.weights i *
        φ.realizeAt a hinφ houtφ ![⟪P.dirs i, x⟫_ℝ + P.biases i] 0 := by
  have hbridge : (shallowLiftANN φ hinφ hlenφ houtφ P).realizeEuclidScalar a
        (inDim_shallowLiftANN φ hinφ hlenφ houtφ P)
        (outDim_shallowLiftANN φ hinφ hlenφ houtφ P) x =
      (∑ i : Fin N, P.weights i •
        (shallowCompNet φ hinφ P i).realizeAt a (inDim_shallowCompNet φ hinφ P i)
          (outDim_shallowCompNet φ hinφ houtφ P i) x.ofLp) 0 :=
    (congrFun (ANN.realize_linearCombSameLength 2 1 d (shallowCompNet φ hinφ P)
      (length_shallowCompNet φ hinφ hlenφ P) (inDim_shallowCompNet φ hinφ P)
      (outDim_shallowCompNet φ hinφ houtφ P) P.weights a x.ofLp).symm (0 : Fin 1)).symm
  rw [hbridge, Finset.sum_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Pi.smul_apply, smul_eq_mul]
  congr 1
  let A := shallowAffineLayer P i
  have hcomp := ANN.realizeAt_comp φ (ANN.single A)
    (hinφ.trans (ANN.outDim_single A).symm) a (ANN.inDim_single A)
    (ANN.outDim_single A) hinφ houtφ x.ofLp
  have hA : (ANN.single A).realizeAt a (ANN.inDim_single A)
      (ANN.outDim_single A) x.ofLp = ![⟪P.dirs i, x⟫_ℝ + P.biases i] := by
    have h1 : (ANN.single A).realizeAt a (ANN.inDim_single A)
        (ANN.outDim_single A) x.ofLp = A.eval x.ofLp := by
      ext k
      exact (congrFun (ANN.realize_single A a x.ofLp).symm k).symm
    rw [h1]
    ext k
    fin_cases k
    rw [AffineLayer.eval_apply, Matrix.mulVec, dotProduct,
      EuclideanSpace.inner_eq_star_dotProduct]
    simp only [A, shallowAffineLayer, Matrix.of_apply, star_trivial, dotProduct]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
  exact congrFun (hcomp.trans (congrArg (φ.realizeAt a hinφ houtφ) hA)) 0

/-- **Multivariate scalar Euclidean universal approximation**: for any `d : ℕ`, compact
`K : Set (EuclideanSpace ℝ (Fin d))`, `f : EuclideanSpace ℝ (Fin d) → ℝ` continuous on `K`, and
`ε > 0`, there exists a depth-2 ReLU `ANN` with `inDim = d` and `outDim = 1` approximating `f`
uniformly within `ε` on `K`. -/
theorem exists_ann_relu_approx_compact_euclid_scalar {d : ℕ}
    {K : Set (EuclideanSpace ℝ (Fin d))} (hK : IsCompact K)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : ContinuousOn f K) {ε : ℝ} (hε : 0 < ε) :
    ∃ (Φ : ANN) (hin : Φ.inDim = d) (hout : Φ.outDim = 1),
      Φ.length = 2 ∧ ∀ x ∈ K, |Φ.realizeEuclidScalar relu hin hout x - f x| < ε := by
  -- Step 1: Approximate f by a multivariate polynomial, then by a shallow tanh ridge sum.
  obtain ⟨p, hp⟩ := exists_mvPolynomial_approx_compact hK hf (by positivity : 0 < ε / 4)
  obtain ⟨N, P, hP⟩ := ShallowNetwork.exists_eval_tanh_iteratedFDeriv_sub_lt (k := 0) hK
    (contDiff_zero.mpr (continuous_mvPolyEval p)) (by positivity : 0 < ε / 4)
  have htanh_approx : ∀ x ∈ K, |ShallowNetwork.eval Real.tanh P x - f x| < ε / 2 := fun x hx ↦ by
    have h1 := hP 0 le_rfl x hx
    rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs] at h1
    have h2 := hp x hx
    linarith [abs_sub_le (ShallowNetwork.eval Real.tanh P x) (MvPolynomial.eval x.ofLp p) (f x)]
  -- Step 2: Uniformly bound the affine ridge arguments ⟪P.dirs i, x⟫_ℝ + P.biases i on K.
  have hbd_i : ∀ i : Fin N, ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ K, |⟪P.dirs i, x⟫_ℝ + P.biases i| ≤ C := by
    intro i
    have hcont : Continuous fun y : EuclideanSpace ℝ (Fin d) ↦ ⟪P.dirs i, y⟫_ℝ + P.biases i :=
      (continuous_const.inner continuous_id).add continuous_const
    obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hcont.continuousOn
    refine ⟨max C 0, le_max_right _ _, fun x hx ↦ ?_⟩
    have hcx : |⟪P.dirs i, x⟫_ℝ + P.biases i| ≤ C := by
      simpa [Real.norm_eq_abs] using hC x hx
    exact hcx.trans (le_max_left _ _)
  choose C hC0 hC using hbd_i
  let R : ℝ := 1 + ∑ i : Fin N, C i
  have hR1 : 1 ≤ R := le_add_of_nonneg_right (Finset.sum_nonneg fun i _ ↦ hC0 i)
  have hR_mem : ∀ (i : Fin N) (x : EuclideanSpace ℝ (Fin d)),
      x ∈ K → ⟪P.dirs i, x⟫_ℝ + P.biases i ∈ Set.Icc (-R) R := fun i x hx ↦ by
    have hle : |⟪P.dirs i, x⟫_ℝ + P.biases i| ≤ R :=
      (hC i x hx).trans
        ((Finset.single_le_sum (fun j _ ↦ hC0 j) (Finset.mem_univ i)).trans (by linarith))
    exact abs_le.mp hle
  -- Step 3: Approximate Real.tanh uniformly on [-R, R] by a 1D depth-2 ReLU network φ.
  let W : ℝ := (∑ i : Fin N, |P.weights i|) + 1
  have hW_pos : 0 < W := by positivity
  have hη_pos : 0 < ε / (2 * W) := by positivity
  obtain ⟨φ, hinφ, houtφ, hlenφ, _, hφ⟩ := exists_ann_relu_approx_Icc
    (show -R ≤ R by linarith) ShallowNetwork.contDiff_tanh.continuous.continuousOn hη_pos
  -- Step 4: Lift φ along P and conclude via the triangle inequality.
  let Φ : ANN := shallowLiftANN φ hinφ hlenφ houtφ P
  refine ⟨Φ, inDim_shallowLiftANN φ hinφ hlenφ houtφ P,
    outDim_shallowLiftANN φ hinφ hlenφ houtφ P,
    length_shallowLiftANN φ hinφ hlenφ houtφ P, fun x hx ↦ ?_⟩
  have hlin := realizeEuclidScalar_shallowLiftANN φ hinφ hlenφ houtφ P relu x
  have hrelu_tanh :
      |Φ.realizeEuclidScalar relu (inDim_shallowLiftANN φ hinφ hlenφ houtφ P)
        (outDim_shallowLiftANN φ hinφ hlenφ houtφ P) x -
        ShallowNetwork.eval Real.tanh P x| < ε / 2 := by
    rw [hlin, ShallowNetwork.eval_def]
    have hsub :
        (∑ i : Fin N, P.weights i *
            φ.realizeAt relu hinφ houtφ ![⟪P.dirs i, x⟫_ℝ + P.biases i] 0) -
          (∑ i : Fin N, P.weights i *
            ShallowNetwork.ridgeAtom Real.tanh (P.dirs i) (P.biases i) x) =
          ∑ i : Fin N, P.weights i *
            (φ.realizeAt relu hinφ houtφ ![⟪P.dirs i, x⟫_ℝ + P.biases i] 0 -
              Real.tanh (⟪P.dirs i, x⟫_ℝ + P.biases i)) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [ShallowNetwork.ridgeAtom_def, mul_sub]
    rw [hsub]
    calc |∑ i : Fin N, P.weights i *
            (φ.realizeAt relu hinφ houtφ ![⟪P.dirs i, x⟫_ℝ + P.biases i] 0 -
              Real.tanh (⟪P.dirs i, x⟫_ℝ + P.biases i))|
        ≤ ∑ i : Fin N, |P.weights i *
            (φ.realizeAt relu hinφ houtφ ![⟪P.dirs i, x⟫_ℝ + P.biases i] 0 -
              Real.tanh (⟪P.dirs i, x⟫_ℝ + P.biases i))| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i : Fin N, |P.weights i| * (ε / (2 * W)) := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          rw [abs_mul]
          exact mul_le_mul_of_nonneg_left (hφ _ (hR_mem i x hx)).le (abs_nonneg _)
      _ = (∑ i : Fin N, |P.weights i|) * (ε / (2 * W)) := (Finset.sum_mul _ _ _).symm
      _ < W * (ε / (2 * W)) := mul_lt_mul_of_pos_right (lt_add_one _) hη_pos
      _ = ε / 2 := by field_simp [hW_pos.ne']
  linarith [abs_sub_le
    (Φ.realizeEuclidScalar relu (inDim_shallowLiftANN φ hinφ hlenφ houtφ P)
      (outDim_shallowLiftANN φ hinφ hlenφ houtφ P) x)
    (ShallowNetwork.eval Real.tanh P x) (f x), htanh_approx x hx]

/-- **Multivariate scalar compact universal approximation**: for any `d : ℕ`, compact
`K : Set (Fin d → ℝ)`, `f : (Fin d → ℝ) → ℝ` continuous on `K`, and `ε > 0`, there exists a
depth-2 ReLU `ANN` with `inDim = d` and `outDim = 1` approximating `f` uniformly within `ε`
on `K`. -/
theorem exists_ann_relu_approx_compact {d : ℕ}
    {K : Set (Fin d → ℝ)} (hK : IsCompact K)
    {f : (Fin d → ℝ) → ℝ} (hf : ContinuousOn f K) {ε : ℝ} (hε : 0 < ε) :
    ∃ (Φ : ANN) (hin : Φ.inDim = d) (hout : Φ.outDim = 1),
      Φ.length = 2 ∧ ∀ x ∈ K, |Φ.realizeAt relu hin hout x 0 - f x| < ε := by
  let K' : Set (EuclideanSpace ℝ (Fin d)) := WithLp.toLp 2 '' K
  have hK' : IsCompact K' := hK.image (PiLp.continuous_toLp 2 _)
  have hf' : ContinuousOn (fun y : EuclideanSpace ℝ (Fin d) ↦ f y.ofLp) K' :=
    hf.comp (PiLp.continuous_ofLp 2 _).continuousOn fun y hy ↦ by
      rcases hy with ⟨x, hx, rfl⟩
      exact hx
  obtain ⟨Φ, hin, hout, hlen, happrox⟩ :=
    exists_ann_relu_approx_compact_euclid_scalar hK' hf' hε
  refine ⟨Φ, hin, hout, hlen, fun x hx ↦ ?_⟩
  simpa [ANN.realizeEuclidScalar_apply] using happrox (WithLp.toLp 2 x) ⟨x, hx, rfl⟩

/-- **Multivariate vector-valued compact universal approximation**: for any `d m : ℕ`, compact
`K : Set (Fin d → ℝ)`, `f : (Fin d → ℝ) → (Fin m → ℝ)` continuous on `K`, and `ε > 0`, there
exists a depth-2 ReLU `ANN` with `inDim = d` and `outDim = m` approximating `f` uniformly within
`ε` on `K`. -/
theorem exists_ann_relu_approx_compact_vec {d m : ℕ}
    {K : Set (Fin d → ℝ)} (hK : IsCompact K)
    {f : (Fin d → ℝ) → (Fin m → ℝ)} (hf : ContinuousOn f K) {ε : ℝ} (hε : 0 < ε) :
    ∃ (Φ : ANN) (hin : Φ.inDim = d) (hout : Φ.outDim = m),
      Φ.length = 2 ∧ ∀ x ∈ K, ‖Φ.realizeAt relu hin hout x - f x‖ < ε := by
  have hcomp : ∀ j : Fin m, ∃ (φ : ANN) (hin : φ.inDim = d) (hout : φ.outDim = 1),
      φ.length = 2 ∧ ∀ x ∈ K, |φ.realizeAt relu hin hout x 0 - f x j| < ε := fun j ↦
    exists_ann_relu_approx_compact hK ((continuous_apply j).comp_continuousOn hf) hε
  choose Φ hin hout hlen happrox using hcomp
  let P : ANN := ANN.parallelizeConstInOut 2 d 1 Φ hlen hin hout
  have hcomp_dim : P.inDim = (ANN.extensionANN d m).outDim := by
    rw [ANN.inDim_parallelizeConstInOut, ANN.outDim_extensionANN]
  let Ψ : ANN := P.comp (ANN.extensionANN d m) hcomp_dim
  have hinΨ : Ψ.inDim = d := ANN.inDim_extensionANN d m
  have houtΨ : Ψ.outDim = m := by
    dsimp only [Ψ, P]
    rw [ANN.outDim_comp, ANN.outDim_parallelizeConstInOut, Nat.mul_one]
  have hlenΨ : Ψ.length = 2 := by
    dsimp only [Ψ, P]
    rw [ANN.length_comp, ANN.length_parallelizeConstInOut (by decide : 1 ≤ 2),
      ANN.length_extensionANN]
  refine ⟨Ψ, hinΨ, houtΨ, hlenΨ, fun x hx ↦ ?_⟩
  rw [pi_norm_lt_iff hε]
  intro j
  have hreal : Ψ.realizeAt relu hinΨ houtΨ x j = (Φ j).realizeAt relu (hin j) (hout j) x 0 := by
    have hpar := ANN.realize_parallelizeConstInOut 2 d 1 Φ hlen hin hout relu (fun _ : Fin m ↦ x)
    have hcomp_ext := ANN.realize_comp_extensionANN d m P hcomp_dim relu x
    have hidx : j.cast houtΨ.symm = finProdFinEquiv (j, (0 : Fin 1)) := by
      apply Fin.ext
      simp [finProdFinEquiv_apply_val]
    have hbridge1 : Ψ.realizeAt relu hinΨ houtΨ x j = Ψ.realize relu x (j.cast houtΨ.symm) := rfl
    have hbridge2 : castVec hcomp_dim (concatVec fun _ : Fin m ↦ x) =
        concatVec fun _ : Fin m ↦ x := rfl
    rw [hbridge1]
    change Ψ.realize relu x (j.cast houtΨ.symm) = _
    rw [show Ψ.realize relu x = P.realize relu (castVec hcomp_dim (concatVec fun _ : Fin m ↦ x))
      from hcomp_ext, hbridge2]
    change (ANN.parallelizeConstInOut 2 d 1 Φ hlen hin hout).realize relu
      (concatVec fun _ : Fin m ↦ x) (j.cast houtΨ.symm) = _
    rw [hpar]
    exact (congrArg (concatVec fun k ↦ (Φ k).realizeAt relu (hin k) (hout k) x) hidx).trans
      (concatVec_apply _ j 0)
  have hpt := happrox j x hx
  rw [← hreal] at hpt
  simpa [Real.norm_eq_abs] using hpt

private lemma norm_euclid_le_sum_abs {m : ℕ} (u : EuclideanSpace ℝ (Fin m)) :
    ‖u‖ ≤ ∑ j : Fin m, |u j| := by
  have hrepr : u = ∑ j : Fin m, u j • EuclideanSpace.single j (1 : ℝ) := by
    ext i
    simp [Finset.sum_apply, Pi.single_apply]
  calc ‖u‖ = ‖∑ j : Fin m, u j • EuclideanSpace.single j (1 : ℝ)‖ := by rw [← hrepr]
    _ ≤ ∑ j : Fin m, ‖u j • EuclideanSpace.single j (1 : ℝ)‖ := norm_sum_le _ _
    _ = ∑ j : Fin m, |u j| := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [norm_smul, PiLp.norm_single, Real.norm_eq_abs, Real.norm_eq_abs, abs_one, mul_one]

/-- **Multivariate vector-valued Euclidean universal approximation**: for any `d m : ℕ`, compact
`K : Set (EuclideanSpace ℝ (Fin d))`, continuous map
`f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m)` on `K`, and `ε > 0`, there exists a
depth-2 ReLU `ANN` with `inDim = d` and `outDim = m` approximating `f` uniformly within `ε`
on `K`. -/
theorem exists_ann_relu_approx_compact_euclid {d m : ℕ}
    {K : Set (EuclideanSpace ℝ (Fin d))} (hK : IsCompact K)
    {f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m)} (hf : ContinuousOn f K)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (Φ : ANN) (hin : Φ.inDim = d) (hout : Φ.outDim = m),
      Φ.length = 2 ∧
        ∀ x ∈ K, ‖WithLp.toLp 2 (Φ.realizeAt relu hin hout x.ofLp) - f x‖ < ε := by
  let K' : Set (Fin d → ℝ) := WithLp.ofLp '' K
  have hK' : IsCompact K' := hK.image (PiLp.continuous_ofLp 2 _)
  let f' : (Fin d → ℝ) → (Fin m → ℝ) := fun x ↦ (f (WithLp.toLp 2 x)).ofLp
  have hf' : ContinuousOn f' K' :=
    (PiLp.continuous_ofLp 2 _).continuousOn.comp
      (hf.comp (PiLp.continuous_toLp 2 _).continuousOn fun x hx ↦ by
        rcases hx with ⟨y, hy, rfl⟩
        exact hy)
      (Set.mapsTo_univ _ _)
  let η : ℝ := ε / ((m : ℝ) + 1)
  have hη : 0 < η := by positivity
  obtain ⟨Φ, hin, hout, hlen, happrox⟩ := exists_ann_relu_approx_compact_vec hK' hf' hη
  refine ⟨Φ, hin, hout, hlen, fun x hx ↦ ?_⟩
  have hcoord : ∀ j : Fin m, |Φ.realizeAt relu hin hout x.ofLp j - (f x).ofLp j| < η := fun j ↦ by
    have hnorm := happrox x.ofLp ⟨x, hx, rfl⟩
    have hlt := (pi_norm_lt_iff hη).mp hnorm j
    simpa [f', Real.norm_eq_abs] using hlt
  calc ‖WithLp.toLp 2 (Φ.realizeAt relu hin hout x.ofLp) - f x‖
      ≤ ∑ j : Fin m, |Φ.realizeAt relu hin hout x.ofLp j - (f x).ofLp j| :=
        norm_euclid_le_sum_abs (WithLp.toLp 2 (Φ.realizeAt relu hin hout x.ofLp) - f x)
    _ ≤ ∑ _j : Fin m, η := Finset.sum_le_sum fun j _ ↦ (hcoord j).le
    _ = (m : ℝ) * η := by simp
    _ < ((m : ℝ) + 1) * η := mul_lt_mul_of_pos_right (lt_add_one _) hη
    _ = ε := by dsimp only [η]; field_simp [(by positivity : (m : ℝ) + 1 ≠ 0)]

/-! ### 3. Positive and Sharpness Witnesses -/

/-- Positive witness: `x ↦ (x 0) ^ 2` on `[0, 1]^2` (`Fin 2 → ℝ`) is uniformly approximated within
`1 / 10` by a depth-2 ReLU `ANN`. -/
theorem witness_ann_relu_approx_sq :
    ∃ (Φ : ANN) (hin : Φ.inDim = 2) (hout : Φ.outDim = 1),
      Φ.length = 2 ∧
        ∀ x ∈ Set.pi Set.univ (fun _ : Fin 2 ↦ Set.Icc (0 : ℝ) 1),
          |Φ.realizeAt relu hin hout x 0 - (x 0) ^ 2| < 1 / 10 :=
  exists_ann_relu_approx_compact (isCompact_univ_pi fun _ ↦ isCompact_Icc)
    ((continuous_apply (0 : Fin 2)).pow 2).continuousOn (by norm_num)

/-- Sharpness witness: no feedforward `ANN` under `relu` can approximate the discontinuous step
function `x ↦ if 0 ≤ x 0 then 1 else 0` uniformly within `1 / 4` on `Set.Icc (-1 : ℝ) 1`. -/
theorem witness_ann_relu_not_approx_step :
    ¬ ∃ (Φ : ANN) (hin : Φ.inDim = 1) (hout : Φ.outDim = 1),
      ∀ x : Fin 1 → ℝ, x 0 ∈ Set.Icc (-1 : ℝ) 1 →
        |Φ.realizeAt relu hin hout x 0 - (if 0 ≤ x 0 then (1 : ℝ) else 0)| < 1 / 4 := by
  rintro ⟨Φ, hin, hout, h⟩
  let g : ℝ → ℝ := fun t ↦ Φ.realizeAt relu hin hout (fun _ ↦ t) 0
  have hg : Continuous g :=
    (continuous_apply (0 : Fin 1)).comp
      ((Φ.continuous_realizeAt continuous_relu hin hout).comp (continuous_pi fun _ ↦ continuous_id))
  obtain ⟨δ, hδpos, hδ⟩ := Metric.continuousAt_iff.mp hg.continuousAt (1 / 4) (by norm_num)
  let t : ℝ := -min (1 / 2) (δ / 2)
  have ht_neg : t < 0 := neg_lt_zero.mpr (lt_min (by norm_num) (half_pos hδpos))
  have ht_mem : t ∈ Set.Icc (-1 : ℝ) 1 := by
    have hle : min (1 / 2) (δ / 2) ≤ 1 := (min_le_left _ _).trans (by norm_num)
    exact ⟨by linarith, ht_neg.le.trans (by norm_num)⟩
  have ht_dist : dist t 0 < δ := by
    rw [Real.dist_eq, sub_zero, abs_neg,
      abs_of_pos (lt_min (by norm_num) (half_pos hδpos))]
    exact (min_le_right _ _).trans_lt (half_lt_self hδpos)
  have h0 := h (fun _ ↦ 0) (by norm_num)
  have ht := h (fun _ ↦ t) ht_mem
  have hcont := hδ ht_dist
  simp only [le_refl, ↓reduceIte] at h0
  simp only [not_le.mpr ht_neg, ↓reduceIte, sub_zero] at ht
  rw [Real.dist_eq] at hcont
  change |g 0 - 1| < 1 / 4 at h0
  change |g t| < 1 / 4 at ht
  change |g t - g 0| < 1 / 4 at hcont
  linarith [abs_lt.mp h0, abs_lt.mp ht, abs_lt.mp hcont]

end NeuralNetwork
