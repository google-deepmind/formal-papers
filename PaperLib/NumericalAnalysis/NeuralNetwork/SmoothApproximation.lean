module

public import PaperLib.Analysis.Approximation.ShallowNetwork.PolynomialSynthesis
public import PaperLib.Analysis.Matrix.DissipativeExponential
public import PaperLib.NumericalAnalysis.NeuralNetwork.Defs
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.SpecialFunctions.Sigmoid

import PaperLib.NumericalAnalysis.NeuralNetwork.PhysicsInformed
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.Polynomial.Basic
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.SpecialFunctions.Sigmoid

/-!
# Smooth First- and Higher-Order Universal Approximation by Feedforward Networks

Bridges Hornik's compact $C^k$ shallow ridge-network density theory
(`PaperLib.Analysis.Approximation.ShallowNetwork.PolynomialSynthesis`) to bundled feedforward
artificial neural networks (`NeuralNetwork.ANN`) on `EuclideanSpace ℝ (Fin d)`:

1. **Non-polynomiality of smooth scalar activations**: equivalence for $a \in C^\infty(\mathbb{R})$
   between non-polynomiality (`¬ ∃ p : Polynomial ℝ, ∀ t, a t = p.eval t`) and nonvanishing of
   every iterated derivative (`∀ m : ℕ, ∃ b : ℝ, iteratedDeriv m a b ≠ 0`), non-polynomiality of
   arbitrary bounded non-constant functions, and $C^\infty$ non-polynomiality of `Real.tanh`,
   `Real.sigmoid`, and `Real.softplus`.
2. **Exact depth-$2$ `ANN` realization of shallow parameters** (`ANN.ofShallowParams`): embeds any
   width-$N$ parameter tuple `ShallowNetwork.Params d N` as a depth-$2$ scalar-output network with
   dimension tuple `[d, N, 1]` whose Euclidean scalar realization equals `ShallowNetwork.eval a P`.
3. **Compact $C^k$ and Euclidean value-and-gradient $C^1$ universal approximation**: for smooth
   non-polynomial activations and bounded non-constant $C^k$ activations, with parameter-free
   specializations to `Real.tanh`, `Real.sigmoid`, and `Real.softplus`.
4. **Polynomial-activation sharpness**: arbitrary-depth networks under `id` realize only affine
   functions on `EuclideanSpace ℝ (Fin d)` and fail to approximate `y ↦ ‖y‖ ^ 2 / 2` in gradient
   within `1 / 2` on the unit ball of `ℝ¹`, while shallow depth-$2$ realizations under `t ↦ t ^ 2`
   fail to approximate `y ↦ (y.ofLp 0) ^ 3` in $C^3$.

## Main declarations

- **Non-polynomiality of scalar activations**:
  `NeuralNetwork.not_exists_polynomial_eval_iff_forall_exists_iteratedDeriv_ne_zero`,
  `NeuralNetwork.not_exists_polynomial_eval_of_bounded_nonconstant`,
  `NeuralNetwork.contDiff_softplus`, `NeuralNetwork.not_exists_polynomial_eval_tanh`,
  `NeuralNetwork.not_exists_polynomial_eval_sigmoid`,
  `NeuralNetwork.not_exists_polynomial_eval_softplus`.
- **Depth-$2$ shallow-network bridge**:
  `NeuralNetwork.ANN.ofShallowParams`, `NeuralNetwork.ANN.ofShallowParams_def`,
  `NeuralNetwork.ANN.ofShallowParams_inDim`, `NeuralNetwork.ANN.ofShallowParams_outDim`,
  `NeuralNetwork.ANN.ofShallowParams_length`, `NeuralNetwork.ANN.ofShallowParams_dims`,
  `NeuralNetwork.ANN.realize_ofShallowParams`, `NeuralNetwork.ANN.realizeAt_ofShallowParams`,
  `NeuralNetwork.ANN.realizeEuclidScalar_ofShallowParams`,
  `NeuralNetwork.ANN.realizeEuclidScalar_ofShallowParams_eq`.
- **Compact $C^k$ and $C^1$ universal approximation**:
  `NeuralNetwork.ANN.exists_realizeEuclidScalar_iteratedFDeriv_sub_lt_of_contDiffOn_not_poly`,
  `NeuralNetwork.ANN.exists_realizeEuclidScalar_iteratedFDeriv_sub_lt_of_not_polynomial`,
  `NeuralNetwork.ANN.exists_realizeEuclidScalar_iteratedFDeriv_sub_lt_of_contDiffOn`,
  `NeuralNetwork.ANN.exists_realizeEuclidScalar_iteratedFDeriv_sub_lt`,
  `NeuralNetwork.ANN.exists_realizeEuclidScalar_c1_approx_of_not_polynomial`,
  `NeuralNetwork.ANN.exists_realizeEuclidScalar_c1_approx_of_bounded_nonconstant`,
  `NeuralNetwork.ANN.exists_realizeEuclidScalar_tanh_iteratedFDeriv_sub_lt`,
  `NeuralNetwork.ANN.exists_realizeEuclidScalar_sigmoid_iteratedFDeriv_sub_lt`,
  `NeuralNetwork.ANN.exists_realizeEuclidScalar_softplus_iteratedFDeriv_sub_lt`,
  `NeuralNetwork.ANN.exists_realizeEuclidScalar_tanh_c1_approx`,
  `NeuralNetwork.ANN.exists_realizeEuclidScalar_sigmoid_c1_approx`,
  `NeuralNetwork.ANN.exists_realizeEuclidScalar_softplus_c1_approx`.
- **Sharpness counterexamples**:
  `NeuralNetwork.ANN.exists_affine_realizeEuclidScalar_id`,
  `NeuralNetwork.ANN.not_exists_realizeEuclidScalar_id_gradient_approx_half_norm_sq`,
  `NeuralNetwork.ANN.not_exists_ofShallowParams_sq_c3_approx_cube`.

## References

* Yongsheng Chen, Wei Guo, Qi Tang, Xinghui Zhong, *Reduced-order modeling of Hamiltonian
  dynamics based on symplectic neural networks*, arXiv:2508.11911 (2025) (source licensed under
  CC BY 4.0).
-/

@[expose] public section

open scoped ContDiff InnerProductSpace

namespace NeuralNetwork

/-! ### 1. Non-Polynomiality of Smooth Scalar Activations -/

section NonPolynomialActivation

/-- A smooth function `a : ℝ → ℝ` is non-polynomial if and only if every iterated derivative
`iteratedDeriv m a` is nonzero at some point of `ℝ`. -/
theorem not_exists_polynomial_eval_iff_forall_exists_iteratedDeriv_ne_zero
    {a : ℝ → ℝ} (ha : ContDiff ℝ ∞ a) :
    (¬ ∃ p : Polynomial ℝ, ∀ t : ℝ, a t = p.eval t) ↔
      ∀ m : ℕ, ∃ b : ℝ, iteratedDeriv m a b ≠ 0 := by
  refine ⟨fun hnp m ↦ ?_, fun hall ⟨p, hp⟩ ↦ ?_⟩
  · by_contra hm
    push Not at hm
    apply hnp
    cases m with
    | zero =>
      exact ⟨0, fun t ↦ by simpa only [iteratedDeriv_zero, Polynomial.eval_zero] using hm t⟩
    | succ n =>
      let P : Polynomial ℝ := ∑ i ∈ Finset.range (n + 1),
        Polynomial.C ((i.factorial : ℝ)⁻¹ * iteratedDeriv i a 0) * Polynomial.X ^ i
      refine ⟨P, fun t ↦ ?_⟩
      have hev : P.eval t = ∑ i ∈ Finset.range (n + 1),
          (i.factorial : ℝ)⁻¹ * iteratedDeriv i a 0 * t ^ i := by
        change Polynomial.evalRingHom t P = _
        simp only [P, map_sum, map_mul, map_pow, Polynomial.coe_evalRingHom,
          Polynomial.eval_C, Polynomial.eval_X]
      rw [hev]
      rcases eq_or_ne (0 : ℝ) t with rfl | ht
      · rw [Finset.sum_eq_single 0 (fun _ _ hi ↦ by simp [zero_pow hi])
          (fun h0 ↦ absurd (Finset.mem_range.mpr (Nat.succ_pos n)) h0)]
        simp [iteratedDeriv_zero]
      · have hcd (k : ℕ) : ContDiff ℝ (k : ℕ) a :=
          ha.of_le (WithTop.coe_le_coe.mpr le_top)
        obtain ⟨ξ, _, hξ⟩ :=
          taylor_mean_remainder_lagrange_iteratedDeriv ht (hcd (n + 1)).contDiffOn
        rw [hm ξ, zero_mul, zero_div, sub_eq_zero, taylor_within_apply] at hξ
        rw [hξ]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_uIcc ht)
          (hcd i).contDiffAt Set.left_mem_uIcc]
        simp [smul_eq_mul]
        ring
  · obtain ⟨b, hb⟩ := hall (p.natDegree + 1)
    apply hb
    have hfun : a = fun t : ℝ ↦ ∑ i ∈ Finset.range (p.natDegree + 1), p.coeff i * t ^ i :=
      funext fun t ↦ (hp t).trans (p.eval_eq_sum_range t)
    have hcd_term (i : ℕ) :
        ContDiffAt ℝ (p.natDegree + 1) (fun t : ℝ ↦ p.coeff i * t ^ i) b :=
      (contDiff_const.mul (contDiff_id.pow i)).contDiffAt
    rw [hfun, iteratedDeriv_fun_sum fun i _ ↦ hcd_term i]
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    rw [iteratedDeriv_const_mul_field, iteratedDeriv_pow,
      Nat.descFactorial_eq_zero_iff_lt.mpr (Finset.mem_range.mp hi)]
    simp

/-- Every bounded non-constant real function is non-polynomial. -/
theorem not_exists_polynomial_eval_of_bounded_nonconstant {a : ℝ → ℝ}
    (hbdd : ∃ M : ℝ, ∀ t : ℝ, |a t| ≤ M) (hnc : ∃ t₁ t₂ : ℝ, a t₁ ≠ a t₂) :
    ¬ ∃ p : Polynomial ℝ, ∀ t : ℝ, a t = p.eval t := by
  rintro ⟨p, hp⟩
  obtain ⟨M, hM⟩ := hbdd
  obtain ⟨t₁, t₂, hne⟩ := hnc
  have hdeg : p.degree ≤ 0 := Polynomial.isBoundedUnder_abs_atTop_iff.mp
    ⟨M, Filter.eventually_map.mpr (Filter.Eventually.of_forall fun t ↦ hp t ▸ hM t)⟩
  exact hne (by rw [hp t₁, hp t₂, Polynomial.eq_C_of_degree_le_zero hdeg]; simp)

/-- The softplus activation `Real.softplus x = Real.log (1 + Real.exp x)` is `ContDiff ℝ k`
for every regularity order `k` (including `k = ∞`). -/
theorem contDiff_softplus {k : WithTop ℕ∞} : ContDiff ℝ k Real.softplus := by
  have hfun : Real.softplus = fun x : ℝ ↦ Real.log (1 + Real.exp x) :=
    funext Real.softplus_def
  rw [hfun]
  exact (contDiff_const.add Real.contDiff_exp).log fun x ↦ by positivity

private lemma abs_sigmoid_le_one (t : ℝ) : |Real.sigmoid t| ≤ 1 :=
  abs_le.mpr ⟨by linarith [Real.sigmoid_nonneg t], Real.sigmoid_le_one t⟩

private lemma sigmoid_zero_ne_one : Real.sigmoid 0 ≠ Real.sigmoid 1 :=
  (Real.sigmoid_strictMono zero_lt_one).ne

/-- The hyperbolic tangent `Real.tanh` is not equal to any real polynomial on `ℝ`. -/
theorem not_exists_polynomial_eval_tanh :
    ¬ ∃ p : Polynomial ℝ, ∀ t : ℝ, Real.tanh t = p.eval t :=
  not_exists_polynomial_eval_of_bounded_nonconstant
    ⟨1, ShallowNetwork.abs_tanh_le_one⟩ ⟨0, 1, ShallowNetwork.tanh_nonconstant⟩

/-- The logistic sigmoid `Real.sigmoid` is not equal to any real polynomial on `ℝ`. -/
theorem not_exists_polynomial_eval_sigmoid :
    ¬ ∃ p : Polynomial ℝ, ∀ t : ℝ, Real.sigmoid t = p.eval t :=
  not_exists_polynomial_eval_of_bounded_nonconstant
    ⟨1, abs_sigmoid_le_one⟩ ⟨0, 1, sigmoid_zero_ne_one⟩

/-- The softplus activation `Real.softplus` is not equal to any real polynomial on `ℝ`. -/
theorem not_exists_polynomial_eval_softplus :
    ¬ ∃ p : Polynomial ℝ, ∀ t : ℝ, Real.softplus t = p.eval t := by
  refine (not_exists_polynomial_eval_iff_forall_exists_iteratedDeriv_ne_zero
    contDiff_softplus).mpr fun m ↦ ?_
  cases m with
  | zero => exact ⟨0, by simpa only [iteratedDeriv_zero] using (Real.softplus_pos 0).ne'⟩
  | succ n =>
    have hfun : Real.softplus = fun x : ℝ ↦ Real.log (1 + Real.exp x) :=
      funext Real.softplus_def
    rw [hfun, Real.iteratedDeriv_succ_log_one_add_exp]
    exact (not_exists_polynomial_eval_iff_forall_exists_iteratedDeriv_ne_zero
      (contDiff_sigmoid.of_le le_top)).mp not_exists_polynomial_eval_sigmoid n

end NonPolynomialActivation

/-! ### 2. Depth-2 Feedforward Realization of Shallow Ridge Networks -/

namespace ANN

/-- Depth-`2` scalar-output feedforward neural network realizing a width-`N` shallow ridge
parameter tuple `P : ShallowNetwork.Params d N` on `ℝ^d` with zero output bias. -/
def ofShallowParams {d N : ℕ} (P : ShallowNetwork.Params d N) : ANN :=
  ⟨d, 1, ANNChain.cons ⟨Matrix.of fun i j ↦ (P.dirs i).ofLp j, P.biases⟩
    (ANNChain.single ⟨Matrix.of fun _ i ↦ P.weights i, 0⟩)⟩

/-- Definitional expansion of `NeuralNetwork.ANN.ofShallowParams`. -/
lemma ofShallowParams_def {d N : ℕ} (P : ShallowNetwork.Params d N) :
    ofShallowParams P =
      ⟨d, 1, ANNChain.cons ⟨Matrix.of fun i j ↦ (P.dirs i).ofLp j, P.biases⟩
        (ANNChain.single ⟨Matrix.of fun _ i ↦ P.weights i, 0⟩)⟩ := rfl

@[simp, grind =]
lemma ofShallowParams_inDim {d N : ℕ} (P : ShallowNetwork.Params d N) :
    (ofShallowParams P).inDim = d := rfl

@[simp, grind =]
lemma ofShallowParams_outDim {d N : ℕ} (P : ShallowNetwork.Params d N) :
    (ofShallowParams P).outDim = 1 := rfl

@[simp, grind =]
lemma ofShallowParams_length {d N : ℕ} (P : ShallowNetwork.Params d N) :
    (ofShallowParams P).length = 2 := rfl

@[simp, grind =]
lemma ofShallowParams_dims {d N : ℕ} (P : ShallowNetwork.Params d N) :
    (ofShallowParams P).dims = [d, N, 1] := rfl

/-- Coordinate realization of `ofShallowParams P` at `x : Fin d → ℝ` agrees with
`ShallowNetwork.eval a P (WithLp.toLp 2 x)`. -/
@[simp, grind =]
theorem realize_ofShallowParams {d N : ℕ} (P : ShallowNetwork.Params d N)
    (a : ℝ → ℝ) (x : Fin d → ℝ) (k : Fin 1) :
    (ofShallowParams P).realize a x k = ShallowNetwork.eval a P (WithLp.toLp 2 x) := by
  have hk : k = 0 := Subsingleton.elim _ _
  rw [hk]
  change (ANN.mk d 1 (ANNChain.cons ⟨Matrix.of fun i j ↦ (P.dirs i).ofLp j, P.biases⟩
    (ANNChain.single ⟨Matrix.of fun _ i ↦ P.weights i, 0⟩))).realize a x 0 = _
  rw [realize_mk, ANNChain.realize_cons, ANNChain.realize_single,
    AffineLayer.eval_apply, ShallowNetwork.eval_def]
  simp only [Pi.zero_apply, add_zero, Matrix.mulVec, dotProduct, Matrix.of_apply,
    multidimAct_apply, AffineLayer.eval_apply, ShallowNetwork.ridgeAtom_def,
    EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
  exact Finset.sum_congr rfl fun i _ ↦ by
    congr 3
    exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _

/-- Dimension-transported coordinate realization of `ofShallowParams P` at `x : Fin d → ℝ`
(untagged `@[simp]` since `realizeAt_apply` and `realize_ofShallowParams` already `simp`-reduce
the left-hand side). -/
@[grind =]
theorem realizeAt_ofShallowParams {d N : ℕ} (P : ShallowNetwork.Params d N)
    (a : ℝ → ℝ) (hin : (ofShallowParams P).inDim = d) (hout : (ofShallowParams P).outDim = 1)
    (x : Fin d → ℝ) (k : Fin 1) :
    (ofShallowParams P).realizeAt a hin hout x k = ShallowNetwork.eval a P (WithLp.toLp 2 x) := by
  simp

/-- Pointwise Euclidean scalar realization of `ofShallowParams P` equals
`ShallowNetwork.eval a P` (untagged `@[simp]` to preserve `simpNF` with
`realizeEuclidScalar_apply`, which together with `realize_ofShallowParams` already `simp`-reduces
the left-hand side). -/
@[grind =]
theorem realizeEuclidScalar_ofShallowParams {d N : ℕ} (P : ShallowNetwork.Params d N)
    (a : ℝ → ℝ) (hin : (ofShallowParams P).inDim = d) (hout : (ofShallowParams P).outDim = 1)
    (x : EuclideanSpace ℝ (Fin d)) :
    (ofShallowParams P).realizeEuclidScalar a hin hout x = ShallowNetwork.eval a P x := by
  simp

/-- Function-level equality between the Euclidean scalar realization of `ofShallowParams P` and
`ShallowNetwork.eval a P`. -/
theorem realizeEuclidScalar_ofShallowParams_eq {d N : ℕ} (P : ShallowNetwork.Params d N)
    (a : ℝ → ℝ) (hin : (ofShallowParams P).inDim = d) (hout : (ofShallowParams P).outDim = 1) :
    (ofShallowParams P).realizeEuclidScalar a hin hout = ShallowNetwork.eval a P :=
  funext (realizeEuclidScalar_ofShallowParams P a hin hout)

/-! ### 3. Compact $C^k$ and Euclidean Value-and-Gradient $C^1$ Universal Approximation -/

/-- **Compact $C^k$ universal approximation (open-neighborhood form) for smooth non-polynomial
activations.** Every `ψ` that is $C^k$ on an open neighborhood `U` of a compact set `K ⊆ ℝ^d` is
uniformly approximated in all Fréchet derivatives of order `j ≤ k` on `K` by a depth-`2`
scalar-output `ANN`. -/
theorem exists_realizeEuclidScalar_iteratedFDeriv_sub_lt_of_contDiffOn_not_poly
    {d k : ℕ} {a : ℝ → ℝ} (ha : ContDiff ℝ ∞ a)
    (hnp : ¬ ∃ p : Polynomial ℝ, ∀ t, a t = p.eval t)
    {U K : Set (EuclideanSpace ℝ (Fin d))} (hU : IsOpen U) (hK : IsCompact K) (hKU : K ⊆ U)
    {ψ : EuclideanSpace ℝ (Fin d) → ℝ} (hψ : ContDiffOn ℝ (k : ℕ∞) ψ U)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (Φ : ANN) (hin : Φ.inDim = d) (hout : Φ.outDim = 1),
      Φ.length = 2 ∧ ∀ j ≤ k, ∀ x ∈ K,
        ‖iteratedFDeriv ℝ j (fun y ↦ Φ.realizeEuclidScalar a hin hout y - ψ y) x‖ < ε := by
  obtain ⟨N, P, hP⟩ := ShallowNetwork.exists_eval_iteratedFDeriv_sub_lt_of_iteratedDeriv_ne_zero ha
    ((not_exists_polynomial_eval_iff_forall_exists_iteratedDeriv_ne_zero ha).mp hnp)
    hU hK hKU hψ hε
  refine ⟨ofShallowParams P, ofShallowParams_inDim P, ofShallowParams_outDim P,
    ofShallowParams_length P, fun j hj x hx ↦ ?_⟩
  rw [realizeEuclidScalar_ofShallowParams_eq]
  exact hP j hj x hx

/-- **Compact $C^k$ universal approximation for smooth non-polynomial activations.** -/
theorem exists_realizeEuclidScalar_iteratedFDeriv_sub_lt_of_not_polynomial
    {d k : ℕ} {a : ℝ → ℝ} (ha : ContDiff ℝ ∞ a)
    (hnp : ¬ ∃ p : Polynomial ℝ, ∀ t, a t = p.eval t)
    {K : Set (EuclideanSpace ℝ (Fin d))} (hK : IsCompact K)
    {ψ : EuclideanSpace ℝ (Fin d) → ℝ} (hψ : ContDiff ℝ (k : ℕ∞) ψ)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (Φ : ANN) (hin : Φ.inDim = d) (hout : Φ.outDim = 1),
      Φ.length = 2 ∧ ∀ j ≤ k, ∀ x ∈ K,
        ‖iteratedFDeriv ℝ j (fun y ↦ Φ.realizeEuclidScalar a hin hout y - ψ y) x‖ < ε :=
  exists_realizeEuclidScalar_iteratedFDeriv_sub_lt_of_contDiffOn_not_poly ha hnp
    isOpen_univ hK (Set.subset_univ K) hψ.contDiffOn hε

/-- **Compact $C^k$ universal approximation (open-neighborhood form) for bounded non-constant $C^k$
activations.** -/
theorem exists_realizeEuclidScalar_iteratedFDeriv_sub_lt_of_contDiffOn
    {d k : ℕ} {a : ℝ → ℝ} (ha : ContDiff ℝ (k : ℕ∞) a)
    (hbdd : ∃ M : ℝ, ∀ t : ℝ, |a t| ≤ M) (hnc : ∃ t₁ t₂ : ℝ, a t₁ ≠ a t₂)
    {U K : Set (EuclideanSpace ℝ (Fin d))} (hU : IsOpen U) (hK : IsCompact K) (hKU : K ⊆ U)
    {ψ : EuclideanSpace ℝ (Fin d) → ℝ} (hψ : ContDiffOn ℝ (k : ℕ∞) ψ U)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (Φ : ANN) (hin : Φ.inDim = d) (hout : Φ.outDim = 1),
      Φ.length = 2 ∧ ∀ j ≤ k, ∀ x ∈ K,
        ‖iteratedFDeriv ℝ j (fun y ↦ Φ.realizeEuclidScalar a hin hout y - ψ y) x‖ < ε := by
  obtain ⟨N, P, hP⟩ :=
    ShallowNetwork.exists_eval_iteratedFDeriv_sub_lt_of_contDiffOn ha hbdd hnc hU hK hKU hψ hε
  refine ⟨ofShallowParams P, ofShallowParams_inDim P, ofShallowParams_outDim P,
    ofShallowParams_length P, fun j hj x hx ↦ ?_⟩
  rw [realizeEuclidScalar_ofShallowParams_eq]
  exact hP j hj x hx

/-- **Compact $C^k$ universal approximation for bounded non-constant $C^k$ activations.** -/
theorem exists_realizeEuclidScalar_iteratedFDeriv_sub_lt
    {d k : ℕ} {a : ℝ → ℝ} (ha : ContDiff ℝ (k : ℕ∞) a)
    (hbdd : ∃ M : ℝ, ∀ t : ℝ, |a t| ≤ M) (hnc : ∃ t₁ t₂ : ℝ, a t₁ ≠ a t₂)
    {K : Set (EuclideanSpace ℝ (Fin d))} (hK : IsCompact K)
    {ψ : EuclideanSpace ℝ (Fin d) → ℝ} (hψ : ContDiff ℝ (k : ℕ∞) ψ)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (Φ : ANN) (hin : Φ.inDim = d) (hout : Φ.outDim = 1),
      Φ.length = 2 ∧ ∀ j ≤ k, ∀ x ∈ K,
        ‖iteratedFDeriv ℝ j (fun y ↦ Φ.realizeEuclidScalar a hin hout y - ψ y) x‖ < ε :=
  exists_realizeEuclidScalar_iteratedFDeriv_sub_lt_of_contDiffOn ha hbdd hnc
    isOpen_univ hK (Set.subset_univ K) hψ.contDiffOn hε

private lemma c1_approx_of_iteratedFDeriv_le_one {d : ℕ} {K : Set (EuclideanSpace ℝ (Fin d))}
    {f ψ : EuclideanSpace ℝ (Fin d) → ℝ} (hf : ContDiff ℝ 1 f) (hψ : ContDiff ℝ 1 ψ) {ε : ℝ}
    (h : ∀ j ≤ 1, ∀ x ∈ K, ‖iteratedFDeriv ℝ j (fun y ↦ f y - ψ y) x‖ < ε) :
    (∀ x ∈ K, |f x - ψ x| < ε) ∧ (∀ x ∈ K, ‖gradient f x - gradient ψ x‖ < ε) := by
  refine ⟨fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · simpa only [norm_iteratedFDeriv_zero, Real.norm_eq_abs] using h 0 (Nat.zero_le 1) x hx
  · have h1 := h 1 le_rfl x hx
    rw [norm_iteratedFDeriv_one,
      show (fun y ↦ f y - ψ y) = f - ψ from rfl,
      fderiv_sub (hf.differentiable_one x) (hψ.differentiable_one x),
      ← TauCeti.norm_gradient_sub_gradient_eq_norm_fderiv_sub] at h1
    exact h1

/-- **Euclidean value-and-gradient $C^1$ universal approximation for smooth non-polynomial
activations.** -/
theorem exists_realizeEuclidScalar_c1_approx_of_not_polynomial
    {d : ℕ} {a : ℝ → ℝ} (ha : ContDiff ℝ ∞ a)
    (hnp : ¬ ∃ p : Polynomial ℝ, ∀ t, a t = p.eval t)
    {K : Set (EuclideanSpace ℝ (Fin d))} (hK : IsCompact K)
    {ψ : EuclideanSpace ℝ (Fin d) → ℝ} (hψ : ContDiff ℝ 1 ψ)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (Φ : ANN) (hin : Φ.inDim = d) (hout : Φ.outDim = 1),
      Φ.length = 2 ∧
      (∀ x ∈ K, |Φ.realizeEuclidScalar a hin hout x - ψ x| < ε) ∧
      (∀ x ∈ K, ‖gradient (Φ.realizeEuclidScalar a hin hout) x - gradient ψ x‖ < ε) := by
  obtain ⟨Φ, hin, hout, hlen, hP⟩ :=
    exists_realizeEuclidScalar_iteratedFDeriv_sub_lt_of_not_polynomial (k := 1) ha hnp hK hψ hε
  have hf : ContDiff ℝ 1 (Φ.realizeEuclidScalar a hin hout) :=
    Φ.contDiff_realizeEuclidScalar (ha.of_le (by simp)) hin hout
  exact ⟨Φ, hin, hout, hlen, c1_approx_of_iteratedFDeriv_le_one hf hψ hP⟩

/-- **Euclidean value-and-gradient $C^1$ universal approximation for bounded non-constant $C^1$
activations.** -/
theorem exists_realizeEuclidScalar_c1_approx_of_bounded_nonconstant
    {d : ℕ} {a : ℝ → ℝ} (ha : ContDiff ℝ 1 a)
    (hbdd : ∃ M : ℝ, ∀ t : ℝ, |a t| ≤ M) (hnc : ∃ t₁ t₂ : ℝ, a t₁ ≠ a t₂)
    {K : Set (EuclideanSpace ℝ (Fin d))} (hK : IsCompact K)
    {ψ : EuclideanSpace ℝ (Fin d) → ℝ} (hψ : ContDiff ℝ 1 ψ)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (Φ : ANN) (hin : Φ.inDim = d) (hout : Φ.outDim = 1),
      Φ.length = 2 ∧
      (∀ x ∈ K, |Φ.realizeEuclidScalar a hin hout x - ψ x| < ε) ∧
      (∀ x ∈ K, ‖gradient (Φ.realizeEuclidScalar a hin hout) x - gradient ψ x‖ < ε) := by
  obtain ⟨Φ, hin, hout, hlen, hP⟩ :=
    exists_realizeEuclidScalar_iteratedFDeriv_sub_lt (k := 1) ha hbdd hnc hK hψ hε
  have hf : ContDiff ℝ 1 (Φ.realizeEuclidScalar a hin hout) :=
    Φ.contDiff_realizeEuclidScalar ha hin hout
  exact ⟨Φ, hin, hout, hlen, c1_approx_of_iteratedFDeriv_le_one hf hψ hP⟩

/-- Compact $C^k$ universal approximation on `EuclideanSpace ℝ (Fin d)` by depth-`2` `Real.tanh`
networks. -/
theorem exists_realizeEuclidScalar_tanh_iteratedFDeriv_sub_lt
    {d k : ℕ} {K : Set (EuclideanSpace ℝ (Fin d))} (hK : IsCompact K)
    {ψ : EuclideanSpace ℝ (Fin d) → ℝ} (hψ : ContDiff ℝ (k : ℕ∞) ψ)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (Φ : ANN) (hin : Φ.inDim = d) (hout : Φ.outDim = 1),
      Φ.length = 2 ∧ ∀ j ≤ k, ∀ x ∈ K,
        ‖iteratedFDeriv ℝ j
          (fun y ↦ Φ.realizeEuclidScalar Real.tanh hin hout y - ψ y) x‖ < ε :=
  exists_realizeEuclidScalar_iteratedFDeriv_sub_lt_of_not_polynomial
    contDiff_tanh not_exists_polynomial_eval_tanh hK hψ hε

/-- Compact $C^k$ universal approximation on `EuclideanSpace ℝ (Fin d)` by depth-`2`
`Real.sigmoid` networks. -/
theorem exists_realizeEuclidScalar_sigmoid_iteratedFDeriv_sub_lt
    {d k : ℕ} {K : Set (EuclideanSpace ℝ (Fin d))} (hK : IsCompact K)
    {ψ : EuclideanSpace ℝ (Fin d) → ℝ} (hψ : ContDiff ℝ (k : ℕ∞) ψ)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (Φ : ANN) (hin : Φ.inDim = d) (hout : Φ.outDim = 1),
      Φ.length = 2 ∧ ∀ j ≤ k, ∀ x ∈ K,
        ‖iteratedFDeriv ℝ j
          (fun y ↦ Φ.realizeEuclidScalar Real.sigmoid hin hout y - ψ y) x‖ < ε :=
  exists_realizeEuclidScalar_iteratedFDeriv_sub_lt_of_not_polynomial
    (contDiff_sigmoid.of_le le_top) not_exists_polynomial_eval_sigmoid hK hψ hε

/-- Compact $C^k$ universal approximation on `EuclideanSpace ℝ (Fin d)` by depth-`2`
`Real.softplus` networks. -/
theorem exists_realizeEuclidScalar_softplus_iteratedFDeriv_sub_lt
    {d k : ℕ} {K : Set (EuclideanSpace ℝ (Fin d))} (hK : IsCompact K)
    {ψ : EuclideanSpace ℝ (Fin d) → ℝ} (hψ : ContDiff ℝ (k : ℕ∞) ψ)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (Φ : ANN) (hin : Φ.inDim = d) (hout : Φ.outDim = 1),
      Φ.length = 2 ∧ ∀ j ≤ k, ∀ x ∈ K,
        ‖iteratedFDeriv ℝ j
          (fun y ↦ Φ.realizeEuclidScalar Real.softplus hin hout y - ψ y) x‖ < ε :=
  exists_realizeEuclidScalar_iteratedFDeriv_sub_lt_of_not_polynomial
    contDiff_softplus not_exists_polynomial_eval_softplus hK hψ hε

/-- Euclidean value-and-gradient $C^1$ universal approximation by depth-`2` `Real.tanh`
networks. -/
theorem exists_realizeEuclidScalar_tanh_c1_approx
    {d : ℕ} {K : Set (EuclideanSpace ℝ (Fin d))} (hK : IsCompact K)
    {ψ : EuclideanSpace ℝ (Fin d) → ℝ} (hψ : ContDiff ℝ 1 ψ)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (Φ : ANN) (hin : Φ.inDim = d) (hout : Φ.outDim = 1),
      Φ.length = 2 ∧
      (∀ x ∈ K, |Φ.realizeEuclidScalar Real.tanh hin hout x - ψ x| < ε) ∧
      (∀ x ∈ K, ‖gradient (Φ.realizeEuclidScalar Real.tanh hin hout) x - gradient ψ x‖ < ε) :=
  exists_realizeEuclidScalar_c1_approx_of_not_polynomial
    contDiff_tanh not_exists_polynomial_eval_tanh hK hψ hε

/-- Euclidean value-and-gradient $C^1$ universal approximation by depth-`2` `Real.sigmoid`
networks. -/
theorem exists_realizeEuclidScalar_sigmoid_c1_approx
    {d : ℕ} {K : Set (EuclideanSpace ℝ (Fin d))} (hK : IsCompact K)
    {ψ : EuclideanSpace ℝ (Fin d) → ℝ} (hψ : ContDiff ℝ 1 ψ)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (Φ : ANN) (hin : Φ.inDim = d) (hout : Φ.outDim = 1),
      Φ.length = 2 ∧
      (∀ x ∈ K, |Φ.realizeEuclidScalar Real.sigmoid hin hout x - ψ x| < ε) ∧
      (∀ x ∈ K,
        ‖gradient (Φ.realizeEuclidScalar Real.sigmoid hin hout) x - gradient ψ x‖ < ε) :=
  exists_realizeEuclidScalar_c1_approx_of_not_polynomial
    (contDiff_sigmoid.of_le le_top) not_exists_polynomial_eval_sigmoid hK hψ hε

/-- Euclidean value-and-gradient $C^1$ universal approximation by depth-`2` `Real.softplus`
networks. -/
theorem exists_realizeEuclidScalar_softplus_c1_approx
    {d : ℕ} {K : Set (EuclideanSpace ℝ (Fin d))} (hK : IsCompact K)
    {ψ : EuclideanSpace ℝ (Fin d) → ℝ} (hψ : ContDiff ℝ 1 ψ)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (Φ : ANN) (hin : Φ.inDim = d) (hout : Φ.outDim = 1),
      Φ.length = 2 ∧
      (∀ x ∈ K, |Φ.realizeEuclidScalar Real.softplus hin hout x - ψ x| < ε) ∧
      (∀ x ∈ K,
        ‖gradient (Φ.realizeEuclidScalar Real.softplus hin hout) x - gradient ψ x‖ < ε) :=
  exists_realizeEuclidScalar_c1_approx_of_not_polynomial
    contDiff_softplus not_exists_polynomial_eval_softplus hK hψ hε

/-! ### 4. Sharpness Counterexamples for Polynomial Activations -/

private lemma exists_affineLayer_realize_id {m n : ℕ} (c : ANNChain m n) :
    ∃ L : AffineLayer m n, ∀ x : Fin m → ℝ, c.realize id x = L.eval x := by
  induction c with
  | single L => exact ⟨L, fun _ ↦ rfl⟩
  | cons head tail ih =>
    obtain ⟨L_tail, htail⟩ := ih
    refine ⟨L_tail.comp head, fun x ↦ ?_⟩
    rw [ANNChain.realize_cons, multidimAct_id, htail, AffineLayer.eval_comp]

/-- Under the identity activation `id`, every scalar-output feedforward network `Φ : ANN` of
arbitrary depth realizes an affine function `x ↦ ⟪w, x⟫_ℝ + c` on `EuclideanSpace ℝ (Fin d)`. -/
theorem exists_affine_realizeEuclidScalar_id (Φ : ANN) {d : ℕ}
    (hin : Φ.inDim = d) (hout : Φ.outDim = 1) :
    ∃ (w : EuclideanSpace ℝ (Fin d)) (c : ℝ),
      ∀ x : EuclideanSpace ℝ (Fin d), Φ.realizeEuclidScalar id hin hout x = ⟪w, x⟫_ℝ + c := by
  rcases Φ with ⟨m, n, ch⟩
  obtain ⟨L, hL⟩ := exists_affineLayer_realize_id ch
  let L' : AffineLayer d 1 := L.cast hin hout
  refine ⟨WithLp.toLp 2 (fun j : Fin d ↦ L'.weight 0 j), L'.bias 0, fun x ↦ ?_⟩
  have heval : castVec hout.symm (L.eval (castVec hin x.ofLp)) = L'.eval x.ofLp :=
    (L.eval_cast hin hout x.ofLp).symm
  rw [realizeEuclidScalar_def, realizeAt_def, realize_mk, hL, heval, AffineLayer.eval_apply]
  simp only [Matrix.mulVec, dotProduct, EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
  congr 1
  exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _

/-- **Sharpness of nonlinearity ($C^1$ gradient obstruction for `id`).** On the closed unit ball
of `ℝ¹`, no scalar-output feedforward network `Φ : ANN` of any depth under the identity activation
`id` approximates `y ↦ ‖y‖ ^ 2 / 2` in gradient within `1 / 2`. -/
theorem not_exists_realizeEuclidScalar_id_gradient_approx_half_norm_sq :
    ¬ ∃ (Φ : ANN) (hin : Φ.inDim = 1) (hout : Φ.outDim = 1),
      ∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1,
        ‖gradient (Φ.realizeEuclidScalar id hin hout) x -
          gradient (fun y : EuclideanSpace ℝ (Fin 1) ↦ ‖y‖ ^ 2 / 2) x‖ < 1 / 2 := by
  rintro ⟨Φ, hin, hout, happrox⟩
  obtain ⟨w, c, haff⟩ := exists_affine_realizeEuclidScalar_id Φ hin hout
  have hgrad_aff (x : EuclideanSpace ℝ (Fin 1)) :
      gradient (Φ.realizeEuclidScalar id hin hout) x = w := by
    rw [funext haff]
    have hf : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 1) ↦ ⟪w, y⟫_ℝ + c)
        (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 1)) w) x :=
      (((innerSL ℝ w).hasFDerivAt (x := x)).add_const c).congr_fderiv (by ext v; simp)
    exact (hasGradientAt_iff_hasFDerivAt.mpr hf).gradient
  have hgrad_sq (x : EuclideanSpace ℝ (Fin 1)) :
      gradient (fun y : EuclideanSpace ℝ (Fin 1) ↦ ‖y‖ ^ 2 / 2) x = x := by
    have hq : (fun y : EuclideanSpace ℝ (Fin 1) ↦ ‖y‖ ^ 2 / 2) =
        fun y ↦ (1 : ℝ) / 2 * ‖y‖ ^ 2 + 0 := funext fun y ↦ by ring
    rw [hq, TauCeti.gradient_mul_norm_sq_add, one_smul]
  let e₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
  have he₀_norm : ‖e₀‖ = 1 := by simp [e₀]
  have h0 : ‖w‖ < 1 / 2 := by
    simpa [hgrad_aff, hgrad_sq] using happrox 0 (Metric.mem_closedBall_self zero_le_one)
  have h1 : ‖w - e₀‖ < 1 / 2 := by
    have he₀_mem : e₀ ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1 := by
      rw [Metric.mem_closedBall, dist_zero_right, he₀_norm]
    simpa [hgrad_aff, hgrad_sq] using happrox e₀ he₀_mem
  have htri : ‖e₀‖ ≤ ‖w‖ + ‖w - e₀‖ := by
    rw [norm_sub_rev]
    exact norm_le_insert' e₀ w
  linarith

/-- **Sharpness of non-polynomiality ($C^3$ obstruction for `t ↦ t ^ 2`).** On the closed unit
ball of `ℝ¹`, no depth-`2` shallow realization `ofShallowParams P` under the quadratic activation
`t ↦ t ^ 2` approximates `y ↦ (y.ofLp 0) ^ 3` within `6` in $C^3$. -/
theorem not_exists_ofShallowParams_sq_c3_approx_cube :
    ¬ ∃ (N : ℕ) (P : ShallowNetwork.Params 1 N),
      ∀ j ≤ 3, ∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1,
        ‖iteratedFDeriv ℝ j
          (fun y ↦ (ofShallowParams P).realizeEuclidScalar (fun t ↦ t ^ 2)
            (ofShallowParams_inDim P) (ofShallowParams_outDim P) y - (y.ofLp 0) ^ 3) x‖ < 6 := by
  rintro ⟨N, P, hP⟩
  refine ShallowNetwork.witness_sq_activation_not_dense_C3 ⟨N, P, fun j hj x hx ↦ ?_⟩
  have h := hP j hj x hx
  rwa [realizeEuclidScalar_ofShallowParams_eq] at h

end ANN

end NeuralNetwork
