module

public import PaperLib.NumericalAnalysis.NeuralNetwork.BernsteinAnalytic
public import PaperLib.NumericalAnalysis.NeuralNetwork.Operations
public import Mathlib.Analysis.Convex.Combination
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

import PaperLib.Analysis.Approximation.BarronRidge
import Mathlib.Analysis.InnerProductSpace.Projection.Minimal
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Deep ReLU Approximation of Generalized Bandlimited Functions

This module establishes dimension-robust `L^2([0, 1]^d)` approximation rates by deep rectified
linear unit (ReLU) neural networks (`NeuralNetwork.ANN`) for generalized bandlimited functions
represented as spectral superpositions `f(x) = ∫_Ω F(ω) K(⟪ω, x⟫_ℝ) dω` against real-analytic
kernels extending holomorphically to scaled open Bernstein ellipses:

1. **Hidden neuron count of depth-extended and parallel-summed networks (`NeuralNetwork.ANN`)**:
   exact formulas for `neuronCount` on `idReluIter`, `extendDepth`, `sumSameLength`,
   `linearCombSameLength`, and `linearCombRelu`, together with the uniform upper bound
   `neuronCount_linearCombRelu_le`.
2. **Maurey convex-hull discretization and Hilbert-space kernel superposition**:
   finite-sample `O(1 / n)` squared-norm bounds in `convexHull ℝ (Set.range q)` on `convexHull ℝ Q`
   and `closure (convexHull ℝ Q)` (`InnerProductSpace`), and `L^2([0, 1]^d)` finite kernel-sum
   discretization `NeuralNetwork.exists_finite_kernel_superposition_l2_unitCube` via orthogonal
   projection and Fubini's theorem.
3. **Deep ReLU approximation of generalized bandlimited functions (`NeuralNetwork`)**:
   combining Maurey kernel discretization, Schwarz holomorphic decomposition, and clipped Chebyshev
   ReLU networks from `BernsteinAnalytic` yields `exists_ann_bandlimited_scaledBernsteinEllipse`
   with depth `O((log(C_F C_K / ε))^2)` and hidden neuron count
   `O((C_F^2 / ε^2) (log(C_F C_K / ε))^2)` free of exponential dependence on ambient dimension `d`.

## Main declarations

* Architectural neuron-count formulas (`NeuralNetwork.ANN`):
  `neuronCount_idReluIter`, `neuronCount_extendDepth`, `neuronCount_sumSameLength`,
  `neuronCount_linearCombSameLength`, `neuronCount_linearCombRelu`,
  `neuronCount_linearCombRelu_le`.
* Maurey finite convex-hull bounds (`InnerProductSpace`):
  `exists_convexHull_fin_dist_sq_le_of_mem_convexHull`,
  `exists_convexHull_fin_dist_sq_le_of_mem_closure_convexHull`,
  `exists_mem_dist_sq_le_of_mem_convexHull`.
* Generalized bandlimited discretization and ReLU approximation (`NeuralNetwork`):
  `exists_finite_kernel_superposition_l2_unitCube`,
  `exists_ann_bandlimited_scaledBernsteinEllipse`,
  `exists_ann_bandlimited_zero_spectral_exact`.

## References

* Ido Ben-Shaul, Tomer Galanti, Shai Dekel, *Exploring the Approximation Capabilities of
  Multiplicative Neural Networks for Smooth Functions*, arXiv:2301.04605 (2023) (source licensed
  under CC BY 4.0).
-/

public section

open scoped ENNReal Topology RealInnerProductSpace InnerProductSpace
open MeasureTheory

/-! ### 1. Hidden Neuron Count for Depth Extension and Parallel Sums -/

namespace NeuralNetwork.ANN

/-- Exact hidden neuron count `2 * d * k` of the `(k + 1)`-layer iterated ReLU identity network
`idReluIter d k`. -/
@[simp, grind =]
theorem neuronCount_idReluIter (d k : ℕ) : (idReluIter d k).neuronCount = 2 * d * k := by
  rw [neuronCount_eq_sum_Ico, length_idReluIter]
  have hcongr : ∑ i ∈ Finset.Ico 1 (k + 1), (idReluIter d k).dimAt i =
      ∑ _i ∈ Finset.Ico 1 (k + 1), 2 * d := by
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hi' := Finset.mem_Ico.mp hi
    rw [dimAt_idReluIter d k i (by omega), ite_eq_right_iff.mpr (by omega)]
  rw [hcongr, Finset.sum_const, Nat.card_Ico, Nat.add_sub_cancel, smul_eq_mul]
  ring

/-- Hidden neuron count of `extendDepth Φ L'`: adds `2 * Φ.outDim * (L' - Φ.length)` hidden
neurons to `Φ.neuronCount`. -/
@[simp, grind =]
theorem neuronCount_extendDepth (Φ : ANN) (L' : ℕ) :
    (extendDepth Φ L').neuronCount = Φ.neuronCount + 2 * Φ.outDim * (L' - Φ.length) := by
  rw [extendDepth_def, neuronCount_comp, neuronCount_idReluIter, add_comm]

/-- Hidden neuron count of an equal-depth parallel sum `sumSameLength` equals the sum of branch
hidden neuron counts when `1 ≤ L`. -/
@[simp, grind =]
theorem neuronCount_sumSameLength {n : ℕ} (L m d : ℕ) (Φ : Fin n → ANN)
    (hL : ∀ k, (Φ k).length = L) (hin : ∀ k, (Φ k).inDim = d) (hout : ∀ k, (Φ k).outDim = m)
    (hpos : 1 ≤ L) :
    (sumSameLength L m d Φ hL hin hout).neuronCount = ∑ k : Fin n, (Φ k).neuronCount := by
  rw [neuronCount_eq_sum_Ico, length_sumSameLength L m d Φ hL hin hout hpos]
  have h1 : ∑ i ∈ Finset.Ico 1 L, (sumSameLength L m d Φ hL hin hout).dimAt i =
      ∑ i ∈ Finset.Ico 1 L, ∑ k : Fin n, (Φ k).dimAt i :=
    Finset.sum_congr rfl fun i hi ↦
      dimAt_sumSameLength_of_lt L m d Φ hL hin hout (Finset.mem_Ico.mp hi).1
        (Finset.mem_Ico.mp hi).2
  rw [h1, Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [neuronCount_eq_sum_Ico, hL k]

/-- Hidden neuron count of `linearCombSameLength` equals the sum of branch hidden neuron counts
when `1 ≤ L`. -/
@[simp, grind =]
theorem neuronCount_linearCombSameLength {n : ℕ} (L m d : ℕ) (Φ : Fin n → ANN)
    (hL : ∀ k, (Φ k).length = L) (hin : ∀ k, (Φ k).inDim = d) (hout : ∀ k, (Φ k).outDim = m)
    (hpos : 1 ≤ L) (c : Fin n → ℝ) :
    (linearCombSameLength L m d Φ hL hin hout c).neuronCount = ∑ k : Fin n, (Φ k).neuronCount :=
  (neuronCount_sumSameLength L m d (fun k ↦ scalarMul (c k) (Φ k))
    (fun k ↦ by rw [length_scalarMul, hL k])
    (fun k ↦ by rw [inDim_scalarMul, hin k])
    (fun k ↦ by rw [outDim_scalarMul, hout k]) hpos).trans
    (Finset.sum_congr rfl fun k _ ↦ neuronCount_scalarMul (c k) (Φ k))

/-- Exact hidden neuron count of a heterogeneous-depth ReLU linear combination `linearCombRelu`. -/
theorem neuronCount_linearCombRelu {n : ℕ} (m d : ℕ) (c : Fin n → ℝ) (Φ : Fin n → ANN)
    (hin : ∀ k, (Φ k).inDim = d) (hout : ∀ k, (Φ k).outDim = m) :
    (linearCombRelu m d c Φ hin hout).neuronCount =
      ∑ k : Fin n,
        ((Φ k).neuronCount +
          2 * m * (max 1 (Finset.univ.sup (fun j : Fin n ↦ (Φ j).length)) - (Φ k).length)) := by
  let L := max 1 (Finset.univ.sup (fun j : Fin n ↦ (Φ j).length))
  have h1 := neuronCount_linearCombSameLength L m d (fun k ↦ extendDepth (Φ k) L)
    (fun k ↦ length_extendDepth (Φ k)
      (le_trans (Finset.le_sup (f := fun j : Fin n ↦ (Φ j).length) (Finset.mem_univ k))
        (le_max_right _ _)))
    (fun k ↦ by rw [inDim_extendDepth, hin k])
    (fun k ↦ by rw [outDim_extendDepth, hout k]) (le_max_left 1 _) c
  refine h1.trans (Finset.sum_congr rfl fun k _ ↦ ?_)
  rw [neuronCount_extendDepth, hout k]

/-- Upper bound on the hidden neuron count of `linearCombRelu`: each branch contributes at most
`(Φ k).neuronCount + 2 * m * L` where `L = max 1 (sup_j (Φ j).length)`. -/
theorem neuronCount_linearCombRelu_le {n : ℕ} (m d : ℕ) (c : Fin n → ℝ) (Φ : Fin n → ANN)
    (hin : ∀ k, (Φ k).inDim = d) (hout : ∀ k, (Φ k).outDim = m) :
    (linearCombRelu m d c Φ hin hout).neuronCount ≤
      ∑ k : Fin n,
        ((Φ k).neuronCount +
          2 * m * max 1 (Finset.univ.sup (fun j : Fin n ↦ (Φ j).length))) := by
  rw [neuronCount_linearCombRelu]
  refine Finset.sum_le_sum fun k _ ↦ ?_
  exact Nat.add_le_add_left (Nat.mul_le_mul_left (2 * m) (Nat.sub_le _ _)) _

end NeuralNetwork.ANN

/-! ### 2. Maurey Approximation on Convex Hulls and Closures -/

namespace InnerProductSpace

private lemma avg_mem_convexHull_range {E : Type*} [AddCommGroup E] [Module ℝ E]
    {n : ℕ} (hn : 1 ≤ n) (q : Fin n → E) :
    (n : ℝ)⁻¹ • ∑ i : Fin n, q i ∈ convexHull ℝ (Set.range q) := by
  have hpos : (0 : ℝ) < ∑ _i : Fin n, (1 : ℝ) := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    exact_mod_cast hn
  have hmem := Finset.centerMass_mem_convexHull (s := Set.range q) Finset.univ
    (w := fun _ ↦ (1 : ℝ)) (z := q) (fun _ _ ↦ zero_le_one) hpos
    (fun i _ ↦ Set.mem_range_self i)
  simpa [Finset.centerMass] using hmem

/-- **Maurey finite convex-hull approximation** on `convexHull ℝ Q`: if every `q ∈ Q` has
`‖q‖ ≤ b`, `f ∈ convexHull ℝ Q`, `1 ≤ n`, and `b ^ 2 - ‖f‖ ^ 2 ≤ c`, there exist `n` atoms
`q : Fin n → H` in `Q` and `f_n ∈ convexHull ℝ (Set.range q)` with `‖f_n - f‖ ^ 2 ≤ c / n`. -/
theorem exists_convexHull_fin_dist_sq_le_of_mem_convexHull
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {Q : Set H} {b c : ℝ} {f : H} {n : ℕ}
    (hb : ∀ q ∈ Q, ‖q‖ ≤ b) (hf : f ∈ convexHull ℝ Q) (hn : 1 ≤ n)
    (hc : b ^ 2 - ‖f‖ ^ 2 ≤ c) :
    ∃ (q : Fin n → H) (f_n : H),
      (∀ i, q i ∈ Q) ∧ f_n ∈ convexHull ℝ (Set.range q) ∧ ‖f_n - f‖ ^ 2 ≤ c / (n : ℝ) := by
  obtain ⟨q, hq, hsq⟩ := exists_avg_dist_sq_le_of_mem_convexHull hb hf (by omega : 0 < n)
  refine ⟨q, (n : ℝ)⁻¹ • ∑ i : Fin n, q i, hq, avg_mem_convexHull_range hn q, ?_⟩
  rw [norm_sub_rev]
  exact hsq.trans (div_le_div_of_nonneg_right hc (Nat.cast_nonneg n))

/-- **Maurey finite convex-hull approximation** on `closure (convexHull ℝ Q)` with strict slack
`b ^ 2 - ‖f‖ ^ 2 < c`: there exist `n` atoms `q : Fin n → H` in `Q` and
`f_n ∈ convexHull ℝ (Set.range q)` with `‖f_n - f‖ ^ 2 ≤ c / n`. -/
theorem exists_convexHull_fin_dist_sq_le_of_mem_closure_convexHull
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {Q : Set H} {b c : ℝ} {f : H} {n : ℕ}
    (hb : ∀ q ∈ Q, ‖q‖ ≤ b) (hf : f ∈ closure (convexHull ℝ Q)) (hn : 1 ≤ n)
    (hc : b ^ 2 - ‖f‖ ^ 2 < c) :
    ∃ (q : Fin n → H) (f_n : H),
      (∀ i, q i ∈ Q) ∧ f_n ∈ convexHull ℝ (Set.range q) ∧ ‖f_n - f‖ ^ 2 ≤ c / (n : ℝ) := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hε : 0 < (c - (b ^ 2 - ‖f‖ ^ 2)) / (n : ℝ) := div_pos (sub_pos.mpr hc) hn_pos
  obtain ⟨q, hq, hsq⟩ :=
    exists_avg_dist_sq_le_add_of_mem_closure_convexHull hb hf (by omega : 0 < n) hε
  refine ⟨q, (n : ℝ)⁻¹ • ∑ i : Fin n, q i, hq, avg_mem_convexHull_range hn q, ?_⟩
  rw [norm_sub_rev]
  refine hsq.trans_eq ?_
  field_simp [hn_pos.ne']
  ring

/-- Single-atom (`n = 1`) Maurey specialization: for `f ∈ convexHull ℝ Q` with `Q` bounded in norm
by `b`, there exists a single atom `q ∈ Q` satisfying `‖q - f‖ ^ 2 ≤ b ^ 2 - ‖f‖ ^ 2`. -/
theorem exists_mem_dist_sq_le_of_mem_convexHull
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {Q : Set H} {b : ℝ} {f : H}
    (hb : ∀ q ∈ Q, ‖q‖ ≤ b) (hf : f ∈ convexHull ℝ Q) :
    ∃ q ∈ Q, ‖q - f‖ ^ 2 ≤ b ^ 2 - ‖f‖ ^ 2 := by
  obtain ⟨q, f₁, hq, hf₁, hsq⟩ :=
    exists_convexHull_fin_dist_sq_le_of_mem_convexHull hb hf le_rfl le_rfl
  have hrange : Set.range q = {q 0} := by
    ext x; simp only [Set.mem_range, Set.mem_singleton_iff]
    exact ⟨fun ⟨i, hi⟩ ↦ by rw [Subsingleton.elim i 0] at hi; exact hi.symm, fun hx ↦ ⟨0, hx.symm⟩⟩
  rw [hrange, convexHull_singleton, Set.mem_singleton_iff] at hf₁
  subst hf₁
  exact ⟨q 0, hq 0, by simpa using hsq⟩

end InnerProductSpace

/-! ### 3. Finite Kernel Superposition and Deep ReLU Bandlimited Approximation -/

namespace NeuralNetwork

private lemma measurableSet_euclidBox (d : ℕ) (a b : ℝ) :
    MeasurableSet {x : EuclideanSpace ℝ (Fin d) | ∀ i, x i ∈ Set.Icc a b} := by
  have heq : {x : EuclideanSpace ℝ (Fin d) | ∀ i, x i ∈ Set.Icc a b} =
      (@WithLp.ofLp 2 (Fin d → ℝ)) ⁻¹' (Set.univ.pi fun _ : Fin d ↦ Set.Icc a b) := by
    ext x; simp [Pi.le_def, forall_and]
  rw [heq]
  exact (MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc).preimage
    (PiLp.continuous_ofLp 2 (fun _ : Fin d ↦ ℝ)).measurable

private lemma volume_euclidBox (d : ℕ) (a b : ℝ) :
    volume {x : EuclideanSpace ℝ (Fin d) | ∀ i, x i ∈ Set.Icc a b} =
      ENNReal.ofReal (b - a) ^ d := by
  have heq : {x : EuclideanSpace ℝ (Fin d) | ∀ i, x i ∈ Set.Icc a b} =
      (@WithLp.ofLp 2 (Fin d → ℝ)) ⁻¹' (Set.univ.pi fun _ : Fin d ↦ Set.Icc a b) := by
    ext x; simp [Pi.le_def, forall_and]
  rw [heq, (PiLp.volume_preserving_ofLp (Fin d)).measure_preimage
    (MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc).nullMeasurableSet,
    MeasureTheory.volume_pi_pi]
  simp [Real.volume_Icc]

private lemma inner_mem_Icc_of_box {d : ℕ} {M : ℝ} (hM : 0 ≤ M)
    {ω x : EuclideanSpace ℝ (Fin d)}
    (hω : ∀ i, ω i ∈ Set.Icc (-M) M) (hx : ∀ i, x i ∈ Set.Icc (0 : ℝ) 1) :
    ⟪ω, x⟫_ℝ ∈ Set.Icc (-((d : ℝ) * M)) ((d : ℝ) * M) := by
  refine abs_le.mp ?_
  rw [PiLp.inner_apply]
  calc |∑ i : Fin d, inner ℝ (ω.ofLp i) (x.ofLp i)|
      ≤ ∑ i : Fin d, |inner ℝ (ω.ofLp i) (x.ofLp i)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : Fin d, M := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        have hωi : |ω i| ≤ M := abs_le.mpr (hω i)
        have hxi : |x i| ≤ 1 := abs_le.mpr ⟨by linarith [(hx i).1], (hx i).2⟩
        change |x i * ω i| ≤ M
        rw [abs_mul]
        nlinarith [abs_nonneg (x i), abs_nonneg (ω i)]
    _ = (d : ℝ) * M := by simp

private lemma abs_cos_re_sub_sin_im_le (β : ℝ) (z : ℂ) :
    |Real.cos β * z.re - Real.sin β * z.im| ≤ ‖z‖ := by
  have heq :
      Real.cos β * z.re - Real.sin β * z.im = (Complex.exp ((β : ℂ) * Complex.I) * z).re := by
    rw [Complex.mul_re, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
  rw [heq]
  calc |(Complex.exp ((β : ℂ) * Complex.I) * z).re|
      ≤ ‖Complex.exp ((β : ℂ) * Complex.I) * z‖ := Complex.abs_re_le_norm _
    _ = ‖Complex.exp ((β : ℂ) * Complex.I)‖ * ‖z‖ := norm_mul _ _
    _ = ‖z‖ := by rw [Complex.norm_exp_ofReal_mul_I, one_mul]

private lemma norm_sq_toLp_eq_integral_sq {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {h : α → ℝ} (hh : MemLp h 2 μ) :
    ‖hh.toLp h‖ ^ 2 = ∫ x, (h x) ^ 2 ∂μ := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hh.coeFn_toLp] with x hx
  rw [hx, RCLike.inner_apply, conj_trivial, pow_two]

private lemma norm_toLp_eq_sqrt_integral_sq {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {h : α → ℝ} (hh : MemLp h 2 μ) :
    ‖hh.toLp h‖ = Real.sqrt (∫ x, (h x) ^ 2 ∂μ) := by
  rw [← norm_sq_toLp_eq_integral_sq hh, Real.sqrt_sq (norm_nonneg _)]

private lemma lp_coeFn_sum {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {ι : Type*} (s : Finset ι) (w : ι → ℝ) (q : ι → Lp ℝ 2 μ) :
    ∀ᵐ x ∂μ, (∑ i ∈ s, w i • q i : Lp ℝ 2 μ) x = ∑ i ∈ s, w i * q i x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    filter_upwards [Lp.coeFn_zero ℝ 2 μ] with x hx
    simpa using hx
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    filter_upwards [Lp.coeFn_add (w a • q a) (∑ i ∈ s, w i • q i),
      Lp.coeFn_smul (w a) (q a), ih] with x hadd hsmul hs
    rw [Pi.add_apply] at hadd
    rw [Pi.smul_apply, smul_eq_mul] at hsmul
    rw [hadd, hsmul, hs]

private lemma mem_convexHull_range_weights {E : Type*} [AddCommGroup E] [Module ℝ E]
    {N : ℕ} {q : Fin N → E} {v : E} (hv : v ∈ convexHull ℝ (Set.range q)) :
    ∃ α : Fin N → ℝ, (∀ j, 0 ≤ α j) ∧ (∑ j, α j = 1) ∧ ∑ j, α j • q j = v := by
  classical
  obtain ⟨ι, _, w, z, hw₀, hw₁, hz, hsum⟩ := mem_convexHull_iff_exists_fintype.mp hv
  let idx : ι → Fin N := fun i ↦ (hz i).choose
  have hidx : ∀ i, q (idx i) = z i := fun i ↦ (hz i).choose_spec
  let α : Fin N → ℝ := fun j ↦ ∑ i ∈ Finset.univ.filter (fun i ↦ idx i = j), w i
  refine ⟨α, fun j ↦ Finset.sum_nonneg fun i _ ↦ hw₀ i, ?_, ?_⟩
  · calc ∑ j : Fin N, α j
        = ∑ j ∈ Finset.univ, ∑ i ∈ Finset.univ.filter (fun i ↦ idx i = j), w i := rfl
      _ = ∑ i ∈ Finset.univ, w i :=
          Finset.sum_fiberwise_of_maps_to (fun _ _ ↦ Finset.mem_univ _) _
      _ = 1 := hw₁
  · have hsmul : ∀ j : Fin N, α j • q j =
        ∑ i ∈ Finset.univ.filter (fun i ↦ idx i = j), w i • z i := fun j ↦ by
      rw [Finset.sum_smul]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [← (Finset.mem_filter.mp hi).2, hidx i]
    calc ∑ j : Fin N, α j • q j
        = ∑ j ∈ Finset.univ, ∑ i ∈ Finset.univ.filter (fun i ↦ idx i = j), w i • z i :=
          Finset.sum_congr rfl fun j _ ↦ hsmul j
      _ = ∑ i ∈ Finset.univ, w i • z i :=
          Finset.sum_fiberwise_of_maps_to (fun _ _ ↦ Finset.mem_univ _) _
      _ = v := hsum

private lemma bandlimited_continuousOn_and_bound {d : ℕ} {M D_K : ℝ}
    (hM : 0 < M) (_hDK : 0 ≤ D_K) {K : ℝ → ℂ}
    (hK_cont : ContinuousOn K (Set.Icc (-((d : ℝ) * M)) ((d : ℝ) * M)))
    (hK_bd : ∀ t ∈ Set.Icc (-((d : ℝ) * M)) ((d : ℝ) * M), ‖K t‖ ≤ D_K)
    (F : Lp ℂ 2 (volume.restrict {ω : EuclideanSpace ℝ (Fin d) | ∀ i, ω i ∈ Set.Icc (-M) M}))
    {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf_eq : ∀ x ∈ {x : EuclideanSpace ℝ (Fin d) | ∀ i, x i ∈ Set.Icc (0 : ℝ) 1},
      (f x : ℂ) =
        ∫ ω in {ω : EuclideanSpace ℝ (Fin d) | ∀ i, ω i ∈ Set.Icc (-M) M},
          F ω * K ⟪ω, x⟫_ℝ) :
    let Ω := {ω : EuclideanSpace ℝ (Fin d) | ∀ i, ω i ∈ Set.Icc (-M) M}
    let B := {x : EuclideanSpace ℝ (Fin d) | ∀ i, x i ∈ Set.Icc (0 : ℝ) 1}
    ContinuousOn f B ∧
      (∀ x ∈ B, |f x| ≤ (∫ ω in Ω, ‖F ω‖) * D_K) ∧
      (∀ x ∈ B, Integrable (fun ω ↦ F ω * K ⟪ω, x⟫_ℝ) (volume.restrict Ω)) := by
  intro Ω B
  have hΩ_meas : MeasurableSet Ω := measurableSet_euclidBox d (-M) M
  have hvolΩ : volume Ω < ⊤ := by
    rw [volume_euclidBox]
    exact ENNReal.pow_lt_top ENNReal.ofReal_lt_top
  have hfinΩ : IsFiniteMeasure (volume.restrict Ω) := ⟨by simp [hvolΩ]⟩
  have hF_int : Integrable F (volume.restrict Ω) := (Lp.memLp F).integrable one_le_two
  have hF_norm_int : Integrable (fun ω ↦ ‖F ω‖) (volume.restrict Ω) := hF_int.norm
  have hslice_int : ∀ x ∈ B, Integrable (fun ω ↦ F ω * K ⟪ω, x⟫_ℝ) (volume.restrict Ω) := by
    intro x hx
    have hcont_ω : ContinuousOn (fun ω : EuclideanSpace ℝ (Fin d) ↦ K ⟪ω, x⟫_ℝ) Ω :=
      hK_cont.comp (Continuous.inner continuous_id continuous_const).continuousOn
        (fun ω hω ↦ inner_mem_Icc_of_box hM.le hω hx)
    have hmeas_ω : AEStronglyMeasurable (fun ω ↦ F ω * K ⟪ω, x⟫_ℝ) (volume.restrict Ω) :=
      hF_int.aestronglyMeasurable.mul (hcont_ω.aestronglyMeasurable hΩ_meas)
    refine (hF_norm_int.mul_const D_K).mono' hmeas_ω ?_
    filter_upwards [ae_restrict_mem hΩ_meas] with ω hω
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (hK_bd _ (inner_mem_Icc_of_box hM.le hω hx)) (norm_nonneg _)
  have hf_bd : ∀ x ∈ B, |f x| ≤ (∫ ω in Ω, ‖F ω‖) * D_K := by
    intro x hx
    have h1 : |f x| = ‖(f x : ℂ)‖ := (Complex.norm_real (f x)).symm
    rw [h1, hf_eq x hx]
    calc ‖∫ ω in Ω, F ω * K ⟪ω, x⟫_ℝ‖
        ≤ ∫ ω in Ω, ‖F ω * K ⟪ω, x⟫_ℝ‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ ω in Ω, ‖F ω‖ * D_K := by
          refine integral_mono_ae (hslice_int x hx).norm (hF_norm_int.mul_const D_K) ?_
          filter_upwards [ae_restrict_mem hΩ_meas] with ω hω
          rw [norm_mul]
          exact mul_le_mul_of_nonneg_left (hK_bd _ (inner_mem_Icc_of_box hM.le hω hx))
            (norm_nonneg _)
      _ = (∫ ω in Ω, ‖F ω‖) * D_K := integral_mul_const D_K _
  have hcont_int : ContinuousOn (fun x ↦ ∫ ω in Ω, F ω * K ⟪ω, x⟫_ℝ) B := by
    refine MeasureTheory.continuousOn_of_dominated
      (fun x hx ↦ (hslice_int x hx).aestronglyMeasurable)
      (fun x hx ↦ ?_) (hF_norm_int.mul_const D_K) ?_
    · filter_upwards [ae_restrict_mem hΩ_meas] with ω hω
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (hK_bd _ (inner_mem_Icc_of_box hM.le hω hx)) (norm_nonneg _)
    · filter_upwards [ae_restrict_mem hΩ_meas] with ω hω
      exact continuousOn_const.mul
        (hK_cont.comp (Continuous.inner continuous_const continuous_id).continuousOn
          (fun x hx ↦ inner_mem_Icc_of_box hM.le hω hx))
  have hf_cont : ContinuousOn f B := by
    refine (Complex.continuous_re.comp_continuousOn hcont_int).congr fun x hx ↦ ?_
    have hre := congrArg Complex.re (hf_eq x hx)
    rw [Complex.ofReal_re] at hre
    dsimp only [Ω]
    exact hre
  exact ⟨hf_cont, hf_bd, hslice_int⟩

/-- **Maurey kernel superposition on `[0, 1]^d`**: if `K : ℝ → ℂ` is continuous and bounded by
`D_K > 0` on `[-(d * M), d * M]` (`M > 0`), `F ∈ L^2([-M, M]^d; ℂ)`, and
`f(x) = ∫_Ω F(ω) K(⟪ω, x⟫_ℝ) dω` is real-valued on `B = [0, 1]^d`, then for every `ε₀ > 0` and
`N = ⌈1 / ε₀ ^ 2⌉₊` there exist `N` frequencies `ω_j ∈ Ω`, phases `β_j ∈ ℝ`, and real weights
`w_j` with `∑_j |w_j| ≤ ∫_Ω ‖F‖` whose real kernel superposition approximates `f` in `L^2(B)`
within `2 * (∫_Ω ‖F‖) * D_K * ε₀`. -/
theorem exists_finite_kernel_superposition_l2_unitCube {d : ℕ} {M D_K ε₀ : ℝ}
    (hM : 0 < M) (hDK : 0 < D_K) (hε₀ : 0 < ε₀)
    {K : ℝ → ℂ}
    (hK_cont : ContinuousOn K (Set.Icc (-((d : ℝ) * M)) ((d : ℝ) * M)))
    (hK_bd : ∀ t ∈ Set.Icc (-((d : ℝ) * M)) ((d : ℝ) * M), ‖K t‖ ≤ D_K)
    (F : Lp ℂ 2 (volume.restrict {ω : EuclideanSpace ℝ (Fin d) | ∀ i, ω i ∈ Set.Icc (-M) M}))
    {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf_eq : ∀ x ∈ {x : EuclideanSpace ℝ (Fin d) | ∀ i, x i ∈ Set.Icc (0 : ℝ) 1},
      (f x : ℂ) =
        ∫ ω in {ω : EuclideanSpace ℝ (Fin d) | ∀ i, ω i ∈ Set.Icc (-M) M},
          F ω * K ⟪ω, x⟫_ℝ) :
    ∃ (ω : Fin ⌈1 / ε₀ ^ 2⌉₊ → EuclideanSpace ℝ (Fin d))
      (β w : Fin ⌈1 / ε₀ ^ 2⌉₊ → ℝ),
      (∀ j, ∀ i, ω j i ∈ Set.Icc (-M) M) ∧
      (∑ j, |w j| ≤
        ∫ ξ in {ξ : EuclideanSpace ℝ (Fin d) | ∀ i, ξ i ∈ Set.Icc (-M) M}, ‖F ξ‖) ∧
      Real.sqrt
        (∫ x in {x : EuclideanSpace ℝ (Fin d) | ∀ i, x i ∈ Set.Icc (0 : ℝ) 1},
          ((∑ j, w j * (Real.cos (β j) * (K ⟪ω j, x⟫_ℝ).re -
              Real.sin (β j) * (K ⟪ω j, x⟫_ℝ).im)) - f x) ^ 2) ≤
        2 * (∫ ξ in {ξ : EuclideanSpace ℝ (Fin d) | ∀ i, ξ i ∈ Set.Icc (-M) M}, ‖F ξ‖) *
          D_K * ε₀ := by
  let Ω : Set (EuclideanSpace ℝ (Fin d)) := {ξ | ∀ i, ξ i ∈ Set.Icc (-M) M}
  let B : Set (EuclideanSpace ℝ (Fin d)) := {x | ∀ i, x i ∈ Set.Icc (0 : ℝ) 1}
  let μΩ := volume.restrict Ω
  let μB := volume.restrict B
  let C_F : ℝ := ∫ ξ, ‖F ξ‖ ∂μΩ
  have hB_meas : MeasurableSet B := measurableSet_euclidBox d 0 1
  have hΩ_meas : MeasurableSet Ω := measurableSet_euclidBox d (-M) M
  have hvolB : volume B = 1 := by
    rw [volume_euclidBox]; simp
  have hvolΩ : volume Ω < ⊤ := by
    rw [volume_euclidBox]; exact ENNReal.pow_lt_top ENNReal.ofReal_lt_top
  let _ : IsFiniteMeasure μB := ⟨by simp [μB, hvolB]⟩
  let _ : IsFiniteMeasure μΩ := ⟨by simp [μΩ, hvolΩ]⟩
  have hμB_univ : μB.real Set.univ = 1 := by
    simp [Measure.real, μB, hvolB]
  obtain ⟨hf_cont, hf_bd, hslice_int⟩ :=
    bandlimited_continuousOn_and_bound hM hDK.le hK_cont hK_bd F hf_eq
  have hCF_nonneg : 0 ≤ C_F := integral_nonneg fun _ ↦ norm_nonneg _
  rcases eq_or_lt_of_le hCF_nonneg with hCF0 | hCF_pos
  · refine ⟨fun _ ↦ 0, fun _ ↦ 0, fun _ ↦ 0,
      fun _ _ ↦ ⟨by simp [hM.le], by simp [hM.le]⟩, ?_, ?_⟩
    · rw [show (∑ _j : Fin ⌈1 / ε₀ ^ 2⌉₊, |(0 : ℝ)|) = 0 by simp]
      exact hCF_nonneg
    · have hf_zero : ∀ x ∈ B, f x = 0 := fun x hx ↦
        abs_nonpos_iff.mp ((hf_bd x hx).trans_eq (by
          change C_F * D_K = 0
          rw [← hCF0, zero_mul]))
      have hint0 : ∫ x in B, ((∑ j : Fin ⌈1 / ε₀ ^ 2⌉₊, (0 : ℝ) *
          (Real.cos 0 * (K ⟪(0 : EuclideanSpace ℝ (Fin d)), x⟫_ℝ).re -
            Real.sin 0 * (K ⟪(0 : EuclideanSpace ℝ (Fin d)), x⟫_ℝ).im)) - f x) ^ 2 = 0 := by
        refine setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦ ?_
        simp [hf_zero x hx]
      rw [hint0, Real.sqrt_zero]
      exact mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hCF_nonneg) hDK.le) hε₀.le
  · have hf_lp : MemLp f 2 μB := by
      refine MemLp.of_bound (hf_cont.aestronglyMeasurable hB_meas) (C_F * D_K) ?_
      filter_upwards [ae_restrict_mem hB_meas] with x hx
      rw [Real.norm_eq_abs]
      exact hf_bd x hx
    let atomFun (γ β : ℝ) (ξ : EuclideanSpace ℝ (Fin d)) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
      γ * (Real.cos β * (K ⟪ξ, x⟫_ℝ).re - Real.sin β * (K ⟪ξ, x⟫_ℝ).im)
    have hatom_lp : ∀ (γ β : ℝ) {ξ : EuclideanSpace ℝ (Fin d)}, ξ ∈ Ω →
        MemLp (atomFun γ β ξ) 2 μB := by
      intro γ β ξ hξ
      have hcontK : ContinuousOn (fun x : EuclideanSpace ℝ (Fin d) ↦ K ⟪ξ, x⟫_ℝ) B :=
        hK_cont.comp (Continuous.inner continuous_const continuous_id).continuousOn
          (fun x hx ↦ inner_mem_Icc_of_box hM.le hξ hx)
      have hcontA : ContinuousOn (atomFun γ β ξ) B :=
        continuousOn_const.mul
          ((continuousOn_const.mul (Complex.continuous_re.comp_continuousOn hcontK)).sub
            (continuousOn_const.mul (Complex.continuous_im.comp_continuousOn hcontK)))
      refine MemLp.of_bound (hcontA.aestronglyMeasurable hB_meas) (|γ| * D_K) ?_
      filter_upwards [ae_restrict_mem hB_meas] with x hx
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul_of_nonneg_left
        ((abs_cos_re_sub_sin_im_le β _).trans (hK_bd _ (inner_mem_Icc_of_box hM.le hξ hx)))
        (abs_nonneg γ)
    let Q : Set (Lp ℝ 2 μB) :=
      {q | ∃ (γ β : ℝ) (ξ : EuclideanSpace ℝ (Fin d)) (hξ : ξ ∈ Ω),
        |γ| ≤ C_F ∧ q = (hatom_lp γ β hξ).toLp (atomFun γ β ξ)}
    have hQ_bd : ∀ q ∈ Q, ‖q‖ ≤ C_F * D_K := by
      rintro q ⟨γ, β, ξ, hξ, hγ, rfl⟩
      rw [norm_toLp_eq_sqrt_integral_sq]
      have hbd_sq : ∫ x, (atomFun γ β ξ x) ^ 2 ∂μB ≤ (C_F * D_K) ^ 2 := by
        calc ∫ x, (atomFun γ β ξ x) ^ 2 ∂μB
            ≤ ∫ _x, (C_F * D_K) ^ 2 ∂μB := by
              refine integral_mono_ae ((hatom_lp γ β hξ).integrable_sq) (integrable_const _) ?_
              filter_upwards [ae_restrict_mem hB_meas] with x hx
              have h1 : |atomFun γ β ξ x| ≤ C_F * D_K := by
                dsimp only [atomFun]
                rw [abs_mul]
                exact mul_le_mul hγ
                  ((abs_cos_re_sub_sin_im_le β _).trans
                    (hK_bd _ (inner_mem_Icc_of_box hM.le hξ hx)))
                  (abs_nonneg _) hCF_pos.le
              have hCFD_nn : 0 ≤ C_F * D_K := mul_nonneg hCF_pos.le hDK.le
              exact sq_le_sq.mpr (by rwa [abs_of_nonneg hCFD_nn])
          _ = (C_F * D_K) ^ 2 := by rw [integral_const, hμB_univ, one_smul]
      exact (Real.sqrt_le_sqrt hbd_sq).trans_eq (Real.sqrt_sq (mul_nonneg hCF_pos.le hDK.le))
    let u : Lp ℝ 2 μB := hf_lp.toLp f
    have hu_mem : u ∈ closure (convexHull ℝ Q) := by
      let C : Set (Lp ℝ 2 μB) := closure (convexHull ℝ Q)
      have h0Ω : (0 : EuclideanSpace ℝ (Fin d)) ∈ Ω := fun _ ↦ ⟨by simp [hM.le], by simp [hM.le]⟩
      have h0Q : (0 : Lp ℝ 2 μB) ∈ Q := by
        refine ⟨0, 0, 0, h0Ω, by simp [hCF_pos.le], ?_⟩
        have hzero : atomFun 0 0 0 = 0 := by ext x; simp [atomFun]
        simp [hzero]
      have hC_ne : C.Nonempty := ⟨0, subset_closure (subset_convexHull ℝ Q h0Q)⟩
      have hC_conv : Convex ℝ C := (convex_convexHull ℝ Q).closure
      obtain ⟨v, hv_mem, hv_min⟩ :=
        exists_norm_eq_iInf_of_complete_convex hC_ne isClosed_closure.isComplete hC_conv u
      have hv_inner : ∀ w ∈ C, ⟪u - v, w - v⟫_ℝ ≤ 0 :=
        (norm_eq_iInf_iff_real_inner_le_zero hC_conv hv_mem).mp hv_min
      let g : Lp ℝ 2 μB := u - v
      let S : ℝ := ⟪g, v⟫_ℝ
      have hg_le_S : ∀ q ∈ Q, ⟪g, q⟫_ℝ ≤ S := fun q hq ↦ by
        have h := hv_inner q (subset_closure (subset_convexHull ℝ Q hq))
        rw [inner_sub_right] at h
        linarith
      have hF_int : Integrable F μΩ := (Lp.memLp F).integrable one_le_two
      have hg_int : Integrable g μB := (Lp.memLp g).integrable one_le_two
      have hprod_int :
          Integrable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
            g p.1 * (F p.2 * K ⟪p.2, p.1⟫_ℝ).re) (μB.prod μΩ) := by
        have hK_prod_meas :
            AEStronglyMeasurable
              (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦ K ⟪p.2, p.1⟫_ℝ)
              (μB.prod μΩ) := by
          rw [Measure.prod_restrict]
          refine (hK_cont.comp
            (Continuous.inner continuous_snd continuous_fst).continuousOn ?_).aestronglyMeasurable
            (hB_meas.prod hΩ_meas)
          rintro ⟨x, ξ⟩ ⟨hx, hξ⟩
          exact inner_mem_Icc_of_box hM.le hξ hx
        have hmeas :
            AEStronglyMeasurable
              (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
                g p.1 * (F p.2 * K ⟪p.2, p.1⟫_ℝ).re) (μB.prod μΩ) :=
          (Lp.aestronglyMeasurable g).comp_fst.mul
            (Complex.continuous_re.comp_aestronglyMeasurable
              (((Lp.aestronglyMeasurable F).comp_snd).mul hK_prod_meas))
        refine ((hg_int.norm.mul_const D_K).mul_prod hF_int.norm).mono' hmeas ?_
        rw [Measure.prod_restrict]
        filter_upwards [ae_restrict_mem (hB_meas.prod hΩ_meas)] with p hp
        rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
        calc |g p.1| * |(F p.2 * K ⟪p.2, p.1⟫_ℝ).re|
            ≤ |g p.1| * ‖F p.2 * K ⟪p.2, p.1⟫_ℝ‖ :=
              mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm _) (abs_nonneg _)
          _ = |g p.1| * (‖F p.2‖ * ‖K ⟪p.2, p.1⟫_ℝ‖) := by rw [norm_mul]
          _ ≤ |g p.1| * (‖F p.2‖ * D_K) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left
                  (hK_bd _ (inner_mem_Icc_of_box hM.le hp.2 hp.1)) (norm_nonneg _))
                (abs_nonneg _)
          _ = |g p.1| * D_K * ‖F p.2‖ := by ring
      have hgu : ⟪g, u⟫_ℝ ≤ S := by
        have h1 : ⟪g, u⟫_ℝ = ∫ x, (∫ ξ, g x * (F ξ * K ⟪ξ, x⟫_ℝ).re ∂μΩ) ∂μB := by
          rw [L2.inner_def]
          refine integral_congr_ae ?_
          filter_upwards [hf_lp.coeFn_toLp, ae_restrict_mem hB_meas] with x hux hx
          rw [hux, RCLike.inner_apply, conj_trivial, mul_comm (f x) (g x)]
          have hre_f : f x = ∫ ξ, (F ξ * K ⟪ξ, x⟫_ℝ).re ∂μΩ := by
            have h := congrArg Complex.re (hf_eq x hx)
            change f x = Complex.reCLM (∫ ξ, F ξ * K ⟪ξ, x⟫_ℝ ∂μΩ) at h
            rw [← Complex.reCLM.integral_comp_comm (hslice_int x hx)] at h
            exact h
          rw [hre_f, ← integral_const_mul]
        rw [h1, MeasureTheory.integral_integral_swap hprod_int]
        have hω_le : ∀ ξ ∈ Ω,
            ∫ x, g x * (F ξ * K ⟪ξ, x⟫_ℝ).re ∂μB ≤ ‖F ξ‖ * (S / C_F) := by
          intro ξ hξ
          let β₀ : ℝ := (F ξ).arg
          have hpolar : ∀ x, (F ξ * K ⟪ξ, x⟫_ℝ).re =
              ‖F ξ‖ * (Real.cos β₀ * (K ⟪ξ, x⟫_ℝ).re - Real.sin β₀ * (K ⟪ξ, x⟫_ℝ).im) := by
            intro x
            conv_lhs => rw [← Complex.norm_mul_exp_arg_mul_I (F ξ)]
            rw [mul_assoc, Complex.re_ofReal_mul, Complex.mul_re,
              Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
          have hrew : (∫ x, g x * (F ξ * K ⟪ξ, x⟫_ℝ).re ∂μB) =
              ‖F ξ‖ * ∫ x, g x *
                (Real.cos β₀ * (K ⟪ξ, x⟫_ℝ).re - Real.sin β₀ * (K ⟪ξ, x⟫_ℝ).im) ∂μB := by
            simp_rw [hpolar, ← mul_assoc, mul_comm (g _) ‖F ξ‖, mul_assoc]
            exact integral_const_mul ‖F ξ‖ _
          have hq_mem : (hatom_lp C_F β₀ hξ).toLp (atomFun C_F β₀ ξ) ∈ Q :=
            ⟨C_F, β₀, ξ, hξ, by rw [abs_of_pos hCF_pos], rfl⟩
          have hq_le := hg_le_S _ hq_mem
          have hq_eq : ⟪g, (hatom_lp C_F β₀ hξ).toLp (atomFun C_F β₀ ξ)⟫_ℝ =
              C_F * ∫ x, g x *
                (Real.cos β₀ * (K ⟪ξ, x⟫_ℝ).re - Real.sin β₀ * (K ⟪ξ, x⟫_ℝ).im) ∂μB := by
            rw [L2.inner_def]
            have hcongr : ∫ x, inner ℝ (g x)
                (((hatom_lp C_F β₀ hξ).toLp (atomFun C_F β₀ ξ)) x) ∂μB =
                ∫ x, C_F * (g x *
                  (Real.cos β₀ * (K ⟪ξ, x⟫_ℝ).re - Real.sin β₀ * (K ⟪ξ, x⟫_ℝ).im)) ∂μB := by
              refine integral_congr_ae ?_
              filter_upwards [(hatom_lp C_F β₀ hξ).coeFn_toLp] with x hx
              rw [hx, RCLike.inner_apply, conj_trivial]
              dsimp only [atomFun]
              ring
            rw [hcongr, integral_const_mul]
          rw [hq_eq] at hq_le
          have hdiv : ∫ x, g x *
              (Real.cos β₀ * (K ⟪ξ, x⟫_ℝ).re - Real.sin β₀ * (K ⟪ξ, x⟫_ℝ).im) ∂μB ≤
              S / C_F := (le_div_iff₀ hCF_pos).mpr (by linarith)
          rw [hrew]
          exact mul_le_mul_of_nonneg_left hdiv (norm_nonneg _)
        calc ∫ ξ, (∫ x, g x * (F ξ * K ⟪ξ, x⟫_ℝ).re ∂μB) ∂μΩ
            ≤ ∫ ξ, ‖F ξ‖ * (S / C_F) ∂μΩ := by
              refine integral_mono_ae hprod_int.integral_prod_right (hF_int.norm.mul_const _) ?_
              filter_upwards [ae_restrict_mem hΩ_meas] with ξ hξ
              exact hω_le ξ hξ
          _ = C_F * (S / C_F) := integral_mul_const _ _
          _ = S := mul_div_cancel₀ S hCF_pos.ne'
      have hnorm0 : ‖g‖ ^ 2 ≤ 0 := by
        rw [← real_inner_self_eq_norm_sq]
        have hexp : ⟪g, g⟫_ℝ = ⟪g, u⟫_ℝ - S := inner_sub_right g u v
        linarith
      have hg0 : g = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hnorm0 (sq_nonneg _)))
      have huv : u = v := sub_eq_zero.mp hg0
      rwa [huv]
    let N : ℕ := ⌈1 / ε₀ ^ 2⌉₊
    have hN1 : 1 ≤ N := Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr (by positivity)).ne'
    have hb_pos : 0 < C_F * D_K := mul_pos hCF_pos hDK
    have hc_lt : (C_F * D_K) ^ 2 - ‖u‖ ^ 2 < (2 * C_F * D_K) ^ 2 := by
      nlinarith [sq_nonneg ‖u‖, sq_pos_of_pos hb_pos]
    obtain ⟨q, f_N, hqQ, hf_N_conv, hdist_sq⟩ :=
      InnerProductSpace.exists_convexHull_fin_dist_sq_le_of_mem_closure_convexHull
        hQ_bd hu_mem hN1 hc_lt
    obtain ⟨α, hα0, hα1, hα_sum⟩ := mem_convexHull_range_weights hf_N_conv
    let γ : Fin N → ℝ := fun j ↦ (hqQ j).choose
    let β : Fin N → ℝ := fun j ↦ (hqQ j).choose_spec.choose
    let ω : Fin N → EuclideanSpace ℝ (Fin d) := fun j ↦ (hqQ j).choose_spec.choose_spec.choose
    have hω : ∀ j, ω j ∈ Ω := fun j ↦ (hqQ j).choose_spec.choose_spec.choose_spec.1
    have hγ : ∀ j, |γ j| ≤ C_F := fun j ↦ (hqQ j).choose_spec.choose_spec.choose_spec.2.1
    have hq_eq : ∀ j, q j = (hatom_lp (γ j) (β j) (hω j)).toLp (atomFun (γ j) (β j) (ω j)) :=
      fun j ↦ (hqQ j).choose_spec.choose_spec.choose_spec.2.2
    let w : Fin N → ℝ := fun j ↦ α j * γ j
    refine ⟨ω, β, w, fun j i ↦ hω j i, ?_, ?_⟩
    · calc ∑ j : Fin N, |w j|
          = ∑ j : Fin N, α j * |γ j| := by
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [abs_mul, abs_of_nonneg (hα0 j)]
        _ ≤ ∑ j : Fin N, α j * C_F :=
            Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (hγ j) (hα0 j)
        _ = (∑ j : Fin N, α j) * C_F := (Finset.sum_mul _ _ _).symm
        _ = C_F := by rw [hα1, one_mul]
    · have hae_sum : ∀ᵐ x ∂μB,
          (f_N - u) x =
            (∑ j : Fin N, w j * (Real.cos (β j) * (K ⟪ω j, x⟫_ℝ).re -
              Real.sin (β j) * (K ⟪ω j, x⟫_ℝ).im)) - f x := by
        have hq_ae : ∀ j : Fin N, ∀ᵐ x ∂μB, q j x = atomFun (γ j) (β j) (ω j) x := fun j ↦ by
          rw [hq_eq j]
          exact (hatom_lp (γ j) (β j) (hω j)).coeFn_toLp
        rw [← Filter.eventually_all] at hq_ae
        filter_upwards [Lp.coeFn_sub f_N u,
          hα_sum ▸ lp_coeFn_sum Finset.univ α q,
          hf_lp.coeFn_toLp, hq_ae] with x hsub hcomb hu_ae hqa
        rw [Pi.sub_apply] at hsub
        rw [hsub, hcomb, hu_ae]
        congr 1
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [hqa j]
        dsimp only [w, atomFun]
        ring
      have hint_eq :
          ∫ x, ((∑ j : Fin N, w j * (Real.cos (β j) * (K ⟪ω j, x⟫_ℝ).re -
              Real.sin (β j) * (K ⟪ω j, x⟫_ℝ).im)) - f x) ^ 2 ∂μB =
            ‖f_N - u‖ ^ 2 := by
        rw [← real_inner_self_eq_norm_sq, L2.inner_def]
        refine integral_congr_ae ?_
        filter_upwards [hae_sum] with x hx
        rw [hx, RCLike.inner_apply, conj_trivial, pow_two]
      have hN_ge : 1 / ε₀ ^ 2 ≤ (N : ℝ) := Nat.le_ceil _
      have hsq_le : ‖f_N - u‖ ^ 2 ≤ (2 * C_F * D_K * ε₀) ^ 2 := by
        calc ‖f_N - u‖ ^ 2
            ≤ (2 * C_F * D_K) ^ 2 / (N : ℝ) := hdist_sq
          _ ≤ (2 * C_F * D_K) ^ 2 / (1 / ε₀ ^ 2) :=
              div_le_div_of_nonneg_left (by positivity) (by positivity) hN_ge
          _ = (2 * C_F * D_K * ε₀) ^ 2 := by field_simp [hε₀.ne']
      rw [hint_eq]
      exact (Real.sqrt_le_sqrt hsq_le).trans_eq (Real.sqrt_sq (by positivity))

/-- **Deep ReLU approximation of generalized bandlimited functions on `[0, 1]^d`**:
suppose `K : ℝ → ℂ` is bounded by `D_K ∈ (0, 1]` on `[-(d * M), d * M]` (`d ≥ 1`, `M > 0`) and
extends to a holomorphic function `F_ext` bounded by `C_K > 0` on
`Complex.scaledBernsteinEllipse (d * M) ρ` (`ρ > 2`). For any spectral weight
`F ∈ L^2([-M, M]^d; ℂ)` with `C_F = ∫_Ω ‖F‖`, any real-valued
`f(x) = ∫_Ω F(ω) K(⟪ω, x⟫_ℝ) dω` on `B = [0, 1]^d`, and any `ε ∈ (0, 1)`, there exists a ReLU
network `Φ : ANN` from `ℝ^d` to `ℝ^1` achieving `L^2(B)` error `≤ ε` with depth
`≤ 576 * (max 1 (log_2(C_F * C_K / ε)))^2` and hidden neuron count
`≤ 430848 * (C_F^2 / ε^2) * (max 1 (log_2(C_F * C_K / ε)))^2`. -/
theorem exists_ann_bandlimited_scaledBernsteinEllipse {d : ℕ} (hd : 1 ≤ d)
    {M ρ C_K D_K ε : ℝ}
    (hM : 0 < M) (hρ : 2 < ρ) (hCK : 0 < C_K) (hDK : 0 < D_K) (hDK1 : D_K ≤ 1)
    (hε : ε ∈ Set.Ioo (0 : ℝ) 1)
    {K : ℝ → ℂ} {F_ext : ℂ → ℂ}
    (hF_diff : DifferentiableOn ℂ F_ext (Complex.scaledBernsteinEllipse ((d : ℝ) * M) ρ))
    (hF_ext : ∀ t ∈ Set.Icc (-((d : ℝ) * M)) ((d : ℝ) * M), F_ext (t : ℂ) = K t)
    (hF_bound : ∀ z ∈ Complex.scaledBernsteinEllipse ((d : ℝ) * M) ρ, ‖F_ext z‖ ≤ C_K)
    (hK_bound : ∀ t ∈ Set.Icc (-((d : ℝ) * M)) ((d : ℝ) * M), ‖K t‖ ≤ D_K)
    (F : Lp ℂ 2 (volume.restrict {ω : EuclideanSpace ℝ (Fin d) | ∀ i, ω i ∈ Set.Icc (-M) M}))
    {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf_eq : ∀ x ∈ {x : EuclideanSpace ℝ (Fin d) | ∀ i, x i ∈ Set.Icc (0 : ℝ) 1},
      (f x : ℂ) =
        ∫ ω in {ω : EuclideanSpace ℝ (Fin d) | ∀ i, ω i ∈ Set.Icc (-M) M},
          F ω * K ⟪ω, x⟫_ℝ) :
    ∃ (Φ : ANN) (hin : Φ.inDim = d) (hout : Φ.outDim = 1),
      Real.sqrt
        (∫ x in {x : EuclideanSpace ℝ (Fin d) | ∀ i, x i ∈ Set.Icc (0 : ℝ) 1},
          (Φ.realizeEuclidScalar relu hin hout x - f x) ^ 2) ≤ ε ∧
      (Φ.length : ℝ) ≤
        576 *
          (max 1
            (Real.logb 2
              ((∫ ω in {ω : EuclideanSpace ℝ (Fin d) | ∀ i, ω i ∈ Set.Icc (-M) M}, ‖F ω‖) *
                C_K / ε))) ^ 2 ∧
      (Φ.neuronCount : ℝ) ≤
        430848 *
          ((∫ ω in {ω : EuclideanSpace ℝ (Fin d) | ∀ i, ω i ∈ Set.Icc (-M) M}, ‖F ω‖) ^ 2 /
            ε ^ 2) *
          (max 1
            (Real.logb 2
              ((∫ ω in {ω : EuclideanSpace ℝ (Fin d) | ∀ i, ω i ∈ Set.Icc (-M) M}, ‖F ω‖) *
                C_K / ε))) ^ 2 := by
  let Ω : Set (EuclideanSpace ℝ (Fin d)) := {ω | ∀ i, ω i ∈ Set.Icc (-M) M}
  let B : Set (EuclideanSpace ℝ (Fin d)) := {x | ∀ i, x i ∈ Set.Icc (0 : ℝ) 1}
  let μB := volume.restrict B
  let M' : ℝ := (d : ℝ) * M
  have hd_pos : (0 : ℝ) < d := by exact_mod_cast hd
  have hM'_pos : 0 < M' := mul_pos hd_pos hM
  have hε0 : 0 < ε := hε.1
  let C_F : ℝ := ∫ ω in Ω, ‖F ω‖
  let Λ : ℝ := max 1 (Real.logb 2 (C_F * C_K / ε))
  have hΛ1 : 1 ≤ Λ := le_max_left 1 _
  have hK_cont : ContinuousOn K (Set.Icc (-M') M') := by
    have hsub := Complex.ofReal_Icc_subset_scaledBernsteinEllipse hM'_pos (by linarith : 1 < ρ)
    exact (hF_diff.continuousOn.comp Complex.continuous_ofReal.continuousOn
      fun t ht ↦ hsub ⟨t, ht, rfl⟩).congr fun t ht ↦ (hF_ext t ht).symm
  have hB_meas : MeasurableSet B := measurableSet_euclidBox d 0 1
  have hvolB : volume B = 1 := by rw [volume_euclidBox]; simp
  let _ : IsFiniteMeasure μB := ⟨by simp [μB, hvolB]⟩
  have hμB_univ : μB.real Set.univ = 1 := by simp [Measure.real, μB, hvolB]
  obtain ⟨hf_cont, hf_bd, _⟩ :=
    bandlimited_continuousOn_and_bound hM hDK.le hK_cont hK_bound F hf_eq
  have hf_lp : MemLp f 2 μB := by
    refine MemLp.of_bound (hf_cont.aestronglyMeasurable hB_meas) (C_F * D_K) ?_
    filter_upwards [ae_restrict_mem hB_meas] with x hx
    rw [Real.norm_eq_abs]
    exact hf_bd x hx
  by_cases hCF_le : C_F ≤ ε
  · let L₀ : AffineLayer d 1 := ⟨0, 0⟩
    let Φ₀ : ANN := ANN.single L₀
    refine ⟨Φ₀, ANN.inDim_single L₀, ANN.outDim_single L₀, ?_, ?_, ?_⟩
    · have hCF_nn : 0 ≤ C_F := integral_nonneg fun _ ↦ norm_nonneg _
      have heval0 : ∀ x : EuclideanSpace ℝ (Fin d),
          Φ₀.realizeEuclidScalar relu (ANN.inDim_single L₀) (ANN.outDim_single L₀) x = 0 :=
        fun x ↦ by
          rw [ANN.realizeEuclidScalar_apply, ANN.realizeAt_apply]
          dsimp only [Φ₀]
          simp [L₀, ANN.realize_single, AffineLayer.eval_apply]
      simp_rw [heval0, zero_sub, neg_sq]
      have hint_le : ∫ x, (f x) ^ 2 ∂μB ≤ ε ^ 2 := by
        calc ∫ x, (f x) ^ 2 ∂μB
            ≤ ∫ _x, ε ^ 2 ∂μB := by
              refine integral_mono_ae hf_lp.integrable_sq (integrable_const _) ?_
              filter_upwards [ae_restrict_mem hB_meas] with x hx
              have hfx : |f x| ≤ ε :=
                (hf_bd x hx).trans ((mul_le_of_le_one_right hCF_nn hDK1).trans hCF_le)
              exact sq_le_sq.mpr (by rwa [abs_of_pos hε0])
          _ = ε ^ 2 := by rw [integral_const, hμB_univ, one_smul]
      exact (Real.sqrt_le_sqrt hint_le).trans_eq (Real.sqrt_sq hε0.le)
    · have hlen0 : Φ₀.length = 1 := rfl
      rw [hlen0, Nat.cast_one]
      nlinarith [sq_nonneg Λ]
    · have hnc0 : Φ₀.neuronCount = 0 := ANN.neuronCount_single _
      rw [hnc0, Nat.cast_zero]
      positivity
  · push Not at hCF_le
    have hCF_pos : 0 < C_F := hε0.trans hCF_le
    let ε₀ : ℝ := ε / (4 * C_F)
    have hε₀_pos : 0 < ε₀ := div_pos hε0 (by positivity)
    have hε₀_lt1 : ε₀ < 1 := (div_lt_one (by positivity)).mpr (by linarith)
    have hε₀_Ioo : ε₀ ∈ Set.Ioo (0 : ℝ) 1 := ⟨hε₀_pos, hε₀_lt1⟩
    obtain ⟨ω, β, w, hω, hw_sum, hdisc_err⟩ :=
      exists_finite_kernel_superposition_l2_unitCube hM hDK hε₀_pos hK_cont hK_bound F hf_eq
    let N : ℕ := ⌈1 / ε₀ ^ 2⌉₊
    have hN1 : 1 ≤ N := Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr (by positivity)).ne'
    have hdisc_half :
        Real.sqrt
          (∫ x in B,
            ((∑ j : Fin N, w j * (Real.cos (β j) * (K ⟪ω j, x⟫_ℝ).re -
                Real.sin (β j) * (K ⟪ω j, x⟫_ℝ).im)) - f x) ^ 2) ≤ ε / 2 := by
      have h2 : 2 * C_F * D_K * ε₀ ≤ ε / 2 := by
        have h1 : 2 * C_F * D_K * ε₀ ≤ 2 * C_F * 1 * ε₀ := by gcongr
        have heq : 2 * C_F * 1 * ε₀ = ε / 2 := by
          dsimp only [ε₀]; field_simp [hCF_pos.ne']; ring
        linarith
      exact hdisc_err.trans h2
    obtain ⟨Φ_re, hin_re, hout_re, herr_re, _, hlen_re, hnc_re⟩ :=
      exists_ann_analytic_scaledBernsteinEllipse hM'_pos hρ hCK hε₀_Ioo
        (K := fun t ↦ (K t).re) (F := Complex.schwarzRePart F_ext)
        (Complex.differentiableOn_schwarzRePart_scaledBernsteinEllipse hF_diff)
        (fun t ht ↦ by rw [Complex.schwarzRePart_ofReal, hF_ext t ht])
        (fun z hz ↦ Complex.norm_schwarzRePart_le_of_scaledBernsteinEllipse hF_bound hz)
    obtain ⟨Φ_im, hin_im, hout_im, herr_im, _, hlen_im, hnc_im⟩ :=
      exists_ann_analytic_scaledBernsteinEllipse hM'_pos hρ hCK hε₀_Ioo
        (K := fun t ↦ (K t).im) (F := Complex.schwarzImPart F_ext)
        (Complex.differentiableOn_schwarzImPart_scaledBernsteinEllipse hF_diff)
        (fun t ht ↦ by rw [Complex.schwarzImPart_ofReal, hF_ext t ht])
        (fun z hz ↦ Complex.norm_schwarzImPart_le_of_scaledBernsteinEllipse hF_bound hz)
    let dotMat (j : Fin N) : Matrix (Fin 1) (Fin d) ℝ := Matrix.of fun _ i ↦ ω j i
    let branchRe (j : Fin N) : ANN :=
      Φ_re.comp (ANN.matrixANN (dotMat j)) (hin_re.trans (ANN.outDim_matrixANN _).symm)
    let branchIm (j : Fin N) : ANN :=
      Φ_im.comp (ANN.matrixANN (dotMat j)) (hin_im.trans (ANN.outDim_matrixANN _).symm)
    let Ψ : Fin (2 * N) → ANN := fun k ↦
      if hk : k.val < N then branchRe ⟨k.val, hk⟩ else branchIm ⟨k.val - N, by omega⟩
    let coeff : Fin (2 * N) → ℝ := fun k ↦
      if hk : k.val < N then w ⟨k.val, hk⟩ * Real.cos (β ⟨k.val, hk⟩)
      else -(w ⟨k.val - N, by omega⟩ * Real.sin (β ⟨k.val - N, by omega⟩))
    have hinΨ : ∀ k, (Ψ k).inDim = d := fun k ↦ by
      dsimp only [Ψ]; split_ifs <;> simp [branchRe, branchIm]
    have houtΨ : ∀ k, (Ψ k).outDim = 1 := fun k ↦ by
      dsimp only [Ψ]; split_ifs <;> simp [branchRe, branchIm, hout_re, hout_im]
    let Φ : ANN := ANN.linearCombRelu 1 d coeff Ψ hinΨ houtΨ
    have hΛ₁_le : max 1 (Real.logb 2 (C_K / ε₀)) ≤ 3 * Λ := by
      refine max_le (by linarith) ?_
      have hdiv_eq : C_K / ε₀ = 4 * (C_F * C_K / ε) := by
        dsimp only [ε₀]; field_simp [hCF_pos.ne', hε0.ne']
      have hXpos : 0 < C_F * C_K / ε := by positivity
      have hlog4 : Real.logb 2 4 = 2 := by
        have h4 : (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) := by norm_num
        rw [h4, Real.logb_pow, Real.logb_self_eq_one one_lt_two]
        norm_num
      rw [hdiv_eq, Real.logb_mul (by norm_num) hXpos.ne', hlog4]
      have hleΛ : Real.logb 2 (C_F * C_K / ε) ≤ Λ := le_max_right 1 _
      linarith
    have hlen_re576 : (Φ_re.length : ℝ) ≤ 576 * Λ ^ 2 := by
      calc (Φ_re.length : ℝ)
          ≤ 64 * (max 1 (Real.logb 2 (C_K / ε₀))) ^ 2 := hlen_re
        _ ≤ 64 * (3 * Λ) ^ 2 :=
            mul_le_mul_of_nonneg_left
              (pow_le_pow_left₀ (by positivity) hΛ₁_le 2) (by norm_num)
        _ = 576 * Λ ^ 2 := by ring
    have hlen_im576 : (Φ_im.length : ℝ) ≤ 576 * Λ ^ 2 := by
      calc (Φ_im.length : ℝ)
          ≤ 64 * (max 1 (Real.logb 2 (C_K / ε₀))) ^ 2 := hlen_im
        _ ≤ 64 * (3 * Λ) ^ 2 :=
            mul_le_mul_of_nonneg_left
              (pow_le_pow_left₀ (by positivity) hΛ₁_le 2) (by norm_num)
        _ = 576 * Λ ^ 2 := by ring
    have hΨ_len_le : ∀ k : Fin (2 * N), ((Ψ k).length : ℝ) ≤ 576 * Λ ^ 2 := fun k ↦ by
      dsimp only [Ψ]; split_ifs with hk
      · have h1 : (branchRe ⟨k.val, hk⟩).length = Φ_re.length := by
          simp [branchRe]
        rwa [h1]
      · have h1 : (branchIm ⟨k.val - N, by omega⟩).length = Φ_im.length := by
          simp [branchIm]
        rwa [h1]
    have hΦ_len_le : (Φ.length : ℝ) ≤ 576 * Λ ^ 2 := by
      have h1 : Φ.length = max 1 (Finset.univ.sup (fun k : Fin (2 * N) ↦ (Ψ k).length)) :=
        ANN.length_linearCombRelu 1 d coeff Ψ hinΨ houtΨ
      rw [h1, Nat.cast_max, Nat.cast_one]
      refine max_le (by nlinarith [sq_nonneg Λ]) ?_
      have hsup : (Finset.univ.sup (fun k : Fin (2 * N) ↦ (Ψ k).length) : ℕ) ≤
          Nat.floor (576 * Λ ^ 2) := by
        refine Finset.sup_le fun k _ ↦ ?_
        exact Nat.le_floor (hΨ_len_le k)
      exact (Nat.cast_le.mpr hsup).trans (Nat.floor_le (by positivity))
    refine ⟨Φ, ANN.inDim_linearCombRelu 1 d coeff Ψ hinΨ houtΨ,
      ANN.outDim_linearCombRelu 1 d coeff Ψ hinΨ houtΨ, ?_, hΦ_len_le, ?_⟩
    · let f_disc : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦
        ∑ j : Fin N, w j * (Real.cos (β j) * (K ⟪ω j, x⟫_ℝ).re -
          Real.sin (β j) * (K ⟪ω j, x⟫_ℝ).im)
      let g_ann : EuclideanSpace ℝ (Fin d) → ℝ :=
        Φ.realizeEuclidScalar relu (ANN.inDim_linearCombRelu 1 d coeff Ψ hinΨ houtΨ)
          (ANN.outDim_linearCombRelu 1 d coeff Ψ hinΨ houtΨ)
      have hdot_eval : ∀ (j : Fin N) (x : EuclideanSpace ℝ (Fin d)),
          (dotMat j).mulVec x.ofLp = ![⟪ω j, x⟫_ℝ] := fun j x ↦ by
        ext r; fin_cases r
        simp only [dotMat, Matrix.mulVec, dotProduct, Matrix.of_apply,
          PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
        exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
      have hbranchRe_eval : ∀ (j : Fin N) (x : EuclideanSpace ℝ (Fin d)),
          (branchRe j).realizeAt (m := d) (n := 1) relu
            (by simp [branchRe]) (by simp [branchRe, hout_re])
            x.ofLp 0 = Φ_re.realizeAt relu hin_re hout_re ![⟪ω j, x⟫_ℝ] 0 := fun j x ↦ by
        have hcomp := ANN.realizeAt_comp Φ_re (ANN.matrixANN (dotMat j))
          (hin_re.trans (ANN.outDim_matrixANN _).symm) relu
          (ANN.inDim_matrixANN (dotMat j)) (ANN.outDim_matrixANN (dotMat j))
          hin_re hout_re x.ofLp
        have hmat : (ANN.matrixANN (dotMat j)).realizeAt relu (ANN.inDim_matrixANN (dotMat j))
            (ANN.outDim_matrixANN (dotMat j)) x.ofLp = ![⟪ω j, x⟫_ℝ] := by
          change (ANN.matrixANN (dotMat j)).realize relu x.ofLp = ![⟪ω j, x⟫_ℝ]
          rw [ANN.realize_matrixANN, hdot_eval j x]
        change ((Φ_re.comp (ANN.matrixANN (dotMat j)) _).realizeAt relu _ _ x.ofLp) 0 = _
        rw [hcomp, hmat]
      have hbranchIm_eval : ∀ (j : Fin N) (x : EuclideanSpace ℝ (Fin d)),
          (branchIm j).realizeAt (m := d) (n := 1) relu
            (by simp [branchIm]) (by simp [branchIm, hout_im])
            x.ofLp 0 = Φ_im.realizeAt relu hin_im hout_im ![⟪ω j, x⟫_ℝ] 0 := fun j x ↦ by
        have hcomp := ANN.realizeAt_comp Φ_im (ANN.matrixANN (dotMat j))
          (hin_im.trans (ANN.outDim_matrixANN _).symm) relu
          (ANN.inDim_matrixANN (dotMat j)) (ANN.outDim_matrixANN (dotMat j))
          hin_im hout_im x.ofLp
        have hmat : (ANN.matrixANN (dotMat j)).realizeAt relu (ANN.inDim_matrixANN (dotMat j))
            (ANN.outDim_matrixANN (dotMat j)) x.ofLp = ![⟪ω j, x⟫_ℝ] := by
          change (ANN.matrixANN (dotMat j)).realize relu x.ofLp = ![⟪ω j, x⟫_ℝ]
          rw [ANN.realize_matrixANN, hdot_eval j x]
        change ((Φ_im.comp (ANN.matrixANN (dotMat j)) _).realizeAt relu _ _ x.ofLp) 0 = _
        rw [hcomp, hmat]
      have hg_ann_eq : ∀ x : EuclideanSpace ℝ (Fin d),
          g_ann x = ∑ j : Fin N,
            (w j * Real.cos (β j) * Φ_re.realizeAt relu hin_re hout_re ![⟪ω j, x⟫_ℝ] 0 -
              w j * Real.sin (β j) * Φ_im.realizeAt relu hin_im hout_im ![⟪ω j, x⟫_ℝ] 0) := by
        intro x
        change Φ.realizeAt relu (ANN.inDim_linearCombRelu 1 d coeff Ψ hinΨ houtΨ)
          (ANN.outDim_linearCombRelu 1 d coeff Ψ hinΨ houtΨ) x.ofLp 0 = _
        have hlin : Φ.realizeAt relu (ANN.inDim_linearCombRelu 1 d coeff Ψ hinΨ houtΨ)
            (ANN.outDim_linearCombRelu 1 d coeff Ψ hinΨ houtΨ) x.ofLp =
            ∑ k : Fin (2 * N), coeff k • (Ψ k).realizeAt relu (hinΨ k) (houtΨ k) x.ofLp := by
          change (ANN.linearCombRelu 1 d coeff Ψ hinΨ houtΨ).realize relu x.ofLp = _
          exact ANN.realize_linearCombRelu 1 d coeff Ψ hinΨ houtΨ x.ofLp
        rw [hlin]
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        have hsplit : ∀ h : Fin (2 * N) → ℝ,
            ∑ k : Fin (2 * N), h k =
              (∑ j : Fin N, h ⟨j.val, by omega⟩) + ∑ j : Fin N, h ⟨N + j.val, by omega⟩ :=
                  fun h ↦ by
          have heq : 2 * N = N + N := Nat.two_mul N
          have hcomp : ∑ k : Fin (2 * N), h k = ∑ k : Fin (N + N), h (k.cast heq.symm) := by
            refine Fintype.sum_equiv (finCongr heq) _ _ fun k ↦ ?_
            rfl
          rw [hcomp, Fin.sum_univ_add]
          congr 1
        rw [hsplit, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        have hlt1 : j.val < N := j.isLt
        have hlt2 : ¬ (N + j.val < N) := by omega
        have hsubN : N + j.val - N = j.val := by omega
        have hrealize_eq : ∀ {Φ₁ Φ₂ : ANN} (heq : Φ₁ = Φ₂)
            (hi₁ : Φ₁.inDim = d) (ho₁ : Φ₁.outDim = 1)
            (hi₂ : Φ₂.inDim = d) (ho₂ : Φ₂.outDim = 1),
            Φ₁.realizeAt relu hi₁ ho₁ x.ofLp 0 = Φ₂.realizeAt relu hi₂ ho₂ x.ofLp 0 := by
          rintro Φ₁ _ rfl hi₁ ho₁ hi₂ ho₂; rfl
        have he1 : coeff ⟨j.val, by omega⟩ *
            (Ψ ⟨j.val, by omega⟩).realizeAt relu (hinΨ _) (houtΨ _) x.ofLp 0 =
            w j * Real.cos (β j) * Φ_re.realizeAt relu hin_re hout_re ![⟪ω j, x⟫_ℝ] 0 := by
          have hc : coeff ⟨j.val, by omega⟩ = w j * Real.cos (β j) := by
            dsimp only [coeff]; simp [hlt1]
          have hd' : Ψ ⟨j.val, by omega⟩ = branchRe j := by
            dsimp only [Ψ]; simp [hlt1]
          have hψ : (Ψ ⟨j.val, by omega⟩).realizeAt relu (hinΨ _) (houtΨ _) x.ofLp 0 =
              (branchRe j).realizeAt (m := d) (n := 1) relu
                (by simp [branchRe]) (by simp [branchRe, hout_re]) x.ofLp 0 :=
            hrealize_eq hd' _ _ _ _
          rw [hc, hψ, hbranchRe_eval j x]
        have he2 : coeff ⟨N + j.val, by omega⟩ *
            (Ψ ⟨N + j.val, by omega⟩).realizeAt relu (hinΨ _) (houtΨ _) x.ofLp 0 =
            -(w j * Real.sin (β j) * Φ_im.realizeAt relu hin_im hout_im ![⟪ω j, x⟫_ℝ] 0) := by
          have hc : coeff ⟨N + j.val, by omega⟩ = -(w j * Real.sin (β j)) := by
            dsimp only [coeff]; simp [hlt2, hsubN]
          have hd' : Ψ ⟨N + j.val, by omega⟩ = branchIm j := by
            dsimp only [Ψ]; simp [hlt2, hsubN]
          have hψ : (Ψ ⟨N + j.val, by omega⟩).realizeAt relu (hinΨ _) (houtΨ _) x.ofLp 0 =
              (branchIm j).realizeAt (m := d) (n := 1) relu
                (by simp [branchIm]) (by simp [branchIm, hout_im]) x.ofLp 0 :=
            hrealize_eq hd' _ _ _ _
          rw [hc, hψ, hbranchIm_eval j x]
          ring
        rw [he1, he2, sub_eq_add_neg]
      have hpt_err : ∀ x ∈ B, |g_ann x - f_disc x| ≤ ε / 2 := by
        intro x hx
        rw [hg_ann_eq x]
        dsimp only [f_disc]
        rw [← Finset.sum_sub_distrib]
        calc |∑ j : Fin N,
              ((w j * Real.cos (β j) * Φ_re.realizeAt relu hin_re hout_re ![⟪ω j, x⟫_ℝ] 0 -
                  w j * Real.sin (β j) * Φ_im.realizeAt relu hin_im hout_im ![⟪ω j, x⟫_ℝ] 0) -
                w j * (Real.cos (β j) * (K ⟪ω j, x⟫_ℝ).re -
                  Real.sin (β j) * (K ⟪ω j, x⟫_ℝ).im))|
            ≤ ∑ j : Fin N, |w j| * (2 * ε₀) := by
              refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
              have ht : ⟪ω j, x⟫_ℝ ∈ Set.Icc (-M') M' :=
                inner_mem_Icc_of_box hM.le (hω j) hx
              have hre_j := herr_re ⟪ω j, x⟫_ℝ ht
              have him_j := herr_im ⟪ω j, x⟫_ℝ ht
              have hrew :
                  (w j * Real.cos (β j) * Φ_re.realizeAt relu hin_re hout_re ![⟪ω j, x⟫_ℝ] 0 -
                      w j * Real.sin (β j) * Φ_im.realizeAt relu hin_im hout_im ![⟪ω j, x⟫_ℝ] 0) -
                    w j * (Real.cos (β j) * (K ⟪ω j, x⟫_ℝ).re -
                      Real.sin (β j) * (K ⟪ω j, x⟫_ℝ).im) =
                  w j * (Real.cos (β j) *
                      (Φ_re.realizeAt relu hin_re hout_re ![⟪ω j, x⟫_ℝ] 0 - (K ⟪ω j, x⟫_ℝ).re) -
                    Real.sin (β j) *
                      (Φ_im.realizeAt relu hin_im hout_im ![⟪ω j, x⟫_ℝ] 0 -
                        (K ⟪ω j, x⟫_ℝ).im)) := by ring
              rw [hrew, abs_mul]
              refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
              have htri := abs_sub (Real.cos (β j) *
                  (Φ_re.realizeAt relu hin_re hout_re ![⟪ω j, x⟫_ℝ] 0 - (K ⟪ω j, x⟫_ℝ).re))
                (Real.sin (β j) *
                  (Φ_im.realizeAt relu hin_im hout_im ![⟪ω j, x⟫_ℝ] 0 - (K ⟪ω j, x⟫_ℝ).im))
              rw [abs_mul, abs_mul] at htri
              have hc1 : |Real.cos (β j)| *
                  |Φ_re.realizeAt relu hin_re hout_re ![⟪ω j, x⟫_ℝ] 0 - (K ⟪ω j, x⟫_ℝ).re| ≤
                  1 * ε₀ := mul_le_mul (Real.abs_cos_le_one _) hre_j (abs_nonneg _) zero_le_one
              have hs1 : |Real.sin (β j)| *
                  |Φ_im.realizeAt relu hin_im hout_im ![⟪ω j, x⟫_ℝ] 0 - (K ⟪ω j, x⟫_ℝ).im| ≤
                  1 * ε₀ := mul_le_mul (Real.abs_sin_le_one _) him_j (abs_nonneg _) zero_le_one
              linarith
          _ = (∑ j : Fin N, |w j|) * (2 * ε₀) := (Finset.sum_mul _ _ _).symm
          _ ≤ C_F * (2 * ε₀) := mul_le_mul_of_nonneg_right hw_sum (by positivity)
          _ = ε / 2 := by dsimp only [ε₀]; field_simp [hCF_pos.ne']; ring
      have hg_cont : Continuous g_ann :=
        ANN.continuous_realizeEuclidScalar Φ continuous_relu _ _
      have hg_bd : ∃ Cg : ℝ, ∀ x ∈ B, |g_ann x| ≤ Cg := by
        refine ⟨ε / 2 + C_F * D_K, fun x hx ↦ ?_⟩
        have hfd : |f_disc x| ≤ C_F * D_K := by
          calc |f_disc x|
              ≤ ∑ j : Fin N, |w j| * D_K := by
                refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
                rw [abs_mul]
                exact mul_le_mul_of_nonneg_left
                  ((abs_cos_re_sub_sin_im_le _ _).trans
                    (hK_bound _ (inner_mem_Icc_of_box hM.le (hω j) hx))) (abs_nonneg _)
            _ = (∑ j : Fin N, |w j|) * D_K := (Finset.sum_mul _ _ _).symm
            _ ≤ C_F * D_K := mul_le_mul_of_nonneg_right hw_sum hDK.le
        have htri := abs_add_le (g_ann x - f_disc x) (f_disc x)
        rw [sub_add_cancel] at htri
        linarith [hpt_err x hx]
      obtain ⟨Cg, hCg⟩ := hg_bd
      have hg_lp : MemLp g_ann 2 μB := by
        refine MemLp.of_bound (hg_cont.continuousOn.aestronglyMeasurable hB_meas) Cg ?_
        filter_upwards [ae_restrict_mem hB_meas] with x hx
        simpa [Real.norm_eq_abs] using hCg x hx
      have hfdisc_cont : ContinuousOn f_disc B := by
        refine continuousOn_finsetSum _ fun j _ ↦ continuousOn_const.mul ?_
        have hcontK : ContinuousOn (fun x : EuclideanSpace ℝ (Fin d) ↦ K ⟪ω j, x⟫_ℝ) B :=
          hK_cont.comp (Continuous.inner continuous_const continuous_id).continuousOn
            (fun x hx ↦ inner_mem_Icc_of_box hM.le (hω j) hx)
        exact (continuousOn_const.mul (Complex.continuous_re.comp_continuousOn hcontK)).sub
          (continuousOn_const.mul (Complex.continuous_im.comp_continuousOn hcontK))
      have hfdisc_lp : MemLp f_disc 2 μB := by
        refine MemLp.of_bound (hfdisc_cont.aestronglyMeasurable hB_meas) (C_F * D_K) ?_
        filter_upwards [ae_restrict_mem hB_meas] with x hx
        rw [Real.norm_eq_abs]
        calc |f_disc x|
            ≤ ∑ j : Fin N, |w j| * D_K := by
              refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
              rw [abs_mul]
              exact mul_le_mul_of_nonneg_left
                ((abs_cos_re_sub_sin_im_le _ _).trans
                  (hK_bound _ (inner_mem_Icc_of_box hM.le (hω j) hx))) (abs_nonneg _)
          _ = (∑ j : Fin N, |w j|) * D_K := (Finset.sum_mul _ _ _).symm
          _ ≤ C_F * D_K := mul_le_mul_of_nonneg_right hw_sum hDK.le
      have hnet_half : Real.sqrt (∫ x, (g_ann x - f_disc x) ^ 2 ∂μB) ≤ ε / 2 := by
        have hint : ∫ x, (g_ann x - f_disc x) ^ 2 ∂μB ≤ (ε / 2) ^ 2 := by
          calc ∫ x, (g_ann x - f_disc x) ^ 2 ∂μB
              ≤ ∫ _x, (ε / 2) ^ 2 ∂μB := by
                refine integral_mono_ae ((hg_lp.sub hfdisc_lp).integrable_sq)
                  (integrable_const _) ?_
                filter_upwards [ae_restrict_mem hB_meas] with x hx
                have hε_nn : 0 ≤ ε / 2 := div_nonneg hε0.le two_pos.le
                have habs : |g_ann x - f_disc x| ≤ |ε / 2| := by
                  simpa [abs_of_nonneg hε_nn] using hpt_err x hx
                exact sq_le_sq.mpr habs
            _ = (ε / 2) ^ 2 := by rw [integral_const, hμB_univ, one_smul]
        exact (Real.sqrt_le_sqrt hint).trans_eq (Real.sqrt_sq (by positivity))
      have htri_lp := norm_sub_le_norm_sub_add_norm_sub
        (hg_lp.toLp g_ann) (hfdisc_lp.toLp f_disc) (hf_lp.toLp f)
      rw [← MemLp.toLp_sub hg_lp hf_lp, ← MemLp.toLp_sub hg_lp hfdisc_lp,
        ← MemLp.toLp_sub hfdisc_lp hf_lp,
        norm_toLp_eq_sqrt_integral_sq, norm_toLp_eq_sqrt_integral_sq,
        norm_toLp_eq_sqrt_integral_sq] at htri_lp
      have htri_pi : Real.sqrt (∫ x, (g_ann x - f x) ^ 2 ∂μB) ≤
          Real.sqrt (∫ x, (g_ann x - f_disc x) ^ 2 ∂μB) +
            Real.sqrt (∫ x, (f_disc x - f x) ^ 2 ∂μB) := by
        simpa [Pi.sub_apply] using htri_lp
      exact htri_pi.trans (add_le_add hnet_half hdisc_half |>.trans_eq (add_halves ε))
    · have hnc_le := ANN.neuronCount_linearCombRelu_le 1 d coeff Ψ hinΨ houtΨ
      have hLmax_eq : max 1 (Finset.univ.sup (fun j : Fin (2 * N) ↦ (Ψ j).length)) = Φ.length :=
        (ANN.length_linearCombRelu 1 d coeff Ψ hinΨ houtΨ).symm
      rw [hLmax_eq] at hnc_le
      have hΨ_nc_le : ∀ k : Fin (2 * N), ((Ψ k).neuronCount : ℝ) ≤ 11520 * Λ ^ 2 := fun k ↦ by
        dsimp only [Ψ]; split_ifs with hk
        · have h1 : (branchRe ⟨k.val, hk⟩).neuronCount = Φ_re.neuronCount := by
            simp [branchRe, ANN.neuronCount_comp, ANN.matrixANN_def, ANN.affineANN_def]
          rw [h1]
          linarith
        · have h1 : (branchIm ⟨k.val - N, by omega⟩).neuronCount = Φ_im.neuronCount := by
            simp [branchIm, ANN.neuronCount_comp, ANN.matrixANN_def, ANN.affineANN_def]
          rw [h1]
          linarith
      have hcast_nc : (Φ.neuronCount : ℝ) ≤
          ∑ k : Fin (2 * N), (((Ψ k).neuronCount : ℝ) + 2 * (Φ.length : ℝ)) := by
        exact_mod_cast hnc_le
      have hsum_le : (Φ.neuronCount : ℝ) ≤ (2 * (N : ℝ)) * (12672 * Λ ^ 2) := by
        calc (Φ.neuronCount : ℝ)
            ≤ ∑ k : Fin (2 * N), (((Ψ k).neuronCount : ℝ) + 2 * (Φ.length : ℝ)) := hcast_nc
          _ ≤ ∑ _k : Fin (2 * N), (12672 * Λ ^ 2) := by
              refine Finset.sum_le_sum fun k _ ↦ ?_
              linarith [hΨ_nc_le k, hΦ_len_le]
          _ = (2 * (N : ℝ)) * (12672 * Λ ^ 2) := by
              simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
                Nat.cast_mul, Nat.cast_ofNat]
      have hN_le : (N : ℝ) ≤ 17 * (C_F ^ 2 / ε ^ 2) := by
        have h1 : 1 / ε₀ ^ 2 = 16 * (C_F ^ 2 / ε ^ 2) := by
          dsimp only [ε₀]; field_simp [hCF_pos.ne', hε0.ne']; ring
        have hgt1 : 1 < C_F ^ 2 / ε ^ 2 :=
          (one_lt_div (sq_pos_of_pos hε0)).mpr (pow_lt_pow_left₀ hCF_le hε0.le (by norm_num))
        have hceil : (N : ℝ) ≤ 1 / ε₀ ^ 2 + 1 := (Nat.ceil_lt_add_one (by positivity)).le
        linarith
      calc (Φ.neuronCount : ℝ)
          ≤ (2 * (N : ℝ)) * (12672 * Λ ^ 2) := hsum_le
        _ ≤ (2 * (17 * (C_F ^ 2 / ε ^ 2))) * (12672 * Λ ^ 2) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hN_le two_pos.le) (by positivity)
        _ = 430848 * (C_F ^ 2 / ε ^ 2) * Λ ^ 2 := by ring

/-- Zero-spectrum sharpness witness (`F = 0`): when the spectral density vanishes in
`L^2([-M, M]^d; ℂ)`, a single zero affine layer (`length = 1`, `neuronCount = 0`) realizes `f`
identically on `[0, 1]^d`. -/
theorem exists_ann_bandlimited_zero_spectral_exact (d : ℕ) (M : ℝ) (K : ℝ → ℂ)
    {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf_eq : ∀ x ∈ {x : EuclideanSpace ℝ (Fin d) | ∀ i, x i ∈ Set.Icc (0 : ℝ) 1},
      (f x : ℂ) =
        ∫ ω in {ω : EuclideanSpace ℝ (Fin d) | ∀ i, ω i ∈ Set.Icc (-M) M},
          ((0 : Lp ℂ 2
            (volume.restrict {ω : EuclideanSpace ℝ (Fin d) | ∀ i, ω i ∈ Set.Icc (-M) M})) ω) *
            K ⟪ω, x⟫_ℝ) :
    ∃ (Φ : ANN) (hin : Φ.inDim = d) (hout : Φ.outDim = 1),
      Φ.length = 1 ∧ Φ.neuronCount = 0 ∧
      ∀ x ∈ {x : EuclideanSpace ℝ (Fin d) | ∀ i, x i ∈ Set.Icc (0 : ℝ) 1},
        Φ.realizeEuclidScalar relu hin hout x = f x := by
  let L₀ : AffineLayer d 1 := ⟨0, 0⟩
  let Φ₀ : ANN := ANN.single L₀
  refine ⟨Φ₀, ANN.inDim_single L₀, ANN.outDim_single L₀, rfl, ANN.neuronCount_single _,
    fun x hx ↦ ?_⟩
  have hf0 : (f x : ℂ) = 0 := by
    rw [hf_eq x hx]
    refine integral_eq_zero_of_ae ?_
    filter_upwards [Lp.coeFn_zero ℂ 2 _] with ω hω
    rw [hω, Pi.zero_apply, zero_mul]
  have hfx : f x = 0 := Complex.ofReal_eq_zero.mp hf0
  dsimp only [Φ₀]
  rw [hfx, ANN.realizeEuclidScalar_apply, ANN.realizeAt_apply]
  simp [L₀, ANN.realize_single, AffineLayer.eval_apply]

end NeuralNetwork
