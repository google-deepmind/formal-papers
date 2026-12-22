module

public import PaperLib.NumericalAnalysis.NeuralNetwork.Defs
public import PaperLib.NumericalAnalysis.NeuralNetwork.SigmoidUniversal
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Calculus.BumpFunction.SmoothApprox
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Topology.ContinuousMap.StoneWeierstrass

/-!
# Pinkus Universal Approximation Theorem for Single-Hidden-Layer Neural Networks

This module formalizes Pinkus's universal approximation theorem (Pinkus, *Acta Numerica* 8
(1999), 143–195, Theorem 3.1) showing that single-hidden-layer feedforward neural networks with an
arbitrary continuous non-polynomial activation function `σ : ℝ → ℝ` are uniformly dense in
continuous functions on compact sets in one dimension, in arbitrary finite-dimensional Euclidean
spaces, and for vector-valued mappings.

## Main declarations

- **Canonical vector single-hidden-layer networks and Hadamard products
  (`namespace NeuralNetwork`)**:
  `NeuralNetwork.ANN.singleHiddenLayerVec`, `NeuralNetwork.ANN.singleHiddenLayerVec_def`,
  `NeuralNetwork.ANN.inDim_singleHiddenLayerVec`, `NeuralNetwork.ANN.outDim_singleHiddenLayerVec`,
  `NeuralNetwork.ANN.length_singleHiddenLayerVec`, `NeuralNetwork.ANN.dims_singleHiddenLayerVec`,
  `NeuralNetwork.ANN.realize_singleHiddenLayerVec`,
  `NeuralNetwork.ANN.realize_singleHiddenLayerVec_apply`,
  `NeuralNetwork.hadamardVec`, `NeuralNetwork.hadamardVec_def`, `NeuralNetwork.hadamardVec_apply`.
- **Pinkus universal approximation theorems (`namespace NeuralNetwork`)**:
  `NeuralNetwork.exists_singleHiddenLayer1D_approx_Icc`,
  `NeuralNetwork.exists_singleHiddenLayer_approx_compact`,
  `NeuralNetwork.exists_singleHiddenLayerVec_approx_compact`,
  `NeuralNetwork.exists_hadamardSumVec_approx_compact`.
- **Polynomial activation sharpness witness (`namespace NeuralNetwork`)**:
  `NeuralNetwork.not_exists_singleHiddenLayer1D_poly_approx_Icc`.

## References

* Ziqian Li, Kang Liu, Lorenzo Liverani, Enrique Zuazua, *Universal Approximation of Dynamical
  Systems by Semi-Autonomous Neural ODEs and Applications*, arXiv:2407.17092 (2024) (source
  licensed under CC BY 4.0).
-/

@[expose] public section

open scoped BigOperators Convolution Matrix Topology
open MeasureTheory

namespace NeuralNetwork

/-! ### Vector Single-Hidden-Layer Networks and Hadamard Products -/

section VectorSingleHiddenLayer

namespace ANN

/-- Canonical vector-valued single-hidden-layer feedforward network (`ℝ^n → ℝ^N → ℝ^d`) with
hidden weight matrix `W₁`, hidden bias `b₁`, readout weight matrix `W₂`, and readout bias `b₂`. -/
def singleHiddenLayerVec {n N d : ℕ} (W₁ : Matrix (Fin N) (Fin n) ℝ) (b₁ : Fin N → ℝ)
    (W₂ : Matrix (Fin d) (Fin N) ℝ) (b₂ : Fin d → ℝ) : ANN :=
  ⟨n, d, ANNChain.cons ⟨W₁, b₁⟩ (ANNChain.single ⟨W₂, b₂⟩)⟩

lemma singleHiddenLayerVec_def {n N d : ℕ} (W₁ : Matrix (Fin N) (Fin n) ℝ) (b₁ : Fin N → ℝ)
    (W₂ : Matrix (Fin d) (Fin N) ℝ) (b₂ : Fin d → ℝ) :
    singleHiddenLayerVec W₁ b₁ W₂ b₂ =
      ⟨n, d, ANNChain.cons ⟨W₁, b₁⟩ (ANNChain.single ⟨W₂, b₂⟩)⟩ := rfl

@[simp, grind =] lemma inDim_singleHiddenLayerVec {n N d : ℕ} (W₁ : Matrix (Fin N) (Fin n) ℝ)
    (b₁ : Fin N → ℝ) (W₂ : Matrix (Fin d) (Fin N) ℝ) (b₂ : Fin d → ℝ) :
    (singleHiddenLayerVec W₁ b₁ W₂ b₂).inDim = n := rfl

@[simp, grind =] lemma outDim_singleHiddenLayerVec {n N d : ℕ} (W₁ : Matrix (Fin N) (Fin n) ℝ)
    (b₁ : Fin N → ℝ) (W₂ : Matrix (Fin d) (Fin N) ℝ) (b₂ : Fin d → ℝ) :
    (singleHiddenLayerVec W₁ b₁ W₂ b₂).outDim = d := rfl

@[simp, grind =] lemma length_singleHiddenLayerVec {n N d : ℕ} (W₁ : Matrix (Fin N) (Fin n) ℝ)
    (b₁ : Fin N → ℝ) (W₂ : Matrix (Fin d) (Fin N) ℝ) (b₂ : Fin d → ℝ) :
    (singleHiddenLayerVec W₁ b₁ W₂ b₂).length = 2 := rfl

@[simp, grind =] lemma dims_singleHiddenLayerVec {n N d : ℕ} (W₁ : Matrix (Fin N) (Fin n) ℝ)
    (b₁ : Fin N → ℝ) (W₂ : Matrix (Fin d) (Fin N) ℝ) (b₂ : Fin d → ℝ) :
    (singleHiddenLayerVec W₁ b₁ W₂ b₂).dims = [n, N, d] := rfl

/-- Coordinate realization of `ANN.singleHiddenLayerVec`. -/
@[simp, grind =]
theorem realize_singleHiddenLayerVec {n N d : ℕ} (W₁ : Matrix (Fin N) (Fin n) ℝ)
    (b₁ : Fin N → ℝ) (W₂ : Matrix (Fin d) (Fin N) ℝ) (b₂ : Fin d → ℝ)
    (a : ℝ → ℝ) (x : Fin n → ℝ) :
    (singleHiddenLayerVec W₁ b₁ W₂ b₂).realize a x =
      W₂.mulVec (multidimAct a (W₁.mulVec x + b₁)) + b₂ := rfl

/-- Entrywise coordinate realization of `ANN.singleHiddenLayerVec`. -/
@[simp, grind =]
theorem realize_singleHiddenLayerVec_apply {n N d : ℕ} (W₁ : Matrix (Fin N) (Fin n) ℝ)
    (b₁ : Fin N → ℝ) (W₂ : Matrix (Fin d) (Fin N) ℝ) (b₂ : Fin d → ℝ)
    (a : ℝ → ℝ) (x : Fin n → ℝ) (j : Fin d) :
    (singleHiddenLayerVec W₁ b₁ W₂ b₂).realize a x j =
      ∑ k : Fin N, W₂ j k * a ((W₁.mulVec x) k + b₁ k) + b₂ j := rfl

end ANN

/-- Entrywise (Hadamard) product of two coordinate vectors `u, v : Fin d → ℝ`. -/
def hadamardVec {d : ℕ} (u v : Fin d → ℝ) : Fin d → ℝ :=
  fun j ↦ u j * v j

lemma hadamardVec_def {d : ℕ} (u v : Fin d → ℝ) :
    hadamardVec u v = fun j ↦ u j * v j := rfl

@[simp, grind =]
lemma hadamardVec_apply {d : ℕ} (u v : Fin d → ℝ) (j : Fin d) :
    hadamardVec u v j = u j * v j := rfl

@[simp, grind =]
lemma hadamardVec_zero_left {d : ℕ} (v : Fin d → ℝ) :
    hadamardVec (0 : Fin d → ℝ) v = 0 := by
  ext j; simp

@[simp, grind =]
lemma hadamardVec_zero_right {d : ℕ} (u : Fin d → ℝ) :
    hadamardVec u (0 : Fin d → ℝ) = 0 := by
  ext j; simp

end VectorSingleHiddenLayer

/-! ### Polynomial Interpolation, Smooth Non-Polynomial Density, and Mollification -/

section PinkusHelpers

private noncomputable def lagrangeBasis (D i : ℕ) : Polynomial ℝ :=
  ∏ j ∈ (Finset.range (D + 1)).erase i,
    Polynomial.C (((i : ℝ) - (j : ℝ))⁻¹) * (Polynomial.X - Polynomial.C (j : ℝ))

private lemma natDegree_lagrangeBasis_le {D i : ℕ} (hi : i ∈ Finset.range (D + 1)) :
    (lagrangeBasis D i).natDegree ≤ D := by
  unfold lagrangeBasis
  refine (Polynomial.natDegree_prod_le _ _).trans ?_
  calc
    ∑ j ∈ (Finset.range (D + 1)).erase i,
        (Polynomial.C (((i : ℝ) - (j : ℝ))⁻¹) * (Polynomial.X - Polynomial.C (j : ℝ))).natDegree
      ≤ ∑ _j ∈ (Finset.range (D + 1)).erase i, 1 := by
        refine Finset.sum_le_sum fun j _ ↦ ?_
        refine (Polynomial.natDegree_mul_le).trans ?_
        simp only [Polynomial.natDegree_C, zero_add]
        exact (Polynomial.natDegree_X_sub_C (j : ℝ)).le
    _ = ((Finset.range (D + 1)).erase i).card := by simp
    _ = D := by rw [Finset.card_erase_of_mem hi, Finset.card_range]; omega

private lemma eval_lagrangeBasis_self {D i : ℕ} :
    (lagrangeBasis D i).eval (i : ℝ) = 1 := by
  unfold lagrangeBasis
  rw [Polynomial.eval_prod]
  refine Finset.prod_eq_one fun j hj ↦ ?_
  have hji : j ≠ i := Finset.ne_of_mem_erase hj
  have hne : (i : ℝ) - (j : ℝ) ≠ 0 :=
    sub_ne_zero.mpr (Nat.cast_inj.ne.mpr hji.symm)
  simp [hne]

private lemma eval_lagrangeBasis_of_ne {D i k : ℕ} (hk : k ∈ Finset.range (D + 1)) (hki : k ≠ i) :
    (lagrangeBasis D i).eval (k : ℝ) = 0 := by
  unfold lagrangeBasis
  rw [Polynomial.eval_prod]
  refine Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hki, hk⟩) ?_
  simp

private lemma poly_eq_sum_lagrangeBasis {D : ℕ} {p : Polynomial ℝ} (hp : p.natDegree ≤ D) :
    p = ∑ i ∈ Finset.range (D + 1), Polynomial.C (p.eval (i : ℝ)) * lagrangeBasis D i := by
  let q : Polynomial ℝ :=
    p - ∑ i ∈ Finset.range (D + 1), Polynomial.C (p.eval (i : ℝ)) * lagrangeBasis D i
  have hq_deg : q.natDegree ≤ D := by
    refine (Polynomial.natDegree_sub_le _ _).trans (max_le hp ?_)
    refine (Polynomial.natDegree_sum_le _ _).trans ?_
    rw [Finset.fold_max_le]
    refine ⟨Nat.zero_le D, fun i hi ↦ ?_⟩
    exact (Polynomial.natDegree_C_mul_le _ _).trans (natDegree_lagrangeBasis_le hi)
  have hq_eval : ∀ k ∈ Finset.range (D + 1), q.eval (k : ℝ) = 0 := by
    intro k hk
    have hev : (∑ i ∈ Finset.range (D + 1), Polynomial.C (p.eval (i : ℝ)) * lagrangeBasis D i).eval
        (k : ℝ) =
        ∑ i ∈ Finset.range (D + 1), p.eval (i : ℝ) * (lagrangeBasis D i).eval (k : ℝ) := by
      change Polynomial.evalRingHom (k : ℝ) _ = _
      rw [map_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp
    simp only [q, Polynomial.eval_sub, hev]
    rw [Finset.sum_eq_single k]
    · rw [eval_lagrangeBasis_self, mul_one, sub_self]
    · intro i _ hik
      rw [eval_lagrangeBasis_of_ne hk hik.symm, mul_zero]
    · intro hk'; exact False.elim (hk' hk)
  have hq_zero : q = 0 := by
    by_contra hq
    let S : Finset ℝ := (Finset.range (D + 1)).image (Nat.cast : ℕ → ℝ)
    have hS_sub : S.val ≤ q.roots := by
      rw [Multiset.le_iff_count]
      intro x
      by_cases hx : x ∈ S
      · obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hx
        have hcount : Multiset.count (k : ℝ) S.val = 1 :=
          Multiset.count_eq_one_of_mem S.nodup hx
        rw [hcount, Nat.succ_le_iff, Multiset.count_pos]
        exact (Polynomial.mem_roots hq).mpr (hq_eval k hk)
      · have hcount : Multiset.count x S.val = 0 := Multiset.count_eq_zero_of_notMem hx
        rw [hcount]
        exact Nat.zero_le _
    have hcard_le : S.card ≤ q.roots.card := Multiset.card_le_card hS_sub
    have hS_card : S.card = D + 1 := by
      rw [Finset.card_image_of_injective _ Nat.cast_injective, Finset.card_range]
    have hroots_le : q.roots.card ≤ D := (Polynomial.card_roots' q).trans hq_deg
    omega
  exact sub_eq_zero.mp hq_zero

private lemma contDiff_iteratedDeriv_infty {ψ : ℝ → ℝ} (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) :
    ∀ k : ℕ, ContDiff ℝ (⊤ : ℕ∞) (iteratedDeriv k ψ)
  | 0 => by simpa using hψ
  | k + 1 => by
    rw [iteratedDeriv_succ]
    exact (contDiff_infty_iff_deriv.mp (contDiff_iteratedDeriv_infty hψ k)).2

private lemma iteratedDeriv_pow_self (k : ℕ) (x : ℝ) :
    iteratedDeriv k (fun y : ℝ ↦ y ^ k) x = (k.factorial : ℝ) := by
  induction k generalizing x with
  | zero => simp
  | succ k ih =>
    rw [iteratedDeriv_succ']
    have hderiv : deriv (fun y : ℝ ↦ y ^ (k + 1)) =
        fun y : ℝ ↦ ((k + 1 : ℕ) : ℝ) * y ^ k := by
      ext y
      simp [Nat.cast_add, Nat.cast_one]
    rw [hderiv, iteratedDeriv_const_mul_field, ih, Nat.factorial_succ]
    push_cast
    ring

private lemma exists_polynomial_of_iteratedDeriv_eq_zero {ψ : ℝ → ℝ}
    (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) :
    ∀ {k : ℕ}, (∀ x : ℝ, iteratedDeriv k ψ x = 0) → ∃ p : Polynomial ℝ, ∀ x : ℝ, ψ x = p.eval x
  | 0, h0 => ⟨0, fun x ↦ by simpa using h0 x⟩
  | k + 1, hk => by
    have hdiff : Differentiable ℝ (iteratedDeriv k ψ) :=
      hψ.differentiable_iteratedDeriv k (WithTop.coe_lt_coe.mpr (ENat.natCast_lt_top k))
    have hconst : ∀ x : ℝ, iteratedDeriv k ψ x = iteratedDeriv k ψ 0 := by
      intro x
      refine is_const_of_deriv_eq_zero hdiff (fun y ↦ ?_) x 0
      rw [← iteratedDeriv_succ]
      exact hk y
    let c : ℝ := iteratedDeriv k ψ 0 / (k.factorial : ℝ)
    let ψ₁ : ℝ → ℝ := fun x ↦ ψ x - c * x ^ k
    have hψ₁ : ContDiff ℝ (⊤ : ℕ∞) ψ₁ := by fun_prop
    have hk₁ : ∀ x : ℝ, iteratedDeriv k ψ₁ x = 0 := by
      intro x
      have hpow_smooth : ContDiff ℝ (⊤ : ℕ∞) (fun y : ℝ ↦ c * y ^ k) := by fun_prop
      have hψ_k : ContDiffAt ℝ k ψ x :=
        (hψ.of_le (WithTop.coe_le_coe.mpr le_top)).contDiffAt
      have hpow_k : ContDiffAt ℝ k (fun y : ℝ ↦ c * y ^ k) x :=
        (hpow_smooth.of_le (WithTop.coe_le_coe.mpr le_top)).contDiffAt
      have hsub : iteratedDeriv k ψ₁ x =
          iteratedDeriv k ψ x - iteratedDeriv k (fun y : ℝ ↦ c * y ^ k) x :=
        iteratedDeriv_sub hψ_k hpow_k
      rw [hsub, iteratedDeriv_const_mul_field, iteratedDeriv_pow_self, hconst x]
      have hfac : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
      dsimp [c]
      field_simp [hfac]
      ring
    obtain ⟨q, hq⟩ := exists_polynomial_of_iteratedDeriv_eq_zero hψ₁ hk₁
    refine ⟨q + Polynomial.C c * Polynomial.X ^ k, fun x ↦ ?_⟩
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
      Polynomial.eval_X, ← hq x, ψ₁]
    ring

private lemma exists_iteratedDeriv_ne_zero_of_not_polynomial {ψ : ℝ → ℝ}
    (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) (hpoly : ¬ ∃ p : Polynomial ℝ, ∀ x : ℝ, ψ x = p.eval x) (k : ℕ) :
    ∃ θ : ℝ, iteratedDeriv k ψ θ ≠ 0 := by
  by_contra! h
  exact hpoly (exists_polynomial_of_iteratedDeriv_eq_zero hψ h)

private noncomputable def ridgeC (σ : ℝ → ℝ) (hσ : Continuous σ) (R w θ : ℝ) :
    C(Set.Icc (-R) R, ℝ) :=
  ⟨fun t ↦ σ (w * t.val + θ), by fun_prop⟩

private noncomputable def ridgeSpan (σ : ℝ → ℝ) (hσ : Continuous σ) (R : ℝ) :
    Submodule ℝ C(Set.Icc (-R) R, ℝ) :=
  Submodule.span ℝ {g | ∃ w θ, g = ridgeC σ hσ R w θ}

private noncomputable def monomC (R : ℝ) (k : ℕ) : C(Set.Icc (-R) R, ℝ) :=
  ⟨fun t ↦ t.val ^ k, by fun_prop⟩

private lemma iteratedDeriv_ridge_mem_ridgeSpan_closure {σ : ℝ → ℝ} (hσ : Continuous σ)
    {R : ℝ} (hR : 0 < R) {ψ : ℝ → ℝ} (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ)
    (hψ_mem : ∀ w θ : ℝ,
      (⟨fun t : Set.Icc (-R) R ↦ ψ (w * t.val + θ), by fun_prop⟩ : C(Set.Icc (-R) R, ℝ)) ∈
        (ridgeSpan σ hσ R).topologicalClosure) :
    ∀ (k : ℕ) (w θ : ℝ),
      (⟨fun t : Set.Icc (-R) R ↦ t.val ^ k * iteratedDeriv k ψ (w * t.val + θ), by
          have := (contDiff_iteratedDeriv_infty hψ k).continuous
          fun_prop⟩ : C(Set.Icc (-R) R, ℝ)) ∈ (ridgeSpan σ hσ R).topologicalClosure
  | 0, w, θ => by
    convert hψ_mem w θ using 1
    ext t
    simp
  | k + 1, w, θ => by
    let Vbar := (ridgeSpan σ hσ R).topologicalClosure
    let g : ℝ → ℝ := iteratedDeriv k ψ
    have hg_smooth : ContDiff ℝ (⊤ : ℕ∞) g := contDiff_iteratedDeriv_infty hψ k
    have hg'_cont : Continuous (deriv g) := (contDiff_infty_iff_deriv.mp hg_smooth).2.continuous
    have hdk1_cont : Continuous (iteratedDeriv (k + 1) ψ) :=
      (contDiff_iteratedDeriv_infty hψ (k + 1)).continuous
    let F : C(Set.Icc (-R) R, ℝ) :=
      ⟨fun t ↦ t.val ^ (k + 1) * iteratedDeriv (k + 1) ψ (w * t.val + θ), by fun_prop⟩
    rw [← SetLike.mem_coe, Submodule.topologicalClosure_coe, Metric.mem_closure_iff]
    intro ε hε
    let M : ℝ := (|w| + 1) * R + |θ|
    have huc : UniformContinuousOn (deriv g) (Set.Icc (-M) M) :=
      isCompact_Icc.uniformContinuousOn_of_continuous hg'_cont.continuousOn
    obtain ⟨δ₁, hδ₁, hmod⟩ := Metric.uniformContinuousOn_iff.mp huc
      (ε / (4 * (R ^ (k + 1) + 1))) (by positivity)
    let h : ℝ := min (1 / 2) (δ₁ / (2 * (R + 1)))
    have hh_pos : 0 < h := lt_min (by norm_num) (by positivity)
    have hh_ne : h ≠ 0 := hh_pos.ne'
    have hh_le_one : |h| ≤ 1 := by
      rw [abs_of_pos hh_pos]
      exact (min_le_left _ _).trans (by norm_num)
    have hh_R_lt : |h| * R < δ₁ := by
      rw [abs_of_pos hh_pos]
      calc
        h * R ≤ (δ₁ / (2 * (R + 1))) * R := mul_le_mul_of_nonneg_right (min_le_right _ _) hR.le
        _ < δ₁ := by
          rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
          nlinarith
    have hg_cont : Continuous g := hg_smooth.continuous
    let F₁ : C(Set.Icc (-R) R, ℝ) :=
      ⟨fun t ↦ t.val ^ k * g ((w + h) * t.val + θ), by fun_prop⟩
    let F₀ : C(Set.Icc (-R) R, ℝ) :=
      ⟨fun t ↦ t.val ^ k * g (w * t.val + θ), by fun_prop⟩
    have hF₁ : F₁ ∈ Vbar := iteratedDeriv_ridge_mem_ridgeSpan_closure hσ hR hψ hψ_mem k (w + h) θ
    have hF₀ : F₀ ∈ Vbar := iteratedDeriv_ridge_mem_ridgeSpan_closure hσ hR hψ hψ_mem k w θ
    let Q : C(Set.Icc (-R) R, ℝ) := h⁻¹ • (F₁ - F₀)
    have hQ_mem : Q ∈ Vbar := Vbar.smul_mem h⁻¹ (Vbar.sub_mem hF₁ hF₀)
    obtain ⟨gSpan, hgSpan_mem, hgSpan_dist⟩ :=
      Metric.mem_closure_iff.mp hQ_mem (ε / 2) (half_pos hε)
    have hQ_dist : dist Q F < ε / 2 := by
      have hnonneg : Nonempty (Set.Icc (-R) R) := ⟨⟨0, by linarith, by linarith⟩⟩
      refine lt_of_le_of_lt ?_ (half_lt_self (half_pos hε))
      rw [dist_eq_norm, ContinuousMap.norm_le _ (by positivity)]
      intro t
      have ht_abs : |t.val| ≤ R := abs_le.mpr (Set.mem_Icc.mp t.property)
      have hy₀_mem : w * t.val + θ ∈ Set.Icc (-M) M := by
        rw [Set.mem_Icc, ← abs_le]
        calc
          |w * t.val + θ| ≤ |w * t.val| + |θ| := abs_add_le _ _
          _ = |w| * |t.val| + |θ| := by rw [abs_mul]
          _ ≤ |w| * R + |θ| := by gcongr
          _ ≤ M := by dsimp [M]; nlinarith
      rcases eq_or_ne t.val 0 with ht0 | ht0
      · have h0 : ‖(Q - F) t‖ = 0 := by simp [Q, F, F₁, F₀, ht0]
        rw [h0]
        positivity
      · let y₀ : ℝ := w * t.val + θ
        let y₁ : ℝ := (w + h) * t.val + θ
        have hy₁_sub : y₁ - y₀ = h * t.val := by dsimp [y₀, y₁]; ring
        have hy_ne : y₀ ≠ y₁ := by
          intro heq
          have : h * t.val = 0 := by linarith
          exact mul_ne_zero hh_ne ht0 this
        have hg_diff : Differentiable ℝ g :=
          (hg_smooth.of_le (WithTop.coe_le_coe.mpr le_top)).differentiable one_ne_zero
        have hmvt : ∃ ξ ∈ Set.Ioo (min y₀ y₁) (max y₀ y₁),
            (g y₁ - g y₀) / (y₁ - y₀) = deriv g ξ := by
          rcases lt_or_gt_of_ne hy_ne with hlt | hgt
          · rw [min_eq_left hlt.le, max_eq_right hlt.le]
            obtain ⟨ξ, hξ, hsl⟩ := exists_deriv_eq_slope g hlt hg_smooth.continuous.continuousOn
              (fun x _ ↦ (hg_diff x).differentiableWithinAt)
            exact ⟨ξ, hξ, hsl.symm⟩
          · rw [min_eq_right hgt.le, max_eq_left hgt.le]
            obtain ⟨ξ, hξ, hsl⟩ := exists_deriv_eq_slope g hgt hg_smooth.continuous.continuousOn
              (fun x _ ↦ (hg_diff x).differentiableWithinAt)
            refine ⟨ξ, hξ, ?_⟩
            rw [← neg_div_neg_eq, neg_sub, neg_sub]
            exact hsl.symm
        obtain ⟨ξ, hξ, hsl⟩ := hmvt
        have hξ_le : |ξ - y₀| ≤ |y₁ - y₀| := by
          rcases le_total y₀ y₁ with hle | hle
          · rw [min_eq_left hle, max_eq_right hle] at hξ
            rw [abs_of_nonneg (sub_nonneg.mpr hξ.1.le), abs_of_nonneg (sub_nonneg.mpr hle)]
            linarith [hξ.2]
          · rw [min_eq_right hle, max_eq_left hle] at hξ
            rw [abs_of_nonpos (sub_nonpos.mpr hξ.2.le), abs_of_nonpos (sub_nonpos.mpr hle)]
            linarith [hξ.1]
        have hξ_dist : dist ξ y₀ < δ₁ := by
          rw [Real.dist_eq]
          calc
            |ξ - y₀| ≤ |y₁ - y₀| := hξ_le
            _ = |h| * |t.val| := by rw [hy₁_sub, abs_mul]
            _ ≤ |h| * R := by gcongr
            _ < δ₁ := hh_R_lt
        have hξ_mem : ξ ∈ Set.Icc (-M) M := by
          rw [Set.mem_Icc, ← abs_le]
          have hy₀_abs : |y₀| ≤ |w| * R + |θ| := by
            calc
              |w * t.val + θ| ≤ |w * t.val| + |θ| := abs_add_le _ _
              _ = |w| * |t.val| + |θ| := by rw [abs_mul]
              _ ≤ |w| * R + |θ| := by gcongr
          calc
            |ξ| = |(ξ - y₀) + y₀| := by ring_nf
            _ ≤ |ξ - y₀| + |y₀| := abs_add_le _ _
            _ ≤ |y₁ - y₀| + |y₀| := add_le_add_left hξ_le _
            _ = |h| * |t.val| + |y₀| := by rw [hy₁_sub, abs_mul]
            _ ≤ 1 * R + (|w| * R + |θ|) := by gcongr
            _ = M := by dsimp [M]; ring
        have hderiv_diff : |deriv g ξ - deriv g y₀| < ε / (4 * (R ^ (k + 1) + 1)) := by
          simpa [Real.dist_eq] using hmod ξ hξ_mem y₀ hy₀_mem hξ_dist
        have hQ_eq : Q t = t.val ^ (k + 1) * deriv g ξ := by
          have h1 : h⁻¹ * (t.val ^ k * g y₁ - t.val ^ k * g y₀) =
              t.val ^ (k + 1) * ((g y₁ - g y₀) / (y₁ - y₀)) := by
            rw [hy₁_sub, pow_succ]
            field_simp [hh_ne, ht0]
          calc
            Q t = h⁻¹ * (t.val ^ k * g y₁ - t.val ^ k * g y₀) := rfl
            _ = t.val ^ (k + 1) * ((g y₁ - g y₀) / (y₁ - y₀)) := h1
            _ = t.val ^ (k + 1) * deriv g ξ := by rw [hsl]
        have hF_eq : F t = t.val ^ (k + 1) * deriv g y₀ := by
          simp [F, g, y₀, iteratedDeriv_succ]
        rw [sub_apply, Real.norm_eq_abs, hF_eq, hQ_eq, ← mul_sub, abs_mul, abs_pow]
        have hpow_le : |t.val| ^ (k + 1) ≤ R ^ (k + 1) := pow_le_pow_left₀ (abs_nonneg _) ht_abs _
        calc
          |t.val| ^ (k + 1) * |deriv g ξ - deriv g y₀|
            ≤ R ^ (k + 1) * |deriv g ξ - deriv g y₀| :=
              mul_le_mul_of_nonneg_right hpow_le (abs_nonneg _)
          _ ≤ R ^ (k + 1) * (ε / (4 * (R ^ (k + 1) + 1))) :=
              mul_le_mul_of_nonneg_left hderiv_diff.le (by positivity)
          _ ≤ ε / 2 / 2 := by
              rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
              nlinarith
    refine ⟨gSpan, hgSpan_mem, ?_⟩
    calc
      dist F gSpan ≤ dist F Q + dist Q gSpan := dist_triangle F Q gSpan
      _ = dist Q F + dist Q gSpan := by rw [dist_comm]
      _ < ε / 2 + ε / 2 := add_lt_add hQ_dist hgSpan_dist
      _ = ε := add_halves ε

private lemma monom_mem_ridgeSpan_closure_of_contDiff {σ : ℝ → ℝ} (hσ : Continuous σ)
    {R : ℝ} (hR : 0 < R) {ψ : ℝ → ℝ} (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ)
    (hψ_nonpoly : ¬ ∃ p : Polynomial ℝ, ∀ x : ℝ, ψ x = p.eval x)
    (hψ_mem : ∀ w θ : ℝ,
      (⟨fun t : Set.Icc (-R) R ↦ ψ (w * t.val + θ), by fun_prop⟩ : C(Set.Icc (-R) R, ℝ)) ∈
        (ridgeSpan σ hσ R).topologicalClosure) (k : ℕ) :
    monomC R k ∈ (ridgeSpan σ hσ R).topologicalClosure := by
  obtain ⟨θ, hθ⟩ := exists_iteratedDeriv_ne_zero_of_not_polynomial hψ hψ_nonpoly k
  have hk_cont : Continuous (iteratedDeriv k ψ) :=
    (contDiff_iteratedDeriv_infty hψ k).continuous
  have hmem := iteratedDeriv_ridge_mem_ridgeSpan_closure hσ hR hψ hψ_mem k 0 θ
  have hsmul : (iteratedDeriv k ψ θ)⁻¹ •
      (⟨fun t : Set.Icc (-R) R ↦ t.val ^ k * iteratedDeriv k ψ (0 * t.val + θ), by fun_prop⟩ :
        C(Set.Icc (-R) R, ℝ)) ∈ (ridgeSpan σ hσ R).topologicalClosure :=
    (ridgeSpan σ hσ R).topologicalClosure.smul_mem _ hmem
  convert hsmul using 1
  ext t
  simp [monomC, mul_comm, hθ]

private noncomputable def bumpOfRadius {δ : ℝ} (hδ : 0 < δ) : ContDiffBump (0 : ℝ) :=
  ⟨δ / 2, δ, half_pos hδ, half_lt_self hδ⟩

private noncomputable def bumpConv (φ : ContDiffBump (0 : ℝ)) (f : ℝ → ℝ) : ℝ → ℝ :=
  φ.normed volume ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] f

private lemma bumpConv_apply (φ : ContDiffBump (0 : ℝ)) (f : ℝ → ℝ) (y : ℝ) :
    bumpConv φ f y = ∫ s : ℝ, φ.normed volume s * f (y - s) := rfl

private lemma contDiff_bumpConv {f : ℝ → ℝ} (hf : Continuous f) (φ : ContDiffBump (0 : ℝ)) :
    ContDiff ℝ (⊤ : ℕ∞) (bumpConv φ f) :=
  φ.hasCompactSupport_normed.contDiff_convolution_left
    (ContinuousLinearMap.mul ℝ ℝ) φ.contDiff_normed hf.locallyIntegrable

private lemma bumpConv_comm {f : ℝ → ℝ} (hf : Continuous f)
    (φ₁ φ₂ : ContDiffBump (0 : ℝ)) :
    bumpConv φ₁ (bumpConv φ₂ f) = bumpConv φ₂ (bumpConv φ₁ f) := by
  let L := ContinuousLinearMap.mul ℝ ℝ
  have hL_assoc : ∀ x y z : ℝ, L (L x y) z = L x (L y z) := fun x y z ↦ mul_assoc x y z
  have hL_flip : L.flip = L :=
    ContinuousLinearMap.ext fun x ↦ ContinuousLinearMap.ext fun y ↦ mul_comm y x
  have hassoc : ∀ (ψ₁ ψ₂ : ContDiffBump (0 : ℝ)) (x₀ : ℝ),
      ((ψ₁.normed volume ⋆[L, volume] ψ₂.normed volume) ⋆[L, volume] f) x₀ =
        bumpConv ψ₁ (bumpConv ψ₂ f) x₀ := by
    intro ψ₁ ψ₂ x₀
    refine MeasureTheory.convolution_assoc L L L L hL_assoc
      ψ₁.continuous_normed.aestronglyMeasurable
      ψ₂.continuous_normed.aestronglyMeasurable
      hf.aestronglyMeasurable
      (Filter.Eventually.of_forall fun y ↦ ψ₂.hasCompactSupport_normed.convolutionExists_right L
        ψ₁.continuous_normed.locallyIntegrable ψ₂.continuous_normed y)
      (Filter.Eventually.of_forall fun x ↦ ψ₂.hasCompactSupport_normed.norm.convolutionExists_left L
        ψ₂.continuous_normed.norm hf.norm.locallyIntegrable x)
      (ψ₁.hasCompactSupport_normed.norm.convolutionExists_left L ψ₁.continuous_normed.norm
        (ψ₂.hasCompactSupport_normed.norm.continuous_convolution_left L
          ψ₂.continuous_normed.norm hf.norm.locallyIntegrable).locallyIntegrable x₀)
  ext x₀
  rw [← hassoc φ₁ φ₂ x₀, ← hassoc φ₂ φ₁ x₀]
  congr 1
  exact MeasureTheory.convolution_symm L hL_flip

private lemma integrable_normed_mul_pow (φ : ContDiffBump (0 : ℝ)) (m : ℕ) :
    Integrable (fun s : ℝ ↦ φ.normed volume s * s ^ m) volume :=
  (φ.continuous_normed.mul (continuous_pow m)).integrable_of_hasCompactSupport
    φ.hasCompactSupport_normed.mul_right

private lemma integrable_sum_finset {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ)
    (hf : ∀ i ∈ s, Integrable (f i) volume) :
    Integrable (fun x : ℝ ↦ ∑ i ∈ s, f i x) volume := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma integral_sum_finset {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ)
    (hf : ∀ i ∈ s, Integrable (f i) volume) :
    (∫ x : ℝ, ∑ i ∈ s, f i x) = ∑ i ∈ s, ∫ x : ℝ, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    rw [MeasureTheory.integral_add (hf a (Finset.mem_insert_self a s))
      (integrable_sum_finset s f fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

private lemma exists_poly_bumpConv_poly (φ : ContDiffBump (0 : ℝ)) (p : Polynomial ℝ) :
    ∃ q : Polynomial ℝ, q.natDegree = p.natDegree ∧
      ∀ y : ℝ, bumpConv φ (fun x ↦ p.eval x) y = q.eval y := by
  let c : ℕ → ℕ → ℝ := fun i j ↦
    p.coeff i * ((-1 : ℝ) ^ (i - j) * (i.choose j : ℝ) *
      ∫ s : ℝ, φ.normed volume s * s ^ (i - j))
  let q : Polynomial ℝ :=
    ∑ i ∈ Finset.range (p.natDegree + 1), ∑ j ∈ Finset.range (i + 1),
      Polynomial.C (c i j) * Polynomial.X ^ j
  have heval : ∀ y : ℝ, bumpConv φ (fun x ↦ p.eval x) y = q.eval y := by
    intro y
    rw [bumpConv_apply]
    have hint_eq : (fun s : ℝ ↦ φ.normed volume s * p.eval (y - s)) =
        fun s : ℝ ↦ ∑ i ∈ Finset.range (p.natDegree + 1),
          ∑ j ∈ Finset.range (i + 1),
            (p.coeff i * ((-1 : ℝ) ^ (i - j) * (i.choose j : ℝ)) * y ^ j) *
              (φ.normed volume s * s ^ (i - j)) := by
      ext s
      rw [Polynomial.eval_eq_sum_range, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hpow : (y - s) ^ i = ∑ j ∈ Finset.range (i + 1),
          ((-1 : ℝ) ^ (i - j) * (i.choose j : ℝ)) * y ^ j * s ^ (i - j) := by
        rw [sub_eq_add_neg, add_pow]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [neg_pow]
        ring
      rw [hpow, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      ring
    rw [hint_eq, integral_sum_finset _ _ (fun i _ ↦ integrable_sum_finset _ _ fun j _ ↦
      (integrable_normed_mul_pow φ (i - j)).const_mul _)]
    have hq_eval : q.eval y = ∑ i ∈ Finset.range (p.natDegree + 1),
        ∑ j ∈ Finset.range (i + 1), c i j * y ^ j := by
      change Polynomial.evalRingHom y _ = _
      rw [map_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [map_sum]
      refine Finset.sum_congr rfl fun j _ ↦ by simp
    rw [hq_eval]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [integral_sum_finset _ _
      (fun j _ ↦ (integrable_normed_mul_pow φ (i - j)).const_mul _)]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [integral_const_mul]
    dsimp [c]
    ring
  have hdeg_le : q.natDegree ≤ p.natDegree := by
    refine (Polynomial.natDegree_sum_le _ _).trans ?_
    rw [Finset.fold_max_le]
    refine ⟨Nat.zero_le _, fun i hi ↦ ?_⟩
    refine (Polynomial.natDegree_sum_le _ _).trans ?_
    rw [Finset.fold_max_le]
    refine ⟨Nat.zero_le _, fun j hj ↦ ?_⟩
    refine (Polynomial.natDegree_C_mul_X_pow_le _ _).trans ?_
    have hi' : i ≤ p.natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hj' : j ≤ i := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    exact hj'.trans hi'
  have hcoeff : q.coeff p.natDegree = p.coeff p.natDegree := by
    change Polynomial.lcoeff ℝ p.natDegree q = p.coeff p.natDegree
    simp only [q, map_sum, Polynomial.lcoeff_apply, Polynomial.coeff_C_mul_X_pow]
    rw [Finset.sum_eq_single p.natDegree]
    · rw [Finset.sum_eq_single p.natDegree]
      · simp [c, φ.integral_normed]
      · intro j _ hjp
        simp [hjp.symm]
      · intro hp'; exact False.elim (hp' (Finset.self_mem_range_succ _))
    · intro i hi hip
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      split_ifs with hjp
      · subst hjp
        have hi' : i ≤ p.natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        have hj' : p.natDegree ≤ i := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        exact False.elim (hip (le_antisymm hi' hj'))
      · rfl
    · intro hp'; exact False.elim (hp' (Finset.self_mem_range_succ _))
  refine ⟨q, ?_, heval⟩
  by_cases hp0 : p = 0
  · subst hp0
    have hq0 : q = 0 := by
      ext n
      by_cases hn : n ≤ 0
      · interval_cases n
        simpa using hcoeff
      · have hdeg0 : (0 : Polynomial ℝ).natDegree = 0 := Polynomial.natDegree_zero
        rw [hdeg0] at hdeg_le
        exact Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hdeg_le (by omega))
    simp [hq0]
  · have hlead : q.coeff p.natDegree ≠ 0 := by
      rw [hcoeff]
      exact Polynomial.leadingCoeff_ne_zero.mpr hp0
    exact le_antisymm hdeg_le (Polynomial.le_natDegree_of_ne_zero hlead)

private lemma tendsto_sum_atTop {ι : Type*} (s : Finset ι) {f : ι → ℕ → ℝ} {l : ι → ℝ}
    (hf : ∀ i ∈ s, Filter.Tendsto (f i) Filter.atTop (𝓝 (l i))) :
    Filter.Tendsto (fun n ↦ ∑ i ∈ s, f i n) Filter.atTop (𝓝 (∑ i ∈ s, l i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma exists_radius_not_polynomial_bumpConv {σ : ℝ → ℝ}
    (hσ : Continuous σ) (hpoly : ¬ ∃ p : Polynomial ℝ, ∀ x : ℝ, σ x = p.eval x) :
    ∃ (δ : ℝ) (hδ : 0 < δ),
      ¬ ∃ p : Polynomial ℝ, ∀ y : ℝ, bumpConv (bumpOfRadius hδ) σ y = p.eval y := by
  by_contra! hall
  obtain ⟨p₀, hp₀⟩ := hall 1 zero_lt_one
  let D : ℕ := p₀.natDegree
  have hseq : ∀ n : ℕ, ∃ p : Polynomial ℝ, p.natDegree ≤ D ∧
      ∀ y : ℝ, bumpConv (bumpOfRadius (one_div_pos.mpr (by positivity : (0 : ℝ) < (n : ℝ) + 1)))
        σ y = p.eval y := by
    intro n
    let δn : ℝ := 1 / ((n : ℝ) + 1)
    have hδn : 0 < δn := one_div_pos.mpr (by positivity)
    obtain ⟨pn, hpn⟩ := hall δn hδn
    obtain ⟨qL, hqL_deg, hqL⟩ := exists_poly_bumpConv_poly (bumpOfRadius zero_lt_one) pn
    obtain ⟨qR, hqR_deg, hqR⟩ := exists_poly_bumpConv_poly (bumpOfRadius hδn) p₀
    have hq_eq : ∀ y : ℝ, qL.eval y = qR.eval y := by
      intro y
      have hL_eq : qL.eval y =
          ∫ s : ℝ, (bumpOfRadius zero_lt_one).normed volume s *
            ∫ s₁ : ℝ, (bumpOfRadius hδn).normed volume s₁ * σ (y - s - s₁) := by
        rw [← hqL y, bumpConv_apply]
        refine integral_congr_ae (Filter.Eventually.of_forall fun s ↦ ?_)
        dsimp only
        rw [← hpn (y - s), bumpConv_apply]
      have hR_eq : qR.eval y =
          ∫ s : ℝ, (bumpOfRadius hδn).normed volume s *
            ∫ s₁ : ℝ, (bumpOfRadius zero_lt_one).normed volume s₁ * σ (y - s - s₁) := by
        rw [← hqR y, bumpConv_apply]
        refine integral_congr_ae (Filter.Eventually.of_forall fun s ↦ ?_)
        dsimp only
        rw [← hp₀ (y - s), bumpConv_apply]
      rw [hL_eq, hR_eq]
      exact congrFun (bumpConv_comm hσ (bumpOfRadius zero_lt_one) (bumpOfRadius hδn)) y
    have hpoly_eq : qL = qR := Polynomial.funext hq_eq
    have hdeg_eq : pn.natDegree = D := by
      rw [← hqL_deg, hpoly_eq, hqR_deg]
    exact ⟨pn, hdeg_eq.le, hpn⟩
  choose p hp_deg hp_eval using hseq
  have htend : ∀ z : ℝ,
      Filter.Tendsto (fun n : ℕ ↦ (p n).eval z) Filter.atTop (𝓝 (σ z)) := by
    intro z
    have hconv := ContDiffBump.convolution_tendsto_right_of_continuous (μ := volume)
      (φ := fun n : ℕ ↦ bumpOfRadius (one_div_pos.mpr (by positivity : (0 : ℝ) < (n : ℝ) + 1)))
      (l := Filter.atTop) ?_ hσ z
    · refine hconv.congr fun n ↦ ?_
      exact hp_eval n z
    · simp only [bumpOfRadius]
      exact tendsto_one_div_add_atTop_nhds_zero_nat
  let P : Polynomial ℝ :=
    ∑ i ∈ Finset.range (D + 1), Polynomial.C (σ (i : ℝ)) * lagrangeBasis D i
  refine hpoly ⟨P, fun y ↦ ?_⟩
  have hrhs : Filter.Tendsto (fun n : ℕ ↦ (p n).eval y) Filter.atTop (𝓝 (P.eval y)) := by
    have heq : (fun n : ℕ ↦ (p n).eval y) = fun n : ℕ ↦
        ∑ i ∈ Finset.range (D + 1), (p n).eval (i : ℝ) * (lagrangeBasis D i).eval y := by
      ext n
      have hpn_eq := poly_eq_sum_lagrangeBasis (hp_deg n)
      conv_lhs => rw [hpn_eq]
      change Polynomial.evalRingHom y _ = _
      rw [map_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [map_mul, Polynomial.coe_evalRingHom, Polynomial.eval_C]
    rw [heq]
    have hP_eval : P.eval y = ∑ i ∈ Finset.range (D + 1),
        σ (i : ℝ) * (lagrangeBasis D i).eval y := by
      change Polynomial.evalRingHom y _ = _
      rw [map_sum]
      refine Finset.sum_congr rfl fun i _ ↦ by
        simp only [map_mul, Polynomial.coe_evalRingHom, Polynomial.eval_C]
    rw [hP_eval]
    exact tendsto_sum_atTop _ fun i _ ↦ (htend (i : ℝ)).mul_const _
  exact tendsto_nhds_unique (htend y) hrhs

private lemma bumpConv_ridge_mem_ridgeSpan_closure {σ : ℝ → ℝ} (hσ : Continuous σ)
    {R : ℝ} (hR : 0 < R) {δ : ℝ} (hδ : 0 < δ) (w θ : ℝ) :
    (⟨fun t : Set.Icc (-R) R ↦ bumpConv (bumpOfRadius hδ) σ (w * t.val + θ), by
        have := (contDiff_bumpConv hσ (bumpOfRadius hδ)).continuous
        fun_prop⟩ : C(Set.Icc (-R) R, ℝ)) ∈
      (ridgeSpan σ hσ R).topologicalClosure := by
  let φ := bumpOfRadius hδ
  let ψ : ℝ → ℝ := φ.normed volume
  rw [← SetLike.mem_coe, Submodule.topologicalClosure_coe, Metric.mem_closure_iff]
  intro ε hε
  let M : ℝ := |w| * R + |θ| + δ
  obtain ⟨Bψ, hBψ_pos, hBψ⟩ : ∃ B > 0, ∀ s ∈ Set.Icc (-δ) δ, |ψ s| ≤ B := by
    obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn φ.continuous_normed.continuousOn
    exact ⟨max B 1, by positivity, fun s hs ↦ (hB s hs).trans (le_max_left _ _)⟩
  obtain ⟨Bσ, hBσ_pos, hBσ⟩ : ∃ B > 0, ∀ u ∈ Set.Icc (-M) M, |σ u| ≤ B := by
    obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn hσ.continuousOn
    exact ⟨max B 1, by positivity, fun u hu ↦ (hB u hu).trans (le_max_left _ _)⟩
  have huc_ψ : UniformContinuousOn ψ (Set.Icc (-δ) δ) :=
    isCompact_Icc.uniformContinuousOn_of_continuous φ.continuous_normed.continuousOn
  have huc_σ : UniformContinuousOn σ (Set.Icc (-M) M) :=
    isCompact_Icc.uniformContinuousOn_of_continuous hσ.continuousOn
  obtain ⟨η₁, hη₁, hmod_ψ⟩ := Metric.uniformContinuousOn_iff.mp huc_ψ
    (ε / (8 * δ * Bσ + 1)) (by positivity)
  obtain ⟨η₂, hη₂, hmod_σ⟩ := Metric.uniformContinuousOn_iff.mp huc_σ
    (ε / (8 * δ * Bψ + 1)) (by positivity)
  let η : ℝ := min η₁ η₂
  have hη : 0 < η := lt_min hη₁ hη₂
  obtain ⟨m, hm⟩ := exists_nat_gt ((2 * δ) / η)
  have hm_pos : 0 < m := Nat.cast_pos.mp ((div_pos (by positivity) hη).trans hm)
  have hm_real : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm_pos
  let h : ℝ := (2 * δ) / (m : ℝ)
  have hh_pos : 0 < h := div_pos (by positivity) hm_real
  have hh_lt : h < η :=
    (div_lt_iff₀ hm_real).mpr ((div_lt_iff₀ hη).mp hm |>.trans_eq (mul_comm (m : ℝ) η))
  have hmh : (m : ℝ) * h = 2 * δ := mul_div_cancel₀ (2 * δ) hm_real.ne'
  let pt : ℕ → ℝ := fun j ↦ -δ + (j : ℝ) * h
  have hpt_zero : pt 0 = -δ := by simp [pt]
  have hpt_m : pt m = δ := by dsimp [pt]; linarith
  have hpt_mem : ∀ j ≤ m, pt j ∈ Set.Icc (-δ) δ := fun j hj ↦ by
    have hj_le : (j : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr hj
    refine ⟨?_, ?_⟩
    · dsimp [pt]; nlinarith [Nat.cast_nonneg (α := ℝ) j]
    · dsimp [pt]; nlinarith
  let S : C(Set.Icc (-R) R, ℝ) :=
    ∑ j ∈ Finset.range m, (h * ψ (pt j)) • ridgeC σ hσ R w (θ - pt j)
  have hS_mem : S ∈ ridgeSpan σ hσ R :=
    (ridgeSpan σ hσ R).sum_mem fun j _ ↦
      (ridgeSpan σ hσ R).smul_mem _ (Submodule.subset_span ⟨w, θ - pt j, rfl⟩)
  refine ⟨S, hS_mem, ?_⟩
  have hnonneg : Nonempty (Set.Icc (-R) R) := ⟨⟨0, by linarith, by linarith⟩⟩
  refine lt_of_le_of_lt ?_ (half_lt_self hε)
  rw [dist_eq_norm, ContinuousMap.norm_le _ (by positivity)]
  intro t
  let y : ℝ := w * t.val + θ
  have hy_abs : |y| ≤ |w| * R + |θ| := by
    have ht_abs : |t.val| ≤ R := abs_le.mpr (Set.mem_Icc.mp t.property)
    calc
      |w * t.val + θ| ≤ |w * t.val| + |θ| := abs_add_le _ _
      _ = |w| * |t.val| + |θ| := by rw [abs_mul]
      _ ≤ |w| * R + |θ| := by gcongr
  have hy_sub_mem : ∀ s ∈ Set.Icc (-δ) δ, y - s ∈ Set.Icc (-M) M := fun s hs ↦ by
    rw [Set.mem_Icc, ← abs_le]
    calc
      |y - s| ≤ |y| + |s| := abs_sub _ _
      _ ≤ (|w| * R + |θ|) + δ := add_le_add hy_abs (abs_le.mpr (Set.mem_Icc.mp hs))
      _ = M := rfl
  have hconv_eq : bumpConv φ σ y = ∫ s in (-δ)..δ, ψ s * σ (y - s) := by
    rw [bumpConv_apply, intervalIntegral.integral_of_le (by linarith),
      MeasureTheory.integral_Ioc_eq_integral_Ioo, ← MeasureTheory.integral_Icc_eq_integral_Ioo]
    symm
    refine MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero fun s hs ↦ ?_
    have hnot_ball : s ∉ Metric.ball (0 : ℝ) δ := by
      intro hb
      rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_lt] at hb
      exact hs ⟨hb.1.le, hb.2.le⟩
    have hψ0 : ψ s = 0 := by
      have : s ∉ Function.support ψ := by
        rw [ContDiffBump.support_normed_eq]
        exact hnot_ball
      exact Function.notMem_support.mp this
    simp [hψ0]
  have hsum_int : ∫ s in (-δ)..δ, ψ s * σ (y - s) =
      ∑ j ∈ Finset.range m, ∫ s in (pt j)..(pt (j + 1)), ψ s * σ (y - s) := by
    rw [← hpt_zero, ← hpt_m]
    symm
    exact intervalIntegral.sum_integral_adjacent_intervals fun j _ ↦
      (φ.continuous_normed.mul
        (hσ.comp (continuous_const.sub continuous_id))).intervalIntegrable _ _
  have hS_apply : S t = ∑ j ∈ Finset.range m,
      ∫ _s in (pt j)..(pt (j + 1)), ψ (pt j) * σ (y - pt j) := by
    simp only [S, sum_apply, smul_apply, smul_eq_mul, ridgeC,
      ContinuousMap.coe_mk]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [intervalIntegral.integral_const, smul_eq_mul]
    have hstep : pt (j + 1) - pt j = h := by dsimp [pt]; push_cast; ring
    rw [hstep]
    have hy_pt : w * t.val + (θ - pt j) = y - pt j := by dsimp [y]; ring
    rw [hy_pt]
    ring
  rw [sub_apply, Real.norm_eq_abs, ContinuousMap.coe_mk,
    hconv_eq, hsum_int, hS_apply, ← Finset.sum_sub_distrib]
  calc
    |∑ j ∈ Finset.range m, ((∫ s in (pt j)..(pt (j + 1)), ψ s * σ (y - s)) -
        ∫ s in (pt j)..(pt (j + 1)), ψ (pt j) * σ (y - pt j))|
      ≤ ∑ j ∈ Finset.range m, |(∫ s in (pt j)..(pt (j + 1)), ψ s * σ (y - s)) -
          ∫ s in (pt j)..(pt (j + 1)), ψ (pt j) * σ (y - pt j)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _j ∈ Finset.range m, h * (ε / (4 * δ)) := by
        refine Finset.sum_le_sum fun j hj ↦ ?_
        have hj_lt : j < m := Finset.mem_range.mp hj
        have hle_pt : pt j ≤ pt (j + 1) := by
          have : pt (j + 1) - pt j = h := by dsimp [pt]; push_cast; ring
          linarith
        rw [← intervalIntegral.integral_sub (f := fun s ↦ ψ s * σ (y - s))
          (g := fun _ ↦ ψ (pt j) * σ (y - pt j))
          ((φ.continuous_normed.mul
            (hσ.comp (continuous_const.sub continuous_id))).intervalIntegrable _ _)
          (intervalIntegrable_const)]
        have hbd : ∀ s ∈ Set.Ioc (pt j) (pt (j + 1)),
            ‖ψ s * σ (y - s) - ψ (pt j) * σ (y - pt j)‖ ≤ ε / (4 * δ) := by
          intro s hs
          rw [Real.norm_eq_abs]
          have hs_mem : s ∈ Set.Icc (-δ) δ :=
            ⟨(hpt_mem j hj_lt.le).1.trans hs.1.le, hs.2.trans (hpt_mem (j + 1) hj_lt).2⟩
          have hs_dist : dist s (pt j) < η := by
            rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hs.1.le)]
            have : pt (j + 1) - pt j = h := by dsimp [pt]; push_cast; ring
            linarith [hs.2]
          have hψ_diff : |ψ s - ψ (pt j)| < ε / (8 * δ * Bσ + 1) := by
            simpa [Real.dist_eq] using hmod_ψ s hs_mem (pt j) (hpt_mem j hj_lt.le)
              (hs_dist.trans_le (min_le_left _ _))
          have hσ_diff : |σ (y - s) - σ (y - pt j)| < ε / (8 * δ * Bψ + 1) := by
            have hd : dist (y - s) (y - pt j) < η₂ := by
              rw [Real.dist_eq, show (y - s) - (y - pt j) = -(s - pt j) by ring, abs_neg]
              simpa [Real.dist_eq] using hs_dist.trans_le (min_le_right _ _)
            simpa [Real.dist_eq] using
              hmod_σ (y - s) (hy_sub_mem s hs_mem) (y - pt j)
                (hy_sub_mem (pt j) (hpt_mem j hj_lt.le)) hd
          have hsplit : ψ s * σ (y - s) - ψ (pt j) * σ (y - pt j) =
              (ψ s - ψ (pt j)) * σ (y - s) + ψ (pt j) * (σ (y - s) - σ (y - pt j)) := by ring
          rw [hsplit]
          calc
            |(ψ s - ψ (pt j)) * σ (y - s) + ψ (pt j) * (σ (y - s) - σ (y - pt j))|
              ≤ |ψ s - ψ (pt j)| * |σ (y - s)| + |ψ (pt j)| * |σ (y - s) - σ (y - pt j)| :=
                (abs_add_le _ _).trans (by rw [abs_mul, abs_mul])
            _ ≤ (ε / (8 * δ * Bσ + 1)) * Bσ + Bψ * (ε / (8 * δ * Bψ + 1)) := by
                gcongr
                · exact hBσ (y - s) (hy_sub_mem s hs_mem)
                · exact hBψ (pt j) (hpt_mem j hj_lt.le)
            _ ≤ ε / (8 * δ) + ε / (8 * δ) := by
                refine add_le_add ?_ ?_
                · rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]
                  nlinarith
                · rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
                  nlinarith
            _ = ε / (4 * δ) := by ring
        calc
          |∫ s in (pt j)..(pt (j + 1)), (ψ s * σ (y - s) - ψ (pt j) * σ (y - pt j))|
            = ‖∫ s in (pt j)..(pt (j + 1)), (ψ s * σ (y - s) - ψ (pt j) * σ (y - pt j))‖ :=
              (Real.norm_eq_abs _).symm
          _ ≤ (ε / (4 * δ)) * |pt (j + 1) - pt j| :=
              intervalIntegral.norm_integral_le_of_norm_le_const (by rwa [Set.uIoc_of_le hle_pt])
          _ = h * (ε / (4 * δ)) := by
              have : pt (j + 1) - pt j = h := by dsimp [pt]; push_cast; ring
              rw [this, abs_of_pos hh_pos, mul_comm]
    _ = (m : ℝ) * (h * (ε / (4 * δ))) := by simp
    _ = ε / 2 := by
        rw [← mul_assoc, hmh]
        have hδ_ne : δ ≠ 0 := hδ.ne'
        field_simp [hδ_ne]
        ring

private lemma monom_mem_ridgeSpan_closure {σ : ℝ → ℝ}
    (hσ : Continuous σ) (hpoly : ¬ ∃ p : Polynomial ℝ, ∀ x : ℝ, σ x = p.eval x)
    {R : ℝ} (hR : 0 < R) (k : ℕ) :
    monomC R k ∈ (ridgeSpan σ hσ R).topologicalClosure := by
  obtain ⟨δ, hδ, hnonpoly⟩ := exists_radius_not_polynomial_bumpConv hσ hpoly
  exact monom_mem_ridgeSpan_closure_of_contDiff hσ hR (contDiff_bumpConv hσ (bumpOfRadius hδ))
    hnonpoly (fun w θ ↦ bumpConv_ridge_mem_ridgeSpan_closure hσ hR hδ w θ) k

end PinkusHelpers

/-! ### Pinkus Universal Approximation Theorems and Polynomial Sharpness Witness -/

section PinkusTheorems

/-- **Univariate Pinkus Universal Approximation Theorem**: for every continuous non-polynomial
activation function `σ : ℝ → ℝ` and every continuous function `f : ℝ → ℝ` on a compact interval
`Set.Icc a b`, there exists a single-hidden-layer network `ANN.singleHiddenLayer1D` approximating
`f` uniformly within `< ε` on `Set.Icc a b`. -/
theorem exists_singleHiddenLayer1D_approx_Icc {σ : ℝ → ℝ}
    (hσ : Continuous σ) (hpoly : ¬ ∃ p : Polynomial ℝ, ∀ x : ℝ, σ x = p.eval x)
    {a b ε : ℝ} {f : ℝ → ℝ} (hf : ContinuousOn f (Set.Icc a b)) (hε : 0 < ε) :
    ∃ (N : ℕ) (w₁ b₁ w₂ : Fin N → ℝ) (b₂ : ℝ),
      ∀ x ∈ Set.Icc a b,
        |(ANN.singleHiddenLayer1D w₁ b₁ w₂ b₂).realize σ (fun _ ↦ x) 0 - f x| < ε := by
  rcases lt_trichotomy b a with hba | rfl | hab
  · exact ⟨0, 0, 0, 0, 0, fun _ hx ↦ False.elim (not_le_of_gt hba (hx.1.trans hx.2))⟩
  · refine ⟨0, 0, 0, 0, f b, fun x hx ↦ ?_⟩
    obtain rfl : x = b := le_antisymm hx.2 hx.1
    rw [ANN.realize_singleHiddenLayer1D]
    simpa using hε
  · let R : ℝ := max |a| |b| + 1
    have hR : 0 < R := by positivity
    have hsub : Set.Icc a b ⊆ Set.Icc (-R) R := fun x hx ↦ by
      rw [Set.mem_Icc, ← abs_le]
      rcases le_total 0 x with hx0 | hx0
      · rw [abs_of_nonneg hx0]
        exact hx.2.trans ((le_abs_self b).trans ((le_max_right _ _).trans (by linarith)))
      · rw [abs_of_nonpos hx0]
        have : -x ≤ -a := neg_le_neg hx.1
        exact this.trans ((neg_le_abs a).trans ((le_max_left _ _).trans (by linarith)))
    let clamp : ℝ → ℝ := fun t ↦ max a (min b t)
    have hclamp_mem : ∀ t : ℝ, clamp t ∈ Set.Icc a b := fun t ↦
      ⟨le_max_left _ _, max_le hab.le (min_le_left _ _)⟩
    have hf_ext_cont : Continuous (fun t : ℝ ↦ f (clamp t)) :=
      hf.comp_continuous (by fun_prop) hclamp_mem
    let fC : C(Set.Icc (-R) R, ℝ) :=
      ⟨fun t ↦ f (clamp t.val), hf_ext_cont.comp continuous_subtypeVal⟩
    let evalPoly : Polynomial ℝ → C(Set.Icc (-R) R, ℝ) :=
      fun p ↦ ⟨fun t ↦ p.eval t.val, by fun_prop⟩
    let polyAlg : Subalgebra ℝ C(Set.Icc (-R) R, ℝ) :=
      { carrier := Set.range evalPoly
        mul_mem' := by
          rintro _ _ ⟨p, rfl⟩ ⟨q, rfl⟩
          refine ⟨p * q, ?_⟩
          ext t; simp [evalPoly]
        one_mem' := ⟨1, by ext t; simp [evalPoly]⟩
        add_mem' := by
          rintro _ _ ⟨p, rfl⟩ ⟨q, rfl⟩
          refine ⟨p + q, ?_⟩
          ext t; simp [evalPoly]
        zero_mem' := ⟨0, by ext t; simp [evalPoly]⟩
        algebraMap_mem' := fun r ↦ ⟨Polynomial.C r, by ext t; simp [evalPoly]⟩ }
    have hsep : polyAlg.SeparatesPoints := fun t₁ t₂ hne ↦ by
      refine ⟨evalPoly Polynomial.X,
        ⟨evalPoly Polynomial.X, Set.mem_range.mpr ⟨Polynomial.X, rfl⟩, rfl⟩, ?_⟩
      simpa [evalPoly] using Subtype.coe_ne_coe.mpr hne
    obtain ⟨⟨pC, p, rfl⟩, hp_near⟩ :=
      ContinuousMap.exists_mem_subalgebra_near_continuousMap_of_separatesPoints polyAlg hsep fC
        (ε / 2) (half_pos hε)
    have hp_mem_closure : evalPoly p ∈ (ridgeSpan σ hσ R).topologicalClosure := by
      have heq : evalPoly p = ∑ i ∈ Finset.range (p.natDegree + 1), p.coeff i • monomC R i := by
        ext t
        simp [evalPoly, monomC, Polynomial.eval_eq_sum_range]
      rw [heq]
      exact (ridgeSpan σ hσ R).topologicalClosure.sum_mem fun i _ ↦
        (ridgeSpan σ hσ R).topologicalClosure.smul_mem _ (monom_mem_ridgeSpan_closure hσ hpoly hR i)
    obtain ⟨g, hg_span, hg_near⟩ :=
      Metric.mem_closure_iff.mp hp_mem_closure (ε / 2) (half_pos hε)
    have hspan_form : ∀ u ∈ ridgeSpan σ hσ R,
        ∃ (N : ℕ) (w₁ b₁ w₂ : Fin N → ℝ),
          u = ∑ k : Fin N, w₂ k • ridgeC σ hσ R (w₁ k) (b₁ k) := by
      intro u hu
      induction hu using Submodule.span_induction with
      | mem _ hmem =>
        obtain ⟨w, θ, rfl⟩ := hmem
        exact ⟨1, fun _ ↦ w, fun _ ↦ θ, fun _ ↦ 1, by simp⟩
      | zero => exact ⟨0, 0, 0, 0, by simp⟩
      | add _ _ _ _ ih₁ ih₂ =>
        obtain ⟨N₁, w₁, b₁, w₂, rfl⟩ := ih₁
        obtain ⟨N₂, w₁', b₁', w₂', rfl⟩ := ih₂
        refine ⟨N₁ + N₂, Fin.addCases w₁ w₁', Fin.addCases b₁ b₁', Fin.addCases w₂ w₂', ?_⟩
        rw [Fin.sum_univ_add]
        simp
      | smul c _ _ ih =>
        obtain ⟨N, w₁, b₁, w₂, rfl⟩ := ih
        refine ⟨N, w₁, b₁, fun k ↦ c * w₂ k, ?_⟩
        simp [Finset.smul_sum, mul_smul]
    obtain ⟨N, w₁, b₁, w₂, rfl⟩ := hspan_form g hg_span
    refine ⟨N, w₁, b₁, w₂, 0, fun x hx ↦ ?_⟩
    have hxR : x ∈ Set.Icc (-R) R := hsub hx
    have hclamp_eq : clamp x = x := by
      dsimp [clamp]
      rw [min_eq_right hx.2, max_eq_right hx.1]
    have hg_pt :
        |(∑ k : Fin N, w₂ k • ridgeC σ hσ R (w₁ k) (b₁ k)) ⟨x, hxR⟩ - p.eval x| < ε / 2 := by
      rw [dist_comm, dist_eq_norm] at hg_near
      have hle := ContinuousMap.norm_coe_le_norm
        ((∑ k : Fin N, w₂ k • ridgeC σ hσ R (w₁ k) (b₁ k)) - evalPoly p) ⟨x, hxR⟩
      rw [sub_apply, Real.norm_eq_abs] at hle
      simpa [evalPoly] using lt_of_le_of_lt hle hg_near
    have hp_pt : |p.eval x - f x| < ε / 2 := by
      have hle := ContinuousMap.norm_coe_le_norm (evalPoly p - fC) ⟨x, hxR⟩
      rw [sub_apply, Real.norm_eq_abs] at hle
      simpa [evalPoly, fC, hclamp_eq] using lt_of_le_of_lt hle hp_near
    have hreal : (ANN.singleHiddenLayer1D w₁ b₁ w₂ 0).realize σ (fun _ ↦ x) 0 =
        (∑ k : Fin N, w₂ k • ridgeC σ hσ R (w₁ k) (b₁ k)) ⟨x, hxR⟩ := by
      rw [ANN.realize_singleHiddenLayer1D]
      simp [ridgeC]
    rw [hreal]
    calc
      |(∑ k : Fin N, w₂ k • ridgeC σ hσ R (w₁ k) (b₁ k)) ⟨x, hxR⟩ - f x|
        ≤ |(∑ k : Fin N, w₂ k • ridgeC σ hσ R (w₁ k) (b₁ k)) ⟨x, hxR⟩ - p.eval x| +
            |p.eval x - f x| := by
          simpa [sub_add_sub_cancel] using
            abs_add_le ((∑ k : Fin N, w₂ k • ridgeC σ hσ R (w₁ k) (b₁ k)) ⟨x, hxR⟩ - p.eval x)
              (p.eval x - f x)
      _ < ε / 2 + ε / 2 := add_lt_add hg_pt hp_pt
      _ = ε := add_halves ε

private noncomputable def cosRidgeMap {d : ℕ} (K : Set (EuclideanSpace ℝ (Fin d)))
    (u : EuclideanSpace ℝ (Fin d)) (c : ℝ) : C(K, ℝ) :=
  ⟨fun x ↦ Real.cos (@inner ℝ _ _ u x.val + c), by fun_prop⟩

private lemma cos_mul_cos_eq (α β : ℝ) :
    Real.cos α * Real.cos β = 2⁻¹ * Real.cos (α + β) + 2⁻¹ * Real.cos (α - β) := by
  rw [Real.cos_add, Real.cos_sub]
  ring

private lemma mul_mem_cosRidgeSpan {d : ℕ} (K : Set (EuclideanSpace ℝ (Fin d)))
    {G : Set C(K, ℝ)} (hG : G = {g | ∃ u c, g = cosRidgeMap K u c})
    {p q : C(K, ℝ)} (hp : p ∈ Submodule.span ℝ G) (hq : q ∈ Submodule.span ℝ G) :
    p * q ∈ Submodule.span ℝ G := by
  subst hG
  induction hp using Submodule.span_induction with
  | mem _ hu₁ =>
    induction hq using Submodule.span_induction with
    | mem _ hu₂ =>
      obtain ⟨u₁, c₁, rfl⟩ := hu₁
      obtain ⟨u₂, c₂, rfl⟩ := hu₂
      have hprod : cosRidgeMap K u₁ c₁ * cosRidgeMap K u₂ c₂ =
          (2⁻¹ : ℝ) • cosRidgeMap K (u₁ + u₂) (c₁ + c₂) +
            (2⁻¹ : ℝ) • cosRidgeMap K (u₁ - u₂) (c₁ - c₂) := by
        ext x
        simp only [mul_apply, add_apply, smul_apply,
          smul_eq_mul, cosRidgeMap, ContinuousMap.coe_mk]
        rw [cos_mul_cos_eq, inner_add_left, inner_sub_left]
        congr 2 <;> congr 1 <;> ring
      rw [hprod]
      exact add_mem
        (Submodule.smul_mem _ _ (Submodule.subset_span ⟨u₁ + u₂, c₁ + c₂, rfl⟩))
        (Submodule.smul_mem _ _ (Submodule.subset_span ⟨u₁ - u₂, c₁ - c₂, rfl⟩))
    | zero => simp
    | add _ _ _ _ ih₁ ih₂ => rw [mul_add]; exact add_mem ih₁ ih₂
    | smul c _ _ ih => rw [mul_smul_comm]; exact Submodule.smul_mem _ c ih
  | zero => simp
  | add _ _ _ _ ih₁ ih₂ => rw [add_mul]; exact add_mem ih₁ ih₂
  | smul c _ _ ih => rw [smul_mul_assoc]; exact Submodule.smul_mem _ c ih

/-- **Multivariate Pinkus Universal Approximation Theorem (Pinkus 1999, Theorem 3.1)**: on every
compact subset `K ⊆ EuclideanSpace ℝ (Fin d)`, every continuous function
`f : EuclideanSpace ℝ (Fin d) → ℝ` on `K` can be uniformly approximated within `< ε` by a
`σ`-activated single-hidden-layer network `ANN.singleHiddenLayer` for any continuous
non-polynomial activation `σ : ℝ → ℝ`. -/
theorem exists_singleHiddenLayer_approx_compact {d : ℕ} {σ : ℝ → ℝ}
    (hσ : Continuous σ) (hpoly : ¬ ∃ p : Polynomial ℝ, ∀ x : ℝ, σ x = p.eval x)
    {K : Set (EuclideanSpace ℝ (Fin d))} {f : EuclideanSpace ℝ (Fin d) → ℝ} {ε : ℝ}
    (hK : IsCompact K) (hf : ContinuousOn f K) (hε : 0 < ε) :
    ∃ (N : ℕ) (W₁ : Matrix (Fin N) (Fin d) ℝ) (b₁ w₂ : Fin N → ℝ) (b₂ : ℝ),
      ∀ x ∈ K,
        |(ANN.singleHiddenLayer W₁ b₁ w₂ b₂).realizeEuclidScalar σ rfl rfl x - f x| < ε := by
  rcases K.eq_empty_or_nonempty with rfl | _
  · exact ⟨0, 0, 0, 0, 0, fun _ hx ↦ False.elim hx⟩
  · have : CompactSpace K := isCompact_iff_compactSpace.mp hK
    let G : Set C(K, ℝ) := {g | ∃ u c, g = cosRidgeMap K u c}
    have hone : (1 : C(K, ℝ)) ∈ Submodule.span ℝ G :=
      Submodule.subset_span ⟨0, 0, by ext x; simp [cosRidgeMap]⟩
    let A : Subalgebra ℝ C(K, ℝ) :=
      (Submodule.span ℝ G).toSubalgebra hone fun _ _ ha hb ↦ mul_mem_cosRidgeSpan K rfl ha hb
    have hA_sep : A.SeparatesPoints := fun x y hxy ↦ by
      have hnorm : 0 < ‖x.val - y.val‖ ^ 2 :=
        sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr (Subtype.coe_ne_coe.mpr hxy)))
      let u : EuclideanSpace ℝ (Fin d) := (Real.pi / ‖x.val - y.val‖ ^ 2) • (x.val - y.val)
      let c : ℝ := -@inner ℝ _ _ u y.val
      refine ⟨cosRidgeMap K u c, ⟨cosRidgeMap K u c, Submodule.subset_span ⟨u, c, rfl⟩, rfl⟩, ?_⟩
      have hin : @inner ℝ _ _ u x.val + c = Real.pi := by
        dsimp [c]; rw [← sub_eq_add_neg, ← inner_sub_right]
        simp only [u, inner_smul_left, RCLike.conj_to_real, real_inner_self_eq_norm_sq]
        exact div_mul_cancel₀ Real.pi hnorm.ne'
      simp only [cosRidgeMap, ContinuousMap.coe_mk, hin, Real.cos_pi, c, add_neg_cancel,
        Real.cos_zero]
      norm_num
    let approx : C(K, ℝ) → Prop := fun g ↦
      ∀ δ > 0, ∃ (N : ℕ) (W₁ : Matrix (Fin N) (Fin d) ℝ) (b₁ w₂ : Fin N → ℝ) (b₂ : ℝ),
        ∀ x : K, |(ANN.singleHiddenLayer W₁ b₁ w₂ b₂).realizeEuclidScalar σ rfl rfl x.val - g x| < δ
    have hgen : ∀ g ∈ G, approx g := by
      rintro _ ⟨u, c, rfl⟩ δ hδ
      have hu_cont : Continuous (fun z : EuclideanSpace ℝ (Fin d) ↦ @inner ℝ _ _ u z) :=
        continuous_const.inner (𝕜 := ℝ) continuous_id
      obtain ⟨M, hM⟩ := (hK.image hu_cont).isBounded.subset_closedBall 0
      have hmem_Icc : ∀ x : K, @inner ℝ _ _ u x.val ∈ Set.Icc (-M) M := fun x ↦ by
        have hx_ball := hM ⟨x.val, x.property, rfl⟩
        rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] at hx_ball
        exact abs_le.mp hx_ball
      obtain ⟨N, w₁, b₁, w₂, b₂, h1D⟩ :=
        exists_singleHiddenLayer1D_approx_Icc hσ hpoly (a := -M) (b := M)
          (f := fun t : ℝ ↦ Real.cos (t + c)) (by fun_prop) hδ
      let W₁ : Matrix (Fin N) (Fin d) ℝ := Matrix.of fun k j ↦ w₁ k * u.ofLp j
      refine ⟨N, W₁, b₁, w₂, b₂, fun x ↦ ?_⟩
      have hmul_vec : ∀ k : Fin N, (W₁.mulVec x.val.ofLp) k = w₁ k * @inner ℝ _ _ u x.val :=
          fun k ↦ by
        simp only [W₁, Matrix.mulVec, dotProduct, Matrix.of_apply, mul_assoc, ← Finset.mul_sum,
          EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
        congr 1; exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
      have heval : (ANN.singleHiddenLayer W₁ b₁ w₂ b₂).realizeEuclidScalar σ rfl rfl x.val =
          (ANN.singleHiddenLayer1D w₁ b₁ w₂ b₂).realize σ (fun _ ↦ @inner ℝ _ _ u x.val) 0 := by
        rw [ANN.realizeEuclidScalar_singleHiddenLayer, ANN.realize_singleHiddenLayer1D]
        simp only [hmul_vec]
      rw [heval]
      exact h1D (@inner ℝ _ _ u x.val) (hmem_Icc x)
    have hspan : ∀ p ∈ Submodule.span ℝ G, approx p := fun p hp ↦ by
      induction hp using Submodule.span_induction with
      | mem g hg => exact hgen g hg
      | zero =>
        intro δ hδ
        refine ⟨0, 0, 0, 0, 0, fun _ ↦ ?_⟩
        rw [ANN.realizeEuclidScalar_singleHiddenLayer]
        simpa using hδ
      | add _ _ _ _ ih₁ ih₂ =>
        intro δ hδ
        obtain ⟨N₁, W₁, b₁, w₂, b₂, h₁⟩ := ih₁ (δ / 2) (half_pos hδ)
        obtain ⟨N₂, W₁', b₁', w₂', b₂', h₂⟩ := ih₂ (δ / 2) (half_pos hδ)
        let W : Matrix (Fin (N₁ + N₂)) (Fin d) ℝ :=
          Matrix.of fun k j ↦ Fin.addCases (fun i ↦ W₁ i j) (fun i ↦ W₁' i j) k
        refine ⟨N₁ + N₂, W, Fin.addCases b₁ b₁', Fin.addCases w₂ w₂', b₂ + b₂', fun x ↦ ?_⟩
        rw [ANN.realizeEuclidScalar_singleHiddenLayer, Fin.sum_univ_add]
        have hl : ∀ i : Fin N₁, (W.mulVec x.val.ofLp) (Fin.castAdd N₂ i) =
            (W₁.mulVec x.val.ofLp) i :=
          fun i ↦ by simp [W, Matrix.mulVec, dotProduct]
        have hr : ∀ i : Fin N₂, (W.mulVec x.val.ofLp) (Fin.natAdd N₁ i) =
            (W₁'.mulVec x.val.ofLp) i :=
          fun i ↦ by simp [W, Matrix.mulVec, dotProduct]
        have h1' := h₁ x
        have h2' := h₂ x
        rw [ANN.realizeEuclidScalar_singleHiddenLayer] at h1' h2'
        simp only [Fin.addCases_left, Fin.addCases_right, hl, hr, add_apply]
        calc
          |(∑ i : Fin N₁, w₂ i * σ ((W₁.mulVec x.val.ofLp) i + b₁ i) +
              ∑ i : Fin N₂, w₂' i * σ ((W₁'.mulVec x.val.ofLp) i + b₁' i)) + (b₂ + b₂') -
              (_ + _)|
            = |((∑ i : Fin N₁, w₂ i * σ ((W₁.mulVec x.val.ofLp) i + b₁ i) + b₂) - _) +
                ((∑ i : Fin N₂, w₂' i * σ ((W₁'.mulVec x.val.ofLp) i + b₁' i) + b₂') - _)| := by
              ring_nf
          _ ≤ _ := abs_add_le _ _
          _ < δ / 2 + δ / 2 := add_lt_add h1' h2'
          _ = δ := add_halves δ
      | smul c g _ ih =>
        intro δ hδ
        rcases eq_or_ne c 0 with rfl | hc
        · refine ⟨0, 0, 0, 0, 0, fun _ ↦ ?_⟩
          rw [ANN.realizeEuclidScalar_singleHiddenLayer]
          simpa using hδ
        · have hc_abs : 0 < |c| := abs_pos.mpr hc
          obtain ⟨N, W₁, b₁, w₂, b₂, h⟩ := ih (δ / |c|) (div_pos hδ hc_abs)
          refine ⟨N, W₁, b₁, fun k ↦ c * w₂ k, c * b₂, fun x ↦ ?_⟩
          have hx := h x
          rw [ANN.realizeEuclidScalar_singleHiddenLayer] at hx ⊢
          simp only [smul_apply, smul_eq_mul]
          have hsum_c : (∑ k : Fin N, c * w₂ k * σ ((W₁.mulVec x.val.ofLp) k + b₁ k)) =
              c * ∑ k : Fin N, w₂ k * σ ((W₁.mulVec x.val.ofLp) k + b₁ k) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun k _ ↦ by ring
          have hfac :
              (∑ k : Fin N, c * w₂ k * σ ((W₁.mulVec x.val.ofLp) k + b₁ k) + c * b₂) - c * g x =
                c * ((∑ k : Fin N, w₂ k * σ ((W₁.mulVec x.val.ofLp) k + b₁ k) + b₂) - g x) := by
            rw [hsum_c]
            ring
          rw [hfac, abs_mul]
          exact (mul_lt_mul_of_pos_left hx hc_abs).trans_eq (mul_div_cancel₀ δ hc_abs.ne')
    let fK : C(K, ℝ) := ⟨K.domRestrict f, continuousOn_iff_continuous_domRestrict.mp hf⟩
    obtain ⟨⟨p, hp⟩, hpf⟩ :=
      ContinuousMap.exists_mem_subalgebra_near_continuousMap_of_separatesPoints A hA_sep fK
        (ε / 2) (half_pos hε)
    obtain ⟨N, W₁, b₁, w₂, b₂, hnet⟩ := hspan p hp (ε / 2) (half_pos hε)
    refine ⟨N, W₁, b₁, w₂, b₂, fun x hx ↦ ?_⟩
    have hp_pt : |p ⟨x, hx⟩ - f x| < ε / 2 := by
      have hle := ContinuousMap.norm_coe_le_norm (p - fK) ⟨x, hx⟩
      rw [sub_apply, Real.norm_eq_abs] at hle
      exact lt_of_le_of_lt hle hpf
    calc
      |(ANN.singleHiddenLayer W₁ b₁ w₂ b₂).realizeEuclidScalar σ rfl rfl x - f x|
        ≤ |(ANN.singleHiddenLayer W₁ b₁ w₂ b₂).realizeEuclidScalar σ rfl rfl x - p ⟨x, hx⟩| +
            |p ⟨x, hx⟩ - f x| := by
          simpa [sub_add_sub_cancel] using
            abs_add_le ((ANN.singleHiddenLayer W₁ b₁ w₂ b₂).realizeEuclidScalar σ rfl rfl x -
              p ⟨x, hx⟩) (p ⟨x, hx⟩ - f x)
      _ < ε / 2 + ε / 2 := add_lt_add (hnet ⟨x, hx⟩) hp_pt
      _ = ε := add_halves ε

private lemma norm_euclid_le_sum_abs {d : ℕ} (v : EuclideanSpace ℝ (Fin d)) :
    ‖v‖ ≤ ∑ j : Fin d, |v.ofLp j| := by
  rw [EuclideanSpace.norm_eq, Real.sqrt_le_iff]
  refine ⟨Finset.sum_nonneg fun j _ ↦ abs_nonneg _, ?_⟩
  simp only [Real.norm_eq_abs]
  exact Finset.sum_sq_le_sq_sum_of_nonneg fun j _ ↦ abs_nonneg _

/-- **Vector-Valued Pinkus Universal Approximation Theorem**: on every compact subset
`X ⊆ EuclideanSpace ℝ (Fin n)`, every continuous map
`g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin d)` on `X` can be uniformly approximated
in Euclidean norm within `< ε` by a `σ`-activated single-hidden-layer network
`ANN.singleHiddenLayerVec W₁ b₁ W₂ b₂` for any continuous non-polynomial activation `σ : ℝ → ℝ`. -/
theorem exists_singleHiddenLayerVec_approx_compact {n d : ℕ} {σ : ℝ → ℝ}
    (hσ : Continuous σ) (hpoly : ¬ ∃ p : Polynomial ℝ, ∀ x : ℝ, σ x = p.eval x)
    {X : Set (EuclideanSpace ℝ (Fin n))}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin d)} {ε : ℝ}
    (hX : IsCompact X) (hg : ContinuousOn g X) (hε : 0 < ε) :
    ∃ (N : ℕ) (W₁ : Matrix (Fin N) (Fin n) ℝ) (b₁ : Fin N → ℝ)
      (W₂ : Matrix (Fin d) (Fin N) ℝ) (b₂ : Fin d → ℝ),
      ∀ x ∈ X,
        ‖(WithLp.toLp 2 ((ANN.singleHiddenLayerVec W₁ b₁ W₂ b₂).realize σ x.ofLp) :
          EuclideanSpace ℝ (Fin d)) - g x‖ < ε := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · refine ⟨0, 0, 0, 0, 0, fun x _ ↦ ?_⟩
    have hzero : (WithLp.toLp 2
        ((ANN.singleHiddenLayerVec (0 : Matrix (Fin 0) (Fin n) ℝ)
          (0 : Fin 0 → ℝ) (0 : Matrix (Fin 0) (Fin 0) ℝ) (0 : Fin 0 → ℝ)).realize σ
          x.ofLp) : EuclideanSpace ℝ (Fin 0)) - g x = 0 := by
      ext j
      exact Fin.elim0 j
    rw [hzero, norm_zero]
    exact hε
  · have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
    let δ : ℝ := ε / (2 * (d : ℝ))
    have hδ : 0 < δ := by positivity
    have hcoord : ∀ j : Fin d, ∃ (Nj : ℕ) (W₁j : Matrix (Fin Nj) (Fin n) ℝ)
        (b₁j w₂j : Fin Nj → ℝ) (b₂j : ℝ),
        ∀ x ∈ X,
          |(ANN.singleHiddenLayer W₁j b₁j w₂j b₂j).realizeEuclidScalar σ rfl rfl x -
            g x j| < δ := by
      intro j
      have hgj : ContinuousOn (fun x : EuclideanSpace ℝ (Fin n) ↦ g x j) X :=
        (PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) j).comp_continuousOn hg
      exact exists_singleHiddenLayer_approx_compact hσ hpoly hX hgj hδ
    choose Nj W₁j b₁j w₂j b₂j happrox_j using hcoord
    let N : ℕ := ∑ j : Fin d, Nj j
    let W₁ : Matrix (Fin N) (Fin n) ℝ :=
      Matrix.of fun idx l ↦ W₁j (finSigmaFinEquiv.symm idx).1 (finSigmaFinEquiv.symm idx).2 l
    let b₁ : Fin N → ℝ :=
      fun idx ↦ b₁j (finSigmaFinEquiv.symm idx).1 (finSigmaFinEquiv.symm idx).2
    let W₂ : Matrix (Fin d) (Fin N) ℝ :=
      Matrix.of fun j idx ↦
        if h : (finSigmaFinEquiv.symm idx).1 = j then
          w₂j j ((finSigmaFinEquiv.symm idx).2.cast (congrArg Nj h))
        else 0
    refine ⟨N, W₁, b₁, W₂, b₂j, fun x hx ↦ ?_⟩
    have hcoord_err : ∀ j : Fin d,
        |((ANN.singleHiddenLayerVec W₁ b₁ W₂ b₂j).realize σ x.ofLp) j - g x j| < δ := by
      intro j
      rw [ANN.realize_singleHiddenLayerVec_apply]
      have hsum_split :
          (∑ idx : Fin N, W₂ j idx * σ ((W₁.mulVec x.ofLp) idx + b₁ idx)) =
            ∑ m : Fin d, ∑ k : Fin (Nj m),
              W₂ j (finSigmaFinEquiv ⟨m, k⟩) *
                σ ((W₁.mulVec x.ofLp) (finSigmaFinEquiv ⟨m, k⟩) +
                  b₁ (finSigmaFinEquiv ⟨m, k⟩)) := by
        rw [← Equiv.sum_comp finSigmaFinEquiv, Fintype.sum_sigma]
      have hsum_j :
          (∑ idx : Fin N, W₂ j idx * σ ((W₁.mulVec x.ofLp) idx + b₁ idx)) =
            ∑ k : Fin (Nj j), w₂j j k * σ ((W₁j j |>.mulVec x.ofLp) k + b₁j j k) := by
        rw [hsum_split, Finset.sum_eq_single j]
        · refine Finset.sum_congr rfl fun k _ ↦ ?_
          have hsymm : finSigmaFinEquiv.symm (finSigmaFinEquiv ⟨j, k⟩) = ⟨j, k⟩ :=
            Equiv.symm_apply_apply finSigmaFinEquiv ⟨j, k⟩
          have hmul_row : (W₁.mulVec x.ofLp) (finSigmaFinEquiv ⟨j, k⟩) =
              (W₁j j |>.mulVec x.ofLp) k := by
            dsimp only [W₁, Matrix.mulVec, dotProduct, Matrix.of_apply]
            rw [hsymm]
          dsimp only [W₂, b₁, Matrix.of_apply]
          rw [hsymm]
          simp [hmul_row]
        · intro m _ hmj
          refine Finset.sum_eq_zero fun k _ ↦ ?_
          simp [W₂, hmj]
        · intro hj'; exact False.elim (hj' (Finset.mem_univ j))
      rw [hsum_j]
      have hj := happrox_j j x hx
      rw [ANN.realizeEuclidScalar_singleHiddenLayer] at hj
      exact hj
    calc
      ‖(WithLp.toLp 2 ((ANN.singleHiddenLayerVec W₁ b₁ W₂ b₂j).realize σ x.ofLp) :
          EuclideanSpace ℝ (Fin d)) - g x‖
        ≤ ∑ j : Fin d,
            |((WithLp.toLp 2 ((ANN.singleHiddenLayerVec W₁ b₁ W₂ b₂j).realize σ x.ofLp) :
              EuclideanSpace ℝ (Fin d)) - g x).ofLp j| :=
          norm_euclid_le_sum_abs _
      _ = ∑ j : Fin d,
            |((ANN.singleHiddenLayerVec W₁ b₁ W₂ b₂j).realize σ x.ofLp) j - g x j| :=
          Finset.sum_congr rfl fun _ _ ↦ rfl
      _ ≤ ∑ _j : Fin d, δ := Finset.sum_le_sum fun j _ ↦ (hcoord_err j).le
      _ = (d : ℝ) * δ := by simp
      _ = ε / 2 := by
          dsimp [δ]
          have hd_ne : (d : ℝ) ≠ 0 := hd_pos.ne'
          field_simp [hd_ne]
      _ < ε := half_lt_self hε

/-- **Hadamard-Sum Form of Vector-Valued Pinkus Universal Approximation**: for every continuous
non-polynomial activation `σ : ℝ → ℝ` and every continuous map
`g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin d)` on a compact set `X`, there exist
`P : ℕ` and families `W : Fin P → Fin d → ℝ`, `A : Fin P → Matrix (Fin d) (Fin n) ℝ`, and
`B : Fin P → Fin d → ℝ` whose entrywise Hadamard sum
`∑ i : Fin P, hadamardVec (W i) (multidimAct σ ((A i).mulVec x.ofLp + B i))` approximates `g`
uniformly within `< ε` on `X`. -/
theorem exists_hadamardSumVec_approx_compact {n d : ℕ} {σ : ℝ → ℝ}
    (hσ : Continuous σ) (hpoly : ¬ ∃ p : Polynomial ℝ, ∀ x : ℝ, σ x = p.eval x)
    {X : Set (EuclideanSpace ℝ (Fin n))}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin d)} {ε : ℝ}
    (hX : IsCompact X) (hg : ContinuousOn g X) (hε : 0 < ε) :
    ∃ (P : ℕ) (W : Fin P → Fin d → ℝ) (A : Fin P → Matrix (Fin d) (Fin n) ℝ)
      (B : Fin P → Fin d → ℝ),
      ∀ x ∈ X,
        ‖(WithLp.toLp 2
          (∑ i : Fin P, hadamardVec (W i) (multidimAct σ ((A i).mulVec x.ofLp + B i))) :
          EuclideanSpace ℝ (Fin d)) - g x‖ < ε := by
  have hne_zero : ∃ θ₀ : ℝ, σ θ₀ ≠ 0 := by
    by_contra! h0
    exact hpoly ⟨0, fun x ↦ by simpa using h0 x⟩
  obtain ⟨θ₀, hθ₀⟩ := hne_zero
  obtain ⟨N, W₁, b₁, W₂, b₂, happrox⟩ :=
    exists_singleHiddenLayerVec_approx_compact hσ hpoly hX hg hε
  let W : Fin (N + 1) → Fin d → ℝ :=
    Fin.snoc (fun k j ↦ W₂ j k) (fun j ↦ b₂ j / σ θ₀)
  let A : Fin (N + 1) → Matrix (Fin d) (Fin n) ℝ :=
    Fin.snoc (fun k ↦ Matrix.of fun _ l ↦ W₁ k l) 0
  let B : Fin (N + 1) → Fin d → ℝ :=
    Fin.snoc (fun k _ ↦ b₁ k) (fun _ ↦ θ₀)
  refine ⟨N + 1, W, A, B, fun x hx ↦ ?_⟩
  have heq : (∑ i : Fin (N + 1), hadamardVec (W i) (multidimAct σ ((A i).mulVec x.ofLp + B i))) =
      (ANN.singleHiddenLayerVec W₁ b₁ W₂ b₂).realize σ x.ofLp := by
    ext j
    simp only [Finset.sum_apply, Fin.sum_univ_castSucc, W, A, B, Fin.snoc_castSucc, Fin.snoc_last,
      hadamardVec_apply, multidimAct_apply, Pi.add_apply,
      ANN.realize_singleHiddenLayerVec_apply]
    have h1 : (∑ k : Fin N, W₂ j k * σ (((Matrix.of fun (_ : Fin d) l ↦ W₁ k l).mulVec x.ofLp) j +
        b₁ k)) = ∑ k : Fin N, W₂ j k * σ ((W₁.mulVec x.ofLp) k + b₁ k) := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp [Matrix.mulVec, dotProduct]
    have hlast : (b₂ j / σ θ₀) * σ (((0 : Matrix (Fin d) (Fin n) ℝ).mulVec x.ofLp) j + θ₀) =
        b₂ j := by
      simp [div_mul_cancel₀ _ hθ₀]
    rw [h1, hlast]
  rw [heq]
  exact happrox x hx

/-- **Polynomial Activation Non-Universality Witness**: when `σ(t) = t ^ 2` (a polynomial of
degree `2`), no univariate single-hidden-layer network `ANN.singleHiddenLayer1D` of any width `N`
can approximate `x ↦ x ^ 3` uniformly within `< 1 / 4` on `Set.Icc (-1) 1`. -/
theorem not_exists_singleHiddenLayer1D_poly_approx_Icc {N : ℕ}
    (w₁ b₁ w₂ : Fin N → ℝ) (b₂ : ℝ) :
    ∃ x ∈ Set.Icc (-1 : ℝ) 1,
      1 / 4 ≤ |(ANN.singleHiddenLayer1D w₁ b₁ w₂ b₂).realize (fun t : ℝ ↦ t ^ 2)
        (fun _ ↦ x) 0 - x ^ 3| := by
  by_contra! h
  have hm1 := abs_lt.mp (h (-1) ⟨by norm_num, by norm_num⟩)
  have hmhalf := abs_lt.mp (h (-1 / 2) ⟨by norm_num, by norm_num⟩)
  have hphalf := abs_lt.mp (h (1 / 2) ⟨by norm_num, by norm_num⟩)
  have hp1 := abs_lt.mp (h 1 ⟨by norm_num, by norm_num⟩)
  simp only [ANN.realize_singleHiddenLayer1D] at hm1 hmhalf hphalf hp1
  have hquad : ∀ k : Fin N,
      w₂ k * (w₁ k * 1 + b₁ k) ^ 2 - w₂ k * (w₁ k * (-1) + b₁ k) ^ 2 -
        2 * (w₂ k * (w₁ k * (1 / 2) + b₁ k) ^ 2 - w₂ k * (w₁ k * (-1 / 2) + b₁ k) ^ 2) = 0 := by
    intro k
    ring
  have hsum_zero :
      (∑ k : Fin N, w₂ k * (w₁ k * 1 + b₁ k) ^ 2 + b₂) -
        (∑ k : Fin N, w₂ k * (w₁ k * (-1) + b₁ k) ^ 2 + b₂) -
        2 * ((∑ k : Fin N, w₂ k * (w₁ k * (1 / 2) + b₁ k) ^ 2 + b₂) -
          (∑ k : Fin N, w₂ k * (w₁ k * (-1 / 2) + b₁ k) ^ 2 + b₂)) = 0 := by
    have hcomb : ∀ x y u v : ℝ,
        (x + b₂) - (y + b₂) - 2 * ((u + b₂) - (v + b₂)) =
          (x - y) - 2 * (u - v) := fun _ _ _ _ ↦ by ring
    rw [hcomb, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, Finset.mul_sum,
      ← Finset.sum_sub_distrib]
    exact Finset.sum_eq_zero fun k _ ↦ hquad k
  linarith [hm1.1, hm1.2, hmhalf.1, hmhalf.2, hphalf.1, hphalf.2, hp1.1, hp1.2]

end PinkusTheorems

end NeuralNetwork
