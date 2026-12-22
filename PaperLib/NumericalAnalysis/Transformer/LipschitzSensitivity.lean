module

public import PaperLib.Analysis.Matrix.SinkhornScaling.Taylor
public import Mathlib.Analysis.Matrix.Normed
public import TauCeti.Analysis.Matrix.L2OpNorm

import PaperLib.Analysis.Matrix.OperatorNormFrobenius
import PaperLib.Analysis.Matrix.OrthogonalProcrustes
import PaperLib.Analysis.Matrix.SingularSubspacePerturbation
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pi
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import TauCeti.Analysis.Matrix.Frobenius

/-!
# Softmax Lipschitz Continuity and Single-Head Attention Perturbation Sensitivity

This module develops quantitative Lipschitz continuity estimates for finite-set softmax weights,
Frobenius and Euclidean operator-norm bounds for `Matrix.rowSoftmax` and bilinear congruence maps,
perturbation bounds for single-head self-attention blocks over arbitrary finite index sets, and
concrete `Fin 2` non-vacuity witnesses:

1. **Finite-set softmax Lipschitz continuity (`NeuralNetwork.norm_toLp2_softmax_sub_le`,
   `NeuralNetwork.sum_abs_softmax_sub_le_two_mul_sup`,
   `NeuralNetwork.sum_abs_softmax_sub_le_two_mul_fold`)**: along line segments
   $z(t) = z' + t (z - z')$, the softmax Jacobian $J(p) = \mathrm{diag}(p) - p p^\top$
   satisfies $\|J(p) h\|_2 \le \|h\|_2$ ($L_{\mathrm{sm}} = 1$ in $\ell^2$) and
   $\|J(p) h\|_1 \le 2 \|h\|_\infty$, yielding global $\ell^2$ non-expansiveness and
   $\ell^\infty \to \ell^1$ Lipschitz constant $2$ on arbitrary finite index sets.
2. **Row-wise matrix softmax and bilinear congruence estimates (`Matrix.rowSoftmax_nonneg`,
   `Matrix.rowSoftmax_le_one`, `Matrix.frobenius_norm_rowSoftmax_sub_le`,
   `Matrix.frobenius_norm_rowSoftmax_le_sqrt`, `Matrix.l2_opNorm_rowSoftmax_le_sqrt`,
   `Matrix.frobenius_norm_conj_sub_le`)**: row-wise application of `Matrix.rowSoftmax` is
   $1$-Lipschitz in Frobenius norm, has Frobenius and Euclidean operator norms bounded by
   $\sqrt{|\iota|}$, and combines with mixed operator--Frobenius submultiplicativity to give
   $\|X (W - W') X^\top\|_F \le \|X\|_{\mathrm{op}}^2 \|W - W'\|_F$.
3. **Single-head attention perturbation bounds (`NeuralNetwork.attentionHeadMatrix`,
   `NeuralNetwork.frobenius_norm_rowSoftmax_bilinear_sub_le`,
   `NeuralNetwork.frobenius_norm_attention_value_sub_le`,
   `NeuralNetwork.frobenius_norm_attentionHeadMatrix_sub_le`)**: quantitative Frobenius-norm
   perturbation bounds for single-head self-attention
   $(\mathrm{rowSoftmax}(X W_{qk} X^\top) X W_v)_\sigma W_c$ over arbitrary finite index sets
   $(\iota, \kappa, \mu)$ under simultaneous perturbations of $(W_{qk}, W_v, W_c)$ when $\sigma$ is
   $L_\sigma$-Lipschitz with $\sigma(0) = 0$.
4. **Non-vacuity witnesses (`NeuralNetwork.softmax_fin2_lipschitz_witness`,
   `NeuralNetwork.attentionHeadMatrix_perturbation_witness`)**: explicit `Fin 2` witnesses
   verifying strict positivity and joint satisfiability of the Lipschitz and attention perturbation
   bounds.

## Main declarations

- `NeuralNetwork.norm_toLp2_softmax_sub_le`, `NeuralNetwork.norm_toLp2_univ_softmax_sub_le`,
  `NeuralNetwork.norm_toLp2_masked_softmax_sub_le`,
  `NeuralNetwork.sum_abs_softmax_sub_le_two_mul_sup`,
  `NeuralNetwork.sum_abs_softmax_sub_le_two_mul_fold`: $\ell^2$ and $\ell^\infty \to \ell^1$
  Lipschitz bounds for `Finset.softmax`.
- `Matrix.rowSoftmax_nonneg`, `Matrix.rowSoftmax_le_one`,
  `Matrix.frobenius_norm_rowSoftmax_sub_le`, `Matrix.frobenius_norm_rowSoftmax_le_sqrt`,
  `Matrix.l2_opNorm_rowSoftmax_le_sqrt`, `Matrix.frobenius_norm_conj_sub_le`: entrywise bounds,
  Frobenius Lipschitz continuity, norm bounds for `Matrix.rowSoftmax`, and bilinear congruence
  sensitivity.
- `NeuralNetwork.attentionHeadMatrix`, `NeuralNetwork.attentionHeadMatrix_def`,
  `NeuralNetwork.attentionHeadMatrix_apply`,
  `NeuralNetwork.frobenius_norm_rowSoftmax_bilinear_sub_le`,
  `NeuralNetwork.frobenius_norm_attention_value_sub_le`,
  `NeuralNetwork.frobenius_norm_attentionHeadMatrix_sub_le`,
  `NeuralNetwork.frobenius_norm_attentionHeadMatrix_sub_le_lipschitzWith`: single-head attention
  operator and perturbation bounds over finite index sets.
- `NeuralNetwork.softmax_fin2_lipschitz_witness`,
  `NeuralNetwork.attentionHeadMatrix_perturbation_witness`: concrete `Fin 2` witnesses.

## References

* Lan V. Truong, *On Generalisation Error Bounds for Transformers*, arXiv:2410.11500 (2024)
  (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open scoped Matrix

/-! ### 1. Finite-Set Softmax Lipschitz Bounds -/

namespace NeuralNetwork

section SoftmaxLipschitz

private lemma sum_subtype_coe {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    (∑ x : s, f x.val) = ∑ x ∈ s, f x := by
  rw [← Finset.sum_attach s f]
  rfl

private lemma hasDerivAt_pi_fun {α : Type*} [Finite α] {f : ℝ → α → ℝ} {f' : α → ℝ} {t : ℝ}
    (hf : ∀ i : α, HasDerivAt (fun u ↦ f u i) (f' i) t) :
    HasDerivAt f f' t := by
  have := Fintype.ofFinite α
  have h := (hasFDerivAt_pi.mpr fun i ↦ (hf i).hasFDerivAt).hasDerivAt
  convert h using 1
  ext i
  simp

private lemma hasDerivAt_softmax_segment {ι : Type*} {s : Finset ι} (hs : s.Nonempty)
    (z z' : ι → ℝ) (i : ι) (t : ℝ) :
    HasDerivAt (fun u : ℝ ↦ s.softmax (fun r ↦ z' r + u * (z r - z' r)) i)
      (s.softmax (fun r ↦ z' r + t * (z r - z' r)) i *
        ((z i - z' i) -
          ∑ j ∈ s, s.softmax (fun r ↦ z' r + t * (z r - z' r)) j * (z j - z' j))) t := by
  let γ : ℝ → ι → ℝ := fun u r ↦ z' r + u * (z r - z' r)
  have hγ : ∀ r : ι, HasDerivAt (fun u : ℝ ↦ γ u r) (z r - z' r) t := by
    intro r
    have h1 : HasDerivAt (fun u : ℝ ↦ z' r + u * (z r - z' r)) (0 + 1 * (z r - z' r)) t :=
      (hasDerivAt_const t (z' r)).add ((hasDerivAt_id t).mul_const (z r - z' r))
    simpa only [zero_add, one_mul] using h1
  have hexp : ∀ r : ι,
      HasDerivAt (fun u : ℝ ↦ Real.exp (γ u r)) (Real.exp (γ t r) * (z r - z' r)) t := by
    intro r
    exact (Real.hasDerivAt_exp (γ t r)).comp t (hγ r)
  have hsum : HasDerivAt (fun u : ℝ ↦ ∑ j ∈ s, Real.exp (γ u j))
      (∑ j ∈ s, Real.exp (γ t j) * (z j - z' j)) t := by
    have hsum1 := HasDerivAt.sum fun j (_ : j ∈ s) ↦ hexp j
    have hsum_fn : (∑ j ∈ s, fun u : ℝ ↦ Real.exp (γ u j)) =
        fun u : ℝ ↦ ∑ j ∈ s, Real.exp (γ u j) := by
      ext u
      simp
    rwa [hsum_fn] at hsum1
  have hZ_ne : (∑ j ∈ s, Real.exp (γ t j)) ≠ 0 := (Finset.sum_exp_pos s hs (γ t)).ne'
  have hdiv : HasDerivAt (fun u : ℝ ↦ Real.exp (γ u i) / ∑ j ∈ s, Real.exp (γ u j))
      (((Real.exp (γ t i) * (z i - z' i)) * (∑ j ∈ s, Real.exp (γ t j)) -
        Real.exp (γ t i) * (∑ j ∈ s, Real.exp (γ t j) * (z j - z' j))) /
        (∑ j ∈ s, Real.exp (γ t j)) ^ 2) t :=
    (hexp i).div hsum hZ_ne
  have hfun : (fun u : ℝ ↦ Real.exp (γ u i) / ∑ j ∈ s, Real.exp (γ u j)) =
      fun u : ℝ ↦ s.softmax (γ u) i := by
    ext u
    rw [Finset.softmax_apply]
  rw [hfun] at hdiv
  convert hdiv using 1
  set Z : ℝ := ∑ j ∈ s, Real.exp (γ t j)
  have hp : ∀ r : ι, s.softmax (γ t) r = Real.exp (γ t r) / Z := fun r ↦
    Finset.softmax_apply s (γ t) r
  rw [hp i]
  have hsum_eq : ∑ j ∈ s, s.softmax (γ t) j * (z j - z' j) =
      (∑ j ∈ s, Real.exp (γ t j) * (z j - z' j)) / Z := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hp j, div_mul_eq_mul_div]
  rw [hsum_eq, mul_sub, div_mul_div_comm, ← sq]
  field_simp [hZ_ne]

private lemma sum_softmax_jac_sq_le {ι : Type*} {s : Finset ι} (hs : s.Nonempty)
    (w h : ι → ℝ) :
    ∑ i ∈ s, (s.softmax w i * (h i - ∑ j ∈ s, s.softmax w j * h j)) ^ 2 ≤
      ∑ i ∈ s, h i ^ 2 := by
  set p : ι → ℝ := s.softmax w
  set μ : ℝ := ∑ j ∈ s, p j * h j
  have hp_sum : ∑ i ∈ s, p i = 1 := Finset.sum_softmax hs w
  have hp_nonneg : ∀ i : ι, 0 ≤ p i := fun i ↦ Finset.softmax_nonneg s w i
  have hp_le_one : ∀ i ∈ s, p i ≤ 1 := fun i hi ↦ Finset.softmax_le_one w hi
  have hstep1 : ∑ i ∈ s, (p i * (h i - μ)) ^ 2 ≤ ∑ i ∈ s, p i * (h i - μ) ^ 2 := by
    refine Finset.sum_le_sum fun i hi ↦ ?_
    have hpsq : p i ^ 2 ≤ p i := by nlinarith [hp_nonneg i, hp_le_one i hi]
    calc
      (p i * (h i - μ)) ^ 2 = p i ^ 2 * (h i - μ) ^ 2 := by ring
      _ ≤ p i * (h i - μ) ^ 2 := mul_le_mul_of_nonneg_right hpsq (sq_nonneg _)
  have hstep2 : ∑ i ∈ s, p i * (h i - μ) ^ 2 = (∑ i ∈ s, p i * h i ^ 2) - μ ^ 2 := by
    calc
      ∑ i ∈ s, p i * (h i - μ) ^ 2
        = ∑ i ∈ s, (p i * h i ^ 2 - 2 * μ * (p i * h i) + μ ^ 2 * p i) :=
          Finset.sum_congr rfl fun i _ ↦ by ring
      _ = (∑ i ∈ s, p i * h i ^ 2) - 2 * μ * (∑ i ∈ s, p i * h i) + μ ^ 2 * (∑ i ∈ s, p i) := by
          rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      _ = (∑ i ∈ s, p i * h i ^ 2) - 2 * μ * μ + μ ^ 2 * 1 := by rw [hp_sum]
      _ = (∑ i ∈ s, p i * h i ^ 2) - μ ^ 2 := by ring
  calc
    ∑ i ∈ s, (p i * (h i - μ)) ^ 2
      ≤ ∑ i ∈ s, p i * (h i - μ) ^ 2 := hstep1
    _ = (∑ i ∈ s, p i * h i ^ 2) - μ ^ 2 := hstep2
    _ ≤ ∑ i ∈ s, p i * h i ^ 2 := sub_le_self _ (sq_nonneg μ)
    _ ≤ ∑ i ∈ s, 1 * h i ^ 2 :=
        Finset.sum_le_sum fun i hi ↦ mul_le_mul_of_nonneg_right (hp_le_one i hi) (sq_nonneg _)
    _ = ∑ i ∈ s, h i ^ 2 := Finset.sum_congr rfl fun i _ ↦ one_mul _

/-- Global `ℓ²` Lipschitz continuity of `Finset.softmax` with constant `L_sm = 1` on any finite
index set `s : Finset ι`. -/
theorem norm_toLp2_softmax_sub_le {ι : Type*} (s : Finset ι) (z z' : ι → ℝ) :
    ‖WithLp.toLp 2 (fun i : s ↦ s.softmax z i - s.softmax z' i)‖ ≤
      ‖WithLp.toLp 2 (fun i : s ↦ z i - z' i)‖ := by
  by_cases hs : s.Nonempty
  · let γ : ℝ → ι → ℝ := fun u r ↦ z' r + u * (z r - z' r)
    let φ : ℝ → PiLp 2 (fun _ : s ↦ ℝ) :=
      fun u ↦ WithLp.toLp 2 (fun i : s ↦ s.softmax (γ u) i)
    let e : (s → ℝ) →L[ℝ] PiLp 2 (fun _ : s ↦ ℝ) :=
      (PiLp.continuousLinearEquiv 2 ℝ (fun _ : s ↦ ℝ)).symm.toContinuousLinearMap
    let φ' : ℝ → PiLp 2 (fun _ : s ↦ ℝ) := fun t ↦
      WithLp.toLp 2 (fun i : s ↦
        s.softmax (γ t) i *
          ((z i - z' i) - ∑ j ∈ s, s.softmax (γ t) j * (z j - z' j)))
    have hderiv : ∀ t ∈ Set.Icc (0 : ℝ) 1,
        HasDerivWithinAt φ (φ' t) (Set.Icc (0 : ℝ) 1) t := by
      intro t _
      have hpi : HasDerivAt (fun u : ℝ ↦ fun i : s ↦ s.softmax (γ u) i)
          (fun i : s ↦ s.softmax (γ t) i *
            ((z i - z' i) - ∑ j ∈ s, s.softmax (γ t) j * (z j - z' j))) t :=
        hasDerivAt_pi_fun fun i ↦ hasDerivAt_softmax_segment hs z z' i.val t
      exact (e.hasFDerivAt.comp_hasDerivAt t hpi).hasDerivWithinAt
    have hbound : ∀ t ∈ Set.Ico (0 : ℝ) 1,
        ‖φ' t‖ ≤ ‖WithLp.toLp 2 (fun i : s ↦ z i - z' i)‖ := by
      intro t _
      refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
      rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
      simp only [Real.norm_eq_abs, sq_abs, φ']
      rw [sum_subtype_coe s (fun r ↦
            (s.softmax (γ t) r * ((z r - z' r) - ∑ j ∈ s, s.softmax (γ t) j * (z j - z' j))) ^ 2),
        sum_subtype_coe s (fun r ↦ (z r - z' r) ^ 2)]
      exact sum_softmax_jac_sq_le hs (γ t) (fun r ↦ z r - z' r)
    have hmv := norm_image_sub_le_of_norm_deriv_le_segment_01' hderiv hbound
    have hdiff : φ 1 - φ 0 = WithLp.toLp 2 (fun i : s ↦ s.softmax z i - s.softmax z' i) := by
      ext i
      simp [φ, γ]
    rwa [hdiff] at hmv
  · rw [Finset.not_nonempty_iff_eq_empty] at hs
    subst hs
    have hempty : IsEmpty (∅ : Finset ι) := ⟨fun x ↦ Finset.notMem_empty x.val x.property⟩
    have hzero : WithLp.toLp 2 (fun i : (∅ : Finset ι) ↦
        (∅ : Finset ι).softmax z i - (∅ : Finset ι).softmax z' i) = 0 :=
      Subsingleton.elim _ _
    rw [hzero, norm_zero]
    exact norm_nonneg _

/-- Global `ℓ²` Lipschitz continuity of `Finset.univ.softmax` with constant `L_sm = 1` on any
`Fintype ι`. -/
theorem norm_toLp2_univ_softmax_sub_le {ι : Type*} [Fintype ι] (z z' : ι → ℝ) :
    ‖WithLp.toLp 2 (fun i : ι ↦ Finset.univ.softmax z i - Finset.univ.softmax z' i)‖ ≤
      ‖WithLp.toLp 2 (fun i : ι ↦ z i - z' i)‖ := by
  have h := norm_toLp2_softmax_sub_le (Finset.univ : Finset ι) z z'
  have hsq := (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr h
  rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2] at hsq
  simp only [Real.norm_eq_abs, sq_abs] at hsq
  rw [sum_subtype_coe Finset.univ
        (fun r ↦ (Finset.univ.softmax z r - Finset.univ.softmax z' r) ^ 2),
    sum_subtype_coe Finset.univ (fun r ↦ (z r - z' r) ^ 2)] at hsq
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
  simpa only [Real.norm_eq_abs, sq_abs] using hsq

/-- Global `ℓ²` Lipschitz continuity of mask-restricted `Finset.softmax` with constant `L_sm = 1`.
-/
theorem norm_toLp2_masked_softmax_sub_le {ι : Type*} [Fintype ι] (s : Finset ι)
    [DecidablePred (· ∈ s)] (z z' : ι → ℝ) :
    ‖WithLp.toLp 2 (fun i : ι ↦ if i ∈ s then s.softmax z i - s.softmax z' i else 0)‖ ≤
      ‖WithLp.toLp 2 (fun i : ι ↦ z i - z' i)‖ := by
  classical
  have h := norm_toLp2_softmax_sub_le s z z'
  have hsq := (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr h
  rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2] at hsq
  simp only [Real.norm_eq_abs, sq_abs] at hsq
  rw [sum_subtype_coe s (fun r ↦ (s.softmax z r - s.softmax z' r) ^ 2),
    sum_subtype_coe s (fun r ↦ (z r - z' r) ^ 2)] at hsq
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
  simp only [Real.norm_eq_abs, sq_abs]
  have hleft :
      ∑ i : ι, (if i ∈ s then s.softmax z i - s.softmax z' i else 0) ^ 2 =
        ∑ i ∈ s, (s.softmax z i - s.softmax z' i) ^ 2 := by
    rw [← Fintype.sum_extend_by_zero s (fun i ↦ (s.softmax z i - s.softmax z' i) ^ 2)]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    split_ifs <;> simp
  have hright : ∑ i ∈ s, (z i - z' i) ^ 2 ≤ ∑ i : ι, (z i - z' i) ^ 2 :=
    Finset.sum_le_univ_sum_of_nonneg fun i ↦ sq_nonneg (z i - z' i)
  linarith

private lemma sum_abs_softmax_sub_le_two_mul_of_forall_le {ι : Type*} (s : Finset ι)
    (z z' : ι → ℝ) {M : ℝ} (hM0 : 0 ≤ M) (hM : ∀ i ∈ s, |z i - z' i| ≤ M) :
    ∑ i ∈ s, |s.softmax z i - s.softmax z' i| ≤ 2 * M := by
  by_cases hs : s.Nonempty
  · let γ : ℝ → ι → ℝ := fun u r ↦ z' r + u * (z r - z' r)
    let φ : ℝ → PiLp 1 (fun _ : s ↦ ℝ) :=
      fun u ↦ WithLp.toLp 1 (fun i : s ↦ s.softmax (γ u) i)
    let e : (s → ℝ) →L[ℝ] PiLp 1 (fun _ : s ↦ ℝ) :=
      (PiLp.continuousLinearEquiv 1 ℝ (fun _ : s ↦ ℝ)).symm.toContinuousLinearMap
    let φ' : ℝ → PiLp 1 (fun _ : s ↦ ℝ) := fun t ↦
      WithLp.toLp 1 (fun i : s ↦
        s.softmax (γ t) i *
          ((z i - z' i) - ∑ j ∈ s, s.softmax (γ t) j * (z j - z' j)))
    have hderiv : ∀ t ∈ Set.Icc (0 : ℝ) 1,
        HasDerivWithinAt φ (φ' t) (Set.Icc (0 : ℝ) 1) t := by
      intro t _
      have hpi : HasDerivAt (fun u : ℝ ↦ fun i : s ↦ s.softmax (γ u) i)
          (fun i : s ↦ s.softmax (γ t) i *
            ((z i - z' i) - ∑ j ∈ s, s.softmax (γ t) j * (z j - z' j))) t :=
        hasDerivAt_pi_fun fun i ↦ hasDerivAt_softmax_segment hs z z' i.val t
      exact (e.hasFDerivAt.comp_hasDerivAt t hpi).hasDerivWithinAt
    have hbound : ∀ t ∈ Set.Ico (0 : ℝ) 1, ‖φ' t‖ ≤ 2 * M := by
      intro t _
      rw [PiLp.norm_eq_of_L1]
      simp only [Real.norm_eq_abs, φ']
      rw [sum_subtype_coe s (fun r ↦
        |s.softmax (γ t) r * ((z r - z' r) - ∑ j ∈ s, s.softmax (γ t) j * (z j - z' j))|)]
      set p : ι → ℝ := s.softmax (γ t)
      set μ : ℝ := ∑ j ∈ s, p j * (z j - z' j)
      have hp_sum : ∑ i ∈ s, p i = 1 := Finset.sum_softmax hs (γ t)
      have hp_nonneg : ∀ i : ι, 0 ≤ p i := fun i ↦ Finset.softmax_nonneg s (γ t) i
      have hμ_abs : |μ| ≤ M := by
        calc
          |μ| ≤ ∑ j ∈ s, |p j * (z j - z' j)| := Finset.abs_sum_le_sum_abs _ _
          _ = ∑ j ∈ s, p j * |z j - z' j| :=
              Finset.sum_congr rfl fun j _ ↦ by rw [abs_mul, abs_of_nonneg (hp_nonneg j)]
          _ ≤ ∑ j ∈ s, p j * M :=
              Finset.sum_le_sum fun j hj ↦ mul_le_mul_of_nonneg_left (hM j hj) (hp_nonneg j)
          _ = (∑ j ∈ s, p j) * M := by rw [← Finset.sum_mul]
          _ = M := by rw [hp_sum, one_mul]
      calc
        ∑ i ∈ s, |p i * ((z i - z' i) - μ)|
          = ∑ i ∈ s, p i * |(z i - z' i) - μ| :=
            Finset.sum_congr rfl fun i _ ↦ by rw [abs_mul, abs_of_nonneg (hp_nonneg i)]
        _ ≤ ∑ i ∈ s, p i * (2 * M) := by
            refine Finset.sum_le_sum fun i hi ↦ mul_le_mul_of_nonneg_left ?_ (hp_nonneg i)
            have htri : |(z i - z' i) - μ| ≤ |z i - z' i| + |μ| := abs_sub _ _
            linarith [hM i hi, hμ_abs]
        _ = (∑ i ∈ s, p i) * (2 * M) := by rw [← Finset.sum_mul]
        _ = 2 * M := by rw [hp_sum, one_mul]
    have hmv := norm_image_sub_le_of_norm_deriv_le_segment_01' hderiv hbound
    have hdiff : φ 1 - φ 0 = WithLp.toLp 1 (fun i : s ↦ s.softmax z i - s.softmax z' i) := by
      ext i
      simp [φ, γ]
    rw [hdiff, PiLp.norm_eq_of_L1] at hmv
    simp only [Real.norm_eq_abs] at hmv
    rwa [sum_subtype_coe s (fun r ↦ |s.softmax z r - s.softmax z' r|)] at hmv
  · rw [Finset.not_nonempty_iff_eq_empty] at hs
    subst hs
    simp [mul_nonneg zero_le_two hM0]

/-- `ℓ∞ → ℓ¹` Lipschitz continuity of `Finset.softmax` with constant `2` on any nonempty finite
set `s : Finset ι`. -/
theorem sum_abs_softmax_sub_le_two_mul_sup {ι : Type*} (s : Finset ι) (hs : s.Nonempty)
    (z z' : ι → ℝ) :
    ∑ i ∈ s, |s.softmax z i - s.softmax z' i| ≤ 2 * s.sup' hs (fun i ↦ |z i - z' i|) := by
  have ⟨i₀, hi₀⟩ := hs
  have hM0 : 0 ≤ s.sup' hs (fun i ↦ |z i - z' i|) :=
    (abs_nonneg (z i₀ - z' i₀)).trans (Finset.le_sup' (fun i ↦ |z i - z' i|) hi₀)
  exact sum_abs_softmax_sub_le_two_mul_of_forall_le s z z' hM0
    fun i hi ↦ Finset.le_sup' (fun r ↦ |z r - z' r|) hi

/-- `ℓ∞ → ℓ¹` Lipschitz continuity of `Finset.softmax` with constant `2` for every finite set
`s : Finset ι` (including `s = ∅`). -/
theorem sum_abs_softmax_sub_le_two_mul_fold {ι : Type*} (s : Finset ι) (z z' : ι → ℝ) :
    ∑ i ∈ s, |s.softmax z i - s.softmax z' i| ≤ 2 * s.fold max 0 (fun i ↦ |z i - z' i|) := by
  have hM0 : 0 ≤ s.fold max 0 (fun i ↦ |z i - z' i|) :=
    (Finset.le_fold_max 0).mpr (Or.inl le_rfl)
  exact sum_abs_softmax_sub_le_two_mul_of_forall_le s z z' hM0
    fun i hi ↦ (Finset.le_fold_max |z i - z' i|).mpr (Or.inr ⟨i, hi, le_rfl⟩)

end SoftmaxLipschitz

end NeuralNetwork

/-! ### 2. Row-Wise Matrix Softmax and Bilinear Congruence Bounds -/

namespace Matrix

section RowSoftmaxAndCongruence

section
open scoped Matrix.Norms.Frobenius

private lemma frobenius_norm_sq_eq_sum_sq {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℝ) :
    ‖A‖ ^ 2 = ∑ i : m, ∑ j : n, A i j ^ 2 := by
  rw [norm_sq_eq_re_inner (𝕜 := ℝ), Matrix.frobenius_real_inner_eq_sum_mul]
  simp only [RCLike.re_to_real, sq]

end

private lemma l2OpNorm_nonneg {l m : Type*} [Fintype l] [Fintype m] [DecidableEq m]
    (A : Matrix l m ℝ) :
    0 ≤ @Norm.norm (Matrix l m ℝ) instL2OpNormedAddCommGroup.toNorm A :=
  norm_nonneg ((Matrix.toEuclideanLin (𝕜 := ℝ) (m := l) (n := m)).trans
    LinearMap.toContinuousLinearMap A)

/-- Every entry of `Matrix.rowSoftmax M` is nonnegative. -/
theorem rowSoftmax_nonneg {ι κ : Type*} [Fintype κ] (M : Matrix ι κ ℝ) (i : ι) (j : κ) :
    0 ≤ rowSoftmax M i j := by
  rw [rowSoftmax_apply]
  exact Finset.softmax_nonneg Finset.univ (M i) j

/-- Every entry of `Matrix.rowSoftmax M` is at most `1`. -/
theorem rowSoftmax_le_one {ι κ : Type*} [Fintype κ] (M : Matrix ι κ ℝ) (i : ι) (j : κ) :
    rowSoftmax M i j ≤ 1 := by
  rw [rowSoftmax_apply]
  exact Finset.softmax_le_one (M i) (Finset.mem_univ j)

section FrobeniusBounds

open scoped Matrix.Norms.Frobenius

/-- Under `Matrix.Norms.Frobenius`, `Matrix.rowSoftmax` is `1`-Lipschitz:
`‖rowSoftmax M - rowSoftmax M'‖ ≤ ‖M - M'‖`. -/
theorem frobenius_norm_rowSoftmax_sub_le {ι κ : Type*} [Fintype ι] [Fintype κ]
    (M M' : Matrix ι κ ℝ) :
    ‖rowSoftmax M - rowSoftmax M'‖ ≤ ‖M - M'‖ := by
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [frobenius_norm_sq_eq_sum_sq, frobenius_norm_sq_eq_sum_sq]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hrow := NeuralNetwork.norm_toLp2_univ_softmax_sub_le (M i) (M' i)
  have hsq := (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr hrow
  rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2] at hsq
  simpa [Real.norm_eq_abs, sq_abs, rowSoftmax_apply] using hsq

/-- Under `Matrix.Norms.Frobenius`, `‖rowSoftmax M‖ ≤ √(Fintype.card ι)`. -/
theorem frobenius_norm_rowSoftmax_le_sqrt {ι κ : Type*} [Fintype ι] [Fintype κ]
    (M : Matrix ι κ ℝ) :
    ‖rowSoftmax M‖ ≤ Real.sqrt (Fintype.card ι : ℝ) := by
  refine Real.le_sqrt_of_sq_le ?_
  rw [frobenius_norm_sq_eq_sum_sq]
  by_cases hκ : Nonempty κ
  · calc
      ∑ i : ι, ∑ j : κ, rowSoftmax M i j ^ 2
        ≤ ∑ i : ι, ∑ j : κ, rowSoftmax M i j := by
          refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
          nlinarith [rowSoftmax_nonneg M i j, rowSoftmax_le_one M i j]
      _ = ∑ _i : ι, (1 : ℝ) :=
          Finset.sum_congr rfl fun i _ ↦ sum_rowSoftmax M i
      _ = (Fintype.card ι : ℝ) := by simp
  · have _ : IsEmpty κ := not_nonempty_iff.mp hκ
    simp

/-- Bilinear congruence bound in Frobenius norm:
`‖X * (W - W') * Xᵀ‖_F ≤ ‖X‖_op ^ 2 * ‖W - W'‖_F`. -/
theorem frobenius_norm_conj_sub_le {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] (X : Matrix ι κ ℝ) (W W' : Matrix κ κ ℝ) :
    ‖X * (W - W') * Xᵀ‖ ≤
      (@Norm.norm (Matrix ι κ ℝ) instL2OpNormedAddCommGroup.toNorm X) ^ 2 * ‖W - W'‖ := by
  let opX : ℝ := @Norm.norm (Matrix ι κ ℝ) instL2OpNormedAddCommGroup.toNorm X
  have hopX : 0 ≤ opX := l2OpNorm_nonneg X
  have hspecX : spectralNorm X = opX := spectralNorm_eq_l2OpNorm X
  have hspecXT : spectralNorm Xᵀ = opX := by
    rw [spectralNorm_transpose, hspecX]
  calc
    ‖X * (W - W') * Xᵀ‖
      ≤ ‖X * (W - W')‖ * spectralNorm Xᵀ :=
        frobenius_norm_mul_le_mul_spectralNorm (X * (W - W')) Xᵀ
    _ = ‖X * (W - W')‖ * opX := by rw [hspecXT]
    _ ≤ (spectralNorm X * ‖W - W'‖) * opX :=
        mul_le_mul_of_nonneg_right
          (frobenius_norm_mul_le_spectralNorm_mul X (W - W')) hopX
    _ = opX ^ 2 * ‖W - W'‖ := by rw [hspecX]; ring

end FrobeniusBounds

section L2OpBounds

open scoped Matrix.Norms.L2Operator

/-- Under `Matrix.Norms.L2Operator`, `‖rowSoftmax M‖ ≤ √(Fintype.card ι)`. -/
theorem l2_opNorm_rowSoftmax_le_sqrt {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (M : Matrix ι κ ℝ) :
    ‖rowSoftmax M‖ ≤ Real.sqrt (Fintype.card ι : ℝ) :=
  (l2_opNorm_le_frobeniusNorm (rowSoftmax M)).trans (frobenius_norm_rowSoftmax_le_sqrt M)

end L2OpBounds

end RowSoftmaxAndCongruence

end Matrix

/-! ### 3. Single-Head Attention Perturbation Bounds -/

namespace NeuralNetwork

section AttentionPerturbation

open scoped Matrix.Norms.Frobenius

private lemma frobenius_norm_sq_eq_sum_sq {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℝ) :
    ‖A‖ ^ 2 = ∑ i : m, ∑ j : n, A i j ^ 2 := by
  rw [norm_sq_eq_re_inner (𝕜 := ℝ), Matrix.frobenius_real_inner_eq_sum_mul]
  simp only [RCLike.re_to_real, sq]

private lemma l2OpNorm_nonneg {l m : Type*} [Fintype l] [Fintype m] [DecidableEq m]
    (A : Matrix l m ℝ) :
    0 ≤ @Norm.norm (Matrix l m ℝ) Matrix.instL2OpNormedAddCommGroup.toNorm A :=
  norm_nonneg ((Matrix.toEuclideanLin (𝕜 := ℝ) (m := l) (n := m)).trans
    LinearMap.toContinuousLinearMap A)

/-- Matrix formulation of a single self-attention head with bilinear score matrix
`X * W_qk * Xᵀ`, value projection `W_v`, elementwise nonlinearity `σ`, and output projection
`W_c`: `(Matrix.rowSoftmax (X * W_qk * Xᵀ) * X * W_v).map σ * W_c`. -/
def attentionHeadMatrix {ι κ μ : Type*} [Fintype ι] [Fintype κ] [Fintype μ]
    (X : Matrix ι κ ℝ) (W_qk : Matrix κ κ ℝ) (W_v : Matrix κ μ ℝ)
    (W_c : Matrix μ κ ℝ) (σ : ℝ → ℝ) : Matrix ι κ ℝ :=
  (Matrix.rowSoftmax (X * W_qk * Xᵀ) * X * W_v).map σ * W_c

/-- Definitional expansion of `NeuralNetwork.attentionHeadMatrix`. -/
lemma attentionHeadMatrix_def {ι κ μ : Type*} [Fintype ι] [Fintype κ] [Fintype μ]
    (X : Matrix ι κ ℝ) (W_qk : Matrix κ κ ℝ) (W_v : Matrix κ μ ℝ)
    (W_c : Matrix μ κ ℝ) (σ : ℝ → ℝ) :
    attentionHeadMatrix X W_qk W_v W_c σ =
      (Matrix.rowSoftmax (X * W_qk * Xᵀ) * X * W_v).map σ * W_c := by rfl

/-- Entrywise evaluation of `NeuralNetwork.attentionHeadMatrix`. -/
@[simp, grind =]
lemma attentionHeadMatrix_apply {ι κ μ : Type*} [Fintype ι] [Fintype κ] [Fintype μ]
    (X : Matrix ι κ ℝ) (W_qk : Matrix κ κ ℝ) (W_v : Matrix κ μ ℝ)
    (W_c : Matrix μ κ ℝ) (σ : ℝ → ℝ) (i : ι) (j : κ) :
    attentionHeadMatrix X W_qk W_v W_c σ i j =
      ∑ r : μ, σ ((Matrix.rowSoftmax (X * W_qk * Xᵀ) * X * W_v) i r) * W_c r j := by
  simp [attentionHeadMatrix_def, Matrix.mul_apply]

/-- Attention-weight perturbation bound under `W_qk` variations:
`‖rowSoftmax (X * W_qk * Xᵀ) - rowSoftmax (X * W_qk' * Xᵀ)‖_F ≤ ‖X‖_op ^ 2 * ‖W_qk - W_qk'‖_F`. -/
theorem frobenius_norm_rowSoftmax_bilinear_sub_le {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq κ] (X : Matrix ι κ ℝ) (W_qk W_qk' : Matrix κ κ ℝ) :
    ‖Matrix.rowSoftmax (X * W_qk * Xᵀ) - Matrix.rowSoftmax (X * W_qk' * Xᵀ)‖ ≤
      (@Norm.norm (Matrix ι κ ℝ) Matrix.instL2OpNormedAddCommGroup.toNorm X) ^ 2 *
        ‖W_qk - W_qk'‖ := by
  classical
  have hsub : X * W_qk * Xᵀ - X * W_qk' * Xᵀ = X * (W_qk - W_qk') * Xᵀ := by
    rw [Matrix.mul_sub, Matrix.sub_mul]
  calc
    ‖Matrix.rowSoftmax (X * W_qk * Xᵀ) - Matrix.rowSoftmax (X * W_qk' * Xᵀ)‖
      ≤ ‖X * W_qk * Xᵀ - X * W_qk' * Xᵀ‖ :=
        Matrix.frobenius_norm_rowSoftmax_sub_le (X * W_qk * Xᵀ) (X * W_qk' * Xᵀ)
    _ = ‖X * (W_qk - W_qk') * Xᵀ‖ := by rw [hsub]
    _ ≤ (@Norm.norm (Matrix ι κ ℝ) Matrix.instL2OpNormedAddCommGroup.toNorm X) ^ 2 *
          ‖W_qk - W_qk'‖ :=
        Matrix.frobenius_norm_conj_sub_le X W_qk W_qk'

/-- Pre-activation attention value perturbation bound under `(W_qk, W_v)` variations:
`‖rowSoftmax (X * W_qk * Xᵀ) * X * W_v - rowSoftmax (X * W_qk' * Xᵀ) * X * W_v'‖_F ≤
  ‖X‖_op ^ 3 * ‖W_v‖_op * ‖W_qk - W_qk'‖_F + √|ι| * ‖X‖_op * ‖W_v - W_v'‖_F`. -/
theorem frobenius_norm_attention_value_sub_le {ι κ μ : Type*} [Fintype ι] [Fintype κ]
    [Fintype μ] [DecidableEq κ] [DecidableEq μ]
    (X : Matrix ι κ ℝ) (W_qk W_qk' : Matrix κ κ ℝ) (W_v W_v' : Matrix κ μ ℝ) :
    ‖Matrix.rowSoftmax (X * W_qk * Xᵀ) * X * W_v -
        Matrix.rowSoftmax (X * W_qk' * Xᵀ) * X * W_v'‖ ≤
      (@Norm.norm (Matrix ι κ ℝ) Matrix.instL2OpNormedAddCommGroup.toNorm X) ^ 3 *
        (@Norm.norm (Matrix κ μ ℝ) Matrix.instL2OpNormedAddCommGroup.toNorm W_v) *
        ‖W_qk - W_qk'‖ +
      Real.sqrt (Fintype.card ι : ℝ) *
        (@Norm.norm (Matrix ι κ ℝ) Matrix.instL2OpNormedAddCommGroup.toNorm X) *
        ‖W_v - W_v'‖ := by
  classical
  let S : Matrix ι ι ℝ := Matrix.rowSoftmax (X * W_qk * Xᵀ)
  let S' : Matrix ι ι ℝ := Matrix.rowSoftmax (X * W_qk' * Xᵀ)
  let opX : ℝ := @Norm.norm (Matrix ι κ ℝ) Matrix.instL2OpNormedAddCommGroup.toNorm X
  let opWv : ℝ := @Norm.norm (Matrix κ μ ℝ) Matrix.instL2OpNormedAddCommGroup.toNorm W_v
  let opS' : ℝ := @Norm.norm (Matrix ι ι ℝ) Matrix.instL2OpNormedAddCommGroup.toNorm S'
  have hopX : 0 ≤ opX := l2OpNorm_nonneg X
  have hopWv : 0 ≤ opWv := l2OpNorm_nonneg W_v
  have hsplit : S * X * W_v - S' * X * W_v' = (S - S') * X * W_v + S' * X * (W_v - W_v') := by
    rw [Matrix.sub_mul, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_assoc S' X W_v,
      Matrix.mul_assoc S' X W_v', sub_add_sub_cancel]
  have hterm1 : ‖(S - S') * X * W_v‖ ≤ opX ^ 3 * opWv * ‖W_qk - W_qk'‖ := by
    have h1 : ‖(S - S') * X * W_v‖ ≤ ‖(S - S') * X‖ * Matrix.spectralNorm W_v :=
      Matrix.frobenius_norm_mul_le_mul_spectralNorm ((S - S') * X) W_v
    have h2 : ‖(S - S') * X‖ ≤ ‖S - S'‖ * Matrix.spectralNorm X :=
      Matrix.frobenius_norm_mul_le_mul_spectralNorm (S - S') X
    rw [Matrix.spectralNorm_eq_l2OpNorm] at h1 h2
    calc
      ‖(S - S') * X * W_v‖ ≤ ‖(S - S') * X‖ * opWv := h1
      _ ≤ (‖S - S'‖ * opX) * opWv := mul_le_mul_of_nonneg_right h2 hopWv
      _ ≤ ((opX ^ 2 * ‖W_qk - W_qk'‖) * opX) * opWv :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right
              (frobenius_norm_rowSoftmax_bilinear_sub_le X W_qk W_qk') hopX) hopWv
      _ = opX ^ 3 * opWv * ‖W_qk - W_qk'‖ := by ring
  have hterm2 : ‖S' * X * (W_v - W_v')‖ ≤ Real.sqrt (Fintype.card ι : ℝ) * opX * ‖W_v - W_v'‖ := by
    have hS'X_op :
        @Norm.norm (Matrix ι κ ℝ) Matrix.instL2OpNormedAddCommGroup.toNorm (S' * X) ≤
          opS' * opX :=
      Matrix.l2_opNorm_mul S' X
    have hS'_le : opS' ≤ Real.sqrt (Fintype.card ι : ℝ) :=
      Matrix.l2_opNorm_rowSoftmax_le_sqrt (X * W_qk' * Xᵀ)
    have hmul : ‖S' * X * (W_v - W_v')‖ ≤
        Matrix.spectralNorm (S' * X) * ‖W_v - W_v'‖ :=
      Matrix.frobenius_norm_mul_le_spectralNorm_mul (S' * X) (W_v - W_v')
    rw [Matrix.spectralNorm_eq_l2OpNorm] at hmul
    calc
      ‖S' * X * (W_v - W_v')‖
        ≤ @Norm.norm (Matrix ι κ ℝ) Matrix.instL2OpNormedAddCommGroup.toNorm (S' * X) *
            ‖W_v - W_v'‖ := hmul
      _ ≤ (opS' * opX) * ‖W_v - W_v'‖ :=
          mul_le_mul_of_nonneg_right hS'X_op (norm_nonneg _)
      _ ≤ (Real.sqrt (Fintype.card ι : ℝ) * opX) * ‖W_v - W_v'‖ :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hS'_le hopX) (norm_nonneg _)
      _ = Real.sqrt (Fintype.card ι : ℝ) * opX * ‖W_v - W_v'‖ := by ring
  calc
    ‖S * X * W_v - S' * X * W_v'‖
      = ‖(S - S') * X * W_v + S' * X * (W_v - W_v')‖ := by rw [hsplit]
    _ ≤ ‖(S - S') * X * W_v‖ + ‖S' * X * (W_v - W_v')‖ := norm_add_le _ _
    _ ≤ opX ^ 3 * opWv * ‖W_qk - W_qk'‖ +
          Real.sqrt (Fintype.card ι : ℝ) * opX * ‖W_v - W_v'‖ :=
        add_le_add hterm1 hterm2

private lemma frobenius_norm_map_sub_le {m n : Type*} [Fintype m] [Fintype n]
    (A A' : Matrix m n ℝ) {σ : ℝ → ℝ} {L : ℝ} (hL : 0 ≤ L)
    (hσ : ∀ x y : ℝ, |σ x - σ y| ≤ L * |x - y|) :
    ‖A.map σ - A'.map σ‖ ≤ L * ‖A - A'‖ := by
  refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hL (norm_nonneg _))).mp ?_
  rw [mul_pow, frobenius_norm_sq_eq_sum_sq, frobenius_norm_sq_eq_sum_sq, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  have hij : |σ (A i j) - σ (A' i j)| ≤ L * |A i j - A' i j| := hσ (A i j) (A' i j)
  have hsq := pow_le_pow_left₀ (abs_nonneg _) hij 2
  rw [mul_pow, sq_abs, sq_abs] at hsq
  simpa using hsq

private lemma frobenius_norm_map_le {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℝ) {σ : ℝ → ℝ} {L : ℝ} (hL : 0 ≤ L)
    (hσ : ∀ x y : ℝ, |σ x - σ y| ≤ L * |x - y|) (hσ0 : σ 0 = 0) :
    ‖A.map σ‖ ≤ L * ‖A‖ := by
  have h0 : (0 : Matrix m n ℝ).map σ = 0 := by
    ext i j
    simp [hσ0]
  have h := frobenius_norm_map_sub_le A 0 hL hσ
  rwa [h0, sub_zero, sub_zero] at h

/-- Full single-head self-attention perturbation bound under simultaneous variations of
`(W_qk, W_v, W_c)` when `σ : ℝ → ℝ` is `L_σ`-Lipschitz with `σ 0 = 0`. -/
theorem frobenius_norm_attentionHeadMatrix_sub_le {ι κ μ : Type*} [Fintype ι] [Fintype κ]
    [Fintype μ] [DecidableEq κ] [DecidableEq μ]
    (X : Matrix ι κ ℝ) (W_qk W_qk' : Matrix κ κ ℝ)
    (W_v W_v' : Matrix κ μ ℝ) (W_c W_c' : Matrix μ κ ℝ)
    {σ : ℝ → ℝ} {L_σ : ℝ} (hL : 0 ≤ L_σ)
    (hσ : ∀ x y : ℝ, |σ x - σ y| ≤ L_σ * |x - y|) (hσ0 : σ 0 = 0) :
    ‖attentionHeadMatrix X W_qk W_v W_c σ - attentionHeadMatrix X W_qk' W_v' W_c' σ‖ ≤
      L_σ * (@Norm.norm (Matrix ι κ ℝ) Matrix.instL2OpNormedAddCommGroup.toNorm X) ^ 3 *
        (@Norm.norm (Matrix κ μ ℝ) Matrix.instL2OpNormedAddCommGroup.toNorm W_v) *
        (@Norm.norm (Matrix μ κ ℝ) Matrix.instL2OpNormedAddCommGroup.toNorm W_c) *
        ‖W_qk - W_qk'‖ +
      L_σ * Real.sqrt (Fintype.card ι : ℝ) *
        (@Norm.norm (Matrix ι κ ℝ) Matrix.instL2OpNormedAddCommGroup.toNorm X) *
        (@Norm.norm (Matrix μ κ ℝ) Matrix.instL2OpNormedAddCommGroup.toNorm W_c) *
        ‖W_v - W_v'‖ +
      L_σ * Real.sqrt (Fintype.card ι : ℝ) *
        (@Norm.norm (Matrix ι κ ℝ) Matrix.instL2OpNormedAddCommGroup.toNorm X) *
        (@Norm.norm (Matrix κ μ ℝ) Matrix.instL2OpNormedAddCommGroup.toNorm W_v') *
        ‖W_c - W_c'‖ := by
  let A : Matrix ι μ ℝ := Matrix.rowSoftmax (X * W_qk * Xᵀ) * X * W_v
  let A' : Matrix ι μ ℝ := Matrix.rowSoftmax (X * W_qk' * Xᵀ) * X * W_v'
  let opX : ℝ := @Norm.norm (Matrix ι κ ℝ) Matrix.instL2OpNormedAddCommGroup.toNorm X
  let opWv : ℝ := @Norm.norm (Matrix κ μ ℝ) Matrix.instL2OpNormedAddCommGroup.toNorm W_v
  let opWv' : ℝ := @Norm.norm (Matrix κ μ ℝ) Matrix.instL2OpNormedAddCommGroup.toNorm W_v'
  let opWc : ℝ := @Norm.norm (Matrix μ κ ℝ) Matrix.instL2OpNormedAddCommGroup.toNorm W_c
  have hopX : 0 ≤ opX := l2OpNorm_nonneg X
  have hopWv' : 0 ≤ opWv' := l2OpNorm_nonneg W_v'
  have hopWc : 0 ≤ opWc := l2OpNorm_nonneg W_c
  have hsplit : A.map σ * W_c - A'.map σ * W_c' =
      (A.map σ - A'.map σ) * W_c + A'.map σ * (W_c - W_c') := by
    rw [Matrix.sub_mul, Matrix.mul_sub, sub_add_sub_cancel]
  have hterm1 : ‖(A.map σ - A'.map σ) * W_c‖ ≤
      L_σ * opX ^ 3 * opWv * opWc * ‖W_qk - W_qk'‖ +
        L_σ * Real.sqrt (Fintype.card ι : ℝ) * opX * opWc * ‖W_v - W_v'‖ := by
    have hval := frobenius_norm_attention_value_sub_le X W_qk W_qk' W_v W_v'
    have hmul : ‖(A.map σ - A'.map σ) * W_c‖ ≤
        ‖A.map σ - A'.map σ‖ * Matrix.spectralNorm W_c :=
      Matrix.frobenius_norm_mul_le_mul_spectralNorm (A.map σ - A'.map σ) W_c
    rw [Matrix.spectralNorm_eq_l2OpNorm] at hmul
    calc
      ‖(A.map σ - A'.map σ) * W_c‖
        ≤ ‖A.map σ - A'.map σ‖ * opWc := hmul
      _ ≤ (L_σ * ‖A - A'‖) * opWc :=
          mul_le_mul_of_nonneg_right (frobenius_norm_map_sub_le A A' hL hσ) hopWc
      _ ≤ (L_σ * (opX ^ 3 * opWv * ‖W_qk - W_qk'‖ +
            Real.sqrt (Fintype.card ι : ℝ) * opX * ‖W_v - W_v'‖)) * opWc :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hval hL) hopWc
      _ = L_σ * opX ^ 3 * opWv * opWc * ‖W_qk - W_qk'‖ +
            L_σ * Real.sqrt (Fintype.card ι : ℝ) * opX * opWc * ‖W_v - W_v'‖ := by ring
  have hterm2 : ‖A'.map σ * (W_c - W_c')‖ ≤
      L_σ * Real.sqrt (Fintype.card ι : ℝ) * opX * opWv' * ‖W_c - W_c'‖ := by
    have hA'_norm : ‖A'‖ ≤ Real.sqrt (Fintype.card ι : ℝ) * opX * opWv' := by
      let S' : Matrix ι ι ℝ := Matrix.rowSoftmax (X * W_qk' * Xᵀ)
      have h1 : ‖S' * X * W_v'‖ ≤ ‖S' * X‖ * Matrix.spectralNorm W_v' :=
        Matrix.frobenius_norm_mul_le_mul_spectralNorm (S' * X) W_v'
      have h2 : ‖S' * X‖ ≤ ‖S'‖ * Matrix.spectralNorm X :=
        Matrix.frobenius_norm_mul_le_mul_spectralNorm S' X
      rw [Matrix.spectralNorm_eq_l2OpNorm] at h1 h2
      calc
        ‖S' * X * W_v'‖
          ≤ ‖S' * X‖ * opWv' := h1
        _ ≤ (‖S'‖ * opX) * opWv' := mul_le_mul_of_nonneg_right h2 hopWv'
        _ ≤ (Real.sqrt (Fintype.card ι : ℝ) * opX) * opWv' :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right
                (Matrix.frobenius_norm_rowSoftmax_le_sqrt (X * W_qk' * Xᵀ)) hopX) hopWv'
        _ = Real.sqrt (Fintype.card ι : ℝ) * opX * opWv' := by ring
    have hmul : ‖A'.map σ * (W_c - W_c')‖ ≤
        Matrix.spectralNorm (A'.map σ) * ‖W_c - W_c'‖ :=
      Matrix.frobenius_norm_mul_le_spectralNorm_mul (A'.map σ) (W_c - W_c')
    rw [Matrix.spectralNorm_eq_l2OpNorm] at hmul
    calc
      ‖A'.map σ * (W_c - W_c')‖
        ≤ @Norm.norm (Matrix ι μ ℝ) Matrix.instL2OpNormedAddCommGroup.toNorm (A'.map σ) *
            ‖W_c - W_c'‖ := hmul
      _ ≤ ‖A'.map σ‖ * ‖W_c - W_c'‖ :=
          mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_le_frobeniusNorm (A'.map σ)) (norm_nonneg _)
      _ ≤ (L_σ * ‖A'‖) * ‖W_c - W_c'‖ :=
          mul_le_mul_of_nonneg_right (frobenius_norm_map_le A' hL hσ hσ0) (norm_nonneg _)
      _ ≤ (L_σ * (Real.sqrt (Fintype.card ι : ℝ) * opX * opWv')) * ‖W_c - W_c'‖ :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hA'_norm hL) (norm_nonneg _)
      _ = L_σ * Real.sqrt (Fintype.card ι : ℝ) * opX * opWv' * ‖W_c - W_c'‖ := by ring
  change ‖A.map σ * W_c - A'.map σ * W_c'‖ ≤ _
  rw [hsplit]
  calc
    ‖(A.map σ - A'.map σ) * W_c + A'.map σ * (W_c - W_c')‖
      ≤ ‖(A.map σ - A'.map σ) * W_c‖ + ‖A'.map σ * (W_c - W_c')‖ := norm_add_le _ _
    _ ≤ L_σ * opX ^ 3 * opWv * opWc * ‖W_qk - W_qk'‖ +
          L_σ * Real.sqrt (Fintype.card ι : ℝ) * opX * opWc * ‖W_v - W_v'‖ +
          L_σ * Real.sqrt (Fintype.card ι : ℝ) * opX * opWv' * ‖W_c - W_c'‖ :=
        add_le_add hterm1 hterm2

/-- `LipschitzWith` corollary of `frobenius_norm_attentionHeadMatrix_sub_le`. -/
theorem frobenius_norm_attentionHeadMatrix_sub_le_lipschitzWith {ι κ μ : Type*} [Fintype ι]
    [Fintype κ] [Fintype μ] [DecidableEq κ] [DecidableEq μ]
    (X : Matrix ι κ ℝ) (W_qk W_qk' : Matrix κ κ ℝ)
    (W_v W_v' : Matrix κ μ ℝ) (W_c W_c' : Matrix μ κ ℝ)
    {σ : ℝ → ℝ} {L_σ : NNReal} (hσ : LipschitzWith L_σ σ) (hσ0 : σ 0 = 0) :
    ‖attentionHeadMatrix X W_qk W_v W_c σ - attentionHeadMatrix X W_qk' W_v' W_c' σ‖ ≤
      (L_σ : ℝ) *
        (@Norm.norm (Matrix ι κ ℝ) Matrix.instL2OpNormedAddCommGroup.toNorm X) ^ 3 *
        (@Norm.norm (Matrix κ μ ℝ) Matrix.instL2OpNormedAddCommGroup.toNorm W_v) *
        (@Norm.norm (Matrix μ κ ℝ) Matrix.instL2OpNormedAddCommGroup.toNorm W_c) *
        ‖W_qk - W_qk'‖ +
      (L_σ : ℝ) * Real.sqrt (Fintype.card ι : ℝ) *
        (@Norm.norm (Matrix ι κ ℝ) Matrix.instL2OpNormedAddCommGroup.toNorm X) *
        (@Norm.norm (Matrix μ κ ℝ) Matrix.instL2OpNormedAddCommGroup.toNorm W_c) *
        ‖W_v - W_v'‖ +
      (L_σ : ℝ) * Real.sqrt (Fintype.card ι : ℝ) *
        (@Norm.norm (Matrix ι κ ℝ) Matrix.instL2OpNormedAddCommGroup.toNorm X) *
        (@Norm.norm (Matrix κ μ ℝ) Matrix.instL2OpNormedAddCommGroup.toNorm W_v') *
        ‖W_c - W_c'‖ :=
  frobenius_norm_attentionHeadMatrix_sub_le X W_qk W_qk' W_v W_v' W_c W_c' L_σ.coe_nonneg
    (fun x y ↦ by simpa [Real.dist_eq] using lipschitzWith_iff_dist_le_mul.mp hσ x y) hσ0

end AttentionPerturbation

/-! ### 4. Non-Vacuity Witnesses -/

section Witnesses

/-- Concrete `Fin 2` non-vacuity witness for both the `ℓ²` and `ℓ∞ → ℓ¹` softmax Lipschitz
estimates. -/
theorem softmax_fin2_lipschitz_witness :
    ∃ z z' : Fin 2 → ℝ,
      z ≠ z' ∧
      0 < ‖WithLp.toLp 2 (fun i : Fin 2 ↦ Finset.univ.softmax z i - Finset.univ.softmax z' i)‖ ∧
      ‖WithLp.toLp 2 (fun i : Fin 2 ↦ Finset.univ.softmax z i - Finset.univ.softmax z' i)‖ ≤
        ‖WithLp.toLp 2 (fun i : Fin 2 ↦ z i - z' i)‖ ∧
      0 < ∑ i : Fin 2, |Finset.univ.softmax z i - Finset.univ.softmax z' i| ∧
      ∑ i : Fin 2, |Finset.univ.softmax z i - Finset.univ.softmax z' i| ≤
        2 * (Finset.univ : Finset (Fin 2)).sup' Finset.univ_nonempty (fun i ↦ |z i - z' i|) := by
  let z : Fin 2 → ℝ := ![1, 0]
  let z' : Fin 2 → ℝ := ![0, 1]
  have hexp_gt : (1 : ℝ) < Real.exp 1 := Real.one_lt_exp_iff.mpr zero_lt_one
  have hsum_pos : (0 : ℝ) < Real.exp 1 + 1 := by linarith
  have hdiff0 : 0 < Finset.univ.softmax z 0 - Finset.univ.softmax z' 0 := by
    have hz0 : Finset.univ.softmax z 0 = Real.exp 1 / (Real.exp 1 + 1) := by
      rw [Finset.softmax_apply, Fin.sum_univ_two]
      simp [z]
    have hz'0 : Finset.univ.softmax z' 0 = 1 / (Real.exp 1 + 1) := by
      rw [Finset.softmax_apply, Fin.sum_univ_two]
      simp [z', add_comm]
    rw [hz0, hz'0, ← sub_div]
    exact div_pos (by linarith) hsum_pos
  refine ⟨z, z', ?_, ?_, norm_toLp2_univ_softmax_sub_le z z', ?_,
    sum_abs_softmax_sub_le_two_mul_sup Finset.univ Finset.univ_nonempty z z'⟩
  · intro h
    have h0 := congrFun h 0
    simp [z, z'] at h0
  · refine lt_of_lt_of_le (abs_pos.mpr hdiff0.ne') ?_
    simpa [Real.norm_eq_abs] using
      PiLp.norm_apply_le (WithLp.toLp 2 (fun i : Fin 2 ↦
        Finset.univ.softmax z i - Finset.univ.softmax z' i)) 0
  · rw [Fin.sum_univ_two]
    linarith [abs_pos.mpr hdiff0.ne',
      abs_nonneg (Finset.univ.softmax z 1 - Finset.univ.softmax z' 1)]

section AttentionWitness

open scoped Matrix.Norms.Frobenius

/-- Concrete `T = 2, d = 2, k = 2` non-vacuity witness for `attentionHeadMatrix` and its
three-term Frobenius perturbation bound. -/
theorem attentionHeadMatrix_perturbation_witness :
    ∃ (X W_qk W_qk' W_v W_v' W_c W_c' : Matrix (Fin 2) (Fin 2) ℝ),
      X ≠ 0 ∧ W_qk ≠ W_qk' ∧ W_v ≠ W_v' ∧ W_c ≠ W_c' ∧
      0 < ‖attentionHeadMatrix X W_qk W_v W_c id - attentionHeadMatrix X W_qk' W_v' W_c' id‖ ∧
      ‖attentionHeadMatrix X W_qk W_v W_c id - attentionHeadMatrix X W_qk' W_v' W_c' id‖ ≤
        (@Norm.norm (Matrix (Fin 2) (Fin 2) ℝ) Matrix.instL2OpNormedAddCommGroup.toNorm X) ^ 3 *
          (@Norm.norm (Matrix (Fin 2) (Fin 2) ℝ) Matrix.instL2OpNormedAddCommGroup.toNorm W_v) *
          (@Norm.norm (Matrix (Fin 2) (Fin 2) ℝ) Matrix.instL2OpNormedAddCommGroup.toNorm W_c) *
          ‖W_qk - W_qk'‖ +
        Real.sqrt (2 : ℝ) *
          (@Norm.norm (Matrix (Fin 2) (Fin 2) ℝ) Matrix.instL2OpNormedAddCommGroup.toNorm X) *
          (@Norm.norm (Matrix (Fin 2) (Fin 2) ℝ) Matrix.instL2OpNormedAddCommGroup.toNorm W_c) *
          ‖W_v - W_v'‖ +
        Real.sqrt (2 : ℝ) *
          (@Norm.norm (Matrix (Fin 2) (Fin 2) ℝ) Matrix.instL2OpNormedAddCommGroup.toNorm X) *
          (@Norm.norm (Matrix (Fin 2) (Fin 2) ℝ) Matrix.instL2OpNormedAddCommGroup.toNorm W_v') *
          ‖W_c - W_c'‖ := by
  let X : Matrix (Fin 2) (Fin 2) ℝ := 1
  let W_qk : Matrix (Fin 2) (Fin 2) ℝ := 1
  let W_qk' : Matrix (Fin 2) (Fin 2) ℝ := 0
  let W_v : Matrix (Fin 2) (Fin 2) ℝ := 1
  let W_v' : Matrix (Fin 2) (Fin 2) ℝ := (1 / 2 : ℝ) • 1
  let W_c : Matrix (Fin 2) (Fin 2) ℝ := 1
  let W_c' : Matrix (Fin 2) (Fin 2) ℝ := (1 / 2 : ℝ) • 1
  have h10 : (1 : Matrix (Fin 2) (Fin 2) ℝ) ≠ 0 := by
    intro h
    have h00 := congrFun (congrFun h 0) 0
    simp at h00
  have h1_half : (1 : Matrix (Fin 2) (Fin 2) ℝ) ≠ (1 / 2 : ℝ) • 1 := by
    intro h
    have h00 := congrFun (congrFun h 0) 0
    norm_num at h00
  have hbound := frobenius_norm_attentionHeadMatrix_sub_le X W_qk W_qk' W_v W_v' W_c W_c'
    (σ := id) zero_le_one (fun x y ↦ by simp) rfl
  simp only [one_mul, Fintype.card_fin, Nat.cast_ofNat] at hbound
  have hexp_gt : (1 : ℝ) < Real.exp 1 := Real.one_lt_exp_iff.mpr zero_lt_one
  have hentry00 :
      (1 / 8 : ℝ) <
        (attentionHeadMatrix X W_qk W_v W_c id - attentionHeadMatrix X W_qk' W_v' W_c' id) 0 0 := by
    have hA : attentionHeadMatrix X W_qk W_v W_c id 0 0 = Real.exp 1 / (Real.exp 1 + 1) := by
      dsimp only [X, W_qk, W_v, W_c]
      rw [attentionHeadMatrix_apply]
      have hone : (1 : Matrix (Fin 2) (Fin 2) ℝ) * 1 * (1 : Matrix (Fin 2) (Fin 2) ℝ)ᵀ = 1 := by
        simp
      rw [hone, Fin.sum_univ_two]
      simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.rowSoftmax_apply, Finset.softmax_apply,
        Matrix.one_apply]
    have hA' : attentionHeadMatrix X W_qk' W_v' W_c' id 0 0 = 1 / 8 := by
      have hsm : ∀ i j : Fin 2, Matrix.rowSoftmax (0 : Matrix (Fin 2) (Fin 2) ℝ) i j = 1 / 2 := by
        intro i j
        have hrow : (0 : Matrix (Fin 2) (Fin 2) ℝ) i = fun _ ↦ (0 : ℝ) := by
          ext; simp
        rw [Matrix.rowSoftmax_apply, hrow]
        simpa [Fintype.card_fin] using
          Finset.softmax_const (s := (Finset.univ : Finset (Fin 2))) Finset.univ_nonempty (0 : ℝ) j
      dsimp only [X, W_qk', W_v', W_c']
      rw [attentionHeadMatrix_apply]
      have hzero : (1 : Matrix (Fin 2) (Fin 2) ℝ) * 0 * (1 : Matrix (Fin 2) (Fin 2) ℝ)ᵀ = 0 := by
        simp
      rw [hzero, Fin.sum_univ_two]
      simp only [Matrix.mul_apply, Fin.sum_univ_two, hsm, Matrix.one_apply, Matrix.smul_apply,
        smul_eq_mul, id_eq]
      norm_num
    rw [Matrix.sub_apply, hA, hA']
    have hhalf : (1 / 2 : ℝ) < Real.exp 1 / (Real.exp 1 + 1) := by
      rw [div_lt_div_iff₀ (by norm_num) (by linarith)]
      linarith
    linarith
  have hnorm_pos :
      0 < ‖attentionHeadMatrix X W_qk W_v W_c id - attentionHeadMatrix X W_qk' W_v' W_c' id‖ := by
    refine lt_of_lt_of_le (by linarith : (0 : ℝ) < 1 / 8) ?_
    refine hentry00.le.trans ?_
    simpa [Real.norm_eq_abs] using
      (le_abs_self _ |>.trans
        (Matrix.norm_apply_le_frobenius_norm
          (attentionHeadMatrix X W_qk W_v W_c id - attentionHeadMatrix X W_qk' W_v' W_c' id) 0 0))
  exact ⟨X, W_qk, W_qk', W_v, W_v', W_c, W_c', h10, h10, h1_half, h1_half, hnorm_pos, hbound⟩

end AttentionWitness

end Witnesses

end NeuralNetwork
