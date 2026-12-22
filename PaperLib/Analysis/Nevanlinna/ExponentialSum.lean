module

public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.LinearAlgebra.LinearIndependent.Defs
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

import PaperLib.Analysis.Nevanlinna.LogDeriv
import PaperLib.Analysis.Nevanlinna.SecondMainTheorem
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Complex.BranchLogRoot
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Complex.ValueDistribution.FirstMainTheorem
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Log.PosLog
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.Topology.Baire.CompleteMetrizable
import Mathlib.Topology.Baire.Lemmas

/-!
# Holomorphic Logarithms on Normed Spaces and the Borel–Green Exponential Sum Theorem

This module develops Fréchet-holomorphic logarithm branches on simply connected open subsets of
complex normed vector spaces, the analytic Wronskian non-vanishing criterion for linearly
independent entire functions, and Émile Borel's (1897) and Mark Green's (1972) theorem on
vanishing sums of entire exponentials in one variable and in complex Banach spaces, proved under
standard Lean axioms:

1. **Fréchet-holomorphic logarithm branches**
   (`Complex.exists_differentiableOn_eqOn_cexp_comp_of_isSimplyConnected`,
   `Complex.exists_differentiable_cexp_comp`): every zero-free holomorphic map on a simply connected
   open subset of a complex normed space admits a holomorphic logarithm branch; in particular, every
   zero-free Fréchet-holomorphic map on `E` lifts across `Complex.exp`.
2. **Complex Wronskian matrix and determinant** (`Complex.wronskianMatrix`, `Complex.wronskian`,
   `Complex.exists_wronskian_ne_zero_of_linearIndependent`): if `f : Fin m → ℂ → ℂ` consists of
   linearly independent entire functions, then `wronskian f` does not vanish identically on `ℂ`.
3. **Borel–Green theorem on vanishing exponential sums**
   (`Complex.exists_sub_const_of_sum_mul_cexp_eq_zero`,
   `Complex.exists_sub_const_of_sum_cexp_eq_zero`,
   `Complex.exists_sub_const_of_sum_mul_cexp_eq_zero_normedSpace`,
   `Complex.exists_sub_const_of_sum_cexp_eq_zero_normedSpace`,
   `Complex.exists_eq_of_sum_smul_zeroFree_differentiable_eq_zero`): a nonempty vanishing linear
   combination of entire exponentials with nonzero coefficients forces at least one pair of
   distinct exponents to differ by a constant, both on `ℂ` (via Nevanlinna's logarithmic derivative
   lemma and Borel's growth lemma) and on any complex Banach space (via complex-line restriction,
   the Baire category theorem, and the identity principle).
4. **Positive benchmarks and hypothesis sharpness witnesses** (`Complex.wronskian_cexp_pair`,
   `Complex.sum_cexp_pair_add_pi_mul_I`, `Complex.sum_cexp_fin_zero_and_no_distinct_pair`,
   `Complex.exists_sum_mul_differentiable_eq_zero_pairwise_ne`).

## Main declarations

* `Complex.exists_differentiableOn_eqOn_cexp_comp_of_isSimplyConnected`,
  `Complex.exists_differentiable_cexp_comp`
* `Complex.wronskianMatrix`, `Complex.wronskianMatrix_def`, `Complex.wronskianMatrix_apply`,
  `Complex.wronskian`, `Complex.wronskian_def`, `Complex.wronskian_apply`,
  `Complex.wronskian_zero`, `Complex.wronskian_one`, `Complex.wronskian_two`,
  `Complex.differentiable_wronskian`, `Complex.exists_wronskian_ne_zero_of_linearIndependent`
* `Complex.exists_sub_const_of_sum_mul_cexp_eq_zero`,
  `Complex.exists_sub_const_of_sum_cexp_eq_zero`,
  `Complex.exists_sub_const_of_sum_mul_cexp_eq_zero_normedSpace`,
  `Complex.exists_sub_const_of_sum_cexp_eq_zero_normedSpace`,
  `Complex.exists_eq_of_sum_smul_zeroFree_differentiable_eq_zero`
* `Complex.wronskian_cexp_pair`, `Complex.sum_cexp_pair_add_pi_mul_I`,
  `Complex.sum_cexp_fin_zero_and_no_distinct_pair`,
  `Complex.exists_sum_mul_differentiable_eq_zero_pairwise_ne`

## References

* Ricardo Fraiman, Leonardo Moreno, Thomas Ransford, *A Cramér-Wold theorem for mixtures*,
  arXiv:2410.22038 (2025) (source licensed under CC BY 4.0).
-/

public section

open Filter Function Matrix MeromorphicOn Metric Polynomial Real Set Topology ValueDistribution

namespace Complex

/-! ### Section 1: Holomorphic Logarithm Branches on Simply Connected Domains in Normed Spaces -/

section HolomorphicLogarithm

private noncomputable def logBranchNormed (a v : ℂ) : ℂ :=
  a + Complex.log (v / Complex.exp a)

private theorem differentiableAt_logBranchNormed {a v : ℂ}
    (h : v / Complex.exp a ∈ Complex.slitPlane) :
    DifferentiableAt ℂ (logBranchNormed a) v :=
  ((differentiableAt_id.div_const _).clog h).const_add _

private theorem logBranchNormed_exp {a w : ℂ}
    (h₁ : -Real.pi < (w - a).im) (h₂ : (w - a).im ≤ Real.pi) :
    logBranchNormed a (Complex.exp w) = w := by
  rw [logBranchNormed, ← Complex.exp_sub, Complex.log_exp h₁ h₂]
  ring

private theorem eventuallyEq_logBranchNormed_comp {X : Type*} [TopologicalSpace X]
    {U : Set X} (hU : IsOpen U) {L g : X → ℂ} (hL : ContinuousOn L U)
    (hEq : EqOn (Complex.exp ∘ L) g U) {z₀ : X} (hz₀ : z₀ ∈ U) :
    L =ᶠ[𝓝 z₀] logBranchNormed (L z₀) ∘ g := by
  set w₀ : ℂ := L z₀ with hw₀
  have hLat : ContinuousAt L z₀ := hL.continuousAt (hU.mem_nhds hz₀)
  have hstrip : ∀ᶠ z in 𝓝 z₀, |(L z - w₀).im| < Real.pi := by
    have hcont : ContinuousAt (fun z ↦ |(L z - w₀).im|) z₀ :=
      (continuous_abs.comp Complex.continuous_im).continuousAt.comp
        (hLat.sub continuousAt_const)
    have hz : |(L z₀ - w₀).im| < Real.pi := by simp [hw₀, Real.pi_pos]
    exact hcont (Iio_mem_nhds hz)
  filter_upwards [hstrip, hU.mem_nhds hz₀] with z hz hzU
  have hgz : g z = Complex.exp (L z) := (hEq hzU).symm
  simp only [Function.comp_apply, hgz]
  exact (logBranchNormed_exp (by linarith [(abs_lt.mp hz).1]) (abs_lt.mp hz).2.le).symm

private theorem div_exp_mem_slitPlane_normed {X : Type*} {U : Set X} {L g : X → ℂ}
    (hEq : EqOn (Complex.exp ∘ L) g U) {z₀ : X} (hz₀ : z₀ ∈ U) :
    g z₀ / Complex.exp (L z₀) ∈ Complex.slitPlane := by
  rw [← hEq hz₀, Function.comp_apply, div_self (Complex.exp_ne_zero _)]
  exact Complex.one_mem_slitPlane

/-- **Fréchet-holomorphic logarithm branch on a simply connected open domain**: if `E` is a
complex normed space, `U ⊆ E` is a simply connected open set, and `g : E → ℂ` is complex
differentiable and zero-free on `U`, then there exists `f : E → ℂ` complex differentiable on `U`
satisfying `Complex.exp (f z) = g z` for all `z ∈ U`. -/
theorem exists_differentiableOn_eqOn_cexp_comp_of_isSimplyConnected
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {U : Set E}
    (hUc : IsSimplyConnected U) (hUo : IsOpen U) {g : E → ℂ}
    (hg : DifferentiableOn ℂ g U) (hU₀ : (0 : ℂ) ∉ g '' U) :
    ∃ f : E → ℂ, DifferentiableOn ℂ f U ∧ Set.EqOn (Complex.exp ∘ f) g U := by
  let _ : NormedSpace ℝ E := NormedSpace.complexToReal
  obtain ⟨L, hLc, hLeq⟩ :=
    Complex.exists_continuousOn_eqOn_exp_comp hUc hUo hg.continuousOn hU₀
  refine ⟨L, fun z₀ hz₀ ↦ ?_, hLeq⟩
  have hdiffAt : DifferentiableAt ℂ L z₀ :=
    ((differentiableAt_logBranchNormed (div_exp_mem_slitPlane_normed hLeq hz₀)).comp z₀
      ((hg z₀ hz₀).differentiableAt (hUo.mem_nhds hz₀))).congr_of_eventuallyEq
      (eventuallyEq_logBranchNormed_comp hUo hLc hLeq hz₀)
  exact hdiffAt.differentiableWithinAt

/-- **Global Fréchet-holomorphic logarithm on a complex normed space**: every zero-free complex
differentiable map `g : E → ℂ` on a complex normed space `E` admits a complex differentiable map
`f : E → ℂ` satisfying `Complex.exp (f z) = g z` for all `z : E`. -/
theorem exists_differentiable_cexp_comp
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {g : E → ℂ}
    (hg : Differentiable ℂ g) (h0 : ∀ z : E, g z ≠ 0) :
    ∃ f : E → ℂ, Differentiable ℂ f ∧ ∀ z : E, Complex.exp (f z) = g z := by
  let _ : NormedSpace ℝ E := NormedSpace.complexToReal
  have hU : IsSimplyConnected (univ : Set E) := by
    have : ContractibleSpace (univ : Set E) := Convex.contractibleSpace convex_univ univ_nonempty
    exact SimplyConnectedSpace.ofContractible _
  have hU₀ : (0 : ℂ) ∉ g '' univ := by
    rintro ⟨z, -, hgz⟩
    exact h0 z hgz
  obtain ⟨f, hfd, hfeq⟩ := exists_differentiableOn_eqOn_cexp_comp_of_isSimplyConnected
    hU isOpen_univ hg.differentiableOn hU₀
  exact ⟨f, differentiableOn_univ.mp hfd, fun z ↦ hfeq (mem_univ z)⟩

end HolomorphicLogarithm

/-! ### Section 2: Complex Wronskian Matrix and Non-Vanishing Criterion -/

section Wronskian

/-- The `m × m` Wronskian matrix of a tuple `f : Fin m → ℂ → ℂ` at `z : ℂ`, with `(i, j)`-entry
`iteratedDeriv i (f j) z`. -/
noncomputable def wronskianMatrix {m : ℕ} (f : Fin m → ℂ → ℂ) (z : ℂ) :
    Matrix (Fin m) (Fin m) ℂ :=
  Matrix.of fun i j : Fin m ↦ iteratedDeriv (i : ℕ) (f j) z

/-- Definitional expansion of `Complex.wronskianMatrix`. -/
theorem wronskianMatrix_def {m : ℕ} (f : Fin m → ℂ → ℂ) (z : ℂ) :
    wronskianMatrix f z = Matrix.of fun i j : Fin m ↦ iteratedDeriv (i : ℕ) (f j) z := by rfl

/-- Entry formula for `Complex.wronskianMatrix`. -/
@[simp, grind =]
theorem wronskianMatrix_apply {m : ℕ} (f : Fin m → ℂ → ℂ) (z : ℂ) (i j : Fin m) :
    wronskianMatrix f z i j = iteratedDeriv (i : ℕ) (f j) z := by rfl

/-- The Wronskian determinant `(wronskianMatrix f z).det` of `f : Fin m → ℂ → ℂ` at `z : ℂ`. -/
noncomputable def wronskian {m : ℕ} (f : Fin m → ℂ → ℂ) (z : ℂ) : ℂ :=
  (wronskianMatrix f z).det

/-- Definitional expansion of `Complex.wronskian` as a function on `ℂ`. -/
theorem wronskian_def {m : ℕ} (f : Fin m → ℂ → ℂ) :
    wronskian f = fun z ↦ (wronskianMatrix f z).det := by rfl

/-- Pointwise evaluation formula for `Complex.wronskian`. -/
@[simp, grind =]
theorem wronskian_apply {m : ℕ} (f : Fin m → ℂ → ℂ) (z : ℂ) :
    wronskian f z = (wronskianMatrix f z).det := by rfl

/-- The Wronskian of an empty tuple `Fin 0 → ℂ → ℂ` is identically `1`. -/
@[grind =]
theorem wronskian_zero (f : Fin 0 → ℂ → ℂ) (z : ℂ) : wronskian f z = 1 := by
  simp [wronskian_apply]

/-- The Wronskian of a singleton tuple `Fin 1 → ℂ → ℂ` evaluates to `f 0 z`. -/
theorem wronskian_one (f : Fin 1 → ℂ → ℂ) (z : ℂ) : wronskian f z = f 0 z := by
  simp [wronskian_apply]

/-- The Wronskian of a pair `Fin 2 → ℂ → ℂ` equals
`f 0 z * deriv (f 1) z - f 1 z * deriv (f 0) z`. -/
theorem wronskian_two (f : Fin 2 → ℂ → ℂ) (z : ℂ) :
    wronskian f z = f 0 z * deriv (f 1) z - f 1 z * deriv (f 0) z := by
  rw [wronskian_apply, Matrix.det_fin_two]
  simp [wronskianMatrix_apply, iteratedDeriv_one]

private theorem differentiable_iteratedDeriv_of_differentiable {g : ℂ → ℂ}
    (hg : Differentiable ℂ g) : ∀ k : ℕ, Differentiable ℂ (iteratedDeriv k g)
  | 0 => by simpa [iteratedDeriv_zero] using hg
  | k + 1 => by
    rw [iteratedDeriv_succ]
    exact (differentiable_iteratedDeriv_of_differentiable hg k).deriv

private theorem differentiable_prod_finset {α : Type*} (S : Finset α) {φ : α → ℂ → ℂ}
    (hφ : ∀ a ∈ S, Differentiable ℂ (φ a)) :
    Differentiable ℂ (fun z ↦ ∏ a ∈ S, φ a z) := by
  classical
  induction S using Finset.induction with
  | empty => simp [differentiable_const]
  | insert a s ha ih =>
    have hfn : (fun z ↦ ∏ x ∈ insert a s, φ x z) =
        fun z ↦ φ a z * ∏ x ∈ s, φ x z := by
      ext z; simp [Finset.prod_insert ha]
    rw [hfn]
    exact (hφ a (Finset.mem_insert_self a s)).mul
      (ih fun x hx ↦ hφ x (Finset.mem_insert_of_mem hx))

private theorem differentiable_det_matrix {q : ℕ} {B : Fin q → Fin q → ℂ → ℂ}
    (hB : ∀ i s, Differentiable ℂ (B i s)) :
    Differentiable ℂ (fun z ↦ (Matrix.of fun i s ↦ B i s z).det) := by
  have hfn : (fun z ↦ (Matrix.of fun i s ↦ B i s z).det) = fun z ↦
      ∑ σ : Equiv.Perm (Fin q),
        (Equiv.Perm.sign σ : ℂ) * ∏ s : Fin q, B (σ s) s z := by
    ext z
    simp [Matrix.det_apply, Units.smul_def, zsmul_eq_mul]
  rw [hfn]
  refine Differentiable.fun_sum fun σ _ ↦ Differentiable.const_mul ?_ _
  exact differentiable_prod_finset Finset.univ fun s _ ↦ hB (σ s) s

/-- If every `f j` is entire, then `wronskian f` is entire. -/
theorem differentiable_wronskian {m : ℕ} {f : Fin m → ℂ → ℂ}
    (hf : ∀ j, Differentiable ℂ (f j)) : Differentiable ℂ (wronskian f) :=
  differentiable_det_matrix fun i j ↦ differentiable_iteratedDeriv_of_differentiable (hf j) i

private lemma isConst_on_ball_of_deriv_eq_zero {h : ℂ → ℂ} {z₁ : ℂ} {r₁ : ℝ}
    (hh : DifferentiableOn ℂ h (Metric.ball z₁ r₁))
    (hder : ∀ z ∈ Metric.ball z₁ r₁, deriv h z = 0) :
    ∀ z ∈ Metric.ball z₁ r₁, h z = h z₁ := by
  intro z hz
  let _ : NormedSpace ℝ ℂ := NormedSpace.complexToReal
  have hfder : ∀ w ∈ Metric.ball z₁ r₁, fderivWithin ℂ h (Metric.ball z₁ r₁) w = 0 := by
    intro w hw
    have hAt : DifferentiableAt ℂ h w := (hh w hw).differentiableAt (isOpen_ball.mem_nhds hw)
    rw [fderivWithin_eq_fderiv (isOpen_ball.uniqueDiffWithinAt hw) hAt,
      hAt.hasDerivAt.hasFDerivAt.fderiv]
    refine ContinuousLinearMap.ext fun v ↦ ?_
    simp [hder w hw]
  exact (convex_ball z₁ r₁).is_const_of_fderivWithin_eq_zero hh hfder hz
    (Metric.mem_ball_self (pos_of_mem_ball hz))

private lemma wronskian_quotient_factorization {m : ℕ} {u v : Fin (m + 1) → ℂ → ℂ}
    {z₁ : ℂ} {r₁ : ℝ} (hu0 : DifferentiableOn ℂ (u 0) (Metric.ball z₁ r₁))
    (hv : ∀ j, DifferentiableOn ℂ (v j) (Metric.ball z₁ r₁))
    (hv0 : v 0 = fun _ ↦ 1)
    (huv : ∀ j, Set.EqOn (fun z ↦ v j z * u 0 z) (u j) (Metric.ball z₁ r₁)) :
    ∀ z ∈ Metric.ball z₁ r₁,
      wronskian u z = (u 0 z) ^ (m + 1) * wronskian (fun s : Fin m ↦ deriv (v s.succ)) z := by
  intro z hz
  let L : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ :=
    Matrix.of fun i s ↦ ((i : ℕ).choose (s : ℕ) : ℂ) * iteratedDeriv ((i : ℕ) - (s : ℕ)) (u 0) z
  have hmat : wronskianMatrix u z = L * wronskianMatrix v z := by
    ext i j
    have heq_id : iteratedDeriv (i : ℕ) (u j) z =
        iteratedDeriv (i : ℕ) (fun w ↦ v j w * u 0 w) z :=
      ((huv j).iteratedDeriv_of_isOpen isOpen_ball (i : ℕ) hz).symm
    have hcu : ContDiffAt ℂ (i : ℕ) (u 0) z :=
      (hu0.contDiffOn isOpen_ball).contDiffAt (isOpen_ball.mem_nhds hz)
    have hcv : ContDiffAt ℂ (i : ℕ) (v j) z :=
      ((hv j).contDiffOn isOpen_ball).contDiffAt (isOpen_ball.mem_nhds hz)
    rw [wronskianMatrix_apply, heq_id, Matrix.mul_apply]
    change iteratedDeriv (i : ℕ) (v j * u 0) z = _
    rw [iteratedDeriv_mul hcv hcu]
    have hrange :
        ∑ s : Fin (m + 1), L i s * wronskianMatrix v z s j =
          ∑ k ∈ Finset.range (m + 1),
            ((i : ℕ).choose k : ℂ) * iteratedDeriv k (v j) z *
              iteratedDeriv ((i : ℕ) - k) (u 0) z := by
      rw [← Fin.sum_univ_eq_sum_range]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      simp only [L, Matrix.of_apply, wronskianMatrix_apply]
      ring
    rw [hrange]
    refine Finset.sum_subset (Finset.range_mono (Nat.succ_le_of_lt i.isLt)) fun k _ hk ↦ ?_
    have hik : (i : ℕ) < k := Nat.lt_of_succ_le (not_lt.mp (Finset.mem_range.not.mp hk))
    simp [Nat.choose_eq_zero_of_lt hik]
  have hL_tri : L.IsLowerTriangular := fun i s his ↦ by
    have hilt : (i : ℕ) < (s : ℕ) := Fin.lt_def.mp (OrderDual.toDual_lt_toDual.mp his)
    simp [L, Nat.choose_eq_zero_of_lt hilt]
  have hL_det : L.det = (u 0 z) ^ (m + 1) := by
    rw [Matrix.det_of_isLowerTriangular L hL_tri]
    simp [L]
  have hv_det : (wronskianMatrix v z).det =
      wronskian (fun s : Fin m ↦ deriv (v s.succ)) z := by
    rw [Matrix.det_succ_column_zero, Fin.sum_univ_succ]
    have htail : ∑ i : Fin m, (-1 : ℂ) ^ (i.succ : ℕ) * wronskianMatrix v z i.succ 0 *
        ((wronskianMatrix v z).submatrix i.succ.succAbove Fin.succ).det = 0 := by
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      have h0 : wronskianMatrix v z i.succ 0 = 0 := by
        simp [wronskianMatrix_apply, hv0, iteratedDeriv_const]
      rw [h0]; ring
    have h00 : wronskianMatrix v z 0 0 = 1 := by simp [wronskianMatrix_apply, hv0]
    have hsub : (wronskianMatrix v z).submatrix (0 : Fin (m + 1)).succAbove Fin.succ =
        wronskianMatrix (fun s : Fin m ↦ deriv (v s.succ)) z := by
      ext r s
      simp [wronskianMatrix_apply, Fin.val_succ, iteratedDeriv_succ']
    rw [htail, add_zero, Fin.val_zero, pow_zero, one_mul, h00, one_mul, hsub, wronskian_apply]
  rw [wronskian_apply, hmat, Matrix.det_mul, hL_det, hv_det]

private lemma exists_sum_mul_eq_zero_on_ball_of_wronskian_eq_zero :
    ∀ (m : ℕ) {z₀ : ℂ} {r : ℝ}, 0 < r → ∀ {u : Fin m → ℂ → ℂ},
      (∀ j, DifferentiableOn ℂ (u j) (Metric.ball z₀ r)) →
      (∀ z ∈ Metric.ball z₀ r, wronskian u z = 0) →
      ∃ c : Fin m → ℂ, c ≠ 0 ∧ ∀ z ∈ Metric.ball z₀ r, ∑ j, c j * u j z = 0
  | 0, z₀, r, hr, u, _, hW => by
    exfalso
    have h1 := hW z₀ (Metric.mem_ball_self hr)
    rw [wronskian_zero] at h1
    exact one_ne_zero h1
  | m + 1, z₀, r, hr, u, hu, hW => by
    by_cases hu0_all : ∀ z ∈ Metric.ball z₀ r, u 0 z = 0
    · refine ⟨Pi.single (0 : Fin (m + 1)) (1 : ℂ),
        fun h0 ↦ (one_ne_zero : (1 : ℂ) ≠ 0) (by simpa using congr_fun h0 (0 : Fin (m + 1))),
        fun z hz ↦ ?_⟩
      rw [Fintype.sum_eq_single (0 : Fin (m + 1)) (fun j hj ↦ by simp [hj])]
      simp [hu0_all z hz]
    · push Not at hu0_all
      obtain ⟨z₁, hz₁, hu0_ne⟩ := hu0_all
      have hu0_cont : ContinuousAt (u 0) z₁ :=
        ((hu 0 z₁ hz₁).differentiableAt (isOpen_ball.mem_nhds hz₁)).continuousAt
      have hnhds : Metric.ball z₀ r ∩ {z : ℂ | u 0 z ≠ 0} ∈ 𝓝 z₁ :=
        Filter.inter_mem (isOpen_ball.mem_nhds hz₁) (hu0_cont.eventually_ne hu0_ne)
      obtain ⟨r₁, hr₁, hball₁⟩ := Metric.mem_nhds_iff.mp hnhds
      have hsub₁ : Metric.ball z₁ r₁ ⊆ Metric.ball z₀ r := fun z hz ↦ (hball₁ hz).1
      have hne₁ : ∀ z ∈ Metric.ball z₁ r₁, u 0 z ≠ 0 := fun z hz ↦ (hball₁ hz).2
      let v : Fin (m + 1) → ℂ → ℂ :=
        Fin.cons (fun _ ↦ 1) (fun s z ↦ u s.succ z / u 0 z)
      have hv_diff : ∀ j, DifferentiableOn ℂ (v j) (Metric.ball z₁ r₁) := by
        refine Fin.cases (differentiableOn_const 1) (fun s ↦ ?_)
        exact ((hu s.succ).mono hsub₁).div ((hu 0).mono hsub₁) hne₁
      have huv : ∀ j, Set.EqOn (fun z ↦ v j z * u 0 z) (u j) (Metric.ball z₁ r₁) := by
        refine Fin.cases (fun z _ ↦ by simp [v]) (fun s z hz ↦ ?_)
        simp only [v, Fin.cons_succ, div_mul_cancel₀ _ (hne₁ z hz)]
      have hW_sub : ∀ z ∈ Metric.ball z₁ r₁,
          wronskian (fun s : Fin m ↦ deriv (v s.succ)) z = 0 := by
        intro z hz
        have hfac := wronskian_quotient_factorization ((hu 0).mono hsub₁) hv_diff rfl huv z hz
        rw [hW z (hsub₁ hz)] at hfac
        exact (mul_eq_zero.mp hfac.symm).resolve_left (pow_ne_zero (m + 1) (hne₁ z hz))
      have hdv_diff : ∀ s : Fin m,
          DifferentiableOn ℂ (deriv (v s.succ)) (Metric.ball z₁ r₁) := fun s ↦
        (hv_diff s.succ).deriv isOpen_ball
      obtain ⟨d, hd_ne, hd_sum⟩ :=
        exists_sum_mul_eq_zero_on_ball_of_wronskian_eq_zero m hr₁ hdv_diff hW_sub
      let h : ℂ → ℂ := fun z ↦ ∑ s : Fin m, d s * v s.succ z
      have hh_diff : DifferentiableOn ℂ h (Metric.ball z₁ r₁) :=
        DifferentiableOn.fun_sum fun s _ ↦ (hv_diff s.succ).const_mul (d s)
      have hh_der : ∀ z ∈ Metric.ball z₁ r₁, deriv h z = 0 := by
        intro z hz
        have hsum_der : deriv h z = ∑ s : Fin m, d s * deriv (v s.succ) z := by
          change deriv (fun w ↦ ∑ s : Fin m, d s * v s.succ w) z = _
          rw [deriv_fun_sum fun s _ ↦
            (((hv_diff s.succ z hz).differentiableAt (isOpen_ball.mem_nhds hz)).const_mul (d s))]
          refine Finset.sum_congr rfl fun s _ ↦ ?_
          exact deriv_const_mul (d s)
            ((hv_diff s.succ z hz).differentiableAt (isOpen_ball.mem_nhds hz))
        rw [hsum_der, hd_sum z hz]
      have hh_const := isConst_on_ball_of_deriv_eq_zero hh_diff hh_der
      let c : Fin (m + 1) → ℂ := Fin.cons (-h z₁) d
      have hc_ne : c ≠ 0 := by
        intro hc0
        apply hd_ne
        ext s
        simpa [c] using congr_fun hc0 s.succ
      refine ⟨c, hc_ne, ?_⟩
      let F : ℂ → ℂ := fun z ↦ ∑ j : Fin (m + 1), c j * u j z
      have hF_an : AnalyticOnNhd ℂ F (Metric.ball z₀ r) :=
        (DifferentiableOn.fun_sum fun j _ ↦ (hu j).const_mul (c j)).analyticOnNhd isOpen_ball
      have hF_ev : F =ᶠ[𝓝 z₁] 0 := by
        filter_upwards [isOpen_ball.mem_nhds (Metric.mem_ball_self hr₁)] with z hz
        have hv_sum : ∑ j : Fin (m + 1), c j * v j z = 0 := by
          rw [Fin.sum_univ_succ]
          simp only [c, v, Fin.cons_zero, Fin.cons_succ, mul_one]
          change -h z₁ + h z = 0
          rw [hh_const z hz, neg_add_cancel]
        calc F z = ∑ j : Fin (m + 1), c j * (v j z * u 0 z) :=
              Finset.sum_congr rfl fun j _ ↦ by
                have hjz : u j z = v j z * u 0 z := (huv j hz).symm
                rw [hjz]
          _ = (∑ j : Fin (m + 1), c j * v j z) * u 0 z := by
              simp_rw [← mul_assoc, ← Finset.sum_mul]
          _ = 0 := by rw [hv_sum, zero_mul]
      let _ : NormedSpace ℝ ℂ := NormedSpace.complexToReal
      exact hF_an.eqOn_zero_of_preconnected_of_eventuallyEq_zero
        (convex_ball z₀ r).isPreconnected hz₁ hF_ev

/-- **Non-vanishing of the Wronskian of linearly independent entire functions**: if
`f : Fin m → ℂ → ℂ` consists of entire functions that are linearly independent over `ℂ`, then
there exists `z : ℂ` such that `wronskian f z ≠ 0`. -/
theorem exists_wronskian_ne_zero_of_linearIndependent {m : ℕ} {f : Fin m → ℂ → ℂ}
    (hf : ∀ j, Differentiable ℂ (f j)) (hli : LinearIndependent ℂ f) :
    ∃ z : ℂ, wronskian f z ≠ 0 := by
  by_contra! hall
  obtain ⟨c, hc_ne, hc_ball⟩ :=
    exists_sum_mul_eq_zero_on_ball_of_wronskian_eq_zero m (z₀ := 0) (r := 1) zero_lt_one
      (fun j ↦ (hf j).differentiableOn) (fun z _ ↦ hall z)
  let F : ℂ → ℂ := fun z ↦ ∑ j : Fin m, c j * f j z
  have hF_an : AnalyticOnNhd ℂ F univ :=
    (Differentiable.fun_sum fun j _ ↦ (hf j).const_mul (c j)).differentiableOn.analyticOnNhd
      isOpen_univ
  have hF_ev : F =ᶠ[𝓝 (0 : ℂ)] 0 := by
    filter_upwards [isOpen_ball.mem_nhds (Metric.mem_ball_self (zero_lt_one : (0 : ℝ) < 1))]
      with z hz
    exact hc_ball z hz
  have hF_univ := hF_an.eqOn_zero_of_preconnected_of_eventuallyEq_zero
    isPreconnected_univ (mem_univ (0 : ℂ)) hF_ev
  have hlin : ∑ j : Fin m, c j • f j = 0 := by
    ext z
    simpa [F, smul_eq_mul] using hF_univ (mem_univ z)
  exact hc_ne (Fintype.linearIndependent_iff.mp hli c hlin |> fun h ↦ funext h)

end Wronskian

/-! ### Section 3: Borel's Theorem on Vanishing Exponential Sums on `ℂ` -/

section BorelOneDim

private lemma meromorphic_of_differentiable' {f : ℂ → ℂ} (hf : Differentiable ℂ f) :
    Meromorphic f :=
  fun z ↦ (hf.analyticAt z).meromorphicAt

private lemma isTranscendental_cexp_comp_of_not_const {h : ℂ → ℂ}
    (hh : Differentiable ℂ h) (hnc : ¬ ∃ c : ℂ, ∀ z : ℂ, h z = c) :
    ValueDistribution.IsTranscendental (fun z ↦ Complex.exp (h z)) := by
  set F : ℂ → ℂ := fun z ↦ Complex.exp (h z)
  have hF : Differentiable ℂ F := hh.cexp
  rcases ValueDistribution.exists_eq_polynomial_eval_or_isTranscendental hF with ⟨p, hp⟩ | ht
  · exfalso
    rcases le_or_gt p.degree 0 with hdeg | hdeg
    · rw [Polynomial.eq_C_of_degree_le_zero hdeg] at hp
      have hdF : ∀ z : ℂ, deriv F z = 0 := fun z ↦ by
        rw [hp]
        simp
      have hdh : ∀ z : ℂ, deriv h z = 0 := fun z ↦ by
        have h1 : deriv F z = Complex.exp (h z) * deriv h z :=
          ((hh z).hasDerivAt.cexp).deriv
        rw [hdF z] at h1
        exact (mul_eq_zero.mp h1.symm).resolve_left (Complex.exp_ne_zero (h z))
      exact hnc ⟨h 0, fun z ↦ is_const_of_deriv_eq_zero hh hdh z 0⟩
    · obtain ⟨z₀, hz₀⟩ := Complex.exists_root hdeg
      have h0 : F z₀ = 0 := by
        rw [hp]
        exact Polynomial.IsRoot.def.mp hz₀
      exact Complex.exp_ne_zero (h z₀) h0
  · exact ht

private lemma meromorphic_prod_finset {α : Type*} (S : Finset α) {φ : α → ℂ → ℂ}
    (hφ : ∀ a ∈ S, Meromorphic (φ a)) : Meromorphic (fun z ↦ ∏ a ∈ S, φ a z) := by
  classical
  induction S using Finset.induction with
  | empty =>
    simpa only [Finset.prod_empty] using Meromorphic.const (1 : ℂ)
  | insert a s ha ih =>
    have hfn : (fun z ↦ ∏ x ∈ insert a s, φ x z) = φ a * (fun z ↦ ∏ x ∈ s, φ x z) := by
      ext z; simp [Finset.prod_insert ha]
    rw [hfn]
    exact (hφ a (Finset.mem_insert_self a s)).mul
      (ih fun x hx ↦ hφ x (Finset.mem_insert_of_mem hx))

private lemma meromorphic_sum_finset {α : Type*} (S : Finset α) {φ : α → ℂ → ℂ}
    (hφ : ∀ a ∈ S, Meromorphic (φ a)) : Meromorphic (fun z ↦ ∑ a ∈ S, φ a z) := by
  classical
  induction S using Finset.induction with
  | empty =>
    simpa only [Finset.sum_empty] using Meromorphic.const (0 : ℂ)
  | insert a s ha ih =>
    have hfn : (fun z ↦ ∑ x ∈ insert a s, φ x z) = φ a + (fun z ↦ ∑ x ∈ s, φ x z) := by
      ext z; simp [Finset.sum_insert ha]
    rw [hfn]
    exact (hφ a (Finset.mem_insert_self a s)).add
      (ih fun x hx ↦ hφ x (Finset.mem_insert_of_mem hx))

private lemma proximity_prod_finset_top_le {α : Type*} (S : Finset α) {φ : α → ℂ → ℂ}
    (hφ : ∀ a ∈ S, Meromorphic (φ a)) (r : ℝ) :
    proximity (fun z ↦ ∏ a ∈ S, φ a z) ⊤ r ≤ ∑ a ∈ S, proximity (φ a) ⊤ r := by
  classical
  induction S using Finset.induction with
  | empty =>
    simp only [Finset.prod_empty, Finset.sum_empty]
    rw [proximity_const]
    simp
  | insert a s ha ih =>
    have hprod_eq : (fun z ↦ ∏ x ∈ insert a s, φ x z) =
        φ a * (fun z ↦ ∏ x ∈ s, φ x z) := by
      ext z; simp [Finset.prod_insert ha]
    have hm_s : Meromorphic (fun z ↦ ∏ x ∈ s, φ x z) :=
      meromorphic_prod_finset s fun x hx ↦ hφ x (Finset.mem_insert_of_mem hx)
    rw [hprod_eq, Finset.sum_insert ha]
    have hmul := proximity_mul_top_le (hφ a (Finset.mem_insert_self a s)) hm_s r
    have hih := ih fun x hx ↦ hφ x (Finset.mem_insert_of_mem hx)
    simp only [Pi.add_apply] at hmul
    linarith

private lemma proximity_sum_finset_top_le {α : Type*} (S : Finset α) {φ : α → ℂ → ℂ}
    (hφ : ∀ a ∈ S, Meromorphic (φ a)) (r : ℝ) :
    proximity (fun z ↦ ∑ a ∈ S, φ a z) ⊤ r ≤
      ∑ a ∈ S, proximity (φ a) ⊤ r + (S.card : ℝ) * Real.log 2 := by
  classical
  induction S using Finset.induction with
  | empty =>
    simp only [Finset.sum_empty, Finset.card_empty, Nat.cast_zero, zero_mul, add_zero]
    rw [proximity_const]
    simp
  | insert a s ha ih =>
    have hsum_eq : (fun z ↦ ∑ x ∈ insert a s, φ x z) =
        φ a + (fun z ↦ ∑ x ∈ s, φ x z) := by
      ext z; simp [Finset.sum_insert ha]
    have hm_s : Meromorphic (fun z ↦ ∑ x ∈ s, φ x z) :=
      meromorphic_sum_finset s fun x hx ↦ hφ x (Finset.mem_insert_of_mem hx)
    rw [hsum_eq, Finset.sum_insert ha, Finset.card_insert_of_notMem ha]
    have hadd := proximity_add_top_le (hφ a (Finset.mem_insert_self a s)) hm_s r
    have hih := ih fun x hx ↦ hφ x (Finset.mem_insert_of_mem hx)
    simp only [Pi.add_apply] at hadd
    push_cast
    linarith

private lemma proximity_det_matrix_top_le {q : ℕ} {B : Fin q → Fin q → ℂ → ℂ}
    (hB : ∀ i s, Differentiable ℂ (B i s)) (r : ℝ) :
    proximity (fun z ↦ (Matrix.of fun i s ↦ B i s z).det) ⊤ r ≤
      (q.factorial : ℝ) * ∑ i : Fin q, ∑ s : Fin q, proximity (B i s) ⊤ r +
        (q.factorial : ℝ) * Real.log 2 := by
  let term : Equiv.Perm (Fin q) → ℂ → ℂ := fun σ z ↦
    (Equiv.Perm.sign σ : ℂ) * ∏ s : Fin q, B (σ s) s z
  have hdet_eq : (fun z ↦ (Matrix.of fun i s ↦ B i s z).det) =
      fun z ↦ ∑ σ ∈ (Finset.univ : Finset (Equiv.Perm (Fin q))), term σ z := by
    ext z
    simp [term, Matrix.det_apply, Units.smul_def, zsmul_eq_mul]
  have hmB : ∀ i s, Meromorphic (B i s) := fun i s ↦ meromorphic_of_differentiable' (hB i s)
  have hm_term : ∀ σ ∈ (Finset.univ : Finset (Equiv.Perm (Fin q))), Meromorphic (term σ) := by
    intro σ _
    have hfn : term σ = (fun _ ↦ (Equiv.Perm.sign σ : ℂ)) *
        fun z ↦ ∏ s ∈ Finset.univ, B (σ s) s z := by
      ext z; simp [term]
    rw [hfn]
    exact (Meromorphic.const _).mul
      (meromorphic_prod_finset Finset.univ fun s _ ↦ hmB (σ s) s)
  rw [hdet_eq]
  have h1 := proximity_sum_finset_top_le Finset.univ hm_term r
  have hcard : ((Finset.univ : Finset (Equiv.Perm (Fin q))).card : ℝ) = (q.factorial : ℝ) := by
    rw [Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
  rw [hcard] at h1
  have hterm_le : ∀ σ : Equiv.Perm (Fin q),
      proximity (term σ) ⊤ r ≤ ∑ i : Fin q, ∑ s : Fin q, proximity (B i s) ⊤ r := by
    intro σ
    have hnorm_sign : ‖(Equiv.Perm.sign σ : ℂ)‖ = 1 := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
    have hsign_eq : proximity (term σ) ⊤ r =
        proximity (fun z ↦ ∏ s ∈ (Finset.univ : Finset (Fin q)), B (σ s) s z) ⊤ r := by
      simp only [proximity_top, term, norm_mul, hnorm_sign, one_mul]
    rw [hsign_eq]
    calc proximity (fun z ↦ ∏ s ∈ (Finset.univ : Finset (Fin q)), B (σ s) s z) ⊤ r
        ≤ ∑ s ∈ (Finset.univ : Finset (Fin q)), proximity (B (σ s) s) ⊤ r :=
          proximity_prod_finset_top_le Finset.univ (fun s _ ↦ hmB (σ s) s) r
      _ = ∑ s : Fin q, proximity (B (σ s) s) ⊤ r := rfl
      _ ≤ ∑ s : Fin q, ∑ i : Fin q, proximity (B i s) ⊤ r := by
          refine Finset.sum_le_sum fun s _ ↦ ?_
          exact Finset.single_le_sum (f := fun i : Fin q ↦ proximity (B i s) ⊤ r)
            (fun i _ ↦ proximity_nonneg r) (Finset.mem_univ (σ s))
      _ = ∑ i : Fin q, ∑ s : Fin q, proximity (B i s) ⊤ r := Finset.sum_comm
  have hsum_le : ∑ σ ∈ (Finset.univ : Finset (Equiv.Perm (Fin q))), proximity (term σ) ⊤ r ≤
      (q.factorial : ℝ) * ∑ i : Fin q, ∑ s : Fin q, proximity (B i s) ⊤ r := by
    calc ∑ σ ∈ (Finset.univ : Finset (Equiv.Perm (Fin q))), proximity (term σ) ⊤ r
        ≤ ∑ _σ ∈ (Finset.univ : Finset (Equiv.Perm (Fin q))),
            ∑ i : Fin q, ∑ s : Fin q, proximity (B i s) ⊤ r :=
          Finset.sum_le_sum fun σ _ ↦ hterm_le σ
      _ = (q.factorial : ℝ) * ∑ i : Fin q, ∑ s : Fin q, proximity (B i s) ⊤ r := by
          rw [Finset.sum_const, nsmul_eq_mul, hcard]
  linarith

private lemma wronskian_eq_prod_mul_det_div {q : ℕ} (w v : Fin q → ℂ → ℂ) (z : ℂ)
    (hv : ∀ s, v s z ≠ 0) :
    wronskian w z = (∏ s : Fin q, v s z) *
      (Matrix.of fun i s : Fin q ↦ iteratedDeriv (i : ℕ) (w s) z / v s z).det := by
  have h := Matrix.det_mul_row (fun s : Fin q ↦ v s z)
    (Matrix.of fun i s : Fin q ↦ iteratedDeriv (i : ℕ) (w s) z / v s z)
  have hmat : (Matrix.of fun i s : Fin q ↦
      v s z * (Matrix.of (fun i s : Fin q ↦ iteratedDeriv (i : ℕ) (w s) z / v s z) i s)) =
      wronskianMatrix w z := by
    ext i s
    simp only [Matrix.of_apply, wronskianMatrix_apply, mul_div_cancel₀ _ (hv s)]
  rw [hmat] at h
  exact h

private lemma mul_wronskian_eq_of_sum_mul_eq_one {d : ℕ} {u : Fin (d + 1) → ℂ → ℂ}
    {a : Fin (d + 1) → ℂ} (hu : ∀ j, Differentiable ℂ (u j))
    (hsum1 : ∀ z : ℂ, ∑ j, a j * u j z = 1) (j₀ : Fin (d + 1)) (z : ℂ) :
    a j₀ * wronskian u z =
      (-1 : ℂ) ^ (j₀ : ℕ) * wronskian (fun s : Fin d ↦ deriv (u (j₀.succAbove s))) z := by
  let M := wronskianMatrix u z
  let colVec : Fin (d + 1) → ℂ := fun i ↦ ∑ j : Fin (d + 1), a j • M i j
  have hdet_col : (M.updateCol j₀ colVec).det = a j₀ * wronskian u z := by
    simpa [M, colVec, wronskian_apply, smul_eq_mul] using Matrix.det_updateCol_sum M j₀ a
  rw [← hdet_col, Matrix.det_succ_column _ j₀, Fin.sum_univ_succ]
  have hcol0 : colVec 0 = 1 := by
    simpa [colVec, M, wronskianMatrix_apply, smul_eq_mul] using hsum1 z
  have hcol_succ : ∀ k : Fin d, colVec k.succ = 0 := by
    intro k
    have hcd : ∀ j : Fin (d + 1), ContDiffAt ℂ ((k : ℕ) + 1) (fun w ↦ a j * u j w) z :=
      fun j ↦ (((hu j).const_mul (a j)).contDiff).contDiffAt
    have hsum_id : ∑ j : Fin (d + 1), a j * iteratedDeriv ((k : ℕ) + 1) (u j) z =
        iteratedDeriv ((k : ℕ) + 1) (fun w ↦ ∑ j : Fin (d + 1), a j * u j w) z := by
      rw [iteratedDeriv_fun_sum fun j _ ↦ hcd j]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [iteratedDeriv_const_mul_field]
    have hconst_id :
        iteratedDeriv ((k : ℕ) + 1) (fun w ↦ ∑ j : Fin (d + 1), a j * u j w) z = 0 := by
      have hfn : (fun w ↦ ∑ j : Fin (d + 1), a j * u j w) = fun _ ↦ (1 : ℂ) :=
        funext hsum1
      rw [hfn]
      simp [iteratedDeriv_const]
    simpa [colVec, M, wronskianMatrix_apply, smul_eq_mul] using hsum_id.trans hconst_id
  have htail : ∑ i : Fin d, (-1 : ℂ) ^ (i.succ + j₀ : ℕ) *
      (M.updateCol j₀ colVec) i.succ j₀ *
      (((M.updateCol j₀ colVec).submatrix i.succ.succAbove j₀.succAbove).det) = 0 := by
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    simp [Matrix.updateCol_self, hcol_succ i]
  have hsub : (M.updateCol j₀ colVec).submatrix (0 : Fin (d + 1)).succAbove j₀.succAbove =
      wronskianMatrix (fun s : Fin d ↦ deriv (u (j₀.succAbove s))) z := by
    ext r s
    simp only [Matrix.submatrix_apply, Fin.zero_succAbove,
      Matrix.updateCol_ne (Fin.succAbove_ne j₀ s), M, wronskianMatrix_apply,
      Fin.val_succ, iteratedDeriv_succ']
  rw [htail, add_zero]
  simp only [Fin.val_zero, zero_add, Matrix.updateCol_self, hcol0, mul_one, hsub, wronskian_apply]

private lemma sum_fin_add_one_le_sum_range_succ (g : ℕ → ℝ) (hg : ∀ k, 0 ≤ g k) :
    ∀ d : ℕ, ∑ i : Fin d, g ((i : ℕ) + 1) ≤ ∑ k ∈ Finset.range (d + 1), g k
  | 0 => by
    simp only [Finset.univ_eq_empty, Finset.sum_empty]
    exact Finset.sum_nonneg fun k _ ↦ hg k
  | d + 1 => by
    rw [Fin.sum_univ_castSucc, Finset.sum_range_succ (n := d + 1)]
    have ih := sum_fin_add_one_le_sum_range_succ g hg d
    simp only [Fin.val_castSucc, Fin.val_last]
    linarith

private lemma sum_fin_add_one_le_sum_range (g : ℕ → ℝ) (hg : ∀ k, 0 ≤ g k) (d : ℕ) :
    ∑ i : Fin d, g ((i : ℕ) + 1) ≤ ∑ k ∈ Finset.range (d + 2), g k := by
  rw [Finset.sum_range_succ (n := d + 1)]
  linarith [sum_fin_add_one_le_sum_range_succ g hg d, hg (d + 1)]

private lemma false_of_linearIndependent_sum_mul_eq_one {d : ℕ} {u : Fin (d + 1) → ℂ → ℂ}
    {a : Fin (d + 1) → ℂ} (hu : ∀ j, Differentiable ℂ (u j))
    (hu0 : ∀ j z, u j z ≠ 0) (htr : ∀ j, ValueDistribution.IsTranscendental (u j))
    (hli : LinearIndependent ℂ u) (ha : ∀ j, a j ≠ 0)
    (hsum1 : ∀ z : ℂ, ∑ j, a j * u j z = 1) : False := by
  let ratio : Fin (d + 1) → ℕ → ℂ → ℂ := fun j k z ↦ iteratedDeriv k (u j) z / u j z
  have hratio_diff : ∀ j k, Differentiable ℂ (ratio j k) := fun j k ↦
    (differentiable_iteratedDeriv_of_differentiable (hu j) k).div (hu j) (hu0 j)
  let Δ : ℂ → ℂ := fun z ↦ (Matrix.of fun i j : Fin (d + 1) ↦ ratio j (i : ℕ) z).det
  let Δ' : Fin (d + 1) → ℂ → ℂ := fun j₀ z ↦
    (Matrix.of fun i s : Fin d ↦ ratio (j₀.succAbove s) ((i : ℕ) + 1) z).det
  have hΔ_diff : Differentiable ℂ Δ :=
    differentiable_det_matrix fun i j ↦ hratio_diff j (i : ℕ)
  have hΔ'_diff : ∀ j₀, Differentiable ℂ (Δ' j₀) := fun j₀ ↦
    differentiable_det_matrix fun i s ↦ hratio_diff (j₀.succAbove s) ((i : ℕ) + 1)
  have hΔ_mero : Meromorphic Δ := meromorphic_of_differentiable' hΔ_diff
  have hΔ'_mero : ∀ j₀, Meromorphic (Δ' j₀) := fun j₀ ↦ meromorphic_of_differentiable' (hΔ'_diff j₀)
  obtain ⟨z₀, hz₀⟩ := exists_wronskian_ne_zero_of_linearIndependent hu hli
  have hΔ_ne_zero : Δ z₀ ≠ 0 := by
    intro h0
    have hfac := wronskian_eq_prod_mul_det_div u u z₀ (fun j ↦ hu0 j z₀)
    exact hz₀ (by simpa [Δ, ratio, h0] using hfac)
  have hΔ_ntop : ∀ z : ℂ, meromorphicOrderAt Δ z ≠ ⊤ := by
    intro z htop
    have ha_top : analyticOrderAt Δ z = ⊤ := by
      have heq := (hΔ_diff.analyticAt z).meromorphicOrderAt_eq
      rw [htop] at heq
      cases hord : analyticOrderAt Δ z with
      | top => rfl
      | coe n => simp [hord] at heq
    have hev0 : Δ =ᶠ[𝓝 z] 0 := analyticOrderAt_eq_top.mp ha_top
    have hall0 := (hΔ_diff.differentiableOn.analyticOnNhd
      isOpen_univ).eqOn_zero_of_preconnected_of_eventuallyEq_zero
      isPreconnected_univ (mem_univ z) hev0
    exact hΔ_ne_zero (hall0 (mem_univ z₀))
  have hrel : ∀ (j₀ : Fin (d + 1)) (z : ℂ),
      a j₀ * u j₀ z * Δ z = (-1 : ℂ) ^ (j₀ : ℕ) * Δ' j₀ z := by
    intro j₀ z
    have hmw := mul_wronskian_eq_of_sum_mul_eq_one hu hsum1 j₀ z
    have hw1 := wronskian_eq_prod_mul_det_div u u z (fun j ↦ hu0 j z)
    have hw2 := wronskian_eq_prod_mul_det_div
      (fun s : Fin d ↦ deriv (u (j₀.succAbove s)))
      (fun s : Fin d ↦ u (j₀.succAbove s)) z (fun s ↦ hu0 (j₀.succAbove s) z)
    have hΔ'_mat : (Matrix.of fun i s : Fin d ↦
        iteratedDeriv (i : ℕ) (deriv (u (j₀.succAbove s))) z / u (j₀.succAbove s) z) =
        Matrix.of fun i s : Fin d ↦ ratio (j₀.succAbove s) ((i : ℕ) + 1) z := by
      ext i s
      simp only [Matrix.of_apply, ratio, iteratedDeriv_succ']
    have hΔ'_eq : (Matrix.of fun i s : Fin d ↦
        iteratedDeriv (i : ℕ) (deriv (u (j₀.succAbove s))) z / u (j₀.succAbove s) z).det =
        Δ' j₀ z := by
      dsimp only [Δ']
      rw [hΔ'_mat]
    rw [hw1, hw2, hΔ'_eq, Fin.prod_univ_succAbove (fun j ↦ u j z) j₀] at hmw
    have hprod_ne : (∏ s : Fin d, u (j₀.succAbove s) z) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun s _ ↦ hu0 (j₀.succAbove s) z
    apply mul_right_cancel₀ hprod_ne
    linear_combination hmw
  let S_prox : ℝ → ℝ := fun r ↦
    ∑ j : Fin (d + 1), ∑ k ∈ Finset.range (d + 2), proximity (ratio j k) ⊤ r
  let T_sum : ℝ → ℝ := fun r ↦ ∑ j : Fin (d + 1), characteristic (u j) ⊤ r
  have hΔ_prox_le : ∀ r : ℝ,
      proximity Δ ⊤ r ≤ ((d + 1).factorial : ℝ) * S_prox r +
        ((d + 1).factorial : ℝ) * Real.log 2 := by
    intro r
    have h1 := proximity_det_matrix_top_le (fun i j ↦ hratio_diff j (i : ℕ)) r
    have hsum_le : ∑ i : Fin (d + 1), ∑ j : Fin (d + 1), proximity (ratio j (i : ℕ)) ⊤ r ≤
        S_prox r := by
      rw [Finset.sum_comm]
      refine Finset.sum_le_sum fun j _ ↦ ?_
      rw [Fin.sum_univ_eq_sum_range (fun k ↦ proximity (ratio j k) ⊤ r) (d + 1)]
      exact Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.range_mono (Nat.le_succ (d + 1))) (fun _ _ _ ↦ proximity_nonneg r)
    exact h1.trans (by nlinarith [Nat.factorial_pos (d + 1)])
  have hΔ'_prox_le : ∀ (j₀ : Fin (d + 1)) (r : ℝ),
      proximity (Δ' j₀) ⊤ r ≤ (d.factorial : ℝ) * S_prox r +
        (d.factorial : ℝ) * Real.log 2 := by
    intro j₀ r
    have h1 := proximity_det_matrix_top_le
      (fun i s : Fin d ↦ hratio_diff (j₀.succAbove s) ((i : ℕ) + 1)) r
    have hsum_le : ∑ i : Fin d, ∑ s : Fin d,
        proximity (ratio (j₀.succAbove s) ((i : ℕ) + 1)) ⊤ r ≤ S_prox r := by
      rw [Finset.sum_comm]
      calc ∑ s : Fin d, ∑ i : Fin d, proximity (ratio (j₀.succAbove s) ((i : ℕ) + 1)) ⊤ r
          ≤ ∑ s : Fin d, ∑ k ∈ Finset.range (d + 2),
              proximity (ratio (j₀.succAbove s) k) ⊤ r :=
            Finset.sum_le_sum fun s _ ↦
              sum_fin_add_one_le_sum_range
                (fun k ↦ proximity (ratio (j₀.succAbove s) k) ⊤ r)
                (fun _ ↦ proximity_nonneg r) d
        _ ≤ ∑ j : Fin (d + 1), ∑ k ∈ Finset.range (d + 2), proximity (ratio j k) ⊤ r := by
            rw [Fin.sum_univ_succAbove
              (fun j : Fin (d + 1) ↦ ∑ k ∈ Finset.range (d + 2), proximity (ratio j k) ⊤ r) j₀]
            linarith [Finset.sum_nonneg
              (s := Finset.range (d + 2))
              (f := fun k ↦ proximity (ratio j₀ k) ⊤ r) (fun _ _ ↦ proximity_nonneg r)]
    exact h1.trans (by nlinarith [Nat.factorial_pos d])
  set C_Δ : ℝ := max |Real.log ‖Δ 0‖| |Real.log ‖meromorphicTrailingCoeffAt Δ 0‖|
  have hC_Δ_nn : 0 ≤ C_Δ := (abs_nonneg _).trans (le_max_left _ _)
  have hu_bound : ∀ (j₀ : Fin (d + 1)) {r : ℝ}, 1 ≤ r →
      characteristic (u j₀) ⊤ r ≤
        posLog ‖(-1 : ℂ) ^ (j₀ : ℕ) / a j₀‖ + proximity (Δ' j₀) ⊤ r +
          proximity Δ ⊤ r + C_Δ := by
    intro j₀ r hr1
    rw [characteristic_top_eq_proximity_of_differentiable (hu j₀) r]
    have hcod_ne : ∀ᶠ z in codiscrete ℂ, Δ z ≠ 0 :=
      hΔ_mero.meromorphicOn.codiscreteWithin_setOfPred_ne_zero fun z _ ↦ hΔ_ntop z
    let c₀ : ℂ := (-1 : ℂ) ^ (j₀ : ℕ) / a j₀
    have hfac : u j₀ =ᶠ[codiscrete ℂ] (fun _ ↦ c₀) * (Δ' j₀ * Δ⁻¹) :=
      hcod_ne.mono fun z hz ↦ by
        simp only [c₀, Pi.mul_apply, Pi.inv_apply]
        have h := hrel j₀ z
        field_simp [ha j₀, hz] at h ⊢
        linear_combination h
    rw [proximity_congr_codiscrete hfac (zero_lt_one.trans_le hr1).ne']
    have hm_prod : Meromorphic (Δ' j₀ * Δ⁻¹) := (hΔ'_mero j₀).mul hΔ_mero.inv
    have hm1 := proximity_mul_top_le (Meromorphic.const c₀) hm_prod r
    have hm2 := proximity_mul_top_le (hΔ'_mero j₀) hΔ_mero.inv r
    simp only [Pi.add_apply, proximity_const] at hm1 hm2
    have hinv : proximity Δ⁻¹ ⊤ r ≤ proximity Δ ⊤ r + C_Δ := by
      have hc_inv : characteristic Δ⁻¹ ⊤ r ≤ characteristic Δ ⊤ r + C_Δ := by
        linarith [(abs_le.mp (characteristic_sub_characteristic_inv_le hΔ_mero (R := r))).1]
      rw [characteristic_top_eq_proximity_of_differentiable hΔ_diff r] at hc_inv
      have hN_nn : 0 ≤ logCounting Δ⁻¹ ⊤ r := logCounting_nonneg hr1
      change proximity Δ⁻¹ ⊤ r + logCounting Δ⁻¹ ⊤ r ≤ _ at hc_inv
      linarith
    linarith
  let M_coeff : ℝ := ((d + 1 : ℝ)) * ((d.factorial : ℝ) + ((d + 1).factorial : ℝ))
  let K_const : ℝ := (∑ j₀ : Fin (d + 1), posLog ‖(-1 : ℂ) ^ (j₀ : ℕ) / a j₀‖) +
    M_coeff * Real.log 2 + ((d + 1 : ℝ)) * C_Δ
  have hM_pos : 0 < M_coeff := by
    dsimp only [M_coeff]
    positivity
  have hK_nn : 0 ≤ K_const := by
    dsimp only [K_const]
    have h1 : 0 ≤ ∑ j₀ : Fin (d + 1), posLog ‖(-1 : ℂ) ^ (j₀ : ℕ) / a j₀‖ :=
      Finset.sum_nonneg fun _ _ ↦ posLog_nonneg
    have h2 : 0 ≤ Real.log 2 := Real.log_nonneg one_le_two
    positivity
  have hT_sum_le : ∀ {r : ℝ}, 1 ≤ r → T_sum r ≤ M_coeff * S_prox r + K_const := by
    intro r hr1
    calc T_sum r
        ≤ ∑ j₀ : Fin (d + 1),
            (posLog ‖(-1 : ℂ) ^ (j₀ : ℕ) / a j₀‖ + proximity (Δ' j₀) ⊤ r +
              proximity Δ ⊤ r + C_Δ) :=
          Finset.sum_le_sum fun j₀ _ ↦ hu_bound j₀ hr1
      _ ≤ ∑ j₀ : Fin (d + 1),
            (posLog ‖(-1 : ℂ) ^ (j₀ : ℕ) / a j₀‖ +
              ((d.factorial : ℝ) * S_prox r + (d.factorial : ℝ) * Real.log 2) +
              (((d + 1).factorial : ℝ) * S_prox r + ((d + 1).factorial : ℝ) * Real.log 2) +
              C_Δ) :=
          Finset.sum_le_sum fun j₀ _ ↦ by
            linarith [hΔ'_prox_le j₀ r, hΔ_prox_le r]
      _ = M_coeff * S_prox r + K_const := by
          simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
          dsimp only [M_coeff, K_const]
          ring
  set ε : ℝ := 1 / (4 * M_coeff * ((d + 2 : ℕ) : ℝ))
  have hε_pos : 0 < ε := by dsimp only [ε]; positivity
  have hsmall : ∀ p : Fin (d + 1) × Fin (d + 2),
      ∃ Ep : Set ℝ, HasZeroUpperDensity Ep ∧
        ∀ᶠ r : ℝ in atTop, r ∉ Ep →
          proximity (ratio p.1 (p.2 : ℕ)) ⊤ r ≤ ε * characteristic (u p.1) ⊤ r := by
    intro p
    obtain ⟨Ep, hEp, hSp⟩ :=
      PaperLib.ValueDistribution.proximity_iteratedDeriv_div_isSmallError (htr p.1) (p.2 : ℕ)
    refine ⟨Ep, hEp, (hSp ε hε_pos).mono fun r hr hrEp ↦ ?_⟩
    have h := hr hrEp
    rwa [abs_of_nonneg (proximity_nonneg r)] at h
  choose E_part hE_part_dens hE_part_ev using hsmall
  let E_all : Set ℝ := ⋃ p ∈ (Finset.univ : Finset (Fin (d + 1) × Fin (d + 2))), E_part p
  have hE_all : HasZeroUpperDensity E_all :=
    hasZeroUpperDensity_biUnion_finset Finset.univ fun p _ ↦ hE_part_dens p
  have hev_all : ∀ᶠ r : ℝ in atTop, ∀ p : Fin (d + 1) × Fin (d + 2),
      r ∉ E_part p → proximity (ratio p.1 (p.2 : ℕ)) ⊤ r ≤ ε * characteristic (u p.1) ⊤ r :=
    Filter.eventually_all.mpr hE_part_ev
  have hev_large : ∀ᶠ r : ℝ in atTop, 4 * K_const + 1 ≤ characteristic (u 0) ⊤ r :=
    (htr 0).tendsto_characteristic_top_atTop.eventually_ge_atTop (4 * K_const + 1)
  obtain ⟨r, hr_notMem, hr1, hr_small, hr_large⟩ :=
    (hE_all.frequently_notMem.and_eventually
      ((eventually_ge_atTop (1 : ℝ)).and (hev_all.and hev_large))).exists
  have hr_part : ∀ (j : Fin (d + 1)) (k : Fin (d + 2)),
      proximity (ratio j (k : ℕ)) ⊤ r ≤ ε * characteristic (u j) ⊤ r := by
    intro j k
    refine hr_small (j, k) fun hmem ↦ hr_notMem ?_
    exact Set.mem_biUnion (Finset.mem_univ (j, k)) hmem
  have hS_prox_le : S_prox r ≤ ((d + 2 : ℕ) : ℝ) * ε * T_sum r := by
    dsimp only [S_prox, T_sum]
    calc ∑ j : Fin (d + 1), ∑ k ∈ Finset.range (d + 2), proximity (ratio j k) ⊤ r
        = ∑ j : Fin (d + 1), ∑ k : Fin (d + 2), proximity (ratio j (k : ℕ)) ⊤ r := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [← Fin.sum_univ_eq_sum_range]
      _ ≤ ∑ j : Fin (d + 1), ∑ _k : Fin (d + 2), (ε * characteristic (u j) ⊤ r) :=
          Finset.sum_le_sum fun j _ ↦ Finset.sum_le_sum fun k _ ↦ hr_part j k
      _ = ((d + 2 : ℕ) : ℝ) * ε * ∑ j : Fin (d + 1), characteristic (u j) ⊤ r := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
            ← mul_assoc, ← Finset.mul_sum]
  have hM_S_le : M_coeff * S_prox r ≤ T_sum r / 4 := by
    have hmul := mul_le_mul_of_nonneg_left hS_prox_le hM_pos.le
    have hsimp : M_coeff * (((d + 2 : ℕ) : ℝ) * ε * T_sum r) = T_sum r / 4 := by
      dsimp only [ε]
      have hd2 : ((d + 2 : ℕ) : ℝ) ≠ 0 := by positivity
      field_simp [hM_pos.ne', hd2]
    linarith
  have hT0_le_sum : characteristic (u 0) ⊤ r ≤ T_sum r :=
    Finset.single_le_sum (fun j _ ↦ characteristic_nonneg hr1) (Finset.mem_univ 0)
  have htot := hT_sum_le hr1
  linarith

private lemma exists_sub_const_of_sum_mul_cexp_card :
    ∀ (n : ℕ) {ι : Type*} [Fintype ι] [Nonempty ι], Fintype.card ι = n →
      ∀ {g : ι → ℂ → ℂ} {c : ι → ℂ},
        (∀ j, Differentiable ℂ (g j)) → (∀ j, c j ≠ 0) →
        (∀ z : ℂ, ∑ j, c j * Complex.exp (g j z) = 0) →
        ∃ j k : ι, j ≠ k ∧ ∃ a : ℂ, ∀ z : ℂ, g j z - g k z = a := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro ι _ hne hcard g c hg hc hsum
    classical
    obtain ⟨i₀⟩ := hne
    rcases le_or_gt n 1 with hn1 | hn2
    · exfalso
      have hcard1 : Fintype.card ι ≤ 1 := hcard ▸ hn1
      have huniq : ∀ j : ι, j = i₀ := fun j ↦ Fintype.card_le_one_iff.mp hcard1 j i₀
      have h0 := hsum 0
      rw [Fintype.sum_eq_single i₀ (fun j hj ↦ absurd (huniq j) hj)] at h0
      exact mul_ne_zero (hc i₀) (Complex.exp_ne_zero (g i₀ 0)) h0
    · let ι' := {i : ι // i ≠ i₀}
      have hcard_ι' : Fintype.card ι' = n - 1 := by
        rw [Fintype.card_of_subtype (Finset.univ.erase i₀) (fun i ↦ by simp),
          Finset.card_erase_of_mem (Finset.mem_univ i₀), Finset.card_univ, hcard]
      have hne_ι' : Nonempty ι' :=
        Fintype.card_pos_iff.mp (by omega)
      let h : ι' → ℂ → ℂ := fun j z ↦ g j.val z - g i₀ z
      let F : ι' → ℂ → ℂ := fun j z ↦ Complex.exp (h j z)
      let a : ι' → ℂ := fun j ↦ -c j.val / c i₀
      have hh_diff : ∀ j : ι', Differentiable ℂ (h j) := fun j ↦ (hg j.val).sub (hg i₀)
      have ha_ne : ∀ j : ι', a j ≠ 0 := fun j ↦
        div_ne_zero (neg_ne_zero.mpr (hc j.val)) (hc i₀)
      have hsum1 : ∀ z : ℂ, ∑ j : ι', a j * F j z = 1 := by
        intro z
        have hsplit := Finset.add_sum_erase Finset.univ
          (fun j : ι ↦ c j * Complex.exp (g j z)) (Finset.mem_univ i₀)
        rw [hsum z] at hsplit
        have hsub_sum : ∑ j ∈ Finset.univ.erase i₀, c j * Complex.exp (g j z) =
            ∑ j : ι', c j.val * Complex.exp (g j.val z) :=
          Finset.sum_subtype (p := fun i : ι ↦ i ≠ i₀) (Finset.univ.erase i₀)
            (fun i ↦ by simp) (fun i ↦ c i * Complex.exp (g i z))
        rw [hsub_sum] at hsplit
        calc ∑ j : ι', a j * F j z
            = (-1 / (c i₀ * Complex.exp (g i₀ z))) *
                ∑ j : ι', c j.val * Complex.exp (g j.val z) := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun j _ ↦ ?_
              simp only [a, F, h, Complex.exp_sub]
              field_simp [hc i₀, Complex.exp_ne_zero (g i₀ z)]
          _ = (-1 / (c i₀ * Complex.exp (g i₀ z))) * (-(c i₀ * Complex.exp (g i₀ z))) := by
              congr 1; linear_combination hsplit
          _ = 1 := by
              field_simp [hc i₀, Complex.exp_ne_zero (g i₀ z)]
      by_cases hconst_some : ∃ j : ι', ∃ b : ℂ, ∀ z : ℂ, h j z = b
      · obtain ⟨j, b, hb⟩ := hconst_some
        exact ⟨j.val, i₀, j.property, b, hb⟩
      · by_cases hli : LinearIndependent ℂ F
        · exfalso
          obtain ⟨d, hd⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : Fintype.card ι' ≠ 0)
          let e : Fin (d + 1) ≃ ι' := (Fintype.equivFinOfCardEq hd).symm
          have htr : ∀ s : Fin (d + 1), ValueDistribution.IsTranscendental (F (e s)) := by
            intro s
            refine isTranscendental_cexp_comp_of_not_const (hh_diff (e s)) ?_
            intro hc_s
            exact hconst_some ⟨e s, hc_s⟩
          have hli_fin : LinearIndependent ℂ (fun s : Fin (d + 1) ↦ F (e s)) :=
            hli.comp e e.injective
          have hsum1_fin : ∀ z : ℂ, ∑ s : Fin (d + 1), a (e s) * F (e s) z = 1 := fun z ↦ by
            rw [e.sum_comp (fun j : ι' ↦ a j * F j z)]
            exact hsum1 z
          exact false_of_linearIndependent_sum_mul_eq_one
            (fun s ↦ (hh_diff (e s)).cexp)
            (fun s z ↦ Complex.exp_ne_zero _)
            htr hli_fin (fun s ↦ ha_ne (e s)) hsum1_fin
        · rw [Fintype.linearIndependent_iff] at hli
          push Not at hli
          obtain ⟨d, hd_sum, j₁, hj₁_ne⟩ := hli
          let J := {j : ι' // d j ≠ 0}
          have hne_J : Nonempty J := ⟨⟨j₁, hj₁_ne⟩⟩
          have hcard_J_lt : Fintype.card J < n := by
            have hle : Fintype.card J ≤ Fintype.card ι' := Fintype.card_subtype_le _
            omega
          have hd_zero : ∀ z : ℂ, ∑ j : J, d j.val * Complex.exp (h j.val z) = 0 := by
            intro z
            have hz := congr_fun hd_sum z
            simp only [Pi.zero_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, F] at hz
            have hsub_eq : ∑ j : J, d j.val * Complex.exp (h j.val z) =
                ∑ j : ι', d j * Complex.exp (h j z) := by
              rw [← Finset.sum_subtype (p := fun j : ι' ↦ d j ≠ 0)
                (Finset.univ.filter fun j : ι' ↦ d j ≠ 0)
                (fun j ↦ by simp) (fun j ↦ d j * Complex.exp (h j z))]
              refine Finset.sum_subset (Finset.subset_univ _) fun j _ hj ↦ ?_
              have hdj : d j = 0 := by simpa using hj
              simp [hdj]
            exact hsub_eq.trans hz
          obtain ⟨p, q, hpq, b, hb⟩ := ih (Fintype.card J) hcard_J_lt rfl
            (fun j : J ↦ hh_diff j.val) (fun j : J ↦ j.property) hd_zero
          refine ⟨p.val.val, q.val.val, ?_, b, fun z ↦ ?_⟩
          · intro heq
            exact hpq (Subtype.ext (Subtype.ext heq))
          · have hbz := hb z
            dsimp only [h] at hbz
            linear_combination hbz

/-- **Weighted Borel theorem on vanishing exponential sums on `ℂ`**: if `ι` is a nonempty finite
index type, `g : ι → ℂ → ℂ` consists of entire functions, and `c : ι → ℂ` consists of nonzero
constants satisfying `∑ j, c j * exp (g j z) = 0` for all `z : ℂ`, then there exist distinct
indices `j ≠ k` such that `g j - g k` is constant on `ℂ`. -/
theorem exists_sub_const_of_sum_mul_cexp_eq_zero
    {ι : Type*} [Fintype ι] [Nonempty ι] {g : ι → ℂ → ℂ} {c : ι → ℂ}
    (hg : ∀ j, Differentiable ℂ (g j)) (hc : ∀ j, c j ≠ 0)
    (hsum : ∀ z : ℂ, ∑ j, c j * Complex.exp (g j z) = 0) :
    ∃ j k : ι, j ≠ k ∧ ∃ a : ℂ, ∀ z : ℂ, g j z - g k z = a :=
  exists_sub_const_of_sum_mul_cexp_card (Fintype.card ι) rfl hg hc hsum

/-- **Borel's theorem on vanishing sums of entire exponentials on `ℂ`**: if `ι` is a nonempty
finite index type and `g : ι → ℂ → ℂ` consists of entire functions satisfying
`∑ j, exp (g j z) = 0` for all `z : ℂ`, then there exist distinct indices `j ≠ k` such that
`g j - g k` is constant on `ℂ`. -/
theorem exists_sub_const_of_sum_cexp_eq_zero
    {ι : Type*} [Fintype ι] [Nonempty ι] {g : ι → ℂ → ℂ}
    (hg : ∀ j, Differentiable ℂ (g j))
    (hsum : ∀ z : ℂ, ∑ j, Complex.exp (g j z) = 0) :
    ∃ j k : ι, j ≠ k ∧ ∃ c : ℂ, ∀ z : ℂ, g j z - g k z = c :=
  exists_sub_const_of_sum_mul_cexp_eq_zero hg (fun _ ↦ one_ne_zero) (by simpa using hsum)

end BorelOneDim

/-! ### Section 4: Green's Generalization to Complex Banach Spaces -/

section BorelGreenBanach

private lemma eq_zero_of_differentiable_of_interior_zero_nonempty
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {h : E → ℂ}
    (hh : Differentiable ℂ h) (hint : (interior {z : E | h z = 0}).Nonempty) :
    ∀ z : E, h z = 0 := by
  obtain ⟨z₀, hz₀⟩ := hint
  intro z
  let φ : ℂ → ℂ := fun w ↦ h (z₀ + w • (z - z₀))
  have hline : Differentiable ℂ (fun w : ℂ ↦ z₀ + w • (z - z₀)) :=
    (differentiable_id.smul_const (z - z₀)).const_add z₀
  have hφ_diff : Differentiable ℂ φ := hh.comp hline
  have hφ_an : AnalyticOnNhd ℂ φ univ := hφ_diff.differentiableOn.analyticOnNhd isOpen_univ
  have hφ_ev : φ =ᶠ[𝓝 (0 : ℂ)] 0 := by
    have hcont : ContinuousAt (fun w : ℂ ↦ z₀ + w • (z - z₀)) 0 := hline.continuous.continuousAt
    have hmem : {x : E | h x = 0} ∈ 𝓝 (z₀ + (0 : ℂ) • (z - z₀)) := by
      simpa using mem_interior_iff_mem_nhds.mp hz₀
    filter_upwards [hcont hmem] with w hw
    exact hw
  have hφ_zero := hφ_an.eqOn_zero_of_preconnected_of_eventuallyEq_zero
    isPreconnected_univ (mem_univ (0 : ℂ)) hφ_ev (mem_univ (1 : ℂ))
  simpa [φ] using hφ_zero

/-- **Weighted Borel–Green theorem on complex Banach spaces**: if `E` is a complex Banach space,
`ι` is a nonempty finite index type, `g : ι → E → ℂ` consists of Fréchet-holomorphic maps, and
`c : ι → ℂ` consists of nonzero constants satisfying `∑ j, c j * exp (g j z) = 0` for all `z : E`,
then there exist distinct indices `j ≠ k` such that `g j - g k` is constant on `E`. -/
theorem exists_sub_const_of_sum_mul_cexp_eq_zero_normedSpace
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    {ι : Type*} [Fintype ι] [Nonempty ι] {g : ι → E → ℂ} {c : ι → ℂ}
    (hg : ∀ j, Differentiable ℂ (g j)) (hc : ∀ j, c j ≠ 0)
    (hsum : ∀ z : E, ∑ j, c j * Complex.exp (g j z) = 0) :
    ∃ j k : ι, j ≠ k ∧ ∃ a : ℂ, ∀ z : E, g j z - g k z = a := by
  classical
  let P := {p : ι × ι // p.1 ≠ p.2}
  let Z : P → Set E := fun p ↦ {z : E | g p.val.1 z - g p.val.2 z = g p.val.1 0 - g p.val.2 0}
  have hZ_closed : ∀ p : P, IsClosed (Z p) := fun p ↦
    isClosed_eq ((hg p.val.1).continuous.sub (hg p.val.2).continuous) continuous_const
  have hcov : (univ : Set E) = ⋃ p : P, Z p := by
    ext z
    simp only [mem_univ, mem_iUnion, true_iff]
    have h1d_diff : ∀ j : ι, Differentiable ℂ (fun w : ℂ ↦ g j (w • z)) := fun j ↦
      (hg j).comp (differentiable_id.smul_const z)
    have h1d_sum : ∀ w : ℂ, ∑ j : ι, c j * Complex.exp (g j (w • z)) = 0 := fun w ↦ hsum (w • z)
    obtain ⟨j, k, hjk, a, ha⟩ := exists_sub_const_of_sum_mul_cexp_eq_zero h1d_diff hc h1d_sum
    refine ⟨⟨(j, k), hjk⟩, ?_⟩
    have ha1 := ha 1
    have ha0 := ha 0
    simp only [one_smul, zero_smul] at ha1 ha0
    exact ha1.trans ha0.symm
  have hex_int : ∃ p : P, (interior (Z p)).Nonempty := by
    by_contra! hall_empty
    have hnd : ∀ p : P, IsNowhereDense (Z p) := fun p ↦
      (hZ_closed p).isNowhereDense_iff.mpr (hall_empty p)
    have hempty : interior (⋃ p : P, Z p) = ∅ :=
      interior_iUnion_of_isClosed hZ_closed hnd
    rw [← hcov, interior_univ] at hempty
    exact Set.univ_nonempty.ne_empty hempty
  obtain ⟨p, hp_int⟩ := hex_int
  refine ⟨p.val.1, p.val.2, p.property, g p.val.1 0 - g p.val.2 0, fun z ↦ ?_⟩
  let h : E → ℂ := fun x ↦ (g p.val.1 x - g p.val.2 x) - (g p.val.1 0 - g p.val.2 0)
  have hh_diff : Differentiable ℂ h := ((hg p.val.1).sub (hg p.val.2)).sub_const _
  have hZ_eq : {x : E | h x = 0} = Z p := by
    ext x
    simp [h, Z, sub_eq_zero]
  have hzero := eq_zero_of_differentiable_of_interior_zero_nonempty hh_diff (hZ_eq ▸ hp_int) z
  exact sub_eq_zero.mp hzero

/-- **Borel–Green theorem on vanishing sums of exponentials on complex Banach spaces**: if `E` is
a complex Banach space, `ι` is a nonempty finite index type, and `g : ι → E → ℂ` consists of
Fréchet-holomorphic maps satisfying `∑ j, exp (g j z) = 0` for all `z : E`, then there exist
distinct indices `j ≠ k` such that `g j - g k` is constant on `E`. -/
theorem exists_sub_const_of_sum_cexp_eq_zero_normedSpace
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    {ι : Type*} [Fintype ι] [Nonempty ι] {g : ι → E → ℂ}
    (hg : ∀ j, Differentiable ℂ (g j))
    (hsum : ∀ z : E, ∑ j, Complex.exp (g j z) = 0) :
    ∃ j k : ι, j ≠ k ∧ ∃ c : ℂ, ∀ z : E, g j z - g k z = c :=
  exists_sub_const_of_sum_mul_cexp_eq_zero_normedSpace hg (fun _ ↦ one_ne_zero)
    (by simpa using hsum)

/-- **Linear-dependence rigidity for normalized zero-free Fréchet-holomorphic maps**: if `E` is a
complex Banach space, `ι` is a nonempty finite index type, `F : ι → E → ℂ` consists of zero-free
Fréchet-holomorphic maps normalized by `F j 0 = 1`, and `c : ι → ℂ` consists of nonzero constants
satisfying `∑ j, c j * F j z = 0` for all `z : E`, then `F j = F k` for some distinct indices
`j ≠ k`. -/
theorem exists_eq_of_sum_smul_zeroFree_differentiable_eq_zero
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    {ι : Type*} [Fintype ι] [Nonempty ι] {F : ι → E → ℂ} {c : ι → ℂ}
    (hF : ∀ j, Differentiable ℂ (F j)) (h0 : ∀ j z, F j z ≠ 0)
    (h1 : ∀ j, F j 0 = 1) (hc : ∀ j, c j ≠ 0)
    (hsum : ∀ z : E, ∑ j, c j * F j z = 0) :
    ∃ j k : ι, j ≠ k ∧ F j = F k := by
  choose f hf_diff hf_exp using fun j ↦ exists_differentiable_cexp_comp (hF j) (h0 j)
  have hsum_exp : ∀ z : E, ∑ j, c j * Complex.exp (f j z) = 0 := fun z ↦ by
    simpa only [hf_exp] using hsum z
  obtain ⟨j, k, hjk, b, hb⟩ :=
    exists_sub_const_of_sum_mul_cexp_eq_zero_normedSpace hf_diff hc hsum_exp
  refine ⟨j, k, hjk, funext fun z ↦ ?_⟩
  have hfj : ∀ x : E, f j x = b + f k x := fun x ↦ eq_add_of_sub_eq (hb x)
  have hprop : ∀ x : E, F j x = Complex.exp b * F k x := fun x ↦ by
    rw [← hf_exp j x, ← hf_exp k x, hfj x, Complex.exp_add]
  have hexpb : Complex.exp b = 1 := by
    have h0_eq := hprop 0
    rw [h1 j, h1 k, mul_one] at h0_eq
    exact h0_eq.symm
  rw [hprop z, hexpb, one_mul]

end BorelGreenBanach

/-! ### Section 5: Positive Benchmarks and Hypothesis Sharpness Witnesses -/

section Sharpness

/-- **Wronskian of a pair of exponential functions**: for `a, b, z : ℂ`, the Wronskian of
`z ↦ exp (a * z)` and `z ↦ exp (b * z)` equals `(b - a) * exp ((a + b) * z)`. -/
theorem wronskian_cexp_pair (a b z : ℂ) :
    wronskian ![fun w ↦ Complex.exp (a * w), fun w ↦ Complex.exp (b * w)] z =
      (b - a) * Complex.exp ((a + b) * z) := by
  rw [wronskian_two]
  have hda : deriv (fun w : ℂ ↦ Complex.exp (a * w)) z = a * Complex.exp (a * z) := by
    simpa [mul_comm] using ((hasDerivAt_id z).const_mul a).cexp.deriv
  have hdb : deriv (fun w : ℂ ↦ Complex.exp (b * w)) z = b * Complex.exp (b * z) := by
    simpa [mul_comm] using ((hasDerivAt_id z).const_mul b).cexp.deriv
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, hda, hdb]
  rw [show (a + b) * z = a * z + b * z by ring, Complex.exp_add]
  ring

/-- **Positive benchmark (antipodal exponential pair)**: for any map `g : E → ℂ` and `z : E`,
`exp (g z) + exp (g z + π * I) = 0`, with constant exponent difference `-π * I`. -/
theorem sum_cexp_pair_add_pi_mul_I {E : Type*} (g : E → ℂ) (z : E) :
    Complex.exp (g z) + Complex.exp (g z + ↑Real.pi * Complex.I) = 0 := by
  rw [Complex.exp_add, Complex.exp_pi_mul_I]
  ring

/-- **Sharpness of `Nonempty ι`**: over `Fin 0`, the exponential sum vanishes identically on `ℂ`
while no distinct pair of indices exists. -/
theorem sum_cexp_fin_zero_and_no_distinct_pair (g : Fin 0 → ℂ → ℂ) :
    (∀ z : ℂ, ∑ j : Fin 0, Complex.exp (g j z) = 0) ∧
      ¬ ∃ j k : Fin 0, j ≠ k ∧ ∃ c : ℂ, ∀ z : ℂ, g j z - g k z = c :=
  ⟨fun _ ↦ Finset.sum_empty, fun ⟨j, _⟩ ↦ Fin.elim0 j⟩

/-- **Sharpness of the zero-free hypothesis** in
`exists_eq_of_sum_smul_zeroFree_differentiable_eq_zero`: there exist three entire functions
`F : Fin 3 → ℂ → ℂ` normalized by `F j 0 = 1` and nonzero coefficients `c : Fin 3 → ℂ` such that
`∑ j, c j * F j z = 0` for all `z : ℂ` (with `F 2` vanishing at `π + I * log 2`), yet `F 0`, `F 1`,
and `F 2` are pairwise distinct. -/
theorem exists_sum_mul_differentiable_eq_zero_pairwise_ne :
    ∃ (F : Fin 3 → ℂ → ℂ) (c : Fin 3 → ℂ),
      (∀ j, Differentiable ℂ (F j)) ∧
      (∀ j, F j 0 = 1) ∧
      (∀ j, c j ≠ 0) ∧
      (∀ z : ℂ, ∑ j, c j * F j z = 0) ∧
      (∃ z₀ : ℂ, F 2 z₀ = 0) ∧
      Pairwise fun j k ↦ F j ≠ F k := by
  let F : Fin 3 → ℂ → ℂ
    | 0 => fun _ ↦ 1
    | 1 => fun z ↦ Complex.exp (Complex.I * z)
    | 2 => fun z ↦ (1 / 3 : ℂ) + (2 / 3 : ℂ) * Complex.exp (Complex.I * z)
  let c : Fin 3 → ℂ
    | 0 => 1
    | 1 => 2
    | 2 => -3
  refine ⟨F, c, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro j
    fin_cases j
    · exact differentiable_const 1
    · exact (differentiable_id.const_mul Complex.I).cexp
    · exact ((differentiable_id.const_mul Complex.I).cexp.const_mul (2 / 3 : ℂ)).const_add _
  · intro j
    fin_cases j <;> simp [F]; norm_num
  · intro j
    fin_cases j <;> simp [c]
  · intro z
    rw [Fin.sum_univ_three]
    dsimp only [F, c]
    ring
  · refine ⟨(Real.pi : ℂ) + Complex.I * (Real.log 2 : ℂ), ?_⟩
    dsimp only [F]
    have hexp : Complex.exp (Complex.I * ((Real.pi : ℂ) + Complex.I * (Real.log 2 : ℂ))) =
        -(1 / 2 : ℂ) := by
      have harg : Complex.I * ((Real.pi : ℂ) + Complex.I * (Real.log 2 : ℂ)) =
          ↑Real.pi * Complex.I - (Real.log 2 : ℂ) := by
        simp [mul_add, ← mul_assoc, Complex.I_mul_I]
        ring
      rw [harg, Complex.exp_sub, Complex.exp_pi_mul_I, ← Complex.ofReal_exp,
        Real.exp_log zero_lt_two]
      norm_num
    rw [hexp]
    norm_num
  · intro j k hjk hEq
    have hpi : Complex.exp (Complex.I * (Real.pi : ℂ)) = -1 := by
      rw [mul_comm, Complex.exp_pi_mul_I]
    have hval := congr_fun hEq (Real.pi : ℂ)
    fin_cases j <;> fin_cases k
    · exact hjk rfl
    · simp [F, hpi] at hval; norm_num at hval
    · simp [F, hpi] at hval; norm_num at hval
    · simp [F, hpi] at hval; norm_num at hval
    · exact hjk rfl
    · simp [F, hpi] at hval; norm_num at hval
    · simp [F, hpi] at hval; norm_num at hval
    · simp [F, hpi] at hval; norm_num at hval
    · exact hjk rfl

end Sharpness

end Complex
