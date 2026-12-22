module

public import PaperLib.Probability.StochasticCalculus.ItoFormula.MultiItoProcess.MultivariateFormula
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2

import PaperLib.Probability.StochasticCalculus.MultidimItoFormula.Approx

/-!
# Euclidean and Compactly Contained `C²` Itô Formulas for Multi-Brownian Itô Processes

This module reformulates the coordinatewise multivariate `C²` Itô formula
(`ProbabilityTheory.IsBoundedMultiItoProcess.comp_contDiff_pi` from
`PaperLib.Probability.StochasticCalculus.ItoFormula.MultiItoProcess.MultivariateFormula`)
in coordinate-free Euclidean form and extends it to `C²` observables on open domains whose state
process stays inside a compact subset:

1. **Euclidean and compactly contained `C²` Itô formulas**
   (`ProbabilityTheory.IsBoundedMultiItoProcess.comp_contDiff_euclidean`,
   `ProbabilityTheory.IsBoundedMultiItoProcess.comp_contDiffOn_euclidean_of_mem_compact`):
   expresses drift and diffusions via `gradient` and `fderiv ℝ (fderiv ℝ Φ)` on
   `EuclideanSpace ℝ (Fin n)`, and passes from `ContDiffOn ℝ 2 Φ U` on an open set `U` to a
   globally `C²` extension on a compact subset `K ⊆ U` via
   `exists_contDiff_two_eq_on_open_nhds_of_isCompact`.
2. **Non-separable Euclidean witnesses and Hessian sharpness**
   (`ProbabilityTheory.exists_isBoundedMultiItoProcess_exp_quad`,
   `ProbabilityTheory.exists_not_isBoundedMultiItoProcess_omit_hessian`): constructs a bounded
   trigonometrically driven process on `MultiWienerSpace (Fin 2)` composed with
   `x ↦ exp (x₀² + x₀ x₁ + x₁²)` and proves that omitting the second-order Hessian drift term
   violates `IsBoundedMultiItoProcess`.

## Main declarations

* `ProbabilityTheory.IsBoundedMultiItoProcess.comp_contDiff_euclidean`,
  `ProbabilityTheory.IsBoundedMultiItoProcess.comp_contDiffOn_euclidean_of_mem_compact`.
* `ProbabilityTheory.exists_isBoundedMultiItoProcess_exp_quad`,
  `ProbabilityTheory.exists_not_isBoundedMultiItoProcess_omit_hessian`.

## References

* Jingdong Zhang, Luan Yang, Murilo S. Baptista, Zefeng Zhang, Qunxi Zhu, et al., *Ptolemy's
  Equant Equates to a Universal Dynamical Clock via Machine Learning*, arXiv:2607.15472 (2026)
  (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Finset TauCeti TauCeti.Finance TauCeti.Probability
open PaperLib.ProbabilityTheory (isBoundedMultiItoProcess_congr_drift_diff)
open scoped NNReal ENNReal Topology InnerProductSpace

/-! ### 1. Private coordinate-partial and Hessian-coercivity helpers -/

section PrivateHelpers

private lemma coordPartial_eq_fderiv_single {n : ℕ} (i : Fin n)
    {Φ : (Fin n → ℝ) → ℝ} (hΦ : Differentiable ℝ Φ) (x : Fin n → ℝ) :
    coordPartial i Φ x = fderiv ℝ Φ x (Pi.single i 1) :=
  (hΦ x).lineDeriv_eq_fderiv

private lemma contDiff_one_coordPartial {n : ℕ} (i : Fin n)
    {Φ : (Fin n → ℝ) → ℝ} (hΦ : ContDiff ℝ 2 Φ) :
    ContDiff ℝ 1 (coordPartial i Φ) := by
  have heq : coordPartial i Φ = fun x ↦ fderiv ℝ Φ x (Pi.single i 1) :=
    funext (coordPartial_eq_fderiv_single i (hΦ.differentiable (by norm_num)))
  rw [heq]
  exact (hΦ.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const

private lemma exp_quad_second_fderiv_ge (x v : EuclideanSpace ℝ (Fin 2)) :
    let Φ : EuclideanSpace ℝ (Fin 2) → ℝ := fun y ↦ Real.exp (y 0 ^ 2 + y 0 * y 1 + y 1 ^ 2)
    v 0 ^ 2 + v 1 ^ 2 ≤ fderiv ℝ (fderiv ℝ Φ) x v v := by
  intro Φ
  let q : EuclideanSpace ℝ (Fin 2) → ℝ := fun y ↦ y 0 ^ 2 + y 0 * y 1 + y 1 ^ 2
  have hq_c2 : ContDiff ℝ 2 q :=
    ((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0).contDiff.pow 2).add
      ((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0).contDiff.mul
        (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1).contDiff) |>.add
      ((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1).contDiff.pow 2)
  have hΦ_c2 : ContDiff ℝ 2 Φ := Real.contDiff_exp.comp hq_c2
  let c₁ : ℝ := (2 * x 0 + x 1) * v 0 + (x 0 + 2 * x 1) * v 1
  let c₂ : ℝ := q v
  have hq_line (t : ℝ) : q (x + t • v) = q x + c₁ * t + c₂ * t ^ 2 := by
    simp only [q, c₁, c₂, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    ring
  have hΦ_line (t : ℝ) : Φ (x + t • v) = Real.exp (q x + c₁ * t + c₂ * t ^ 2) := by
    change Real.exp (q (x + t • v)) = _; rw [hq_line t]
  have hd_line (t : ℝ) : HasDerivAt (fun s : ℝ ↦ Φ (x + s • v))
      (fderiv ℝ Φ (x + t • v) v) t := by
    have hd_arg : HasDerivAt (fun s : ℝ ↦ x + s • v) v t := by
      have h := (hasDerivAt_const t x).fun_add ((hasDerivAt_id t).smul_const v)
      rwa [zero_add, one_smul] at h
    exact ((hΦ_c2.differentiable (by norm_num)) (x + t • v)).hasFDerivAt.comp_hasDerivAt t hd_arg
  have hd_exp (t : ℝ) : HasDerivAt (fun s : ℝ ↦ Φ (x + s • v))
      ((c₁ + 2 * c₂ * t) * Real.exp (q x + c₁ * t + c₂ * t ^ 2)) t := by
    have hfun : (fun s : ℝ ↦ Φ (x + s • v)) = fun s ↦ Real.exp (q x + c₁ * s + c₂ * s ^ 2) :=
      funext hΦ_line
    rw [hfun]
    have hpoly : HasDerivAt (fun s : ℝ ↦ q x + c₁ * s + c₂ * s ^ 2) (c₁ + 2 * c₂ * t) t := by
      have h1 : HasDerivAt (fun s : ℝ ↦ c₁ * s) c₁ t := by
        simpa using (hasDerivAt_id t).const_mul c₁
      have h2 : HasDerivAt (fun s : ℝ ↦ c₂ * s ^ 2) (c₂ * (2 * t)) t := by
        simpa using ((hasDerivAt_pow 2 t).const_mul c₂)
      have hsum := ((hasDerivAt_const t (q x)).fun_add h1).fun_add h2
      rw [zero_add, show c₁ + c₂ * (2 * t) = c₁ + 2 * c₂ * t by ring] at hsum
      exact hsum
    rw [mul_comm]
    exact hpoly.exp
  have hderiv_eq (t : ℝ) : fderiv ℝ Φ (x + t • v) v =
      (c₁ + 2 * c₂ * t) * Real.exp (q x + c₁ * t + c₂ * t ^ 2) :=
    (hd_line t).unique (hd_exp t)
  have hd2_fderiv : HasDerivAt (fun t : ℝ ↦ fderiv ℝ Φ (x + t • v) v)
      (fderiv ℝ (fderiv ℝ Φ) x v v) 0 := by
    have hfd1 := ((hΦ_c2.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero) x
    have happly : HasFDerivAt (fun y ↦ fderiv ℝ Φ y v)
        ((ContinuousLinearMap.apply ℝ ℝ v).comp (fderiv ℝ (fderiv ℝ Φ) x)) x :=
      (ContinuousLinearMap.apply ℝ ℝ v).hasFDerivAt.comp x hfd1.hasFDerivAt
    have happly' : HasFDerivAt (fun y ↦ fderiv ℝ Φ y v)
        ((ContinuousLinearMap.apply ℝ ℝ v).comp (fderiv ℝ (fderiv ℝ Φ) x))
        (x + (0 : ℝ) • v) := by
      simpa only [zero_smul, add_zero] using happly
    have hd_arg : HasDerivAt (fun t : ℝ ↦ x + t • v) v 0 := by
      have h := (hasDerivAt_const (0 : ℝ) x).fun_add ((hasDerivAt_id (0 : ℝ)).smul_const v)
      rwa [zero_add, one_smul] at h
    exact happly'.comp_hasDerivAt 0 hd_arg
  have hd2_exp : HasDerivAt (fun t : ℝ ↦ (c₁ + 2 * c₂ * t) * Real.exp (q x + c₁ * t + c₂ * t ^ 2))
      (2 * c₂ * Real.exp (q x) + c₁ * (c₁ * Real.exp (q x))) 0 := by
    have h1 : HasDerivAt (fun t : ℝ ↦ c₁ + 2 * c₂ * t) (2 * c₂) 0 := by
      have h := (hasDerivAt_const (0 : ℝ) c₁).fun_add ((hasDerivAt_id (0 : ℝ)).const_mul (2 * c₂))
      rwa [zero_add, mul_one] at h
    have hpoly : HasDerivAt (fun t : ℝ ↦ q x + c₁ * t + c₂ * t ^ 2) c₁ 0 := by
      have ha : HasDerivAt (fun t : ℝ ↦ c₁ * t) c₁ 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).const_mul c₁
      have hb : HasDerivAt (fun t : ℝ ↦ c₂ * t ^ 2) 0 0 := by
        simpa using (hasDerivAt_pow 2 (0 : ℝ)).const_mul c₂
      simpa only [zero_add, add_zero] using
        ((hasDerivAt_const (0 : ℝ) (q x)).fun_add ha).fun_add hb
    have h2 : HasDerivAt (fun t : ℝ ↦ Real.exp (q x + c₁ * t + c₂ * t ^ 2))
        (c₁ * Real.exp (q x)) 0 := by
      convert hpoly.exp using 1; simp; ring
    convert h1.fun_mul h2 using 1; simp
  have hd2_val : fderiv ℝ (fderiv ℝ Φ) x v v = Real.exp (q x) * (c₁ ^ 2 + 2 * c₂) := by
    have heq := hd2_fderiv.unique (hd2_exp.congr_of_eventuallyEq
      (Filter.Eventually.of_forall hderiv_eq))
    rw [heq]; ring
  have hq_nn (y : EuclideanSpace ℝ (Fin 2)) : 0 ≤ q y := by
    dsimp only [q]
    have hid : y 0 ^ 2 + y 0 * y 1 + y 1 ^ 2 =
        (1 / 2 : ℝ) * (y 0 + y 1) ^ 2 + (1 / 2 : ℝ) * (y 0 ^ 2 + y 1 ^ 2) := by ring
    rw [hid]; positivity
  have hexp_ge_one : 1 ≤ Real.exp (q x) := Real.one_le_exp (hq_nn x)
  have h2c2_ge : v 0 ^ 2 + v 1 ^ 2 ≤ c₁ ^ 2 + 2 * c₂ := by
    have hc2_id : 2 * c₂ = (v 0 + v 1) ^ 2 + (v 0 ^ 2 + v 1 ^ 2) := by dsimp [c₂, q]; ring
    nlinarith [sq_nonneg c₁, sq_nonneg (v 0 + v 1)]
  rw [hd2_val]
  calc v 0 ^ 2 + v 1 ^ 2 ≤ c₁ ^ 2 + 2 * c₂ := h2c2_ge
    _ = 1 * (c₁ ^ 2 + 2 * c₂) := (one_mul _).symm
    _ ≤ Real.exp (q x) * (c₁ ^ 2 + 2 * c₂) :=
        mul_le_mul_of_nonneg_right hexp_ge_one (by linarith [sq_nonneg (v 0), sq_nonneg (v 1)])

end PrivateHelpers

namespace ProbabilityTheory

/-! ### 2. Euclidean and compactly contained `C²` Itô formulas -/

section EuclideanC2Ito

/-- **Multivariate `C²` Itô formula on Euclidean space `EuclideanSpace ℝ (Fin n)`**, expressed
in terms of `gradient` and `fderiv ℝ (fderiv ℝ Φ)`. -/
theorem IsBoundedMultiItoProcess.comp_contDiff_euclidean {κ : Type*} [Fintype κ] {n : ℕ}
    {X : ℝ≥0 → MultiWienerSpace κ → EuclideanSpace ℝ (Fin n)}
    {X₀ : MultiWienerSpace κ → EuclideanSpace ℝ (Fin n)}
    {a : ℝ≥0 → MultiWienerSpace κ → EuclideanSpace ℝ (Fin n)}
    {b : κ → ℝ≥0 → MultiWienerSpace κ → EuclideanSpace ℝ (Fin n)}
    (hX : ∀ i : Fin n, IsBoundedMultiItoProcess
      (fun t ω ↦ X t ω i) (fun ω ↦ X₀ ω i) (fun t ω ↦ a t ω i) (fun k t ω ↦ b k t ω i))
    {Φ : EuclideanSpace ℝ (Fin n) → ℝ} (hΦ : ContDiff ℝ 2 Φ) :
    IsBoundedMultiItoProcess
      (fun t ω ↦ Φ (X t ω))
      (fun ω ↦ Φ (X₀ ω))
      (fun t ω ↦ ⟪gradient Φ (X t ω), a t ω⟫_ℝ +
        (1 / 2 : ℝ) * ∑ k : κ, fderiv ℝ (fderiv ℝ Φ) (X t ω) (b k t ω) (b k t ω))
      (fun k t ω ↦ ⟪gradient Φ (X t ω), b k t ω⟫_ℝ) := by
  let iso := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n ↦ ℝ)
  let L : (Fin n → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin n) := iso.symm
  let u (i : Fin n) : EuclideanSpace ℝ (Fin n) := L (Pi.single i 1)
  let Ψ : (Fin n → ℝ) → ℝ := Φ ∘ L
  have hΨ_c2 : ContDiff ℝ 2 Ψ := hΦ.comp iso.symm.contDiff
  have hL_vec (v : EuclideanSpace ℝ (Fin n)) : L (fun r ↦ v r) = v := PiLp.ext fun _ ↦ rfl
  have hsum_basis (v : EuclideanSpace ℝ (Fin n)) : ∑ i : Fin n, v i • u i = v := by
    ext i; simp [u, L, iso, Pi.single_apply]
  have hcp1 (i : Fin n) (y : Fin n → ℝ) :
      coordPartial i Ψ y = fderiv ℝ Φ (L y) (u i) := by
    rw [coordPartial_eq_fderiv_single i (hΨ_c2.differentiable (by norm_num))]
    rw [show Ψ = Φ ∘ L from rfl,
      fderiv_comp y ((hΦ.differentiable (by norm_num)) (L y)) L.differentiableAt, L.fderiv,
      ContinuousLinearMap.comp_apply]
  have hcp2 (i j : Fin n) (y : Fin n → ℝ) :
      coordPartial i (coordPartial j Ψ) y = fderiv ℝ (fderiv ℝ Φ) (L y) (u i) (u j) := by
    rw [coordPartial_eq_fderiv_single i ((contDiff_one_coordPartial j hΨ_c2).differentiable
      one_ne_zero)]
    have hcpj_eq : coordPartial j Ψ =
        (ContinuousLinearMap.apply ℝ ℝ (u j)) ∘ fun z ↦ fderiv ℝ Φ (L z) := funext (hcp1 j)
    have hdΦ1 : Differentiable ℝ (fderiv ℝ Φ) :=
      (hΦ.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero
    have hfd_comp : HasFDerivAt (fun z ↦ fderiv ℝ Φ (L z))
        ((fderiv ℝ (fderiv ℝ Φ) (L y)).comp L) y :=
      (hdΦ1 (L y)).hasFDerivAt.comp y L.hasFDerivAt
    rw [hcpj_eq, ((ContinuousLinearMap.apply ℝ ℝ (u j)).hasFDerivAt.comp y hfd_comp).fderiv]
    rfl
  have hgrad_sum (x v : EuclideanSpace ℝ (Fin n)) :
      ∑ i : Fin n, coordPartial i Ψ (fun r ↦ x r) * v i = ⟪gradient Φ x, v⟫_ℝ := by
    rw [inner_gradient_left]
    calc ∑ i : Fin n, coordPartial i Ψ (fun r ↦ x r) * v i
        = ∑ i : Fin n, v i * fderiv ℝ Φ x (u i) :=
          Finset.sum_congr rfl fun i _ ↦ by rw [hcp1 i, hL_vec, mul_comm]
      _ = ∑ i : Fin n, fderiv ℝ Φ x (v i • u i) :=
          Finset.sum_congr rfl fun i _ ↦ by rw [map_smul, smul_eq_mul]
      _ = fderiv ℝ Φ x (∑ i : Fin n, v i • u i) := (map_sum (fderiv ℝ Φ x) _ _).symm
      _ = fderiv ℝ Φ x v := by rw [hsum_basis]
  have hhess_sum (x v : EuclideanSpace ℝ (Fin n)) :
      ∑ i : Fin n, ∑ j : Fin n, coordPartial i (coordPartial j Ψ) (fun r ↦ x r) * (v i * v j) =
        fderiv ℝ (fderiv ℝ Φ) x v v := by
    calc ∑ i : Fin n, ∑ j : Fin n,
          coordPartial i (coordPartial j Ψ) (fun r ↦ x r) * (v i * v j)
        = ∑ i : Fin n, ∑ j : Fin n, fderiv ℝ (fderiv ℝ Φ) x (v i • u i) (v j • u j) :=
          Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
            simp only [hcp2 i j, hL_vec, map_smul, smul_apply, smul_eq_mul]; ring
      _ = ∑ i : Fin n, fderiv ℝ (fderiv ℝ Φ) x (v i • u i) (∑ j : Fin n, v j • u j) :=
          Finset.sum_congr rfl fun i _ ↦ (map_sum (fderiv ℝ (fderiv ℝ Φ) x (v i • u i)) _ _).symm
      _ = (∑ i : Fin n, fderiv ℝ (fderiv ℝ Φ) x (v i • u i)) (∑ j : Fin n, v j • u j) :=
          (sum_apply Finset.univ (fun i ↦ fderiv ℝ (fderiv ℝ Φ) x (v i • u i)) _).symm
      _ = fderiv ℝ (fderiv ℝ Φ) x (∑ i : Fin n, v i • u i) (∑ j : Fin n, v j • u j) := by
          rw [← map_sum]
      _ = fderiv ℝ (fderiv ℝ Φ) x v v := by rw [hsum_basis]
  have hbase := IsBoundedMultiItoProcess.comp_contDiff_pi hX hΨ_c2
  have hval_eq : (fun t ω ↦ Ψ (fun r ↦ X t ω r)) = fun t ω ↦ Φ (X t ω) :=
    funext₂ fun t ω ↦ by simp only [Ψ, Function.comp_apply, hL_vec]
  have hval0_eq : (fun ω ↦ Ψ (fun r ↦ X₀ ω r)) = fun ω ↦ Φ (X₀ ω) :=
    funext fun ω ↦ by simp only [Ψ, Function.comp_apply, hL_vec]
  rw [hval_eq, hval0_eq] at hbase
  refine isBoundedMultiItoProcess_congr_drift_diff hbase (fun t ω ↦ ?_) (fun k t ω ↦ ?_)
  · rw [hgrad_sum]; congr 1; congr 1
    calc ∑ i : Fin n, ∑ j : Fin n, coordPartial i (coordPartial j Ψ) (fun r ↦ X t ω r) *
            ∑ k : κ, b k t ω i * b k t ω j
        = ∑ k : κ, ∑ i : Fin n, ∑ j : Fin n,
            coordPartial i (coordPartial j Ψ) (fun r ↦ X t ω r) * (b k t ω i * b k t ω j) := by
          simp_rw [Finset.mul_sum]
          exact (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm).trans Finset.sum_comm
      _ = ∑ k : κ, fderiv ℝ (fderiv ℝ Φ) (X t ω) (b k t ω) (b k t ω) :=
          Finset.sum_congr rfl fun k _ ↦ hhess_sum (X t ω) (b k t ω)
  · exact hgrad_sum (X t ω) (b k t ω)

/-- **Euclidean `C²` Itô formula on open domains for compactly contained processes**: if `X`
remains inside a compact subset `K ⊆ U` of an open set `U` and `Φ` is `C²` on `U`, then `Φ ∘ X`
satisfies the Euclidean `C²` Itô formula. -/
theorem IsBoundedMultiItoProcess.comp_contDiffOn_euclidean_of_mem_compact
    {κ : Type*} [Fintype κ] {n : ℕ}
    {U K : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U) (hK : IsCompact K) (hKU : K ⊆ U)
    {X : ℝ≥0 → MultiWienerSpace κ → EuclideanSpace ℝ (Fin n)}
    {X₀ : MultiWienerSpace κ → EuclideanSpace ℝ (Fin n)}
    {a : ℝ≥0 → MultiWienerSpace κ → EuclideanSpace ℝ (Fin n)}
    {b : κ → ℝ≥0 → MultiWienerSpace κ → EuclideanSpace ℝ (Fin n)}
    (hX : ∀ i : Fin n, IsBoundedMultiItoProcess
      (fun t ω ↦ X t ω i) (fun ω ↦ X₀ ω i) (fun t ω ↦ a t ω i) (fun k t ω ↦ b k t ω i))
    {Φ : EuclideanSpace ℝ (Fin n) → ℝ} (hΦ : ContDiffOn ℝ 2 Φ U)
    (hXK : ∀ t ω, X t ω ∈ K) :
    IsBoundedMultiItoProcess
      (fun t ω ↦ Φ (X t ω))
      (fun ω ↦ Φ (X₀ ω))
      (fun t ω ↦ ⟪gradient Φ (X t ω), a t ω⟫_ℝ +
        (1 / 2 : ℝ) * ∑ k : κ, fderiv ℝ (fderiv ℝ Φ) (X t ω) (b k t ω) (b k t ω))
      (fun k t ω ↦ ⟪gradient Φ (X t ω), b k t ω⟫_ℝ) := by
  obtain ⟨W, g, hW_open, hKW, _, hg_c2, hg_eq⟩ :=
    exists_contDiff_two_eq_on_open_nhds_of_isCompact hU hK hKU hΦ
  have hg_ito := IsBoundedMultiItoProcess.comp_contDiff_euclidean hX hg_c2
  have hval_eq : (fun t ω ↦ g (X t ω)) = fun t ω ↦ Φ (X t ω) :=
    funext₂ fun t ω ↦ hg_eq (X t ω) (hKW (hXK t ω))
  have hfg (x : EuclideanSpace ℝ (Fin n)) (hx : x ∈ W) : g =ᶠ[𝓝 x] Φ :=
    Filter.eventually_of_mem (hW_open.mem_nhds hx) hg_eq
  have hgrad_eq (x : EuclideanSpace ℝ (Fin n)) (hx : x ∈ W) : gradient g x = gradient Φ x :=
    (hfg x hx).gradient_eq
  have hhess_eq (x : EuclideanSpace ℝ (Fin n)) (hx : x ∈ W) :
      fderiv ℝ (fderiv ℝ g) x = fderiv ℝ (fderiv ℝ Φ) x :=
    (hfg x hx).fderiv.fderiv_eq
  rw [hval_eq] at hg_ito
  have hg_ito' := isBoundedMultiItoProcess_congr_drift_diff hg_ito
    (fun t ω ↦ by rw [hgrad_eq _ (hKW (hXK t ω)), hhess_eq _ (hKW (hXK t ω))])
    (fun k t ω ↦ by rw [hgrad_eq _ (hKW (hXK t ω))])
  refine ⟨hg_ito'.isStronglyPredictable_X, hg_ito'.ae_continuous_X, hg_ito'.local_bound_X,
    hg_ito'.isStronglyPredictable_drift, hg_ito'.local_bound_drift,
    hg_ito'.isStronglyPredictable_diff, hg_ito'.local_bound_diff, fun t ↦ ?_⟩
  have hX0_ae : ∀ᵐ ω ∂(multiWienerMeasure κ), X 0 ω = X₀ ω :=
    (ae_all_iff.mpr fun i ↦ (hX i).zero_ae_eq).mono fun ω hω ↦ PiLp.ext hω
  filter_upwards [hg_ito'.ae_eq t, hX0_ae] with ω hω h0
  have hX0W : X₀ ω ∈ W := by rw [← h0]; exact hKW (hXK 0 ω)
  simpa only [hg_eq (X₀ ω) hX0W] using hω

end EuclideanC2Ito

/-! ### 3. Non-separable Euclidean witnesses and necessity of the Hessian drift -/

section Witnesses

/-- **Positive two-dimensional witness on `MultiWienerSpace (Fin 2)`**: on the nontrivial
two-dimensional Wiener space, the planar process
`X_t = (cos W⁰_t + sin W¹_t, sin W⁰_t + cos W¹_t)` composed with the non-separable observable
`Φ(x₀, x₁) = exp (x₀² + x₀ x₁ + x₁²)` satisfies `IsBoundedMultiItoProcess` with initial value
`exp 3` and strictly positive Hessian drift bounded below by `1` everywhere. -/
theorem exists_isBoundedMultiItoProcess_exp_quad :
    Nontrivial (MultiWienerSpace (Fin 2)) ∧
    let X : ℝ≥0 → MultiWienerSpace (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun t ω ↦
      WithLp.toLp 2
        ![Real.cos (multiWienerCoord 0 t ω) + Real.sin (multiWienerCoord 1 t ω),
          Real.sin (multiWienerCoord 0 t ω) + Real.cos (multiWienerCoord 1 t ω)]
    let X₀ : MultiWienerSpace (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun _ ↦ WithLp.toLp 2 ![1, 1]
    let a : ℝ≥0 → MultiWienerSpace (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun t ω ↦
      WithLp.toLp 2
        ![-(1 / 2 : ℝ) * (Real.cos (multiWienerCoord 0 t ω) + Real.sin (multiWienerCoord 1 t ω)),
          -(1 / 2 : ℝ) * (Real.sin (multiWienerCoord 0 t ω) + Real.cos (multiWienerCoord 1 t ω))]
    let b : Fin 2 → ℝ≥0 → MultiWienerSpace (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
      ![fun t ω ↦
          WithLp.toLp 2 ![-Real.sin (multiWienerCoord 0 t ω), Real.cos (multiWienerCoord 0 t ω)],
        fun t ω ↦
          WithLp.toLp 2 ![Real.cos (multiWienerCoord 1 t ω), -Real.sin (multiWienerCoord 1 t ω)]]
    let Φ : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ Real.exp (x 0 ^ 2 + x 0 * x 1 + x 1 ^ 2)
    IsBoundedMultiItoProcess (fun t ω ↦ Φ (X t ω)) (fun ω ↦ Φ (X₀ ω))
      (fun t ω ↦ ⟪gradient Φ (X t ω), a t ω⟫_ℝ +
        (1 / 2 : ℝ) * ∑ k : Fin 2, fderiv ℝ (fderiv ℝ Φ) (X t ω) (b k t ω) (b k t ω))
      (fun k t ω ↦ ⟪gradient Φ (X t ω), b k t ω⟫_ℝ) ∧
    (∀ ω, Φ (X₀ ω) = Real.exp 3) ∧
    ∀ t ω, 1 ≤ (1 / 2 : ℝ) * ∑ k : Fin 2, fderiv ℝ (fderiv ℝ Φ) (X t ω) (b k t ω) (b k t ω) := by
  have hnt : Nontrivial (MultiWienerSpace (Fin 2)) :=
    ⟨fun _ _ ↦ ContinuousMap.const unitInterval 0,
      fun _ _ ↦ ContinuousMap.const unitInterval 1, fun h ↦ by
        have h01 := congrArg (fun ω : MultiWienerSpace (Fin 2) ↦ ω 0 0 0) h; norm_num at h01⟩
  refine ⟨hnt, ?_⟩
  intro X X₀ a b Φ
  have hgood : IsBoundedMultiItoProcess (fun t ω ↦ Φ (X t ω)) (fun ω ↦ Φ (X₀ ω))
      (fun t ω ↦ ⟪gradient Φ (X t ω), a t ω⟫_ℝ +
        (1 / 2 : ℝ) * ∑ k : Fin 2, fderiv ℝ (fderiv ℝ Φ) (X t ω) (b k t ω) (b k t ω))
      (fun k t ω ↦ ⟪gradient Φ (X t ω), b k t ω⟫_ℝ) := by
    have hcos0 := isBoundedMultiItoProcess_cos_multiWienerCoord (κ := Fin 2) 0
    have hsin0 := isBoundedMultiItoProcess_sin_multiWienerCoord (κ := Fin 2) 0
    have hcos1 := isBoundedMultiItoProcess_cos_multiWienerCoord (κ := Fin 2) 1
    have hsin1 := isBoundedMultiItoProcess_sin_multiWienerCoord (κ := Fin 2) 1
    have hX_coord (i : Fin 2) : IsBoundedMultiItoProcess
        (fun t ω ↦ X t ω i) (fun ω ↦ X₀ ω i) (fun t ω ↦ a t ω i) (fun k t ω ↦ b k t ω i) := by
      fin_cases i
      · refine isBoundedMultiItoProcess_congr_drift_diff
          (by simpa [X, X₀, PiLp.toLp_apply] using hcos0.add hsin1)
          (fun _ _ ↦ by simp [a]; ring) (fun k _ _ ↦ by fin_cases k <;> simp [b])
      · refine isBoundedMultiItoProcess_congr_drift_diff
          (by simpa [X, X₀, PiLp.toLp_apply] using hsin0.add hcos1)
          (fun _ _ ↦ by simp [a]; ring) (fun k _ _ ↦ by fin_cases k <;> simp [b])
    have hΦ_c2 : ContDiff ℝ 2 Φ := Real.contDiff_exp.comp <|
      (((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0).contDiff.pow 2).add
        ((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0).contDiff.mul
          (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1).contDiff)).add
        ((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1).contDiff.pow 2)
    exact IsBoundedMultiItoProcess.comp_contDiff_euclidean hX_coord hΦ_c2
  refine ⟨hgood, fun _ ↦ ?_, fun t ω ↦ ?_⟩
  · simp [Φ, X₀, one_pow]; norm_num
  · have h0 := exp_quad_second_fderiv_ge (X t ω) (b 0 t ω)
    have h1 := exp_quad_second_fderiv_ge (X t ω) (b 1 t ω)
    have hsc0 := Real.sin_sq_add_cos_sq (multiWienerCoord 0 t ω)
    have hsc1 := Real.cos_sq_add_sin_sq (multiWienerCoord 1 t ω)
    dsimp only [Φ, b] at h0 h1 ⊢
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, PiLp.toLp_apply, neg_sq] at h0 h1
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    linarith

/-- **Negative witness on `MultiWienerSpace (Fin 2)`**: omitting the second-order Hessian drift
term from `exists_isBoundedMultiItoProcess_exp_quad` violates `IsBoundedMultiItoProcess`. -/
theorem exists_not_isBoundedMultiItoProcess_omit_hessian :
    Nontrivial (MultiWienerSpace (Fin 2)) ∧
    let X : ℝ≥0 → MultiWienerSpace (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun t ω ↦
      WithLp.toLp 2
        ![Real.cos (multiWienerCoord 0 t ω) + Real.sin (multiWienerCoord 1 t ω),
          Real.sin (multiWienerCoord 0 t ω) + Real.cos (multiWienerCoord 1 t ω)]
    let X₀ : MultiWienerSpace (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun _ ↦ WithLp.toLp 2 ![1, 1]
    let a : ℝ≥0 → MultiWienerSpace (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun t ω ↦
      WithLp.toLp 2
        ![-(1 / 2 : ℝ) * (Real.cos (multiWienerCoord 0 t ω) + Real.sin (multiWienerCoord 1 t ω)),
          -(1 / 2 : ℝ) * (Real.sin (multiWienerCoord 0 t ω) + Real.cos (multiWienerCoord 1 t ω))]
    let b : Fin 2 → ℝ≥0 → MultiWienerSpace (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
      ![fun t ω ↦
          WithLp.toLp 2 ![-Real.sin (multiWienerCoord 0 t ω), Real.cos (multiWienerCoord 0 t ω)],
        fun t ω ↦
          WithLp.toLp 2 ![Real.cos (multiWienerCoord 1 t ω), -Real.sin (multiWienerCoord 1 t ω)]]
    let Φ : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ Real.exp (x 0 ^ 2 + x 0 * x 1 + x 1 ^ 2)
    ¬ IsBoundedMultiItoProcess (fun t ω ↦ Φ (X t ω)) (fun ω ↦ Φ (X₀ ω))
      (fun t ω ↦ ⟪gradient Φ (X t ω), a t ω⟫_ℝ)
      (fun k t ω ↦ ⟪gradient Φ (X t ω), b k t ω⟫_ℝ) := by
  obtain ⟨hnt, hgood, -, hge⟩ := exists_isBoundedMultiItoProcess_exp_quad
  refine ⟨hnt, ?_⟩
  intro X X₀ a b Φ hbad
  let hhess (s : ℝ≥0) (ω : MultiWienerSpace (Fin 2)) : ℝ :=
    (1 / 2 : ℝ) * ∑ k : Fin 2, fderiv ℝ (fderiv ℝ Φ) (X s ω) (b k s ω) (b k s ω)
  have ha_good := ae_integrableOn_and_continuous_integral_Ioc
    (brownianIntegrable_of_local_bound hgood.isStronglyPredictable_drift hgood.local_bound_drift)
  have ha_bad := ae_integrableOn_and_continuous_integral_Ioc
    (brownianIntegrable_of_local_bound hbad.isStronglyPredictable_drift hbad.local_bound_drift)
  have hae : ∀ᵐ ω ∂(multiWienerMeasure (Fin 2)), (1 : ℝ) ≤ 0 := by
    filter_upwards [hgood.ae_eq 1, hbad.ae_eq 1, ha_good, ha_bad] with ω hg hb hgi hbi
    have hrew : (fun s ↦ (⟪gradient Φ (X s ω), a s ω⟫_ℝ + hhess s ω) -
        ⟪gradient Φ (X s ω), a s ω⟫_ℝ) = fun s ↦ hhess s ω := funext fun _ ↦ by ring
    have hhess_int : IntegrableOn (fun s ↦ hhess s ω) (Set.Ioc (0 : ℝ≥0) 1) nnvolume := by
      rw [← hrew]; exact (hgi.1 1).sub (hbi.1 1)
    have hsub : ∫ s in Set.Ioc (0 : ℝ≥0) 1, hhess s ω ∂nnvolume = 0 := by
      have hint : (∫ s in Set.Ioc (0 : ℝ≥0) 1, hhess s ω ∂nnvolume) =
          (∫ s in Set.Ioc (0 : ℝ≥0) 1, ⟪gradient Φ (X s ω), a s ω⟫_ℝ + hhess s ω ∂nnvolume) -
          (∫ s in Set.Ioc (0 : ℝ≥0) 1, ⟪gradient Φ (X s ω), a s ω⟫_ℝ ∂nnvolume) := by
        rw [← hrew]; exact integral_sub (hgi.1 1) (hbi.1 1)
      dsimp only [X, X₀, a, b, Φ, hhess] at hg hb hint
      linarith
    have hmono : ∫ _s in Set.Ioc (0 : ℝ≥0) 1, (1 : ℝ) ∂nnvolume ≤
        ∫ s in Set.Ioc (0 : ℝ≥0) 1, hhess s ω ∂nnvolume :=
      setIntegral_mono_on (integrableOn_const (by simp [nnvolume_Ioc]))
        hhess_int measurableSet_Ioc fun s _ ↦ hge s ω
    rw [setIntegral_const, smul_eq_mul, Measure.real, nnvolume_Ioc, tsub_zero,
      ENNReal.coe_toReal, NNReal.coe_one, mul_one, hsub] at hmono
    exact hmono
  obtain ⟨_, h10⟩ := hae.exists
  linarith

end Witnesses

end ProbabilityTheory

end
