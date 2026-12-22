module

public import PaperLib.Analysis.Fourier.QuantumHarmonic.Plancherel
public import Mathlib.MeasureTheory.Function.LpSpace.Basic

import PaperLib.Analysis.GammaRadonifying.SchattenDuality
import Mathlib.Analysis.Complex.Hadamard
import Mathlib.Analysis.Normed.Operator.Extend
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Function.SimpleFuncDenseLp
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Extend
import TauCeti.Analysis.OperatorIdeal.ApproximationNumber.Schmidt
import TauCeti.MeasureTheory.Function.Lp.Duality

/-!
# Reverse Operator Hausdorff--Young Inequality

For a strongly continuous, topologically irreducible, square-integrable unitary projective
representation $U : G \to \mathcal{U}(H)$ of a locally compact Hausdorff abelian group $G$ with
regular Haar measure $\mu$ on an arbitrary complex Hilbert space $H$ and Heisenberg multiplier $m$,
let $\nu_U = (\Phi_\sigma)_*(d_U\mu)$ be the canonical Plancherel--Weyl dual Haar measure on
$\widehat{G}$. For H"older conjugate exponents $1 < p \le 2$ and $2 \le q < \infty$
($1/p + 1/q = 1$), Hadamard three-lines complex interpolation between the
$L^1(\widehat{G}, \nu_U) \to \mathcal{B}(H)$ contraction and the unitary operator Plancherel
isomorphism $S_2(H) \xrightarrow{\sim} L^2(\widehat{G}, \nu_U)$ yields the reverse operator
Hausdorff--Young contraction
$$
  \|\mathcal{F}_U^{-1}(f)\|_{S_q(H)} \le \|f\|_{L^p(\widehat{G}, \nu_U)},
$$
extending the inverse Plancherel transform from
$L^p(\widehat{G}, \nu_U) \cap L^2(\widehat{G}, \nu_U)$.

## Main declarations

* `QuantumHarmonic.two_le_of_le_two_holderConjugate`,
  `QuantumHarmonic.one_le_of_le_two_holderConjugate`, `QuantumHarmonic.fact_one_le_ofReal`:
  H"older conjugate exponent bounds for $1 < p \le 2$.
* `QuantumHarmonic.norm_quantumFourier_simple_rankOne_pairing_le`: Hadamard three-lines
  interpolation bound for quantum Fourier pairings of normalized $L^p$ simple functions and
  normalized orthonormal rank-one decompositions.
* `QuantumHarmonic.invQuantumFourierLp`, `QuantumHarmonic.norm_invQuantumFourierLp_le`,
  `QuantumHarmonic.invQuantumFourierLp_apply_norm_le`,
  `QuantumHarmonic.invQuantumFourierLp_eq_plancherel_symm`: the reverse operator Hausdorff--Young
  contraction $L^p(\widehat{G}, \nu_U) \toL[\mathbb{C}] S_q(H)$ and its compatibility with the
  inverse Plancherel isomorphism on $L^p(\widehat{G}, \nu_U) \cap L^2(\widehat{G}, \nu_U)$.

## References

* Anaté K. Lakmon, Yaogan Mensah, *On quantum Sobolev spaces consisting of Hilbert-Schmidt
  operators*, arXiv:2509.16575 (2025) (source licensed under CC BY 4.0).
-/

public section
noncomputable section

open MeasureTheory Complex
open TauCeti (IsSchatten SchattenEnd SchattenSpace)
open scoped ENNReal NNReal InnerProductSpace QuantumHarmonic Topology

namespace QuantumHarmonic

/-! ### Conjugate Exponent Bounds -/

section Exponents

/-- If $1 < p \le 2$ and $q$ is the H"older conjugate of $p$, then $2 \le q$. -/
theorem two_le_of_le_two_holderConjugate {p q : ℝ} (hp1 : 1 < p) (hp2 : p ≤ 2)
    (hpq : p.HolderConjugate q) : 2 ≤ q := by
  have h22 : (2 : ℝ).HolderConjugate 2 := ⟨by norm_num, by norm_num, by norm_num⟩
  have hinv : 1 / 2 ≤ 1 / p := one_div_le_one_div_of_le (zero_lt_one.trans hp1) hp2
  have h1 := hpq.inv_add_inv_eq_one
  have h2 := h22.inv_add_inv_eq_one
  simp only [one_div] at hinv
  have hq_inv : q⁻¹ ≤ (2 : ℝ)⁻¹ := by linarith
  simp only [← one_div] at hq_inv
  exact (one_div_le_one_div hpq.symm.pos zero_lt_two).mp hq_inv

/-- If $1 < p \le 2$ and $q$ is the H"older conjugate of $p$, then $1 \le q$. -/
theorem one_le_of_le_two_holderConjugate {p q : ℝ} (hp1 : 1 < p) (hp2 : p ≤ 2)
    (hpq : p.HolderConjugate q) : 1 ≤ q :=
  one_le_two.trans (two_le_of_le_two_holderConjugate hp1 hp2 hpq)

/-- If $1 \le p$ in $\mathbb{R}$, then $1 \le \mathrm{ENNReal.ofReal}(p)$ as a `Fact`. -/
lemma fact_one_le_ofReal {p : ℝ} (hp : 1 ≤ p) : Fact (1 ≤ ENNReal.ofReal p) :=
  ⟨by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hp⟩

end Exponents

/-! ### Hadamard Three-Lines Interpolation Kernel -/

section ComplexInterpolation

variable {G H : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
  [T2Space G] [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G]
  {μ : Measure G} [μ.IsHaarMeasure] [μ.Regular]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H]
  {U : G → H →L[ℂ] H} {m : G → G → Circle}

private lemma integrable_finset_sum {α ι E : Type*} [MeasurableSpace α] {ν : Measure α}
    [NormedAddCommGroup E] (s : Finset ι) {f : ι → α → E}
    (hf : ∀ j ∈ s, Integrable (f j) ν) :
    Integrable (fun ξ ↦ ∑ j ∈ s, f j ξ) ν := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    have heq : (fun ξ ↦ ∑ j ∈ insert a t, f j ξ) = fun ξ ↦ f a ξ + ∑ j ∈ t, f j ξ := by
      ext ξ; simp [Finset.sum_insert ha]
    rw [heq]
    exact (hf a (Finset.mem_insert_self a t)).add (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma integral_finset_sum_fun {α ι E : Type*} [MeasurableSpace α] {ν : Measure α}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (s : Finset ι) {f : ι → α → E}
    (hf : ∀ j ∈ s, Integrable (f j) ν) :
    ∫ ξ, (∑ j ∈ s, f j ξ) ∂ν = ∑ j ∈ s, ∫ ξ, f j ξ ∂ν := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    have heq : (fun ξ ↦ ∑ j ∈ insert a t, f j ξ) = fun ξ ↦ f a ξ + ∑ j ∈ t, f j ξ := by
      ext ξ; simp [Finset.sum_insert ha]
    rw [heq, integral_add (hf a (Finset.mem_insert_self a t))
      (integrable_finset_sum t fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)),
      Finset.sum_insert ha, ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)]

private lemma memLp_two_finset_sum {α ι : Type*} [MeasurableSpace α] {ν : Measure α}
    (s : Finset ι) {f : ι → α → ℂ} (hf : ∀ j ∈ s, MemLp (f j) 2 ν) :
    MemLp (fun ξ ↦ ∑ j ∈ s, f j ξ) 2 ν := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    have heq : (fun ξ ↦ ∑ j ∈ insert a t, f j ξ) = fun ξ ↦ f a ξ + ∑ j ∈ t, f j ξ := by
      ext ξ; simp [Finset.sum_insert ha]
    rw [heq]
    exact (hf a (Finset.mem_insert_self a t)).add (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma integrable_star {α : Type*} [MeasurableSpace α] {ν : Measure α}
    {f : α → ℂ} (hf : Integrable f ν) :
    Integrable (fun ξ ↦ star (f ξ)) ν :=
  (starL' ℝ : ℂ ≃L[ℝ] ℂ).toContinuousLinearMap.integrable_comp hf

omit [Nontrivial H] in
private lemma norm_sq_sum_orthonormal_rankOne {κ : Type*} (sK : Finset κ) (d : κ → ℂ)
    {φ ψ : κ → H} (hφ : Orthonormal ℂ φ) (hψ : Orthonormal ℂ ψ) :
    ‖∑ k ∈ sK, d k • SchattenSpace.rankOne (𝕜 := ℂ) 2 one_le_two (ψ k) (φ k)‖ ^ 2 =
      ∑ k ∈ sK, ‖d k‖ ^ 2 := by
  classical
  let B : SchattenEnd ℂ H 2 one_le_two :=
    ∑ k ∈ sK, d k • SchattenSpace.rankOne (𝕜 := ℂ) 2 one_le_two (ψ k) (φ k)
  have hB_clm : B.toContinuousLinearMap =
      ∑ k ∈ sK, d k • InnerProductSpace.rankOne ℂ (φ k) (ψ k) := by
    induction sK using Finset.induction_on with
    | empty => simp [B]
    | insert a t ha ih =>
      simp only [B, Finset.sum_insert ha,
        TauCeti.OperatorGauge.Carrier.toContinuousLinearMap_add,
        TauCeti.OperatorGauge.Carrier.toContinuousLinearMap_smul,
        SchattenSpace.toContinuousLinearMap_rankOne, ← InnerProductSpace.rankOne_def] at ih ⊢
      rw [ih]
  have hadj_comp :
      (ContinuousLinearMap.adjoint B.toContinuousLinearMap).comp B.toContinuousLinearMap =
        ∑ k ∈ sK, ((‖d k‖ ^ 2 : ℝ) : ℂ) • InnerProductSpace.rankOne ℂ (ψ k) (ψ k) := by
    rw [hB_clm, map_sum]
    ext x
    simp only [ContinuousLinearMap.comp_apply, FunLike.coe_sum, Finset.sum_apply,
      smul_apply, map_sum, map_smulₛₗ, starRingEnd_apply,
      InnerProductSpace.adjoint_rankOne, InnerProductSpace.rankOne_apply]
    refine Finset.sum_congr rfl fun k₁ hk₁ ↦ ?_
    rw [Finset.sum_eq_single k₁]
    · rw [inner_self_eq_norm_sq_to_K, hφ.1 k₁]
      simp only [one_pow, map_one, one_smul, RingHom.id_apply, smul_smul]
      congr 1
      calc d k₁ * (⟪ψ k₁, x⟫_ℂ * star (d k₁))
          = ⟪ψ k₁, x⟫_ℂ * (d k₁ * star (d k₁)) := by ring
        _ = ⟪ψ k₁, x⟫_ℂ * ↑(‖d k₁‖ ^ 2) := by
            rw [RCLike.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
        _ = ↑(‖d k₁‖ ^ 2) * ⟪ψ k₁, x⟫_ℂ := mul_comm _ _
    · intro k₂ hk₂ hne
      rw [hφ.2 hne, zero_smul, smul_zero]
    · intro hnot; exact (hnot hk₁).elim
  rw [SchattenEnd.norm_two_sq_eq_re_operatorTrace, hadj_comp,
    ContinuousLinearMap.operatorTrace_finset_sum]
  · rw [map_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [ContinuousLinearMap.operatorTrace_smul, ContinuousLinearMap.operatorTrace_rankOne,
      inner_self_eq_norm_sq_to_K, hψ.1 k]
    simp
    norm_cast
  · intro k _
    exact ContinuousLinearMap.hasSummableDiagonalTrace_of_mem_traceClass
      (Submodule.smul_mem _ _ (ContinuousLinearMap.rankOne_mem_traceClass (ψ k) (ψ k))) _

omit [T2Space G] in
/-- **Hadamard Three-Lines Interpolation Bound for Quantum Fourier Pairings**: for $1 < p < 2$
with H"older conjugate $q$ ($1/p + 1/q = 1$), any normalized simple function
$f = \sum_{j \in s_I} c_j \mathbf{1}_{E_j}$ with $\sum_{j \in s_I} \|c_j\|^p \nu_U(E_j) = 1$
and any normalized finite-rank SVD pairing with orthonormal families $\{\phi_k\}, \{\psi_k\}$
and singular weights $\sigma_k > 0$ ($\sum_{k \in s_K} \sigma_k^p = 1$) satisfy
$$
  \left\|\sum_{j \in s_I} \sum_{k \in s_K} c_j \sigma_k
    \int_{E_j} \langle U_\xi \psi_k, \phi_k \rangle\,d\nu_U(\xi)\right\| \le 1.
$$ -/
theorem norm_quantumFourier_simple_rankOne_pairing_le {hU : IsContUnitaryProjectiveRep U m}
    (hm : hU.IsHeisenbergMultiplier) (hirr : IsTopIrreducible U)
    (hsq : IsSquareIntegrableProjRep U μ) {p q : ℝ} (hp1 : 1 < p) (hp2 : p < 2)
    (hpq : p.HolderConjugate q) {ι κ : Type*} (sI : Finset ι) (sK : Finset κ)
    {c : ι → ℂ} (hc_ne : ∀ j ∈ sI, c j ≠ 0)
    {E : ι → Set (PontryaginDual G)}
    (hE_meas : ∀ j ∈ sI, MeasurableSet (E j))
    (hE_fin : ∀ j ∈ sI, hm.plancherelMeasure hirr hsq (E j) ≠ ∞)
    (hE_disj : Set.PairwiseDisjoint (sI : Set ι) E)
    (hc_norm : ∑ j ∈ sI, ‖c j‖ ^ p * (hm.plancherelMeasure hirr hsq (E j)).toReal = 1)
    {σ : κ → ℝ} (hσ_pos : ∀ k ∈ sK, 0 < σ k) {φ ψ : κ → H}
    (hφ : Orthonormal ℂ φ) (hψ : Orthonormal ℂ ψ)
    (hσ_norm : ∑ k ∈ sK, σ k ^ p = 1) :
    ‖∑ j ∈ sI, ∑ k ∈ sK,
      c j * (σ k : ℂ) *
        ∫ ξ in E j, ⟪hm.dualOp ξ (ψ k), φ k⟫_ℂ ∂(hm.plancherelMeasure hirr hsq)‖ ≤ 1 := by
  classical
  let ν := hm.plancherelMeasure hirr hsq
  have hp0 : 0 < p := zero_lt_one.trans hp1
  have hq2 : 2 < q := by
    have h22 : (2 : ℝ).HolderConjugate 2 := ⟨by norm_num, by norm_num, by norm_num⟩
    have hinv : 1 / 2 < 1 / p := one_div_lt_one_div_of_lt hp0 hp2
    have h1 := hpq.inv_add_inv_eq_one
    have h2 := h22.inv_add_inv_eq_one
    simp only [one_div] at hinv
    have hq_inv : q⁻¹ < (2 : ℝ)⁻¹ := by linarith
    simp only [← one_div] at hq_inv
    exact (one_div_lt_one_div hpq.symm.pos zero_lt_two).mp hq_inv
  let θ : ℝ := 2 / q
  have hθ0 : 0 < θ := div_pos (by norm_num) hpq.symm.pos
  have hθ1 : θ < 1 := (div_lt_one hpq.symm.pos).mpr hq2
  have hθ_exp : p * (1 - θ / 2) = 1 := by
    have hdiv : θ / 2 = q⁻¹ := by dsimp only [θ]; ring
    rw [hdiv, show 1 - q⁻¹ = p⁻¹ by linarith [hpq.inv_add_inv_eq_one],
      mul_inv_cancel₀ hp0.ne']
  let r : ι → ℝ := fun j ↦ ‖c j‖
  let u : ι → ℂ := fun j ↦ c j / (r j : ℂ)
  have hr_pos : ∀ j ∈ sI, 0 < r j := fun j hj ↦ norm_pos_iff.mpr (hc_ne j hj)
  have hu_norm : ∀ j ∈ sI, ‖u j‖ = 1 := fun j hj ↦ by
    dsimp only [u, r]
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_norm,
      div_self (norm_ne_zero_iff.mpr (hc_ne j hj))]
  let Ijk : ι → κ → ℂ := fun j k ↦ ∫ ξ in E j, ⟪hm.dualOp ξ (ψ k), φ k⟫_ℂ ∂ν
  have hIjk_bound : ∀ j ∈ sI, ∀ k ∈ sK, ‖Ijk j k‖ ≤ (ν (E j)).toReal := fun j hj k hk ↦ by
    calc ‖Ijk j k‖ ≤ ∫ ξ in E j, ‖⟪hm.dualOp ξ (ψ k), φ k⟫_ℂ‖ ∂ν := norm_integral_le_integral_norm _
      _ ≤ ∫ _ in E j, (1 : ℝ) ∂ν := by
          refine setIntegral_mono_on
            (Measure.integrableOn_of_bounded (hE_fin j hj)
              (Continuous.inner (𝕜 := ℂ) (hm.continuous_dualOp_apply (ψ k))
                continuous_const).aestronglyMeasurable
              (Filter.Eventually.of_forall fun ξ ↦ by
                calc ‖⟪hm.dualOp ξ (ψ k), φ k⟫_ℂ‖ ≤ ‖hm.dualOp ξ (ψ k)‖ * ‖φ k‖ :=
                      norm_inner_le_norm _ _
                  _ = 1 * 1 := by rw [hm.norm_dualOp_apply, hψ.1 k, hφ.1 k]
                  _ = 1 := mul_one 1)).norm
            (integrableOn_const (hs := hE_fin j hj)) (hE_meas j hj) fun ξ _ ↦ ?_
          calc ‖⟪hm.dualOp ξ (ψ k), φ k⟫_ℂ‖ ≤ ‖hm.dualOp ξ (ψ k)‖ * ‖φ k‖ := norm_inner_le_norm _ _
            _ = 1 * 1 := by rw [hm.norm_dualOp_apply, hψ.1 k, hφ.1 k]
            _ = 1 := mul_one 1
      _ = (ν (E j)).toReal := by simp [Measure.real]
  let Φ : ℂ → ℂ := fun z ↦
    ∑ j ∈ sI, ∑ k ∈ sK,
      ((r j : ℂ) ^ ((p : ℂ) * (1 - z / 2))) * u j *
        ((σ k : ℂ) ^ ((p : ℂ) * (1 - z / 2))) * Ijk j k
  have hdiff : Differentiable ℂ Φ := by
    refine Differentiable.fun_sum fun j hj ↦ Differentiable.fun_sum fun k hk ↦ ?_
    have hexp : Differentiable ℂ (fun z : ℂ ↦ (p : ℂ) * (1 - z / 2)) :=
      (differentiable_const _).mul ((differentiable_const _).sub (differentiable_id.div_const 2))
    have h1 : Differentiable ℂ (fun z : ℂ ↦ (r j : ℂ) ^ ((p : ℂ) * (1 - z / 2))) :=
      hexp.const_cpow (Or.inl (Complex.ofReal_ne_zero.mpr (hr_pos j hj).ne'))
    have h2 : Differentiable ℂ (fun z : ℂ ↦ (σ k : ℂ) ^ ((p : ℂ) * (1 - z / 2))) :=
      hexp.const_cpow (Or.inl (Complex.ofReal_ne_zero.mpr (hσ_pos k hk).ne'))
    exact ((h1.mul (differentiable_const _)).mul h2).mul (differentiable_const _)
  have hre_exp (z : ℂ) : ((p : ℂ) * (1 - z / 2)).re = p * (1 - z.re / 2) := by
    simp [Complex.mul_re, Complex.sub_re, Complex.div_ofNat_re]
  have hB : BddAbove ((norm ∘ Φ) '' Complex.HadamardThreeLines.verticalClosedStrip 0 1) := by
    let M : ℝ := ∑ j ∈ sI, ∑ k ∈ sK, max 1 (r j ^ p) * max 1 (σ k ^ p) * (ν (E j)).toReal
    refine ⟨M, ?_⟩
    rintro _ ⟨z, hz, rfl⟩
    simp only [Function.comp_apply, Φ]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j hj ↦ ?_)
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k hk ↦ ?_)
    have hexp_le : p * (1 - z.re / 2) ≤ p := by nlinarith [hz.1]
    have hexp_nn : 0 ≤ p * (1 - z.re / 2) := by nlinarith [hz.2]
    have hr_le : r j ^ (p * (1 - z.re / 2)) ≤ max 1 (r j ^ p) := by
      rcases le_total 1 (r j) with hr1 | hr1
      · exact (Real.rpow_le_rpow_of_exponent_le hr1 hexp_le).trans (le_max_right _ _)
      · exact (Real.rpow_le_one (hr_pos j hj).le hr1 hexp_nn).trans (le_max_left _ _)
    have hσ_le : σ k ^ (p * (1 - z.re / 2)) ≤ max 1 (σ k ^ p) := by
      rcases le_total 1 (σ k) with hσ1 | hσ1
      · exact (Real.rpow_le_rpow_of_exponent_le hσ1 hexp_le).trans (le_max_right _ _)
      · exact (Real.rpow_le_one (hσ_pos k hk).le hσ1 hexp_nn).trans (le_max_left _ _)
    simp only [norm_mul]
    rw [Complex.norm_cpow_eq_rpow_re_of_pos (hr_pos j hj),
      Complex.norm_cpow_eq_rpow_re_of_pos (hσ_pos k hk), hre_exp, hu_norm j hj, mul_one]
    exact mul_le_mul (mul_le_mul hr_le hσ_le (Real.rpow_nonneg (hσ_pos k hk).le _)
      (le_trans zero_le_one (le_max_left _ _)))
      (hIjk_bound j hj k hk) (norm_nonneg _)
      (mul_nonneg (le_trans zero_le_one (le_max_left _ _)) (le_trans zero_le_one (le_max_left _ _)))
  have hfz_int (z : ℂ) :
      Integrable (fun ξ ↦
        ∑ j ∈ sI, (E j).indicator (fun _ ↦ ((r j : ℂ) ^ ((p : ℂ) * (1 - z / 2))) * u j) ξ) ν :=
    integrable_finset_sum sI fun j hj ↦
      (integrableOn_const (hs := hE_fin j hj)).integrable_indicator (hE_meas j hj)
  have ha : ∀ z ∈ Complex.re ⁻¹' {0}, ‖Φ z‖ ≤ 1 := by
    intro z hz
    simp only [Set.mem_preimage, Set.mem_singleton_iff] at hz
    have hre0 : ((p : ℂ) * (1 - z / 2)).re = p := by rw [hre_exp, hz]; ring
    let fz : PontryaginDual G → ℂ := fun ξ ↦
      ∑ j ∈ sI, (E j).indicator (fun _ ↦ ((r j : ℂ) ^ ((p : ℂ) * (1 - z / 2))) * u j) ξ
    let Tz : H →L[ℂ] H :=
      invQuantumFourier hm hirr hsq (fun ξ ↦ star (fz ξ)) (integrable_star (hfz_int z))
    let Bz : H →L[ℂ] H :=
      ∑ k ∈ sK, ((σ k : ℂ) ^ ((p : ℂ) * (1 - z / 2))) •
        InnerProductSpace.rankOne ℂ (φ k) (ψ k)
    have hadj_Bz : ContinuousLinearMap.adjoint Bz =
        ∑ k ∈ sK, (star ((σ k : ℂ) ^ ((p : ℂ) * (1 - z / 2)))) •
          InnerProductSpace.rankOne ℂ (ψ k) (φ k) := by
      dsimp only [Bz]
      rw [map_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [map_smulₛₗ, starRingEnd_apply, InnerProductSpace.adjoint_rankOne]
    have hΦ_eq : Φ z = star (Tz.comp (ContinuousLinearMap.adjoint Bz)).operatorTrace := by
      rw [hadj_Bz]
      have hcomp_sum :
          Tz.comp (∑ k ∈ sK, (star ((σ k : ℂ) ^ ((p : ℂ) * (1 - z / 2)))) •
              InnerProductSpace.rankOne ℂ (ψ k) (φ k)) =
          ∑ k ∈ sK, (star ((σ k : ℂ) ^ ((p : ℂ) * (1 - z / 2)))) •
            InnerProductSpace.rankOne ℂ (Tz (ψ k)) (φ k) := by
        ext x
        simp only [ContinuousLinearMap.comp_apply, FunLike.coe_sum, Finset.sum_apply,
          smul_apply, InnerProductSpace.rankOne_apply, map_sum, ContinuousLinearMap.map_smul]
      rw [hcomp_sum, ContinuousLinearMap.operatorTrace_finset_sum]
      · dsimp only [Φ]
        rw [star_sum, Finset.sum_comm]
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        rw [ContinuousLinearMap.operatorTrace_smul, ContinuousLinearMap.operatorTrace_rankOne,
          star_mul', star_star, RCLike.star_def,
          inner_conj_symm (𝕜 := ℂ) (Tz (ψ k)) (φ k)]
        dsimp only [Tz]
        rw [invQuantumFourier_apply]
        have hboch : ⟪∫ ξ, star (fz ξ) • hm.dualOp ξ (ψ k) ∂ν, φ k⟫_ℂ =
            ∫ ξ, ⟪star (fz ξ) • hm.dualOp ξ (ψ k), φ k⟫_ℂ ∂ν := by
          rw [← inner_conj_symm (𝕜 := ℂ) (∫ ξ, star (fz ξ) • hm.dualOp ξ (ψ k) ∂ν) (φ k)]
          change (starRingEnd ℂ) ((innerSL ℂ (φ k))
            (∫ ξ, star (fz ξ) • hm.dualOp ξ (ψ k) ∂ν)) = _
          rw [← (innerSL ℂ (φ k)).integral_comp_comm
            (integrable_smul_dualOp_apply hm hirr hsq (integrable_star (hfz_int z)) (ψ k)),
            ← integral_conj]
          refine integral_congr_ae (Filter.Eventually.of_forall fun ξ ↦ ?_)
          change (starRingEnd ℂ) ⟪φ k, star (fz ξ) • hm.dualOp ξ (ψ k)⟫_ℂ = _
          rw [inner_conj_symm (𝕜 := ℂ)]
        dsimp only [ν] at hboch
        rw [hboch]
        simp_rw [inner_smul_left, RCLike.star_def, starRingEnd_self_apply]
        have hsum_int : ∫ ξ, fz ξ * ⟪hm.dualOp ξ (ψ k), φ k⟫_ℂ ∂ν =
            ∑ j ∈ sI, ((r j : ℂ) ^ ((p : ℂ) * (1 - z / 2))) * u j * Ijk j k := by
          have hpt : ∀ ξ, fz ξ * ⟪hm.dualOp ξ (ψ k), φ k⟫_ℂ =
              ∑ j ∈ sI, (E j).indicator (fun ξ' ↦
                ((r j : ℂ) ^ ((p : ℂ) * (1 - z / 2))) * u j *
                  ⟪hm.dualOp ξ' (ψ k), φ k⟫_ℂ) ξ := fun ξ ↦ by
            dsimp only [fz]
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            by_cases hξ : ξ ∈ E j <;> simp [hξ, mul_assoc]
          simp_rw [hpt]
          rw [integral_finset_sum_fun sI fun j hj ↦ ?_]
          · refine Finset.sum_congr rfl fun j hj ↦ ?_
            rw [integral_indicator (hE_meas j hj), integral_const_mul]
          · exact (Measure.integrableOn_of_bounded (hE_fin j hj)
              ((Continuous.inner (𝕜 := ℂ) (hm.continuous_dualOp_apply (ψ k))
                continuous_const).const_mul _).aestronglyMeasurable
              (Filter.Eventually.of_forall fun ξ ↦ by
                calc ‖((r j : ℂ) ^ ((p : ℂ) * (1 - z / 2))) * u j * ⟪hm.dualOp ξ (ψ k), φ k⟫_ℂ‖
                    ≤ ‖((r j : ℂ) ^ ((p : ℂ) * (1 - z / 2))) * u j‖ * 1 := by
                      rw [norm_mul]
                      refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
                      calc ‖⟪hm.dualOp ξ (ψ k), φ k⟫_ℂ‖ ≤ ‖hm.dualOp ξ (ψ k)‖ * ‖φ k‖ :=
                            norm_inner_le_norm _ _
                        _ = 1 := by rw [hm.norm_dualOp_apply, hψ.1 k, hφ.1 k, mul_one]
                  _ = ‖((r j : ℂ) ^ ((p : ℂ) * (1 - z / 2))) * u j‖ := mul_one _)
              ).integrable_indicator (hE_meas j hj)
        rw [hsum_int, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        ring
      · intro k _
        exact ContinuousLinearMap.hasSummableDiagonalTrace_of_mem_traceClass
          (Submodule.smul_mem _ _ (ContinuousLinearMap.rankOne_mem_traceClass _ _)) _
    have hadjBz_fin :
        Module.Finite ℂ (LinearMap.range (ContinuousLinearMap.adjoint Bz : H →ₗ[ℂ] H)) := by
      have : FiniteDimensional ℂ (Submodule.span ℂ (Set.range fun k : sK ↦ ψ k.val)) :=
        FiniteDimensional.span_of_finite ℂ (Set.finite_range _)
      refine Submodule.finiteDimensional_of_le
        (S₂ := Submodule.span ℂ (Set.range fun k : sK ↦ ψ k.val)) ?_
      rintro _ ⟨x, rfl⟩
      simp only [hadj_Bz, ContinuousLinearMap.coe_coe, FunLike.coe_sum, Finset.sum_apply,
        smul_apply, InnerProductSpace.rankOne_apply]
      refine Submodule.sum_mem _ fun k hk ↦ ?_
      exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _
        (Submodule.subset_span ⟨⟨k, hk⟩, rfl⟩))
    have htr_bound := TauCeti.norm_operatorTrace_adjoint_comp_le_opNorm_mul
      (ContinuousLinearMap.adjoint Tz)
      (TauCeti.mem_schatten_of_finiteRank 1 le_rfl hadjBz_fin)
    rw [ContinuousLinearMap.adjoint_adjoint Tz,
      LinearIsometryEquiv.norm_map ContinuousLinearMap.adjoint,
      TauCeti.gauge_schatten_adjoint] at htr_bound
    have hTz_norm : ‖Tz‖ ≤ 1 := by
      calc ‖Tz‖ ≤ ∫ ξ, ‖star (fz ξ)‖ ∂ν := norm_invQuantumFourier_le hm hirr hsq _ _
        _ ≤ ∑ j ∈ sI, r j ^ p * (ν (E j)).toReal := by
            have hpt : ∀ ξ, ‖star (fz ξ)‖ ≤
                ∑ j ∈ sI, (E j).indicator (fun _ ↦ r j ^ p) ξ := fun ξ ↦ by
              rw [norm_star]
              dsimp only [fz]
              refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j hj ↦ ?_)
              by_cases hξ : ξ ∈ E j
              · simp [hξ, Complex.norm_cpow_eq_rpow_re_of_pos (hr_pos j hj),
                  hre0, hu_norm j hj]
              · simp [hξ]
            calc ∫ ξ, ‖star (fz ξ)‖ ∂ν
                ≤ ∫ ξ, ∑ j ∈ sI, (E j).indicator (fun _ ↦ r j ^ p) ξ ∂ν := by
                  refine integral_mono (integrable_star (hfz_int z)).norm ?_ hpt
                  refine integrable_finset_sum sI fun j hj ↦ ?_
                  exact (integrableOn_const (hs := hE_fin j hj)).integrable_indicator (hE_meas j hj)
              _ = ∑ j ∈ sI, r j ^ p * (ν (E j)).toReal := by
                  rw [integral_finset_sum_fun sI fun j hj ↦
                    (integrableOn_const (hs := hE_fin j hj)).integrable_indicator (hE_meas j hj)]
                  refine Finset.sum_congr rfl fun j hj ↦ ?_
                  rw [integral_indicator (hE_meas j hj), setIntegral_const, Measure.real,
                    smul_eq_mul, mul_comm]
        _ = 1 := hc_norm
    have hBz_norm : ((TauCeti.OperatorIdealFamily.schatten ℂ 1 le_rfl).gauge Bz).toReal ≤ 1 := by
      let Bz_s1 : SchattenEnd ℂ H 1 le_rfl :=
        ∑ k ∈ sK, ((σ k : ℂ) ^ ((p : ℂ) * (1 - z / 2))) •
          SchattenSpace.rankOne (𝕜 := ℂ) 1 le_rfl (ψ k) (φ k)
      have hBz_eq : Bz_s1.toContinuousLinearMap = Bz := by
        dsimp only [Bz_s1, Bz]
        clear hdiff hB Φ htr_bound hadjBz_fin hΦ_eq hadj_Bz Bz hσ_pos hσ_norm hφ hψ hIjk_bound
        induction sK using Finset.induction_on with
        | empty => simp
        | insert a t ha ih =>
          simp only [Finset.sum_insert ha,
            TauCeti.OperatorGauge.Carrier.toContinuousLinearMap_add,
            TauCeti.OperatorGauge.Carrier.toContinuousLinearMap_smul,
            SchattenSpace.toContinuousLinearMap_rankOne, ← InnerProductSpace.rankOne_def] at ih ⊢
          rw [ih]
      rw [← hBz_eq, ← SchattenSpace.norm_def]
      calc ‖Bz_s1‖ ≤ ∑ k ∈ sK, ‖((σ k : ℂ) ^ ((p : ℂ) * (1 - z / 2))) •
            SchattenSpace.rankOne (𝕜 := ℂ) 1 le_rfl (ψ k) (φ k)‖ := norm_sum_le _ _
        _ = ∑ k ∈ sK, σ k ^ p := by
            refine Finset.sum_congr rfl fun k hk ↦ ?_
            rw [norm_smul, Complex.norm_cpow_eq_rpow_re_of_pos (hσ_pos k hk),
              hre0, SchattenSpace.norm_rankOne, hψ.1 k, hφ.1 k, mul_one, mul_one]
        _ = 1 := hσ_norm
    rw [hΦ_eq, norm_star]
    exact htr_bound.trans ((mul_le_mul_of_nonneg_right hTz_norm ENNReal.toReal_nonneg).trans
      (by simpa using hBz_norm))
  have hb : ∀ z ∈ Complex.re ⁻¹' {1}, ‖Φ z‖ ≤ 1 := by
    intro z hz
    simp only [Set.mem_preimage, Set.mem_singleton_iff] at hz
    have hre1 : ((p : ℂ) * (1 - z / 2)).re = p / 2 := by rw [hre_exp, hz]; ring
    let fz : PontryaginDual G → ℂ := fun ξ ↦
      ∑ j ∈ sI, (E j).indicator (fun _ ↦ ((r j : ℂ) ^ ((p : ℂ) * (1 - z / 2))) * u j) ξ
    have hfz_mem2 : MemLp fz 2 ν :=
      memLp_two_finset_sum sI fun j hj ↦
        memLp_indicator_const 2 (hE_meas j hj).nullMeasurableSet _ (.inr (hE_fin j hj))
    have hfz_mem2_star : MemLp (fun ξ ↦ star (fz ξ)) 2 ν :=
      hfz_mem2.of_le (continuous_star.comp_aestronglyMeasurable hfz_mem2.aestronglyMeasurable)
        (Filter.Eventually.of_forall fun ξ ↦ by simp)
    let Fz_star : Lp ℂ 2 ν := hfz_mem2_star.toLp (fun ξ ↦ star (fz ξ))
    let B2z : SchattenEnd ℂ H 2 one_le_two :=
      ∑ k ∈ sK, ((σ k : ℂ) ^ ((p : ℂ) * (1 - z / 2))) •
        SchattenSpace.rankOne (𝕜 := ℂ) 2 one_le_two (ψ k) (φ k)
    have hΦ_eq2 : Φ z = star ⟪quantumFourierPlancherel hm hirr hsq B2z, Fz_star⟫_ℂ := by
      dsimp only [B2z, Φ]
      rw [map_sum, sum_inner, star_sum, Finset.sum_comm]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [map_smul, inner_smul_left, star_mul', RCLike.star_def, starRingEnd_self_apply,
        L2.inner_def (𝕜 := ℂ), ← integral_conj]
      have hae : (fun ξ ↦ starRingEnd ℂ ⟪(quantumFourierPlancherel hm hirr hsq
          (SchattenSpace.rankOne (𝕜 := ℂ) 2 one_le_two (ψ k) (φ k)) :
            PontryaginDual G → ℂ) ξ, (Fz_star : PontryaginDual G → ℂ) ξ⟫_ℂ) =ᵐ[ν]
          fun ξ ↦ fz ξ * ⟪hm.dualOp ξ (ψ k), φ k⟫_ℂ := by
        filter_upwards [quantumFourierPlancherel_rankOne_ae_eq hm hirr hsq (ψ k) (φ k),
          hfz_mem2_star.coeFn_toLp] with ξ h1 h2
        rw [h1, h2, RCLike.inner_apply (𝕜 := ℂ), map_mul, starRingEnd_self_apply,
          RCLike.star_def, starRingEnd_self_apply, mul_comm]
      rw [integral_congr_ae hae]
      have hsum_int : ∫ ξ, fz ξ * ⟪hm.dualOp ξ (ψ k), φ k⟫_ℂ ∂ν =
          ∑ j ∈ sI, ((r j : ℂ) ^ ((p : ℂ) * (1 - z / 2))) * u j * Ijk j k := by
        have hpt : ∀ ξ, fz ξ * ⟪hm.dualOp ξ (ψ k), φ k⟫_ℂ =
            ∑ j ∈ sI, (E j).indicator (fun ξ' ↦
              ((r j : ℂ) ^ ((p : ℂ) * (1 - z / 2))) * u j *
                ⟪hm.dualOp ξ' (ψ k), φ k⟫_ℂ) ξ := fun ξ ↦ by
          dsimp only [fz]
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          by_cases hξ : ξ ∈ E j <;> simp [hξ, mul_assoc]
        simp_rw [hpt]
        have hint_j : ∀ j ∈ sI, Integrable
            (fun ξ ↦ (E j).indicator (fun ξ' ↦
              ((r j : ℂ) ^ ((p : ℂ) * (1 - z / 2))) * u j *
                ⟪hm.dualOp ξ' (ψ k), φ k⟫_ℂ) ξ) ν := by
          intro j hj
          exact (Measure.integrableOn_of_bounded (hE_fin j hj)
            ((Continuous.inner (𝕜 := ℂ) (hm.continuous_dualOp_apply (ψ k))
              continuous_const).const_mul _).aestronglyMeasurable
            (Filter.Eventually.of_forall fun ξ ↦ by
              calc ‖((r j : ℂ) ^ ((p : ℂ) * (1 - z / 2))) * u j * ⟪hm.dualOp ξ (ψ k), φ k⟫_ℂ‖
                  ≤ ‖((r j : ℂ) ^ ((p : ℂ) * (1 - z / 2))) * u j‖ * 1 := by
                    rw [norm_mul]
                    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
                    calc ‖⟪hm.dualOp ξ (ψ k), φ k⟫_ℂ‖ ≤ ‖hm.dualOp ξ (ψ k)‖ * ‖φ k‖ :=
                          norm_inner_le_norm _ _
                      _ = 1 := by rw [hm.norm_dualOp_apply, hψ.1 k, hφ.1 k, mul_one]
                _ = ‖((r j : ℂ) ^ ((p : ℂ) * (1 - z / 2))) * u j‖ := mul_one _)
            ).integrable_indicator (hE_meas j hj)
        rw [integral_finset_sum_fun sI hint_j]
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        rw [integral_indicator (hE_meas j hj), integral_const_mul]
      rw [hsum_int, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      ring
    have hB2z_norm : ‖B2z‖ ≤ 1 := by
      have hsq : ‖B2z‖ ^ 2 = 1 := by
        dsimp only [B2z]
        rw [norm_sq_sum_orthonormal_rankOne sK _ hφ hψ]
        calc ∑ k ∈ sK, ‖((σ k : ℂ) ^ ((p : ℂ) * (1 - z / 2)))‖ ^ 2
            = ∑ k ∈ sK, σ k ^ p := by
              refine Finset.sum_congr rfl fun k hk ↦ ?_
              rw [Complex.norm_cpow_eq_rpow_re_of_pos (hσ_pos k hk), hre1,
                ← Real.rpow_natCast, ← Real.rpow_mul (hσ_pos k hk).le]
              norm_num
          _ = 1 := hσ_norm
      nlinarith [norm_nonneg B2z]
    have hFz_norm : ‖Fz_star‖ ≤ 1 := by
      have hsq : ‖Fz_star‖ ^ 2 = 1 := by
        have hae : (fun ξ ↦ ⟪(Fz_star : PontryaginDual G → ℂ) ξ,
            (Fz_star : PontryaginDual G → ℂ) ξ⟫_ℂ) =ᵐ[ν]
            fun ξ ↦ ∑ j ∈ sI, (E j).indicator (fun _ ↦ ((r j ^ p : ℝ) : ℂ)) ξ := by
          filter_upwards [hfz_mem2_star.coeFn_toLp] with ξ hξ
          rw [hξ, RCLike.inner_apply (𝕜 := ℂ), RCLike.star_def, starRingEnd_self_apply,
            mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
          dsimp only [fz]
          by_cases hex : ∃ j ∈ sI, ξ ∈ E j
          · obtain ⟨j₀, hj₀, hξ₀⟩ := hex
            have hsum_eq : ∑ j ∈ sI,
                (E j).indicator (fun _ ↦ ((r j : ℂ) ^ ((p : ℂ) * (1 - z / 2))) * u j) ξ =
                ((r j₀ : ℂ) ^ ((p : ℂ) * (1 - z / 2))) * u j₀ := by
              rw [Finset.sum_eq_single j₀]
              · simp [hξ₀]
              · intro j hj hne
                have hnot : ξ ∉ E j := Set.disjoint_left.mp (hE_disj hj₀ hj hne.symm) hξ₀
                simp [hnot]
              · intro hnot; exact (hnot hj₀).elim
            have hsum_eq' : ∑ j ∈ sI, (E j).indicator (fun _ ↦ ((r j ^ p : ℝ) : ℂ)) ξ =
                ((r j₀ ^ p : ℝ) : ℂ) := by
              rw [Finset.sum_eq_single j₀]
              · simp [hξ₀]
              · intro j hj hne
                have hnot : ξ ∉ E j := Set.disjoint_left.mp (hE_disj hj₀ hj hne.symm) hξ₀
                simp [hnot]
              · intro hnot; exact (hnot hj₀).elim
            rw [hsum_eq, hsum_eq', norm_mul,
              Complex.norm_cpow_eq_rpow_re_of_pos (hr_pos j₀ hj₀), hre1, hu_norm j₀ hj₀,
              mul_one, ← Real.rpow_natCast, ← Real.rpow_mul (hr_pos j₀ hj₀).le]
            norm_num
          · push Not at hex
            have h1 : ∑ j ∈ sI,
                (E j).indicator (fun _ ↦ ((r j : ℂ) ^ ((p : ℂ) * (1 - z / 2))) * u j) ξ = 0 :=
              Finset.sum_eq_zero fun j hj ↦ by simp [hex j hj]
            have h2 : ∑ j ∈ sI, (E j).indicator (fun _ ↦ ((r j ^ p : ℝ) : ℂ)) ξ = 0 :=
              Finset.sum_eq_zero fun j hj ↦ by simp [hex j hj]
            rw [h1, h2]; simp
        have hc_eq : ∫ ξ, ⟪(Fz_star : PontryaginDual G → ℂ) ξ,
            (Fz_star : PontryaginDual G → ℂ) ξ⟫_ℂ ∂ν = (1 : ℂ) := by
          rw [integral_congr_ae hae, integral_finset_sum_fun sI fun j hj ↦
            (integrableOn_const (hs := hE_fin j hj)).integrable_indicator (hE_meas j hj)]
          calc ∑ j ∈ sI, ∫ ξ, (E j).indicator (fun _ ↦ ((r j ^ p : ℝ) : ℂ)) ξ ∂ν
              = ∑ j ∈ sI, ((r j ^ p * (ν (E j)).toReal : ℝ) : ℂ) := by
                refine Finset.sum_congr rfl fun j hj ↦ ?_
                rw [integral_indicator (hE_meas j hj), setIntegral_const, Measure.real,
                  Complex.real_smul, mul_comm]
                push_cast; rfl
            _ = 1 := by exact_mod_cast hc_norm
        rw [← inner_self_eq_norm_sq (𝕜 := ℂ), L2.inner_def (𝕜 := ℂ), hc_eq]
        simp
      nlinarith [norm_nonneg Fz_star]
    rw [hΦ_eq2, norm_star]
    calc ‖⟪quantumFourierPlancherel hm hirr hsq B2z, Fz_star⟫_ℂ‖
        ≤ ‖quantumFourierPlancherel hm hirr hsq B2z‖ * ‖Fz_star‖ := norm_inner_le_norm _ _
      _ = ‖B2z‖ * ‖Fz_star‖ := by rw [(quantumFourierPlancherel hm hirr hsq).norm_map]
      _ ≤ 1 * 1 := mul_le_mul hB2z_norm hFz_norm (norm_nonneg _) zero_le_one
      _ = 1 := mul_one 1
  have hadam := Complex.HadamardThreeLines.norm_le_interp_of_mem_verticalClosedStrip₀₁' Φ
    (z := (θ : ℂ)) ⟨by simp [hθ0.le], by simp [hθ1.le]⟩
    ⟨hdiff.differentiableOn, hdiff.continuous.continuousOn⟩ hB ha hb
  simp only [Complex.ofReal_re, Real.one_rpow, mul_one] at hadam
  have hΦ_θ : Φ (θ : ℂ) = ∑ j ∈ sI, ∑ k ∈ sK, c j * (σ k : ℂ) * Ijk j k := by
    dsimp only [Φ]
    refine Finset.sum_congr rfl fun j hj ↦ Finset.sum_congr rfl fun k hk ↦ ?_
    have hexp_c : ((p : ℂ) * (1 - (θ : ℂ) / 2)) = (1 : ℂ) := by exact_mod_cast hθ_exp
    rw [hexp_c, Complex.cpow_one, Complex.cpow_one]
    have hru : (r j : ℂ) * u j = c j := by
      dsimp only [u, r]
      exact mul_div_cancel₀ (c j) (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (hc_ne j hj)))
    rw [hru]
  rwa [hΦ_θ] at hadam

end ComplexInterpolation

universe u

section SVD

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private lemma exists_fintype_orthonormal_svd {p : ℝ} (hp : 1 ≤ p)
    {R : SchattenEnd ℂ H p hp}
    (hR : Module.Finite ℂ (LinearMap.range (R.toContinuousLinearMap : H →ₗ[ℂ] H))) :
    ∃ (κ : Type u) (e v : κ → H) (σ : κ → ℝ),
      Nonempty (Fintype κ) ∧ Orthonormal ℂ e ∧ Orthonormal ℂ v ∧ (∀ k, 0 < σ k) ∧
      ∀ [Fintype κ],
        R.toContinuousLinearMap =
          ∑ k : κ, (σ k : ℂ) • InnerProductSpace.rankOne ℂ (v k) (e k) ∧
        ∑ k : κ, σ k ^ p = ‖R‖ ^ p := by
  classical
  have hRc : IsCompactOperator R.toContinuousLinearMap :=
    LinearMap.HasFiniteRange.isCompactOperator (Module.Finite.iff_fg.mp hR)
  obtain ⟨κ, e, v, σ, _, he, hv, hσ_pos, _, hsum, _⟩ :=
    IsCompactOperator.exists_orthonormal_hasSum_rankOne hRc
  have hκ_fin : Finite κ := by
    let f' : κ → LinearMap.range (R.toContinuousLinearMap : H →ₗ[ℂ] H) := fun k ↦
      ⟨v k, ⟨((σ k)⁻¹ : ℂ) • e k, by
        have hRe : R.toContinuousLinearMap (e k) = (σ k : ℂ) • v k :=
          (hsum.mapL (ContinuousLinearMap.apply ℂ H (e k))).unique <| by
            convert hasSum_ite_eq k ((σ k : ℂ) • v k) with j
            by_cases hjk : j = k
            · subst hjk
              rw [ContinuousLinearMap.apply_apply, smul_apply,
                InnerProductSpace.rankOne_apply, inner_self_eq_norm_sq_to_K, he.1 j]
              simp
            · simp [InnerProductSpace.rankOne_apply, he.2 hjk, hjk]
        change R.toContinuousLinearMap (((σ k)⁻¹ : ℂ) • e k) = v k
        rw [map_smul, hRe, smul_smul,
          inv_mul_cancel₀ (Complex.ofReal_ne_zero.2 (hσ_pos k).ne'), one_smul]⟩⟩
    exact (LinearIndependent.of_comp (v := f')
      (LinearMap.range (R.toContinuousLinearMap : H →ₗ[ℂ] H)).subtype
      hv.linearIndependent).finite
  obtain ⟨_⟩ : Nonempty (Fintype κ) := ⟨Fintype.ofFinite κ⟩
  refine ⟨κ, e, v, σ, ⟨inferInstance⟩, he, hv, hσ_pos, ?_⟩
  have hclm : R.toContinuousLinearMap =
      ∑ k : κ, (σ k : ℂ) • InnerProductSpace.rankOne ℂ (v k) (e k) :=
    hsum.unique (hasSum_fintype _)
  have hp_pos : 0 < p := zero_lt_one.trans_le hp
  have hnorm_pow : ∑ k : κ, σ k ^ p = ‖R‖ ^ p := by
    have hgauge :
        ((TauCeti.OperatorIdealFamily.schatten ℂ p hp).gauge R.toContinuousLinearMap).toReal =
          (∑ k : κ, σ k ^ p) ^ (1 / p) := by
      rw [hclm, TauCeti.gauge_schatten_sum_rankOne p hp he hv (fun k ↦ (σ k : ℂ)),
        ← ENNReal.toReal_rpow, ENNReal.toReal_sum (fun k _ ↦
          ENNReal.rpow_ne_top_of_nonneg hp_pos.le (eNorm_ne_top))]
      congr 1
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [← ENNReal.toReal_rpow, eNorm_eq_nnNorm, ENNReal.coe_toReal, Complex.nnNorm_real,
        Real.nnNorm_of_nonneg (hσ_pos k).le, NNReal.coe_mk]
    rw [SchattenSpace.norm_def, hgauge, ← Real.rpow_mul
      (Finset.sum_nonneg fun k _ ↦ Real.rpow_nonneg (hσ_pos k).le p),
      one_div_mul_cancel hp_pos.ne', Real.rpow_one]
  intro inst
  convert And.intro hclm hnorm_pow

end SVD

section SimpleFuncLp

private lemma simpleFunc_memLp_one_and_two {α : Type*} [MeasurableSpace α] {ν : Measure α}
    {p : ℝ} (_hp1 : 1 < p) (s : SimpleFunc α ℂ) (hs : MemLp s (ENNReal.ofReal p) ν) :
    MemLp s 1 ν ∧ MemLp s 2 ν := by
  have hfib := SimpleFunc.measure_preimage_lt_top_of_memLp ENNReal.ofReal_ne_top s hs
  exact ⟨SimpleFunc.memLp_of_finite_measure_preimage 1 hfib,
    SimpleFunc.memLp_of_finite_measure_preimage 2 hfib⟩

private lemma eLpNorm_simpleFunc_ofReal_pow {α : Type*} [MeasurableSpace α] {ν : Measure α}
    {p : ℝ} (hp1 : 1 < p) (s : SimpleFunc α ℂ) (hs : MemLp s (ENNReal.ofReal p) ν) :
    (eLpNorm s (ENNReal.ofReal p) ν).toReal ^ p =
      ∑ c ∈ s.range.filter (· ≠ 0), ‖c‖ ^ p * (ν (s ⁻¹' {c})).toReal := by
  have hp0 : 0 < p := zero_lt_one.trans hp1
  have hfib := SimpleFunc.measure_preimage_lt_top_of_memLp ENNReal.ofReal_ne_top s hs
  have hint_eq : ∫ ξ, ‖s ξ‖ ^ p ∂ν =
      ∑ c ∈ s.range.filter (· ≠ 0), ‖c‖ ^ p * (ν (s ⁻¹' {c})).toReal := by
    have hpt : ∀ ξ, ‖s ξ‖ ^ p =
        ∑ c ∈ s.range.filter (· ≠ 0), (s ⁻¹' {c}).indicator (fun _ ↦ ‖c‖ ^ p) ξ := by
      intro ξ
      by_cases hs0 : s ξ = 0
      · rw [hs0, norm_zero, Real.zero_rpow hp0.ne']
        symm
        refine Finset.sum_eq_zero fun c hc ↦ ?_
        have hc0 : c ≠ 0 := (Finset.mem_filter.mp hc).2
        simp [show s ξ ≠ c by rw [hs0]; exact hc0.symm]
      · have hmem : s ξ ∈ s.range.filter (· ≠ 0) :=
          Finset.mem_filter.mpr ⟨s.mem_range_self ξ, hs0⟩
        rw [Finset.sum_eq_single (s ξ)]
        · simp
        · intro c _ hne; simp [hne.symm]
        · intro hnot; exact (hnot hmem).elim
    simp_rw [hpt]
    have hint_c : ∀ c ∈ s.range.filter (· ≠ 0),
        Integrable (fun ξ ↦ (s ⁻¹' {c}).indicator (fun _ ↦ ‖c‖ ^ p) ξ) ν := by
      intro c hc
      have hc0 : c ≠ 0 := (Finset.mem_filter.mp hc).2
      exact (integrableOn_const (hs := (hfib c hc0).ne)).integrable_indicator
        (s.measurableSet_fiber c)
    rw [integral_finset_sum_fun (s.range.filter (· ≠ 0)) hint_c]
    refine Finset.sum_congr rfl fun c hc ↦ ?_
    rw [integral_indicator (s.measurableSet_fiber c), setIntegral_const, Measure.real,
      smul_eq_mul, mul_comm]
  have hnorm_pow : (eLpNorm s (ENNReal.ofReal p) ν).toReal ^ p = ∫ ξ, ‖s ξ‖ ^ p ∂ν := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal
        (ENNReal.ofReal_pos.mpr hp0).ne' ENNReal.ofReal_ne_top hs.aestronglyMeasurable,
      ENNReal.toReal_ofReal hp0.le, ← ENNReal.toReal_rpow, one_div,
      ← Real.rpow_mul ENNReal.toReal_nonneg, inv_mul_cancel₀ hp0.ne', Real.rpow_one]
    have hint_norm : Integrable (fun ξ ↦ ‖s ξ‖ ^ p) ν := by
      simpa only [ENNReal.toReal_ofReal hp0.le] using
        hs.integrable_norm_rpow (ENNReal.ofReal_pos.mpr hp0).ne' ENNReal.ofReal_ne_top
    rw [integral_eq_lintegral_of_nonneg_ae
      (Filter.Eventually.of_forall fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _)
      hint_norm.aestronglyMeasurable]
    congr 1
    refine lintegral_congr_ae (Filter.Eventually.of_forall fun ξ ↦ ?_)
    dsimp only
    rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp0.le]
  rw [hnorm_pow, hint_eq]

end SimpleFuncLp

/-! ### Reverse Operator Hausdorff--Young Inequality ($L^p \to S_q$) -/

section ReverseHY

variable {G H : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
  [T2Space G] [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G]
  {μ : Measure G} [μ.IsHaarMeasure] [μ.Regular]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H]
  {U : G → H →L[ℂ] H} {m : G → G → Circle}

omit [T2Space G] in
private lemma invQuantumFourierSimple_isSchatten {hU : IsContUnitaryProjectiveRep U m}
    (hm : hU.IsHeisenbergMultiplier) (hirr : IsTopIrreducible U)
    (hsq : IsSquareIntegrableProjRep U μ) {p q : ℝ} (hp1 : 1 < p) (hp2 : p ≤ 2)
    (hpq : p.HolderConjugate q)
    (f : Lp.simpleFunc ℂ (ENNReal.ofReal p) (hm.plancherelMeasure hirr hsq)) :
    IsSchatten q (one_le_of_le_two_holderConjugate hp1 hp2 hpq)
      (invQuantumFourier hm hirr hsq (Lp.simpleFunc.toSimpleFunc f)
        (memLp_one_iff_integrable.mp
          (simpleFunc_memLp_one_and_two hp1 (Lp.simpleFunc.toSimpleFunc f)
            (Lp.simpleFunc.memLp f)).1)) := by
  let s := Lp.simpleFunc.toSimpleFunc f
  obtain ⟨hs1, hs2⟩ := simpleFunc_memLp_one_and_two hp1 s (Lp.simpleFunc.memLp f)
  let T₂ : SchattenEnd ℂ H 2 one_le_two := (quantumFourierPlancherel hm hirr hsq).symm (hs2.toLp s)
  have hT_eq : T₂.toContinuousLinearMap =
      invQuantumFourier hm hirr hsq s (memLp_one_iff_integrable.mp hs1) := by
    refine eq_invQuantumFourier_of_ae_eq hm hirr hsq T₂ (memLp_one_iff_integrable.mp hs1) ?_
    rw [(quantumFourierPlancherel hm hirr hsq).apply_symm_apply]
    exact hs2.coeFn_toLp
  rw [← hT_eq]
  exact TauCeti.OperatorIdealFamily.finiteSubmodule_schatten_le_of_le
    H H one_le_two (one_le_of_le_two_holderConjugate hp1 hp2 hpq)
    (two_le_of_le_two_holderConjugate hp1 hp2 hpq) T₂.mem_finiteSubmodule

omit [T2Space G] in
private def invQuantumFourierSimple {hU : IsContUnitaryProjectiveRep U m}
    (hm : hU.IsHeisenbergMultiplier) (hirr : IsTopIrreducible U)
    (hsq : IsSquareIntegrableProjRep U μ) {p q : ℝ} (hp1 : 1 < p) (hp2 : p ≤ 2)
    (hpq : p.HolderConjugate q)
    (f : Lp.simpleFunc ℂ (ENNReal.ofReal p) (hm.plancherelMeasure hirr hsq)) :
    SchattenEnd ℂ H q (one_le_of_le_two_holderConjugate hp1 hp2 hpq) :=
  ⟨invQuantumFourier hm hirr hsq (Lp.simpleFunc.toSimpleFunc f)
      (memLp_one_iff_integrable.mp
        (simpleFunc_memLp_one_and_two hp1 (Lp.simpleFunc.toSimpleFunc f)
          (Lp.simpleFunc.memLp f)).1),
    invQuantumFourierSimple_isSchatten hm hirr hsq hp1 hp2 hpq f⟩

omit [T2Space G] in
private lemma norm_invQuantumFourierSimple_le {hU : IsContUnitaryProjectiveRep U m}
    (hm : hU.IsHeisenbergMultiplier) (hirr : IsTopIrreducible U)
    (hsq : IsSquareIntegrableProjRep U μ) {p q : ℝ} (hp1 : 1 < p) (hp2 : p ≤ 2)
    (hpq : p.HolderConjugate q) [Fact (1 ≤ ENNReal.ofReal p)]
    (f : Lp.simpleFunc ℂ (ENNReal.ofReal p) (hm.plancherelMeasure hirr hsq)) :
    ‖invQuantumFourierSimple hm hirr hsq hp1 hp2 hpq f‖ ≤ ‖f‖ := by
  classical
  let ν := hm.plancherelMeasure hirr hsq
  let s := Lp.simpleFunc.toSimpleFunc f
  obtain ⟨hs1_mem, hs2⟩ := simpleFunc_memLp_one_and_two hp1 s (Lp.simpleFunc.memLp f)
  have hs1 : Integrable s ν := memLp_one_iff_integrable.mp hs1_mem
  let hq := one_le_of_le_two_holderConjugate hp1 hp2 hpq
  let hp : 1 ≤ p := hp1.le
  let T₀ : H →L[ℂ] H := invQuantumFourier hm hirr hsq s hs1
  rcases eq_or_lt_of_le hp2 with hp2_eq | hp_lt
  · have hq2 : q = 2 := by
      have h1 := hpq.inv_add_inv_eq_one
      rw [hp2_eq] at h1
      have h2 : (2 : ℝ)⁻¹ + (2 : ℝ)⁻¹ = 1 := by norm_num
      have hq_inv : q⁻¹ = (2 : ℝ)⁻¹ := by linarith
      exact inv_injective hq_inv
    subst hq2
    let T₂ : SchattenEnd ℂ H 2 one_le_two :=
      (quantumFourierPlancherel hm hirr hsq).symm (hs2.toLp s)
    have hT_eq : invQuantumFourierSimple hm hirr hsq hp1 hp2 hpq f = T₂ := by
      ext v
      have hclm : T₂.toContinuousLinearMap = T₀ := by
        refine eq_invQuantumFourier_of_ae_eq hm hirr hsq T₂ hs1 ?_
        rw [(quantumFourierPlancherel hm hirr hsq).apply_symm_apply]
        exact hs2.coeFn_toLp
      exact congrFun (congrArg DFunLike.coe hclm.symm) v
    rw [hT_eq, LinearIsometryEquiv.norm_map, Lp.norm_toLp, Lp.simpleFunc.norm_toSimpleFunc]
    simp only [hp2_eq, ENNReal.ofReal_ofNat]
    rfl
  · rcases eq_or_ne ‖f‖ 0 with hf0 | hf_ne
    · have hf_zero : (f : Lp ℂ (ENNReal.ofReal p) ν) = 0 := norm_eq_zero.mp hf0
      have hs_ae : (s : PontryaginDual G → ℂ) =ᵐ[ν] 0 := by
        filter_upwards [Lp.simpleFunc.toSimpleFunc_eq_toFun f,
          Lp.coeFn_zero ℂ (ENNReal.ofReal p) ν] with ξ h1 h2
        rw [h1, hf_zero, h2, Pi.zero_apply]
      have hT_zero : T₀ = 0 := by
        ext v
        rw [invQuantumFourier_apply]
        simp only [zero_apply]
        refine integral_eq_zero_of_ae ?_
        filter_upwards [hs_ae] with ξ hξ
        simp [hξ]
      have hsimp_zero : invQuantumFourierSimple hm hirr hsq hp1 hp2 hpq f = 0 := by
        ext v
        exact congrFun (congrArg DFunLike.coe hT_zero) v
      rw [hsimp_zero, norm_zero]
      exact norm_nonneg _
    · set N : ℝ := ‖f‖
      have hN_pos : 0 < N := lt_of_le_of_ne (norm_nonneg f) (Ne.symm hf_ne)
      have hT_s1 : IsSchatten q hq T₀ :=
        invQuantumFourierSimple_isSchatten hm hirr hsq hp1 hp2 hpq f
      have hpq1 : 1 / p + 1 / q = 1 := by simpa only [one_div] using hpq.inv_add_inv_eq_one
      let φ : StrongDual ℂ (SchattenSpace ℂ H H p hp) :=
        LinearMap.mkContinuous
          { toFun := fun A ↦
              ((ContinuousLinearMap.adjoint T₀).comp A.toContinuousLinearMap).operatorTrace
            map_add' := fun A B ↦ by
              have htcA := (TauCeti.norm_operatorTrace_adjoint_comp_rect_le hp hq
                hpq1 hT_s1 A.mem_finiteSubmodule).1
              have htcB := (TauCeti.norm_operatorTrace_adjoint_comp_rect_le hp hq
                hpq1 hT_s1 B.mem_finiteSubmodule).1
              have hcomp : (ContinuousLinearMap.adjoint T₀).comp
                  (A + B).toContinuousLinearMap =
                  (ContinuousLinearMap.adjoint T₀).comp A.toContinuousLinearMap +
                  (ContinuousLinearMap.adjoint T₀).comp B.toContinuousLinearMap := by
                ext v; simp [TauCeti.OperatorGauge.Carrier.toContinuousLinearMap_add]
              rw [hcomp, ContinuousLinearMap.operatorTrace_add_of_mem_traceClass htcA htcB]
            map_smul' := fun c A ↦ by
              have hcomp : (ContinuousLinearMap.adjoint T₀).comp
                  (c • A).toContinuousLinearMap =
                  c • ((ContinuousLinearMap.adjoint T₀).comp A.toContinuousLinearMap) := by
                ext v; simp [TauCeti.OperatorGauge.Carrier.toContinuousLinearMap_smul]
              rw [hcomp, ContinuousLinearMap.operatorTrace_smul, RingHom.id_apply, smul_eq_mul] }
          ‖invQuantumFourierSimple hm hirr hsq hp1 hp2 hpq f‖
          fun A ↦ by
            have hbd := (TauCeti.norm_operatorTrace_adjoint_comp_rect_le hp hq
              hpq1 hT_s1 A.mem_finiteSubmodule).2
            dsimp only [LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk]
            simpa only [invQuantumFourierSimple, SchattenSpace.norm_def] using hbd
      have hφ_norm : ‖φ‖ ≤ N := by
        refine ContinuousLinearMap.opNorm_le_bound _ hN_pos.le fun A ↦ ?_
        refine le_of_forall_pos_le_add fun ε hε ↦ ?_
        let C : ℝ := ‖φ‖ + N + 1
        have hC_pos : 0 < C := by positivity
        obtain ⟨R, hR_fin, hR_lt⟩ := A.exists_finiteRank_norm_sub_lt (div_pos hε hC_pos)
        have hφR_bound : ‖φ R‖ ≤ N * ‖R‖ := by
          rcases eq_or_ne R 0 with rfl | hR_ne
          · simp
          · have hR_pos : 0 < ‖R‖ := norm_pos_iff.mpr hR_ne
            obtain ⟨κ, eR, vR, σR, ⟨hfin_κ⟩, heR, hvR, hσR_pos, hR_svd⟩ :=
              exists_fintype_orthonormal_svd hp hR_fin
            obtain ⟨hR_clm, hR_norm_pow⟩ := hR_svd
            let sI : Finset ℂ := s.range.filter (· ≠ 0)
            let cI : ℂ → ℂ := fun j ↦ star j / (N : ℂ)
            let E_fib : ℂ → Set (PontryaginDual G) := fun j ↦ s ⁻¹' {j}
            have hfib := SimpleFunc.measure_preimage_lt_top_of_memLp ENNReal.ofReal_ne_top s
              (Lp.simpleFunc.memLp f)
            have hc_norm : ∑ j ∈ sI, ‖cI j‖ ^ p * (ν (E_fib j)).toReal = 1 := by
              have hsum_eq : ∑ j ∈ sI, ‖cI j‖ ^ p * (ν (E_fib j)).toReal =
                  (∑ j ∈ sI, ‖j‖ ^ p * (ν (E_fib j)).toReal) / N ^ p := by
                rw [Finset.sum_div]
                refine Finset.sum_congr rfl fun j _ ↦ ?_
                dsimp only [cI]
                rw [norm_div, norm_star, Complex.norm_real, Real.norm_of_nonneg hN_pos.le,
                  Real.div_rpow (norm_nonneg j) hN_pos.le, div_mul_eq_mul_div]
              rw [hsum_eq, ← eLpNorm_simpleFunc_ofReal_pow hp1 s (Lp.simpleFunc.memLp f),
                ← Lp.simpleFunc.norm_toSimpleFunc,
                div_self (Real.rpow_pos_of_pos hN_pos p).ne']
            let σ' : κ → ℝ := fun k ↦ σR k / ‖R‖
            have hσ'_norm : ∑ k : κ, σ' k ^ p = 1 := by
              have hsum_eq : ∑ k : κ, σ' k ^ p = (∑ k : κ, σR k ^ p) / ‖R‖ ^ p := by
                rw [Finset.sum_div]
                refine Finset.sum_congr rfl fun k _ ↦ ?_
                dsimp only [σ']
                rw [Real.div_rpow (hσR_pos k).le hR_pos.le]
              rw [hsum_eq, hR_norm_pow, div_self (Real.rpow_pos_of_pos hR_pos p).ne']
            have hinterp := norm_quantumFourier_simple_rankOne_pairing_le hm hirr hsq hp1 hp_lt hpq
              sI Finset.univ (c := cI)
              (fun j hj ↦ div_ne_zero (star_ne_zero.mpr (Finset.mem_filter.mp hj).2)
                (Complex.ofReal_ne_zero.mpr hN_pos.ne'))
              (fun j _ ↦ s.measurableSet_fiber j)
              (fun j hj ↦ (hfib j (Finset.mem_filter.mp hj).2).ne)
              (fun j₁ _ j₂ _ hne ↦ Set.disjoint_left.mpr fun a ha1 ha2 ↦
                hne ((Set.mem_singleton_iff.mp ha1).symm.trans (Set.mem_singleton_iff.mp ha2)))
              hc_norm (σ := σ') (fun k _ ↦ div_pos (hσR_pos k) hR_pos)
              hvR heR hσ'_norm
            have hφR : φ R = ((N * ‖R‖ : ℝ) : ℂ) *
                ∑ j ∈ sI, ∑ k ∈ (Finset.univ : Finset κ),
                  cI j * (σ' k : ℂ) * ∫ ξ in E_fib j, ⟪hm.dualOp ξ (eR k), vR k⟫_ℂ ∂ν := by
              change ((ContinuousLinearMap.adjoint T₀).comp
                R.toContinuousLinearMap).operatorTrace = _
              have hcomp : (ContinuousLinearMap.adjoint T₀).comp R.toContinuousLinearMap =
                  ∑ k : κ, (σR k : ℂ) • InnerProductSpace.rankOne ℂ
                    (ContinuousLinearMap.adjoint T₀ (vR k)) (eR k) := by
                ext x
                have hx := congrFun (congrArg DFunLike.coe hR_clm) x
                simp only [ContinuousLinearMap.comp_apply, hx, FunLike.coe_sum, Finset.sum_apply,
                  smul_apply, InnerProductSpace.rankOne_apply, map_sum,
                  ContinuousLinearMap.map_smul]
              rw [hcomp, ContinuousLinearMap.operatorTrace_finset_sum]
              · rw [Finset.sum_comm, Finset.mul_sum]
                refine Finset.sum_congr rfl fun k _ ↦ ?_
                rw [ContinuousLinearMap.operatorTrace_smul,
                  ContinuousLinearMap.operatorTrace_rankOne,
                  ContinuousLinearMap.adjoint_inner_right]
                dsimp only [T₀]
                rw [invQuantumFourier_apply]
                have hboch : ⟪∫ ξ, s ξ • hm.dualOp ξ (eR k) ∂ν, vR k⟫_ℂ =
                    ∫ ξ, star (s ξ) * ⟪hm.dualOp ξ (eR k), vR k⟫_ℂ ∂ν := by
                  rw [← inner_conj_symm (𝕜 := ℂ) (∫ ξ, s ξ • hm.dualOp ξ (eR k) ∂ν) (vR k)]
                  change (starRingEnd ℂ) ((innerSL ℂ (vR k))
                    (∫ ξ, s ξ • hm.dualOp ξ (eR k) ∂ν)) = _
                  rw [← (innerSL ℂ (vR k)).integral_comp_comm
                    (integrable_smul_dualOp_apply hm hirr hsq hs1 (eR k)),
                    ← integral_conj]
                  refine integral_congr_ae (Filter.Eventually.of_forall fun ξ ↦ ?_)
                  change (starRingEnd ℂ) ⟪vR k, s ξ • hm.dualOp ξ (eR k)⟫_ℂ = _
                  rw [inner_conj_symm (𝕜 := ℂ), inner_smul_left, RCLike.star_def]
                dsimp only [ν] at hboch
                rw [hboch]
                have hpt : ∀ ξ, star (s ξ) * ⟪hm.dualOp ξ (eR k), vR k⟫_ℂ =
                    ∑ j ∈ sI, (E_fib j).indicator
                      (fun ξ' ↦ star j * ⟪hm.dualOp ξ' (eR k), vR k⟫_ℂ) ξ := by
                  intro ξ
                  by_cases hs0 : s ξ = 0
                  · rw [hs0, star_zero, zero_mul]
                    symm
                    refine Finset.sum_eq_zero fun j hj ↦ ?_
                    have hj0 : j ≠ 0 := (Finset.mem_filter.mp hj).2
                    have hnot : ξ ∉ E_fib j := by simp [E_fib, hs0, hj0.symm]
                    simp [hnot]
                  · have hmem : s ξ ∈ sI := Finset.mem_filter.mpr ⟨s.mem_range_self ξ, hs0⟩
                    rw [Finset.sum_eq_single (s ξ)]
                    · simp [E_fib]
                    · intro j _ hne
                      have hnot : ξ ∉ E_fib j := by simp [E_fib, hne.symm]
                      simp [hnot]
                    · intro hnot; exact (hnot hmem).elim
                simp_rw [hpt]
                have hint_j : ∀ j ∈ sI, Integrable
                    (fun ξ ↦ (E_fib j).indicator
                      (fun ξ' ↦ star j * ⟪hm.dualOp ξ' (eR k), vR k⟫_ℂ) ξ) ν := by
                  intro j hj
                  have hj0 : j ≠ 0 := (Finset.mem_filter.mp hj).2
                  exact (Measure.integrableOn_of_bounded (hfib j hj0).ne
                    ((Continuous.inner (𝕜 := ℂ) (hm.continuous_dualOp_apply (eR k))
                      continuous_const).const_mul (star j)).aestronglyMeasurable
                    (Filter.Eventually.of_forall fun ξ ↦ by
                      calc ‖star j * ⟪hm.dualOp ξ (eR k), vR k⟫_ℂ‖
                          = ‖j‖ * ‖⟪hm.dualOp ξ (eR k), vR k⟫_ℂ‖ := by rw [norm_mul, norm_star]
                        _ ≤ ‖j‖ * (‖hm.dualOp ξ (eR k)‖ * ‖vR k‖) :=
                            mul_le_mul_of_nonneg_left (norm_inner_le_norm _ _) (norm_nonneg _)
                        _ = ‖j‖ := by rw [hm.norm_dualOp_apply, heR.1 k, hvR.1 k, mul_one, mul_one])
                    ).integrable_indicator (s.measurableSet_fiber j)
                rw [integral_finset_sum_fun sI hint_j, Finset.mul_sum, Finset.mul_sum]
                refine Finset.sum_congr rfl fun j _ ↦ ?_
                rw [integral_indicator (s.measurableSet_fiber j), integral_const_mul]
                dsimp only [cI, σ']
                push_cast
                have hN_c : (N : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hN_pos.ne'
                have hR_c : (‖R‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hR_pos.ne'
                field_simp [hN_c, hR_c]
                rfl
              · intro k _
                exact ContinuousLinearMap.hasSummableDiagonalTrace_of_mem_traceClass
                  (Submodule.smul_mem _ _ (ContinuousLinearMap.rankOne_mem_traceClass _ _)) _
            calc ‖φ R‖ ≤ ‖((N * ‖R‖ : ℝ) : ℂ)‖ * 1 := by
                  rw [hφR, norm_mul]
                  exact mul_le_mul_of_nonneg_left hinterp (norm_nonneg _)
              _ = N * ‖R‖ := by
                  rw [Complex.norm_real, Real.norm_of_nonneg (mul_nonneg hN_pos.le hR_pos.le),
                    mul_one]
        have hR_le : ‖R‖ ≤ ‖A‖ + ‖A - R‖ := by
          calc ‖R‖ = ‖A - (A - R)‖ := by rw [sub_sub_cancel]
            _ ≤ ‖A‖ + ‖A - R‖ := norm_sub_le _ _
        calc ‖φ A‖ = ‖φ R + φ (A - R)‖ := by rw [← map_add, add_sub_cancel]
          _ ≤ ‖φ R‖ + ‖φ (A - R)‖ := norm_add_le _ _
          _ ≤ N * ‖R‖ + ‖φ‖ * ‖A - R‖ := add_le_add hφR_bound (φ.le_opNorm _)
          _ ≤ N * (‖A‖ + ‖A - R‖) + ‖φ‖ * ‖A - R‖ := by
              nlinarith [mul_le_mul_of_nonneg_left hR_le hN_pos.le]
          _ = N * ‖A‖ + (‖φ‖ + N) * ‖A - R‖ := by ring
          _ ≤ N * ‖A‖ + C * (ε / C) := by
              have hC_ge : ‖φ‖ + N ≤ C := by dsimp [C]; linarith
              nlinarith [mul_le_mul hC_ge hR_lt.le (norm_nonneg _) hC_pos.le]
          _ = N * ‖A‖ + ε := by rw [mul_div_cancel₀ ε hC_pos.ne']
      obtain ⟨W, hW_norm, hW_rep⟩ := TauCeti.exists_schatten_dual_representation hpq φ
      have hWT : W.toContinuousLinearMap = T₀ := by
        ext β
        refine ext_inner_right ℂ fun α ↦ ?_
        have h1 := hW_rep (SchattenSpace.rankOne (𝕜 := ℂ) p hp β α)
        have hcompW : ((ContinuousLinearMap.adjoint W.toContinuousLinearMap).comp
            (SchattenSpace.rankOne (𝕜 := ℂ) p hp β α).toContinuousLinearMap) =
            InnerProductSpace.rankOne ℂ
              (ContinuousLinearMap.adjoint W.toContinuousLinearMap α) β := by
          ext x
          simp only [ContinuousLinearMap.comp_apply, SchattenSpace.toContinuousLinearMap_rankOne,
            ← InnerProductSpace.rankOne_def, InnerProductSpace.rankOne_apply,
            ContinuousLinearMap.map_smul]
        have hcompT : ((ContinuousLinearMap.adjoint T₀).comp
            (SchattenSpace.rankOne (𝕜 := ℂ) p hp β α).toContinuousLinearMap) =
            InnerProductSpace.rankOne ℂ (ContinuousLinearMap.adjoint T₀ α) β := by
          ext x
          simp only [ContinuousLinearMap.comp_apply, SchattenSpace.toContinuousLinearMap_rankOne,
            ← InnerProductSpace.rankOne_def, InnerProductSpace.rankOne_apply,
            ContinuousLinearMap.map_smul]
        change ((ContinuousLinearMap.adjoint T₀).comp
          (SchattenSpace.rankOne (𝕜 := ℂ) p hp β α).toContinuousLinearMap).operatorTrace =
          ((ContinuousLinearMap.adjoint W.toContinuousLinearMap).comp
            (SchattenSpace.rankOne (𝕜 := ℂ) p hp β α).toContinuousLinearMap).operatorTrace at h1
        rw [hcompT, hcompW, ContinuousLinearMap.operatorTrace_rankOne,
          ContinuousLinearMap.operatorTrace_rankOne,
          ContinuousLinearMap.adjoint_inner_right, ContinuousLinearMap.adjoint_inner_right] at h1
        exact h1.symm
      have hsimp_eq_W : invQuantumFourierSimple hm hirr hsq hp1 hp2 hpq f = W := by
        ext v
        exact congrFun (congrArg DFunLike.coe hWT.symm) v
      rw [hsimp_eq_W]
      exact hW_norm.trans hφ_norm

attribute [local instance] Lp.simpleFunc.smul Lp.simpleFunc.module
  Lp.simpleFunc.isBoundedSMul Lp.simpleFunc.normedSpace

omit [T2Space G] in
private def invQuantumFourierSimpleCLM {hU : IsContUnitaryProjectiveRep U m}
    (hm : hU.IsHeisenbergMultiplier) (hirr : IsTopIrreducible U)
    (hsq : IsSquareIntegrableProjRep U μ) {p q : ℝ} (hp1 : 1 < p) (hp2 : p ≤ 2)
    (hpq : p.HolderConjugate q) [Fact (1 ≤ ENNReal.ofReal p)] :
    Lp.simpleFunc ℂ (ENNReal.ofReal p) (hm.plancherelMeasure hirr hsq) →L[ℂ]
      SchattenEnd ℂ H q (one_le_of_le_two_holderConjugate hp1 hp2 hpq) :=
  LinearMap.mkContinuous
    { toFun := invQuantumFourierSimple hm hirr hsq hp1 hp2 hpq
      map_add' := fun f g ↦ by
        let ν := hm.plancherelMeasure hirr hsq
        let sf := Lp.simpleFunc.toSimpleFunc f
        let sg := Lp.simpleFunc.toSimpleFunc g
        let sfg := Lp.simpleFunc.toSimpleFunc (f + g)
        have hsf1 := memLp_one_iff_integrable.mp
          (simpleFunc_memLp_one_and_two hp1 sf (Lp.simpleFunc.memLp f)).1
        have hsg1 := memLp_one_iff_integrable.mp
          (simpleFunc_memLp_one_and_two hp1 sg (Lp.simpleFunc.memLp g)).1
        have hsfg1 := memLp_one_iff_integrable.mp
          (simpleFunc_memLp_one_and_two hp1 sfg (Lp.simpleFunc.memLp (f + g))).1
        have hae : (sfg : PontryaginDual G → ℂ) =ᵐ[ν] fun ξ ↦ sf ξ + sg ξ :=
          Lp.simpleFunc.add_toSimpleFunc f g
        ext v
        change (invQuantumFourier hm hirr hsq sfg hsfg1) v =
          (invQuantumFourier hm hirr hsq sf hsf1) v + (invQuantumFourier hm hirr hsq sg hsg1) v
        rw [invQuantumFourier_apply, invQuantumFourier_apply, invQuantumFourier_apply,
          ← integral_add (integrable_smul_dualOp_apply hm hirr hsq hsf1 v)
            (integrable_smul_dualOp_apply hm hirr hsq hsg1 v)]
        refine integral_congr_ae ?_
        filter_upwards [hae] with ξ hξ
        rw [hξ, add_smul]
      map_smul' := fun c f ↦ by
        let ν := hm.plancherelMeasure hirr hsq
        let sf := Lp.simpleFunc.toSimpleFunc f
        let scf := Lp.simpleFunc.toSimpleFunc (c • f)
        have hsf1 := memLp_one_iff_integrable.mp
          (simpleFunc_memLp_one_and_two hp1 sf (Lp.simpleFunc.memLp f)).1
        have hscf1 := memLp_one_iff_integrable.mp
          (simpleFunc_memLp_one_and_two hp1 scf (Lp.simpleFunc.memLp (c • f))).1
        have hae : (scf : PontryaginDual G → ℂ) =ᵐ[ν] fun ξ ↦ c • sf ξ :=
          Lp.simpleFunc.smul_toSimpleFunc c f
        ext v
        change (invQuantumFourier hm hirr hsq scf hscf1) v =
          c • (invQuantumFourier hm hirr hsq sf hsf1) v
        rw [invQuantumFourier_apply, invQuantumFourier_apply, ← integral_smul]
        refine integral_congr_ae ?_
        filter_upwards [hae] with ξ hξ
        rw [hξ]
        exact mul_smul c (sf ξ) (hm.dualOp ξ v) }
    1
    fun f ↦ by
      rw [one_mul]
      exact norm_invQuantumFourierSimple_le hm hirr hsq hp1 hp2 hpq f

omit [T2Space G] in
/-- **Reverse Operator Hausdorff--Young Contraction**
$\mathcal{F}_U^{-1} : L^p(\widehat{G}, \nu_U) \toL[\mathbb{C}] S_q(H)$ for $1 < p \le 2$ and
$1/p + 1/q = 1$, constructed by continuous linear extension from dense $L^p$ simple functions. -/
def invQuantumFourierLp {hU : IsContUnitaryProjectiveRep U m}
    (hm : hU.IsHeisenbergMultiplier) (hirr : IsTopIrreducible U)
    (hsq : IsSquareIntegrableProjRep U μ) {p q : ℝ} (hp1 : 1 < p) (hp2 : p ≤ 2)
    (hpq : p.HolderConjugate q) :
    have : Fact (1 ≤ ENNReal.ofReal p) := fact_one_le_ofReal hp1.le
    Lp ℂ (ENNReal.ofReal p) (hm.plancherelMeasure hirr hsq) →L[ℂ]
      SchattenEnd ℂ H q (one_le_of_le_two_holderConjugate hp1 hp2 hpq) :=
  have : Fact (1 ≤ ENNReal.ofReal p) := fact_one_le_ofReal hp1.le
  (invQuantumFourierSimpleCLM hm hirr hsq hp1 hp2 hpq).extend
    (Lp.simpleFunc.coeToLp (PontryaginDual G) ℂ ℂ)

omit [T2Space G] in
/-- The reverse operator Hausdorff--Young operator $\mathcal{F}_U^{-1} : L^p \toL S_q$ is a
contraction ($\|\mathcal{F}_U^{-1}\| \le 1$). -/
theorem norm_invQuantumFourierLp_le {hU : IsContUnitaryProjectiveRep U m}
    (hm : hU.IsHeisenbergMultiplier) (hirr : IsTopIrreducible U)
    (hsq : IsSquareIntegrableProjRep U μ) {p q : ℝ} (hp1 : 1 < p) (hp2 : p ≤ 2)
    (hpq : p.HolderConjugate q) :
    have : Fact (1 ≤ ENNReal.ofReal p) := fact_one_le_ofReal hp1.le
    ‖invQuantumFourierLp hm hirr hsq hp1 hp2 hpq‖ ≤ 1 := by
  have : Fact (1 ≤ ENNReal.ofReal p) := fact_one_le_ofReal hp1.le
  have h_le : ‖invQuantumFourierLp hm hirr hsq hp1 hp2 hpq‖ ≤
      (1 : ℝ≥0) * ‖invQuantumFourierSimpleCLM hm hirr hsq hp1 hp2 hpq‖ :=
    ContinuousLinearMap.opNorm_extend_le
      (invQuantumFourierSimpleCLM hm hirr hsq hp1 hp2 hpq)
      (Lp.simpleFunc.denseRange ENNReal.ofReal_ne_top)
      fun f ↦ by simp only [NNReal.coe_one, one_mul]; rfl
  rw [NNReal.coe_one, one_mul] at h_le
  exact h_le.trans (LinearMap.mkContinuous_norm_le _ zero_le_one _)

omit [T2Space G] in
/-- Pointwise reverse operator Hausdorff--Young inequality:
$\|\mathcal{F}_U^{-1}(f)\|_{S_q(H)} \le \|f\|_{L^p(\widehat{G}, \nu_U)}$. -/
theorem invQuantumFourierLp_apply_norm_le {hU : IsContUnitaryProjectiveRep U m}
    (hm : hU.IsHeisenbergMultiplier) (hirr : IsTopIrreducible U)
    (hsq : IsSquareIntegrableProjRep U μ) {p q : ℝ} (hp1 : 1 < p) (hp2 : p ≤ 2)
    (hpq : p.HolderConjugate q)
    (f : Lp ℂ (ENNReal.ofReal p) (hm.plancherelMeasure hirr hsq)) :
    have : Fact (1 ≤ ENNReal.ofReal p) := fact_one_le_ofReal hp1.le
    ‖invQuantumFourierLp hm hirr hsq hp1 hp2 hpq f‖ ≤ ‖f‖ := by
  have : Fact (1 ≤ ENNReal.ofReal p) := fact_one_le_ofReal hp1.le
  exact ((invQuantumFourierLp hm hirr hsq hp1 hp2 hpq).le_opNorm f).trans
    (mul_le_of_le_one_left (norm_nonneg f) (norm_invQuantumFourierLp_le hm hirr hsq hp1 hp2 hpq))

omit [T2Space G] in
/-- Compatibility of `invQuantumFourierLp` with the inverse Plancherel unitary operator on
$L^p(\widehat{G}, \nu_U) \cap L^2(\widehat{G}, \nu_U)$: if $f \in L^p$ and $g \in L^2$ agree
$\nu_U$-almost everywhere, then $\mathcal{F}_U^{-1}(f) = \mathcal{F}_U^{-1}(g)$ in
$\mathcal{B}(H)$. -/
theorem invQuantumFourierLp_eq_plancherel_symm {hU : IsContUnitaryProjectiveRep U m}
    (hm : hU.IsHeisenbergMultiplier) (hirr : IsTopIrreducible U)
    (hsq : IsSquareIntegrableProjRep U μ) {p q : ℝ} (hp1 : 1 < p) (hp2 : p ≤ 2)
    (hpq : p.HolderConjugate q)
    (f : Lp ℂ (ENNReal.ofReal p) (hm.plancherelMeasure hirr hsq))
    (g : Lp ℂ 2 (hm.plancherelMeasure hirr hsq))
    (hfg : (f : PontryaginDual G → ℂ) =ᵐ[hm.plancherelMeasure hirr hsq]
      (g : PontryaginDual G → ℂ)) :
    (invQuantumFourierLp hm hirr hsq hp1 hp2 hpq f).toContinuousLinearMap =
      ((quantumFourierPlancherel hm hirr hsq).symm g).toContinuousLinearMap := by
  let ν := hm.plancherelMeasure hirr hsq
  have : Fact (1 ≤ ENNReal.ofReal p) := fact_one_le_ofReal hp1.le
  have h_simple : ∀ s : Lp.simpleFunc ℂ (ENNReal.ofReal p) ν,
      (invQuantumFourierLp hm hirr hsq hp1 hp2 hpq
        (s : Lp ℂ (ENNReal.ofReal p) ν)).toContinuousLinearMap =
        ((quantumFourierPlancherel hm hirr hsq).symm
          ((simpleFunc_memLp_one_and_two hp1 (Lp.simpleFunc.toSimpleFunc s)
            (Lp.simpleFunc.memLp s)).2.toLp
              (Lp.simpleFunc.toSimpleFunc s))).toContinuousLinearMap := by
    intro s
    have hext : invQuantumFourierLp hm hirr hsq hp1 hp2 hpq (s : Lp ℂ (ENNReal.ofReal p) ν) =
        invQuantumFourierSimpleCLM hm hirr hsq hp1 hp2 hpq s :=
      ContinuousLinearMap.extend_eq (invQuantumFourierSimpleCLM hm hirr hsq hp1 hp2 hpq)
        (Lp.simpleFunc.denseRange ENNReal.ofReal_ne_top)
        Lp.simpleFunc.isUniformInducing s
    rw [hext]
    symm
    refine eq_invQuantumFourier_of_ae_eq hm hirr hsq _ _ ?_
    rw [(quantumFourierPlancherel hm hirr hsq).apply_symm_apply]
    exact (simpleFunc_memLp_one_and_two hp1 (Lp.simpleFunc.toSimpleFunc s)
      (Lp.simpleFunc.memLp s)).2.coeFn_toLp
  have hmeas : Measurable (f : PontryaginDual G → ℂ) := (Lp.stronglyMeasurable f).measurable
  let approx : ℕ → SimpleFunc (PontryaginDual G) ℂ := fun n ↦
    SimpleFunc.approxOn (f : PontryaginDual G → ℂ) hmeas
      (Set.range (f : PontryaginDual G → ℂ) ∪ {0}) 0 (Set.mem_union_right _ rfl) n
  have hmem_p : ∀ n, MemLp (approx n) (ENNReal.ofReal p) ν := fun n ↦
    SimpleFunc.memLp_approxOn_range hmeas (Lp.memLp f) n
  have hmem_2 : ∀ n, MemLp (approx n) 2 ν := fun n ↦
    SimpleFunc.memLp_approxOn_range hmeas ((Lp.memLp g).ae_eq hfg.symm) n
  let approxLp : ℕ → Lp.simpleFunc ℂ (ENNReal.ofReal p) ν := fun n ↦
    ⟨(hmem_p n).toLp (approx n), ⟨approx n, rfl⟩⟩
  have htend_p : Filter.Tendsto (fun n ↦ (approxLp n : Lp ℂ (ENNReal.ofReal p) ν))
      Filter.atTop (𝓝 f) := by
    convert SimpleFunc.tendsto_approxOn_range_Lp ENNReal.ofReal_ne_top hmeas (Lp.memLp f)
    rw [Lp.toLp_coeFn f (Lp.memLp f)]
  have htend_2 : Filter.Tendsto (fun n ↦ (hmem_2 n).toLp (approx n)) Filter.atTop (𝓝 g) := by
    have h1 : Filter.Tendsto (fun n ↦ (hmem_2 n).toLp (approx n)) Filter.atTop
        (𝓝 (((Lp.memLp g).ae_eq hfg.symm).toLp (f : PontryaginDual G → ℂ))) :=
      SimpleFunc.tendsto_approxOn_range_Lp (by norm_num) hmeas ((Lp.memLp g).ae_eq hfg.symm)
    have h2 : ((Lp.memLp g).ae_eq hfg.symm).toLp (f : PontryaginDual G → ℂ) = g := by
      apply Lp.ext
      filter_upwards [((Lp.memLp g).ae_eq hfg.symm).coeFn_toLp, hfg] with ξ h1' h2'
      rw [h1', h2']
    rwa [h2] at h1
  have hcont_q :
      Continuous fun A : SchattenEnd ℂ H q (one_le_of_le_two_holderConjugate hp1 hp2 hpq) ↦
        A.toContinuousLinearMap :=
    (LipschitzWith.of_dist_le_mul fun A B ↦ by
      rw [dist_eq_norm, dist_eq_norm, ← TauCeti.OperatorGauge.Carrier.toContinuousLinearMap_sub,
        NNReal.coe_one, one_mul]
      exact TauCeti.OperatorGauge.Carrier.norm_toContinuousLinearMap_le (A - B)).continuous
  have hcont_2 : Continuous fun A : SchattenEnd ℂ H 2 one_le_two ↦ A.toContinuousLinearMap :=
    (LipschitzWith.of_dist_le_mul fun A B ↦ by
      rw [dist_eq_norm, dist_eq_norm, ← TauCeti.OperatorGauge.Carrier.toContinuousLinearMap_sub,
        NNReal.coe_one, one_mul]
      exact TauCeti.OperatorGauge.Carrier.norm_toContinuousLinearMap_le (A - B)).continuous
  have h_lhs : Filter.Tendsto
      (fun n ↦ (invQuantumFourierLp hm hirr hsq hp1 hp2 hpq
        (approxLp n : Lp ℂ (ENNReal.ofReal p) ν)).toContinuousLinearMap)
      Filter.atTop
      (𝓝 (invQuantumFourierLp hm hirr hsq hp1 hp2 hpq f).toContinuousLinearMap) :=
    (hcont_q.comp (invQuantumFourierLp hm hirr hsq hp1 hp2 hpq).continuous).tendsto f
      |>.comp htend_p
  have h_rhs : Filter.Tendsto
      (fun n ↦ ((quantumFourierPlancherel hm hirr hsq).symm
        ((hmem_2 n).toLp (approx n))).toContinuousLinearMap)
      Filter.atTop
      (𝓝 ((quantumFourierPlancherel hm hirr hsq).symm g).toContinuousLinearMap) :=
    (hcont_2.comp (quantumFourierPlancherel hm hirr hsq).symm.continuous).tendsto g
      |>.comp htend_2
  have h_eq_n : ∀ n,
      (invQuantumFourierLp hm hirr hsq hp1 hp2 hpq
        (approxLp n : Lp ℂ (ENNReal.ofReal p) ν)).toContinuousLinearMap =
      ((quantumFourierPlancherel hm hirr hsq).symm
        ((hmem_2 n).toLp (approx n))).toContinuousLinearMap := by
    intro n
    rw [h_simple (approxLp n)]
    congr 2
    apply Lp.ext
    filter_upwards [(simpleFunc_memLp_one_and_two hp1
        (Lp.simpleFunc.toSimpleFunc (approxLp n))
        (Lp.simpleFunc.memLp _)).2.coeFn_toLp,
      Lp.simpleFunc.toSimpleFunc_eq_toFun (approxLp n),
      (hmem_p n).coeFn_toLp,
      (hmem_2 n).coeFn_toLp] with ξ h1 h2 h3 h4
    rw [h1, h2, h3, h4]
  exact tendsto_nhds_unique (h_lhs.congr h_eq_n) h_rhs

end ReverseHY

end QuantumHarmonic
