module

public import PaperLib.Analysis.Fourier.QuantumHarmonic.Moyal
public import PaperLib.Analysis.GammaRadonifying.SchattenSquareFunction
public import Mathlib.Topology.ContinuousMap.ZeroAtInfty
import Mathlib.MeasureTheory.Function.StronglyMeasurable.Lp
import TauCeti.Analysis.OperatorIdeal.ApproximationNumber.Schmidt
import TauCeti.MeasureTheory.Function.StronglyMeasurable.InnerRegular

/-!
# Quantum Fourier Transform, Riemann–Lebesgue Lemma, and Inverse Bochner Integral

Operator-valued Fourier analysis on a locally compact Hausdorff abelian phase space $G$ equipped
with a strongly continuous, topologically irreducible, square-integrable unitary projective
representation $U : G \to \mathcal{U}(H)$ whose multiplier $m$ is a Heisenberg multiplier, with
canonical Plancherel–Weyl dual Haar measure $\nu_U = (\Phi_\sigma)_*(d_U\mu)$ on $\widehat{G}$ and
dual unitary family $U_\xi = U_{\Phi_\sigma^{-1}(\xi)}$.

## Main declarations

* `QuantumHarmonic.quantumFourierOfCLM`, `QuantumHarmonic.quantumFourierOfTraceClass`,
  `QuantumHarmonic.quantumFourierOfCLM_rankOne`,
  `QuantumHarmonic.norm_quantumFourierOfTraceClass_le`: the quantum Fourier transform
  $\mathcal{F}_U(T)(\xi) = \mathrm{tr}(T U_\xi^*)$ for trace-class operators $T \in S_1(H)$,
  rank-one evaluation $\mathcal{F}_U(|\alpha\rangle\langle\beta|)(\xi) =
  \langle U_\xi\beta, \alpha \rangle$, and the $L^\infty$ contraction bound
  $|\mathcal{F}_U(T)(\xi)| \le \|T\|_{S_1(H)}$.
* `QuantumHarmonic.continuous_quantumFourierOfTraceClass`,
  `QuantumHarmonic.tendsto_cocompact_quantumFourierOfTraceClass`,
  `QuantumHarmonic.quantumFourierC0`, `QuantumHarmonic.norm_quantumFourierC0_le`: the **Operator
  Riemann–Lebesgue Lemma** $\mathcal{F}_U(T) \in C_0(\widehat{G})$ with
  $\|\mathcal{F}_U(T)\|_\infty \le \|T\|_{S_1(H)}$ for all $T \in S_1(H)$.
* `QuantumHarmonic.integrable_smul_dualOp_apply`, `QuantumHarmonic.invQuantumFourier`,
  `QuantumHarmonic.invQuantumFourier_apply`, `QuantumHarmonic.norm_invQuantumFourier_le`: the
  strong operator Bochner integral $\mathcal{F}_U^{-1}(f)\eta = \int_{\widehat{G}} f(\xi)
  U_\xi\eta\,d\nu_U(\xi)$ for $f \in L^1(\widehat{G}, \nu_U)$ with
  $\|\mathcal{F}_U^{-1}(f)\|_{\mathrm{op}} \le \|f\|_{L^1(\widehat{G}, \nu_U)}$.

## References

* Anaté K. Lakmon, Yaogan Mensah, *On quantum Sobolev spaces consisting of Hilbert-Schmidt
  operators*, arXiv:2509.16575 (2025) (source licensed under CC BY 4.0).
-/

public section
noncomputable section

open Filter InnerProductSpace MeasureTheory Set Topology ZeroAtInftyContinuousMap
open TauCeti (IsSchatten SchattenEnd SchattenSpace)
open scoped BigOperators BoundedContinuousFunction ENNReal InnerProductSpace NNReal Pointwise
  QuantumHarmonic

namespace QuantumHarmonic

/-! ### Quantum Fourier Transform on Trace-Class Operators -/

section TraceClassQFT

variable {G H : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H]
  {U : G → H →L[ℂ] H} {m : G → G → Circle} {hU : IsContUnitaryProjectiveRep U m}

/-- Pointwise quantum Fourier transform $\mathcal{F}_U(T)(\xi) = \mathrm{tr}(T U_\xi^*)$ of a
bounded linear operator `T : H →L[ℂ] H` at `ξ : PontryaginDual G`. -/
def quantumFourierOfCLM (hm : hU.IsHeisenbergMultiplier) (T : H →L[ℂ] H)
    (ξ : PontryaginDual G) : ℂ :=
  (T.comp (star (hm.dualOp ξ))).operatorTrace

/-- Definitional unfolding of `quantumFourierOfCLM`. -/
theorem quantumFourierOfCLM_def (hm : hU.IsHeisenbergMultiplier) (T : H →L[ℂ] H)
    (ξ : PontryaginDual G) :
    quantumFourierOfCLM hm T ξ = (T.comp (star (hm.dualOp ξ))).operatorTrace := by rfl

/-- Pointwise quantum Fourier transform $\mathcal{F}_U(T) : \widehat{G} \to \mathbb{C}$ of a
trace-class operator `T : SchattenEnd ℂ H 1 le_rfl`. -/
def quantumFourierOfTraceClass (hm : hU.IsHeisenbergMultiplier)
    (T : SchattenEnd ℂ H 1 le_rfl) (ξ : PontryaginDual G) : ℂ :=
  quantumFourierOfCLM hm T.toContinuousLinearMap ξ

/-- Definitional unfolding of `quantumFourierOfTraceClass`. -/
theorem quantumFourierOfTraceClass_def (hm : hU.IsHeisenbergMultiplier)
    (T : SchattenEnd ℂ H 1 le_rfl) (ξ : PontryaginDual G) :
    quantumFourierOfTraceClass hm T ξ =
      (T.toContinuousLinearMap.comp (star (hm.dualOp ξ))).operatorTrace := by rfl

/-- Evaluation of `quantumFourierOfCLM` on a rank-one operator `rankOne ℂ α β`:
$\mathcal{F}_U(|\alpha\rangle\langle\beta|)(\xi) = \langle U_\xi \beta, \alpha \rangle$. -/
@[simp, grind =]
theorem quantumFourierOfCLM_rankOne (hm : hU.IsHeisenbergMultiplier) (α β : H)
    (ξ : PontryaginDual G) :
    quantumFourierOfCLM hm (rankOne ℂ α β) ξ = ⟪hm.dualOp ξ β, α⟫_ℂ := by
  have hcomp : (rankOne ℂ α β).comp (star (hm.dualOp ξ)) =
      rankOne ℂ α (hm.dualOp ξ β) := by
    ext x
    simp only [ContinuousLinearMap.comp_apply, rankOne_apply]
    rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right]
  rw [quantumFourierOfCLM_def, hcomp, ContinuousLinearMap.operatorTrace_rankOne]

/-- Evaluation of `quantumFourierOfTraceClass` on `SchattenSpace.rankOne 1 le_rfl α β`
($x \mapsto \langle \alpha, x \rangle \beta$):
$\mathcal{F}_U(\langle \alpha, \cdot \rangle \beta)(\xi) = \langle U_\xi \alpha, \beta \rangle$. -/
@[simp]
theorem quantumFourierOfTraceClass_rankOne (hm : hU.IsHeisenbergMultiplier) (α β : H)
    (ξ : PontryaginDual G) :
    quantumFourierOfTraceClass hm (SchattenSpace.rankOne 1 le_rfl α β) ξ =
      ⟪hm.dualOp ξ α, β⟫_ℂ := by
  rw [quantumFourierOfTraceClass, SchattenSpace.toContinuousLinearMap_rankOne, ← rankOne_def,
    quantumFourierOfCLM_rankOne]

/-- Zero evaluation of `quantumFourierOfTraceClass`. -/
@[simp]
theorem quantumFourierOfTraceClass_zero (hm : hU.IsHeisenbergMultiplier)
    (ξ : PontryaginDual G) :
    quantumFourierOfTraceClass hm (0 : SchattenEnd ℂ H 1 le_rfl) ξ = 0 := by
  simp [quantumFourierOfTraceClass_def]

/-- Additivity of `quantumFourierOfTraceClass` in `T`. -/
@[simp]
theorem quantumFourierOfTraceClass_add (hm : hU.IsHeisenbergMultiplier)
    (S T : SchattenEnd ℂ H 1 le_rfl) (ξ : PontryaginDual G) :
    quantumFourierOfTraceClass hm (S + T) ξ =
      quantumFourierOfTraceClass hm S ξ + quantumFourierOfTraceClass hm T ξ := by
  have hS : S.toContinuousLinearMap ∈
      ((TauCeti.OperatorIdealFamily.traceClass ℂ).operatorGauge H H).finiteSubmodule := by
    rw [← TauCeti.OperatorIdealFamily.schatten_one]; exact S.mem_finiteSubmodule
  have hT : T.toContinuousLinearMap ∈
      ((TauCeti.OperatorIdealFamily.traceClass ℂ).operatorGauge H H).finiteSubmodule := by
    rw [← TauCeti.OperatorIdealFamily.schatten_one]; exact T.mem_finiteSubmodule
  rw [quantumFourierOfTraceClass_def, quantumFourierOfTraceClass_def,
    quantumFourierOfTraceClass_def, TauCeti.OperatorGauge.Carrier.toContinuousLinearMap_add,
    ContinuousLinearMap.add_comp]
  exact ContinuousLinearMap.operatorTrace_add_of_mem_traceClass
    (TauCeti.OperatorIdealFamily.comp_right_mem_finiteSubmodule hS _)
    (TauCeti.OperatorIdealFamily.comp_right_mem_finiteSubmodule hT _)

/-- Scalar homogeneity of `quantumFourierOfTraceClass` in `T`. -/
@[simp]
theorem quantumFourierOfTraceClass_smul (hm : hU.IsHeisenbergMultiplier) (c : ℂ)
    (T : SchattenEnd ℂ H 1 le_rfl) (ξ : PontryaginDual G) :
    quantumFourierOfTraceClass hm (c • T) ξ = c * quantumFourierOfTraceClass hm T ξ := by
  rw [quantumFourierOfTraceClass_def, quantumFourierOfTraceClass_def,
    TauCeti.OperatorGauge.Carrier.toContinuousLinearMap_smul, ContinuousLinearMap.smul_comp,
    ContinuousLinearMap.operatorTrace_smul]

/-- Negation of `quantumFourierOfTraceClass` in `T`. -/
@[simp]
theorem quantumFourierOfTraceClass_neg (hm : hU.IsHeisenbergMultiplier)
    (T : SchattenEnd ℂ H 1 le_rfl) (ξ : PontryaginDual G) :
    quantumFourierOfTraceClass hm (-T) ξ = -quantumFourierOfTraceClass hm T ξ := by
  have h := quantumFourierOfTraceClass_smul hm (-1 : ℂ) T ξ
  simpa using h

/-- Subtraction of `quantumFourierOfTraceClass` in `T`. -/
@[simp]
theorem quantumFourierOfTraceClass_sub (hm : hU.IsHeisenbergMultiplier)
    (S T : SchattenEnd ℂ H 1 le_rfl) (ξ : PontryaginDual G) :
    quantumFourierOfTraceClass hm (S - T) ξ =
      quantumFourierOfTraceClass hm S ξ - quantumFourierOfTraceClass hm T ξ := by
  rw [sub_eq_add_neg, quantumFourierOfTraceClass_add, quantumFourierOfTraceClass_neg,
    sub_eq_add_neg]

/-- Finite-sum linearity of `quantumFourierOfTraceClass`. -/
theorem quantumFourierOfTraceClass_sum {ι : Type*} (hm : hU.IsHeisenbergMultiplier)
    (s : Finset ι) (f : ι → SchattenEnd ℂ H 1 le_rfl) (ξ : PontryaginDual G) :
    quantumFourierOfTraceClass hm (∑ i ∈ s, f i) ξ =
      ∑ i ∈ s, quantumFourierOfTraceClass hm (f i) ξ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

/-- Pointwise bound $|\mathcal{F}_U(T)(\xi)| \le \|T\|_{S_1(H)}$ for every trace-class operator
$T \in S_1(H)$ and every $\xi \in \widehat{G}$. -/
theorem norm_quantumFourierOfTraceClass_le (hm : hU.IsHeisenbergMultiplier)
    (T : SchattenEnd ℂ H 1 le_rfl) (ξ : PontryaginDual G) :
    ‖quantumFourierOfTraceClass hm T ξ‖ ≤ ‖T‖ := by
  have hT_lt : T.toContinuousLinearMap.nuclearENorm < ∞ := by
    rw [← TauCeti.OperatorIdealFamily.gauge_traceClass,
      ← TauCeti.OperatorIdealFamily.schatten_one]
    simpa [TauCeti.OperatorIdealFamily.operatorGauge_apply] using
      TauCeti.OperatorGauge.mem_finiteSubmodule.mp T.mem_finiteSubmodule
  have hcomm : (T.toContinuousLinearMap.comp (star (hm.dualOp ξ))).operatorTrace =
      ((ContinuousLinearMap.adjoint (hm.dualOp ξ)).comp T.toContinuousLinearMap).operatorTrace := by
    rw [← ContinuousLinearMap.star_eq_adjoint]
    exact (ContinuousLinearMap.operatorTrace_comp_comm hT_lt (star (hm.dualOp ξ))).symm
  rw [quantumFourierOfTraceClass_def, hcomm]
  calc ‖((ContinuousLinearMap.adjoint (hm.dualOp ξ)).comp
          T.toContinuousLinearMap).operatorTrace‖
      ≤ ‖hm.dualOp ξ‖ *
          ((TauCeti.OperatorIdealFamily.schatten ℂ 1 le_rfl).gauge
            T.toContinuousLinearMap).toReal :=
        TauCeti.norm_operatorTrace_adjoint_comp_le_opNorm_mul (hm.dualOp ξ) T.mem_finiteSubmodule
    _ = ‖T‖ := by rw [hm.opNorm_dualOp_eq_one, one_mul, SchattenSpace.norm_def]

/-! ### Finite-Rank Approximation Helper and Continuity -/

omit [Nontrivial H] in
/-- Finite-rank approximation in Schatten $p$-norm ($1 \le p < \infty$): every $A \in S_p(H)$ can be
approximated arbitrarily closely in $\|\cdot\|_{S_p}$ by a finite sum of rank-one operators. -/
theorem exists_finset_sum_rankOne_norm_sub_lt {p : ℝ} {hp : 1 ≤ p}
    (A : SchattenEnd ℂ H p hp) {ε : ℝ} (hε : 0 < ε) :
    ∃ (n : ℕ) (α β : Fin n → H),
      ‖A - ∑ i : Fin n, SchattenSpace.rankOne p hp (α i) (β i)‖ < ε := by
  classical
  obtain ⟨R, hR_fin, hR_lt⟩ := A.exists_finiteRank_norm_sub_lt hε
  have hRc : IsCompactOperator R.toContinuousLinearMap :=
    LinearMap.HasFiniteRange.isCompactOperator (Module.Finite.iff_fg.mp hR_fin)
  obtain ⟨ι, e, f, σ, -, he, hf, hσ_pos, -, hsum, -⟩ :=
    IsCompactOperator.exists_orthonormal_hasSum_rankOne hRc
  have hfin_ι : Finite ι := by
    let f' : ι → LinearMap.range (R.toContinuousLinearMap : H →ₗ[ℂ] H) := fun i ↦
      ⟨f i, ⟨((σ i)⁻¹ : ℂ) • e i, by
        have hRe : R.toContinuousLinearMap (e i) = (σ i : ℂ) • f i :=
          (hsum.mapL (ContinuousLinearMap.apply ℂ H (e i))).unique
            ((hasSum_ite_eq i ((σ i : ℂ) • f i)).congr_fun fun j ↦ by
              by_cases hji : j = i
              · subst hji; simp [rankOne_apply, inner_self_eq_norm_sq_to_K, he.1 j]
              · simp [hji, rankOne_apply, he.2 hji])
        change R.toContinuousLinearMap (((σ i)⁻¹ : ℂ) • e i) = f i
        rw [map_smul, hRe, smul_smul,
          inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr (hσ_pos i).ne'), one_smul]⟩⟩
    exact (LinearIndependent.of_comp (v := f')
      (LinearMap.range (R.toContinuousLinearMap : H →ₗ[ℂ] H)).subtype
      hf.linearIndependent).finite
  cases nonempty_fintype ι
  let eqv := Fintype.equivFin ι
  have hR_eq : R = ∑ i : Fin (Fintype.card ι),
      SchattenSpace.rankOne p hp
        (e (eqv.symm i)) ((σ (eqv.symm i) : ℂ) • f (eqv.symm i)) := by
    ext x
    rw [hsum.unique (hasSum_fintype _), ← Equiv.sum_comp eqv.symm]
    induction (Finset.univ : Finset (Fin (Fintype.card ι))) using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      simp only [Finset.sum_insert ha, TauCeti.OperatorGauge.Carrier.toContinuousLinearMap_add,
        _root_.add_apply, SchattenSpace.toContinuousLinearMap_rankOne, ← rankOne_def,
        rankOne_apply, FunLike.coe_smul, Pi.smul_apply, ih]
      congr 1
      rw [smul_comm]
      rfl
  exact ⟨Fintype.card ι, fun i ↦ e (eqv.symm i),
    fun i ↦ (σ (eqv.symm i) : ℂ) • f (eqv.symm i), hR_eq ▸ hR_lt⟩

/-- Continuity of $\mathcal{F}_U(T)$ on `PontryaginDual G` for every trace-class operator
$T \in S_1(H)$. -/
theorem continuous_quantumFourierOfTraceClass (hm : hU.IsHeisenbergMultiplier)
    (T : SchattenEnd ℂ H 1 le_rfl) :
    Continuous (quantumFourierOfTraceClass hm T) := by
  rw [continuous_iff_continuousAt]
  intro ξ₀
  rw [ContinuousAt, Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨n, α, β, hR_lt⟩ := exists_finset_sum_rankOne_norm_sub_lt T (by positivity : 0 < ε / 3)
  let R : SchattenEnd ℂ H 1 le_rfl :=
    ∑ i : Fin n, SchattenSpace.rankOne 1 le_rfl (α i) (β i)
  have hR_cont : Continuous (quantumFourierOfTraceClass hm R) := by
    have hfun : quantumFourierOfTraceClass hm R =
        fun ξ ↦ ∑ i : Fin n, ⟪hm.dualOp ξ (α i), β i⟫_ℂ := by
      ext ξ
      simp [R, quantumFourierOfTraceClass_sum]
    rw [hfun]
    induction (Finset.univ : Finset (Fin n)) using Finset.induction_on with
    | empty => simpa using continuous_const
    | insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      exact ((hm.continuous_dualOp_apply (α a)).inner continuous_const).add ih
  have hdiff_bound : ∀ η : PontryaginDual G,
      ‖quantumFourierOfTraceClass hm T η - quantumFourierOfTraceClass hm R η‖ ≤ ‖T - R‖ := by
    intro η
    rw [← quantumFourierOfTraceClass_sub]
    exact norm_quantumFourierOfTraceClass_le hm (T - R) η
  filter_upwards [Metric.tendsto_nhds.mp hR_cont.continuousAt (ε / 3) (by positivity)] with ξ hξ
  calc dist (quantumFourierOfTraceClass hm T ξ) (quantumFourierOfTraceClass hm T ξ₀)
      = ‖quantumFourierOfTraceClass hm T ξ - quantumFourierOfTraceClass hm T ξ₀‖ := dist_eq_norm _ _
    _ ≤ ‖quantumFourierOfTraceClass hm T ξ - quantumFourierOfTraceClass hm R ξ‖ +
          (‖quantumFourierOfTraceClass hm R ξ - quantumFourierOfTraceClass hm R ξ₀‖ +
            ‖quantumFourierOfTraceClass hm R ξ₀ - quantumFourierOfTraceClass hm T ξ₀‖) := by
        have htri : quantumFourierOfTraceClass hm T ξ - quantumFourierOfTraceClass hm T ξ₀ =
            (quantumFourierOfTraceClass hm T ξ - quantumFourierOfTraceClass hm R ξ) +
              ((quantumFourierOfTraceClass hm R ξ - quantumFourierOfTraceClass hm R ξ₀) +
                (quantumFourierOfTraceClass hm R ξ₀ - quantumFourierOfTraceClass hm T ξ₀)) := by
          ring
        rw [htri]
        exact (norm_add_le _ _).trans (add_le_add_right (norm_add_le _ _) _)
    _ < ε / 3 + (ε / 3 + ε / 3) := by
        have h1 :
            ‖quantumFourierOfTraceClass hm T ξ - quantumFourierOfTraceClass hm R ξ‖ < ε / 3 :=
          (hdiff_bound ξ).trans_lt hR_lt
        have h2 :
            ‖quantumFourierOfTraceClass hm R ξ - quantumFourierOfTraceClass hm R ξ₀‖ < ε / 3 :=
          by simpa [dist_eq_norm] using hξ
        have h3 : ‖quantumFourierOfTraceClass hm R ξ₀ - quantumFourierOfTraceClass hm T ξ₀‖ <
            ε / 3 := by
          rw [norm_sub_rev]; exact (hdiff_bound ξ₀).trans_lt hR_lt
        linarith
    _ = ε := by ring

end TraceClassQFT

/-! ### Operator Riemann–Lebesgue Lemma -/

section RiemannLebesgue

variable {G H : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
  [T2Space G] [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G]
  {μ : Measure G} [μ.IsHaarMeasure] [μ.Regular]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H]
  {U : G → H →L[ℂ] H} {m : G → G → Circle}

omit [IsTopologicalGroup G] [LocallyCompactSpace G] in
private lemma exists_isCompact_compl_integral_lt {g : G → ℝ} (hg_cont : Continuous g)
    (hg_nonneg : ∀ z, 0 ≤ g z) {M : ℝ} (hg_bdd : ∀ z, g z ≤ M) (hM : 0 < M)
    (hg_int : Integrable g μ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ K₀ : Set G, IsCompact K₀ ∧ ∫ z in K₀ᶜ, g z ∂μ < δ := by
  let B : ℕ → Set G := fun n ↦ {z : G | ((n + 1 : ℝ))⁻¹ ≤ g z}
  have hB_meas : ∀ n, MeasurableSet (B n) := fun n ↦
    (isClosed_le continuous_const hg_cont).measurableSet
  have hB_fin : ∀ n, μ (B n) < ∞ := by
    intro n
    have hc : 0 < ((n + 1 : ℝ))⁻¹ := by positivity
    have hmul : ENNReal.ofReal ((n + 1 : ℝ))⁻¹ * μ (B n) ≤ ∫⁻ z, ‖g z‖ₑ ∂μ := by
      calc ENNReal.ofReal ((n + 1 : ℝ))⁻¹ * μ (B n)
          = ∫⁻ _ in B n, ENNReal.ofReal ((n + 1 : ℝ))⁻¹ ∂μ := by rw [setLIntegral_const]
        _ ≤ ∫⁻ z in B n, ‖g z‖ₑ ∂μ := by
              refine setLIntegral_mono' (hB_meas n) fun z hz ↦ ?_
              rw [← ofReal_norm, Real.norm_of_nonneg (hg_nonneg z)]
              exact ENNReal.ofReal_le_ofReal hz
        _ ≤ ∫⁻ z, ‖g z‖ₑ ∂μ := setLIntegral_le_lintegral _ _
    have hlt : ∫⁻ z, ‖g z‖ₑ ∂μ < ∞ := hg_int.2
    have hne : μ (B n) ≠ ∞ := by
      intro hinf
      rw [hinf, ENNReal.mul_top (ENNReal.ofReal_pos.mpr hc).ne'] at hmul
      exact not_lt_of_ge hmul hlt
    exact lt_top_iff_ne_top.mpr hne
  have htend : Tendsto (fun n : ℕ ↦ ∫ z, (B n)ᶜ.indicator g z ∂μ) atTop (𝓝 0) := by
    rw [show (0 : ℝ) = ∫ _ : G, (0 : ℝ) ∂μ by simp]
    refine tendsto_integral_of_dominated_convergence (fun z ↦ g z)
      (fun n ↦ hg_int.aestronglyMeasurable.indicator (hB_meas n).compl)
      hg_int
      (fun n ↦ Filter.Eventually.of_forall fun z ↦ by
        rw [Real.norm_of_nonneg (Set.indicator_nonneg (fun w _ ↦ hg_nonneg w) z)]
        exact Set.indicator_le_self' (fun w _ ↦ hg_nonneg w) z)
      (Filter.Eventually.of_forall fun z ↦ ?_)
    by_cases hgz : g z = 0
    · have hmem : ∀ n : ℕ, z ∈ (B n)ᶜ := fun n ↦ by
        simp only [B, Set.mem_compl_iff]
        intro hle
        change ((n + 1 : ℝ))⁻¹ ≤ g z at hle
        rw [hgz] at hle
        exact not_le.mpr (by positivity : (0 : ℝ) < ((n + 1 : ℝ))⁻¹) hle
      simp_rw [Set.indicator_of_mem (hmem _), hgz]
      exact tendsto_const_nhds
    · have hpos : 0 < g z := lt_of_le_of_ne (hg_nonneg z) (Ne.symm hgz)
      obtain ⟨N, hN⟩ := exists_nat_gt (g z)⁻¹
      refine tendsto_atTop_of_eventually_const (i₀ := N) fun n hn ↦ ?_
      have hz_in : z ∈ B n := by
        change ((n + 1 : ℝ))⁻¹ ≤ g z
        rw [inv_le_comm₀ (by positivity) hpos]
        have : (N : ℝ) ≤ n + 1 := by exact_mod_cast Nat.le_succ_of_le hn
        linarith
      simp [hz_in]
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp htend (δ / 2) (half_pos hδ)
  have hBN_compl : ∫ z in (B N)ᶜ, g z ∂μ < δ / 2 := by
    have h1 := hN N le_rfl
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun z ↦
      Set.indicator_nonneg (fun w _ ↦ hg_nonneg w) z),
      integral_indicator (hB_meas N).compl] at h1
    exact h1
  let ε' : ENNReal := ENNReal.ofReal (δ / (4 * M))
  have hε'_pos : 0 < ε' := ENNReal.ofReal_pos.mpr (by positivity)
  obtain ⟨K₀, hK₀_sub, hK₀_comp, hK₀_diff⟩ :=
    (hB_meas N).exists_isCompact_lt_add (hB_fin N).ne hε'_pos.ne'
  refine ⟨K₀, hK₀_comp, ?_⟩
  have hsplit : K₀ᶜ = (B N \ K₀) ∪ (B N)ᶜ := by
    ext z
    simp only [Set.mem_compl_iff, Set.mem_sdiff, Set.mem_union]
    tauto
  have hdisj : Disjoint (B N \ K₀) (B N)ᶜ :=
    Set.disjoint_left.mpr fun _ hz hB ↦ hB hz.1
  rw [hsplit, setIntegral_union hdisj (hB_meas N).compl
    hg_int.integrableOn hg_int.integrableOn]
  have hdiff_meas : μ (B N \ K₀) ≤ ε' := by
    rw [measure_sdiff hK₀_sub hK₀_comp.nullMeasurableSet hK₀_comp.measure_lt_top.ne]
    exact tsub_le_iff_left.mpr hK₀_diff.le
  have hdiff_lt_top : μ (B N \ K₀) < ∞ := hdiff_meas.trans_lt ENNReal.ofReal_lt_top
  have hdiff_int : ∫ z in B N \ K₀, g z ∂μ < δ / 2 := by
    calc ∫ z in B N \ K₀, g z ∂μ
        ≤ ∫ _ in B N \ K₀, M ∂μ :=
          setIntegral_mono_on hg_int.integrableOn
            (integrableOn_const (hs := hdiff_lt_top.ne) (hC := ENNReal.coe_ne_top))
            ((hB_meas N).diff hK₀_comp.measurableSet) fun z _ ↦ hg_bdd z
      _ = (μ (B N \ K₀)).toReal * M := by rw [setIntegral_const, smul_eq_mul, Measure.real_def]
      _ ≤ (δ / (4 * M)) * M := by
          refine mul_le_mul_of_nonneg_right ?_ hM.le
          have := ENNReal.toReal_mono ENNReal.ofReal_ne_top hdiff_meas
          rwa [ENNReal.toReal_ofReal (by positivity)] at this
      _ = δ / 4 := by field_simp [hM.ne']
      _ < δ / 2 := by linarith
  linarith

omit [IsTopologicalGroup G] [LocallyCompactSpace G] [μ.Regular] in
private lemma setIntegral_le_sqrt_measure_mul_sqrt_sq {K : Set G} (hK : IsCompact K)
    {f : G → ℝ} (hf_cont : Continuous f) :
    ∫ y in K, f y ∂μ ≤
      Real.sqrt ((μ K).toReal) * Real.sqrt (∫ y in K, f y ^ 2 ∂μ) := by
  have hs : MeasurableSet K := hK.measurableSet
  have hs_lt : μ K < ∞ := hK.measure_lt_top
  have hf_int : IntegrableOn f K μ := hf_cont.continuousOn.integrableOn_compact hK
  have hf2_int : IntegrableOn (fun y ↦ f y ^ 2) K μ :=
    (hf_cont.pow 2).continuousOn.integrableOn_compact hK
  rcases eq_or_ne (μ K) 0 with h0 | hne
  · simp [h0]
  have hs_pos : 0 < (μ K).toReal := ENNReal.toReal_pos hne hs_lt.ne
  set I₂ : ℝ := ∫ y in K, f y ^ 2 ∂μ
  have hI₂_nn : 0 ≤ I₂ := setIntegral_nonneg hs fun y _ ↦ sq_nonneg _
  set t : ℝ := Real.sqrt (I₂ / (μ K).toReal)
  have ht_nn : 0 ≤ t := Real.sqrt_nonneg _
  have ht_sq : t ^ 2 = I₂ / (μ K).toReal := Real.sq_sqrt (div_nonneg hI₂_nn hs_pos.le)
  have hquad : 0 ≤ ∫ y in K, (f y - t) ^ 2 ∂μ := setIntegral_nonneg hs fun y _ ↦ sq_nonneg _
  have hexp : ∫ y in K, (f y - t) ^ 2 ∂μ =
      I₂ - 2 * t * (∫ y in K, f y ∂μ) + (μ K).toReal * t ^ 2 := by
    have hfun : (fun y ↦ (f y - t) ^ 2) = fun y ↦ (f y ^ 2 - 2 * t * f y) + t ^ 2 := by
      ext y; ring
    have h_sub_int : IntegrableOn (fun y ↦ f y ^ 2 - 2 * t * f y) K μ :=
      hf2_int.sub (hf_int.const_mul (2 * t))
    rw [hfun,
      integral_add h_sub_int (integrableOn_const (hs := hs_lt.ne) (hC := ENNReal.coe_ne_top)),
      integral_sub hf2_int (hf_int.const_mul (2 * t)),
      integral_const_mul, setIntegral_const, smul_eq_mul, Measure.real_def]
  have ht_mul_le : t * (∫ y in K, f y ∂μ) ≤ I₂ := by
    have h1 : (μ K).toReal * t ^ 2 = I₂ := by rw [ht_sq, mul_div_cancel₀ _ hs_pos.ne']
    linarith
  rcases eq_or_lt_of_le ht_nn with ht0 | ht_pos
  · have hI₂_zero : I₂ = 0 := by
      have : t ^ 2 = 0 := by rw [← ht0]; norm_num
      rw [ht_sq, div_eq_zero_iff] at this
      exact this.resolve_right hs_pos.ne'
    have hf_ae_zero : f =ᵐ[μ.restrict K] 0 := by
      have h0_eq : ∫ y in K, f y ^ 2 ∂μ = 0 := hI₂_zero
      rw [integral_eq_zero_iff_of_nonneg_ae
        (Filter.Eventually.of_forall fun y ↦ sq_nonneg (f y)) hf2_int] at h0_eq
      filter_upwards [h0_eq] with y hy
      exact sq_eq_zero_iff.mp hy
    have hint0 : ∫ y in K, f y ∂μ = 0 := integral_eq_zero_of_ae hf_ae_zero
    rw [hint0]
    positivity
  · have hdiv : ∫ y in K, f y ∂μ ≤ I₂ / t := (le_div_iff₀' ht_pos).mpr ht_mul_le
    calc ∫ y in K, f y ∂μ ≤ I₂ / t := hdiv
      _ = Real.sqrt ((μ K).toReal) * Real.sqrt I₂ := by
          have hI₂_pos : 0 < I₂ := by
            by_contra hle
            have h0 : I₂ = 0 := le_antisymm (not_lt.mp hle) hI₂_nn
            simp [t, h0] at ht_pos
          dsimp only [t]
          calc I₂ / Real.sqrt (I₂ / (μ K).toReal)
              = (Real.sqrt I₂ * Real.sqrt I₂) * Real.sqrt ((μ K).toReal) / Real.sqrt I₂ := by
                  rw [Real.mul_self_sqrt hI₂_nn, Real.sqrt_div hI₂_nn, div_div_eq_mul_div]
            _ = Real.sqrt ((μ K).toReal) * Real.sqrt I₂ := by
                  rw [mul_assoc, mul_div_cancel_left₀ _ (Real.sqrt_ne_zero'.mpr hI₂_pos), mul_comm]

omit [Nontrivial H] in
private lemma tendsto_cocompact_inner_map (hU : IsContUnitaryProjectiveRep U m)
    (hirr : IsTopIrreducible U) (hsq : IsSquareIntegrableProjRep U μ) (α β : H) :
    Tendsto (fun x : G ↦ ⟪U x β, α⟫_ℂ) (cocompact G) (𝓝 0) := by
  by_cases hα : α = 0
  · subst hα; simp only [inner_zero_right]; exact tendsto_const_nhds
  by_cases hβ : β = 0
  · subst hβ; simp only [map_zero, inner_zero_left]; exact tendsto_const_nhds
  have hα_pos : 0 < ‖α‖ := norm_pos_iff.mpr hα
  have hβ_pos : 0 < ‖β‖ := norm_pos_iff.mpr hβ
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨W, hW_comp, hW_nhds⟩ := exists_compact_mem_nhds (1 : G)
  have hW_ball : ∀ᶠ y in 𝓝 (1 : G), ‖U y β - β‖ < ε / (2 * ‖α‖) := by
    have hcont : ContinuousAt (fun x : G ↦ U x β) 1 := (hU.continuous_apply β).continuousAt
    rw [ContinuousAt, hU.map_one, one_apply_eq_self] at hcont
    simpa [dist_eq_norm] using Metric.tendsto_nhds.mp hcont (ε / (2 * ‖α‖)) (by positivity)
  let W₁ : Set G := W ∩ {y : G | ‖U y β - β‖ < ε / (2 * ‖α‖)}
  obtain ⟨V, hVW₁, hV_open, h1V⟩ := mem_nhds_iff.mp (Filter.inter_mem hW_nhds hW_ball)
  let K_W : Set G := closure V
  have hKW_sub : K_W ⊆ W :=
    closure_minimal (hVW₁.trans Set.inter_subset_left) hW_comp.isClosed
  have hKW_comp : IsCompact K_W := hW_comp.of_isClosed_subset isClosed_closure hKW_sub
  have hKW_pos : 0 < μ K_W :=
    (hV_open.measure_pos μ ⟨1, h1V⟩).trans_le (measure_mono subset_closure)
  have hKW_lt_top : μ K_W < ∞ := hKW_comp.measure_lt_top
  have hKW_toReal_pos : 0 < (μ K_W).toReal := ENNReal.toReal_pos hKW_pos.ne' hKW_lt_top.ne
  have hKW_bound : ∀ y ∈ K_W, ‖U y β - β‖ ≤ ε / (2 * ‖α‖) := by
    intro y hy
    have hcont : Continuous fun z : G ↦ ‖U z β - β‖ :=
      ((hU.continuous_apply β).sub continuous_const).norm
    exact (isClosed_le hcont continuous_const).closure_subset_iff.mpr
      (fun z hz ↦ (hVW₁ hz).2.le) hy
  have hint_sq : Integrable (fun z : G ↦ ‖⟪U z β, α⟫_ℂ‖ ^ 2) μ := by
    have hmem := hU.memLp_inner_map_two hirr hsq β α
    simpa [Real.rpow_two] using
      hmem.integrable_norm_rpow two_ne_zero ENNReal.ofNat_ne_top
  have hg_cont : Continuous fun z : G ↦ ‖⟪U z β, α⟫_ℂ‖ ^ 2 :=
    ((hU.continuous_inner_map β α).norm).pow 2
  have hM_pos : 0 < (‖β‖ * ‖α‖) ^ 2 := by positivity
  have hg_bdd : ∀ z : G, ‖⟪U z β, α⟫_ℂ‖ ^ 2 ≤ (‖β‖ * ‖α‖) ^ 2 := by
    intro z
    have hb : ‖⟪U z β, α⟫_ℂ‖ ≤ ‖β‖ * ‖α‖ := by
      calc ‖⟪U z β, α⟫_ℂ‖ ≤ ‖U z β‖ * ‖α‖ := norm_inner_le_norm _ _
        _ = ‖β‖ * ‖α‖ := by rw [hU.norm_map]
    rw [sq_le_sq, abs_of_nonneg (norm_nonneg _), abs_of_nonneg (by positivity)]
    exact hb
  obtain ⟨K₀, hK₀_comp, hK₀_lt⟩ := exists_isCompact_compl_integral_lt hg_cont
    (fun z ↦ sq_nonneg _) hg_bdd hM_pos hint_sq
    (by positivity : 0 < (ε / 2) ^ 2 * (μ K_W).toReal)
  let K : Set G := K₀ * K_W⁻¹
  have hK_comp : IsCompact K := hK₀_comp.mul hKW_comp.inv
  rw [Filter.hasBasis_cocompact.eventually_iff]
  refine ⟨K, hK_comp, fun x hx ↦ ?_⟩
  rw [dist_zero_right]
  have hsub_compl : x • K_W ⊆ K₀ᶜ := by
    rintro _ ⟨y, hy, rfl⟩ hmem
    apply hx
    refine ⟨x * y, hmem, y⁻¹, Set.mem_inv.mpr (by simpa using hy), ?_⟩
    simp [mul_assoc]
  have hstep : ∀ y ∈ K_W, ‖⟪U x β, α⟫_ℂ‖ ≤ ε / 2 + ‖⟪U (x * y) β, α⟫_ℂ‖ := by
    intro y hy
    have hdecomp : ⟪U x β, α⟫_ℂ =
        ⟪U x (β - U y β), α⟫_ℂ + star ((m x y : Circle) : ℂ) * ⟪U (x * y) β, α⟫_ℂ := by
      have hmul_term :
          star ((m x y : Circle) : ℂ) * ⟪U (x * y) β, α⟫_ℂ = ⟪U x (U y β), α⟫_ℂ := by
        rw [hU.map_mul_apply x y β, inner_smul_left, RCLike.star_def]
      rw [hmul_term, ← inner_add_left, ← map_add, sub_add_cancel]
    have hterm1 : ‖⟪U x (β - U y β), α⟫_ℂ‖ ≤ ε / 2 := by
      calc ‖⟪U x (β - U y β), α⟫_ℂ‖
          ≤ ‖U x (β - U y β)‖ * ‖α‖ := norm_inner_le_norm _ _
        _ = ‖β - U y β‖ * ‖α‖ := by rw [hU.norm_map]
        _ = ‖U y β - β‖ * ‖α‖ := by rw [norm_sub_rev]
        _ ≤ (ε / (2 * ‖α‖)) * ‖α‖ :=
            mul_le_mul_of_nonneg_right (hKW_bound y hy) (norm_nonneg _)
        _ = ε / 2 := by field_simp [hα_pos.ne']
    have hterm2 :
        ‖star ((m x y : Circle) : ℂ) * ⟪U (x * y) β, α⟫_ℂ‖ = ‖⟪U (x * y) β, α⟫_ℂ‖ := by
      rw [norm_mul, norm_star, Circle.norm_coe, one_mul]
    calc ‖⟪U x β, α⟫_ℂ‖
        ≤ ‖⟪U x (β - U y β), α⟫_ℂ‖ +
            ‖star ((m x y : Circle) : ℂ) * ⟪U (x * y) β, α⟫_ℂ‖ :=
          hdecomp ▸ norm_add_le _ _
      _ ≤ ε / 2 + ‖⟪U (x * y) β, α⟫_ℂ‖ := by linarith [hterm1, hterm2]
  by_contra hnot
  push Not at hnot
  have hlow : ∀ y ∈ K_W, (ε / 2) ^ 2 ≤ ‖⟪U (x * y) β, α⟫_ℂ‖ ^ 2 := by
    intro y hy
    have h1 : ε / 2 ≤ ‖⟪U (x * y) β, α⟫_ℂ‖ := by linarith [hstep y hy]
    nlinarith
  have hshift_eq : ∫ y in K_W, ‖⟪U (x * y) β, α⟫_ℂ‖ ^ 2 ∂μ =
      ∫ z in x • K_W, ‖⟪U z β, α⟫_ℂ‖ ^ 2 ∂μ := by
    rw [← integral_indicator hKW_comp.measurableSet,
      ← integral_indicator (hKW_comp.smul x).measurableSet]
    conv_rhs => rw [← (measurePreserving_mul_left μ x).map_eq]
    rw [integral_map (measurable_const_mul x).aemeasurable
      (hg_cont.aestronglyMeasurable.indicator (hKW_comp.smul x).measurableSet)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
    by_cases hy : y ∈ K_W
    · have hxy : x * y ∈ x • K_W := ⟨y, hy, rfl⟩
      simp [hy, hxy]
    · have hxy : x * y ∉ x • K_W := by
        rintro ⟨z, hz, hzx⟩
        exact hy (mul_left_cancel hzx ▸ hz)
      simp [hy, hxy]
  have hInt_KW : IntegrableOn (fun y ↦ ‖⟪U (x * y) β, α⟫_ℂ‖ ^ 2) K_W μ :=
    ((hg_cont.comp (continuous_const_mul x)).continuousOn).integrableOn_compact hKW_comp
  have hleft_le : (ε / 2) ^ 2 * (μ K_W).toReal ≤
      ∫ y in K_W, ‖⟪U (x * y) β, α⟫_ℂ‖ ^ 2 ∂μ := by
    calc (ε / 2) ^ 2 * (μ K_W).toReal
        = ∫ _ in K_W, (ε / 2) ^ 2 ∂μ := by
            rw [setIntegral_const, smul_eq_mul, Measure.real_def, mul_comm]
      _ ≤ ∫ y in K_W, ‖⟪U (x * y) β, α⟫_ℂ‖ ^ 2 ∂μ :=
            setIntegral_mono_on
              (integrableOn_const (hs := hKW_lt_top.ne) (hC := ENNReal.coe_ne_top))
              hInt_KW hKW_comp.measurableSet hlow
  have hright_lt : ∫ z in x • K_W, ‖⟪U z β, α⟫_ℂ‖ ^ 2 ∂μ <
      (ε / 2) ^ 2 * (μ K_W).toReal := by
    calc ∫ z in x • K_W, ‖⟪U z β, α⟫_ℂ‖ ^ 2 ∂μ
        ≤ ∫ z in K₀ᶜ, ‖⟪U z β, α⟫_ℂ‖ ^ 2 ∂μ :=
          setIntegral_mono_set hint_sq.integrableOn
            (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _) hsub_compl.eventuallySubset
      _ < (ε / 2) ^ 2 * (μ K_W).toReal := hK₀_lt
  linarith

/-- **Operator Riemann–Lebesgue Lemma (vanishing at infinity)**: for every trace-class operator
$T \in S_1(H)$, $\mathcal{F}_U(T)(\xi) \to 0$ as $\xi \to \infty$ in `PontryaginDual G`. -/
theorem tendsto_cocompact_quantumFourierOfTraceClass {hU : IsContUnitaryProjectiveRep U m}
    (hm : hU.IsHeisenbergMultiplier) (hirr : IsTopIrreducible U)
    (hsq : IsSquareIntegrableProjRep U μ) (T : SchattenEnd ℂ H 1 le_rfl) :
    Tendsto (quantumFourierOfTraceClass hm T) (cocompact (PontryaginDual G)) (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨n, α, β, hR_lt⟩ := exists_finset_sum_rankOne_norm_sub_lt T (half_pos hε)
  let R : SchattenEnd ℂ H 1 le_rfl :=
    ∑ i : Fin n, SchattenSpace.rankOne 1 le_rfl (α i) (β i)
  have hR_tendsto :
      Tendsto (quantumFourierOfTraceClass hm R) (cocompact (PontryaginDual G)) (𝓝 0) := by
    have hfun : quantumFourierOfTraceClass hm R =
        fun ξ ↦ ∑ i : Fin n, ⟪hm.dualOp ξ (α i), β i⟫_ℂ := by
      ext ξ
      simp [R, quantumFourierOfTraceClass_sum]
    rw [hfun]
    induction (Finset.univ : Finset (Fin n)) using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty]
      exact tendsto_const_nhds
    | insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      have ha_t : Tendsto (fun ξ ↦ ⟪hm.dualOp ξ (α a), β a⟫_ℂ)
          (cocompact (PontryaginDual G)) (𝓝 0) := by
        have h1 := (tendsto_cocompact_inner_map hU hirr hsq (β a) (α a)).comp
          (Filter.tendsto_iff_comap.mpr hm.symplecticEquiv.symm.toHomeomorph.comap_cocompact.ge)
        exact h1.congr fun ξ ↦ by simp [hm.dualOp_def]
      simpa using ha_t.add ih
  filter_upwards [Metric.tendsto_nhds.mp hR_tendsto (ε / 2) (half_pos hε)] with ξ hξ
  rw [dist_zero_right] at hξ ⊢
  have hdiff :
      ‖quantumFourierOfTraceClass hm T ξ - quantumFourierOfTraceClass hm R ξ‖ ≤ ‖T - R‖ := by
    rw [← quantumFourierOfTraceClass_sub]
    exact norm_quantumFourierOfTraceClass_le hm (T - R) ξ
  calc ‖quantumFourierOfTraceClass hm T ξ‖
      ≤ ‖quantumFourierOfTraceClass hm T ξ - quantumFourierOfTraceClass hm R ξ‖ +
          ‖quantumFourierOfTraceClass hm R ξ‖ := by
        simpa using norm_sub_le_norm_sub_add_norm_sub
          (quantumFourierOfTraceClass hm T ξ) (quantumFourierOfTraceClass hm R ξ) 0
    _ < ε / 2 + ε / 2 := add_lt_add (hdiff.trans_lt hR_lt) hξ
    _ = ε := add_halves ε

/-- The quantum Fourier transform as a continuous map vanishing at infinity
$\mathcal{F}_U(T) \in C_0(\widehat{G}, \mathbb{C})$ for $T \in S_1(H)$. -/
def quantumFourierC0 {hU : IsContUnitaryProjectiveRep U m} (hm : hU.IsHeisenbergMultiplier)
    (hirr : IsTopIrreducible U) (hsq : IsSquareIntegrableProjRep U μ)
    (T : SchattenEnd ℂ H 1 le_rfl) : ZeroAtInftyContinuousMap (PontryaginDual G) ℂ where
  toFun := quantumFourierOfTraceClass hm T
  continuous_toFun := continuous_quantumFourierOfTraceClass hm T
  zero_at_infty' := tendsto_cocompact_quantumFourierOfTraceClass hm hirr hsq T

/-- Evaluation of `quantumFourierC0`. -/
@[simp, grind =]
theorem quantumFourierC0_apply {hU : IsContUnitaryProjectiveRep U m}
    (hm : hU.IsHeisenbergMultiplier) (hirr : IsTopIrreducible U)
    (hsq : IsSquareIntegrableProjRep U μ) (T : SchattenEnd ℂ H 1 le_rfl)
    (ξ : PontryaginDual G) :
    quantumFourierC0 hm hirr hsq T ξ = quantumFourierOfTraceClass hm T ξ := by rfl

/-- Sup-norm contraction $\|\mathcal{F}_U(T)\|_{C_0(\widehat{G})} \le \|T\|_{S_1(H)}$. -/
theorem norm_quantumFourierC0_le {hU : IsContUnitaryProjectiveRep U m}
    (hm : hU.IsHeisenbergMultiplier) (hirr : IsTopIrreducible U)
    (hsq : IsSquareIntegrableProjRep U μ) (T : SchattenEnd ℂ H 1 le_rfl) :
    ‖quantumFourierC0 hm hirr hsq T‖ ≤ ‖T‖ := by
  have hbcf : ‖(quantumFourierC0 hm hirr hsq T).toBCF‖ ≤ ‖T‖ :=
    (BoundedContinuousFunction.norm_le (norm_nonneg T)).mpr
      (norm_quantumFourierOfTraceClass_le hm T)
  exact hbcf

end RiemannLebesgue

/-! ### Inverse Quantum Fourier Transform Bochner Integral on $L^1(\widehat{G}, \nu_U)$ -/

section InverseBochner

variable {G H : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G]
  {μ : Measure G} [μ.IsHaarMeasure] [μ.Regular]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H]
  {U : G → H →L[ℂ] H} {m : G → G → Circle}

/-- For any $f \in L^1(\widehat{G}, \nu_U)$ and $\eta \in H$, the vector-valued map
$\xi \mapsto f(\xi) U_\xi \eta$ is Bochner integrable with respect to $\nu_U$. -/
theorem integrable_smul_dualOp_apply {hU : IsContUnitaryProjectiveRep U m}
    (hm : hU.IsHeisenbergMultiplier) (hirr : IsTopIrreducible U)
    (hsq : IsSquareIntegrableProjRep U μ)
    {f : PontryaginDual G → ℂ} (hf : Integrable f (hm.plancherelMeasure hirr hsq)) (η : H) :
    Integrable (fun ξ ↦ f ξ • hm.dualOp ξ η) (hm.plancherelMeasure hirr hsq) := by
  let ν := hm.plancherelMeasure hirr hsq
  have : ν.Regular := hm.regular_plancherelMeasure hirr hsq
  refine ⟨(Integrable.aefinStronglyMeasurable hf).aestronglyMeasurable_smul
    (hm.continuous_dualOp_apply η), ?_⟩
  have hnorm : ∀ ξ, ‖f ξ • hm.dualOp ξ η‖ₑ = ‖f ξ‖ₑ * ‖η‖ₑ := fun ξ ↦ by
    rw [eNorm_smul, ← ofReal_norm (f ξ), ← ofReal_norm (hm.dualOp ξ η), hm.norm_dualOp_apply,
      ofReal_norm (f ξ), ofReal_norm η]
  rw [HasFiniteIntegral, lintegral_congr hnorm,
    lintegral_mul_const' _ _ (eNorm_ne_top (x := η))]
  exact ENNReal.mul_lt_top hf.2 (eNorm_lt_top (x := η))

/-- The **inverse quantum Fourier transform** $\mathcal{F}_U^{-1}(f) \in \mathcal{B}(H)$ of an
integrable function $f \in L^1(\widehat{G}, \nu_U)$, defined vectorwise by the Bochner integral
$\mathcal{F}_U^{-1}(f)\eta = \int_{\widehat{G}} f(\xi) U_\xi \eta\,d\nu_U(\xi)$. -/
def invQuantumFourier {hU : IsContUnitaryProjectiveRep U m} (hm : hU.IsHeisenbergMultiplier)
    (hirr : IsTopIrreducible U) (hsq : IsSquareIntegrableProjRep U μ)
    (f : PontryaginDual G → ℂ) (hf : Integrable f (hm.plancherelMeasure hirr hsq)) :
    H →L[ℂ] H :=
  LinearMap.mkContinuous
    { toFun := fun η ↦ ∫ ξ, f ξ • hm.dualOp ξ η ∂(hm.plancherelMeasure hirr hsq)
      map_add' := fun η₁ η₂ ↦ by
        simp_rw [map_add, smul_add]
        exact integral_add (integrable_smul_dualOp_apply hm hirr hsq hf η₁)
          (integrable_smul_dualOp_apply hm hirr hsq hf η₂)
      map_smul' := fun c η ↦ by
        simp_rw [map_smul, smul_comm _ c, RingHom.id_apply]
        exact integral_smul c (fun ξ ↦ f ξ • hm.dualOp ξ η) }
    (∫ ξ, ‖f ξ‖ ∂(hm.plancherelMeasure hirr hsq))
    fun η ↦ by
      calc ‖∫ ξ, f ξ • hm.dualOp ξ η ∂(hm.plancherelMeasure hirr hsq)‖
          ≤ ∫ ξ, ‖f ξ • hm.dualOp ξ η‖ ∂(hm.plancherelMeasure hirr hsq) :=
            norm_integral_le_integral_norm _
        _ = (∫ ξ, ‖f ξ‖ ∂(hm.plancherelMeasure hirr hsq)) * ‖η‖ := by
            simp_rw [norm_smul, hm.norm_dualOp_apply]
            exact integral_mul_const _ _

/-- Pointwise evaluation of `invQuantumFourier`. -/
@[simp, grind =]
theorem invQuantumFourier_apply {hU : IsContUnitaryProjectiveRep U m}
    (hm : hU.IsHeisenbergMultiplier) (hirr : IsTopIrreducible U)
    (hsq : IsSquareIntegrableProjRep U μ)
    (f : PontryaginDual G → ℂ) (hf : Integrable f (hm.plancherelMeasure hirr hsq)) (η : H) :
    invQuantumFourier hm hirr hsq f hf η =
      ∫ ξ, f ξ • hm.dualOp ξ η ∂(hm.plancherelMeasure hirr hsq) := by rfl

/-- Operator norm bound $\|\mathcal{F}_U^{-1}(f)\|_{\mathrm{op}} \le \|f\|_{L^1(\nu_U)}$. -/
theorem norm_invQuantumFourier_le {hU : IsContUnitaryProjectiveRep U m}
    (hm : hU.IsHeisenbergMultiplier) (hirr : IsTopIrreducible U)
    (hsq : IsSquareIntegrableProjRep U μ)
    (f : PontryaginDual G → ℂ) (hf : Integrable f (hm.plancherelMeasure hirr hsq)) :
    ‖invQuantumFourier hm hirr hsq f hf‖ ≤
      ∫ ξ, ‖f ξ‖ ∂(hm.plancherelMeasure hirr hsq) :=
  LinearMap.mkContinuous_norm_le _ (integral_nonneg fun _ ↦ norm_nonneg _) _

end InverseBochner

end QuantumHarmonic
