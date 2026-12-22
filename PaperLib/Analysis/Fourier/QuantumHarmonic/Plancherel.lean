module

public import PaperLib.Analysis.Fourier.QuantumHarmonic.FourierTransform

import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.MeasureTheory.Function.AEEqOfLIntegral
import Mathlib.MeasureTheory.Function.StronglyMeasurable.Lp
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Extend
import Mathlib.Topology.ContinuousMap.StoneWeierstrass
import TauCeti.Analysis.OperatorIdeal.ApproximationNumber.Schmidt
import TauCeti.MeasureTheory.Function.StronglyMeasurable.SigmaCompact
import TauCeti.MeasureTheory.Measure.FiniteMeasure.Ext
import TauCeti.MeasureTheory.Measure.Regular

/-!
# Operator Plancherel Unitary Isomorphism and Strong Operator Reconstruction

Unitary extension of the quantum Fourier transform $\mathcal{F}_U$ from $S_1(H) \cap S_2(H)$ to
the Hilbert–Schmidt space $S_2(H) \xrightarrow{\sim} L^2(\widehat{G}, \nu_U)$, consistency with the
pointwise trace formula $\xi \mapsto \mathrm{tr}(T U_\xi^*)$ on $S_1(H)$, and the strong operator
reconstruction theorem $T = \mathcal{F}_U^{-1}(\mathcal{F}_U(T))$ whenever
$\mathcal{F}_U(T) \in L^1(\widehat{G}, \nu_U)$.

## Main declarations

* `QuantumHarmonic.quantumFourierPlancherel`: the **Operator Plancherel Unitary Isomorphism**
  $\mathcal{F}_U : S_2(H) \xrightarrow{\sim} L^2(\widehat{G}, \nu_U)$.
* `QuantumHarmonic.quantumFourierPlancherel_rankOne_ae_eq`: almost-everywhere agreement of
  $\mathcal{F}_U(|\alpha\rangle\langle\beta|)$ with $\xi \mapsto \langle U_\xi\beta, \alpha\rangle$.
* `QuantumHarmonic.quantumFourierPlancherel_ofLe_ae_eq`: consistency of `quantumFourierPlancherel`
  with `quantumFourierOfTraceClass` on $S_1(H)$.
* `QuantumHarmonic.inner_quantumFourierPlancherel_rankOne`: $L^2$ inner-product pairing
  $\langle \mathcal{F}_U(|\alpha\rangle\langle\beta|), \mathcal{F}_U(T) \rangle_{L^2(\nu_U)} =
  \langle T\beta, \alpha \rangle$ for all $T \in S_2(H)$.
* `QuantumHarmonic.eq_invQuantumFourier_of_ae_eq`: **Strong Operator Reconstruction Formula**
  $T = \mathcal{F}_U^{-1}(f)$ in $\mathcal{B}(H)$ whenever $\mathcal{F}_U(T) = f$ $\nu_U$-a.e.
  for $f \in L^1(\widehat{G}, \nu_U)$.

## References

* Anaté K. Lakmon, Yaogan Mensah, *On quantum Sobolev spaces consisting of Hilbert-Schmidt
  operators*, arXiv:2509.16575 (2025) (source licensed under CC BY 4.0).
-/

public section
noncomputable section

open Filter InnerProductSpace MeasureTheory Set Topology
open TauCeti (IsSchatten SchattenEnd SchattenSpace)
open scoped BigOperators BoundedContinuousFunction ENNReal InnerProductSpace NNReal Pointwise
  QuantumHarmonic

namespace QuantumHarmonic

/-! ### Rank-One Isometry and Dense Extension to $S_2(H)$ -/

section RankOneIsometry

variable {G H : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
  [T2Space G] [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G]
  {μ : Measure G} [μ.IsHaarMeasure] [μ.Regular]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H]
  {U : G → H →L[ℂ] H} {m : G → G → Circle}

omit [Nontrivial H] in
private lemma norm_sq_sum_rankOne_two {ι : Type*} (s : Finset ι) (α β : ι → H) :
    ‖∑ i ∈ s, SchattenSpace.rankOne (𝕜 := ℂ) 2 one_le_two (α i) (β i)‖ ^ 2 =
      (∑ i ∈ s, ∑ j ∈ s, ⟪β i, β j⟫_ℂ * ⟪α j, α i⟫_ℂ).re := by
  classical
  let R : SchattenEnd ℂ H 2 one_le_two :=
    ∑ i ∈ s, SchattenSpace.rankOne (𝕜 := ℂ) 2 one_le_two (α i) (β i)
  have hR_clm : R.toContinuousLinearMap = ∑ i ∈ s, rankOne ℂ (β i) (α i) := by
    induction s using Finset.induction_on with
    | empty => simp [R]
    | insert a s ha ih =>
      simp only [R, Finset.sum_insert ha, TauCeti.OperatorGauge.Carrier.toContinuousLinearMap_add,
        SchattenSpace.toContinuousLinearMap_rankOne, ← rankOne_def] at ih ⊢
      rw [ih]
  have hadj_comp :
      (ContinuousLinearMap.adjoint R.toContinuousLinearMap).comp R.toContinuousLinearMap =
        ∑ j ∈ s, ∑ i ∈ s, (⟪β j, β i⟫_ℂ) • rankOne ℂ (α j) (α i) := by
    rw [hR_clm, map_sum]
    ext x
    simp only [FunLike.coe_sum, ContinuousLinearMap.comp_apply, Finset.sum_apply,
      smul_apply, map_sum, rankOne_apply]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
    rw [adjoint_rankOne, rankOne_apply, inner_smul_right (𝕜 := ℂ), mul_comm, mul_smul]
  have htr :
      ((ContinuousLinearMap.adjoint R.toContinuousLinearMap).comp
        R.toContinuousLinearMap).operatorTrace =
        ∑ i ∈ s, ∑ j ∈ s, ⟪β i, β j⟫_ℂ * ⟪α j, α i⟫_ℂ := by
    rw [hadj_comp, ContinuousLinearMap.operatorTrace_finset_sum]
    · refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [ContinuousLinearMap.operatorTrace_finset_sum]
      · refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [ContinuousLinearMap.operatorTrace_smul, ContinuousLinearMap.operatorTrace_rankOne]
      · intro i _
        exact ContinuousLinearMap.hasSummableDiagonalTrace_of_mem_traceClass
          (Submodule.smul_mem _ _ (ContinuousLinearMap.rankOne_mem_traceClass (α j) (α i))) _
    · intro j _
      exact ContinuousLinearMap.hasSummableDiagonalTrace_of_mem_traceClass
        (Submodule.sum_mem _ fun i _ ↦
          Submodule.smul_mem _ _ (ContinuousLinearMap.rankOne_mem_traceClass (α j) (α i))) _
  rw [SchattenEnd.norm_two_sq_eq_re_operatorTrace, htr]
  rfl

omit [T2Space G] [μ.Regular] in
private lemma memLp_quantumFourierOfTraceClass_two {hU : IsContUnitaryProjectiveRep U m}
    (hm : hU.IsHeisenbergMultiplier) (hirr : IsTopIrreducible U)
    (hsq : IsSquareIntegrableProjRep U μ) {ι : Type*} (s : Finset ι) (α β : ι → H) :
    MemLp (quantumFourierOfTraceClass hm
      (∑ i ∈ s, SchattenSpace.rankOne (𝕜 := ℂ) 1 le_rfl (α i) (β i))) 2
      (hm.plancherelMeasure hirr hsq) := by
  classical
  have hfun : quantumFourierOfTraceClass hm
      (∑ i ∈ s, SchattenSpace.rankOne (𝕜 := ℂ) 1 le_rfl (α i) (β i)) =
      fun ξ ↦ ∑ i ∈ s, ⟪hm.dualOp ξ (α i), β i⟫_ℂ := by
    ext ξ; simp [quantumFourierOfTraceClass_sum]
  rw [hfun]
  clear hfun
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have heq : (fun ξ ↦ ∑ i ∈ insert a s, ⟪hm.dualOp ξ (α i), β i⟫_ℂ) =
        (fun ξ ↦ ⟪hm.dualOp ξ (α a), β a⟫_ℂ) + fun ξ ↦ ∑ i ∈ s, ⟪hm.dualOp ξ (α i), β i⟫_ℂ := by
      ext ξ; simp [Finset.sum_insert ha]
    rw [heq]
    exact (hm.memLp_inner_dualOp_two hirr hsq (α a) (β a)).add ih

private lemma integrable_finset_sum_complex {α ι : Type*} [MeasurableSpace α] {ν : Measure α}
    (s : Finset ι) {f : ι → α → ℂ} (hf : ∀ i ∈ s, Integrable (f i) ν) :
    Integrable (fun ξ ↦ ∑ i ∈ s, f i ξ) ν := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    have heq : (fun ξ ↦ ∑ i ∈ insert a t, f i ξ) = fun ξ ↦ f a ξ + ∑ i ∈ t, f i ξ := by
      ext ξ; simp [Finset.sum_insert ha]
    rw [heq]
    exact (hf a (Finset.mem_insert_self a t)).add (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma integral_finset_sum_complex {α ι : Type*} [MeasurableSpace α] {ν : Measure α}
    (s : Finset ι) {f : ι → α → ℂ} (hf : ∀ i ∈ s, Integrable (f i) ν) :
    ∫ ξ, ∑ i ∈ s, f i ξ ∂ν = ∑ i ∈ s, ∫ ξ, f i ξ ∂ν := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    simp only [Finset.sum_insert ha]
    rw [integral_add (hf a (Finset.mem_insert_self a t))
      (integrable_finset_sum_complex t fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

omit [T2Space G] [μ.Regular] in
private lemma norm_toLp_quantumFourierOfTraceClass_sum_rankOne {hU : IsContUnitaryProjectiveRep U m}
    (hm : hU.IsHeisenbergMultiplier) (hirr : IsTopIrreducible U)
    (hsq : IsSquareIntegrableProjRep U μ) {ι : Type*} (s : Finset ι) (α β : ι → H) :
    ‖(memLp_quantumFourierOfTraceClass_two hm hirr hsq s α β).toLp
        (quantumFourierOfTraceClass hm
          (∑ i ∈ s, SchattenSpace.rankOne (𝕜 := ℂ) 1 le_rfl (α i) (β i)))‖ =
      ‖∑ i ∈ s, SchattenSpace.rankOne (𝕜 := ℂ) 2 one_le_two (α i) (β i)‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)]
  let ν := hm.plancherelMeasure hirr hsq
  let hmem := memLp_quantumFourierOfTraceClass_two hm hirr hsq s α β
  rw [← inner_self_eq_norm_sq (𝕜 := ℂ), L2.inner_def]
  have hae : (fun ξ ↦ ⟪(hmem.toLp _ : PontryaginDual G → ℂ) ξ,
      (hmem.toLp _ : PontryaginDual G → ℂ) ξ⟫_ℂ) =ᵐ[ν]
      fun ξ ↦ ∑ i ∈ s, ∑ j ∈ s, star ⟪hm.dualOp ξ (α i), β i⟫_ℂ * ⟪hm.dualOp ξ (α j), β j⟫_ℂ := by
    filter_upwards [hmem.coeFn_toLp] with ξ hξ
    rw [hξ, quantumFourierOfTraceClass_sum]
    simp only [quantumFourierOfTraceClass_rankOne, inner_sum (𝕜 := ℂ), sum_inner (𝕜 := ℂ)]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
    rw [RCLike.inner_apply (𝕜 := ℂ), mul_comm, RCLike.star_def]
  have hint_eq : ∫ ξ, ⟪(hmem.toLp _ : PontryaginDual G → ℂ) ξ,
      (hmem.toLp _ : PontryaginDual G → ℂ) ξ⟫_ℂ ∂ν =
      ∑ i ∈ s, ∑ j ∈ s, ⟪β i, β j⟫_ℂ * ⟪α j, α i⟫_ℂ := by
    rw [integral_congr_ae hae, integral_finset_sum_complex s]
    · refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [integral_finset_sum_complex s fun j _ ↦
        hm.integrable_conj_inner_dualOp_mul hirr hsq (α i) (β i) (α j) (β j)]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [hm.integral_conj_inner_dualOp_mul hirr hsq, mul_comm]
    · intro i _
      exact integrable_finset_sum_complex s fun j _ ↦
        hm.integrable_conj_inner_dualOp_mul hirr hsq (α i) (β i) (α j) (β j)
  rw [hint_eq, norm_sq_sum_rankOne_two]
  rfl

private def rankOneSubmodule : Submodule ℂ (SchattenEnd ℂ H 2 one_le_two) :=
  Submodule.span ℂ
    (Set.range fun p : H × H ↦ SchattenSpace.rankOne (𝕜 := ℂ) 2 one_le_two p.1 p.2)

omit [Nontrivial H] in
private lemma denseRange_rankOneSubmodule :
    DenseRange (rankOneSubmodule (H := H)).subtypeL := by
  rw [Metric.denseRange_iff]
  intro A ε hε
  obtain ⟨n, α, β, hlt⟩ := exists_finset_sum_rankOne_norm_sub_lt A hε
  let R : SchattenEnd ℂ H 2 one_le_two :=
    ∑ i : Fin n, SchattenSpace.rankOne (𝕜 := ℂ) 2 one_le_two (α i) (β i)
  have hR_mem : R ∈ (rankOneSubmodule (H := H)) :=
    Submodule.sum_mem _ fun i _ ↦ Submodule.subset_span ⟨(α i, β i), rfl⟩
  refine ⟨⟨R, hR_mem⟩, ?_⟩
  rw [dist_eq_norm, Submodule.coe_subtypeL, Submodule.coe_subtype]
  exact hlt

omit [Nontrivial H] in
private lemma mem_traceClass_of_mem_rankOneSubmodule {R : SchattenEnd ℂ H 2 one_le_two}
    (hR : R ∈ (rankOneSubmodule (H := H))) :
    R.toContinuousLinearMap ∈
      ((TauCeti.OperatorIdealFamily.traceClass ℂ).operatorGauge H H).finiteSubmodule := by
  induction hR using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨⟨α, β⟩, rfl⟩ := hx
    rw [SchattenSpace.toContinuousLinearMap_rankOne, ← rankOne_def]
    exact ContinuousLinearMap.rankOne_mem_traceClass β α
  | zero => exact Submodule.zero_mem _
  | add x y _ _ hx hy =>
    rw [TauCeti.OperatorGauge.Carrier.toContinuousLinearMap_add]
    exact Submodule.add_mem _ hx hy
  | smul c x _ hx =>
    rw [TauCeti.OperatorGauge.Carrier.toContinuousLinearMap_smul]
    exact Submodule.smul_mem _ c hx

private def toTraceClassOfMem {R : SchattenEnd ℂ H 2 one_le_two}
    (hR : R ∈ (rankOneSubmodule (H := H))) : SchattenEnd ℂ H 1 le_rfl :=
  ⟨R.toContinuousLinearMap, by
    rw [TauCeti.OperatorIdealFamily.schatten_one]
    exact mem_traceClass_of_mem_rankOneSubmodule hR⟩

omit [T2Space G] [μ.Regular] in
private lemma memLp_of_mem_rankOneSubmodule {hU : IsContUnitaryProjectiveRep U m}
    (hm : hU.IsHeisenbergMultiplier) (hirr : IsTopIrreducible U)
    (hsq : IsSquareIntegrableProjRep U μ) {R : SchattenEnd ℂ H 2 one_le_two}
    (hR : R ∈ (rankOneSubmodule (H := H))) :
    MemLp (quantumFourierOfTraceClass hm (toTraceClassOfMem hR)) 2
      (hm.plancherelMeasure hirr hsq) := by
  induction hR using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨⟨α, β⟩, rfl⟩ := hx
    have hfun : quantumFourierOfTraceClass hm
        (toTraceClassOfMem (Submodule.subset_span ⟨(α, β), rfl⟩)) =
        fun ξ ↦ ⟪hm.dualOp ξ α, β⟫_ℂ := by
      ext ξ
      have hmem0 :
          SchattenSpace.rankOne (𝕜 := ℂ) 2 one_le_two α β ∈ (rankOneSubmodule (H := H)) :=
        Submodule.subset_span ⟨(α, β), rfl⟩
      have hclm : (toTraceClassOfMem hmem0).toContinuousLinearMap = rankOne ℂ β α := by
        ext v
        exact congrFun (congrArg DFunLike.coe
          (SchattenSpace.toContinuousLinearMap_rankOne (𝕜 := ℂ) 2 one_le_two α β)) v
      rw [quantumFourierOfTraceClass_def, hclm, ← quantumFourierOfCLM_def,
        quantumFourierOfCLM_rankOne]
    rw [hfun]
    exact hm.memLp_inner_dualOp_two hirr hsq α β
  | zero =>
    have hfun : quantumFourierOfTraceClass hm (toTraceClassOfMem (Submodule.zero_mem _)) = 0 := by
      ext ξ
      have hclm :
          (toTraceClassOfMem
            (Submodule.zero_mem (rankOneSubmodule (H := H)))).toContinuousLinearMap =
            0 := by ext v; rfl
      rw [quantumFourierOfTraceClass_def, hclm]
      simp
    rw [hfun]
    exact MemLp.zero
  | add x y hx_mem hy_mem hx hy =>
    have hfun : quantumFourierOfTraceClass hm
        (toTraceClassOfMem (Submodule.add_mem _ hx_mem hy_mem)) =
        quantumFourierOfTraceClass hm (toTraceClassOfMem hx_mem) +
          quantumFourierOfTraceClass hm (toTraceClassOfMem hy_mem) := by
      ext ξ
      have heq : toTraceClassOfMem (Submodule.add_mem _ hx_mem hy_mem) =
          toTraceClassOfMem hx_mem + toTraceClassOfMem hy_mem := by ext v; rfl
      rw [heq, quantumFourierOfTraceClass_add, Pi.add_apply]
    rw [hfun]
    exact hx.add hy
  | smul c x hx_mem hx =>
    have hfun : quantumFourierOfTraceClass hm
        (toTraceClassOfMem (Submodule.smul_mem _ c hx_mem)) =
        c • quantumFourierOfTraceClass hm (toTraceClassOfMem hx_mem) := by
      ext ξ
      have heq : toTraceClassOfMem (Submodule.smul_mem _ c hx_mem) =
          c • toTraceClassOfMem hx_mem := by ext v; rfl
      rw [heq, quantumFourierOfTraceClass_smul, Pi.smul_apply, smul_eq_mul]
    rw [hfun]
    exact hx.const_smul c

private def rankOneQuantumFourierLI {hU : IsContUnitaryProjectiveRep U m}
    (hm : hU.IsHeisenbergMultiplier) (hirr : IsTopIrreducible U)
    (hsq : IsSquareIntegrableProjRep U μ) :
    (rankOneSubmodule (H := H)) →ₗᵢ[ℂ] Lp ℂ 2 (hm.plancherelMeasure hirr hsq) where
  toFun z := (memLp_of_mem_rankOneSubmodule hm hirr hsq z.property).toLp
    (quantumFourierOfTraceClass hm (toTraceClassOfMem z.property))
  map_add' z₁ z₂ := Lp.ext <| by
    have heq : toTraceClassOfMem (Submodule.add_mem _ z₁.property z₂.property) =
        toTraceClassOfMem z₁.property + toTraceClassOfMem z₂.property := by ext v; rfl
    have hadd := memLp_of_mem_rankOneSubmodule hm hirr hsq
        (Submodule.add_mem _ z₁.property z₂.property)
    filter_upwards [hadd.coeFn_toLp,
      Lp.coeFn_add ((memLp_of_mem_rankOneSubmodule hm hirr hsq z₁.property).toLp _)
        ((memLp_of_mem_rankOneSubmodule hm hirr hsq z₂.property).toLp _),
      (memLp_of_mem_rankOneSubmodule hm hirr hsq z₁.property).coeFn_toLp,
      (memLp_of_mem_rankOneSubmodule hm hirr hsq z₂.property).coeFn_toLp] with ξ h1 h2 h3 h4
    rw [h1, h2, Pi.add_apply, h3, h4, heq, quantumFourierOfTraceClass_add]
  map_smul' c z := Lp.ext <| by
    have heq : toTraceClassOfMem (Submodule.smul_mem _ c z.property) =
        c • toTraceClassOfMem z.property := by ext v; rfl
    have hsm := memLp_of_mem_rankOneSubmodule hm hirr hsq (Submodule.smul_mem _ c z.property)
    filter_upwards [hsm.coeFn_toLp,
      Lp.coeFn_smul c ((memLp_of_mem_rankOneSubmodule hm hirr hsq z.property).toLp _),
      (memLp_of_mem_rankOneSubmodule hm hirr hsq z.property).coeFn_toLp] with ξ h1 h2 h3
    rw [h1, RingHom.id_apply, h2, Pi.smul_apply, h3, heq, quantumFourierOfTraceClass_smul,
      smul_eq_mul]
  norm_map' z := by
    classical
    obtain ⟨R, hR⟩ := z
    have hspan : R ∈ Submodule.span ℂ
        (Set.range fun p : H × H ↦ SchattenSpace.rankOne (𝕜 := ℂ) 2 one_le_two p.1 p.2) := hR
    rw [Finsupp.mem_span_range_iff_exists_finsupp] at hspan
    obtain ⟨c, hc⟩ := hspan
    let s := c.support
    let α : s → H := fun i ↦ i.val.1
    let β : s → H := fun i ↦ c i.val • i.val.2
    have hR_eq : R = ∑ i : s, SchattenSpace.rankOne (𝕜 := ℂ) 2 one_le_two (α i) (β i) := by
      rw [← hc, Finsupp.sum, ← Finset.sum_coe_sort s]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      ext v
      rw [TauCeti.OperatorGauge.Carrier.toContinuousLinearMap_smul,
        SchattenSpace.toContinuousLinearMap_rankOne,
        SchattenSpace.toContinuousLinearMap_rankOne, ← rankOne_def, ← rankOne_def]
      simp [α, β, rankOne_apply, smul_smul, mul_comm]
    have hT_eq : toTraceClassOfMem hR =
        ∑ i : s, SchattenSpace.rankOne (𝕜 := ℂ) 1 le_rfl (α i) (β i) := by
      ext v
      have h1 : (toTraceClassOfMem hR).toContinuousLinearMap v = R.toContinuousLinearMap v := rfl
      rw [h1, hR_eq]
      clear hR_eq hc
      induction (Finset.univ : Finset s) using Finset.induction_on with
      | empty => simp
      | insert a t ha ih => simp [Finset.sum_insert ha, ih]
    have hlp_eq : (memLp_of_mem_rankOneSubmodule hm hirr hsq hR).toLp
        (quantumFourierOfTraceClass hm (toTraceClassOfMem hR)) =
        (memLp_quantumFourierOfTraceClass_two hm hirr hsq Finset.univ α β).toLp
          (quantumFourierOfTraceClass hm
            (∑ i : s, SchattenSpace.rankOne (𝕜 := ℂ) 1 le_rfl (α i) (β i))) := by
      apply Lp.ext
      filter_upwards [(memLp_of_mem_rankOneSubmodule hm hirr hsq hR).coeFn_toLp,
        (memLp_quantumFourierOfTraceClass_two hm hirr hsq Finset.univ α β).coeFn_toLp] with ξ h1 h2
      rw [h1, h2, hT_eq]
    change ‖(memLp_of_mem_rankOneSubmodule hm hirr hsq hR).toLp _‖ = ‖R‖
    rw [hlp_eq, hR_eq]
    exact norm_toLp_quantumFourierOfTraceClass_sum_rankOne hm hirr hsq Finset.univ α β

private def quantumFourierPlancherelLI {hU : IsContUnitaryProjectiveRep U m}
    (hm : hU.IsHeisenbergMultiplier) (hirr : IsTopIrreducible U)
    (hsq : IsSquareIntegrableProjRep U μ) :
    SchattenEnd ℂ H 2 one_le_two →ₗᵢ[ℂ] Lp ℂ 2 (hm.plancherelMeasure hirr hsq) :=
  let F₀ := rankOneQuantumFourierLI hm hirr hsq
  let Fclm : SchattenEnd ℂ H 2 one_le_two →L[ℂ] Lp ℂ 2 (hm.plancherelMeasure hirr hsq) :=
    F₀.toContinuousLinearMap.extend (rankOneSubmodule (H := H)).subtypeL
  { toLinearMap := Fclm.toLinearMap
    norm_map' := fun A ↦ by
      have hdense := denseRange_rankOneSubmodule (H := H)
      have hunif : IsUniformInducing (rankOneSubmodule (H := H)).subtypeL :=
        Isometry.isUniformInducing fun _ _ ↦ rfl
      have hagree : ∀ z : (rankOneSubmodule (H := H)),
          ‖Fclm ((rankOneSubmodule (H := H)).subtypeL z)‖ =
            ‖(rankOneSubmodule (H := H)).subtypeL z‖ := fun z ↦ by
        rw [F₀.toContinuousLinearMap.extend_eq hdense hunif]; exact F₀.norm_map z
      exact isClosed_eq Fclm.continuous.norm continuous_norm |>.closure_subset_iff.mpr
        (Set.range_subset_iff.mpr hagree) (hdense A) }

omit [T2Space G] [μ.Regular] in
private lemma quantumFourierPlancherelLI_of_mem {hU : IsContUnitaryProjectiveRep U m}
    (hm : hU.IsHeisenbergMultiplier) (hirr : IsTopIrreducible U)
    (hsq : IsSquareIntegrableProjRep U μ) {R : SchattenEnd ℂ H 2 one_le_two}
    (hR : R ∈ (rankOneSubmodule (H := H))) :
    quantumFourierPlancherelLI hm hirr hsq R =
      (memLp_of_mem_rankOneSubmodule hm hirr hsq hR).toLp
        (quantumFourierOfTraceClass hm (toTraceClassOfMem hR)) := by
  let F₀ := rankOneQuantumFourierLI hm hirr hsq
  have hunif : IsUniformInducing (rankOneSubmodule (H := H)).subtypeL :=
    Isometry.isUniformInducing fun _ _ ↦ rfl
  change F₀.toContinuousLinearMap.extend
    (rankOneSubmodule (H := H)).subtypeL ((rankOneSubmodule (H := H)).subtypeL ⟨R, hR⟩) = F₀ ⟨R, hR⟩
  exact F₀.toContinuousLinearMap.extend_eq (denseRange_rankOneSubmodule (H := H)) hunif ⟨R, hR⟩

end RankOneIsometry

/-! ### Point-Separating Evaluation Characters and Radon Uniqueness on $\widehat{G}$ -/

section EvalChar

variable {G : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]

private def evalBcf (y : G) : PontryaginDual G →ᵇ ℂ where
  toFun ξ := (ContinuousMonoidHom.toContinuousMap ξ y : ℂ)
  continuous_toFun :=
    continuous_subtypeVal.comp ((continuous_eval_const y).comp continuous_induced_dom)
  map_bounded' := ⟨2, fun ξ₁ ξ₂ ↦ by
    calc dist (ξ₁ y : ℂ) (ξ₂ y : ℂ) ≤ ‖(ξ₁ y : ℂ)‖ + ‖(ξ₂ y : ℂ)‖ := dist_le_norm_add_norm _ _
      _ = 1 + 1 := by simp
      _ = 2 := by norm_num⟩

omit [IsTopologicalGroup G] in
@[simp]
private lemma evalBcf_apply (y : G) (ξ : PontryaginDual G) : evalBcf y ξ = (ξ y : ℂ) := by
  unfold evalBcf
  rfl

omit [IsTopologicalGroup G] in
private lemma evalBcf_one : evalBcf (1 : G) = 1 := by
  ext ξ
  simp [evalBcf_apply]

omit [IsTopologicalGroup G] in
private lemma evalBcf_mul (y₁ y₂ : G) : evalBcf (y₁ * y₂) = evalBcf y₁ * evalBcf y₂ := by
  ext ξ
  simp [evalBcf_apply, map_mul]

omit [IsTopologicalGroup G] in
private lemma evalBcf_inv (y : G) : evalBcf y⁻¹ = star (evalBcf y) := by
  ext ξ
  simp only [evalBcf_apply, map_inv, BoundedContinuousFunction.star_apply, RCLike.star_def]
  exact Circle.coe_inv_eq_conj _

omit [IsTopologicalGroup G] in
private lemma submonoid_closure_range_evalBcf :
    (Submonoid.closure (Set.range (evalBcf (G := G))) : Set (PontryaginDual G →ᵇ ℂ)) =
      Set.range (evalBcf (G := G)) := by
  refine Subset.antisymm (fun x hx ↦ ?_) Submonoid.subset_closure
  induction hx using Submonoid.closure_induction with
  | mem y hy => exact hy
  | one => exact ⟨1, evalBcf_one⟩
  | mul a b _ _ ha hb =>
    obtain ⟨y₁, rfl⟩ := ha; obtain ⟨y₂, rfl⟩ := hb
    exact ⟨y₁ * y₂, evalBcf_mul y₁ y₂⟩

omit [IsTopologicalGroup G] in
private def evalCharStarSubalgebra :
    StarSubalgebra ℂ (PontryaginDual G →ᵇ ℂ) where
  toSubalgebra := Algebra.adjoin ℂ (Set.range (evalBcf (G := G)))
  star_mem' {a} ha := by
    have hspan := Algebra.adjoin_eq_span (R := ℂ) (s := Set.range (evalBcf (G := G)))
    rw [submonoid_closure_range_evalBcf] at hspan
    have hmem : a ∈ Submodule.span ℂ (Set.range (evalBcf (G := G))) := hspan ▸ ha
    clear ha
    change star a ∈ Subalgebra.toSubmodule (Algebra.adjoin ℂ (Set.range (evalBcf (G := G))))
    rw [hspan]
    induction hmem using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨y, rfl⟩ := hx
      rw [← evalBcf_inv]; exact Submodule.subset_span ⟨y⁻¹, rfl⟩
    | zero => simp
    | add x y _ _ hx hy => rw [star_add]; exact Submodule.add_mem _ hx hy
    | smul c x _ hx => rw [star_smul]; exact Submodule.smul_mem _ (star c) hx

omit [IsTopologicalGroup G] in
private lemma separatesPoints_evalCharStarSubalgebra :
    ((evalCharStarSubalgebra (G := G)).map
      (BoundedContinuousFunction.toContinuousMapStarₐ ℂ)).SeparatesPoints := by
  intro ξ₁ ξ₂ hne
  obtain ⟨y, hy⟩ := DFunLike.ne_iff.mp hne
  refine ⟨BoundedContinuousFunction.toContinuousMapStarₐ ℂ (evalBcf y), ?_, ?_⟩
  · exact ⟨BoundedContinuousFunction.toContinuousMapStarₐ ℂ (evalBcf y),
      ⟨evalBcf y, Algebra.subset_adjoin ⟨y, rfl⟩, rfl⟩, rfl⟩
  · change evalBcf y ξ₁ ≠ evalBcf y ξ₂
    rw [evalBcf_apply, evalBcf_apply]
    exact Subtype.coe_ne_coe.mpr hy

private lemma innerRegular_withDensity_of_isFiniteMeasure {α : Type*} [TopologicalSpace α]
    [T2Space α] [MeasurableSpace α] [OpensMeasurableSpace α] {ν : Measure α} [ν.Regular]
    {w : α → ℝ≥0∞} (hw : AEMeasurable w ν) (hfin : ∫⁻ ξ, w ξ ∂ν < ∞) :
    (ν.withDensity w).InnerRegular := by
  let w₀ : α → ℝ≥0∞ := hw.mk w
  have hw₀_meas : Measurable w₀ := hw.measurable_mk
  have hw_ae : w =ᵐ[ν] w₀ := hw.ae_eq_mk
  have hP_eq : ν.withDensity w = ν.withDensity w₀ := withDensity_congr_ae hw_ae
  let P₀ : Measure α := ν.withDensity w₀
  have hfin₀ : ∫⁻ ξ, w₀ ξ ∂ν < ∞ := by rwa [← lintegral_congr_ae hw_ae]
  have hIR_ν := Measure.InnerRegularCompactLTTop.innerRegular (μ := ν)
  rw [hP_eq]
  refine ⟨fun U hU r hr ↦ ?_⟩
  let E : ℕ → Set α := fun n ↦ {ξ | ((n + 1 : ℝ≥0∞))⁻¹ ≤ w₀ ξ}
  have hE_meas : ∀ n, MeasurableSet (E n) := fun _ ↦ measurableSet_le measurable_const hw₀_meas
  have hE_mono : Monotone fun n ↦ U ∩ E n := fun _ _ hmn ↦
    Set.inter_subset_inter_right _ fun ξ (hξ : _ ≤ w₀ ξ) ↦
      (ENNReal.inv_le_inv.mpr (by exact_mod_cast Nat.add_le_add_right hmn 1)).trans hξ
  have hP₀_union : P₀ (⋃ n : ℕ, U ∩ E n) = P₀ U := by
    have hunion : (⋃ n : ℕ, U ∩ E n) = U ∩ {ξ | 0 < w₀ ξ} := by
      rw [← Set.inter_iUnion]
      congr 1
      ext ξ
      simp only [Set.mem_iUnion, Set.mem_ofPred_eq, E]
      constructor
      · rintro ⟨n, hn⟩
        exact lt_of_lt_of_le (ENNReal.inv_pos.mpr (by simp)) hn
      · intro hpos
        obtain ⟨n, hn⟩ := ENNReal.exists_inv_nat_lt hpos.ne'
        exact ⟨n, (ENNReal.inv_le_inv.mpr (by exact_mod_cast Nat.le_succ n)).trans hn.le⟩
    rw [hunion]
    have hpos_meas : MeasurableSet {ξ | (0 : ℝ≥0∞) < w₀ ξ} :=
      measurableSet_lt measurable_const hw₀_meas
    have hsplit := measure_inter_add_sdiff U hpos_meas (μ := P₀)
    have hdiff_zero : P₀ (U \ {ξ | (0 : ℝ≥0∞) < w₀ ξ}) = 0 := by
      rw [withDensity_apply _ (hU.diff hpos_meas),
        setLIntegral_eq_zero_iff (hU.diff hpos_meas) hw₀_meas]
      exact Filter.Eventually.of_forall fun ξ hξ ↦ nonpos_iff_eq_zero.mp (not_lt.mp hξ.2)
    rw [← hsplit, hdiff_zero, add_zero]
  have htend := tendsto_measure_iUnion_atTop (μ := P₀) (s := fun n : ℕ ↦ U ∩ E n) hE_mono
  rw [hP₀_union] at htend
  obtain ⟨n, hn⟩ := ((tendsto_order.mp htend).1 r hr).exists
  let V : Set α := U ∩ E n
  have hV_meas : MeasurableSet V := hU.inter (hE_meas n)
  have hV_fin : ν V ≠ ∞ := by
    have hle : ((n + 1 : ℝ≥0∞))⁻¹ * ν V ≤ ∫⁻ ξ, w₀ ξ ∂ν := by
      calc ((n + 1 : ℝ≥0∞))⁻¹ * ν V
          = ∫⁻ _ in V, ((n + 1 : ℝ≥0∞))⁻¹ ∂ν := by rw [setLIntegral_const]
        _ ≤ ∫⁻ ξ in V, w₀ ξ ∂ν := setLIntegral_mono' hV_meas fun _ hξ ↦ hξ.2
        _ ≤ ∫⁻ ξ, w₀ ξ ∂ν := setLIntegral_le_lintegral _ _
    intro htop
    rw [htop, ENNReal.mul_top (ENNReal.inv_ne_zero.mpr (by simp))] at hle
    exact not_lt_of_ge hle hfin₀
  let νV : Measure α := ν.restrict V
  let PV : Measure α := P₀.restrict V
  have : IsFiniteMeasure νV := ⟨by rw [Measure.restrict_apply_univ]; exact hV_fin.lt_top⟩
  have : IsFiniteMeasure PV :=
    ⟨by
      rw [Measure.restrict_apply_univ, withDensity_apply _ hV_meas]
      exact (setLIntegral_le_lintegral _ _).trans_lt hfin₀⟩
  have hIR_νV : νV.InnerRegular := by
    refine ⟨fun A hA r' hr' ↦ ?_⟩
    rw [Measure.restrict_apply hA] at hr'
    have hAV_fin : ν (A ∩ V) ≠ ∞ :=
      ((measure_mono Set.inter_subset_right).trans_lt hV_fin.lt_top).ne
    obtain ⟨K, hKAV, hK, hrK⟩ := hIR_ν ⟨hA.inter hV_meas, hAV_fin⟩ r' hr'
    refine ⟨K, hKAV.trans Set.inter_subset_left, hK, ?_⟩
    rw [Measure.restrict_apply hK.measurableSet,
      Set.inter_eq_left.mpr (hKAV.trans Set.inter_subset_right)]
    exact hrK
  have hac : PV ≪ νV := (withDensity_absolutelyContinuous ν w₀).restrict V
  have hIR_PV := hac.innerRegularWRT hIR_νV.innerRegular
    (fun _ hK ↦ hK.measurableSet.nullMeasurableSet) (fun _ _ ↦ measure_ne_top νV _)
  have hr_PV : r < PV V := by
    dsimp only [PV]
    rw [Measure.restrict_apply_self]
    exact hn
  obtain ⟨K, hKV, hK, hrK⟩ := hIR_PV hV_meas r hr_PV
  rw [Measure.restrict_apply hK.measurableSet, Set.inter_eq_left.mpr hKV] at hrK
  exact ⟨K, hKV.trans Set.inter_subset_left, hK, hrK⟩

private lemma ae_eq_zero_of_forall_integral_eval_mul_eq_zero
    [LocallyCompactSpace G]
    {ν : Measure (PontryaginDual G)} [ν.Regular] {h : PontryaginDual G → ℂ}
    (hh : Integrable h ν) (horth : ∀ y : G, ∫ ξ, (ξ y : ℂ) * h ξ ∂ν = 0) :
    h =ᵐ[ν] 0 := by
  have hall_alg : ∀ f ∈ (evalCharStarSubalgebra (G := G)),
      ∫ ξ, (f : PontryaginDual G → ℂ) ξ * h ξ ∂ν = 0 := by
    intro f hf
    have hspan := Algebra.adjoin_eq_span (R := ℂ) (s := Set.range (evalBcf (G := G)))
    rw [submonoid_closure_range_evalBcf] at hspan
    have hmem : f ∈ Submodule.span ℂ (Set.range (evalBcf (G := G))) := hspan ▸ hf
    clear hf
    induction hmem using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨y, rfl⟩ := hx
      simp only [evalBcf_apply]
      exact horth y
    | zero => simp
    | add x₁ x₂ _ _ hx₁ hx₂ =>
      simp only [FunLike.coe_add, Pi.add_apply, add_mul]
      rw [integral_add
        (hh.bdd_mul x₁.continuous.aestronglyMeasurable
          (Filter.Eventually.of_forall fun ξ ↦ x₁.norm_coe_le_norm ξ))
        (hh.bdd_mul x₂.continuous.aestronglyMeasurable
          (Filter.Eventually.of_forall fun ξ ↦ x₂.norm_coe_le_norm ξ)),
        hx₁, hx₂, add_zero]
    | smul c x _ hx =>
      simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, mul_assoc]
      rw [integral_const_mul, hx, mul_zero]
  have hall_conj : ∀ f ∈ (evalCharStarSubalgebra (G := G)),
      ∫ ξ, (f : PontryaginDual G → ℂ) ξ * star (h ξ) ∂ν = 0 := by
    intro f hf
    have h1 := hall_alg (star f) (star_mem hf)
    have h2 : ∫ ξ, starRingEnd ℂ ((f : PontryaginDual G → ℂ) ξ * starRingEnd ℂ (h ξ)) ∂ν = 0 := by
      simpa [mul_comm, RCLike.star_def] using h1
    rw [integral_conj] at h2
    exact (map_eq_zero (starRingEnd ℂ)).mp h2
  have hh_star : Integrable (fun ξ ↦ star (h ξ)) ν :=
    Complex.conjCLE.toContinuousLinearMap.integrable_comp hh
  have hcomp_zero (u : PontryaginDual G → ℝ) (hu : Integrable u ν)
      (hu_orth : ∀ f ∈ (evalCharStarSubalgebra (G := G)),
        ∫ ξ, (f : PontryaginDual G → ℂ) ξ * (u ξ : ℂ) ∂ν = 0) :
      u =ᵐ[ν] 0 := by
    let up : PontryaginDual G → ℝ≥0 := fun ξ ↦ Real.toNNReal (max (u ξ) 0)
    let um : PontryaginDual G → ℝ≥0 := fun ξ ↦ Real.toNNReal (max (-u ξ) 0)
    have hup_meas : AEMeasurable up ν :=
      (hu.aemeasurable.sup aemeasurable_const).real_toNNReal
    have hum_meas : AEMeasurable um ν :=
      (hu.aemeasurable.neg.sup aemeasurable_const).real_toNNReal
    have hup_int : Integrable (fun ξ ↦ max (u ξ) 0) ν := hu.sup (integrable_zero _ _ ν)
    have hum_int : Integrable (fun ξ ↦ max (-u ξ) 0) ν := hu.neg.sup (integrable_zero _ _ ν)
    have hup_lt : ∫⁻ ξ, (up ξ : ℝ≥0∞) ∂ν < ∞ := by
      have hup_eq : (fun ξ ↦ (up ξ : ℝ≥0∞)) = fun ξ ↦ ENNReal.ofReal (max (u ξ) 0) :=
        funext fun ξ ↦ by
          dsimp only [up]
          rw [← ENNReal.ofReal_coe_nnreal, Real.coe_toNNReal _ (le_max_right _ _)]
      rw [hup_eq]
      exact (hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall fun _ ↦ le_max_right _ _)).mp
        hup_int.2
    have hum_lt : ∫⁻ ξ, (um ξ : ℝ≥0∞) ∂ν < ∞ := by
      have hum_eq : (fun ξ ↦ (um ξ : ℝ≥0∞)) = fun ξ ↦ ENNReal.ofReal (max (-u ξ) 0) :=
        funext fun ξ ↦ by
          dsimp only [um]
          rw [← ENNReal.ofReal_coe_nnreal, Real.coe_toNNReal _ (le_max_right _ _)]
      rw [hum_eq]
      exact (hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall fun _ ↦ le_max_right _ _)).mp
        hum_int.2
    let P : Measure (PontryaginDual G) := ν.withDensity fun ξ ↦ (up ξ : ℝ≥0∞)
    let P' : Measure (PontryaginDual G) := ν.withDensity fun ξ ↦ (um ξ : ℝ≥0∞)
    have hP_fin : IsFiniteMeasure P :=
      ⟨by rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ]; exact hup_lt⟩
    have hP'_fin : IsFiniteMeasure P' :=
      ⟨by rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ]; exact hum_lt⟩
    have hP_ir : P.InnerRegular :=
      innerRegular_withDensity_of_isFiniteMeasure hup_meas.coe_nnreal_ennreal hup_lt
    have hP'_ir : P'.InnerRegular :=
      innerRegular_withDensity_of_isFiniteMeasure hum_meas.coe_nnreal_ennreal hum_lt
    have hPP' : P = P' := by
      refine @TauCeti.MeasureTheory.ext_of_forall_mem_subalgebra_integral_eq_of_innerRegular
        (PontryaginDual G) _ _ P P' hP_fin hP'_fin ℂ _ _ _ hP_ir hP'_ir
        (evalCharStarSubalgebra (G := G)) (separatesPoints_evalCharStarSubalgebra (G := G))
        fun f hf ↦ ?_
      dsimp only [P, P']
      rw [integral_withDensity_eq_integral_smul₀ hup_meas,
        integral_withDensity_eq_integral_smul₀ hum_meas]
      have hsmul1 : ∀ ξ, up ξ • (f : PontryaginDual G → ℂ) ξ =
          (f : PontryaginDual G → ℂ) ξ * ((max (u ξ) 0 : ℝ) : ℂ) := fun ξ ↦ by
        rw [NNReal.smul_def, Real.coe_toNNReal _ (le_max_right _ _), Complex.real_smul, mul_comm]
      have hsmul2 : ∀ ξ, um ξ • (f : PontryaginDual G → ℂ) ξ =
          (f : PontryaginDual G → ℂ) ξ * ((max (-u ξ) 0 : ℝ) : ℂ) := fun ξ ↦ by
        rw [NNReal.smul_def, Real.coe_toNNReal _ (le_max_right _ _), Complex.real_smul, mul_comm]
      simp_rw [hsmul1, hsmul2]
      have hsub := hu_orth f hf
      have hdecomp : ∀ ξ, (f : PontryaginDual G → ℂ) ξ * (u ξ : ℂ) =
          (f : PontryaginDual G → ℂ) ξ * ((max (u ξ) 0 : ℝ) : ℂ) -
            (f : PontryaginDual G → ℂ) ξ * ((max (-u ξ) 0 : ℝ) : ℂ) := by
        intro ξ
        have hu_split : u ξ = max (u ξ) 0 - max (-u ξ) 0 := by
          rcases le_total 0 (u ξ) with h0 | h0
          · rw [max_eq_left h0, max_eq_right (neg_nonpos.mpr h0), sub_zero]
          · rw [max_eq_right h0, max_eq_left (neg_nonneg.mpr h0), zero_sub, neg_neg]
        conv_lhs => rw [hu_split]
        rw [Complex.ofReal_sub, mul_sub]
      rw [integral_congr_ae (Filter.Eventually.of_forall hdecomp)] at hsub
      have hi1 : Integrable (fun ξ ↦ (f : PontryaginDual G → ℂ) ξ * ((max (u ξ) 0 : ℝ) : ℂ)) ν :=
        (hup_int.ofReal).bdd_mul f.continuous.aestronglyMeasurable
          (Filter.Eventually.of_forall fun ξ ↦ f.norm_coe_le_norm ξ)
      have hi2 : Integrable (fun ξ ↦ (f : PontryaginDual G → ℂ) ξ * ((max (-u ξ) 0 : ℝ) : ℂ)) ν :=
        (hum_int.ofReal).bdd_mul f.continuous.aestronglyMeasurable
          (Filter.Eventually.of_forall fun ξ ↦ f.norm_coe_le_norm ξ)
      rw [integral_sub hi1 hi2] at hsub
      exact sub_eq_zero.mp hsub
    have hae_dens : (fun ξ ↦ (up ξ : ℝ≥0∞)) =ᵐ[ν] fun ξ ↦ (um ξ : ℝ≥0∞) :=
      (withDensity_eq_iff hup_meas.coe_nnreal_ennreal hum_meas.coe_nnreal_ennreal hup_lt.ne).mp hPP'
    filter_upwards [hae_dens] with ξ hξ
    have hreal : max (u ξ) 0 = max (-u ξ) 0 := by
      have := congrArg (fun x : ℝ≥0∞ ↦ (ENNReal.toNNReal x : ℝ)) hξ
      simpa [up, um, Real.coe_toNNReal _ (le_max_right _ _)] using this
    rcases le_total 0 (u ξ) with h0 | h0
    · simp only [max_eq_left h0, max_eq_right (neg_nonpos.mpr h0)] at hreal; exact hreal
    · simp only [max_eq_right h0, max_eq_left (neg_nonneg.mpr h0)] at hreal
      exact neg_eq_zero.mp hreal.symm
  have hre : (fun ξ ↦ (h ξ).re) =ᵐ[ν] 0 := by
    refine hcomp_zero (fun ξ ↦ (h ξ).re) hh.re fun f hf ↦ ?_
    have hsum : ∫ ξ, ((f : PontryaginDual G → ℂ) ξ * h ξ +
        (f : PontryaginDual G → ℂ) ξ * star (h ξ)) ∂ν = 0 := by
      rw [integral_add
        (hh.bdd_mul f.continuous.aestronglyMeasurable
          (Filter.Eventually.of_forall fun ξ ↦ f.norm_coe_le_norm ξ))
        (hh_star.bdd_mul f.continuous.aestronglyMeasurable
          (Filter.Eventually.of_forall fun ξ ↦ f.norm_coe_le_norm ξ)),
        hall_alg f hf, hall_conj f hf, add_zero]
    have hpt : ∀ ξ, (f : PontryaginDual G → ℂ) ξ * h ξ +
        (f : PontryaginDual G → ℂ) ξ * star (h ξ) =
        (2 : ℂ) * ((f : PontryaginDual G → ℂ) ξ * ((h ξ).re : ℂ)) := by
      intro ξ; rw [← mul_add, RCLike.star_def, Complex.add_conj]; push_cast; ring
    simp_rw [hpt, integral_const_mul] at hsum
    exact mul_eq_zero.mp hsum |>.resolve_left (by norm_num)
  have him : (fun ξ ↦ (h ξ).im) =ᵐ[ν] 0 := by
    refine hcomp_zero (fun ξ ↦ (h ξ).im) hh.im fun f hf ↦ ?_
    have hsub : ∫ ξ, ((f : PontryaginDual G → ℂ) ξ * h ξ -
        (f : PontryaginDual G → ℂ) ξ * star (h ξ)) ∂ν = 0 := by
      rw [integral_sub
        (hh.bdd_mul f.continuous.aestronglyMeasurable
          (Filter.Eventually.of_forall fun ξ ↦ f.norm_coe_le_norm ξ))
        (hh_star.bdd_mul f.continuous.aestronglyMeasurable
          (Filter.Eventually.of_forall fun ξ ↦ f.norm_coe_le_norm ξ)),
        hall_alg f hf, hall_conj f hf, sub_zero]
    have hpt : ∀ ξ, (f : PontryaginDual G → ℂ) ξ * h ξ -
        (f : PontryaginDual G → ℂ) ξ * star (h ξ) =
        (2 * Complex.I) * ((f : PontryaginDual G → ℂ) ξ * ((h ξ).im : ℂ)) := by
      intro ξ; rw [← mul_sub, RCLike.star_def, Complex.sub_conj]; push_cast; ring
    simp_rw [hpt, integral_const_mul] at hsub
    exact mul_eq_zero.mp hsub |>.resolve_left (by simp)
  filter_upwards [hre, him] with ξ hξ_re hξ_im
  exact Complex.ext hξ_re hξ_im

end EvalChar

/-! ### Operator Plancherel Unitary Isomorphism and Strong Reconstruction -/

section PlancherelTheorem

variable {G H : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G]
  {μ : Measure G} [μ.IsHaarMeasure] [μ.Regular]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H]
  {U : G → H →L[ℂ] H} {m : G → G → Circle}

private lemma surjective_quantumFourierPlancherelLI {hU : IsContUnitaryProjectiveRep U m}
    (hm : hU.IsHeisenbergMultiplier) (hirr : IsTopIrreducible U)
    (hsq : IsSquareIntegrableProjRep U μ) :
    Function.Surjective (quantumFourierPlancherelLI hm hirr hsq) := by
  let F := quantumFourierPlancherelLI hm hirr hsq
  let K : Submodule ℂ (Lp ℂ 2 (hm.plancherelMeasure hirr hsq)) :=
    LinearMap.range F.toLinearMap
  have hK_closed : IsClosed (K : Set (Lp ℂ 2 (hm.plancherelMeasure hirr hsq))) :=
    F.isometry.isClosedEmbedding.isClosed_range
  have : CompleteSpace K := hK_closed.completeSpace_coe
  have hK_orth : Kᗮ = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro g hg
    rw [Submodule.mem_orthogonal] at hg
    have hinner_rankOne : ∀ α β : H,
        ∫ ξ, star ⟪hm.dualOp ξ α, β⟫_ℂ * (g : PontryaginDual G → ℂ) ξ
          ∂(hm.plancherelMeasure hirr hsq) = 0 := by
      intro α β
      have hmem : SchattenSpace.rankOne (𝕜 := ℂ) 2 one_le_two α β ∈ (rankOneSubmodule (H := H)) :=
        Submodule.subset_span ⟨(α, β), rfl⟩
      have h0 : ⟪F (SchattenSpace.rankOne (𝕜 := ℂ) 2 one_le_two α β), g⟫_ℂ = 0 :=
        hg _ ⟨SchattenSpace.rankOne (𝕜 := ℂ) 2 one_le_two α β, rfl⟩
      rw [L2.inner_def] at h0
      have hae : (fun ξ ↦ ⟪(F (SchattenSpace.rankOne (𝕜 := ℂ) 2 one_le_two α β) :
          PontryaginDual G → ℂ) ξ, (g : PontryaginDual G → ℂ) ξ⟫_ℂ) =ᵐ[
            hm.plancherelMeasure hirr hsq]
          fun ξ ↦ star ⟪hm.dualOp ξ α, β⟫_ℂ * (g : PontryaginDual G → ℂ) ξ := by
        have hF_eq := quantumFourierPlancherelLI_of_mem hm hirr hsq hmem
        filter_upwards [(memLp_of_mem_rankOneSubmodule hm hirr hsq hmem).coeFn_toLp] with ξ hξ
        have hclm : (toTraceClassOfMem hmem).toContinuousLinearMap = rankOne ℂ β α := by
          ext v
          exact congrFun (congrArg DFunLike.coe
            (SchattenSpace.toContinuousLinearMap_rankOne (𝕜 := ℂ) 2 one_le_two α β)) v
        rw [hF_eq, hξ, RCLike.inner_apply (𝕜 := ℂ), mul_comm, RCLike.star_def,
          quantumFourierOfTraceClass_def, hclm, ← quantumFourierOfCLM_def,
          quantumFourierOfCLM_rankOne]
      rwa [integral_congr_ae hae] at h0
    have hae_zero : ∀ α β : H,
        (fun ξ ↦ star ⟪hm.dualOp ξ α, β⟫_ℂ * (g : PontryaginDual G → ℂ) ξ) =ᵐ[
          hm.plancherelMeasure hirr hsq] 0 := by
      intro α β
      have hcoeff := hm.memLp_inner_dualOp_two hirr hsq α β
      have hint_prod : Integrable
          (fun ξ ↦ star ⟪hm.dualOp ξ α, β⟫_ℂ * (g : PontryaginDual G → ℂ) ξ)
          (hm.plancherelMeasure hirr hsq) := by
        refine (L2.integrable_inner (hcoeff.toLp _) g).congr ?_
        filter_upwards [hcoeff.coeFn_toLp] with ξ hξ
        simp [hξ, mul_comm, RCLike.star_def]
      refine @ae_eq_zero_of_forall_integral_eval_mul_eq_zero G _ _ _ _
        (hm.plancherelMeasure hirr hsq) (hm.regular_plancherelMeasure hirr hsq) _
        hint_prod fun y ↦ ?_
      have hshift := hinner_rankOne (U y α) (U y β)
      have hpt : ∀ ξ : PontryaginDual G,
          star ⟪hm.dualOp ξ (U y α), U y β⟫_ℂ = (ξ y : ℂ) * star ⟪hm.dualOp ξ α, β⟫_ℂ := by
        intro ξ
        set x : G := hm.symplecticEquiv.symm ξ
        have hξx : hm.symplecticEquiv x = ξ := hm.symplecticEquiv.apply_symm_apply ξ
        have hcomm : ⟪U x (U y α), U y β⟫_ℂ =
            star (symplecticBicharacter m x y : ℂ) * ⟪U x α, β⟫_ℂ := by
          rw [hU.comm_eq_symplecticBicharacter_apply x y α, inner_smul_left,
            hU.inner_map_map y, RCLike.star_def]
        have hxi_eval : (symplecticBicharacter m x y : ℂ) = (ξ y : ℂ) := by
          rw [← hξx, hm.symplecticEquiv_apply_apply]
        rw [hm.dualOp_def ξ, hcomm, star_mul', star_star, hxi_eval]
      simp_rw [hpt, mul_assoc] at hshift; exact hshift
    obtain ⟨u, hu⟩ := exists_ne (0 : H)
    let ν := hm.plancherelMeasure hirr hsq
    have : ν.Regular := hm.regular_plancherelMeasure hirr hsq
    obtain ⟨t, ⟨Kc, hKc, rfl⟩, ht_ae⟩ :=
      (MemLp.aefinStronglyMeasurable (Lp.memLp g) (by simp)).exists_isSigmaCompact
    have hK_sep : ∀ n : ℕ, ∃ C : Set H, C.Countable ∧
        (fun ξ : PontryaginDual G ↦ hm.dualOp ξ u) '' Kc n ⊆ closure C :=
      fun n ↦ ((hKc n).image (hm.continuous_dualOp_apply u)).isSeparable
    choose C hCc hCsub using hK_sep
    have hae_C : ∀ n : ℕ, ∀ᵐ ξ ∂ν,
        ∀ b ∈ C n, star ⟪hm.dualOp ξ u, b⟫_ℂ * (g : PontryaginDual G → ℂ) ξ = 0 := by
      intro n
      have : Countable (C n) := (hCc n).to_subtype
      exact (ae_all_iff.mpr fun b : C n ↦ hae_zero u b.val).mono fun ξ hξ b hb ↦ hξ ⟨b, hb⟩
    have hae_all : ∀ᵐ ξ ∂ν, ∀ n : ℕ,
        ∀ b ∈ C n, star ⟪hm.dualOp ξ u, b⟫_ℂ * (g : PontryaginDual G → ℂ) ξ = 0 :=
      ae_all_iff.mpr hae_C
    have hS_meas : MeasurableSet (⋃ n, Kc n) :=
      MeasurableSet.iUnion fun n ↦ (hKc n).isClosed.measurableSet
    have h_out : ∀ᵐ ξ ∂ν, ξ ∉ ⋃ n, Kc n → (g : PontryaginDual G → ℂ) ξ = 0 :=
      (ae_restrict_iff' hS_meas.compl).mp (ht_ae : (g : PontryaginDual G → ℂ) =ᵐ[ν.restrict _] 0)
    apply Lp.ext
    filter_upwards [hae_all, h_out, Lp.coeFn_zero ℂ 2 ν] with ξ hξ hξ_out h0
    rw [h0, Pi.zero_apply]
    by_contra hg_ne
    have hξ_mem : ξ ∈ ⋃ n, Kc n := by
      by_contra hnot
      exact hg_ne (hξ_out hnot)
    obtain ⟨n, hξn⟩ := Set.mem_iUnion.mp hξ_mem
    have hinner_C : ∀ b ∈ C n, ⟪hm.dualOp ξ u, b⟫_ℂ = 0 := fun b hb ↦
      star_eq_zero.mp ((mul_eq_zero.mp (hξ n b hb)).resolve_right hg_ne)
    have hinner_cl : ∀ y ∈ closure (C n), ⟪hm.dualOp ξ u, y⟫_ℂ = 0 :=
      (isClosed_eq (continuous_const.inner continuous_id) continuous_const).closure_subset_iff.mpr
        hinner_C
    have hu0 : ⟪hm.dualOp ξ u, hm.dualOp ξ u⟫_ℂ = 0 :=
      hinner_cl _ (hCsub n ⟨ξ, hξn, rfl⟩)
    rw [inner_self_eq_zero] at hu0
    have hnorm := hm.norm_dualOp_apply ξ u
    rw [hu0, norm_zero] at hnorm
    exact hu (norm_eq_zero.mp hnorm.symm)
  have hK_top : K = ⊤ := by
    rw [← Submodule.orthogonal_orthogonal K, hK_orth, Submodule.bot_orthogonal_eq_top]
  intro g
  have hg_mem : g ∈ (⊤ : Submodule ℂ (Lp ℂ 2 (hm.plancherelMeasure hirr hsq))) :=
    Submodule.mem_top
  rw [← hK_top] at hg_mem; exact hg_mem

/-- The **Operator Plancherel Unitary Isomorphism**
$\mathcal{F}_U : S_2(H) \xrightarrow{\sim} L^2(\widehat{G}, \nu_U)$ onto the canonical
Plancherel–Weyl dual $L^2$ space. -/
def quantumFourierPlancherel {hU : IsContUnitaryProjectiveRep U m}
    (hm : hU.IsHeisenbergMultiplier) (hirr : IsTopIrreducible U)
    (hsq : IsSquareIntegrableProjRep U μ) :
    SchattenEnd ℂ H 2 one_le_two ≃ₗᵢ[ℂ] Lp ℂ 2 (hm.plancherelMeasure hirr hsq) :=
  LinearIsometryEquiv.ofSurjective
    (quantumFourierPlancherelLI hm hirr hsq)
    (surjective_quantumFourierPlancherelLI hm hirr hsq)

/-- On rank-one operators `SchattenSpace.rankOne 2 one_le_two α β`
($x \mapsto \langle \alpha, x \rangle \beta$), `quantumFourierPlancherel` agrees almost everywhere
with $\xi \mapsto \langle U_\xi \alpha, \beta \rangle$. -/
theorem quantumFourierPlancherel_rankOne_ae_eq {hU : IsContUnitaryProjectiveRep U m}
    (hm : hU.IsHeisenbergMultiplier) (hirr : IsTopIrreducible U)
    (hsq : IsSquareIntegrableProjRep U μ) (α β : H) :
    (quantumFourierPlancherel hm hirr hsq
      (SchattenSpace.rankOne (𝕜 := ℂ) 2 one_le_two α β) : PontryaginDual G → ℂ) =ᵐ[
        hm.plancherelMeasure hirr hsq]
      fun ξ ↦ ⟪hm.dualOp ξ α, β⟫_ℂ := by
  have hmem : SchattenSpace.rankOne (𝕜 := ℂ) 2 one_le_two α β ∈ (rankOneSubmodule (H := H)) :=
    Submodule.subset_span ⟨(α, β), rfl⟩
  have heq : quantumFourierPlancherel hm hirr hsq
      (SchattenSpace.rankOne (𝕜 := ℂ) 2 one_le_two α β) =
      (memLp_of_mem_rankOneSubmodule hm hirr hsq hmem).toLp
        (quantumFourierOfTraceClass hm (toTraceClassOfMem hmem)) :=
    quantumFourierPlancherelLI_of_mem hm hirr hsq hmem
  filter_upwards [(memLp_of_mem_rankOneSubmodule hm hirr hsq hmem).coeFn_toLp] with ξ hξ
  have hclm : (toTraceClassOfMem hmem).toContinuousLinearMap = rankOne ℂ β α := by
    ext v
    exact congrFun (congrArg DFunLike.coe
      (SchattenSpace.toContinuousLinearMap_rankOne (𝕜 := ℂ) 2 one_le_two α β)) v
  rw [heq, hξ, quantumFourierOfTraceClass_def, hclm, ← quantumFourierOfCLM_def,
    quantumFourierOfCLM_rankOne]

/-- Consistency of `quantumFourierPlancherel` with `quantumFourierOfTraceClass` on $S_1(H)$:
for every trace-class operator $T \in S_1(H)$, $\mathcal{F}_U(T)$ in $L^2(\widehat{G}, \nu_U)$
agrees $\nu_U$-almost everywhere with the pointwise trace formula
$\xi \mapsto \mathrm{tr}(T U_\xi^*)$. -/
theorem quantumFourierPlancherel_ofLe_ae_eq {hU : IsContUnitaryProjectiveRep U m}
    (hm : hU.IsHeisenbergMultiplier) (hirr : IsTopIrreducible U)
    (hsq : IsSquareIntegrableProjRep U μ) (T : SchattenEnd ℂ H 1 le_rfl) :
    (quantumFourierPlancherel hm hirr hsq
      (T.ofLe one_le_two one_le_two) : PontryaginDual G → ℂ) =ᵐ[
        hm.plancherelMeasure hirr hsq]
      quantumFourierOfTraceClass hm T := by
  let ν := hm.plancherelMeasure hirr hsq
  have hseq : ∀ n : ℕ, ∃ (k : ℕ) (α β : Fin k → H),
      ‖T - ∑ i : Fin k, SchattenSpace.rankOne (𝕜 := ℂ) 1 le_rfl (α i) (β i)‖ <
        ((n + 1 : ℝ))⁻¹ :=
    fun n ↦ exists_finset_sum_rankOne_norm_sub_lt T (by positivity)
  choose k α β hk using hseq
  let R₁ : ℕ → SchattenEnd ℂ H 1 le_rfl :=
    fun n ↦ ∑ i : Fin (k n), SchattenSpace.rankOne (𝕜 := ℂ) 1 le_rfl (α n i) (β n i)
  let R₂ : ℕ → SchattenEnd ℂ H 2 one_le_two :=
    fun n ↦ ∑ i : Fin (k n), SchattenSpace.rankOne (𝕜 := ℂ) 2 one_le_two (α n i) (β n i)
  have hR₂_eq : ∀ n, R₂ n = (R₁ n).ofLe one_le_two one_le_two := by
    intro n; ext v; dsimp only [R₁, R₂]
    induction (Finset.univ : Finset (Fin (k n))) using Finset.induction_on with
    | empty => simp
    | insert a s ha ih => simp [Finset.sum_insert ha, ih]
  have hR₁_tendsto : Tendsto R₁ atTop (𝓝 T) := by
    rw [Metric.tendsto_atTop]; intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_gt ε⁻¹
    refine ⟨N, fun n hn ↦ ?_⟩
    rw [dist_comm, dist_eq_norm]
    calc ‖T - R₁ n‖ < ((n + 1 : ℝ))⁻¹ := hk n
      _ < ε := by
        rw [inv_lt_comm₀ (by positivity) hε]
        have : (N : ℝ) ≤ n + 1 := by exact_mod_cast Nat.le_succ_of_le hn
        linarith
  have hR₂_tendsto : Tendsto R₂ atTop (𝓝 (T.ofLe one_le_two one_le_two)) := by
    rw [Metric.tendsto_atTop] at hR₁_tendsto ⊢; intro ε hε
    obtain ⟨N, hN⟩ := hR₁_tendsto ε hε
    refine ⟨N, fun n hn ↦ ?_⟩
    rw [hR₂_eq n]
    have hsub : (R₁ n).ofLe one_le_two one_le_two - T.ofLe one_le_two one_le_two =
        (R₁ n - T).ofLe one_le_two one_le_two := by
      ext v; simp [TauCeti.OperatorGauge.Carrier.toContinuousLinearMap_sub]
    rw [dist_eq_norm, hsub]
    exact (SchattenSpace.norm_le_of_le one_le_two one_le_two _).trans_lt
      (by simpa [dist_eq_norm] using hN n hn)
  have hF_tendsto : Tendsto (fun n ↦ quantumFourierPlancherel hm hirr hsq (R₂ n))
      atTop (𝓝 (quantumFourierPlancherel hm hirr hsq (T.ofLe one_le_two one_le_two))) :=
    (quantumFourierPlancherel hm hirr hsq).continuous.tendsto _ |>.comp hR₂_tendsto
  obtain ⟨ns, hns_mono, hns_ae⟩ :=
    (tendstoInMeasure_of_tendsto_Lp hF_tendsto).exists_seq_tendsto_ae
  have hR₂_ae : ∀ n, (quantumFourierPlancherel hm hirr hsq (R₂ n) : PontryaginDual G → ℂ) =ᵐ[ν]
      quantumFourierOfTraceClass hm (R₁ n) := by
    intro n
    have hmem : R₂ n ∈ (rankOneSubmodule (H := H)) :=
      Submodule.sum_mem _ fun i _ ↦ Submodule.subset_span ⟨(α n i, β n i), rfl⟩
    have heq : quantumFourierPlancherel hm hirr hsq (R₂ n) =
        (memLp_of_mem_rankOneSubmodule hm hirr hsq hmem).toLp
          (quantumFourierOfTraceClass hm (toTraceClassOfMem hmem)) :=
      quantumFourierPlancherelLI_of_mem hm hirr hsq hmem
    have hT_eq : toTraceClassOfMem hmem = R₁ n := by
      ext v
      have h1 : (toTraceClassOfMem hmem).toContinuousLinearMap v =
          (R₂ n).toContinuousLinearMap v := rfl
      rw [h1, hR₂_eq n]; simp
    filter_upwards [(memLp_of_mem_rankOneSubmodule hm hirr hsq hmem).coeFn_toLp] with ξ hξ
    rw [heq, hξ, hT_eq]
  filter_upwards [hns_ae, ae_all_iff.mpr fun k' ↦ hR₂_ae (ns k')] with ξ hξ_lim hξ_eq
  have hpt_lim : Tendsto (fun k' ↦ quantumFourierOfTraceClass hm (R₁ (ns k')) ξ)
      atTop (𝓝 (quantumFourierOfTraceClass hm T ξ)) := by
    rw [Metric.tendsto_atTop] at hR₁_tendsto ⊢; intro ε hε
    obtain ⟨N, hN⟩ := hR₁_tendsto ε hε
    refine ⟨N, fun k' hk' ↦ ?_⟩
    rw [dist_eq_norm, ← quantumFourierOfTraceClass_sub]
    have hN' : ‖R₁ (ns k') - T‖ < ε := by
      simpa [dist_eq_norm] using hN (ns k') (hk'.trans (hns_mono.id_le k'))
    exact (norm_quantumFourierOfTraceClass_le hm _ ξ).trans_lt hN'
  exact tendsto_nhds_unique (hξ_lim.congr hξ_eq) hpt_lim

/-- $L^2$ inner-product pairing of $\mathcal{F}_U(T)$ against a rank-one operator
`SchattenSpace.rankOne 2 one_le_two β α` ($x \mapsto \langle \beta, x \rangle \alpha$):
$\langle \mathcal{F}_U(\langle \beta, \cdot \rangle \alpha), \mathcal{F}_U(T) \rangle_{L^2(\nu_U)} =
\langle \alpha, T\beta \rangle$ for every $T \in S_2(H)$ and $\alpha, \beta \in H$. -/
theorem inner_quantumFourierPlancherel_rankOne {hU : IsContUnitaryProjectiveRep U m}
    (hm : hU.IsHeisenbergMultiplier) (hirr : IsTopIrreducible U)
    (hsq : IsSquareIntegrableProjRep U μ) (α β : H) (T : SchattenEnd ℂ H 2 one_le_two) :
    ⟪quantumFourierPlancherel hm hirr hsq (SchattenSpace.rankOne (𝕜 := ℂ) 2 one_le_two β α),
      quantumFourierPlancherel hm hirr hsq T⟫_ℂ =
      ⟪α, T.toContinuousLinearMap β⟫_ℂ := by
  let F := quantumFourierPlancherel hm hirr hsq
  let r₀ := SchattenSpace.rankOne (𝕜 := ℂ) 2 one_le_two β α
  have h_sum (n : ℕ) (u v : Fin n → H) :
      ⟪F r₀, F (∑ i : Fin n, SchattenSpace.rankOne (𝕜 := ℂ) 2 one_le_two (u i) (v i))⟫_ℂ =
        ⟪α, (∑ i : Fin n,
          SchattenSpace.rankOne (𝕜 := ℂ) 2 one_le_two (u i) (v i)).toContinuousLinearMap
          β⟫_ℂ := by
    simp only [map_sum, inner_sum (𝕜 := ℂ)]
    have hclm :
        (∑ i : Fin n, SchattenSpace.rankOne (𝕜 := ℂ) 2 one_le_two (u i) (v i)).toContinuousLinearMap
          = ∑ i : Fin n, rankOne ℂ (v i) (u i) := by
      induction (Finset.univ : Finset (Fin n)) using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        simp [Finset.sum_insert ha, ih, SchattenSpace.toContinuousLinearMap_rankOne, ← rankOne_def]
    rw [hclm, sum_apply, inner_sum (𝕜 := ℂ)]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [L2.inner_def]
    have hae : (fun ξ ↦ ⟪(F r₀ : PontryaginDual G → ℂ) ξ,
        (F (SchattenSpace.rankOne (𝕜 := ℂ) 2 one_le_two (u i) (v i)) :
          PontryaginDual G → ℂ) ξ⟫_ℂ) =ᵐ[hm.plancherelMeasure hirr hsq]
        fun ξ ↦ star ⟪hm.dualOp ξ β, α⟫_ℂ * ⟪hm.dualOp ξ (u i), v i⟫_ℂ := by
      filter_upwards [quantumFourierPlancherel_rankOne_ae_eq hm hirr hsq β α,
        quantumFourierPlancherel_rankOne_ae_eq hm hirr hsq (u i) (v i)] with ξ h1 h2
      rw [h1, h2, RCLike.inner_apply (𝕜 := ℂ), mul_comm, RCLike.star_def]
    rw [integral_congr_ae hae, hm.integral_conj_inner_dualOp_mul hirr hsq,
      rankOne_apply, inner_smul_right (𝕜 := ℂ), mul_comm]
  have h_tendsto : ∀ ε > 0,
      ‖⟪F r₀, F T⟫_ℂ - ⟪α, T.toContinuousLinearMap β⟫_ℂ‖ ≤ ε := by
    intro ε hε
    let C : ℝ := ‖F r₀‖ + ‖α‖ * ‖β‖ + 1
    have hC : 0 < C := by positivity
    obtain ⟨n, u, v, hR_lt⟩ := exists_finset_sum_rankOne_norm_sub_lt T (div_pos hε hC)
    let R : SchattenEnd ℂ H 2 one_le_two :=
      ∑ i : Fin n, SchattenSpace.rankOne (𝕜 := ℂ) 2 one_le_two (u i) (v i)
    have hdiff1 : ‖⟪F r₀, F T⟫_ℂ - ⟪F r₀, F R⟫_ℂ‖ ≤ ‖F r₀‖ * ‖T - R‖ := by
      rw [← inner_sub_right, ← map_sub]
      calc ‖⟪F r₀, F (T - R)⟫_ℂ‖ ≤ ‖F r₀‖ * ‖F (T - R)‖ := norm_inner_le_norm _ _
        _ = ‖F r₀‖ * ‖T - R‖ := by rw [F.norm_map (T - R)]
    have hdiff2 : ‖⟪α, R.toContinuousLinearMap β⟫_ℂ - ⟪α, T.toContinuousLinearMap β⟫_ℂ‖ ≤
        (‖α‖ * ‖β‖) * ‖T - R‖ := by
      rw [← inner_sub_right, ← sub_apply]
      calc ‖⟪α, (R - T).toContinuousLinearMap β⟫_ℂ‖
          ≤ ‖α‖ * ‖(R - T).toContinuousLinearMap β‖ := norm_inner_le_norm _ _
        _ ≤ ‖α‖ * (‖(R - T).toContinuousLinearMap‖ * ‖β‖) :=
            mul_le_mul_of_nonneg_left ((R - T).toContinuousLinearMap.le_opNorm β) (norm_nonneg _)
        _ ≤ ‖α‖ * (‖R - T‖ * ‖β‖) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right
                (TauCeti.OperatorGauge.Carrier.norm_toContinuousLinearMap_le (R - T))
                (norm_nonneg _))
              (norm_nonneg _)
        _ = (‖α‖ * ‖β‖) * ‖T - R‖ := by rw [norm_sub_rev]; ring
    calc ‖⟪F r₀, F T⟫_ℂ - ⟪α, T.toContinuousLinearMap β⟫_ℂ‖
        ≤ ‖⟪F r₀, F T⟫_ℂ - ⟪F r₀, F R⟫_ℂ‖ +
            ‖⟪F r₀, F R⟫_ℂ - ⟪α, T.toContinuousLinearMap β⟫_ℂ‖ := by
          simpa using norm_sub_le_norm_sub_add_norm_sub
            ⟪F r₀, F T⟫_ℂ ⟪F r₀, F R⟫_ℂ ⟪α, T.toContinuousLinearMap β⟫_ℂ
      _ = ‖⟪F r₀, F T⟫_ℂ - ⟪F r₀, F R⟫_ℂ‖ +
            ‖⟪α, R.toContinuousLinearMap β⟫_ℂ - ⟪α, T.toContinuousLinearMap β⟫_ℂ‖ := by
          rw [h_sum n u v]
      _ ≤ ‖F r₀‖ * ‖T - R‖ + (‖α‖ * ‖β‖) * ‖T - R‖ := add_le_add hdiff1 hdiff2
      _ = (‖F r₀‖ + ‖α‖ * ‖β‖) * ‖T - R‖ := by ring
      _ ≤ C * (ε / C) := by
          have : ‖F r₀‖ + ‖α‖ * ‖β‖ ≤ C := by dsimp [C]; linarith
          exact mul_le_mul this hR_lt.le (norm_nonneg _) hC.le
      _ = ε := mul_div_cancel₀ ε hC.ne'
  exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm
    (le_of_forall_pos_le_add fun ε hε ↦ by linarith [h_tendsto ε hε]) (norm_nonneg _)))

/-- **Strong Operator Reconstruction Formula**: if $T \in S_2(H)$ has Plancherel transform
$\mathcal{F}_U(T)$ represented almost everywhere by an integrable function
$f \in L^1(\widehat{G}, \nu_U)$, then $T$ equals the Bochner integral
$\mathcal{F}_U^{-1}(f) = \int_{\widehat{G}} f(\xi) U_\xi \, d\nu_U(\xi)$ in $\mathcal{B}(H)$. -/
theorem eq_invQuantumFourier_of_ae_eq {hU : IsContUnitaryProjectiveRep U m}
    (hm : hU.IsHeisenbergMultiplier) (hirr : IsTopIrreducible U)
    (hsq : IsSquareIntegrableProjRep U μ) (T : SchattenEnd ℂ H 2 one_le_two)
    {f : PontryaginDual G → ℂ} (hf : Integrable f (hm.plancherelMeasure hirr hsq))
    (hTf : (quantumFourierPlancherel hm hirr hsq T : PontryaginDual G → ℂ)
      =ᵐ[hm.plancherelMeasure hirr hsq] f) :
    T.toContinuousLinearMap = invQuantumFourier hm hirr hsq f hf := by
  ext β
  refine ext_inner_left ℂ fun α ↦ ?_
  rw [invQuantumFourier_apply]
  have hboch : ⟪α, ∫ ξ, f ξ • hm.dualOp ξ β ∂(hm.plancherelMeasure hirr hsq)⟫_ℂ =
      ∫ ξ, ⟪α, f ξ • hm.dualOp ξ β⟫_ℂ ∂(hm.plancherelMeasure hirr hsq) :=
    ((innerSL ℂ α).integral_comp_comm (integrable_smul_dualOp_apply hm hirr hsq hf β)).symm
  rw [hboch, ← inner_quantumFourierPlancherel_rankOne hm hirr hsq α β T, L2.inner_def]
  have hae : (fun ξ ↦ ⟪(quantumFourierPlancherel hm hirr hsq
      (SchattenSpace.rankOne (𝕜 := ℂ) 2 one_le_two β α) : PontryaginDual G → ℂ) ξ,
      (quantumFourierPlancherel hm hirr hsq T : PontryaginDual G → ℂ) ξ⟫_ℂ) =ᵐ[
        hm.plancherelMeasure hirr hsq]
      fun ξ ↦ ⟪α, f ξ • hm.dualOp ξ β⟫_ℂ := by
    filter_upwards [quantumFourierPlancherel_rankOne_ae_eq hm hirr hsq β α, hTf] with ξ h1 h2
    rw [h1, h2, inner_smul_right (𝕜 := ℂ), ← inner_conj_symm (𝕜 := ℂ) (hm.dualOp ξ β) α,
      RCLike.inner_apply (𝕜 := ℂ), starRingEnd_self_apply, mul_comm]
  exact integral_congr_ae hae

end PlancherelTheorem

end QuantumHarmonic
