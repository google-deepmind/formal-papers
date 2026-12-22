module

public import PaperLib.Probability.Independence.DependencyGraph
public import PaperLib.Probability.Percolation.DependentDominationBase

import Mathlib.MeasureTheory.Function.ConditionalExpectation.Indicator
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Probability.ConditionalExpectation
import Mathlib.Probability.Independence.Integration
import TauCeti.Probability.Independence.DisjointBlocks
import TauCeti.Probability.Independence.InfinitePi
import TauCeti.Probability.Independence.Sup

/-!
# Domination of Bounded-Degree-Dependent Random Fields by Product Measures

This module formalizes the Liggett–Schonmann–Stacey domination theorem (*Ann. Probab.* **25**
(1997), 71–95) in Lean with standard axioms, proving both conditional domination given a
sub-$\sigma$-algebra $\mathcal{G}$ (with exact independence of the coupled product configuration
from $\mathcal{G}$) and unconditional domination for bounded-degree-dependent Boolean random fields
over countable graphs, building on `PaperLib.Probability.Percolation.DependentDominationBase`
and `PaperLib.Probability.Independence.DependencyGraph`:

1. **Conditional and unconditional Liggett–Schonmann–Stacey domination**:
   auxiliary Bernoulli thinning, division-free strong induction on finite cylinder cardinalities,
   and sequential conditional quantile coupling yielding
   `ProbabilityTheory.exists_indep_bernoulliHomMeasure_le_of_cond_graphDependent`, together with
   unconditional random-variable and measure-level couplings
   `ProbabilityTheory.exists_bernoulliHomMeasure_le_of_graphDependent` and
   `ProbabilityTheory.exists_measure_coupling_bernoulliHomMeasure_le_of_graphDependent`.
2. **One-dimensional $1$-dependent specialization and sharpness witness**:
   neighbor-degree bound on `SimpleGraph.natLineGraph`
   (`ProbabilityTheory.neighborSet_natLineGraph_finite_and_ncard_le_two`), conditional domination
   `ProbabilityTheory.exists_indep_bernoulliHomMeasure_le_of_oneDependent`, and sharpness on the
   canonical moving-conjunction field `ProbabilityTheory.movingConjField`
   (`ProbabilityTheory.isGraphDependent_movingConjField`,
   `ProbabilityTheory.not_exists_coupling_bernoulliHomMeasure_le_movingConjField`) refuting
   stochastic domination of $\mathrm{Ber}(p)^{\otimes \mathbb{N}}$ for every $p \ge 1/4$ despite
   exact marginal open probability $1/4$.

## Main declarations

- `ProbabilityTheory.exists_indep_bernoulliHomMeasure_le_of_cond_graphDependent`: conditional
  Liggett–Schonmann–Stacey domination with independence from `mG`.
- `ProbabilityTheory.exists_bernoulliHomMeasure_le_of_graphDependent`,
  `ProbabilityTheory.exists_measure_coupling_bernoulliHomMeasure_le_of_graphDependent`:
  unconditional Liggett–Schonmann–Stacey couplings.
- `ProbabilityTheory.neighborSet_natLineGraph_finite_and_ncard_le_two`,
  `ProbabilityTheory.exists_indep_bernoulliHomMeasure_le_of_oneDependent`: conditional domination
  for $1$-dependent sequences along `SimpleGraph.natLineGraph`.
- `ProbabilityTheory.isGraphDependent_movingConjField`,
  `ProbabilityTheory.movingConjField_real_eval_true`,
  `ProbabilityTheory.movingConjField_real_pair_true`,
  `ProbabilityTheory.not_exists_coupling_bernoulliHomMeasure_le_movingConjField`: $1$-dependent
  sharpness counterexample at and above the marginal density $1/4$.

## References

* Lucas Leproult, Maria Eulália Vares, *Critical oriented percolation enhanced along random
  supercritical horizontal lines*, arXiv:2610.18312 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace ProbabilityTheory

open MeasureTheory Set Filter unitInterval
open scoped ENNReal NNReal


/-! ### Conditional and unconditional Liggett–Schonmann–Stacey domination -/

section MainTheorems

/-- Cylinder identification of `bernoulliHomMeasure V p` and independence from `mG`: if for every
`G₀ ∈ mG`, every finite `F : Finset V`, and every `γ : F → Bool`,
`P (G₀ ∩ {ψ|_F = γ}) = P G₀ * ∏ u : F, (if γ u then ofReal p else ofReal (1 - p))`, then
`P.map (fun ω v ↦ ψ v ω) = bernoulliHomMeasure V p` and `Indep mG (comap ψ pi) P`. -/
private lemma map_eq_bernoulliHomMeasure_and_indep_of_boolCylEvent {V Ω : Type*}
    {mG : MeasurableSpace Ω} [m0 : MeasurableSpace Ω] (hmG : mG ≤ m0)
    {P : Measure Ω} [IsProbabilityMeasure P] {ψ : V → Ω → Bool}
    (hψ : ∀ v : V, Measurable (ψ v)) (p : unitInterval)
    (hcyl : ∀ (G₀ : Set Ω), MeasurableSet[mG] G₀ → ∀ (F : Finset V) (γ : F → Bool),
      P (G₀ ∩ boolCylEvent ψ F γ) =
        P G₀ * ∏ u : F, if γ u then ENNReal.ofReal (p : ℝ) else ENNReal.ofReal (1 - (p : ℝ))) :
    P.map (fun ω v ↦ ψ v ω) = bernoulliHomMeasure V p ∧
      Indep mG (MeasurableSpace.comap (fun ω v ↦ ψ v ω) inferInstance) P := by
  classical
  let ν : V → Measure Bool := fun _ ↦ bernoulliMeasure true false p
  have hp_sum1 : ENNReal.ofReal (p : ℝ) + ENNReal.ofReal (1 - (p : ℝ)) = 1 := by
    rw [← ENNReal.ofReal_add p.property.1
        (sub_nonneg.mpr p.property.2), add_sub_cancel, ENNReal.ofReal_one]
  have hν_apply : ∀ (B : Set Bool),
      bernoulliMeasure true false p B =
        ∑ b : Bool, if b ∈ B then
          (if b then ENNReal.ofReal (p : ℝ) else ENNReal.ofReal (1 - (p : ℝ))) else 0 := by
    intro B
    have hto1 : (toNNReal p : ℝ≥0∞) = ENNReal.ofReal (p : ℝ) := by
      rw [ENNReal.ofReal_eq_coe_nnreal p.property.1]; rfl
    have hto0 : (toNNReal (σ p) : ℝ≥0∞) = ENNReal.ofReal (1 - (p : ℝ)) := by
      rw [ENNReal.ofReal_eq_coe_nnreal (sub_nonneg.mpr p.property.2)]; rfl
    by_cases ht : true ∈ B <;> by_cases hf : false ∈ B
    · rw [bernoulliMeasure_apply_of_mem_of_mem p MeasurableSet.of_discrete ht hf]
      simp [ht, hf, hp_sum1]
    · rw [bernoulliMeasure_apply_of_mem_of_notMem p MeasurableSet.of_discrete ht hf]
      simp [ht, hf, hto1]
    · rw [bernoulliMeasure_apply_of_notMem_of_mem p MeasurableSet.of_discrete ht hf]
      simp [ht, hf, hto0]
    · rw [bernoulliMeasure_apply_of_notMem_of_notMem p MeasurableSet.of_discrete ht hf]
      simp [ht, hf]
  have hrect : ∀ (E : Set Ω), MeasurableSet[mG] E →
      ∀ (F : Finset V) (C : V → Set Bool),
        P (E ∩ {ω | ∀ u ∈ F, ψ u ω ∈ C u}) = P E * ∏ u ∈ F, ν u (C u) := by
    intro E hE F C
    let S_good : Finset (F → Bool) := Finset.univ.filter fun γ ↦ ∀ u : F, γ u ∈ C u.val
    have hpart : E ∩ {ω | ∀ u ∈ F, ψ u ω ∈ C u} =
        ⋃ γ ∈ S_good, (E ∩ boolCylEvent ψ F γ) := by
      ext ω
      simp only [mem_inter_iff, mem_ofPred_eq, mem_iUnion, S_good, Finset.mem_filter,
        Finset.mem_univ, true_and, mem_boolCylEvent]
      refine ⟨fun ⟨hEω, hCω⟩ ↦ ⟨fun u ↦ ψ u.val ω, fun u ↦ hCω u.val u.property, hEω, fun _ ↦
          rfl⟩, ?_⟩
      rintro ⟨γ, hγC, hEω, hγeq⟩
      exact ⟨hEω, fun u hu ↦ by rw [hγeq ⟨u, hu⟩]; exact hγC ⟨u, hu⟩⟩
    have hdisj : (S_good : Set (F → Bool)).PairwiseDisjoint
        (fun γ ↦ E ∩ boolCylEvent ψ F γ) := by
      intro γ₁ _ γ₂ _ hne
      rw [Function.onFun, Set.disjoint_left]
      rintro ω ⟨_, h1⟩ ⟨_, h2⟩
      apply hne; ext u; rw [← h1 u, h2 u]
    have hm_piece : ∀ γ ∈ S_good, MeasurableSet (E ∩ boolCylEvent ψ F γ) :=
      fun γ _ ↦ (hmG _ hE).inter (measurableSet_boolCylEvent F (fun u _ ↦ hψ u) γ)
    rw [hpart, measure_biUnion_finset hdisj hm_piece]
    simp_rw [hcyl E hE F]
    rw [← Finset.mul_sum]
    congr 1
    rw [← Finset.prod_coe_sort F (fun u ↦ ν u (C u))]
    simp_rw [ν, hν_apply]
    rw [Fintype.prod_sum (fun (u : F) (b : Bool) ↦
      if b ∈ C u.val then if b = true then ENNReal.ofReal (p : ℝ) else ENNReal.ofReal (1 - (p : ℝ))
      else 0)]
    change ∑ γ ∈ S_good, _ = ∑ γ : F → Bool, _
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun γ _ ↦ ?_
    by_cases hγ : ∀ u : F, γ u ∈ C u.val
    · rw [ite_eq_left_iff.mpr fun hn ↦ (hn hγ).elim]
      exact Finset.prod_congr rfl fun u _ ↦ by simp [hγ u]
    · rw [ite_eq_right_iff.mpr fun h ↦ (hγ h).elim]
      have hne' : ¬∀ u : F, γ u ∈ C u.val := hγ
      push Not at hne'
      rcases hne' with ⟨u, hu⟩
      exact (Finset.prod_eq_zero (Finset.mem_univ u) (by simp [hu])).symm
  have hψ_pi : Measurable (fun ω v ↦ ψ v ω) := measurable_pi_iff.mpr hψ
  have hmap : P.map (fun ω v ↦ ψ v ω) = bernoulliHomMeasure V p := by
    rw [bernoulliHomMeasure_def, bernoulliProdMeasure_def]
    refine Measure.eq_infinitePi ν fun F C _ ↦ ?_
    rw [Measure.map_apply hψ_pi (MeasurableSet.pi F.countable_toSet fun _ _ ↦
      MeasurableSet.of_discrete),
      show (fun ω v ↦ ψ v ω) ⁻¹' Set.pi (F : Set V) C =
        Set.univ ∩ {ω | ∀ u ∈ F, ψ u ω ∈ C u} by
          ext ω; simp,
      hrect Set.univ (@MeasurableSet.univ Ω mG) F C, measure_univ, one_mul]
  refine ⟨hmap, (indep_iff_forall_indepSet P).mpr fun t₁ t₂ ht₁ ⟨S, hS, hpre⟩ ↦ ?_⟩
  subst hpre
  let μ₁ : Measure (V → Bool) := (P.restrict t₁).map (fun ω v ↦ ψ v ω)
  let μ₂ : Measure (V → Bool) := P t₁ • Measure.infinitePi ν
  have _hfin₁ : IsFiniteMeasure μ₁ := ⟨by
    simp only [μ₁]; rw [Measure.map_apply hψ_pi MeasurableSet.univ, preimage_univ,
      Measure.restrict_apply_univ]; exact measure_lt_top P t₁⟩
  have hμ₁_eq : μ₁ = μ₂ := by
    refine ext_of_generate_finite (measurableCylinders fun _ : V ↦ Bool)
      generateFrom_measurableCylinders.symm isPiSystem_measurableCylinders ?_ ?_
    · intro s hs
      rcases (mem_measurableCylinders s).mp hs with ⟨F, U, _, rfl⟩
      let T_U := Finset.univ.filter fun γ : F → Bool ↦ γ ∈ U
      let rectOf : (F → Bool) → Set (V → Bool) := fun γ ↦
        Set.pi (F : Set V) (fun v ↦ if hv : v ∈ F then {γ ⟨v, hv⟩} else Set.univ)
      have hU_union : cylinder F U = ⋃ γ ∈ T_U, rectOf γ := by
        ext ξ
        simp only [cylinder, mem_preimage, mem_iUnion, T_U, Finset.mem_filter, Finset.mem_univ,
          true_and, rectOf, Set.mem_pi, Finset.mem_coe]
        refine ⟨fun hξ ↦ ⟨F.restrict ξ, hξ, fun v hv ↦ by simp [hv, Finset.restrict]⟩, ?_⟩
        rintro ⟨γ, hγU, hγeq⟩
        have heq : F.restrict ξ = γ := by
          ext ⟨v, hv⟩; simpa [hv, Finset.restrict] using hγeq v hv
        rwa [heq]
      have hdisj_rect : (T_U : Set (F → Bool)).PairwiseDisjoint rectOf := by
        intro γ₁ _ γ₂ _ hne
        rw [Function.onFun, Set.disjoint_left]
        rintro ξ h1 h2
        apply hne; ext ⟨v, hv⟩
        have hv1 : ξ v = γ₁ ⟨v, hv⟩ := by simpa [rectOf, hv] using h1 v hv
        have hv2 : ξ v = γ₂ ⟨v, hv⟩ := by simpa [rectOf, hv] using h2 v hv
        rw [← hv1, hv2]
      have hm_rect : ∀ γ : F → Bool, MeasurableSet (rectOf γ) := fun _ ↦
        MeasurableSet.pi F.countable_toSet fun _ _ ↦ MeasurableSet.of_discrete
      rw [hU_union, measure_biUnion_finset hdisj_rect (fun γ _ ↦ hm_rect γ),
        measure_biUnion_finset hdisj_rect (fun γ _ ↦ hm_rect γ)]
      refine Finset.sum_congr rfl fun γ _ ↦ ?_
      let Cγ : V → Set Bool := fun v ↦ if hv : v ∈ F then {γ ⟨v, hv⟩} else Set.univ
      have hμ₁_γ : μ₁ (rectOf γ) = P t₁ * ∏ v ∈ F, ν v (Cγ v) := by
        simp only [μ₁]
        rw [Measure.map_apply hψ_pi (hm_rect γ), Measure.restrict_apply (hψ_pi (hm_rect γ)),
          Set.inter_comm]
        have hpre_eq : (fun ω v ↦ ψ v ω) ⁻¹' rectOf γ = {ω | ∀ u ∈ F, ψ u ω ∈ Cγ u} := by
          ext ω; simp [rectOf, Cγ]
        rw [hpre_eq, hrect t₁ ht₁ F Cγ]
      have hμ₂_γ : μ₂ (rectOf γ) = P t₁ * ∏ v ∈ F, ν v (Cγ v) := by
        simp only [μ₂, rectOf, smul_apply, smul_eq_mul]
        rw [Measure.infinitePi_pi ν (fun _ _ ↦ MeasurableSet.of_discrete)]
      rw [hμ₁_γ, hμ₂_γ]
    · simp only [μ₁, μ₂, smul_apply, smul_eq_mul, measure_univ, mul_one]
      rw [Measure.map_apply hψ_pi MeasurableSet.univ, preimage_univ, Measure.restrict_apply_univ]
  have hgen := congrArg (fun m : Measure (V → Bool) ↦ m S) hμ₁_eq
  have h1 : μ₁ S = P (t₁ ∩ (fun ω v ↦ ψ v ω) ⁻¹' S) := by
    simp only [μ₁]
    rw [Measure.map_apply hψ_pi hS, Measure.restrict_apply (hψ_pi hS), Set.inter_comm]
  have h2 : μ₂ S = P t₁ * (bernoulliHomMeasure V p) S := by
    simp [μ₂, bernoulliHomMeasure_def, bernoulliProdMeasure_def, ν]
  rw [h1, h2, ← hmap, Measure.map_apply hψ_pi hS] at hgen
  exact (indepSet_iff_measure_inter_eq_mul (hmG _ ht₁) (hψ_pi hS) P).mpr hgen



/-- **Conditional Liggett–Schonmann–Stacey domination** (Liggett–Schonmann–Stacey 1997, Section 1
and Lemma 1.0): let `G` be a simple graph of maximum degree at most `Δ` on a countable vertex set
`V`, let `Y : V → Ω → Bool` be conditionally `G`-dependent given a sub-$\sigma$-algebra `mG ≤ m0`,
let `p : unitInterval` satisfy `(p : ℝ) < 1` and conditional failure bound
`P[indicator {Y v = false} 1 | mG] ≤ᵐ[P] lssThreshold Δ p` for all `v : V`, and let
`U : ℕ → Ω → unitInterval` be an i.i.d. uniform sequence independent of `mG ⊔ ⨆ v, comap (Y v)`.
Then there exists `ψ : V → Ω → Bool` measurable with respect to `mG ⊔ σ(Y) ⊔ σ(U)` such that
`ψ v ω ≤ Y v ω` everywhere, `ψ` is independent of `mG`, and `P.map ψ = bernoulliHomMeasure V p`. -/
theorem exists_indep_bernoulliHomMeasure_le_of_cond_graphDependent
    {V Ω : Type*} [Countable V] {mG : MeasurableSpace Ω} [m0 : MeasurableSpace Ω]
    (hmG : mG ≤ m0) (P : Measure Ω) [IsProbabilityMeasure P]
    (G : SimpleGraph V) (Δ : ℕ)
    (hdeg : ∀ v : V, (G.neighborSet v).Finite ∧ (G.neighborSet v).ncard ≤ Δ)
    {Y : V → Ω → Bool} (hY : IsCondGraphDependent G mG Y P)
    (p : unitInterval) (hp : (p : ℝ) < 1)
    (hmarg : ∀ v : V,
      P[Set.indicator {ω | Y v ω = false} (1 : Ω → ℝ) | mG] ≤ᵐ[P]
        fun _ ↦ lssThreshold Δ (p : ℝ))
    {U : ℕ → Ω → unitInterval} (hU_meas : ∀ n : ℕ, Measurable (U n))
    (hU_indep : iIndepFun U P) (hU_law : ∀ n : ℕ, P.map (U n) = volume)
    (hU_ext : Indep (mG ⊔ ⨆ v : V, MeasurableSpace.comap (Y v) inferInstance)
      (⨆ n : ℕ, MeasurableSpace.comap (U n) inferInstance) P) :
    ∃ ψ : V → Ω → Bool,
      (∀ v : V, Measurable (ψ v)) ∧
      (∀ v : V, Measurable[mG ⊔ (⨆ w : V, MeasurableSpace.comap (Y w) inferInstance) ⊔
        (⨆ n : ℕ, MeasurableSpace.comap (U n) inferInstance)] (ψ v)) ∧
      (∀ (v : V) (ω : Ω), ψ v ω ≤ Y v ω) ∧
      Indep mG (MeasurableSpace.comap (fun ω v ↦ ψ v ω) inferInstance) P ∧
      P.map (fun ω v ↦ ψ v ω) = bernoulliHomMeasure V p := by
  classical
  let encInst : Encodable V := Encodable.ofCountable V
  let enc : V → ℕ := @Encodable.encode V encInst
  have henc_inj : Function.Injective enc := @Encodable.encode_injective V encInst
  let mY : Unit → MeasurableSpace Ω := fun _ ↦ ⨆ w : V, MeasurableSpace.comap (Y w) inferInstance
  let mU : Unit → MeasurableSpace Ω := fun _ ↦ ⨆ n : ℕ, MeasurableSpace.comap (U n) inferInstance
  have hmY0 : mY () ≤ m0 := iSup_le fun w ↦ (hY.1 w).comap_le
  have hmGY0 : mG ⊔ mY () ≤ m0 := sup_le hmG hmY0
  have hmU0 : mU () ≤ m0 := iSup_le fun n ↦ (hU_meas n).comap_le
  let U₁ : ℕ → Ω → unitInterval := fun n ↦ U (2 * n)
  let U₂ : ℕ → Ω → unitInterval := fun n ↦ U (2 * n + 1)
  have hU₁_meas : ∀ n, Measurable (U₁ n) := fun n ↦ hU_meas (2 * n)
  have hU₂_meas : ∀ n, Measurable (U₂ n) := fun n ↦ hU_meas (2 * n + 1)
  have hU₁_law : ∀ n, P.map (U₁ n) = volume := fun n ↦ hU_law (2 * n)
  have hU₂_law : ∀ n, P.map (U₂ n) = volume := fun n ↦ hU_law (2 * n + 1)
  have hind_U_blocks : ∀ {A B : Set ℕ}, Disjoint A B →
      Indep (TauCeti.Probability.blockSigma U A)
        ((mG ⊔ mY ()) ⊔ TauCeti.Probability.blockSigma U B) P := by
    intro A B hAB
    have hAB_ind : Indep (TauCeti.Probability.blockSigma U B)
        (TauCeti.Probability.blockSigma U A) P :=
      TauCeti.Probability.indep_blockSigma_of_disjoint hU_indep hU_meas hAB.symm
    have hGY_AB : Indep (mG ⊔ mY ())
        (TauCeti.Probability.blockSigma U B ⊔ TauCeti.Probability.blockSigma U A) P := by
      refine indep_of_indep_of_le_right hU_ext (sup_le ?_ ?_) <;>
        exact TauCeti.Probability.blockSigma_le_iff.mpr fun n _ ↦
          Measurable.of_comap_le (le_iSup (fun k ↦ MeasurableSpace.comap (U k) inferInstance) n)
    have hB_le : TauCeti.Probability.blockSigma U B ≤ m0 :=
      TauCeti.Probability.blockSigma_le B fun n _ ↦ hU_meas n
    have hA_le : TauCeti.Probability.blockSigma U A ≤ m0 :=
      TauCeti.Probability.blockSigma_le A fun n _ ↦ hU_meas n
    have hsup := Indep.sup_left hAB_ind hGY_AB hB_le hmGY0 hA_le
    rw [sup_comm] at hsup
    exact hsup.symm
  let α : V → Ω → Bool := lssPreThinFactor enc U (p : ℝ)
  let Z : V → Ω → Bool := lssPreThinField enc Y U (p : ℝ)
  obtain ⟨hα_comap_le, hZ_meas, hZ_le_Y, hOpenLower⟩ :=
    lssPreThin_openLower hmG G Δ hdeg hY p hp hmarg hU_meas hU_indep hU_law hU_ext henc_inj
  have hfin_pref : ∀ m : ℕ, {u : V | enc u < m}.Finite := fun m ↦
    (Set.finite_lt_nat m).preimage henc_inj.injOn
  let V_pref : ℕ → Finset V := fun m ↦ (hfin_pref m).toFinset
  have hmem_V_pref : ∀ (m : ℕ) (u : V), u ∈ V_pref m ↔ enc u < m :=
    fun m u ↦ Set.Finite.mem_toFinset (hfin_pref m)
  let mK : ℕ → MeasurableSpace Ω := fun m ↦
    (mG ⊔ TauCeti.Probability.blockSigma Z (V_pref m : Set V)) ⊔
      TauCeti.Probability.blockSigma U₂ {k : ℕ | k < m}
  have hmK_mono : Monotone mK := by
    intro m₁ m₂ hle
    refine sup_le_sup (sup_le_sup_left (TauCeti.Probability.blockSigma_mono ?_) _)
      (TauCeti.Probability.blockSigma_mono fun k hk ↦ lt_of_lt_of_le hk hle)
    intro u hu
    rw [Finset.mem_coe, hmem_V_pref] at hu ⊢
    exact lt_of_lt_of_le hu hle
  have hmK_le0 : ∀ m : ℕ, mK m ≤ m0 := fun m ↦
    sup_le (sup_le hmG (TauCeti.Probability.blockSigma_le _ fun u _ ↦ hZ_meas u))
      (TauCeti.Probability.blockSigma_le _ fun k _ ↦ hU₂_meas k)
  let ψ : V → Ω → Bool := fun v ω ↦
    Z v ω && @decide ((U₂ (enc v) ω : ℝ) <
      quantileThinThreshold (mK (enc v)) P (Z v) (p : ℝ) ω) (Classical.dec _)
  have hψ_step : ∀ v : V,
      (∀ ω, ψ v ω ≤ Z v ω) ∧
      Measurable[mK (enc v + 1)] (ψ v) ∧
      ∀ (E : Set Ω), MeasurableSet[mK (enc v)] E → ∀ b : Bool,
        P (E ∩ {ω | ψ v ω = b}) =
          P E * (if b then ENNReal.ofReal (p : ℝ) else ENNReal.ofReal (1 - (p : ℝ))) := by
    intro v
    let n := enc v
    have hv_not_pref : v ∉ V_pref n := by rw [hmem_V_pref]; exact lt_irrefl n
    have hind_U₂_n : Indep (MeasurableSpace.comap (U₂ n) inferInstance)
        (mK n ⊔ MeasurableSpace.comap (Z v) inferInstance) P := by
      let oddBelow : Set ℕ := (fun k : ℕ ↦ 2 * k + 1) '' {k : ℕ | k < n}
      let evenAll : Set ℕ := Set.range (fun k : ℕ ↦ 2 * k)
      have hdisj : Disjoint ({2 * n + 1} : Set ℕ) (evenAll ∪ oddBelow) := by
        rw [Set.disjoint_singleton_left, Set.mem_union, not_or]
        refine ⟨?_, ?_⟩
        · rintro ⟨k, hk⟩; dsimp only at hk; omega
        · rintro ⟨k, hk_lt, hk_eq⟩; dsimp only at hk_eq; have hk' : k < n := hk_lt; omega
      have hU_ind := hind_U_blocks hdisj
      have hL : MeasurableSpace.comap (U₂ n) inferInstance ≤
          TauCeti.Probability.blockSigma U ({2 * n + 1} : Set ℕ) :=
        (TauCeti.Probability.measurable_blockSigma_of_mem (Z := U)
          (Set.mem_singleton (2 * n + 1))).comap_le
      have hZ_le_even : ∀ w : V, MeasurableSpace.comap (Z w) inferInstance ≤
          (mG ⊔ mY ()) ⊔ TauCeti.Probability.blockSigma U (evenAll ∪ oddBelow) := by
        intro w
        have hαw : Measurable[(mG ⊔ mY ()) ⊔ TauCeti.Probability.blockSigma U (evenAll ∪ oddBelow)]
            (α w) :=
          (Measurable.of_comap_le (hα_comap_le w)).mono
            ((TauCeti.Probability.measurable_blockSigma_of_mem (Z := U)
              (Or.inl ⟨enc w, rfl⟩)).comap_le.trans le_sup_right) le_rfl
        have hYw : Measurable[(mG ⊔ mY ()) ⊔ TauCeti.Probability.blockSigma U (evenAll ∪ oddBelow)]
            (Y w) :=
          (@Measurable.of_comap_le Ω Bool (MeasurableSpace.comap (Y w) inferInstance) _ (Y w)
            le_rfl).mono
            ((le_iSup (fun u ↦ MeasurableSpace.comap (Y u) inferInstance) w).trans
              (le_sup_right.trans le_sup_left)) le_rfl
        exact ((measurable_of_countable fun q : Bool × Bool ↦ q.1 && q.2).comp
          (hαw.prodMk hYw)).comap_le
      have hR : mK n ⊔ MeasurableSpace.comap (Z v) inferInstance ≤
          (mG ⊔ mY ()) ⊔ TauCeti.Probability.blockSigma U (evenAll ∪ oddBelow) := by
        refine sup_le (sup_le (sup_le (le_sup_left.trans le_sup_left) ?_) ?_) (hZ_le_even v)
        · exact TauCeti.Probability.blockSigma_le_iff.mpr fun u _ ↦
            Measurable.of_comap_le (hZ_le_even u)
        · exact TauCeti.Probability.blockSigma_le_iff.mpr fun k hk ↦
            (TauCeti.Probability.measurable_blockSigma_of_mem (Z := U)
              (Or.inr ⟨k, hk, rfl⟩)).mono le_sup_right le_rfl
      exact indep_of_indep_of_le hU_ind hL hR
    have hq_ge : (fun _ : Ω ↦ (p : ℝ)) ≤ᵐ[P]
        P[{ω | Z v ω = true}.indicator (1 : Ω → ℝ) | mK n] := by
      let m₁ : Unit → MeasurableSpace Ω := fun _ ↦
        mG ⊔ TauCeti.Probability.blockSigma Z (V_pref n : Set V)
      let m₂ : Unit → MeasurableSpace Ω := fun _ ↦
        TauCeti.Probability.blockSigma U₂ {k : ℕ | k < n}
      have hm₁_0 : m₁ () ≤ m0 :=
        sup_le hmG (TauCeti.Probability.blockSigma_le _ fun u _ ↦ hZ_meas u)
      have hm₂_0 : m₂ () ≤ m0 :=
        TauCeti.Probability.blockSigma_le _ fun k _ ↦ hU₂_meas k
      have hmZv_0 : MeasurableSet {ω | Z v ω = true} :=
        (measurableSet_singleton true).preimage (hZ_meas v)
      have hm₁_ge : ∀ E : Set Ω, MeasurableSet[m₁ ()] E →
          (p : ℝ) * P.real E ≤ P.real (E ∩ {ω | Z v ω = true}) := by
        have hint_p : ∀ E : Set Ω, MeasurableSet[m₁ ()] E →
            ∫ ω in E, (p : ℝ) ∂P ≤ ∫ ω in E, {ω' | Z v ω' = true}.indicator (1 : Ω → ℝ) ω ∂P := by
          refine forall_measurableSet_sup_blockSigma_bool hmG (V_pref n)
            (fun u _ ↦ hZ_meas u) (integrable_const (p : ℝ))
            (integrable_indicator_one hmZv_0) fun G₀ hG₀ η ↦ ?_
          have hm_cyl : MeasurableSet (boolCylEvent Z (V_pref n) η) :=
            measurableSet_boolCylEvent (V_pref n) (fun u _ ↦ hZ_meas u) η
          have hLHS_int : ∫ ω in G₀ ∩ boolCylEvent Z (V_pref n) η, (p : ℝ) ∂P =
              ∫ ω in G₀, ((p : ℝ) • P[Set.indicator (boolCylEvent Z (V_pref n) η)
                (1 : Ω → ℝ) | mG]) ω ∂P := by
            have hsm := condExp_smul (μ := P) (p : ℝ)
              (Set.indicator (boolCylEvent Z (V_pref n) η) (1 : Ω → ℝ)) mG
            rw [setIntegral_congr_ae (hmG _ hG₀) (hsm.symm.mono fun _ h _ ↦ h),
              setIntegral_condExp hmG
                ((integrable_indicator_one hm_cyl).smul (p : ℝ)) hG₀]
            have heq : ((p : ℝ) • Set.indicator (boolCylEvent Z (V_pref n) η) (1 : Ω → ℝ)) =
                Set.indicator (boolCylEvent Z (V_pref n) η) (fun _ ↦ (p : ℝ)) := by
              ext ω; by_cases hω : ω ∈ boolCylEvent Z (V_pref n) η <;> simp [hω]
            rw [heq, setIntegral_indicator hm_cyl, Set.inter_comm]
          have hRHS_int : ∫ ω in G₀ ∩ boolCylEvent Z (V_pref n) η,
              {ω' | Z v ω' = true}.indicator (1 : Ω → ℝ) ω ∂P =
              ∫ ω in G₀, P[Set.indicator ({ω | Z v ω = true} ∩ boolCylEvent Z (V_pref n) η)
                (1 : Ω → ℝ) | mG] ω ∂P := by
            rw [setIntegral_condExp hmG
              (integrable_indicator_one (hmZv_0.inter hm_cyl)) hG₀]
            change ∫ ω in G₀ ∩ boolCylEvent Z (V_pref n) η,
                {ω' | Z v ω' = true}.indicator (fun _ ↦ (1 : ℝ)) ω ∂P =
              ∫ ω in G₀, Set.indicator ({ω | Z v ω = true} ∩ boolCylEvent Z (V_pref n) η)
                (fun _ ↦ (1 : ℝ)) ω ∂P
            rw [setIntegral_indicator hmZv_0, setIntegral_indicator (hmZv_0.inter hm_cyl),
              Set.inter_assoc, Set.inter_comm (boolCylEvent Z (V_pref n) η)]
          rw [hLHS_int, hRHS_int]
          exact setIntegral_mono_ae (integrable_condExp.smul (p : ℝ)).integrableOn
            integrable_condExp.integrableOn (hOpenLower (V_pref n) η v hv_not_pref)
        intro E hE
        have h := hint_p E hE
        rw [setIntegral_const, smul_eq_mul, mul_comm (P.real E) (p : ℝ)] at h
        have hR : ∫ ω in E, {ω' | Z v ω' = true}.indicator (1 : Ω → ℝ) ω ∂P =
            P.real (E ∩ {ω | Z v ω = true}) := by
          change ∫ ω in E, {ω' | Z v ω' = true}.indicator (fun _ ↦ (1 : ℝ)) ω ∂P = _
          rw [setIntegral_indicator hmZv_0, setIntegral_const, smul_eq_mul, mul_one,
            Set.inter_comm]
        rwa [hR] at h
      have hq_m₁ : (fun _ : Ω ↦ (p : ℝ)) ≤ᵐ[P]
          P[{ω | Z v ω = true}.indicator (1 : Ω → ℝ) | m₁ ()] :=
        ae_le_condExp_indicator_of_forall_measureReal_ge hm₁_0 hmZv_0 hm₁_ge
      have hind_m₂ : Indep (m₂ ()) (m₁ () ⊔
          MeasurableSpace.generateFrom {{ω | Z v ω = true}}) P := by
        let oddBelow : Set ℕ := (fun k : ℕ ↦ 2 * k + 1) '' {k : ℕ | k < n}
        let evenAll : Set ℕ := Set.range (fun k : ℕ ↦ 2 * k)
        have hdisj : Disjoint oddBelow evenAll := by
          rw [Set.disjoint_left]
          rintro _ ⟨k, _, rfl⟩ ⟨j, hj⟩; dsimp only at hj; omega
        have hU_ind := hind_U_blocks hdisj
        have hL : m₂ () ≤ TauCeti.Probability.blockSigma U oddBelow :=
          TauCeti.Probability.blockSigma_le_iff.mpr fun k hk ↦
            TauCeti.Probability.measurable_blockSigma_of_mem (Z := U) ⟨k, hk, rfl⟩
        have hZ_le_even : ∀ w : V, MeasurableSpace.comap (Z w) inferInstance ≤
            (mG ⊔ mY ()) ⊔ TauCeti.Probability.blockSigma U evenAll := by
          intro w
          have hαw : Measurable[(mG ⊔ mY ()) ⊔ TauCeti.Probability.blockSigma U evenAll] (α w) :=
            (Measurable.of_comap_le (hα_comap_le w)).mono
              ((TauCeti.Probability.measurable_blockSigma_of_mem (Z := U) (S := evenAll)
                (i := 2 * enc w) ⟨enc w, rfl⟩).comap_le.trans le_sup_right) le_rfl
          have hYw : Measurable[(mG ⊔ mY ()) ⊔ TauCeti.Probability.blockSigma U evenAll] (Y w) :=
            (@Measurable.of_comap_le Ω Bool (MeasurableSpace.comap (Y w) inferInstance) _ (Y w)
              le_rfl).mono
              ((le_iSup (fun u ↦ MeasurableSpace.comap (Y u) inferInstance) w).trans
                (le_sup_right.trans le_sup_left)) le_rfl
          exact ((measurable_of_countable fun q : Bool × Bool ↦ q.1 && q.2).comp
            (hαw.prodMk hYw)).comap_le
        have hR : m₁ () ⊔ MeasurableSpace.generateFrom {{ω | Z v ω = true}} ≤
            (mG ⊔ mY ()) ⊔ TauCeti.Probability.blockSigma U evenAll := by
          refine sup_le (sup_le (le_sup_left.trans le_sup_left)
            (TauCeti.Probability.blockSigma_le_iff.mpr fun u _ ↦
              Measurable.of_comap_le (hZ_le_even u))) ?_
          refine MeasurableSpace.generateFrom_singleton_le ?_
          exact hZ_le_even v _ ⟨{true}, measurableSet_singleton true, rfl⟩
        exact indep_of_indep_of_le hU_ind hL hR
      have hce_eq := condExp_indicator_sup_eq_of_indep hm₁_0 hm₂_0 hmZv_0 hind_m₂
      exact hq_m₁.trans_eq hce_eq.symm
    obtain ⟨hle, hmeas_step, hprob_step⟩ :=
      quantileThin_step_measure (hmK_le0 n) (hZ_meas v) (hU₂_meas n) (hU₂_law n)
        hind_U₂_n p hq_ge
    refine ⟨hle, hmeas_step.mono ?_ le_rfl, hprob_step⟩
    refine sup_le (sup_le (hmK_mono (Nat.le_succ n)) ?_) ?_
    · have hv_mem : v ∈ (V_pref (n + 1) : Set V) := by
        rw [Finset.mem_coe, hmem_V_pref]; exact Nat.lt_succ_self n
      exact (TauCeti.Probability.measurable_blockSigma_of_mem (Z := Z) hv_mem).comap_le.trans
        (le_sup_right.trans le_sup_left)
    · exact (TauCeti.Probability.measurable_blockSigma_of_mem (Z := U₂)
        (Nat.lt_succ_self n)).comap_le.trans le_sup_right
  have hψ_meas_GYU : ∀ v : V, Measurable[mG ⊔ mY () ⊔ mU ()] (ψ v) := by
    intro v
    refine (hψ_step v).2.1.mono ?_ le_rfl
    refine sup_le (sup_le (le_sup_left.trans le_sup_left) ?_) ?_
    · refine TauCeti.Probability.blockSigma_le_iff.mpr fun u _ ↦ ?_
      have hαu : Measurable[mG ⊔ mY () ⊔ mU ()] (α u) :=
        (Measurable.of_comap_le (hα_comap_le u)).mono
          ((le_iSup (fun k ↦ MeasurableSpace.comap (U k) inferInstance) (2 * enc u)).trans
            le_sup_right) le_rfl
      have hYu : Measurable[mG ⊔ mY () ⊔ mU ()] (Y u) :=
        (@Measurable.of_comap_le Ω Bool (MeasurableSpace.comap (Y u) inferInstance) _ (Y u)
          le_rfl).mono
          ((le_iSup (fun w ↦ MeasurableSpace.comap (Y w) inferInstance) u).trans
            (le_sup_right.trans le_sup_left)) le_rfl
      exact (measurable_of_countable fun q : Bool × Bool ↦ q.1 && q.2).comp (hαu.prodMk hYu)
    · exact TauCeti.Probability.blockSigma_le_iff.mpr fun k _ ↦
        (@Measurable.of_comap_le Ω unitInterval
          (MeasurableSpace.comap (U (2 * k + 1)) inferInstance) _ (U₂ k) le_rfl).mono
          ((le_iSup (fun j ↦ MeasurableSpace.comap (U j) inferInstance) (2 * k + 1)).trans
            le_sup_right) le_rfl
  have hψ_meas0 : ∀ v : V, Measurable (ψ v) :=
    fun v ↦ (hψ_meas_GYU v).mono (sup_le hmGY0 hmU0) le_rfl
  have hψ_le_Y : ∀ v ω, ψ v ω ≤ Y v ω :=
    fun v ω ↦ ((hψ_step v).1 ω).trans (hZ_le_Y v ω)
  have hPrefCyl : ∀ (m : ℕ) (G₀ : Set Ω), MeasurableSet[mG] G₀ →
      ∀ β : V_pref m → Bool,
        P (G₀ ∩ boolCylEvent ψ (V_pref m) β) =
          P G₀ * ∏ u : V_pref m,
            if β u then ENNReal.ofReal (p : ℝ) else ENNReal.ofReal (1 - (p : ℝ)) := by
    intro m
    induction m with
    | zero =>
      intro G₀ _ β
      have hemp : V_pref 0 = ∅ := by ext u; simp [hmem_V_pref]
      have hcyl_univ : boolCylEvent ψ (V_pref 0) β = Set.univ := by
        ext ω; simp only [mem_boolCylEvent, mem_univ, iff_true]
        rintro ⟨u, hu⟩; rw [hemp] at hu; exact (Finset.notMem_empty u hu).elim
      have hprod_one : (∏ u : V_pref 0,
          if β u then ENNReal.ofReal (p : ℝ) else ENNReal.ofReal (1 - (p : ℝ))) = 1 := by
        refine Finset.prod_eq_one fun u _ ↦ ?_
        exfalso; exact Finset.notMem_empty u.val (hemp ▸ u.property)
      rw [hcyl_univ, Set.inter_univ, hprod_one, mul_one]
    | succ m ihm =>
      intro G₀ hG₀ β
      by_cases hex : ∃ v : V, enc v = m
      · rcases hex with ⟨v, hvm⟩
        have hv_mem_succ : v ∈ V_pref (m + 1) := by
          rw [hmem_V_pref, hvm]; exact Nat.lt_succ_self m
        have hv_not_m : v ∉ V_pref m := by
          rw [hmem_V_pref, hvm]; exact lt_irrefl m
        have hV_succ_eq : V_pref (m + 1) = insert v (V_pref m) := by
          ext u
          rw [hmem_V_pref, Finset.mem_insert, hmem_V_pref]
          refine ⟨fun hlt ↦ ?_, ?_⟩
          · rcases Nat.lt_succ_iff_lt_or_eq.mp hlt with h | h
            · exact Or.inr h
            · exact Or.inl (henc_inj (h.trans hvm.symm))
          · rintro (rfl | hlt)
            · rw [hvm]; exact Nat.lt_succ_self m
            · exact Nat.lt_succ_of_lt hlt
        let β_prev : V_pref m → Bool := fun u ↦
          β ⟨u.val, hV_succ_eq ▸ Finset.mem_insert_of_mem u.property⟩
        let E_prev : Set Ω := G₀ ∩ boolCylEvent ψ (V_pref m) β_prev
        have hE_prev_mK : MeasurableSet[mK (enc v)] E_prev := by
          rw [hvm]
          refine (le_sup_left (b := TauCeti.Probability.blockSigma U₂ {k | k < m}) _
            (le_sup_left (b := TauCeti.Probability.blockSigma Z (V_pref m : Set V)) _ hG₀)).inter ?_
          refine measurableSet_boolCylEvent (V_pref m) (fun u hu ↦ ?_) β_prev
          have hu_lt : enc u + 1 ≤ m := Nat.succ_le_of_lt ((hmem_V_pref m u).mp hu)
          exact (hψ_step u).2.1.mono (hmK_mono hu_lt) le_rfl
        have hcyl_split : G₀ ∩ boolCylEvent ψ (V_pref (m + 1)) β =
            E_prev ∩ {ω | ψ v ω = β ⟨v, hv_mem_succ⟩} := by
          ext ω
          simp only [mem_inter_iff, E_prev, mem_boolCylEvent, mem_ofPred_eq]
          refine ⟨fun ⟨hGω, hall⟩ ↦ ⟨⟨hGω, fun u ↦ hall ⟨u.val, _⟩⟩, hall ⟨v, hv_mem_succ⟩⟩, ?_⟩
          rintro ⟨⟨hGω, hprev⟩, hvω⟩
          refine ⟨hGω, fun ⟨u, hu⟩ ↦ ?_⟩
          have hu_ins : u ∈ insert v (V_pref m) := hV_succ_eq ▸ hu
          rcases Finset.mem_insert.mp hu_ins with rfl | hum
          · exact hvω
          · exact hprev ⟨u, hum⟩
        rw [hcyl_split, (hψ_step v).2.2 E_prev hE_prev_mK (β ⟨v, hv_mem_succ⟩),
          ihm G₀ hG₀ β_prev, mul_assoc]
        congr 1
        let wt : V → ℝ≥0∞ := fun u ↦
          if hu : u ∈ V_pref (m + 1) then
            (if β ⟨u, hu⟩ then ENNReal.ofReal (p : ℝ) else ENNReal.ofReal (1 - (p : ℝ)))
          else 1
        have hL_eq : (∏ u : V_pref m,
            if β_prev u then ENNReal.ofReal (p : ℝ) else ENNReal.ofReal (1 - (p : ℝ))) =
            ∏ u ∈ V_pref m, wt u := by
          rw [← Finset.prod_attach (V_pref m) wt]
          refine Finset.prod_congr rfl fun u _ ↦ ?_
          have hu_succ : u.val ∈ V_pref (m + 1) := hV_succ_eq ▸ Finset.mem_insert_of_mem u.property
          simp [wt, hu_succ, β_prev]
        have hR_eq : (∏ u : V_pref (m + 1),
            if β u then ENNReal.ofReal (p : ℝ) else ENNReal.ofReal (1 - (p : ℝ))) =
            ∏ u ∈ V_pref (m + 1), wt u := by
          rw [← Finset.prod_attach (V_pref (m + 1)) wt]
          exact Finset.prod_congr rfl fun u _ ↦ by simp [wt, u.property]
        rw [hL_eq, hR_eq]
        conv_rhs => rw [hV_succ_eq, Finset.prod_insert hv_not_m]
        rw [mul_comm]
        simp [wt, hv_mem_succ]
      · push Not at hex
        have hV_eq : V_pref (m + 1) = V_pref m := by
          ext u
          rw [hmem_V_pref, hmem_V_pref]
          exact ⟨fun hlt ↦ Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hlt) (hex u),
            Nat.lt_succ_of_lt⟩
        have hmem_succ_of_m : ∀ {u : V}, u ∈ V_pref m → u ∈ V_pref (m + 1) :=
          fun {u} hu ↦ hV_eq.symm ▸ hu
        have hmem_m_of_succ : ∀ {u : V}, u ∈ V_pref (m + 1) → u ∈ V_pref m :=
          fun {u} hu ↦ hV_eq ▸ hu
        let β_prev : V_pref m → Bool := fun u ↦ β ⟨u.val, hmem_succ_of_m u.property⟩
        have hcyl_eq : boolCylEvent ψ (V_pref (m + 1)) β = boolCylEvent ψ (V_pref m) β_prev := by
          ext ω; simp only [mem_boolCylEvent]
          exact ⟨fun h u ↦ h ⟨u.val, hmem_succ_of_m u.property⟩,
            fun h u ↦ h ⟨u.val, hmem_m_of_succ u.property⟩⟩
        rw [hcyl_eq, ihm G₀ hG₀ β_prev]
        congr 1
        refine Finset.prod_bij
          (fun (u : V_pref m) _ ↦ (⟨u.val, hmem_succ_of_m u.property⟩ : V_pref (m + 1)))
          (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ Subtype.ext (Subtype.mk.inj h))
          (fun w _ ↦ ⟨⟨w.val, hmem_m_of_succ w.property⟩, Finset.mem_univ _, rfl⟩)
          (fun _ _ ↦ rfl)
  have hCylAll : ∀ (G₀ : Set Ω), MeasurableSet[mG] G₀ → ∀ (F : Finset V) (γ : F → Bool),
      P (G₀ ∩ boolCylEvent ψ F γ) =
        P G₀ * ∏ u : F, if γ u then ENNReal.ofReal (p : ℝ) else ENNReal.ofReal (1 - (p : ℝ)) := by
    intro G₀ hG₀ F γ
    let M : ℕ := F.sup (fun u ↦ enc u + 1)
    have hF_sub : F ⊆ V_pref M := by
      intro u hu
      rw [hmem_V_pref]
      exact Nat.lt_of_succ_le (Finset.le_sup (f := fun w ↦ enc w + 1) hu)
    let R : Finset V := V_pref M \ F
    have hR_sub : R ⊆ V_pref M := Finset.sdiff_subset
    have hFR_disj : Disjoint F R := disjoint_sdiff_self_right
    have hFR_union : F ∪ R = V_pref M := Finset.union_sdiff_of_subset hF_sub
    let splice : (R → Bool) → (V_pref M → Bool) := fun δ_R u ↦
      if huF : u.val ∈ F then γ ⟨u.val, huF⟩
      else δ_R ⟨u.val, Finset.mem_sdiff.mpr ⟨u.property, huF⟩⟩
    have hpart : G₀ ∩ boolCylEvent ψ F γ =
        ⋃ δ_R : R → Bool, (G₀ ∩ boolCylEvent ψ (V_pref M) (splice δ_R)) := by
      ext ω
      simp only [mem_inter_iff, mem_iUnion, mem_boolCylEvent]
      refine ⟨fun ⟨hGω, hFω⟩ ↦ ⟨fun u ↦ ψ u.val ω, hGω, fun u ↦ ?_⟩, ?_⟩
      · simp only [splice]
        split_ifs with huF
        · exact hFω ⟨u.val, huF⟩
        · rfl
      · rintro ⟨δ_R, hGω, hall⟩
        refine ⟨hGω, fun u ↦ ?_⟩
        simpa [splice, u.property] using hall ⟨u.val, hF_sub u.property⟩
    have hdisj : Pairwise (Function.onFun Disjoint fun δ_R : R → Bool ↦
        G₀ ∩ boolCylEvent ψ (V_pref M) (splice δ_R)) := by
      intro δ₁ δ₂ hne
      rw [Function.onFun, Set.disjoint_left]
      rintro ω ⟨_, h1⟩ ⟨_, h2⟩
      apply hne; ext ⟨u, huR⟩
      have huM : u ∈ V_pref M := hR_sub huR
      have hu_notF : u ∉ F := (Finset.mem_sdiff.mp huR).2
      have hv1 := h1 ⟨u, huM⟩
      have hv2 := h2 ⟨u, huM⟩
      simp only [splice, hu_notF, ↓reduceDIte] at hv1 hv2
      rw [← hv1, hv2]
    have hm_piece : ∀ δ_R : R → Bool,
        MeasurableSet (G₀ ∩ boolCylEvent ψ (V_pref M) (splice δ_R)) :=
      fun δ_R ↦ (hmG _ hG₀).inter
        (measurableSet_boolCylEvent (V_pref M) (fun u _ ↦ hψ_meas0 u) (splice δ_R))
    rw [hpart, measure_iUnion hdisj hm_piece, tsum_fintype]
    simp_rw [hPrefCyl M G₀ hG₀]
    rw [← Finset.mul_sum]
    congr 1
    have hprod_split : ∀ δ_R : R → Bool,
        (∏ u : V_pref M,
          if splice δ_R u then ENNReal.ofReal (p : ℝ) else ENNReal.ofReal (1 - (p : ℝ))) =
        (∏ u : F, if γ u then ENNReal.ofReal (p : ℝ) else ENNReal.ofReal (1 - (p : ℝ))) *
          (∏ u : R, if δ_R u then ENNReal.ofReal (p : ℝ) else ENNReal.ofReal (1 - (p : ℝ))) := by
      intro δ_R
      let wt : V → ℝ≥0∞ := fun v ↦
        if hvF : v ∈ F then
          (if γ ⟨v, hvF⟩ then ENNReal.ofReal (p : ℝ) else ENNReal.ofReal (1 - (p : ℝ)))
        else if hvR : v ∈ R then
          (if δ_R ⟨v, hvR⟩ then ENNReal.ofReal (p : ℝ) else ENNReal.ofReal (1 - (p : ℝ)))
        else 1
      have hM : (∏ u : V_pref M,
          if splice δ_R u then ENNReal.ofReal (p : ℝ) else ENNReal.ofReal (1 - (p : ℝ))) =
          ∏ v ∈ V_pref M, wt v := by
        rw [← Finset.prod_attach (V_pref M) wt]
        refine Finset.prod_congr rfl fun u _ ↦ ?_
        by_cases huF : u.val ∈ F
        · simp [splice, wt, huF]
        · have huR : u.val ∈ R := Finset.mem_sdiff.mpr ⟨u.property, huF⟩
          simp [splice, wt, huF, huR]
      have hF' : (∏ u : F,
          if γ u then ENNReal.ofReal (p : ℝ) else ENNReal.ofReal (1 - (p : ℝ))) =
          ∏ v ∈ F, wt v := by
        rw [← Finset.prod_attach F wt]
        exact Finset.prod_congr rfl fun u _ ↦ by simp [wt, u.property]
      have hR' : (∏ u : R,
          if δ_R u then ENNReal.ofReal (p : ℝ) else ENNReal.ofReal (1 - (p : ℝ))) =
          ∏ v ∈ R, wt v := by
        rw [← Finset.prod_attach R wt]
        refine Finset.prod_congr rfl fun u _ ↦ ?_
        have hu_notF : u.val ∉ F := (Finset.mem_sdiff.mp u.property).2
        simp [wt, hu_notF, u.property]
      rw [hM, hF', hR', ← hFR_union, Finset.prod_union hFR_disj]
    simp_rw [hprod_split, ← Finset.mul_sum]
    have hsum_R_one : (∑ δ_R : R → Bool, ∏ u : R,
        if δ_R u then ENNReal.ofReal (p : ℝ) else ENNReal.ofReal (1 - (p : ℝ))) = 1 := by
      have h_id : (∑ δ_R : R → Bool, ∏ u : R,
          if δ_R u then ENNReal.ofReal (p : ℝ) else ENNReal.ofReal (1 - (p : ℝ))) =
          ∏ u : R, ∑ b : Bool,
            if b then ENNReal.ofReal (p : ℝ) else ENNReal.ofReal (1 - (p : ℝ)) := by
        rw [Fintype.prod_sum (fun (u : R) (b : Bool) ↦
          if b then ENNReal.ofReal (p : ℝ) else ENNReal.ofReal (1 - (p : ℝ)))]
      rw [h_id]
      refine Finset.prod_eq_one fun _ _ ↦ ?_
      rw [Fintype.sum_bool]
      simp only [↓reduceIte, Bool.false_eq_true]
      rw [← ENNReal.ofReal_add p.property.1
          (sub_nonneg.mpr p.property.2), add_sub_cancel, ENNReal.ofReal_one]
    rw [hsum_R_one, mul_one]
  obtain ⟨hmap, hind_mG⟩ :=
    map_eq_bernoulliHomMeasure_and_indep_of_boolCylEvent hmG hψ_meas0 p hCylAll
  exact ⟨ψ, hψ_meas0, hψ_meas_GYU, hψ_le_Y, hind_mG, hmap⟩

/-- **Unconditional Liggett–Schonmann–Stacey domination (random-variable coupling)**
(Liggett–Schonmann–Stacey 1997, Theorem 1.3): let `G` be a simple graph of maximum degree at most
`Δ` on a countable vertex set `V`, let `Y : V → Ω → Bool` be `G`-dependent under `P` with
`P.real {ω | Y v ω = false} ≤ lssThreshold Δ p` for every `v : V`, and let
`U : ℕ → Ω → unitInterval` be an i.i.d. uniform sequence independent of `⨆ v, comap (Y v)`.
Then there exists `ψ : V → Ω → Bool` measurable with respect to `σ(Y) ⊔ σ(U)` such that
`ψ v ω ≤ Y v ω` everywhere and `P.map (fun ω v ↦ ψ v ω) = bernoulliHomMeasure V p`. -/
theorem exists_bernoulliHomMeasure_le_of_graphDependent
    {V Ω : Type*} [Countable V] [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (G : SimpleGraph V) (Δ : ℕ)
    (hdeg : ∀ v : V, (G.neighborSet v).Finite ∧ (G.neighborSet v).ncard ≤ Δ)
    {Y : V → Ω → Bool} (hY : IsGraphDependent G Y P)
    (p : unitInterval) (hp : (p : ℝ) < 1)
    (hmarg : ∀ v : V, P.real {ω | Y v ω = false} ≤ lssThreshold Δ (p : ℝ))
    {U : ℕ → Ω → unitInterval} (hU_meas : ∀ n : ℕ, Measurable (U n))
    (hU_indep : iIndepFun U P) (hU_law : ∀ n : ℕ, P.map (U n) = volume)
    (hU_ext : Indep (⨆ v : V, MeasurableSpace.comap (Y v) inferInstance)
      (⨆ n : ℕ, MeasurableSpace.comap (U n) inferInstance) P) :
    ∃ ψ : V → Ω → Bool,
      (∀ v : V, Measurable (ψ v)) ∧
      (∀ v : V, Measurable[(⨆ w : V, MeasurableSpace.comap (Y w) inferInstance) ⊔
        (⨆ n : ℕ, MeasurableSpace.comap (U n) inferInstance)] (ψ v)) ∧
      (∀ (v : V) (ω : Ω), ψ v ω ≤ Y v ω) ∧
      P.map (fun ω v ↦ ψ v ω) = bernoulliHomMeasure V p := by
  have hY_cond := hY.isCondGraphDependent_bot
  have hmarg_cond : ∀ v : V,
      P[Set.indicator {ω | Y v ω = false} (1 : Ω → ℝ) | ⊥] ≤ᵐ[P]
        fun _ ↦ lssThreshold Δ (p : ℝ) := by
    intro v
    have hm_f : MeasurableSet {ω | Y v ω = false} :=
      (measurableSet_singleton false).preimage (hY.1 v)
    rw [condExp_bot]
    refine Eventually.of_forall fun _ ↦ ?_
    change ∫ x, {ω | Y v ω = false}.indicator (fun _ ↦ (1 : ℝ)) x ∂P ≤ lssThreshold Δ (p : ℝ)
    rw [integral_indicator hm_f, setIntegral_const, smul_eq_mul, mul_one]
    exact hmarg v
  have hU_ext_bot : Indep (⊥ ⊔ ⨆ v : V, MeasurableSpace.comap (Y v) inferInstance)
      (⨆ n : ℕ, MeasurableSpace.comap (U n) inferInstance) P := by
    simpa only [bot_sup_eq] using hU_ext
  obtain ⟨ψ, hψ_meas, hψ_sub, hψ_le, _, hψ_map⟩ :=
    exists_indep_bernoulliHomMeasure_le_of_cond_graphDependent
      (bot_le : (⊥ : MeasurableSpace Ω) ≤ _)
      P G Δ hdeg hY_cond p hp hmarg_cond hU_meas hU_indep hU_law hU_ext_bot
  refine ⟨ψ, hψ_meas, fun v ↦ ?_, hψ_le, hψ_map⟩
  exact (hψ_sub v).mono (by rw [bot_sup_eq]) le_rfl

/-- **Measure-level Liggett–Schonmann–Stacey domination (product-space coupling)**
(Liggett–Schonmann–Stacey 1997, Theorem 1.3): given any `G`-dependent Boolean random field
`Y : V → Ω → Bool` on `(Ω, P)` with `P.real {ω | Y v ω = false} ≤ lssThreshold Δ p`, there exists
a probability measure `μ` on `(V → Bool) × (V → Bool)` supported on `{(ξ, η) | ∀ v, ξ v ≤ η v}`
whose first marginal is `bernoulliHomMeasure V p` and whose second marginal is `P.map Y`.
No external uniform sequence `U` needs to be supplied by the caller. -/
theorem exists_measure_coupling_bernoulliHomMeasure_le_of_graphDependent
    {V Ω : Type*} [Countable V] [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (G : SimpleGraph V) (Δ : ℕ)
    (hdeg : ∀ v : V, (G.neighborSet v).Finite ∧ (G.neighborSet v).ncard ≤ Δ)
    {Y : V → Ω → Bool} (hY : IsGraphDependent G Y P)
    (p : unitInterval) (hp : (p : ℝ) < 1)
    (hmarg : ∀ v : V, P.real {ω | Y v ω = false} ≤ lssThreshold Δ (p : ℝ)) :
    ∃ μ : Measure ((V → Bool) × (V → Bool)),
      IsProbabilityMeasure μ ∧
      μ.map Prod.fst = bernoulliHomMeasure V p ∧
      μ.map Prod.snd = P.map (fun ω v ↦ Y v ω) ∧
      μ {q | ∀ v : V, q.1 v ≤ q.2 v} = 1 := by
  let ρ : Measure (ℕ → unitInterval) := Measure.infinitePi fun _ ↦ volume
  let Ω' := Ω × (ℕ → unitInterval)
  let Q : Measure Ω' := P.prod ρ
  let Y' : V → Ω' → Bool := fun v z ↦ Y v z.1
  let U' : ℕ → Ω' → unitInterval := fun n z ↦ z.2 n
  have hY'_meas : ∀ v : V, Measurable (Y' v) := fun v ↦ (hY.1 v).comp measurable_fst
  have hU'_meas : ∀ n : ℕ, Measurable (U' n) := fun n ↦ (measurable_pi_apply n).comp measurable_snd
  have hY'_indep : IsGraphDependent G Y' Q := by
    refine ⟨hY'_meas, fun v S hvS hadj ↦ ?_⟩
    have hind := hY.2 v S hvS hadj
    have hm_S : Measurable (fun ω (u : S) ↦ Y u.val ω) := measurable_pi_iff.mpr fun u ↦ hY.1 u.val
    have hm_S' : Measurable (fun z : Ω' ↦ fun u : S ↦ Y' u.val z) :=
      measurable_pi_iff.mpr fun u ↦ hY'_meas u.val
    rw [indepFun_iff_map_prod_eq_prod_map_map (hY.1 v).aemeasurable hm_S.aemeasurable] at hind
    rw [indepFun_iff_map_prod_eq_prod_map_map (hY'_meas v).aemeasurable hm_S'.aemeasurable]
    have hL : Q.map (fun z : Ω' ↦ (Y' v z, fun u : S ↦ Y' u.val z)) =
        P.map (fun ω ↦ (Y v ω, fun u : S ↦ Y u.val ω)) := by
      change Q.map ((fun ω ↦ (Y v ω, fun u : S ↦ Y u.val ω)) ∘ Prod.fst) = _
      rw [← Measure.map_map ((hY.1 v).prodMk hm_S) measurable_fst, Measure.map_fst_prod,
        measure_univ, one_smul]
    have hR1 : Q.map (Y' v) = P.map (Y v) := by
      change Q.map ((Y v) ∘ Prod.fst) = _
      rw [← Measure.map_map (hY.1 v) measurable_fst, Measure.map_fst_prod, measure_univ, one_smul]
    have hR2 : Q.map (fun z : Ω' ↦ fun u : S ↦ Y' u.val z) =
        P.map (fun ω (u : S) ↦ Y u.val ω) := by
      change Q.map ((fun ω (u : S) ↦ Y u.val ω) ∘ Prod.fst) = _
      rw [← Measure.map_map hm_S measurable_fst, Measure.map_fst_prod, measure_univ, one_smul]
    rw [hL, hR1, hR2]
    exact hind
  have hY'_marg : ∀ v : V, Q.real {z | Y' v z = false} ≤ lssThreshold Δ (p : ℝ) := by
    intro v
    have hpre : {z : Ω' | Y' v z = false} = Prod.fst ⁻¹' {ω | Y v ω = false} := rfl
    have hm_f : MeasurableSet {ω | Y v ω = false} :=
      (measurableSet_singleton false).preimage (hY.1 v)
    rw [hpre, measureReal_def, ← Measure.map_apply measurable_fst hm_f, Measure.map_fst_prod,
      measure_univ, one_smul, ← measureReal_def]
    exact hmarg v
  have hU'_indep : iIndepFun U' Q := by
    have hi : iIndepFun (fun n (x : ℕ → unitInterval) ↦ x n) ρ :=
      TauCeti.Probability.iIndepFun_eval_infinitePi fun _ ↦ volume
    rw [iIndepFun_iff_measure_inter_preimage_eq_mul] at hi ⊢
    intro S f hf
    have hpre : ∀ i ∈ S, U' i ⁻¹' f i = Prod.snd ⁻¹' ((fun x : ℕ → unitInterval ↦ x i) ⁻¹' f i) :=
      fun _ _ ↦ rfl
    simp_rw [Set.iInter₂_congr hpre]
    rw [← Set.preimage_iInter₂]
    have hm_i : ∀ i ∈ S, MeasurableSet ((fun x : ℕ → unitInterval ↦ x i) ⁻¹' f i) :=
      fun i hi ↦ (hf i hi).preimage (measurable_pi_apply i)
    have hm_int : MeasurableSet (⋂ i ∈ S, (fun x : ℕ → unitInterval ↦ x i) ⁻¹' f i) :=
      MeasurableSet.biInter S.countable_toSet hm_i
    rw [← Measure.map_apply measurable_snd hm_int, Measure.map_snd_prod, measure_univ, one_smul]
    trans ∏ i ∈ S, ρ ((fun x : ℕ → unitInterval ↦ x i) ⁻¹' f i)
    · exact hi S hf
    · refine Finset.prod_congr rfl fun i hi_mem ↦ ?_
      change ρ ((fun x ↦ x i) ⁻¹' f i) = Q (Prod.snd ⁻¹' ((fun x ↦ x i) ⁻¹' f i))
      rw [← Measure.map_apply measurable_snd (hm_i i hi_mem), Measure.map_snd_prod,
        measure_univ, one_smul]
  have hU'_law : ∀ n : ℕ, Q.map (U' n) = volume := by
    intro n
    have hcomp : U' n = (fun x : ℕ → unitInterval ↦ x n) ∘ Prod.snd := rfl
    rw [hcomp, ← Measure.map_map (measurable_pi_apply n) measurable_snd, Measure.map_snd_prod,
      measure_univ, one_smul, Measure.infinitePi_map_eval]
  have hU'_ext : Indep (⨆ v : V, MeasurableSpace.comap (Y' v) inferInstance)
      (⨆ n : ℕ, MeasurableSpace.comap (U' n) inferInstance) Q := by
    have hind_fun : IndepFun (Prod.fst : Ω' → Ω) (Prod.snd : Ω' → ℕ → unitInterval) Q :=
      indepFun_prod measurable_id measurable_id
    have hind_coord : Indep (MeasurableSpace.comap (Prod.fst : Ω' → Ω) inferInstance)
        (MeasurableSpace.comap (Prod.snd : Ω' → ℕ → unitInterval) inferInstance) Q :=
      hind_fun
    refine indep_of_indep_of_le hind_coord ?_ ?_
    · refine iSup_le fun v ↦ ?_
      change MeasurableSpace.comap ((Y v) ∘ Prod.fst) inferInstance ≤ _
      rw [← MeasurableSpace.comap_comp]
      exact MeasurableSpace.comap_mono (hY.1 v).comap_le
    · refine iSup_le fun n ↦ ?_
      change MeasurableSpace.comap ((fun x : ℕ → unitInterval ↦ x n) ∘ Prod.snd) inferInstance ≤ _
      rw [← MeasurableSpace.comap_comp]
      exact MeasurableSpace.comap_mono (measurable_pi_apply n).comap_le
  obtain ⟨ψ, hψ_meas, _, hψ_le, hψ_map⟩ :=
    exists_bernoulliHomMeasure_le_of_graphDependent Q G Δ hdeg hY'_indep p hp hY'_marg
      hU'_meas hU'_indep hU'_law hU'_ext
  let f : Ω' → (V → Bool) × (V → Bool) := fun z ↦ (fun v ↦ ψ v z, fun v ↦ Y' v z)
  have hf_meas : Measurable f :=
    (measurable_pi_iff.mpr hψ_meas).prodMk (measurable_pi_iff.mpr hY'_meas)
  refine ⟨Q.map f, ⟨by
    rw [Measure.map_apply hf_meas MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩,
    ?_, ?_, ?_⟩
  · rw [Measure.map_map measurable_fst hf_meas]; exact hψ_map
  · rw [Measure.map_map measurable_snd hf_meas]
    change Q.map ((fun ω v ↦ Y v ω) ∘ Prod.fst) = P.map (fun ω v ↦ Y v ω)
    rw [← Measure.map_map (measurable_pi_iff.mpr hY.1) measurable_fst, Measure.map_fst_prod,
      measure_univ, one_smul]
  · have hm_le : MeasurableSet {q : (V → Bool) × (V → Bool) | ∀ v : V, q.1 v ≤ q.2 v} := by
      have heq : {q : (V → Bool) × (V → Bool) | ∀ v : V, q.1 v ≤ q.2 v} =
          ⋂ v : V, {q : (V → Bool) × (V → Bool) | q.1 v ≤ q.2 v} := by
        ext q; simp
      rw [heq]
      refine MeasurableSet.iInter fun v ↦ ?_
      let pair : (V → Bool) × (V → Bool) → Bool × Bool := fun q ↦ (q.1 v, q.2 v)
      have hpair : Measurable pair :=
        ((measurable_pi_apply v).comp measurable_fst).prodMk
          ((measurable_pi_apply v).comp measurable_snd)
      exact hpair (MeasurableSet.of_discrete (s := {b : Bool × Bool | b.1 ≤ b.2}))
    rw [Measure.map_apply hf_meas hm_le, show f ⁻¹' {q | ∀ v : V, q.1 v ≤ q.2 v} = Set.univ from by
      ext z; simp only [mem_preimage, mem_ofPred_eq, mem_univ, iff_true]; exact fun v ↦ hψ_le v z,
      measure_univ]

end MainTheorems

/-! ### One-dimensional 1-dependent specialization and sharpness witness -/

section OneDependentAndSharpness

/-- Every vertex of `SimpleGraph.natLineGraph` has finite neighborhood of cardinality
at most `2`. -/
theorem neighborSet_natLineGraph_finite_and_ncard_le_two (v : ℕ) :
    (SimpleGraph.natLineGraph.neighborSet v).Finite ∧
      (SimpleGraph.natLineGraph.neighborSet v).ncard ≤ 2 := by
  have hsub : SimpleGraph.natLineGraph.neighborSet v ⊆ ({v - 1, v + 1} : Set ℕ) := by
    intro u hu
    rw [SimpleGraph.mem_neighborSet, SimpleGraph.natLineGraph_adj,
      abs_eq (by norm_num : (0 : ℤ) ≤ 1)] at hu
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    omega
  have hfin_pair : ({v - 1, v + 1} : Set ℕ).Finite := by simp
  refine ⟨hfin_pair.subset hsub, (Set.ncard_le_ncard hsub hfin_pair).trans ?_⟩
  exact (Set.ncard_insert_le _ _).trans (by simp)

/-- **Conditional 1-dependent domination on `ℕ`** (Liggett–Schonmann–Stacey 1997, Section 0/1):
for any conditionally $1$-dependent Boolean sequence `Y : ℕ → Ω → Bool` (`SimpleGraph.natLineGraph`)
given `mG ≤ m0` with `P[1_{Y n = false} | mG] ≤ᵐ[P] lssThreshold 2 p`, there exists an
`mG`-independent i.i.d. `Bernoulli(p)` sequence `ψ ≤ Y`. -/
theorem exists_indep_bernoulliHomMeasure_le_of_oneDependent
    {Ω : Type*} {mG : MeasurableSpace Ω} [m0 : MeasurableSpace Ω] (hmG : mG ≤ m0)
    (P : Measure Ω) [IsProbabilityMeasure P]
    {Y : ℕ → Ω → Bool} (hY : IsCondGraphDependent SimpleGraph.natLineGraph mG Y P)
    (p : unitInterval) (hp : (p : ℝ) < 1)
    (hmarg : ∀ n : ℕ,
      P[Set.indicator {ω | Y n ω = false} (1 : Ω → ℝ) | mG] ≤ᵐ[P]
        fun _ ↦ lssThreshold 2 (p : ℝ))
    {U : ℕ → Ω → unitInterval} (hU_meas : ∀ n : ℕ, Measurable (U n))
    (hU_indep : iIndepFun U P) (hU_law : ∀ n : ℕ, P.map (U n) = volume)
    (hU_ext : Indep (mG ⊔ ⨆ n : ℕ, MeasurableSpace.comap (Y n) inferInstance)
      (⨆ n : ℕ, MeasurableSpace.comap (U n) inferInstance) P) :
    ∃ ψ : ℕ → Ω → Bool,
      (∀ n : ℕ, Measurable (ψ n)) ∧
      (∀ n : ℕ, Measurable[mG ⊔ (⨆ k : ℕ, MeasurableSpace.comap (Y k) inferInstance) ⊔
        (⨆ k : ℕ, MeasurableSpace.comap (U k) inferInstance)] (ψ n)) ∧
      (∀ (n : ℕ) (ω : Ω), ψ n ω ≤ Y n ω) ∧
      Indep mG (MeasurableSpace.comap (fun ω n ↦ ψ n ω) inferInstance) P ∧
      P.map (fun ω n ↦ ψ n ω) = bernoulliHomMeasure ℕ p :=
  exists_indep_bernoulliHomMeasure_le_of_cond_graphDependent hmG P SimpleGraph.natLineGraph 2
    neighborSet_natLineGraph_finite_and_ncard_le_two hY p hp hmarg hU_meas hU_indep hU_law hU_ext

/-- Under `bernoulliHomMeasure ℕ (1/2 : unitInterval)`, `ProbabilityTheory.movingConjField` is
`SimpleGraph.natLineGraph`-dependent (`1`-dependent). -/
theorem isGraphDependent_movingConjField :
    IsGraphDependent SimpleGraph.natLineGraph movingConjField
      (bernoulliHomMeasure ℕ ⟨1 / 2, by norm_num, by norm_num⟩) := by
  let half : unitInterval := ⟨1 / 2, by norm_num⟩
  have hs := isStrongDependencyGraph_natLineGraph_movingConjField half
  rw [← bernoulliProdMeasure_def, ← bernoulliHomMeasure_def] at hs
  refine ⟨hs.measurable, fun v S hvS hadj ↦ ?_⟩
  have hind := hs.indepFun_finset (Finset.disjoint_singleton_left.mpr hvS)
    fun a ha b hb ↦ (Finset.mem_singleton.mp ha) ▸ hadj b hb
  exact hind.comp (measurable_pi_apply ⟨v, Finset.mem_singleton_self v⟩) measurable_id

/-- Exact marginal open probability `1 / 4` for `ProbabilityTheory.movingConjField n` under
`Ber(1/2)^{⊗ ℕ}`. -/
theorem movingConjField_real_eval_true (n : ℕ) :
    (bernoulliHomMeasure ℕ ⟨1 / 2, by norm_num, by norm_num⟩).real
      {x | movingConjField n x = true} = 1 / 4 := by
  rw [measureReal_def, bernoulliHomMeasure_def, bernoulliProdMeasure_def]
  change ENNReal.toReal
    ((Measure.infinitePi fun _ : ℕ ↦ bernoulliMeasure true false ⟨1 / 2, by norm_num⟩)
      (movingConjField n ⁻¹' {true})) = 1 / 4
  rw [measure_movingConjField_true_half n]
  norm_num

/-- Exact joint probability `1 / 8` that `movingConjField 0 = true` and `movingConjField 1 = true`
under `Ber(1/2)^{⊗ ℕ}`. -/
theorem movingConjField_real_pair_true :
    (bernoulliHomMeasure ℕ ⟨1 / 2, by norm_num, by norm_num⟩).real
      {x | movingConjField 0 x = true ∧ movingConjField 1 x = true} = 1 / 8 := by
  rw [measureReal_def, bernoulliHomMeasure_def, bernoulliProdMeasure_def]
  change ENNReal.toReal
    ((Measure.infinitePi fun _ : ℕ ↦ bernoulliMeasure true false ⟨1 / 2, by norm_num⟩)
      (movingConjField 0 ⁻¹' {true} ∩ movingConjField 1 ⁻¹' {true})) = 1 / 8
  rw [measure_movingConjField_zero_inter_one_true_half]
  norm_num

/-- **Sharpness witness for 1-dependent domination**: even though `movingConjField` is
`SimpleGraph.natLineGraph`-dependent (`1`-dependent) with marginal open probability `1 / 4`, no
`Bernoulli(p)^{⊗ ℕ}` measure with `(p : ℝ) ≥ 1 / 4` can be stochastically dominated by the law of
`movingConjField` under `Ber(1/2)^{⊗ ℕ}`. -/
theorem not_exists_coupling_bernoulliHomMeasure_le_movingConjField
    {p : unitInterval} (hp : 1 / 4 ≤ (p : ℝ)) :
    ¬∃ μ : Measure ((ℕ → Bool) × (ℕ → Bool)),
      IsProbabilityMeasure μ ∧
      μ.map Prod.fst = bernoulliHomMeasure ℕ p ∧
      μ.map Prod.snd =
        (bernoulliHomMeasure ℕ ⟨1 / 2, by norm_num, by norm_num⟩).map
          (fun x n ↦ movingConjField n x) ∧
      μ {q | ∀ n : ℕ, q.1 n ≤ q.2 n} = 1 := by
  rintro ⟨μ, hprob, hfst, hsnd, hsupp⟩
  have hm_mc : Measurable (fun (x : ℕ → Bool) (n : ℕ) ↦ movingConjField n x) :=
    measurable_pi_iff.mpr measurable_movingConjField
  have hm_le_n : ∀ n : ℕ,
      MeasurableSet {q : (ℕ → Bool) × (ℕ → Bool) | q.1 n ≤ q.2 n} := by
    intro n
    let pair : (ℕ → Bool) × (ℕ → Bool) → Bool × Bool := fun q ↦ (q.1 n, q.2 n)
    have hpair : Measurable pair :=
      ((measurable_pi_apply n).comp measurable_fst).prodMk
        ((measurable_pi_apply n).comp measurable_snd)
    change MeasurableSet (pair ⁻¹' {b : Bool × Bool | b.1 ≤ b.2})
    exact (MeasurableSet.of_discrete).preimage hpair
  have hq_ae : ∀ᵐ q ∂μ, ∀ n : ℕ, q.1 n ≤ q.2 n := by
    rw [ae_iff]
    have hm_dom : MeasurableSet {q : (ℕ → Bool) × (ℕ → Bool) | ∀ n : ℕ, q.1 n ≤ q.2 n} := by
      have heq : {q : (ℕ → Bool) × (ℕ → Bool) | ∀ n : ℕ, q.1 n ≤ q.2 n} =
          ⋂ n : ℕ, {q : (ℕ → Bool) × (ℕ → Bool) | q.1 n ≤ q.2 n} := by ext; simp
      rw [heq]
      exact MeasurableSet.iInter hm_le_n
    change μ ({q : (ℕ → Bool) × (ℕ → Bool) | ∀ n : ℕ, q.1 n ≤ q.2 n}ᶜ) = 0
    rw [measure_compl hm_dom (measure_ne_top μ _), hsupp, measure_univ, tsub_self]
  have hmarg_fst : ∀ n : ℕ, μ.real {q | q.1 n = true} = (p : ℝ) := by
    intro n
    have hpre : {q : (ℕ → Bool) × (ℕ → Bool) | q.1 n = true} =
        Prod.fst ⁻¹' {ξ : ℕ → Bool | ξ n = true} := rfl
    have hm_set : MeasurableSet {ξ : ℕ → Bool | ξ n = true} :=
      (measurableSet_singleton true).preimage (measurable_pi_apply n)
    rw [hpre, measureReal_def, ← Measure.map_apply measurable_fst hm_set, hfst,
      bernoulliHomMeasure_def, bernoulliProdMeasure_eval_true]
    rfl
  have hmarg_snd : ∀ n : ℕ, μ.real {q | q.2 n = true} = 1 / 4 := by
    intro n
    have hpre : {q : (ℕ → Bool) × (ℕ → Bool) | q.2 n = true} =
        Prod.snd ⁻¹' {ξ : ℕ → Bool | ξ n = true} := rfl
    have hm_set : MeasurableSet {ξ : ℕ → Bool | ξ n = true} :=
      (measurableSet_singleton true).preimage (measurable_pi_apply n)
    rw [hpre, measureReal_def, ← Measure.map_apply measurable_snd hm_set, hsnd,
      Measure.map_apply hm_mc hm_set]
    simpa [← measureReal_def] using movingConjField_real_eval_true n
  have hm_fst_n : ∀ n : ℕ, MeasurableSet {q : (ℕ → Bool) × (ℕ → Bool) | q.1 n = true} :=
    fun n ↦ (measurableSet_singleton true).preimage ((measurable_pi_apply n).comp measurable_fst)
  have hm_snd_n : ∀ n : ℕ, MeasurableSet {q : (ℕ → Bool) × (ℕ → Bool) | q.2 n = true} :=
    fun n ↦ (measurableSet_singleton true).preimage ((measurable_pi_apply n).comp measurable_snd)
  have hp_le_quarter : (p : ℝ) ≤ 1 / 4 := by
    have hle_ae : μ {q | q.1 0 = true} ≤ μ {q | q.2 0 = true} := by
      refine measure_mono_ae ?_
      filter_upwards [hq_ae] with q hq h1
      have h0 := hq 0
      rw [h1] at h0; exact top_le_iff.mp h0
    have hle_real : μ.real {q | q.1 0 = true} ≤ μ.real {q | q.2 0 = true} :=
      ENNReal.toReal_mono (measure_ne_top μ _) hle_ae
    linarith [hmarg_fst 0, hmarg_snd 0]
  have hp_eq : (p : ℝ) = 1 / 4 := le_antisymm hp_le_quarter hp
  have h_ae_eq : ∀ n : ℕ, ∀ᵐ q ∂μ, q.1 n = q.2 n := by
    intro n
    have heq_sub : μ.real {q | q.2 n = true} =
        μ.real ({q | q.1 n = true} ∩ {q | q.2 n = true}) +
          μ.real ({q | q.2 n = true} \ {q | q.1 n = true}) := by
      rw [← measureReal_inter_add_sdiff (hm_fst_n n), Set.inter_comm]
    have h12 : μ.real ({q | q.1 n = true} ∩ {q | q.2 n = true}) =
        μ.real {q | q.1 n = true} := by
      refine measureReal_congr ?_
      filter_upwards [hq_ae] with q hq
      simp only [mem_inter_iff, mem_ofPred_eq]
      exact ⟨And.left, fun h1 ↦ ⟨h1,
        top_le_iff.mp (by have h := hq n; rw [h1] at h; exact h)⟩⟩
    have hdiff_zero : μ.real ({q | q.2 n = true} \ {q | q.1 n = true}) = 0 := by
      linarith [hmarg_fst n, hmarg_snd n]
    have hdiff_null : μ ({q | q.2 n = true} \ {q | q.1 n = true}) = 0 :=
      (measureReal_eq_zero_iff (measure_ne_top μ _)).mp hdiff_zero
    rw [ae_iff]
    refine measure_mono_null (fun q hq_ne ↦ ?_)
      (measure_union_null hdiff_null (ae_iff.mp hq_ae))
    by_cases h_le : ∀ k : ℕ, q.1 k ≤ q.2 k
    · left
      have hqn := h_le n
      cases h1 : q.1 n <;> cases h2 : q.2 n
      · exact (hq_ne (h1.trans h2.symm)).elim
      · exact ⟨h2, by simp [h1]⟩
      · exfalso; rw [h1, h2] at hqn; exact absurd hqn (by decide)
      · exact (hq_ne (h1.trans h2.symm)).elim
    · right; exact h_le
  have hpair_fst : μ.real {q | q.1 0 = true ∧ q.1 1 = true} = 1 / 16 := by
    have hpre : {q : (ℕ → Bool) × (ℕ → Bool) | q.1 0 = true ∧ q.1 1 = true} =
        Prod.fst ⁻¹' Set.pi ({0, 1} : Finset ℕ) (fun _ ↦ {true}) := by
      ext q
      simp only [mem_ofPred_eq, mem_preimage, Set.mem_pi, Finset.coe_insert, Finset.coe_singleton,
        Set.mem_insert_iff, Set.mem_singleton_iff]
      refine ⟨fun ⟨h0, h1⟩ i hi ↦ ?_, fun h ↦ ⟨?_, ?_⟩⟩
      · rcases hi with rfl | rfl <;> simp [h0, h1]
      · simpa using h 0 (Or.inl rfl)
      · simpa using h 1 (Or.inr rfl)
    rw [hpre, measureReal_def, ← Measure.map_apply measurable_fst
      (MeasurableSet.pi ({0, 1} : Finset ℕ).countable_toSet fun _ _ ↦ MeasurableSet.of_discrete),
      hfst, bernoulliHomMeasure_def, bernoulliProdMeasure_def,
      Measure.infinitePi_pi _ (fun _ _ ↦ MeasurableSet.of_discrete),
      Finset.prod_pair (by decide : (0 : ℕ) ≠ 1)]
    have hsing : bernoulliMeasure true false p {true} = ENNReal.ofReal (1 / 4) := by
      rw [bernoulliMeasure_apply_of_mem_of_notMem p MeasurableSet.of_discrete rfl
        Bool.false_ne_true]
      have hp_nn : (toNNReal p : ℝ≥0∞) = ENNReal.ofReal (p : ℝ) := by
        rw [ENNReal.ofReal_eq_coe_nnreal p.property.1]; rfl
      rw [hp_nn, hp_eq]
    rw [hsing, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by norm_num)]
    norm_num
  have hpair_snd : μ.real {q | q.2 0 = true ∧ q.2 1 = true} = 1 / 8 := by
    have hpre : {q : (ℕ → Bool) × (ℕ → Bool) | q.2 0 = true ∧ q.2 1 = true} =
        Prod.snd ⁻¹' {ξ : ℕ → Bool | ξ 0 = true ∧ ξ 1 = true} := rfl
    have hm_pair : MeasurableSet {ξ : ℕ → Bool | ξ 0 = true ∧ ξ 1 = true} :=
      ((measurableSet_singleton true).preimage (measurable_pi_apply 0)).inter
        ((measurableSet_singleton true).preimage (measurable_pi_apply 1))
    rw [hpre, measureReal_def, ← Measure.map_apply measurable_snd hm_pair, hsnd,
      Measure.map_apply hm_mc hm_pair]
    simpa [← measureReal_def] using movingConjField_real_pair_true
  have hpair_eq : μ.real {q | q.1 0 = true ∧ q.1 1 = true} =
      μ.real {q | q.2 0 = true ∧ q.2 1 = true} := by
    refine measureReal_congr ?_
    filter_upwards [h_ae_eq 0, h_ae_eq 1] with q h0 h1
    simp only [h0, h1]
  linarith

end OneDependentAndSharpness

end ProbabilityTheory
