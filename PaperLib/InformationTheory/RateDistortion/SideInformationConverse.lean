module

public import PaperLib.InformationTheory.Entropy.Conditional
public import PaperLib.InformationTheory.RateDistortion.SideInformation

import PaperLib.InformationTheory.Entropy.MarkovChain
import PaperLib.InformationTheory.RateDistortion.Duality
import Mathlib.Analysis.Convex.Function
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Multi-Letter Converse for Side-Information Rate-Distortion

Multi-letter conditional mutual information converse lower bound
$I(U^K; V^K \mid S^K) \ge K R_{\mathrm{SI}}(p_{U,S}, d, D)$ for memoryless discrete sources
with two-sided side information, together with a concrete non-degenerate binary Hamming distortion
witness comparing correlated versus independent side information.

## Main declarations

- `InformationTheory.condMutualInfoRVReal_ge_mul_siRateDistortionNat`: multi-letter conditional
  mutual information lower bound in nats.
- `InformationTheory.condMutualInfoRVReal_ge_mul_siRateDistortion`: multi-letter conditional
  mutual information lower bound in bits.
- `InformationTheory.exists_bool_siRateDistortion_witness`: concrete binary-source witness under
  Hamming distortion showing $R_{\mathrm{SI}} = 0 < 1$ when comparing correlated versus
  independent uniform side information.

## References

* Sravan Kumar Ankireddy, S. Ashwin Hebbar, Yihan Jiang, Hyeji Kim, Pramod Viswanath,
  *Compressed Error HARQ: Feedback Communication on Noise-Asymmetric Channels*, arXiv:2302.10170
  (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open scoped BigOperators ENNReal NNReal
open MeasureTheory ProbabilityTheory Set

namespace InformationTheory

private lemma log_two_pos_sic : 0 < Real.log 2 := Real.log_pos (by norm_num)

private lemma discrete_dite_eq_left_sic {P : Prop} [Decidable P] {α : Type*}
    {f : P → α} {g : ¬P → α} (h : P) : (if hp : P then f hp else g hp) = f h := by
  simp [h]

private lemma condMutualInfoRVReal_triple_eq_add {Ω α β γ δ : Type*} [MeasurableSpace Ω]
    [Fintype α] [Fintype β] [Fintype γ] [Fintype δ]
    [MeasurableSpace α] [MeasurableSingletonClass α]
    [MeasurableSpace β] [MeasurableSingletonClass β]
    [MeasurableSpace γ] [MeasurableSingletonClass γ]
    [MeasurableSpace δ] [MeasurableSingletonClass δ]
    {X : Ω → α} {Y : Ω → β} {W : Ω → δ} {Z : Ω → γ} {P : Measure Ω}
    [IsProbabilityMeasure P]
    (hX : AEMeasurable X P) (hY : AEMeasurable Y P) (hW : AEMeasurable W P)
    (hZ : AEMeasurable Z P) :
    condMutualInfoRVReal X (fun ω ↦ (Y ω, W ω)) Z P =
      condMutualInfoRVReal X Y Z P + condMutualInfoRVReal X W (fun ω ↦ (Y ω, Z ω)) P := by
  rw [condMutualInfoRVReal_eq_cond_sub hX (hY.prodMk hW) hZ,
    condMutualInfoRVReal_eq_cond_sub hX hY hZ,
    condMutualInfoRVReal_eq_cond_sub hX hW (hY.prodMk hZ)]
  have hassoc : condEntropyRVReal X (fun ω ↦ ((Y ω, W ω), Z ω)) P =
      condEntropyRVReal X (fun ω ↦ (W ω, (Y ω, Z ω))) P := by
    let e : (β × δ) × γ ≃ᵐ δ × (β × γ) :=
      { toEquiv :=
          { toFun := fun p ↦ (p.1.2, (p.1.1, p.2))
            invFun := fun q ↦ ((q.2.1, q.1), q.2.2)
            left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
            right_inv := fun ⟨_, ⟨_, _⟩⟩ ↦ rfl }
        measurable_toFun := Measurable.of_discrete
        measurable_invFun := Measurable.of_discrete }
    have hc : e ∘ (fun ω ↦ ((Y ω, W ω), Z ω)) = fun ω ↦ (W ω, (Y ω, Z ω)) := rfl
    rw [← hc]
    exact (condEntropyRVReal_comp_equiv_right e hX ((hY.prodMk hW).prodMk hZ)).symm
  rw [hassoc]; ring

private lemma condMutualInfoRVReal_le_prod_right {Ω α β γ δ : Type*} [MeasurableSpace Ω]
    [Fintype α] [Fintype β] [Fintype γ] [Fintype δ]
    [MeasurableSpace α] [MeasurableSingletonClass α]
    [MeasurableSpace β] [MeasurableSingletonClass β]
    [MeasurableSpace γ] [MeasurableSingletonClass γ]
    [MeasurableSpace δ] [MeasurableSingletonClass δ]
    {X : Ω → α} {Y : Ω → β} {W : Ω → δ} {Z : Ω → γ} {P : Measure Ω}
    [IsProbabilityMeasure P]
    (hX : AEMeasurable X P) (hY : AEMeasurable Y P) (hW : AEMeasurable W P)
    (hZ : AEMeasurable Z P) :
    condMutualInfoRVReal X Y Z P ≤ condMutualInfoRVReal X (fun ω ↦ (Y ω, W ω)) Z P := by
  rw [condMutualInfoRVReal_triple_eq_add hX hY hW hZ]
  exact le_add_of_nonneg_right (condMutualInfoRVReal_nonneg hX hW (hY.prodMk hZ))

private lemma condMutualInfoRVReal_le_of_indepFun_pair {Ω α β γ δ : Type*} [MeasurableSpace Ω]
    [Fintype α] [Fintype β] [Fintype γ] [Fintype δ]
    [MeasurableSpace α] [MeasurableSingletonClass α]
    [MeasurableSpace β] [MeasurableSingletonClass β]
    [MeasurableSpace γ] [MeasurableSingletonClass γ]
    [MeasurableSpace δ] [MeasurableSingletonClass δ]
    {X : Ω → α} {Y : Ω → β} {W : Ω → δ} {Z : Ω → γ} {P : Measure Ω}
    [IsProbabilityMeasure P]
    (hX : AEMeasurable X P) (hY : AEMeasurable Y P) (hW : AEMeasurable W P)
    (hZ : AEMeasurable Z P) (hind : (fun ω ↦ (X ω, Z ω)) ⟂ᵢ[P] W) :
    condMutualInfoRVReal X Y Z P ≤ condMutualInfoRVReal X Y (fun ω ↦ (W ω, Z ω)) P := by
  have h1 : condMutualInfoRVReal X W Z P = 0 := by
    rw [condMutualInfoRVReal_eq_cond_sub hX hW hZ]
    have hXZ_W : condEntropyRVReal (fun ω ↦ (X ω, Z ω)) W P =
        shannonEntropyRVReal (fun ω ↦ (X ω, Z ω)) P :=
      (condEntropyRVReal_eq_shannonEntropyRVReal_iff (hX.prodMk hZ) hW).mpr hind
    have hZ_W : condEntropyRVReal Z W P = shannonEntropyRVReal Z P :=
      (condEntropyRVReal_eq_shannonEntropyRVReal_iff hZ hW).mpr
        (hind.comp measurable_snd measurable_id)
    have hZW_prod : condEntropyRVReal (fun ω ↦ (X ω, Z ω)) W P =
        condEntropyRVReal Z W P + condEntropyRVReal X (fun ω ↦ (Z ω, W ω)) P :=
      condEntropyRVReal_prod_left hX hZ hW
    have hswap : condEntropyRVReal X (fun ω ↦ (Z ω, W ω)) P =
        condEntropyRVReal X (fun ω ↦ (W ω, Z ω)) P := by
      change condEntropyRVReal X (MeasurableEquiv.prodComm ∘ fun ω ↦ (W ω, Z ω)) P = _
      exact condEntropyRVReal_comp_equiv_right MeasurableEquiv.prodComm hX (hW.prodMk hZ)
    have hchain := shannonEntropyRVReal_prod_eq_right hX hZ
    linarith
  have htriple := condMutualInfoRVReal_triple_eq_add hX hW hY hZ
  rw [h1, zero_add] at htriple
  have hdrop : condMutualInfoRVReal X Y Z P ≤ condMutualInfoRVReal X (fun ω ↦ (W ω, Y ω)) Z P := by
    have hproj : condMutualInfoRVReal X Y Z P ≤ condMutualInfoRVReal X (fun ω ↦ (Y ω, W ω)) Z P :=
      condMutualInfoRVReal_le_prod_right hX hY hW hZ
    have heq : condMutualInfoRVReal X (fun ω ↦ (W ω, Y ω)) Z P =
        condMutualInfoRVReal X (fun ω ↦ (Y ω, W ω)) Z P := by
      rw [condMutualInfoRVReal_def, condMutualInfoRVReal_def]
      have ha : condEntropyRVReal (fun ω ↦ (W ω, Y ω)) Z P =
          condEntropyRVReal (fun ω ↦ (Y ω, W ω)) Z P := by
        change condEntropyRVReal (MeasurableEquiv.prodComm ∘ fun ω ↦ (Y ω, W ω)) Z P = _
        exact condEntropyRVReal_comp_equiv_left MeasurableEquiv.prodComm (hY.prodMk hW) hZ
      have hb : condEntropyRVReal (fun ω ↦ (X ω, (W ω, Y ω))) Z P =
          condEntropyRVReal (fun ω ↦ (X ω, (Y ω, W ω))) Z P := by
        change condEntropyRVReal ((MeasurableEquiv.refl α).prodCongr MeasurableEquiv.prodComm ∘
          fun ω ↦ (X ω, (Y ω, W ω))) Z P = _
        exact condEntropyRVReal_comp_equiv_left
          ((MeasurableEquiv.refl α).prodCongr MeasurableEquiv.prodComm)
          (hX.prodMk (hY.prodMk hW)) hZ
      rw [ha, hb]
    linarith
  linarith

private lemma single_letter_si_feasible_and_mi
    {Ω U S V : Type*} [MeasurableSpace Ω] [Fintype U] [Fintype S] [Fintype V]
    [MeasurableSpace U] [MeasurableSingletonClass U]
    [MeasurableSpace S] [MeasurableSingletonClass S]
    [MeasurableSpace V] [MeasurableSingletonClass V]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {pUS : PMF (U × S)} {U_rv : Ω → U} {S_rv : Ω → S} {V_rv : Ω → V}
    (hU : Measurable U_rv) (hS : Measurable S_rv) (hV : Measurable V_rv)
    (hlaw : P.map (fun ω ↦ (U_rv ω, S_rv ω)) = pUS.toMeasure)
    (d : U → V → ℝ) :
    ∃ W ∈ siRdFeasibleChannels pUS d (∫ ω, d (U_rv ω) (V_rv ω) ∂P),
      siChannelMutualInfoNat pUS W = condMutualInfoRVReal U_rv V_rv S_rv P := by
  classical
  have hΩ_ne : Nonempty Ω := Measure.nonempty_of_neZero P
  let ω₀ : Ω := Classical.choice hΩ_ne
  have _ : Nonempty V := ⟨V_rv ω₀⟩
  let W : DiscreteChannel (U × S) V := fun z ↦
    if hz : pUS z ≠ 0 then
      PMF.ofFintype (fun v : V ↦
        (P.map (fun ω ↦ ((U_rv ω, S_rv ω), V_rv ω)) {(z, v)}) / pUS z) (by
        have hsum_v :
            ∑ v : V, P.map (fun ω ↦ ((U_rv ω, S_rv ω), V_rv ω)) {(z, v)} = pUS z := by
          have hfst := congrArg (fun m : Measure (U × S) ↦ m {z})
            (Measure.fst_map_prodMk₀ (μ := P) (hU.prodMk hS).aemeasurable hV.aemeasurable)
          rw [Measure.fst_apply (measurableSet_singleton z), hlaw,
            PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)] at hfst
          rw [← hfst]
          have hpre : Prod.fst ⁻¹' ({z} : Set (U × S)) =
              ⋃ v : V, {(z, v)} := by ext ⟨a, b⟩; simp [eq_comm]
          have hdisj : Pairwise (Function.onFun Disjoint fun v : V ↦
              ({(z, v)} : Set ((U × S) × V))) := fun v₁ v₂ hne ↦
            Set.disjoint_singleton.mpr (by intro h; exact hne (Prod.ext_iff.mp h).2)
          rw [hpre, measure_iUnion hdisj fun _ ↦ measurableSet_singleton _, tsum_fintype]
        simp_rw [div_eq_mul_inv]
        rw [← Finset.sum_mul, hsum_v, ENNReal.mul_inv_cancel hz (pUS.apply_ne_top z)])
    else PMF.pure (V_rv ω₀)
  have hjoint :
      P.map (fun ω ↦ ((U_rv ω, S_rv ω), V_rv ω)) = (channelJointPMF pUS W).toMeasure := by
    have _ : IsProbabilityMeasure (P.map fun ω ↦ ((U_rv ω, S_rv ω), V_rv ω)) :=
      (Measure.isProbabilityMeasure_map_iff
        ((hU.prodMk hS).prodMk hV).aemeasurable).mpr inferInstance
    rw [← (P.map fun ω ↦ ((U_rv ω, S_rv ω), V_rv ω)).toPMF_toMeasure]
    congr 1; ext ⟨z, v⟩
    rw [Measure.toPMF_apply, channelJointPMF_apply]
    by_cases hz : pUS z = 0
    · have h0 : P.map (fun ω ↦ ((U_rv ω, S_rv ω), V_rv ω)) {(z, v)} = 0 := by
        have hle : P.map (fun ω ↦ ((U_rv ω, S_rv ω), V_rv ω)) {(z, v)} ≤
            (P.map (fun ω ↦ (U_rv ω, S_rv ω))) {z} := by
          rw [← Measure.fst_map_prodMk₀ (hU.prodMk hS).aemeasurable hV.aemeasurable,
            Measure.fst_apply (measurableSet_singleton z)]
          exact measure_mono (fun ⟨a, b⟩ h ↦ by simp only [Set.mem_singleton_iff] at h; simp [h])
        rw [hlaw, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _), hz] at hle
        exact le_antisymm hle bot_le
      simp [hz, h0]
    · simp only [W, discrete_dite_eq_left_sic hz, PMF.ofFintype_apply]
      rw [ENNReal.mul_div_cancel hz (pUS.apply_ne_top z)]
  have hdist : siExpectedDistortion pUS W d = ∫ ω, d (U_rv ω) (V_rv ω) ∂P := by
    rw [siExpectedDistortion_eq_expectedDistortion]
    exact expectedDistortion_eq_integral (hU.prodMk hS).aemeasurable hV.aemeasurable hjoint
      (fun z v ↦ d z.1 v)
  have hfeas : W ∈ siRdFeasibleChannels pUS d (∫ ω, d (U_rv ω) (V_rv ω) ∂P) := by
    rw [mem_siRdFeasibleChannels_iff, hdist]
  have hmi : siChannelMutualInfoNat pUS W = condMutualInfoRVReal U_rv V_rv S_rv P := by
    rw [siChannelMutualInfoNat_eq_condMutualInfoRVReal,
      condMutualInfoRVReal_def, condMutualInfoRVReal_def,
      condEntropyRVReal_def, condEntropyRVReal_def, condEntropyRVReal_def,
      condEntropyRVReal_def, condEntropyRVReal_def, condEntropyRVReal_def]
    have hm1 : (channelJointPMF pUS W).toMeasure.map (fun z : (U × S) × V ↦ (z.1.1, z.1.2)) =
        P.map (fun ω ↦ (U_rv ω, S_rv ω)) := by
      rw [← hjoint, Measure.map_map (by fun_prop) ((hU.prodMk hS).prodMk hV)]; rfl
    have hm2 : (channelJointPMF pUS W).toMeasure.map (fun z : (U × S) × V ↦ (z.2, z.1.2)) =
        P.map (fun ω ↦ (V_rv ω, S_rv ω)) := by
      rw [← hjoint, Measure.map_map (by fun_prop) ((hU.prodMk hS).prodMk hV)]; rfl
    have hm3 : (channelJointPMF pUS W).toMeasure.map
        (fun z : (U × S) × V ↦ ((z.1.1, z.2), z.1.2)) =
        P.map (fun ω ↦ ((U_rv ω, V_rv ω), S_rv ω)) := by
      rw [← hjoint, Measure.map_map (by fun_prop) ((hU.prodMk hS).prodMk hV)]; rfl
    rw [hm1, hm2, hm3]
  exact ⟨W, hfeas, hmi⟩

private lemma siRdFeasibleChannels_avg_nonempty
    {Ω U S V : Type*} [MeasurableSpace Ω] [Fintype U] [Fintype S] [Fintype V]
    [MeasurableSpace U] [MeasurableSingletonClass U]
    [MeasurableSpace S] [MeasurableSingletonClass S]
    [MeasurableSpace V] [MeasurableSingletonClass V]
    {P : Measure Ω} [IsProbabilityMeasure P] {K : ℕ} (hK : 1 ≤ K)
    {pUS : PMF (U × S)} {U_rv : Fin K → Ω → U} {S_rv : Fin K → Ω → S}
    {V_rv : Ω → Fin K → V}
    (hU : ∀ i, Measurable (U_rv i)) (hS : ∀ i, Measurable (S_rv i)) (hV : Measurable V_rv)
    (hlaw : ∀ i, P.map (fun ω ↦ (U_rv i ω, S_rv i ω)) = pUS.toMeasure)
    {d : U → V → ℝ} {D : ℝ}
    (hdist : (∑ i : Fin K, ∫ ω, d (U_rv i ω) (V_rv ω i) ∂P) / (K : ℝ) ≤ D) :
    (siRdFeasibleChannels pUS d D).Nonempty := by
  have hK_pos : (0 : ℝ) < K := by exact_mod_cast hK
  let D_i : Fin K → ℝ := fun i ↦ ∫ ω, d (U_rv i ω) (V_rv ω i) ∂P
  have hfeas_i : ∀ i : Fin K, D_i i ∈ {r : ℝ | (siRdFeasibleChannels pUS d r).Nonempty} :=
    fun i ↦
      let ⟨W, hW, _⟩ := single_letter_si_feasible_and_mi (hU i) (hS i)
        ((measurable_pi_apply i).comp hV) (hlaw i) d
      ⟨W, hW⟩
  have hc := (siRateDistortionNat_convexOn pUS d).1
  have hw0 : ∀ i ∈ (Finset.univ : Finset (Fin K)), (0 : ℝ) ≤ (K : ℝ)⁻¹ :=
    fun _ _ ↦ inv_nonneg.mpr hK_pos.le
  have hw1 : ∑ i : Fin K, (K : ℝ)⁻¹ = 1 := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_inv_cancel₀ hK_pos.ne']
  have havg : ((∑ i : Fin K, D_i i) / (K : ℝ)) ∈
      {r : ℝ | (siRdFeasibleChannels pUS d r).Nonempty} := by
    simpa [smul_eq_mul, div_eq_inv_mul, Finset.mul_sum] using
      hc.sum_mem hw0 hw1 fun i _ ↦ hfeas_i i
  obtain ⟨W₀, hW₀⟩ := havg
  exact ⟨W₀, le_trans hW₀ hdist⟩

private def prefixSuccMeasurableEquiv (U : Type*) [MeasurableSpace U]
    {K m : ℕ} (hm : m < K) :
    ({j : Fin K // j.val < m + 1} → U) ≃ᵐ U × ({j : Fin K // j.val < m} → U) :=
  { toEquiv :=
      { toFun := fun f ↦ (f ⟨⟨m, hm⟩, Nat.lt_succ_self m⟩,
          fun j ↦ f ⟨j.val, Nat.lt_succ_of_lt j.property⟩)
        invFun := fun ⟨x, g⟩ ⟨j, hj⟩ ↦
          if hjm : j.val = m then x
          else g ⟨j, lt_of_le_of_ne (Nat.lt_succ_iff.mp hj) hjm⟩
        left_inv := fun f ↦ by
          ext ⟨j, hj⟩
          dsimp only
          split_ifs with hjm
          · have hj_eq : j = ⟨m, hm⟩ := Fin.ext hjm; subst hj_eq; rfl
          · rfl
        right_inv := fun ⟨x, g⟩ ↦
          Prod.ext (by simp) (funext fun ⟨j, hj⟩ ↦ by
            have hne : j.val ≠ m := ne_of_lt hj
            simp [hne]) }
    measurable_toFun := by dsimp; fun_prop
    measurable_invFun := by
      dsimp
      refine measurable_pi_iff.mpr fun ⟨j, hj⟩ ↦ ?_
      dsimp only
      split_ifs with hjm <;> fun_prop }

private def piSplitCoordMeasurableEquiv {ι : Type*} [DecidableEq ι] (α : Type*)
    [MeasurableSpace α] (i₀ : ι) :
    (ι → α) ≃ᵐ α × ({j : ι // j ≠ i₀} → α) :=
  { toEquiv :=
      { toFun := fun f ↦ (f i₀, fun j ↦ f j.val)
        invFun := fun ⟨x, g⟩ j ↦ if hj : j = i₀ then x else g ⟨j, hj⟩
        left_inv := fun f ↦ by ext j; dsimp; split_ifs with h <;> simp [h]
        right_inv := fun ⟨x, g⟩ ↦
          Prod.ext (by simp) (funext fun ⟨j, hj⟩ ↦ by simp [hj]) }
    measurable_toFun := by dsimp; fun_prop
    measurable_invFun := by
      refine measurable_pi_iff.mpr fun j ↦ ?_
      change Measurable fun x : α × ({j : ι // j ≠ i₀} → α) ↦
        if hj : j = i₀ then x.1 else x.2 ⟨j, hj⟩
      split_ifs with hj <;> fun_prop }

private def prefixSMeasurableEquiv (U S : Type*) [MeasurableSpace U] [MeasurableSpace S]
    {K m : ℕ} (i₀ : Fin K) :
    (({j : Fin K // j.val < m} → U) × (Fin K → S)) ≃ᵐ
      ((({j : Fin K // j.val < m} → U) × ({j : Fin K // j ≠ i₀} → S)) × S) :=
  { toEquiv :=
      { toFun := fun ⟨u, s⟩ ↦ ((u, fun j ↦ s j.val), s i₀)
        invFun := fun ⟨⟨u, g⟩, x⟩ ↦ (u, fun j ↦ if hj : j = i₀ then x else g ⟨j, hj⟩)
        left_inv := fun ⟨u, s⟩ ↦
          Prod.ext rfl (funext fun j ↦ by dsimp; split_ifs with h <;> simp [h])
        right_inv := fun ⟨⟨u, g⟩, x⟩ ↦
          Prod.ext (Prod.ext rfl (funext fun ⟨j, hj⟩ ↦ by simp [hj])) (by simp) }
    measurable_toFun := by dsimp; fun_prop
    measurable_invFun := by
      refine measurable_fst.fst.prodMk (measurable_pi_iff.mpr fun j ↦ ?_)
      split_ifs with hj <;> fun_prop }

/-- **Multi-letter conditional mutual information converse bound**: if $(U_i, S_i)_{i=0}^{K-1}$
are mutually independent identically distributed pairs with law $p_{U,S}$ (`K ≥ 1`) and
$V : \Omega \to \mathrm{Fin}\,K \to V$ achieves normalized expected distortion at most $D$, then
$I_{\mathrm{nat}}(U^K; V^K \mid S^K) \ge K\, R_{\mathrm{SI},\mathrm{nat}}(p_{U,S}, d, D)$. -/
theorem condMutualInfoRVReal_ge_mul_siRateDistortionNat
    {Ω U S V : Type*} [MeasurableSpace Ω] [Fintype U] [Fintype S] [Fintype V]
    [MeasurableSpace U] [MeasurableSingletonClass U]
    [MeasurableSpace S] [MeasurableSingletonClass S]
    [MeasurableSpace V] [MeasurableSingletonClass V]
    {P : Measure Ω} [IsProbabilityMeasure P] {K : ℕ} (hK : 1 ≤ K)
    {pUS : PMF (U × S)} {U_rv : Fin K → Ω → U} {S_rv : Fin K → Ω → S}
    {V_rv : Ω → Fin K → V}
    (hU : ∀ i, Measurable (U_rv i)) (hS : ∀ i, Measurable (S_rv i)) (hV : Measurable V_rv)
    (hind : iIndepFun (fun i ω ↦ (U_rv i ω, S_rv i ω)) P)
    (hlaw : ∀ i, P.map (fun ω ↦ (U_rv i ω, S_rv i ω)) = pUS.toMeasure)
    {d : U → V → ℝ} {D : ℝ}
    (hdist : (∑ i : Fin K, ∫ ω, d (U_rv i ω) (V_rv ω i) ∂P) / (K : ℝ) ≤ D) :
    (K : ℝ) * siRateDistortionNat pUS d D ≤
      condMutualInfoRVReal (fun ω i ↦ U_rv i ω) V_rv (fun ω i ↦ S_rv i ω) P := by
  classical
  have hK_pos : (0 : ℝ) < K := by exact_mod_cast hK
  have hU_full : AEMeasurable (fun ω i ↦ U_rv i ω) P :=
    (measurable_pi_iff.mpr hU).aemeasurable
  have hS_full : AEMeasurable (fun ω i ↦ S_rv i ω) P :=
    (measurable_pi_iff.mpr hS).aemeasurable
  have hV_full : AEMeasurable V_rv P := hV.aemeasurable
  let Sfull : Ω → Fin K → S := fun ω i ↦ S_rv i ω
  have hchain : ∀ m : ℕ, m ≤ K →
      (∑ i ∈ Finset.univ.filter (fun j : Fin K ↦ j.val < m),
        condMutualInfoRVReal (U_rv i) (fun ω ↦ V_rv ω i) (S_rv i) P) ≤
      condMutualInfoRVReal (fun ω (j : {j : Fin K // j.val < m}) ↦ U_rv j.val ω)
        V_rv Sfull P := by
    intro m hm
    induction m with
    | zero =>
      have hemp : (Finset.univ.filter fun j : Fin K ↦ j.val < 0) = ∅ := by ext j; simp
      rw [hemp, Finset.sum_empty]
      exact condMutualInfoRVReal_nonneg
        (measurable_pi_iff.mpr fun (j : {j : Fin K // j.val < 0}) ↦ hU j.val).aemeasurable
        hV_full hS_full
    | succ m ih =>
      have hm_le : m ≤ K := Nat.le_of_succ_le hm
      let i₀ : Fin K := ⟨m, hm⟩
      have hU_succ : AEMeasurable (fun ω (j : {j : Fin K // j.val < m + 1}) ↦ U_rv j.val ω) P :=
        (measurable_pi_iff.mpr fun (j : {j : Fin K // j.val < m + 1}) ↦ hU j.val).aemeasurable
      have hU_pref : AEMeasurable (fun ω (j : {j : Fin K // j.val < m}) ↦ U_rv j.val ω) P :=
        (measurable_pi_iff.mpr fun (j : {j : Fin K // j.val < m}) ↦ hU j.val).aemeasurable
      have hcomp_U : (prefixSuccMeasurableEquiv U hm) ∘
          (fun ω (j : {j : Fin K // j.val < m + 1}) ↦ U_rv j.val ω) =
          fun ω ↦ (U_rv i₀ ω, fun (j : {j : Fin K // j.val < m}) ↦ U_rv j.val ω) := rfl
      have hcomm_left :
          condMutualInfoRVReal (fun ω (j : {j : Fin K // j.val < m + 1}) ↦ U_rv j.val ω)
              V_rv Sfull P =
            condMutualInfoRVReal V_rv
              (fun ω ↦ (U_rv i₀ ω, fun (j : {j : Fin K // j.val < m}) ↦ U_rv j.val ω))
              Sfull P := by
        rw [condMutualInfoRVReal_comm hU_succ hV_full hS_full]
        have hcomp_swap :
            condMutualInfoRVReal V_rv (fun ω (j : {j : Fin K // j.val < m + 1}) ↦ U_rv j.val ω)
                Sfull P =
              condMutualInfoRVReal V_rv ((prefixSuccMeasurableEquiv U hm) ∘
                fun ω (j : {j : Fin K // j.val < m + 1}) ↦ U_rv j.val ω) Sfull P := by
          rw [condMutualInfoRVReal_def, condMutualInfoRVReal_def]
          have h1 := (condEntropyRVReal_comp_equiv_left
            (prefixSuccMeasurableEquiv U hm) hU_succ hS_full).symm
          have h2 := (condEntropyRVReal_comp_equiv_left
            ((MeasurableEquiv.refl (Fin K → V)).prodCongr (prefixSuccMeasurableEquiv U hm))
            (hV_full.prodMk hU_succ) hS_full).symm
          rw [h1, h2]; rfl
        rwa [hcomp_U] at hcomp_swap
      have htriple :=
        condMutualInfoRVReal_triple_eq_add hV_full hU_pref (hU i₀).aemeasurable hS_full
      have hfirst :
          condMutualInfoRVReal V_rv (fun ω (j : {j : Fin K // j.val < m}) ↦ U_rv j.val ω)
              Sfull P =
            condMutualInfoRVReal (fun ω (j : {j : Fin K // j.val < m}) ↦ U_rv j.val ω)
              V_rv Sfull P :=
        condMutualInfoRVReal_comm hV_full hU_pref hS_full
      have hswap_pair :
          condMutualInfoRVReal V_rv
              (fun ω ↦ (U_rv i₀ ω, fun (j : {j : Fin K // j.val < m}) ↦ U_rv j.val ω))
              Sfull P =
            condMutualInfoRVReal V_rv
              (fun ω ↦ (fun (j : {j : Fin K // j.val < m}) ↦ U_rv j.val ω, U_rv i₀ ω))
              Sfull P := by
        rw [condMutualInfoRVReal_def, condMutualInfoRVReal_def]
        have ha := (condEntropyRVReal_comp_equiv_left MeasurableEquiv.prodComm
          ((hU i₀).aemeasurable.prodMk hU_pref) hS_full).symm
        have hb := (condEntropyRVReal_comp_equiv_left
          ((MeasurableEquiv.refl (Fin K → V)).prodCongr MeasurableEquiv.prodComm)
          (hV_full.prodMk ((hU i₀).aemeasurable.prodMk hU_pref)) hS_full).symm
        have hcp : MeasurableEquiv.prodComm ∘
            (fun ω ↦ (U_rv i₀ ω, fun (j : {j : Fin K // j.val < m}) ↦ U_rv j.val ω)) =
            fun ω ↦ (fun (j : {j : Fin K // j.val < m}) ↦ U_rv j.val ω, U_rv i₀ ω) := rfl
        rw [ha, hb, hcp]; rfl
      have hsecond_comm :
          condMutualInfoRVReal V_rv (U_rv i₀)
              (fun ω ↦ ((fun (j : {j : Fin K // j.val < m}) ↦ U_rv j.val ω), Sfull ω)) P =
            condMutualInfoRVReal (U_rv i₀) V_rv
              (fun ω ↦ ((fun (j : {j : Fin K // j.val < m}) ↦ U_rv j.val ω), Sfull ω)) P :=
        condMutualInfoRVReal_comm hV_full (hU i₀).aemeasurable (hU_pref.prodMk hS_full)
      have hsecond_indep :
          (fun ω ↦ (U_rv i₀ ω, S_rv i₀ ω)) ⟂ᵢ[P]
            fun ω ↦ ((fun (j : {j : Fin K // j.val < m}) ↦ U_rv j.val ω),
              (fun (j : {j : Fin K // j ≠ i₀}) ↦ S_rv j.val ω)) := by
        have hind_set := hind.indepFun_set {i₀} ({i₀}ᶜ : Set (Fin K))
          (Set.disjoint_singleton_left.mpr (by simp)) (fun j ↦ (hU j).prodMk (hS j))
        exact hind_set.comp
          (φ := fun (z : ∀ r : ({i₀} : Set (Fin K)), U × S) ↦ z ⟨i₀, Set.mem_singleton i₀⟩)
          (ψ := fun (z : ∀ r : ({i₀}ᶜ : Set (Fin K)), U × S) ↦
            (fun (j : {j : Fin K // j.val < m}) ↦
              (z ⟨j.val, by simp [i₀, Fin.ext_iff, ne_of_lt j.property]⟩).1,
             fun (j : {j : Fin K // j ≠ i₀}) ↦ (z ⟨j.val, by simpa using j.property⟩).2))
          (measurable_pi_apply _) Measurable.of_discrete
      have heS_eq :
          condMutualInfoRVReal (U_rv i₀) V_rv
              (fun ω ↦ ((fun (j : {j : Fin K // j.val < m}) ↦ U_rv j.val ω), Sfull ω)) P =
            condMutualInfoRVReal (U_rv i₀) V_rv
              (fun ω ↦ ((fun (j : {j : Fin K // j.val < m}) ↦ U_rv j.val ω,
                fun (j : {j : Fin K // j ≠ i₀}) ↦ S_rv j.val ω), S_rv i₀ ω)) P := by
        rw [condMutualInfoRVReal_def, condMutualInfoRVReal_def]
        have ha := (condEntropyRVReal_comp_equiv_right
          (prefixSMeasurableEquiv U S i₀) (hU i₀).aemeasurable (hU_pref.prodMk hS_full)).symm
        have hb := (condEntropyRVReal_comp_equiv_right
          (prefixSMeasurableEquiv U S i₀) hV_full (hU_pref.prodMk hS_full)).symm
        have hc := (condEntropyRVReal_comp_equiv_right
          (prefixSMeasurableEquiv U S i₀)
          ((hU i₀).aemeasurable.prodMk hV_full) (hU_pref.prodMk hS_full)).symm
        have hcompZ : (prefixSMeasurableEquiv U S i₀) ∘
            (fun ω ↦ ((fun (j : {j : Fin K // j.val < m}) ↦ U_rv j.val ω), Sfull ω)) =
            fun ω ↦ ((fun (j : {j : Fin K // j.val < m}) ↦ U_rv j.val ω,
              fun (j : {j : Fin K // j ≠ i₀}) ↦ S_rv j.val ω), S_rv i₀ ω) := rfl
        rw [ha, hb, hc, hcompZ]
      have hS_other_meas : AEMeasurable
          (fun ω ↦ (fun (j : {j : Fin K // j.val < m}) ↦ U_rv j.val ω,
            fun (j : {j : Fin K // j ≠ i₀}) ↦ S_rv j.val ω)) P :=
        hU_pref.prodMk
          (measurable_pi_iff.mpr fun (j : {j : Fin K // j ≠ i₀}) ↦ hS j.val).aemeasurable
      have hind_step : condMutualInfoRVReal (U_rv i₀) V_rv (S_rv i₀) P ≤
          condMutualInfoRVReal (U_rv i₀) V_rv
            (fun ω ↦ ((fun (j : {j : Fin K // j.val < m}) ↦ U_rv j.val ω,
              fun (j : {j : Fin K // j ≠ i₀}) ↦ S_rv j.val ω), S_rv i₀ ω)) P :=
        condMutualInfoRVReal_le_of_indepFun_pair (hU i₀).aemeasurable hV_full
          hS_other_meas (hS i₀).aemeasurable hsecond_indep
      have hproj_v : condMutualInfoRVReal (U_rv i₀) (fun ω ↦ V_rv ω i₀) (S_rv i₀) P ≤
          condMutualInfoRVReal (U_rv i₀) V_rv (S_rv i₀) P := by
        have hV_split : condMutualInfoRVReal (U_rv i₀) V_rv (S_rv i₀) P =
            condMutualInfoRVReal (U_rv i₀)
              (fun ω ↦ (V_rv ω i₀, fun (j : {j : Fin K // j ≠ i₀}) ↦ V_rv ω j.val))
              (S_rv i₀) P := by
          rw [condMutualInfoRVReal_def, condMutualInfoRVReal_def]
          have ha := (condEntropyRVReal_comp_equiv_left
            (piSplitCoordMeasurableEquiv V i₀) hV_full (hS i₀).aemeasurable).symm
          have hb := (condEntropyRVReal_comp_equiv_left
            ((MeasurableEquiv.refl U).prodCongr (piSplitCoordMeasurableEquiv V i₀))
            ((hU i₀).aemeasurable.prodMk hV_full) (hS i₀).aemeasurable).symm
          have hcompV : (piSplitCoordMeasurableEquiv V i₀) ∘ V_rv =
              fun ω ↦ (V_rv ω i₀, fun (j : {j : Fin K // j ≠ i₀}) ↦ V_rv ω j.val) := rfl
          rw [ha, hb, hcompV]; rfl
        rw [hV_split]
        exact condMutualInfoRVReal_le_prod_right (hU i₀).aemeasurable
          ((measurable_pi_apply i₀).comp hV).aemeasurable
          (measurable_pi_iff.mpr fun (j : {j : Fin K // j ≠ i₀}) ↦
            (measurable_pi_apply j.val).comp hV).aemeasurable
          (hS i₀).aemeasurable
      have hfil : Finset.univ.filter (fun j : Fin K ↦ j.val < m + 1) =
          insert i₀ (Finset.univ.filter (fun j : Fin K ↦ j.val < m)) := by
        ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          i₀, Fin.ext_iff]; omega
      have hnot : i₀ ∉ Finset.univ.filter (fun j : Fin K ↦ j.val < m) := by simp [i₀]
      rw [hfil, Finset.sum_insert hnot]
      have ih_m := ih hm_le
      linarith
  have hchainK := hchain K le_rfl
  have hfilK : Finset.univ.filter (fun j : Fin K ↦ j.val < K) = Finset.univ := by
    ext j; simp
  rw [hfilK] at hchainK
  have hfull_eq : condMutualInfoRVReal (fun ω (j : {j : Fin K // j.val < K}) ↦ U_rv j.val ω)
      V_rv Sfull P = condMutualInfoRVReal (fun ω i ↦ U_rv i ω) V_rv (fun ω i ↦ S_rv i ω) P := by
    let eK : {j : Fin K // j.val < K} ≃ Fin K :=
      { toFun := fun j ↦ j.val, invFun := fun j ↦ ⟨j, j.isLt⟩,
        left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
    let eUK : ({j : Fin K // j.val < K} → U) ≃ᵐ (Fin K → U) :=
      { toEquiv := Equiv.piCongrLeft' (fun _ ↦ U) eK
        measurable_toFun := Measurable.of_discrete, measurable_invFun := Measurable.of_discrete }
    rw [condMutualInfoRVReal_def, condMutualInfoRVReal_def]
    have ha := (condEntropyRVReal_comp_equiv_left eUK
      (measurable_pi_iff.mpr fun j ↦ hU j.val).aemeasurable hS_full).symm
    have hb := (condEntropyRVReal_comp_equiv_left
      (eUK.prodCongr (MeasurableEquiv.refl (Fin K → V)))
      ((measurable_pi_iff.mpr fun j ↦ hU j.val).aemeasurable.prodMk hV_full) hS_full).symm
    rw [ha, hb]; rfl
  rw [hfull_eq] at hchainK
  let D_i : Fin K → ℝ := fun i ↦ ∫ ω, d (U_rv i ω) (V_rv ω i) ∂P
  have hpair : ∀ i : Fin K, ∃ W ∈ siRdFeasibleChannels pUS d (D_i i),
      siChannelMutualInfoNat pUS W = condMutualInfoRVReal (U_rv i) (fun ω ↦ V_rv ω i) (S_rv i) P :=
    fun i ↦ single_letter_si_feasible_and_mi (hU i) (hS i)
      ((measurable_pi_apply i).comp hV) (hlaw i) d
  have hsingle : ∀ i : Fin K, siRateDistortionNat pUS d (D_i i) ≤
      condMutualInfoRVReal (U_rv i) (fun ω ↦ V_rv ω i) (S_rv i) P := fun i ↦ by
    obtain ⟨W, hW, hmi⟩ := hpair i
    exact (siRateDistortionNat_le_of_mem hW).trans_eq hmi
  have hfeas_i : ∀ i : Fin K, D_i i ∈ {r : ℝ | (siRdFeasibleChannels pUS d r).Nonempty} :=
    fun i ↦ let ⟨W, hW, _⟩ := hpair i; ⟨W, hW⟩
  let Davg : ℝ := (∑ i : Fin K, D_i i) / (K : ℝ)
  have hfeas_avg : (siRdFeasibleChannels pUS d Davg).Nonempty :=
    siRdFeasibleChannels_avg_nonempty hK hU hS hV hlaw le_rfl
  have hjensen := (siRateDistortionNat_convexOn pUS d).map_sum_le
    (fun (_ : Fin K) _ ↦ inv_nonneg.mpr hK_pos.le)
    (by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_inv_cancel₀ hK_pos.ne']) (fun i _ ↦ hfeas_i i)
  have havg_eq : ∑ i : Fin K, (K : ℝ)⁻¹ • D_i i = Davg := by
    simp only [Davg, smul_eq_mul, div_eq_inv_mul, Finset.mul_sum]
  rw [havg_eq] at hjensen
  have hanti : siRateDistortionNat pUS d D ≤ siRateDistortionNat pUS d Davg :=
    siRateDistortionNat_anti pUS d hfeas_avg hdist
  have hmul_jensen : (K : ℝ) * siRateDistortionNat pUS d D ≤
      ∑ i : Fin K, siRateDistortionNat pUS d (D_i i) := by
    calc (K : ℝ) * siRateDistortionNat pUS d D
        ≤ (K : ℝ) * siRateDistortionNat pUS d Davg :=
          mul_le_mul_of_nonneg_left hanti hK_pos.le
      _ ≤ (K : ℝ) * ∑ i : Fin K, (K : ℝ)⁻¹ * siRateDistortionNat pUS d (D_i i) := by
          refine mul_le_mul_of_nonneg_left ?_ hK_pos.le
          simpa only [smul_eq_mul] using hjensen
      _ = ∑ i : Fin K, siRateDistortionNat pUS d (D_i i) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [← mul_assoc, mul_inv_cancel₀ hK_pos.ne', one_mul]
  exact hmul_jensen.trans ((Finset.sum_le_sum fun i _ ↦ hsingle i).trans hchainK)

/-- Base-$2$ multi-letter conditional mutual information converse bound in terms of
`condMutualInfoRVReal`:
`(K : ℝ) * siRateDistortion pUS d D ≤ condMutualInfoRVReal ... P / Real.log 2`. -/
theorem condMutualInfoRVReal_ge_mul_siRateDistortion
    {Ω U S V : Type*} [MeasurableSpace Ω] [Fintype U] [Fintype S] [Fintype V]
    [MeasurableSpace U] [MeasurableSingletonClass U]
    [MeasurableSpace S] [MeasurableSingletonClass S]
    [MeasurableSpace V] [MeasurableSingletonClass V]
    {P : Measure Ω} [IsProbabilityMeasure P] {K : ℕ} (hK : 1 ≤ K)
    {pUS : PMF (U × S)} {U_rv : Fin K → Ω → U} {S_rv : Fin K → Ω → S}
    {V_rv : Ω → Fin K → V}
    (hU : ∀ i, Measurable (U_rv i)) (hS : ∀ i, Measurable (S_rv i)) (hV : Measurable V_rv)
    (hind : iIndepFun (fun i ω ↦ (U_rv i ω, S_rv i ω)) P)
    (hlaw : ∀ i, P.map (fun ω ↦ (U_rv i ω, S_rv i ω)) = pUS.toMeasure)
    {d : U → V → ℝ} {D : ℝ}
    (hdist : (∑ i : Fin K, ∫ ω, d (U_rv i ω) (V_rv ω i) ∂P) / (K : ℝ) ≤ D) :
    (K : ℝ) * siRateDistortion pUS d D ≤
      condMutualInfoRVReal (fun ω i ↦ U_rv i ω) V_rv (fun ω i ↦ S_rv i ω) P /
        Real.log 2 := by
  have hfeas : (siRdFeasibleChannels pUS d D).Nonempty :=
    siRdFeasibleChannels_avg_nonempty hK hU hS hV hlaw hdist
  have hlog2 := log_two_pos_sic
  rw [le_div_iff₀ hlog2]
  have hmul : (K : ℝ) * siRateDistortion pUS d D * Real.log 2 =
      (K : ℝ) * siRateDistortionNat pUS d D := by
    rw [siRateDistortionNat_eq_log_two_mul hfeas]; ring
  rw [hmul]
  exact condMutualInfoRVReal_ge_mul_siRateDistortionNat hK hU hS hV hind hlaw hdist

/-- Non-degenerate binary Hamming distortion comparison witness for `siRateDistortion`:
for correlated `p_corr` supported equally on `{(0,0), (1,1)}` vs. independent uniform `p_indep`
on `Bool × Bool`,
`siRateDistortion p_corr (hammingDistortion Bool) 0 = 0 < 1 = siRateDistortion p_indep ... 0`. -/
theorem exists_bool_siRateDistortion_witness :
    ∃ (p_corr p_indep : PMF (Bool × Bool)),
      siRateDistortion p_corr (hammingDistortion Bool) 0 = 0 ∧
        siRateDistortion p_indep (hammingDistortion Bool) 0 = 1 ∧
        siRateDistortion p_corr (hammingDistortion Bool) 0 <
          siRateDistortion p_indep (hammingDistortion Bool) 0 := by
  let p_corr : PMF (Bool × Bool) := (PMF.uniformFintype Bool).map (fun b ↦ (b, b))
  let p_indep : PMF (Bool × Bool) := PMF.uniformFintype (Bool × Bool)
  have h_corr : siRateDistortion p_corr (hammingDistortion Bool) 0 = 0 := by
    have hfeas : (siRdFeasibleChannels p_corr (hammingDistortion Bool) 0).Nonempty := by
      refine ⟨fun z ↦ PMF.pure z.2, ?_⟩
      rw [mem_siRdFeasibleChannels_iff, siExpectedDistortion_def]
      refine le_of_eq <| Finset.sum_eq_zero fun u _ ↦ Finset.sum_eq_zero fun s _ ↦
        Finset.sum_eq_zero fun v _ ↦ ?_
      by_cases hvs : v = s
      · subst hvs
        by_cases hus : u = v
        · subst hus; simp [hammingDistortion_self]
        · have hp0 : p_corr (u, v) = 0 := by
            simp only [p_corr, PMF.map_apply, tsum_fintype]
            refine Finset.sum_eq_zero fun b _ ↦ ?_
            split_ifs with h
            · exact False.elim (hus ((Prod.ext_iff.mp h).1.trans (Prod.ext_iff.mp h).2.symm))
            · rfl
          simp [hp0]
      · simp [PMF.pure_apply, hvs]
    rw [siRateDistortion_eq_zero_iff _ _ _ hfeas]
    refine ⟨id, le_of_eq <| Finset.sum_eq_zero fun u _ ↦ Finset.sum_eq_zero fun s _ ↦ ?_⟩
    by_cases hus : u = s
    · subst hus; simp [hammingDistortion_self]
    · have hp0 : p_corr (u, s) = 0 := by
        simp only [p_corr, PMF.map_apply, tsum_fintype]
        refine Finset.sum_eq_zero fun b _ ↦ ?_
        split_ifs with h
        · exact False.elim (hus ((Prod.ext_iff.mp h).1.trans (Prod.ext_iff.mp h).2.symm))
        · rfl
      simp [hp0]
  have h_indep : siRateDistortion p_indep (hammingDistortion Bool) 0 = 1 := by
    have hfeas : (siRdFeasibleChannels p_indep (hammingDistortion Bool) 0).Nonempty := by
      refine ⟨fun z ↦ PMF.pure z.1, ?_⟩
      rw [mem_siRdFeasibleChannels_iff, siExpectedDistortion_def]
      exact le_of_eq <| Finset.sum_eq_zero fun u _ ↦
        Finset.sum_eq_zero fun s _ ↦ Finset.sum_eq_zero fun v _ ↦ by
          by_cases h : v = u
          · subst h; simp [PMF.pure_apply, hammingDistortion_self]
          · simp [PMF.pure_apply, h]
    refine le_antisymm ?_ ?_
    · refine (siRateDistortion_le_condEntropy (W₀ := fun z ↦ PMF.pure z.1) (by
        rw [mem_siRdFeasibleChannels_iff, siExpectedDistortion_def]
        exact le_of_eq <| Finset.sum_eq_zero fun u _ ↦ Finset.sum_eq_zero fun s _ ↦
          Finset.sum_eq_zero fun v _ ↦ by
            by_cases h : v = u
            · subst h; simp [PMF.pure_apply, hammingDistortion_self]
            · simp [PMF.pure_apply, h])).trans ?_
      have hbound : ∑ s : Bool, (if hs : siMarginal p_indep s ≠ 0 then
          (siMarginal p_indep s).toReal *
            pmfShannonEntropyReal (siFiberSourcePMF p_indep s hs) else 0) ≤
          Real.log 2 := by
        calc ∑ s : Bool, (if hs : siMarginal p_indep s ≠ 0 then
              (siMarginal p_indep s).toReal *
                pmfShannonEntropyReal (siFiberSourcePMF p_indep s hs) else 0)
            ≤ ∑ s : Bool, (siMarginal p_indep s).toReal * Real.log (Fintype.card Bool) := by
              refine Finset.sum_le_sum fun s _ ↦ ?_
              split_ifs with hs
              · exact mul_le_mul_of_nonneg_left (pmfShannonEntropyReal_le_log_card _)
                  ENNReal.toReal_nonneg
              · have hs0 : (siMarginal p_indep s).toReal = 0 := by simp [not_not.mp hs]
                simp [hs0]
          _ = Real.log 2 := by
              rw [← Finset.sum_mul, (siMarginal p_indep).sum_toReal_eq_one, one_mul,
                Fintype.card_bool]
              norm_num
      exact (div_le_one log_two_pos_sic).mpr hbound
    · refine le_csInf (hfeas.image _) ?_
      rintro _ ⟨W, hW, rfl⟩
      have h0 : ∀ u s v : Bool, u ≠ v → (W (u, s) v).toReal = 0 := by
        intro u s v huv
        have hpos : 0 < (p_indep (u, s)).toReal := by
          simp [p_indep, PMF.uniformFintype_apply]
        have hnonneg : ∀ u' s' v' : Bool, 0 ≤ (p_indep (u', s')).toReal *
            (W (u', s') v').toReal * hammingDistortion Bool u' v' := fun _ _ _ ↦
          mul_nonneg (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
            (hammingDistortion_nonneg Bool _ _)
        have hsum0 : ∑ u' : Bool, ∑ s' : Bool, ∑ v' : Bool,
            (p_indep (u', s')).toReal * (W (u', s') v').toReal *
              hammingDistortion Bool u' v' = 0 :=
          le_antisymm hW (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
            Finset.sum_nonneg fun _ _ ↦ hnonneg _ _ _)
        have hterm0 : (p_indep (u, s)).toReal * (W (u, s) v).toReal *
            hammingDistortion Bool u v = 0 :=
          le_antisymm (calc (p_indep (u, s)).toReal * (W (u, s) v).toReal *
                hammingDistortion Bool u v
              ≤ ∑ v' : Bool, (p_indep (u, s)).toReal * (W (u, s) v').toReal *
                  hammingDistortion Bool u v' :=
                Finset.single_le_sum (fun v' _ ↦ hnonneg u s v') (Finset.mem_univ v)
            _ ≤ ∑ s' : Bool, ∑ v' : Bool, (p_indep (u, s')).toReal * (W (u, s') v').toReal *
                  hammingDistortion Bool u v' :=
                Finset.single_le_sum (fun s' _ ↦ Finset.sum_nonneg fun v' _ ↦
                  hnonneg u s' v') (Finset.mem_univ s)
            _ ≤ ∑ u' : Bool, ∑ s' : Bool, ∑ v' : Bool,
                  (p_indep (u', s')).toReal * (W (u', s') v').toReal *
                    hammingDistortion Bool u' v' :=
                Finset.single_le_sum (fun u' _ ↦ Finset.sum_nonneg fun s' _ ↦
                  Finset.sum_nonneg fun v' _ ↦ hnonneg u' s' v') (Finset.mem_univ u)
            _ = 0 := hsum0) (hnonneg u s v)
        rw [hammingDistortion_of_ne huv, mul_one, mul_eq_zero] at hterm0
        exact hterm0.resolve_left hpos.ne'
      have hW_eq : W = fun z ↦ PMF.pure z.1 := by
        ext ⟨u, s⟩ v
        by_cases huv : u = v
        · subst huv
          have hsum1 := (W (u, s)).sum_toReal_eq_one
          rw [Fintype.sum_bool] at hsum1
          have hnot : (W (u, s) (!u)).toReal = 0 := h0 u s (!u) (by cases u <;> decide)
          have hreal : (W (u, s) u).toReal = 1 := by
            cases u <;> simp at hsum1 hnot ⊢ <;> linarith
          have henn : W (u, s) u = 1 := (ENNReal.toReal_eq_one_iff _).mp hreal
          simp [PMF.pure_apply, henn]
        · have henn : W (u, s) v = 0 :=
            ((ENNReal.toReal_eq_zero_iff _).mp (h0 u s v huv)).resolve_right
              (PMF.apply_ne_top _ _)
          simp [PMF.pure_apply, Ne.symm huv, henn]
      rw [hW_eq, siChannelMutualInfo_def, siChannelMutualInfoNat_def]
      have hlog2 := log_two_pos_sic
      rw [le_div_iff₀ hlog2, one_mul]
      have hterm : ∀ s : Bool, (if hs : siMarginal p_indep s ≠ 0 then
          (siMarginal p_indep s).toReal *
            channelMutualInfoNat (siFiberSourcePMF p_indep s hs)
              (fun u ↦ PMF.pure u) else 0) = (1 / 2 : ℝ) * Real.log 2 := fun s ↦ by
        have hs : siMarginal p_indep s ≠ 0 := by
          intro h0s
          have htr : (siMarginal p_indep s).toReal = 0 := by simp [h0s]
          rw [toReal_siMarginal_apply_fintype, Fintype.sum_bool] at htr
          simp [p_indep, PMF.uniformFintype_apply] at htr
        rw [discrete_dite_eq_left_sic hs, channelMutualInfoNat_idChannel]
        have hm : (siMarginal p_indep s).toReal = 1 / 2 := by
          rw [toReal_siMarginal_apply_fintype, Fintype.sum_bool]
          simp [p_indep, PMF.uniformFintype_apply]; norm_num
        have hfib : ∀ u : Bool, (siFiberSourcePMF p_indep s hs u).toReal = 1 / 2 := fun u ↦ by
          have hmul := toReal_siMarginal_mul_siFiberSourcePMF p_indep s hs u
          rw [hm] at hmul
          have hp : (p_indep (u, s)).toReal = 1 / 4 := by
            simp [p_indep, PMF.uniformFintype_apply]
          linarith
        rw [hm, pmfShannonEntropyReal_def, Fintype.sum_bool, hfib false, hfib true]
        rw [Real.negMulLog, Real.log_div one_ne_zero (by norm_num), Real.log_one, zero_sub]
        ring
      simp_rw [hterm, Fintype.sum_bool]; ring_nf; exact le_rfl
  exact ⟨p_corr, p_indep, h_corr, h_indep, by linarith⟩

end InformationTheory

end
