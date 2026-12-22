module

public import PaperLib.InformationTheory.ChannelCapacity.Defs
public import PaperLib.InformationTheory.RateDistortion.SideInformationConverse

import PaperLib.InformationTheory.ChannelCapacity.Converse
import PaperLib.InformationTheory.Entropy.Conditional
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Joint Source-Channel Separation Converse with Two-Sided Side Information

Joint source-channel coding over discrete memoryless channels for memoryless discrete sources
with identical side information available at both encoder and decoder. This module defines
two-sided side-information $(K, N)$ joint source-channel codes (`SideInfoJSCCCode`), their
induced joint law (`siJsccJointLaw`), normalized expected block distortion
(`siJsccAvgDistortion`), achievable source-to-channel symbol ratios
(`IsAchievableSideInfoJSCCRatio`), the non-asymptotic conditional mutual information converse
chain, and the asymptotic separation converse `isAchievableSideInfoJSCCRatio_converse`.

## Main declarations

- `InformationTheory.SideInfoJSCCCode`, `InformationTheory.siJsccJointLaw`,
  `InformationTheory.siJsccAvgDistortion`, `InformationTheory.IsAchievableSideInfoJSCCRatio`.
- `InformationTheory.siJscc_condMutualInfo_le_output`,
  `InformationTheory.siJscc_output_condMutualInfo_le_channelCapacity`,
  `InformationTheory.siJscc_converse_nonasymptotic`,
  `InformationTheory.isAchievableSideInfoJSCCRatio_converse`.

## References

* Sravan Kumar Ankireddy, S. Ashwin Hebbar, Yihan Jiang, Hyeji Kim, Pramod Viswanath,
  *Compressed Error HARQ: Feedback Communication on Noise-Asymmetric Channels*, arXiv:2302.10170
  (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open scoped BigOperators ENNReal NNReal Topology
open Filter MeasureTheory ProbabilityTheory Set

namespace InformationTheory

private lemma log_two_pos_scs : 0 < Real.log 2 := Real.log_pos (by norm_num)

/-! ### Two-sided side-information joint source-channel codes -/

section Definitions

variable {U S X Y V : Type*}

/-- A `(K, N)` joint source-channel code with two-sided side information `S^K` available at both
the encoder `enc : U^K × S^K → X^N` and the decoder `dec : Y^N × S^K → V^K`. -/
structure SideInfoJSCCCode (U S X Y V : Type*) (K N : ℕ) where
  /-- Encoder mapping source and side-information blocks to channel input symbols. -/
  enc : (Fin K → U) × (Fin K → S) → (Fin N → X)
  /-- Decoder mapping channel output and side-information blocks to source reconstructions. -/
  dec : (Fin N → Y) × (Fin K → S) → (Fin K → V)

/-- Induced joint probability mass function on `(U^K, S^K, X^N, Y^N, V^K)` under i.i.d. source
pairs `(U_i, S_i) ~ p_{U,S}` and memoryless channel `Wch` used `N` times. -/
def siJsccJointLaw
    (pUS : PMF (U × S)) (Wch : DiscreteChannel X Y) {K N : ℕ}
    (code : SideInfoJSCCCode U S X Y V K N) :
    PMF ((Fin K → U) × (Fin K → S) × (Fin N → X) × (Fin N → Y) × (Fin K → V)) :=
  (PMF.pi (fun _ : Fin K ↦ pUS)).bind fun us ↦
    let uK : Fin K → U := fun i ↦ (us i).1
    let sK : Fin K → S := fun i ↦ (us i).2
    let xN : Fin N → X := code.enc (uK, sK)
    (PMF.pi (fun j : Fin N ↦ Wch (xN j))).map fun yN ↦
      (uK, sK, xN, yN, code.dec (yN, sK))

/-- Unfolding equation for `siJsccJointLaw`. -/
theorem siJsccJointLaw_def
    (pUS : PMF (U × S)) (Wch : DiscreteChannel X Y) {K N : ℕ}
    (code : SideInfoJSCCCode U S X Y V K N) :
    siJsccJointLaw pUS Wch code =
      (PMF.pi (fun _ : Fin K ↦ pUS)).bind fun us ↦
        let uK : Fin K → U := fun i ↦ (us i).1
        let sK : Fin K → S := fun i ↦ (us i).2
        let xN : Fin N → X := code.enc (uK, sK)
        (PMF.pi (fun j : Fin N ↦ Wch (xN j))).map fun yN ↦
          (uK, sK, xN, yN, code.dec (yN, sK)) := rfl

/-- Normalized expected block distortion
`𝔼[(1 / K) ∑_{i=0}^{K-1} d(U_i, V_i)]` of a `(K, N)` two-sided side-information JSCC code. -/
def siJsccAvgDistortion [Fintype U] [Fintype S] [Fintype X] [Fintype Y] [Fintype V]
    (pUS : PMF (U × S)) (Wch : DiscreteChannel X Y) (d : U → V → ℝ) {K N : ℕ}
    (code : SideInfoJSCCCode U S X Y V K N) : ℝ :=
  ∑ z, ((siJsccJointLaw pUS Wch code) z).toReal *
    ((∑ i : Fin K, d (z.1 i) (z.2.2.2.2 i)) / (K : ℝ))

/-- Unfolding equation for `siJsccAvgDistortion`. -/
theorem siJsccAvgDistortion_def [Fintype U] [Fintype S] [Fintype X] [Fintype Y] [Fintype V]
    (pUS : PMF (U × S)) (Wch : DiscreteChannel X Y) (d : U → V → ℝ) {K N : ℕ}
    (code : SideInfoJSCCCode U S X Y V K N) :
    siJsccAvgDistortion pUS Wch d code =
      ∑ z, ((siJsccJointLaw pUS Wch code) z).toReal *
        ((∑ i : Fin K, d (z.1 i) (z.2.2.2.2 i)) / (K : ℝ)) := rfl

/-- Operational achievability of a source-to-channel symbol ratio `ρ ≥ 0` at distortion level
`D ∈ ℝ` with two-sided side information: for every `ε > 0`, there exist `K, N ≥ 1` and a
`(K, N)` code achieving `K / N ≥ ρ - ε` and normalized expected distortion `≤ D + ε`. -/
def IsAchievableSideInfoJSCCRatio [Fintype U] [Fintype S] [Fintype X] [Fintype Y] [Fintype V]
    (pUS : PMF (U × S)) (Wch : DiscreteChannel X Y) (d : U → V → ℝ) (D ρ : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε →
    ∃ (K N : ℕ) (code : SideInfoJSCCCode U S X Y V K N),
      1 ≤ K ∧ 1 ≤ N ∧ ρ - ε ≤ (K : ℝ) / (N : ℝ) ∧
        siJsccAvgDistortion pUS Wch d code ≤ D + ε

/-- Unfolding characterization of `IsAchievableSideInfoJSCCRatio`. -/
@[simp]
theorem isAchievableSideInfoJSCCRatio_def
    [Fintype U] [Fintype S] [Fintype X] [Fintype Y] [Fintype V]
    (pUS : PMF (U × S)) (Wch : DiscreteChannel X Y) (d : U → V → ℝ) (D ρ : ℝ) :
    IsAchievableSideInfoJSCCRatio pUS Wch d D ρ ↔
      ∀ ε : ℝ, 0 < ε →
        ∃ (K N : ℕ) (code : SideInfoJSCCCode U S X Y V K N),
          1 ≤ K ∧ 1 ≤ N ∧ ρ - ε ≤ (K : ℝ) / (N : ℝ) ∧
            siJsccAvgDistortion pUS Wch d code ≤ D + ε := Iff.rfl

end Definitions

/-! ### Non-asymptotic conditional mutual information converse -/

section Converse

variable {U S X Y V : Type*} [Fintype U] [Fintype S] [Fintype X] [Fintype Y] [Fintype V]

omit [Fintype U] [Fintype S] [Fintype X] [Fintype Y] [Fintype V] in
/-- Explicit factorization of `siJsccJointLaw` at a 5-tuple `(uK, sK, xN, yN, vK)`. -/
theorem siJsccJointLaw_apply [Finite Y] [DecidableEq X] [DecidableEq V]
    (pUS : PMF (U × S)) (Wch : DiscreteChannel X Y) {K N : ℕ}
    (code : SideInfoJSCCCode U S X Y V K N)
    (uK : Fin K → U) (sK : Fin K → S) (xN : Fin N → X) (yN : Fin N → Y) (vK : Fin K → V) :
    siJsccJointLaw pUS Wch code (uK, sK, xN, yN, vK) =
      (∏ i : Fin K, pUS (uK i, sK i)) *
        (if xN = code.enc (uK, sK) then 1 else 0) *
        (∏ j : Fin N, Wch (xN j) (yN j)) *
        (if vK = code.dec (yN, sK) then 1 else 0) := by
  classical
  have _ : Fintype Y := Fintype.ofFinite Y
  rw [siJsccJointLaw, PMF.bind_apply, tsum_eq_single (fun i : Fin K ↦ (uK i, sK i))]
  · rw [PMF.pi_apply, PMF.map_apply, tsum_eq_single yN]
    · simp only [PMF.pi_apply, Prod.mk.injEq]
      by_cases hx : xN = code.enc (uK, sK)
      · subst hx
        by_cases hv : vK = code.dec (yN, sK)
        · subst hv; simp
        · simp [hv]
      · simp [hx]
    · intro yN' hyN'
      simp only [Prod.mk.injEq]
      split_ifs with h
      · exact False.elim (hyN' h.2.2.2.1.symm)
      · rfl
  · intro us hus
    have hneq : (fun i : Fin K ↦ (us i).1) ≠ uK ∨ (fun i : Fin K ↦ (us i).2) ≠ sK := by
      by_contra h
      push Not at h
      apply hus
      ext i
      · exact congrFun h.1 i
      · exact congrFun h.2 i
    suffices h0 :
        ((PMF.pi fun j : Fin N ↦
          Wch (code.enc (fun i ↦ (us i).1, fun i ↦ (us i).2) j)).map
        fun yN ↦ (fun i ↦ (us i).1, fun i ↦ (us i).2,
          code.enc (fun i ↦ (us i).1, fun i ↦ (us i).2), yN,
          code.dec (yN, fun i ↦ (us i).2))) (uK, sK, xN, yN, vK) = 0 by
      rw [h0, mul_zero]
    rw [PMF.map_apply, tsum_fintype]
    refine Finset.sum_eq_zero fun yN' _ ↦ ?_
    split_ifs with h
    · simp only [Prod.mk.injEq] at h
      rcases hneq with hu | hs
      · exact False.elim (hu h.1.symm)
      · exact False.elim (hs h.2.1.symm)
    · rfl

omit [Fintype U] [Fintype S] [Fintype X] [Fintype Y] [Fintype V] in
/-- Marginal distribution of `(U^K, S^K)` under `siJsccJointLaw` equals the i.i.d. product
`PMF.pi (fun _ : Fin K ↦ pUS)`. -/
theorem siJsccJointLaw_map_source (pUS : PMF (U × S)) (Wch : DiscreteChannel X Y) {K N : ℕ}
    (code : SideInfoJSCCCode U S X Y V K N) :
    (siJsccJointLaw pUS Wch code).map (fun z ↦ fun i : Fin K ↦ (z.1 i, z.2.1 i)) =
      PMF.pi (fun _ : Fin K ↦ pUS) := by
  rw [siJsccJointLaw, PMF.map_bind]
  have hcomp : (fun us : Fin K → U × S ↦
      ((PMF.pi fun j : Fin N ↦ Wch (code.enc (fun i ↦ (us i).1, fun i ↦ (us i).2) j)).map
        fun yN ↦ (fun i ↦ (us i).1, fun i ↦ (us i).2,
          code.enc (fun i ↦ (us i).1, fun i ↦ (us i).2), yN,
          code.dec (yN, fun i ↦ (us i).2))).map
        (fun z ↦ fun i : Fin K ↦ (z.1 i, z.2.1 i))) = fun us ↦ PMF.pure us := by
    ext us us'
    rw [PMF.map_comp]
    have hfun : ((fun z : (Fin K → U) × (Fin K → S) × (Fin N → X) × (Fin N → Y) ×
        (Fin K → V) ↦ fun i : Fin K ↦ (z.1 i, z.2.1 i)) ∘
        fun yN : Fin N → Y ↦ (fun i ↦ (us i).1, fun i ↦ (us i).2,
          code.enc (fun i ↦ (us i).1, fun i ↦ (us i).2), yN,
          code.dec (yN, fun i ↦ (us i).2))) = Function.const (Fin N → Y) us := by
      funext yN i; rfl
    rw [hfun, PMF.map_const]
  rw [hcomp, PMF.bind_pure]

omit [Fintype U] [Fintype S] [Fintype X] [Fintype Y] [Fintype V] in
private lemma siJsccJointLaw_map_xy [Finite U] [Finite S] [Finite X] [Finite Y] [Finite V]
    (pUS : PMF (U × S)) (Wch : DiscreteChannel X Y) {K N : ℕ}
    (code : SideInfoJSCCCode U S X Y V K N) :
    (siJsccJointLaw pUS Wch code).map (fun z ↦ (z.2.2.1, z.2.2.2.1)) =
      channelJointPMF ((siJsccJointLaw pUS Wch code).map fun z ↦ z.2.2.1) (dmcExtend N Wch) := by
  classical
  have _ : Fintype U := Fintype.ofFinite U
  have _ : Fintype S := Fintype.ofFinite S
  have _ : Fintype X := Fintype.ofFinite X
  have _ : Fintype Y := Fintype.ofFinite Y
  have _ : Fintype V := Fintype.ofFinite V
  ext ⟨xN, yN⟩
  rw [PMF.map_apply, tsum_fintype, channelJointPMF_apply, PMF.map_apply, tsum_fintype,
    Finset.sum_mul, dmcExtend_apply]
  simp only [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun uK _ ↦ Finset.sum_congr rfl fun sK _ ↦ ?_
  rw [Finset.sum_eq_single xN
    (fun xN' _ hxN' ↦ Finset.sum_eq_zero fun yN' _ ↦
      Finset.sum_eq_zero fun vK _ ↦ by simp [hxN'.symm])
    (fun hxN ↦ False.elim (hxN (Finset.mem_univ _)))]
  rw [Finset.sum_eq_single yN
    (fun yN' _ hyN' ↦ Finset.sum_eq_zero fun vK _ ↦ by simp [hyN'.symm])
    (fun hyN ↦ False.elim (hyN (Finset.mem_univ _)))]
  rw [Finset.sum_eq_single (code.dec (yN, sK))
    (fun vK _ hvK ↦ by simp [siJsccJointLaw_apply, hvK])
    (fun hvK ↦ False.elim (hvK (Finset.mem_univ _)))]
  rw [Finset.sum_eq_single (code.enc (uK, sK))
    (fun xN' _ hxN' ↦ Finset.sum_eq_zero fun yN' _ ↦
      Finset.sum_eq_zero fun vK _ ↦ by simp [siJsccJointLaw_apply, hxN'])
    (fun hxN ↦ False.elim (hxN (Finset.mem_univ _)))]
  by_cases hx : code.enc (uK, sK) = xN
  · subst hx
    have hy_sum : ∀ yN' : Fin N → Y,
        (∑ vK : Fin K → V,
          if code.enc (uK, sK) = code.enc (uK, sK) then
            siJsccJointLaw pUS Wch code (uK, sK, code.enc (uK, sK), yN', vK)
          else 0) =
        (∏ i : Fin K, pUS (uK i, sK i)) *
          ∏ j : Fin N, Wch (code.enc (uK, sK) j) (yN' j) := fun yN' ↦ by
      rw [Finset.sum_eq_single (code.dec (yN', sK))
        (fun vK _ hvK ↦ by simp [siJsccJointLaw_apply, hvK])
        (fun hvK ↦ False.elim (hvK (Finset.mem_univ _)))]
      simp only [siJsccJointLaw_apply, ↓reduceIte, mul_one]
    simp only [↓reduceIte] at hy_sum ⊢
    have hpull :
        (∑ x : Fin N → Y, ∑ x_1 : Fin K → V,
          siJsccJointLaw pUS Wch code (uK, sK, code.enc (uK, sK), x, x_1) *
            (PMF.pi fun i ↦ Wch (code.enc (uK, sK) i)) yN) =
        ∑ yN' : Fin N → Y,
          (∑ vK : Fin K → V,
            siJsccJointLaw pUS Wch code (uK, sK, code.enc (uK, sK), yN', vK)) *
          (PMF.pi fun i ↦ Wch (code.enc (uK, sK) i)) yN :=
      Finset.sum_congr rfl fun yN' _ ↦ (Finset.sum_mul _ _ _).symm
    rw [hpull, Finset.sum_congr rfl fun yN' _ ↦ congrArg (· * _) (hy_sum yN'),
      ← Finset.sum_mul, ← Finset.mul_sum]
    have h1 : (∑ yN' : Fin N → Y, ∏ j : Fin N, Wch (code.enc (uK, sK) j) (yN' j)) = 1 := by
      have ht := (PMF.pi fun j : Fin N ↦ Wch (code.enc (uK, sK) j)).tsum_coe
      rw [tsum_fintype] at ht
      simpa [PMF.pi_apply] using ht
    rw [h1]
    simp [siJsccJointLaw_apply]
  · simp [siJsccJointLaw_apply, Ne.symm hx]

/-- Coordinate projection of an i.i.d. product `PMF.pi (fun _ ↦ p)` equals `p`. -/
theorem map_eval_pi_const {ι : Type*} [Fintype ι] {α : Type*} (p : PMF α) (i : ι) :
    (PMF.pi (fun _ : ι ↦ p)).map (fun y ↦ y i) = p := by
  classical
  ext a
  rw [PMF.map_apply]
  let eqv : (α × ∀ j : {j // j ≠ i}, α) ≃ (ι → α) := (Equiv.piSplitAt i (fun _ ↦ α)).symm
  rw [← eqv.tsum_eq, _root_.tsum_prod']
  have hprod : ∀ (b : α) (g : ∀ j : {j // j ≠ i}, α),
      (∏ j : ι, p (eqv (b, g) j)) = p b * ∏ j : {j // j ≠ i}, p (g j) := fun b g ↦ by
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
    have hi : eqv (b, g) i = b := by simp [eqv]
    rw [hi]; congr 1
    rw [← Finset.prod_coe_sort (Finset.univ.erase i)]
    let esub : ↥(Finset.univ.erase i) ≃ {j : ι // j ≠ i} :=
      { toFun := fun j ↦ ⟨j.val, (Finset.mem_erase.mp j.property).1⟩
        invFun := fun j ↦ ⟨j.val, Finset.mem_erase.mpr ⟨j.property, Finset.mem_univ _⟩⟩
        left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
    rw [← esub.symm.prod_comp]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    have hj : eqv (b, g) j.val = g j := by simp [eqv, j.property]
    simpa [esub] using congrArg p hj
  have hrow : ∀ b : α,
      (∑' g : ∀ j : {j // j ≠ i}, α,
        if a = eqv (b, g) i then ∏ j : ι, p (eqv (b, g) j) else 0) =
        if a = b then p b else 0 := fun b ↦ by
    have hi : ∀ g, eqv (b, g) i = b := fun g ↦ by simp [eqv]
    simp_rw [hi, hprod b]
    by_cases hab : a = b
    · have h1 : (∑' g : ∀ j : {j // j ≠ i}, α, ∏ j : {j // j ≠ i}, p (g j)) = 1 := by
        simpa [PMF.pi_apply] using (PMF.pi (fun _ : {j // j ≠ i} ↦ p)).tsum_coe
      simp [hab, ENNReal.tsum_mul_left, h1]
    · simp [hab]
  simp [hrow]

private lemma condMutualInfoRVReal_congr_right_ae {Ω α β γ : Type*} [MeasurableSpace Ω]
    [Fintype α] [Fintype β] [Fintype γ]
    [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]
    {X : Ω → α} {Y₁ Y₂ : Ω → β} {Z : Ω → γ} {P : Measure Ω}
    (hY : Y₁ =ᵐ[P] Y₂) :
    condMutualInfoRVReal X Y₁ Z P = condMutualInfoRVReal X Y₂ Z P := by
  simp only [condMutualInfoRVReal_def, condEntropyRVReal_def]
  have h1 : P.map (fun ω ↦ (Y₁ ω, Z ω)) = P.map (fun ω ↦ (Y₂ ω, Z ω)) :=
    Measure.map_congr (hY.mono fun ω h ↦ by simp [h])
  have h2 : P.map (fun ω ↦ ((X ω, Y₁ ω), Z ω)) = P.map (fun ω ↦ ((X ω, Y₂ ω), Z ω)) :=
    Measure.map_congr (hY.mono fun ω h ↦ by simp [h])
  rw [h1, h2]

private lemma condMutualInfoRVReal_le_comp_middle {Ω α β γ δ : Type*} [MeasurableSpace Ω]
    [Fintype α] [Fintype β] [Fintype γ] [Fintype δ]
    [MeasurableSpace α] [MeasurableSingletonClass α]
    [MeasurableSpace β] [MeasurableSingletonClass β]
    [MeasurableSpace γ] [MeasurableSingletonClass γ]
    [MeasurableSpace δ] [MeasurableSingletonClass δ]
    {X : Ω → α} {Y : Ω → β} {Z : Ω → γ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hX : AEMeasurable X P) (hY : AEMeasurable Y P) (hZ : AEMeasurable Z P)
    {f : β × γ → δ} (hf : Measurable f) :
    condMutualInfoRVReal X (fun ω ↦ f (Y ω, Z ω)) Z P ≤ condMutualInfoRVReal X Y Z P := by
  have hfYZ : AEMeasurable (fun ω ↦ f (Y ω, Z ω)) P := hf.comp_aemeasurable (hY.prodMk hZ)
  rw [condMutualInfoRVReal_eq_cond_sub hX hfYZ hZ, condMutualInfoRVReal_eq_cond_sub hX hY hZ]
  let φ : β × γ → δ × γ := fun p ↦ (f p, p.2)
  have hcomp : (fun ω ↦ (f (Y ω, Z ω), Z ω)) = φ ∘ (fun ω ↦ (Y ω, Z ω)) := rfl
  have hd : condEntropyRVReal X (fun ω ↦ (Y ω, Z ω)) P ≤
      condEntropyRVReal X (fun ω ↦ (f (Y ω, Z ω), Z ω)) P := by
    rw [hcomp]
    exact condEntropyRVReal_le_comp_right hX (hY.prodMk hZ) Measurable.of_discrete
  linarith

private lemma condMutualInfoRVReal_le_mutualInfo_of_markov {Ω α β γ δ : Type*} [MeasurableSpace Ω]
    [Fintype α] [Fintype β] [Fintype γ] [Fintype δ]
    [MeasurableSpace α] [MeasurableSingletonClass α]
    [MeasurableSpace β] [MeasurableSingletonClass β]
    [MeasurableSpace γ] [MeasurableSingletonClass γ]
    [MeasurableSpace δ] [MeasurableSingletonClass δ]
    {U' : Ω → α} {S' : Ω → β} {X' : Ω → γ} {Y' : Ω → δ} {P : Measure Ω}
    [IsProbabilityMeasure P]
    (hU : AEMeasurable U' P) (hS : AEMeasurable S' P)
    (hX : AEMeasurable X' P) (hY : AEMeasurable Y' P)
    (hmk : condMutualInfoRVReal (fun ω ↦ (U' ω, S' ω)) Y' X' P = 0)
    (hdet : condEntropyRVReal Y' (fun ω ↦ ((U' ω, S' ω), X' ω)) P =
      condEntropyRVReal Y' (fun ω ↦ (U' ω, S' ω)) P) :
    condMutualInfoRVReal U' Y' S' P ≤ shannonEntropyRVReal Y' P - condEntropyRVReal Y' X' P := by
  have hcmi : condMutualInfoRVReal U' Y' S' P =
      condEntropyRVReal Y' S' P - condEntropyRVReal Y' (fun ω ↦ (U' ω, S' ω)) P := by
    rw [condMutualInfoRVReal_comm hU hY hS, condMutualInfoRVReal_eq_cond_sub hY hU hS]
  have hH1 : condEntropyRVReal Y' S' P ≤ shannonEntropyRVReal Y' P :=
    condEntropyRVReal_le_shannonEntropyRVReal hY hS
  have hmk' :
      condEntropyRVReal Y' X' P - condEntropyRVReal Y' (fun ω ↦ ((U' ω, S' ω), X' ω)) P = 0 := by
    rw [← condMutualInfoRVReal_eq_cond_sub hY (hU.prodMk hS) hX,
      condMutualInfoRVReal_comm hY (hU.prodMk hS) hX, hmk]
  linarith

omit [Fintype X] in
/-- **Decoder data processing inequality**: since `V^K = dec(Y^N, S^K)`, conditioning on `S^K`
yields `I(U^K; V^K | S^K) ≤ I(U^K; Y^N | S^K)`. -/
theorem siJscc_condMutualInfo_le_output [Finite X]
    [MeasurableSpace U] [MeasurableSingletonClass U]
    [MeasurableSpace S] [MeasurableSingletonClass S]
    [MeasurableSpace X] [MeasurableSingletonClass X]
    [MeasurableSpace Y] [MeasurableSingletonClass Y]
    [MeasurableSpace V] [MeasurableSingletonClass V]
    (pUS : PMF (U × S)) (Wch : DiscreteChannel X Y) {K N : ℕ}
    (code : SideInfoJSCCCode U S X Y V K N) :
    condMutualInfoRVReal (fun z ↦ z.1) (fun z ↦ z.2.2.2.2) (fun z ↦ z.2.1)
        (siJsccJointLaw pUS Wch code).toMeasure ≤
      condMutualInfoRVReal (fun z ↦ z.1) (fun z ↦ z.2.2.2.1) (fun z ↦ z.2.1)
        (siJsccJointLaw pUS Wch code).toMeasure := by
  classical
  have _ : Fintype X := Fintype.ofFinite X
  have hP : IsProbabilityMeasure (siJsccJointLaw pUS Wch code).toMeasure :=
    PMF.toMeasure.isProbabilityMeasure _
  have hV_ae : (fun z : (Fin K → U) × (Fin K → S) × (Fin N → X) × (Fin N → Y) ×
      (Fin K → V) ↦ z.2.2.2.2) =ᵐ[(siJsccJointLaw pUS Wch code).toMeasure]
      fun z ↦ code.dec (z.2.2.2.1, z.2.1) := by
    rw [Filter.EventuallyEq, ae_iff, PMF.toMeasure_apply_fintype]
    have h0 : ∑ z ∈ Finset.univ.filter (fun z : (Fin K → U) × (Fin K → S) × (Fin N → X) ×
        (Fin N → Y) × (Fin K → V) ↦ z.2.2.2.2 ≠ code.dec (z.2.2.2.1, z.2.1)),
        siJsccJointLaw pUS Wch code z = 0 := by
      refine Finset.sum_eq_zero fun z hz ↦ ?_
      have hne : z.2.2.2.2 ≠ code.dec (z.2.2.2.1, z.2.1) := (Finset.mem_filter.mp hz).2
      rcases z with ⟨uK, sK, xN, yN, vK⟩
      simp [siJsccJointLaw_apply, hne]
    simpa [ENNReal.coe_eq_zero] using h0
  rw [condMutualInfoRVReal_congr_right_ae hV_ae]
  exact condMutualInfoRVReal_le_comp_middle
    Measurable.of_discrete.aemeasurable Measurable.of_discrete.aemeasurable
    Measurable.of_discrete.aemeasurable (Measurable.of_discrete : Measurable code.dec)

omit [Fintype V] in
/-- **Channel capacity upper bound**: for any `(K, N)` two-sided side-information JSCC code,
`I(U^K; Y^N | S^K) / log 2 ≤ N * infoCapacity Wch`. -/
theorem siJscc_output_condMutualInfo_le_channelCapacity [Finite V]
    [MeasurableSpace U] [MeasurableSingletonClass U]
    [MeasurableSpace S] [MeasurableSingletonClass S]
    [MeasurableSpace X] [MeasurableSingletonClass X]
    [MeasurableSpace Y] [MeasurableSingletonClass Y]
    [MeasurableSpace V] [MeasurableSingletonClass V]
    (pUS : PMF (U × S)) (Wch : DiscreteChannel X Y) {K N : ℕ}
    (code : SideInfoJSCCCode U S X Y V K N) :
    condMutualInfoRVReal (fun z ↦ z.1) (fun z ↦ z.2.2.2.1) (fun z ↦ z.2.1)
        (siJsccJointLaw pUS Wch code).toMeasure / Real.log 2 ≤
      (N : ℝ) * infoCapacity Wch := by
  classical
  have _ : Fintype V := Fintype.ofFinite V
  have hP : IsProbabilityMeasure (siJsccJointLaw pUS Wch code).toMeasure :=
    PMF.toMeasure.isProbabilityMeasure _
  have hX_ae : (fun z : (Fin K → U) × (Fin K → S) × (Fin N → X) × (Fin N → Y) ×
      (Fin K → V) ↦ z.2.2.1) =ᵐ[(siJsccJointLaw pUS Wch code).toMeasure]
      fun z ↦ code.enc (z.1, z.2.1) := by
    rw [Filter.EventuallyEq, ae_iff, PMF.toMeasure_apply_fintype]
    have h0 : ∑ z ∈ Finset.univ.filter (fun z : (Fin K → U) × (Fin K → S) × (Fin N → X) ×
        (Fin N → Y) × (Fin K → V) ↦ z.2.2.1 ≠ code.enc (z.1, z.2.1)),
        siJsccJointLaw pUS Wch code z = 0 := by
      refine Finset.sum_eq_zero fun z hz ↦ ?_
      have hne : z.2.2.1 ≠ code.enc (z.1, z.2.1) := (Finset.mem_filter.mp hz).2
      rcases z with ⟨uK, sK, xN, yN, vK⟩
      simp [siJsccJointLaw_apply, hne]
    simpa [ENNReal.coe_eq_zero] using h0
  have hdet : condEntropyRVReal (fun z ↦ z.2.2.2.1) (fun z ↦ ((z.1, z.2.1), z.2.2.1))
        (siJsccJointLaw pUS Wch code).toMeasure =
      condEntropyRVReal (fun z ↦ z.2.2.2.1) (fun z ↦ (z.1, z.2.1))
        (siJsccJointLaw pUS Wch code).toMeasure := by
    let P := (siJsccJointLaw pUS Wch code).toMeasure
    change condEntropyRVReal (fun z ↦ z.2.2.2.1) (fun z ↦ ((z.1, z.2.1), z.2.2.1)) P =
      condEntropyRVReal (fun z ↦ z.2.2.2.1) (fun z ↦ (z.1, z.2.1)) P
    rw [condEntropyRVReal_def, condEntropyReal_def, condEntropyRVReal_def, condEntropyReal_def]
    simp only [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun uK _ ↦ Finset.sum_congr rfl fun sK _ ↦ ?_
    rw [Finset.sum_eq_single (code.enc (uK, sK))]
    · refine Finset.sum_congr rfl fun yN _ ↦ ?_
      have hjoint :
          (P.map fun z ↦ (z.2.2.2.1, ((z.1, z.2.1), z.2.2.1))).real
            {(yN, ((uK, sK), code.enc (uK, sK)))} =
          (P.map fun z ↦ (z.2.2.2.1, (z.1, z.2.1))).real {(yN, (uK, sK))} := by
        rw [Measure.real, Measure.real,
          Measure.map_apply Measurable.of_discrete MeasurableSet.of_discrete,
          Measure.map_apply Measurable.of_discrete MeasurableSet.of_discrete]
        congr 1
        refine measure_congr (hX_ae.mono fun z hz ↦ ?_)
        simp only [Set.mem_preimage, Set.mem_singleton_iff, Prod.mk.injEq]
        exact ⟨fun h ↦ ⟨h.1, h.2.1⟩,
          fun h ↦ ⟨h.1, h.2, by rw [← h.2.1, ← h.2.2]; exact hz⟩⟩
      have hsnd :
          (P.map fun z ↦ (z.2.2.2.1, ((z.1, z.2.1), z.2.2.1))).snd.real
            {((uK, sK), code.enc (uK, sK))} =
          (P.map fun z ↦ (z.2.2.2.1, (z.1, z.2.1))).snd.real {(uK, sK)} := by
        rw [Measure.snd, Measure.snd, Measure.real, Measure.real,
          Measure.map_map Measurable.of_discrete Measurable.of_discrete,
          Measure.map_map Measurable.of_discrete Measurable.of_discrete,
          Measure.map_apply Measurable.of_discrete MeasurableSet.of_discrete,
          Measure.map_apply Measurable.of_discrete MeasurableSet.of_discrete]
        congr 1
        refine measure_congr (hX_ae.mono fun z hz ↦ ?_)
        simp only [Function.comp_apply, Set.mem_preimage, Set.mem_singleton_iff, Prod.mk.injEq]
        exact ⟨fun h ↦ h.1,
          fun h ↦ ⟨h, by rw [← h.1, ← h.2]; exact hz⟩⟩
      rw [hjoint, hsnd]
    · intro xN _ hxN
      refine Finset.sum_eq_zero fun yN _ ↦ ?_
      have hzero :
          (P.map fun z ↦ (z.2.2.2.1, ((z.1, z.2.1), z.2.2.1))).real
            {(yN, ((uK, sK), xN))} = 0 := by
        rw [Measure.real, Measure.map_apply Measurable.of_discrete MeasurableSet.of_discrete]
        have hae0 : ∀ᵐ z ∂P, z ∉ (fun z ↦ (z.2.2.2.1, ((z.1, z.2.1), z.2.2.1))) ⁻¹'
            {(yN, ((uK, sK), xN))} := by
          refine hX_ae.mono fun z hz hmem ↦ ?_
          simp only [Set.mem_preimage, Set.mem_singleton_iff, Prod.mk.injEq] at hmem
          rcases hmem with ⟨_, ⟨hu, hs⟩, hx⟩
          dsimp only at hz
          rw [hu, hs] at hz
          exact hxN (hx.symm.trans hz)
        have hnull : P ((fun z ↦ (z.2.2.2.1, ((z.1, z.2.1), z.2.2.1))) ⁻¹'
            {(yN, ((uK, sK), xN))}) = 0 := by
          convert ae_iff.mp hae0 using 2
          ext a
          exact not_not.symm
        rw [hnull, ENNReal.toReal_zero]
      rw [hzero, zero_mul]
    · intro hx; exact False.elim (hx (Finset.mem_univ _))
  have hmk : condMutualInfoRVReal (fun z ↦ (z.1, z.2.1)) (fun z ↦ z.2.2.2.1) (fun z ↦ z.2.2.1)
      (siJsccJointLaw pUS Wch code).toMeasure = 0 := by
    rw [condMutualInfoRVReal_eq_zero_iff Measurable.of_discrete.aemeasurable
      Measurable.of_discrete.aemeasurable Measurable.of_discrete.aemeasurable]
    intro ⟨uK, sK⟩ yN xN
    simp only [Measure.real, PMF.toMeasure_apply_fintype, Set.indicator_apply, Set.mem_inter_iff,
      Set.mem_preimage, Set.mem_singleton_iff]
    by_cases hx : xN = code.enc (uK, sK)
    · subst hx
      have h1 : (∑ z : (Fin K → U) × (Fin K → S) × (Fin N → X) × (Fin N → Y) × (Fin K → V),
          if (z.1, z.2.1) = (uK, sK) ∧ z.2.2.2.1 = yN ∧ z.2.2.1 = code.enc (uK, sK) then
            siJsccJointLaw pUS Wch code z else 0) =
          (∏ i : Fin K, pUS (uK i, sK i)) * (∏ j : Fin N, Wch (code.enc (uK, sK) j) (yN j)) := by
        simp only [Fintype.sum_prod_type]
        rw [Finset.sum_eq_single uK
          (fun u' _ hu' ↦ Finset.sum_eq_zero fun s' _ ↦ Finset.sum_eq_zero fun x' _ ↦
            Finset.sum_eq_zero fun y' _ ↦ Finset.sum_eq_zero fun v' _ ↦ by simp [hu'])
          (fun h ↦ False.elim (h (Finset.mem_univ _)))]
        rw [Finset.sum_eq_single sK
          (fun s' _ hs' ↦ Finset.sum_eq_zero fun x' _ ↦ Finset.sum_eq_zero fun y' _ ↦
            Finset.sum_eq_zero fun v' _ ↦ by simp [hs'])
          (fun h ↦ False.elim (h (Finset.mem_univ _)))]
        rw [Finset.sum_eq_single (code.enc (uK, sK))
          (fun x' _ hx' ↦ Finset.sum_eq_zero fun y' _ ↦
            Finset.sum_eq_zero fun v' _ ↦ by simp [hx'])
          (fun h ↦ False.elim (h (Finset.mem_univ _)))]
        rw [Finset.sum_eq_single yN
          (fun y' _ hy' ↦ Finset.sum_eq_zero fun v' _ ↦ by simp [hy'])
          (fun h ↦ False.elim (h (Finset.mem_univ _)))]
        rw [Finset.sum_eq_single (code.dec (yN, sK))
          (fun v' _ hv' ↦ by simp [siJsccJointLaw_apply, hv'])
          (fun h ↦ False.elim (h (Finset.mem_univ _)))]
        simp [siJsccJointLaw_apply]
      have h2 : (∑ z : (Fin K → U) × (Fin K → S) × (Fin N → X) × (Fin N → Y) × (Fin K → V),
          if (z.1, z.2.1) = (uK, sK) ∧ z.2.2.1 = code.enc (uK, sK) then
            siJsccJointLaw pUS Wch code z else 0) =
          ∏ i : Fin K, pUS (uK i, sK i) := by
        simp only [Fintype.sum_prod_type]
        rw [Finset.sum_eq_single uK
          (fun u' _ hu' ↦ Finset.sum_eq_zero fun s' _ ↦ Finset.sum_eq_zero fun x' _ ↦
            Finset.sum_eq_zero fun y' _ ↦ Finset.sum_eq_zero fun v' _ ↦ by simp [hu'])
          (fun h ↦ False.elim (h (Finset.mem_univ _)))]
        rw [Finset.sum_eq_single sK
          (fun s' _ hs' ↦ Finset.sum_eq_zero fun x' _ ↦ Finset.sum_eq_zero fun y' _ ↦
            Finset.sum_eq_zero fun v' _ ↦ by simp [hs'])
          (fun h ↦ False.elim (h (Finset.mem_univ _)))]
        rw [Finset.sum_eq_single (code.enc (uK, sK))
          (fun x' _ hx' ↦ Finset.sum_eq_zero fun y' _ ↦
            Finset.sum_eq_zero fun v' _ ↦ by simp [hx'])
          (fun h ↦ False.elim (h (Finset.mem_univ _)))]
        simp only [↓reduceIte, and_self]
        have hy_sum : ∀ y' : Fin N → Y,
            (∑ v' : Fin K → V, siJsccJointLaw pUS Wch code (uK, sK, code.enc (uK, sK), y', v')) =
              (∏ i : Fin K, pUS (uK i, sK i)) *
                ∏ j : Fin N, Wch (code.enc (uK, sK) j) (y' j) := fun y' ↦ by
          rw [Finset.sum_eq_single (code.dec (y', sK))
            (fun v' _ hv' ↦ by simp [siJsccJointLaw_apply, hv'])
            (fun h ↦ False.elim (h (Finset.mem_univ _)))]
          simp [siJsccJointLaw_apply]
        simp_rw [hy_sum, ← Finset.mul_sum]
        have ht := (PMF.pi fun j : Fin N ↦ Wch (code.enc (uK, sK) j)).tsum_coe
        rw [tsum_fintype] at ht
        simp only [PMF.pi_apply] at ht
        rw [ht, mul_one]
      have h3 : (∑ z : (Fin K → U) × (Fin K → S) × (Fin N → X) × (Fin N → Y) × (Fin K → V),
          if z.2.2.2.1 = yN ∧ z.2.2.1 = code.enc (uK, sK) then
            siJsccJointLaw pUS Wch code z else 0) =
          (∑ z : (Fin K → U) × (Fin K → S) × (Fin N → X) × (Fin N → Y) × (Fin K → V),
            if z.2.2.1 = code.enc (uK, sK) then siJsccJointLaw pUS Wch code z else 0) *
            ∏ j : Fin N, Wch (code.enc (uK, sK) j) (yN j) := by
        simp only [Fintype.sum_prod_type]
        simp_rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun u' _ ↦ Finset.sum_congr rfl fun s' _ ↦ ?_
        rw [Finset.sum_eq_single (code.enc (uK, sK))
          (fun x' _ hx' ↦ by
            have hl : (∑ y' : Fin N → Y, ∑ v' : Fin K → V,
                if y' = yN ∧ x' = code.enc (uK, sK) then
                  siJsccJointLaw pUS Wch code (u', s', x', y', v')
                else 0) = 0 :=
              Finset.sum_eq_zero fun y' _ ↦ Finset.sum_eq_zero fun v' _ ↦ by simp [hx']
            have hr : (∑ y' : Fin N → Y, ∑ v' : Fin K → V,
                if x' = code.enc (uK, sK) then
                  siJsccJointLaw pUS Wch code (u', s', x', y', v')
                else 0) = 0 :=
              Finset.sum_eq_zero fun y' _ ↦ Finset.sum_eq_zero fun v' _ ↦ by simp [hx']
            simp [hl])
          (fun h ↦ False.elim (h (Finset.mem_univ _)))]
        rw [Finset.sum_eq_single (code.enc (uK, sK))
          (fun x' _ hx' ↦ Finset.sum_eq_zero fun y' _ ↦ Finset.sum_eq_zero fun v' _ ↦ by simp [hx'])
          (fun h ↦ False.elim (h (Finset.mem_univ _)))]
        simp only [↓reduceIte, and_true]
        rw [Finset.sum_eq_single yN
          (fun y' _ hy' ↦ Finset.sum_eq_zero fun v' _ ↦ by simp [hy'])
          (fun h ↦ False.elim (h (Finset.mem_univ _)))]
        rw [Finset.sum_eq_single (code.dec (yN, s'))
          (fun v' _ hv' ↦ by simp [siJsccJointLaw_apply, hv'])
          (fun h ↦ False.elim (h (Finset.mem_univ _)))]
        by_cases he : code.enc (uK, sK) = code.enc (u', s')
        · have hy_sum : ∀ y' : Fin N → Y,
              (∑ v' : Fin K → V,
                siJsccJointLaw pUS Wch code (u', s', code.enc (uK, sK), y', v')) =
              (∏ i : Fin K, pUS (u' i, s' i)) *
                ∏ j : Fin N, Wch (code.enc (uK, sK) j) (y' j) := fun y' ↦ by
            rw [Finset.sum_eq_single (code.dec (y', s'))
              (fun v' _ hv' ↦ by simp [siJsccJointLaw_apply, hv'])
              (fun h ↦ False.elim (h (Finset.mem_univ _)))]
            simp [siJsccJointLaw_apply, he]
          have hsum_y :
              (∑ y' : Fin N → Y,
                (∑ v' : Fin K → V,
                  siJsccJointLaw pUS Wch code (u', s', code.enc (uK, sK), y', v')) *
                ∏ j : Fin N, Wch (code.enc (uK, sK) j) (yN j)) =
              (∏ i : Fin K, pUS (u' i, s' i)) *
                ∏ j : Fin N, Wch (code.enc (uK, sK) j) (yN j) := by
            calc (∑ y' : Fin N → Y,
                  (∑ v' : Fin K → V,
                    siJsccJointLaw pUS Wch code (u', s', code.enc (uK, sK), y', v')) *
                  ∏ j : Fin N, Wch (code.enc (uK, sK) j) (yN j))
                = ∑ y' : Fin N → Y,
                    ((∏ i : Fin K, pUS (u' i, s' i)) *
                      ∏ j : Fin N, Wch (code.enc (uK, sK) j) (y' j)) *
                    ∏ j : Fin N, Wch (code.enc (uK, sK) j) (yN j) :=
                  Finset.sum_congr rfl fun y' _ ↦ congrArg (· * _) (hy_sum y')
              _ = ((∏ i : Fin K, pUS (u' i, s' i)) *
                    ∑ y' : Fin N → Y, ∏ j : Fin N, Wch (code.enc (uK, sK) j) (y' j)) *
                  ∏ j : Fin N, Wch (code.enc (uK, sK) j) (yN j) := by
                rw [← Finset.sum_mul, ← Finset.mul_sum]
              _ = (∏ i : Fin K, pUS (u' i, s' i)) *
                    ∏ j : Fin N, Wch (code.enc (uK, sK) j) (yN j) := by
                have ht := (PMF.pi fun j : Fin N ↦ Wch (code.enc (uK, sK) j)).tsum_coe
                rw [tsum_fintype] at ht
                simp only [PMF.pi_apply] at ht
                rw [ht, mul_one]
          simp only [↓reduceIte]
          have hpull :
              (∑ y' : Fin N → Y, ∑ v' : Fin K → V,
                siJsccJointLaw pUS Wch code (u', s', code.enc (uK, sK), y', v') *
                  ∏ j : Fin N, Wch (code.enc (uK, sK) j) (yN j)) =
              ∑ y' : Fin N → Y,
                (∑ v' : Fin K → V,
                  siJsccJointLaw pUS Wch code (u', s', code.enc (uK, sK), y', v')) *
                ∏ j : Fin N, Wch (code.enc (uK, sK) j) (yN j) :=
            Finset.sum_congr rfl fun y' _ ↦ (Finset.sum_mul _ _ _).symm
          rw [hpull, hsum_y]
          simp [siJsccJointLaw_apply, he]
        · simp [siJsccJointLaw_apply, he]
      rw [h1, h2, h3]
      simp only [ENNReal.toReal_mul]
      ring
    · have h1 : (∑ z : (Fin K → U) × (Fin K → S) × (Fin N → X) × (Fin N → Y) × (Fin K → V),
          if (z.1, z.2.1) = (uK, sK) ∧ z.2.2.2.1 = yN ∧ z.2.2.1 = xN then
            siJsccJointLaw pUS Wch code z else 0) = 0 := by
        refine Finset.sum_eq_zero fun z _ ↦ ?_
        split_ifs with h
        · rcases z with ⟨u', s', x', y', v'⟩
          rcases h with ⟨hus, _, hx'⟩
          cases Prod.mk.inj hus with
          | intro hu hs =>
            subst hu; subst hs; subst hx'
            simp [siJsccJointLaw_apply, hx]
        · rfl
      have h2 : (∑ z : (Fin K → U) × (Fin K → S) × (Fin N → X) × (Fin N → Y) × (Fin K → V),
          if (z.1, z.2.1) = (uK, sK) ∧ z.2.2.1 = xN then
            siJsccJointLaw pUS Wch code z else 0) = 0 := by
        refine Finset.sum_eq_zero fun z _ ↦ ?_
        split_ifs with h
        · rcases z with ⟨u', s', x', y', v'⟩
          rcases h with ⟨hus, hx'⟩
          cases Prod.mk.inj hus with
          | intro hu hs =>
            subst hu; subst hs; subst hx'
            simp [siJsccJointLaw_apply, hx]
        · rfl
      rw [h1, h2]
      simp
  have hbound_nat : condMutualInfoRVReal (fun z ↦ z.1) (fun z ↦ z.2.2.2.1) (fun z ↦ z.2.1)
        (siJsccJointLaw pUS Wch code).toMeasure ≤
      shannonEntropyRVReal (fun z ↦ z.2.2.2.1) (siJsccJointLaw pUS Wch code).toMeasure -
        condEntropyRVReal (fun z ↦ z.2.2.2.1) (fun z ↦ z.2.2.1)
          (siJsccJointLaw pUS Wch code).toMeasure :=
    condMutualInfoRVReal_le_mutualInfo_of_markov
      Measurable.of_discrete.aemeasurable Measurable.of_discrete.aemeasurable
      Measurable.of_discrete.aemeasurable Measurable.of_discrete.aemeasurable hmk hdet
  let pXN := (siJsccJointLaw pUS Wch code).map fun z ↦ z.2.2.1
  have hmi_nat : shannonEntropyRVReal (fun z ↦ z.2.2.2.1)
        (siJsccJointLaw pUS Wch code).toMeasure -
      condEntropyRVReal (fun z ↦ z.2.2.2.1) (fun z ↦ z.2.2.1)
        (siJsccJointLaw pUS Wch code).toMeasure =
      channelMutualInfoNat pXN (dmcExtend N Wch) := by
    let ρ := (channelJointPMF pXN (dmcExtend N Wch)).toMeasure
    have hρ_prob : IsProbabilityMeasure ρ := PMF.toMeasure.isProbabilityMeasure _
    have hmap_xy : (siJsccJointLaw pUS Wch code).toMeasure.map
        (fun z : (Fin K → U) × (Fin K → S) × (Fin N → X) × (Fin N → Y) ×
          (Fin K → V) ↦ (z.2.2.1, z.2.2.2.1)) = ρ := by
      dsimp [pXN, ρ]
      rw [PMF.toMeasure_map (fun z : (Fin K → U) × (Fin K → S) × (Fin N → X) × (Fin N → Y) ×
          (Fin K → V) ↦ (z.2.2.1, z.2.2.2.1)) _ Measurable.of_discrete,
        siJsccJointLaw_map_xy]
    have hmi_bridge :=
      toReal_mutualInfo_channelJointPMF_eq_channelMutualInfoNat pXN (dmcExtend N Wch)
    change (mutualInfo ρ).toReal = channelMutualInfoNat pXN (dmcExtend N Wch) at hmi_bridge
    rw [toReal_mutualInfo_eq ρ, shannonEntropyReal_eq_fst_add_condEntropyReal_swap ρ] at hmi_bridge
    have hsnd_eq : shannonEntropyReal ρ.snd =
        shannonEntropyRVReal (fun z ↦ z.2.2.2.1) (siJsccJointLaw pUS Wch code).toMeasure := by
      rw [shannonEntropyRVReal_def, Measure.snd, ← hmap_xy,
        Measure.map_map Measurable.of_discrete Measurable.of_discrete]
      rfl
    have hswap_eq : condEntropyReal (ρ.map Prod.swap) =
        condEntropyRVReal (fun z ↦ z.2.2.2.1) (fun z ↦ z.2.2.1)
          (siJsccJointLaw pUS Wch code).toMeasure := by
      rw [condEntropyRVReal_def, ← hmap_xy,
        Measure.map_map Measurable.of_discrete Measurable.of_discrete]
      rfl
    rw [← hsnd_eq, ← hswap_eq]
    linarith
  have hlog2 := log_two_pos_scs
  calc condMutualInfoRVReal (fun z ↦ z.1) (fun z ↦ z.2.2.2.1) (fun z ↦ z.2.1)
        (siJsccJointLaw pUS Wch code).toMeasure / Real.log 2
      ≤ channelMutualInfoNat pXN (dmcExtend N Wch) / Real.log 2 :=
        div_le_div_of_nonneg_right (hbound_nat.trans_eq hmi_nat) hlog2.le
    _ = channelMutualInfo pXN (dmcExtend N Wch) := by
        rw [channelMutualInfoNat_eq_log_two_mul_channelMutualInfo,
          mul_div_cancel_left₀ _ hlog2.ne']
    _ ≤ (N : ℝ) * infoCapacity Wch := channelMutualInfo_dmcExtend_le_mul_infoCapacity N Wch pXN

/-- **Non-asymptotic joint source-channel converse inequality with two-sided side information**:
for any `(K, N)` code (`1 ≤ K`) achieving normalized expected block distortion at most `D`,
`K * siRateDistortion pUS d D ≤ N * infoCapacity Wch`. -/
theorem siJscc_converse_nonasymptotic (pUS : PMF (U × S)) (Wch : DiscreteChannel X Y)
    (d : U → V → ℝ) {K N : ℕ} (hK : 1 ≤ K) (code : SideInfoJSCCCode U S X Y V K N) {D : ℝ}
    (hdist : siJsccAvgDistortion pUS Wch d code ≤ D) :
    (K : ℝ) * siRateDistortion pUS d D ≤ (N : ℝ) * infoCapacity Wch := by
  classical
  let _ : MeasurableSpace U := ⊤
  let _ : MeasurableSpace S := ⊤
  let _ : MeasurableSpace X := ⊤
  let _ : MeasurableSpace Y := ⊤
  let _ : MeasurableSpace V := ⊤
  have _ : MeasurableSingletonClass U := ⟨fun _ ↦ trivial⟩
  have _ : MeasurableSingletonClass S := ⟨fun _ ↦ trivial⟩
  have _ : MeasurableSingletonClass X := ⟨fun _ ↦ trivial⟩
  have _ : MeasurableSingletonClass Y := ⟨fun _ ↦ trivial⟩
  have _ : MeasurableSingletonClass V := ⟨fun _ ↦ trivial⟩
  let P := (siJsccJointLaw pUS Wch code).toMeasure
  have hP : IsProbabilityMeasure P := PMF.toMeasure.isProbabilityMeasure _
  have hlaw_pi : P.map (fun z : (Fin K → U) × (Fin K → S) × (Fin N → X) × (Fin N → Y) ×
      (Fin K → V) ↦ fun i : Fin K ↦ (z.1 i, z.2.1 i)) =
      (PMF.pi fun _ : Fin K ↦ pUS).toMeasure := by
    dsimp [P]
    rw [PMF.toMeasure_map _ _ Measurable.of_discrete, siJsccJointLaw_map_source]
  have hlaw : ∀ i : Fin K, P.map (fun z : (Fin K → U) × (Fin K → S) × (Fin N → X) ×
      (Fin N → Y) × (Fin K → V) ↦ (z.1 i, z.2.1 i)) = pUS.toMeasure := fun i ↦ by
    have hcomp : (fun z : (Fin K → U) × (Fin K → S) × (Fin N → X) × (Fin N → Y) ×
        (Fin K → V) ↦ (z.1 i, z.2.1 i)) =
        (fun us : Fin K → U × S ↦ us i) ∘
          fun z ↦ fun j : Fin K ↦ (z.1 j, z.2.1 j) := rfl
    rw [hcomp, ← Measure.map_map Measurable.of_discrete Measurable.of_discrete, hlaw_pi,
      PMF.toMeasure_map (fun us : Fin K → U × S ↦ us i) _ Measurable.of_discrete,
      map_eval_pi_const]
  have hind : iIndepFun (fun (i : Fin K) (z : (Fin K → U) × (Fin K → S) × (Fin N → X) ×
      (Fin N → Y) × (Fin K → V)) ↦ (z.1 i, z.2.1 i)) P := by
    rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
    intro S_idx sets _
    have hpre : (⋂ i ∈ S_idx, (fun z : (Fin K → U) × (Fin K → S) × (Fin N → X) ×
        (Fin N → Y) × (Fin K → V) ↦ (z.1 i, z.2.1 i)) ⁻¹' sets i) =
        (fun z : (Fin K → U) × (Fin K → S) × (Fin N → X) × (Fin N → Y) × (Fin K → V) ↦
          fun j : Fin K ↦ (z.1 j, z.2.1 j)) ⁻¹'
            {us : Fin K → U × S | ∀ i ∈ S_idx, us i ∈ sets i} := by
      ext z; simp
    rw [hpre, ← Measure.map_apply Measurable.of_discrete MeasurableSet.of_discrete, hlaw_pi,
      PMF.toMeasure_apply_fintype]
    simp_rw [Set.indicator_apply, ← Finset.sum_filter]
    have hprod_sets :
        (∑ us ∈ Finset.univ.filter (fun us : Fin K → U × S ↦ ∀ i ∈ S_idx, us i ∈ sets i),
          (PMF.pi fun _ : Fin K ↦ pUS) us) =
        ∏ i ∈ S_idx, pUS.toMeasure (sets i) := by
      rw [Finset.sum_filter]
      have hfactor : ∀ us : Fin K → U × S,
          (if ∀ i ∈ S_idx, us i ∈ sets i then ∏ i : Fin K, pUS (us i) else 0) =
            ∏ i : Fin K, (if i ∈ S_idx then (if us i ∈ sets i then pUS (us i) else 0)
              else pUS (us i)) := by
        intro us
        by_cases hall : ∀ i ∈ S_idx, us i ∈ sets i
        · rw [ite_eq_left hall]
          refine Finset.prod_congr rfl fun i _ ↦ ?_
          by_cases hi : i ∈ S_idx
          · simp [hi, hall i hi]
          · simp [hi]
        · rw [ite_eq_right hall]
          push Not at hall
          obtain ⟨i₀, hi₀, hnot⟩ := hall
          exact (Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp [hi₀, hnot])).symm
      simp_rw [PMF.pi_apply, hfactor]
      have hswap_prod :
          (∑ us : Fin K → U × S,
            ∏ i : Fin K,
              (if i ∈ S_idx then (if us i ∈ sets i then pUS (us i) else 0) else pUS (us i))) =
          ∏ i : Fin K, ∑ a : U × S,
            (if i ∈ S_idx then (if a ∈ sets i then pUS a else 0) else pUS a) :=
        (Fintype.prod_sum fun i a ↦
          if i ∈ S_idx then (if a ∈ sets i then pUS a else 0) else pUS a).symm
      rw [hswap_prod, ← Finset.prod_subset (Finset.subset_univ S_idx)]
      · refine Finset.prod_congr rfl fun i hi ↦ ?_
        simp [hi, PMF.toMeasure_apply_fintype, Set.indicator_apply]
      · intro i _ hi
        simp only [hi, ↓reduceIte]
        have ht := pUS.tsum_coe
        rw [tsum_fintype] at ht
        exact ht
    convert congrArg (fun x ↦ x) (by
      calc (∑ a ∈ Finset.univ.filter
              (fun a : Fin K → U × S ↦ a ∈ {us | ∀ i ∈ S_idx, us i ∈ sets i}),
              (PMF.pi fun _ : Fin K ↦ pUS) a)
          = ∑ us ∈ Finset.univ.filter (fun us : Fin K → U × S ↦ ∀ i ∈ S_idx, us i ∈ sets i),
              (PMF.pi fun _ : Fin K ↦ pUS) us := by
            refine Finset.sum_congr ?_ fun _ _ ↦ rfl
            ext us; simp
        _ = ∏ i ∈ S_idx, pUS.toMeasure (sets i) := hprod_sets) using 1
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [← hlaw i, Measure.map_apply Measurable.of_discrete MeasurableSet.of_discrete]
  have hdist_int : (∑ i : Fin K, ∫ z, d (z.1 i) (z.2.2.2.2 i) ∂P) / (K : ℝ) ≤ D := by
    have heq : (∑ i : Fin K, ∫ z, d (z.1 i) (z.2.2.2.2 i) ∂P) / (K : ℝ) =
        siJsccAvgDistortion pUS Wch d code := by
      rw [siJsccAvgDistortion_def]
      simp_rw [← mul_div_assoc, ← Finset.sum_div]
      have hint : ∀ i : Fin K, ∫ z, d (z.1 i) (z.2.2.2.2 i) ∂P =
          ∑ z, ((siJsccJointLaw pUS Wch code) z).toReal * d (z.1 i) (z.2.2.2.2 i) := fun i ↦ by
        rw [integral_fintype Integrable.of_finite]
        refine Finset.sum_congr rfl fun z _ ↦ ?_
        dsimp [P]
        rw [Measure.real, PMF.toMeasure_apply_singleton _ _ MeasurableSet.of_discrete]
      simp_rw [hint]
      refine congrArg (· / (K : ℝ)) ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun z _ ↦ ?_
      rw [Finset.mul_sum]
    rwa [heq]
  have hconv := condMutualInfoRVReal_ge_mul_siRateDistortion hK
    (fun i ↦ Measurable.of_discrete) (fun i ↦ Measurable.of_discrete) Measurable.of_discrete
    hind hlaw hdist_int
  have hdec := siJscc_condMutualInfo_le_output pUS Wch code
  have hcap := siJscc_output_condMutualInfo_le_channelCapacity pUS Wch code
  have hlog2 := log_two_pos_scs
  exact hconv.trans ((div_le_div_of_nonneg_right hdec hlog2.le).trans hcap)

/-- **Joint source-channel separation converse**: if `ρ ≥ 0` is achievable at distortion level `D`
with two-sided side information, then `ρ * siRateDistortion pUS d D ≤ infoCapacity Wch`. -/
theorem isAchievableSideInfoJSCCRatio_converse (pUS : PMF (U × S)) (Wch : DiscreteChannel X Y)
    (d : U → V → ℝ) {D ρ : ℝ} (hρ : 0 ≤ ρ)
    (hach : IsAchievableSideInfoJSCCRatio pUS Wch d D ρ) :
    ρ * siRateDistortion pUS d D ≤ infoCapacity Wch := by
  classical
  let _ : MeasurableSpace U := ⊤
  let _ : MeasurableSpace S := ⊤
  let _ : MeasurableSpace X := ⊤
  let _ : MeasurableSpace Y := ⊤
  let _ : MeasurableSpace V := ⊤
  have _ : MeasurableSingletonClass U := ⟨fun _ ↦ trivial⟩
  have _ : MeasurableSingletonClass S := ⟨fun _ ↦ trivial⟩
  have _ : MeasurableSingletonClass X := ⟨fun _ ↦ trivial⟩
  have _ : MeasurableSingletonClass Y := ⟨fun _ ↦ trivial⟩
  have _ : MeasurableSingletonClass V := ⟨fun _ ↦ trivial⟩
  have hstep : ∀ m : ℕ, ∃ (Km Nm : ℕ) (W_m : DiscreteChannel (U × S) V),
      1 ≤ Km ∧ 1 ≤ Nm ∧
      ρ - 1 / ((m : ℝ) + 1) ≤ (Km : ℝ) / (Nm : ℝ) ∧
      W_m ∈ siRdFeasibleChannels pUS d (D + 1 / ((m : ℝ) + 1)) ∧
      siChannelMutualInfo pUS W_m = siRateDistortion pUS d (D + 1 / ((m : ℝ) + 1)) ∧
      (Km : ℝ) * siRateDistortion pUS d (D + 1 / ((m : ℝ) + 1)) ≤ (Nm : ℝ) * infoCapacity Wch := by
    intro m
    have hm_pos : (0 : ℝ) < 1 / ((m : ℝ) + 1) := by positivity
    obtain ⟨Km, Nm, codem, hKm1, hNm1, hKN, hdistm⟩ := hach (1 / ((m : ℝ) + 1)) hm_pos
    let P := (siJsccJointLaw pUS Wch codem).toMeasure
    have hP : IsProbabilityMeasure P := PMF.toMeasure.isProbabilityMeasure _
    obtain ⟨x₀, _⟩ :=
      ((siJsccJointLaw pUS Wch codem).map fun z ↦ z.2.2.1).support_nonempty
    obtain ⟨y₀, _⟩ := (Wch (x₀ ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one hNm1⟩)).support_nonempty
    let w : (U × S) → V → ℝ := fun z v ↦
      if hz : pUS z ≠ 0 then
        ((∑ i : Fin Km, P.real {ω | (ω.1 i, ω.2.1 i) = z ∧ ω.2.2.2.2 i = v}) / (Km : ℝ)) /
          (pUS z).toReal
      else if v = codem.dec (fun _ ↦ y₀, fun _ ↦ z.2) ⟨0, hKm1⟩ then 1 else 0
    have hw_nonneg : ∀ z v, 0 ≤ w z v := by
      intro z v
      dsimp [w]
      by_cases hz : pUS z ≠ 0
      · simp only [hz]
        exact div_nonneg (div_nonneg (Finset.sum_nonneg fun _ _ ↦ measureReal_nonneg)
          (Nat.cast_nonneg _)) ENNReal.toReal_nonneg
      · simp only [hz]
        by_cases hv : v = codem.dec (fun _ ↦ y₀, fun _ ↦ z.2) ⟨0, hKm1⟩
        · simp only [hv]; exact zero_le_one
        · simp only [hv]; exact le_rfl
    have hw_sum : ∀ z, ∑ v : V, w z v = 1 := by
      intro z
      by_cases hz : pUS z ≠ 0
      · have hwz : ∀ v : V, w z v =
            (∑ i : Fin Km, P.real {ω | (ω.1 i, ω.2.1 i) = z ∧ ω.2.2.2.2 i = v}) / (Km : ℝ) /
              (pUS z).toReal := fun v ↦ by
          dsimp [w]
          simp [hz]
        simp_rw [hwz]
        rw [← Finset.sum_div, ← Finset.sum_div]
        have hKm_pos : (0 : ℝ) < Km := by exact_mod_cast hKm1
        have hp_pos : 0 < (pUS z).toReal := ENNReal.toReal_pos hz (pUS.apply_ne_top z)
        rw [div_eq_one_iff_eq hp_pos.ne', div_eq_iff hKm_pos.ne', Finset.sum_comm]
        have hmarg_i : ∀ i : Fin Km,
            (∑ v : V, P.real {ω | (ω.1 i, ω.2.1 i) = z ∧ ω.2.2.2.2 i = v}) =
              (pUS z).toReal := fun i ↦ by
          have hdisj : Pairwise (Function.onFun Disjoint fun v : V ↦
              {ω : (Fin Km → U) × (Fin Km → S) × (Fin Nm → X) × (Fin Nm → Y) × (Fin Km → V) |
                (ω.1 i, ω.2.1 i) = z ∧ ω.2.2.2.2 i = v}) := fun v₁ v₂ hne ↦
            Set.disjoint_left.mpr fun ω h1 h2 ↦ hne (h1.2.symm.trans h2.2)
          have hunion : (⋃ v : V, {ω : (Fin Km → U) × (Fin Km → S) × (Fin Nm → X) ×
              (Fin Nm → Y) × (Fin Km → V) |
              (ω.1 i, ω.2.1 i) = z ∧ ω.2.2.2.2 i = v}) =
              (fun ω ↦ (ω.1 i, ω.2.1 i)) ⁻¹' {z} := by
            ext ω; simp [eq_comm]
          simp_rw [Measure.real]
          have htsum :
              (∑ v : V, P {ω | (ω.1 i, ω.2.1 i) = z ∧ ω.2.2.2.2 i = v}) =
              ∑' v : V, P {ω | (ω.1 i, ω.2.1 i) = z ∧ ω.2.2.2.2 i = v} :=
            (tsum_fintype _).symm
          rw [← ENNReal.toReal_sum fun _ _ ↦ measure_ne_top _ _,
            htsum, ← measure_iUnion hdisj fun _ ↦ MeasurableSet.of_discrete, hunion]
          have hmap_i : P.map (fun ω ↦ (ω.1 i, ω.2.1 i)) = pUS.toMeasure := by
            have hcomp : (fun ω : (Fin Km → U) × (Fin Km → S) × (Fin Nm → X) × (Fin Nm → Y) ×
                (Fin Km → V) ↦ (ω.1 i, ω.2.1 i)) =
                (fun us : Fin Km → U × S ↦ us i) ∘
                  fun ω ↦ fun j : Fin Km ↦ (ω.1 j, ω.2.1 j) := rfl
            rw [hcomp, ← Measure.map_map Measurable.of_discrete Measurable.of_discrete]
            dsimp [P]
            rw [PMF.toMeasure_map _ _ Measurable.of_discrete, siJsccJointLaw_map_source,
              PMF.toMeasure_map (fun us : Fin Km → U × S ↦ us i) _ Measurable.of_discrete,
              map_eval_pi_const]
          rw [← Measure.map_apply Measurable.of_discrete MeasurableSet.of_discrete, hmap_i,
            PMF.toMeasure_apply_singleton _ _ MeasurableSet.of_discrete]
        simp [hmarg_i, mul_comm]
      · have hwz : ∀ v : V, w z v =
            if v = codem.dec (fun _ ↦ y₀, fun _ ↦ z.2) ⟨0, hKm1⟩ then 1 else 0 := fun v ↦ by
          dsimp [w]
          simp [hz]
        simp_rw [hwz]
        simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    have hKm_pos : (0 : ℝ) < Km := by exact_mod_cast hKm1
    have hsum_eq :
        (∑ u : U, ∑ s : S, ∑ v : V, (pUS (u, s)).toReal * w (u, s) v * d u v) =
          siJsccAvgDistortion pUS Wch d codem := by
      have hterm : ∀ u : U, ∀ s : S, ∀ v : V,
          (pUS (u, s)).toReal * w (u, s) v * d u v =
            ((∑ i : Fin Km, P.real {ω | (ω.1 i, ω.2.1 i) = (u, s) ∧ ω.2.2.2.2 i = v}) *
              d u v) / (Km : ℝ) := fun u s v ↦ by
        by_cases hz : pUS (u, s) ≠ 0
        · have hw_eq : w (u, s) v =
              ((∑ i : Fin Km, P.real {ω | (ω.1 i, ω.2.1 i) = (u, s) ∧ ω.2.2.2.2 i = v}) /
                (Km : ℝ)) / (pUS (u, s)).toReal := by
            dsimp [w]; simp [hz]
          rw [hw_eq]
          have hp_pos : 0 < (pUS (u, s)).toReal := ENNReal.toReal_pos hz (pUS.apply_ne_top _)
          field_simp [hp_pos.ne', hKm_pos.ne']
        · push Not at hz
          have hp0 : (pUS (u, s)).toReal = 0 := by simp [hz]
          have hP0 : ∀ i : Fin Km,
              P.real {ω | (ω.1 i, ω.2.1 i) = (u, s) ∧ ω.2.2.2.2 i = v} = 0 := fun i ↦ by
            have hle : P {ω | (ω.1 i, ω.2.1 i) = (u, s) ∧ ω.2.2.2.2 i = v} ≤
                (P.map (fun ω ↦ (ω.1 i, ω.2.1 i))) {(u, s)} := by
              rw [Measure.map_apply Measurable.of_discrete MeasurableSet.of_discrete]
              exact measure_mono fun ω h ↦ h.1
            have hmap_i : P.map (fun ω ↦ (ω.1 i, ω.2.1 i)) = pUS.toMeasure := by
              have hcomp : (fun ω : (Fin Km → U) × (Fin Km → S) × (Fin Nm → X) ×
                  (Fin Nm → Y) × (Fin Km → V) ↦ (ω.1 i, ω.2.1 i)) =
                  (fun us : Fin Km → U × S ↦ us i) ∘
                    fun ω ↦ fun j : Fin Km ↦ (ω.1 j, ω.2.1 j) := rfl
              rw [hcomp, ← Measure.map_map Measurable.of_discrete Measurable.of_discrete]
              dsimp [P]
              rw [PMF.toMeasure_map _ _ Measurable.of_discrete, siJsccJointLaw_map_source,
                PMF.toMeasure_map (fun us : Fin Km → U × S ↦ us i) _ Measurable.of_discrete,
                map_eval_pi_const]
            rw [hmap_i, PMF.toMeasure_apply_singleton _ _ MeasurableSet.of_discrete, hz] at hle
            simp only [Measure.real, le_antisymm hle bot_le, ENNReal.toReal_zero]
          simp_rw [hP0]
          simp [hp0]
      have hswap1 :
          (∑ i : Fin Km, ∑ u : U, ∑ s : S, ∑ v : V,
            P.real {ω | (ω.1 i, ω.2.1 i) = (u, s) ∧ ω.2.2.2.2 i = v} * d u v) =
          ∑ i : Fin Km, ∑ ω,
            ((siJsccJointLaw pUS Wch codem) ω).toReal * d (ω.1 i) (ω.2.2.2.2 i) := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hfiber :
            ∀ ω : (Fin Km → U) × (Fin Km → S) × (Fin Nm → X) × (Fin Nm → Y) × (Fin Km → V),
            ((siJsccJointLaw pUS Wch codem) ω).toReal * d (ω.1 i) (ω.2.2.2.2 i) =
              ∑ u : U, ∑ s : S, ∑ v : V,
                (if (ω.1 i, ω.2.1 i) = (u, s) ∧ ω.2.2.2.2 i = v then
                  ((siJsccJointLaw pUS Wch codem) ω).toReal else 0) * d u v := fun ω ↦ by
          rw [Finset.sum_eq_single (ω.1 i), Finset.sum_eq_single (ω.2.1 i),
            Finset.sum_eq_single (ω.2.2.2.2 i)]
          · simp
          · intro v _ hv; simp [Ne.symm hv]
          · intro hv; exact False.elim (hv (Finset.mem_univ _))
          · intro s _ hs; refine Finset.sum_eq_zero fun v _ ↦ ?_; simp [Ne.symm hs]
          · intro hs; exact False.elim (hs (Finset.mem_univ _))
          · intro u _ hu
            refine Finset.sum_eq_zero fun s _ ↦ Finset.sum_eq_zero fun v _ ↦ ?_
            simp [Ne.symm hu]
          · intro hu; exact False.elim (hu (Finset.mem_univ _))
        simp_rw [hfiber]
        rw [Finset.sum_comm (s := (Finset.univ : Finset _)) (t := (Finset.univ : Finset U))]
        refine Finset.sum_congr rfl fun u _ ↦ ?_
        rw [Finset.sum_comm (s := (Finset.univ : Finset _)) (t := (Finset.univ : Finset S))]
        refine Finset.sum_congr rfl fun s _ ↦ ?_
        rw [Finset.sum_comm (s := (Finset.univ : Finset _)) (t := (Finset.univ : Finset V))]
        refine Finset.sum_congr rfl fun v _ ↦ ?_
        rw [← Finset.sum_mul]
        congr 1
        dsimp [P]
        rw [Measure.real, PMF.toMeasure_apply_fintype]
        simp_rw [Set.indicator_apply]
        rw [ENNReal.toReal_sum fun x _ ↦ by
          split_ifs
          · exact PMF.apply_ne_top _ _
          · exact ENNReal.zero_ne_top]
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        simp only [Set.mem_ofPred_eq, Prod.mk.injEq]
        by_cases hx : (x.1 i = u ∧ x.2.1 i = s) ∧ x.2.2.2.2 i = v
        · simp [hx]
        · simp [hx]
      calc (∑ u : U, ∑ s : S, ∑ v : V, (pUS (u, s)).toReal * w (u, s) v * d u v)
          = ∑ u : U, ∑ s : S, ∑ v : V,
              ((∑ i : Fin Km, P.real {ω | (ω.1 i, ω.2.1 i) = (u, s) ∧ ω.2.2.2.2 i = v}) *
                d u v) / (Km : ℝ) := by
            refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun s _ ↦
              Finset.sum_congr rfl fun v _ ↦ hterm u s v
        _ = (∑ u : U, ∑ s : S, ∑ v : V, ∑ i : Fin Km,
              P.real {ω | (ω.1 i, ω.2.1 i) = (u, s) ∧ ω.2.2.2.2 i = v} * d u v) / (Km : ℝ) := by
            simp_rw [← Finset.sum_div, Finset.sum_mul]
        _ = (∑ i : Fin Km, ∑ u : U, ∑ s : S, ∑ v : V,
              P.real {ω | (ω.1 i, ω.2.1 i) = (u, s) ∧ ω.2.2.2.2 i = v} * d u v) / (Km : ℝ) := by
            have h1 : (∑ u : U, ∑ s : S, ∑ v : V, ∑ i : Fin Km,
                P.real {ω | (ω.1 i, ω.2.1 i) = (u, s) ∧ ω.2.2.2.2 i = v} * d u v) =
              ∑ u : U, ∑ s : S, ∑ i : Fin Km, ∑ v : V,
                P.real {ω | (ω.1 i, ω.2.1 i) = (u, s) ∧ ω.2.2.2.2 i = v} * d u v :=
              Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
                Finset.sum_comm (s := (Finset.univ : Finset V))
                  (t := (Finset.univ : Finset (Fin Km)))
            have h2 : (∑ u : U, ∑ s : S, ∑ i : Fin Km, ∑ v : V,
                P.real {ω | (ω.1 i, ω.2.1 i) = (u, s) ∧ ω.2.2.2.2 i = v} * d u v) =
              ∑ u : U, ∑ i : Fin Km, ∑ s : S, ∑ v : V,
                P.real {ω | (ω.1 i, ω.2.1 i) = (u, s) ∧ ω.2.2.2.2 i = v} * d u v :=
              Finset.sum_congr rfl fun _ _ ↦
                Finset.sum_comm (s := (Finset.univ : Finset S))
                  (t := (Finset.univ : Finset (Fin Km)))
            have h3 : (∑ u : U, ∑ i : Fin Km, ∑ s : S, ∑ v : V,
                P.real {ω | (ω.1 i, ω.2.1 i) = (u, s) ∧ ω.2.2.2.2 i = v} * d u v) =
              ∑ i : Fin Km, ∑ u : U, ∑ s : S, ∑ v : V,
                P.real {ω | (ω.1 i, ω.2.1 i) = (u, s) ∧ ω.2.2.2.2 i = v} * d u v :=
              Finset.sum_comm (s := (Finset.univ : Finset U))
                (t := (Finset.univ : Finset (Fin Km)))
            exact congrArg (· / (Km : ℝ)) (h1.trans (h2.trans h3))
        _ = (∑ i : Fin Km, ∑ ω,
              ((siJsccJointLaw pUS Wch codem) ω).toReal * d (ω.1 i) (ω.2.2.2.2 i)) / (Km : ℝ) :=
            congrArg (· / (Km : ℝ)) hswap1
        _ = siJsccAvgDistortion pUS Wch d codem := by
            rw [siJsccAvgDistortion_def, Finset.sum_comm]
            simp_rw [← mul_div_assoc, ← Finset.sum_div]
            exact congrArg (· / (Km : ℝ))
              (Finset.sum_congr rfl fun z _ ↦ (Finset.mul_sum _ _ _).symm)
    let W_emp : DiscreteChannel (U × S) V := fun z ↦
      PMF.ofFintype (fun v ↦ ENNReal.ofReal (w z v)) (by
        rw [← ENNReal.ofReal_sum_of_nonneg fun v _ ↦ hw_nonneg z v, hw_sum z, ENNReal.ofReal_one])
    have hW_emp_feas : W_emp ∈ siRdFeasibleChannels pUS d (D + 1 / ((m : ℝ) + 1)) := by
      rw [mem_siRdFeasibleChannels_iff, siExpectedDistortion_def]
      have heq :
          (∑ u : U, ∑ s : S, ∑ v : V, (pUS (u, s)).toReal * (W_emp (u, s) v).toReal * d u v) =
          ∑ u : U, ∑ s : S, ∑ v : V, (pUS (u, s)).toReal * w (u, s) v * d u v := by
        refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun s _ ↦
          Finset.sum_congr rfl fun v _ ↦ ?_
        simp [W_emp, PMF.ofFintype_apply, ENNReal.toReal_ofReal (hw_nonneg (u, s) v)]
      rw [heq, hsum_eq]
      exact hdistm
    obtain ⟨W_m, hW_m_feas, hW_m_opt⟩ := siRateDistortion_attained ⟨W_emp, hW_emp_feas⟩
    exact ⟨Km, Nm, W_m, hKm1, hNm1, hKN, hW_m_feas, hW_m_opt,
      siJscc_converse_nonasymptotic pUS Wch d hKm1 codem hdistm⟩
  choose Km Nm W_m hKm1 hNm1 hKN hW_m_feas hW_m_opt hconv_m using hstep
  obtain ⟨z₀, _⟩ := pUS.support_nonempty
  have hV_ne : Nonempty V := (W_m 0 z₀).support_nonempty.nonempty
  let Poly : Set ((U × S) → V → ℝ) :=
    {w | (∀ z v, 0 ≤ w z v) ∧ ∀ z, ∑ v : V, w z v = 1}
  have hPoly_cpct : IsCompact Poly := by
    have hK_eq : Poly =
        (⋂ z : U × S, ⋂ v : V, {w : (U × S) → V → ℝ | 0 ≤ w z v}) ∩
          (⋂ z : U × S, {w : (U × S) → V → ℝ | ∑ v : V, w z v = 1}) := by ext w; simp [Poly]
    have hK_cl : IsClosed Poly := by
      rw [hK_eq]
      exact (isClosed_iInter fun z ↦ isClosed_iInter fun v ↦
        isClosed_le continuous_const (by fun_prop)).inter
        (isClosed_iInter fun z ↦ isClosed_eq (by fun_prop) continuous_const)
    exact isCompact_Icc.of_isClosed_subset hK_cl fun w ⟨hw0, hw1⟩ ↦
      ⟨hw0, fun z v ↦ (Finset.single_le_sum (fun v' _ ↦ hw0 z v') (Finset.mem_univ v)).trans_eq
        (hw1 z)⟩
  let wSeq : ℕ → (U × S) → V → ℝ := fun m z v ↦ (W_m m z v).toReal
  have hwSeq_mem : ∀ m, wSeq m ∈ Poly := fun m ↦
    ⟨fun _ _ ↦ ENNReal.toReal_nonneg, fun z ↦ (W_m m z).sum_toReal_eq_one⟩
  obtain ⟨w_lim, hw_lim_mem, φ, hφ_mono, hφ_tendsto⟩ := hPoly_cpct.tendsto_subseq hwSeq_mem
  let W_lim : DiscreteChannel (U × S) V := fun z ↦
    PMF.ofFintype (fun v ↦ ENNReal.ofReal (w_lim z v)) (by
      rw [← ENNReal.ofReal_sum_of_nonneg fun v _ ↦ hw_lim_mem.1 z v, hw_lim_mem.2 z,
        ENNReal.ofReal_one])
  have hW_lim_toReal : ∀ z v, (W_lim z v).toReal = w_lim z v := fun z v ↦ by
    rw [PMF.ofFintype_apply, ENNReal.toReal_ofReal (hw_lim_mem.1 z v)]
  let φDist : ((U × S) → V → ℝ) → ℝ := fun w ↦
    ∑ u : U, ∑ s : S, ∑ v : V, (pUS (u, s)).toReal * w (u, s) v * d u v
  have hφDist_cont : Continuous φDist := by unfold φDist; fun_prop
  have hφDist_ch : ∀ W : DiscreteChannel (U × S) V,
      φDist (fun z v ↦ (W z v).toReal) = siExpectedDistortion pUS W d := fun _ ↦ rfl
  let φMI : ((U × S) → V → ℝ) → ℝ := fun w ↦
    (∑ s : S, if hs : siMarginal pUS s ≠ 0 then
      (siMarginal pUS s).toReal *
        ((∑ v : V, Real.negMulLog (∑ u : U, (siFiberSourcePMF pUS s hs u).toReal * w (u, s) v)) -
          ∑ u : U, (siFiberSourcePMF pUS s hs u).toReal *
            ∑ v : V, Real.negMulLog (w (u, s) v))
    else 0) / Real.log 2
  have hφMI_cont : Continuous φMI := by
    unfold φMI
    have hterm : ∀ s : S, Continuous (fun w : (U × S) → V → ℝ ↦
        if hs : siMarginal pUS s ≠ 0 then
          (siMarginal pUS s).toReal *
            ((∑ v : V,
                Real.negMulLog (∑ u : U, (siFiberSourcePMF pUS s hs u).toReal * w (u, s) v)) -
              ∑ u : U, (siFiberSourcePMF pUS s hs u).toReal *
                ∑ v : V, Real.negMulLog (w (u, s) v))
        else 0) := by
      intro s
      by_cases hs : siMarginal pUS s ≠ 0
      · have heq : (fun w : (U × S) → V → ℝ ↦
            if hs : siMarginal pUS s ≠ 0 then
              (siMarginal pUS s).toReal *
                ((∑ v : V,
                    Real.negMulLog (∑ u : U, (siFiberSourcePMF pUS s hs u).toReal * w (u, s) v)) -
                  ∑ u : U, (siFiberSourcePMF pUS s hs u).toReal *
                    ∑ v : V, Real.negMulLog (w (u, s) v))
            else 0) =
            fun w : (U × S) → V → ℝ ↦
              (siMarginal pUS s).toReal *
                ((∑ v : V,
                    Real.negMulLog (∑ u : U, (siFiberSourcePMF pUS s hs u).toReal * w (u, s) v)) -
                  ∑ u : U, (siFiberSourcePMF pUS s hs u).toReal *
                    ∑ v : V, Real.negMulLog (w (u, s) v)) :=
          funext fun w ↦ by simp [hs]
        rw [heq]
        fun_prop
      · have heq : (fun w : (U × S) → V → ℝ ↦
            if hs : siMarginal pUS s ≠ 0 then
              (siMarginal pUS s).toReal *
                ((∑ v : V,
                    Real.negMulLog (∑ u : U, (siFiberSourcePMF pUS s hs u).toReal * w (u, s) v)) -
                  ∑ u : U, (siFiberSourcePMF pUS s hs u).toReal *
                    ∑ v : V, Real.negMulLog (w (u, s) v))
            else 0) = fun _ ↦ 0 :=
          funext fun w ↦ by simp [hs]
        rw [heq]
        exact continuous_const
    suffices hfin : ∀ T : Finset S, Continuous (fun w : (U × S) → V → ℝ ↦
        ∑ s ∈ T, if hs : siMarginal pUS s ≠ 0 then
          (siMarginal pUS s).toReal *
            ((∑ v : V,
                Real.negMulLog (∑ u : U, (siFiberSourcePMF pUS s hs u).toReal * w (u, s) v)) -
              ∑ u : U, (siFiberSourcePMF pUS s hs u).toReal *
                ∑ v : V, Real.negMulLog (w (u, s) v))
        else 0) from (hfin Finset.univ).div_const _
    intro T
    induction T using Finset.induction_on with
    | empty => simp only [Finset.sum_empty]; exact continuous_const
    | @insert s T hnot ih =>
      simp_rw [Finset.sum_insert hnot]
      exact (hterm s).add ih
  have hφMI_ch : ∀ W : DiscreteChannel (U × S) V,
      φMI (fun z v ↦ (W z v).toReal) = siChannelMutualInfo pUS W := fun W ↦ by
    unfold φMI
    rw [siChannelMutualInfo_def, siChannelMutualInfoNat_def]
    congr 1
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    split_ifs with hs
    · congr 1
      rw [channelMutualInfoNat_eq_sub_pmfShannonEntropyReal, pmfShannonEntropyReal_def]
      simp_rw [← toReal_channelOutputPMF_apply, pmfShannonEntropyReal_def]
    · rfl
  have hinv_tendsto : Tendsto (fun n : ℕ ↦ 1 / ((φ n : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ_mono.tendsto_atTop
  have hW_lim_feas : W_lim ∈ siRdFeasibleChannels pUS d D := by
    rw [mem_siRdFeasibleChannels_iff, ← hφDist_ch]
    have hfun : (fun z v ↦ (W_lim z v).toReal) = w_lim := funext fun z ↦ funext (hW_lim_toReal z)
    rw [hfun]
    have ht1 : Tendsto (fun n ↦ φDist (wSeq (φ n))) atTop (𝓝 (φDist w_lim)) :=
      hφDist_cont.continuousAt.tendsto.comp hφ_tendsto
    have ht2 : Tendsto (fun n : ℕ ↦ D + 1 / ((φ n : ℝ) + 1)) atTop (𝓝 D) := by
      simpa using tendsto_const_nhds.add hinv_tendsto
    exact le_of_tendsto_of_tendsto' ht1 ht2 fun n ↦ by
      have hfn : φDist (wSeq (φ n)) = siExpectedDistortion pUS (W_m (φ n)) d := hφDist_ch _
      rw [hfn]
      exact hW_m_feas (φ n)
  have hbound_n : ∀ n : ℕ,
      (ρ - 1 / ((φ n : ℝ) + 1)) * φMI (wSeq (φ n)) ≤ infoCapacity Wch := by
    intro n
    have hmi_eq : φMI (wSeq (φ n)) = siRateDistortion pUS d (D + 1 / ((φ n : ℝ) + 1)) := by
      exact (hφMI_ch (W_m (φ n))).trans (hW_m_opt (φ n))
    rw [hmi_eq]
    have hR_nn : 0 ≤ siRateDistortion pUS d (D + 1 / ((φ n : ℝ) + 1)) :=
      siRateDistortion_nonneg ⟨W_m (φ n), hW_m_feas (φ n)⟩
    have hN_pos : (0 : ℝ) < Nm (φ n) := by exact_mod_cast hNm1 (φ n)
    calc (ρ - 1 / ((φ n : ℝ) + 1)) * siRateDistortion pUS d (D + 1 / ((φ n : ℝ) + 1))
        ≤ ((Km (φ n) : ℝ) / (Nm (φ n) : ℝ)) *
            siRateDistortion pUS d (D + 1 / ((φ n : ℝ) + 1)) :=
          mul_le_mul_of_nonneg_right (hKN (φ n)) hR_nn
      _ ≤ infoCapacity Wch := by
          rw [div_mul_eq_mul_div, div_le_iff₀ hN_pos]
          simpa [mul_comm] using hconv_m (φ n)
  have ht_prod : Tendsto (fun n : ℕ ↦ (ρ - 1 / ((φ n : ℝ) + 1)) * φMI (wSeq (φ n)))
      atTop (𝓝 (ρ * φMI w_lim)) := by
    have ht_lhs : Tendsto (fun n : ℕ ↦ ρ - 1 / ((φ n : ℝ) + 1)) atTop (𝓝 ρ) := by
      simpa using tendsto_const_nhds.sub hinv_tendsto
    have ht_rhs : Tendsto (fun n : ℕ ↦ φMI (wSeq (φ n))) atTop (𝓝 (φMI w_lim)) :=
      hφMI_cont.continuousAt.tendsto.comp hφ_tendsto
    exact ht_lhs.mul ht_rhs
  have hlim_le : ρ * φMI w_lim ≤ infoCapacity Wch := le_of_tendsto' ht_prod hbound_n
  have hR_le_lim : siRateDistortion pUS d D ≤ φMI w_lim := by
    have hfun : (fun z v ↦ (W_lim z v).toReal) = w_lim := funext fun z ↦ funext (hW_lim_toReal z)
    rw [← hfun, hφMI_ch]
    exact siRateDistortion_le_of_mem hW_lim_feas
  exact (mul_le_mul_of_nonneg_left hR_le_lim hρ).trans hlim_le

end Converse

end InformationTheory

end
