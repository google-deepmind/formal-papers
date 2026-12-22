/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Probability.RandomWalk.ProjectiveCocycle

import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Martingale.Convergence
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.ContinuousMap.SecondCountableSpace
import Mathlib.Topology.Metrizable.Urysohn

/-!
# Unique Projective Stationarity for Absolutely Continuous Matrix Laws

Reusable Furstenberg reverse-martingale and rank-one Dirac-contraction proof of unique projective
stationarity for Borel probability measures on `GL (Fin d) ℝ` (`[NeZero d]`) whose pushforward to
`Matrix (Fin d) (Fin d) ℝ` is absolutely continuous with respect to Lebesgue measure `volume`,
proved under standard Lean axioms.

## Main declarations

* `ProbabilityTheory.hasUniqueActionStationaryProb_projective_of_absolutelyContinuous`: unique
  stationary probability measure on `ℙ ℝ (Fin d → ℝ)` for every Borel probability measure `μ` on
  `GL (Fin d) ℝ` (`[NeZero d]`) with `μ.map Units.val ≪ volume`.

## References

* Constantin Kogler, Tassilo Schwarz, Samuel Kittle, *Optimal Initialization in Depth: Lyapunov
  Initialization and Limit Theorems for Deep Leaky ReLU Networks*, arXiv:2602.10949 (2026)
  (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set Topology
open scoped BoundedContinuousFunction ENNReal NNReal Topology LinearAlgebra.Projectivization
  Matrix MatrixGroups Pointwise

namespace ProbabilityTheory

private lemma gl_mulVec_ne_zero {d : ℕ} (W : Matrix.GeneralLinearGroup (Fin d) ℝ)
    {v : Fin d → ℝ} (hv : v ≠ 0) :
    (W : Matrix (Fin d) (Fin d) ℝ) *ᵥ v ≠ 0 := by
  intro h0; apply hv
  calc v = ((↑(W⁻¹) : Matrix (Fin d) (Fin d) ℝ) * (W : Matrix (Fin d) (Fin d) ℝ)) *ᵥ v := by
        rw [← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.one_mulVec]
    _ = 0 := by rw [← Matrix.mulVec_mulVec, h0, Matrix.mulVec_zero]

private lemma nonempty_projective_fin (d : ℕ) [NeZero d] : Nonempty (ℙ ℝ (Fin d → ℝ)) :=
  ⟨Projectivization.mk ℝ (Pi.single (0 : Fin d) (1 : ℝ)) fun h ↦
    (one_ne_zero : (1 : ℝ) ≠ 0) (by simpa using congrFun h (0 : Fin d))⟩

private lemma mem_submodule_rep_iff {d : ℕ} (V : Submodule ℝ (Fin d → ℝ))
    {v : Fin d → ℝ} (hv : v ≠ 0) :
    (Projectivization.mk ℝ v hv).rep ∈ V ↔ v ∈ V := by
  obtain ⟨c, hc⟩ :=
    (Projectivization.mk_eq_mk_iff ℝ _ _ hv _).mp (Projectivization.mk_rep _).symm
  conv_rhs => rw [← hc]
  exact (Submodule.smul_mem_iff' V c).symm

private lemma isClosed_projectiveSubspace {d : ℕ} (V : Submodule ℝ (Fin d → ℝ)) :
    IsClosed {p : ℙ ℝ (Fin d → ℝ) | p.rep ∈ V} := by
  rw [← Projectivization.isQuotientMap_mk'.isClosed_preimage]
  have hpre : (Projectivization.mk' ℝ) ⁻¹' {p : ℙ ℝ (Fin d → ℝ) | p.rep ∈ V} =
      (Subtype.val : {v : Fin d → ℝ // v ≠ 0} → Fin d → ℝ) ⁻¹' (V : Set (Fin d → ℝ)) := by
    ext ⟨v, hv⟩; exact mem_submodule_rep_iff V hv
  rw [hpre]
  exact V.isClosed_of_finiteDimensional.preimage continuous_subtypeVal

/-! ### 1. Projective Quasi-Maps and Dirac Contraction on the Limit Range -/

section ProjectiveQuasiMapAndDiracContraction

private def projMap {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ)
    (p : ℙ ℝ (Fin d → ℝ)) : ℙ ℝ (Fin d → ℝ) :=
  if h : M *ᵥ p.rep = 0 then p else Projectivization.mk ℝ (M *ᵥ p.rep) h

private lemma projMap_mk_of_ne_zero {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ)
    {v : Fin d → ℝ} (hv : v ≠ 0) (hMv : M *ᵥ v ≠ 0) :
    projMap M (Projectivization.mk ℝ v hv) = Projectivization.mk ℝ (M *ᵥ v) hMv := by
  set p := Projectivization.mk ℝ v hv
  obtain ⟨c, hc⟩ :=
    (Projectivization.mk_eq_mk_iff ℝ v p.rep hv p.rep_ne_zero).mp (Projectivization.mk_rep p).symm
  have hMv_eq : M *ᵥ v = (c : ℝ) • (M *ᵥ p.rep) := by
    rw [← hc, Units.smul_def, Matrix.mulVec_smul]
  have hrep_ne : M *ᵥ p.rep ≠ 0 := fun h0 ↦ hMv (by rw [hMv_eq, h0, smul_zero])
  simp only [projMap, p]
  split_ifs with hbad
  · exact absurd hbad hrep_ne
  · rw [Projectivization.mk_eq_mk_iff]
    exact ⟨c⁻¹, by rw [hMv_eq, ← Units.smul_def, inv_smul_smul]⟩

private lemma projMap_gl_eq_smul {d : ℕ} (g : Matrix.GeneralLinearGroup (Fin d) ℝ)
    (p : ℙ ℝ (Fin d → ℝ)) :
    projMap (g : Matrix (Fin d) (Fin d) ℝ) p = g • p := by
  conv_lhs => rw [← Projectivization.mk_rep p]
  conv_rhs => rw [← Projectivization.mk_rep p, Projectivization.smul_mk]
  exact projMap_mk_of_ne_zero _ p.rep_ne_zero (gl_mulVec_ne_zero g p.rep_ne_zero)

private lemma projMap_smul {d : ℕ} {c : ℝ} (hc : c ≠ 0) (M : Matrix (Fin d) (Fin d) ℝ)
    (p : ℙ ℝ (Fin d → ℝ)) :
    projMap (c • M) p = projMap M p := by
  simp only [projMap, Matrix.smul_mulVec]
  split_ifs with h1 h2
  · rfl
  · exact absurd ((smul_eq_zero.mp h1).resolve_left hc) h2
  · exact absurd (by rw [‹M *ᵥ p.rep = 0›, smul_zero]) h1
  · rw [Projectivization.mk_eq_mk_iff]
    exact ⟨Units.mk0 c hc, rfl⟩

private lemma projMap_gl_mul_of_ne_zero {d : ℕ} (D : Matrix.GeneralLinearGroup (Fin d) ℝ)
    (M : Matrix (Fin d) (Fin d) ℝ) {p : ℙ ℝ (Fin d → ℝ)} (hp : M *ᵥ p.rep ≠ 0) :
    projMap ((D : Matrix (Fin d) (Fin d) ℝ) * M) p = D • projMap M p := by
  have hDM : ((D : Matrix (Fin d) (Fin d) ℝ) * M) *ᵥ p.rep ≠ 0 := by
    rw [← Matrix.mulVec_mulVec]; exact gl_mulVec_ne_zero D hp
  have hp_eq : projMap M p = Projectivization.mk ℝ (M *ᵥ p.rep) hp := by
    simp only [projMap]; split_ifs with h0
    · exact absurd h0 hp
    · rfl
  have hDM_eq : projMap ((D : Matrix (Fin d) (Fin d) ℝ) * M) p =
      Projectivization.mk ℝ (((D : Matrix (Fin d) (Fin d) ℝ) * M) *ᵥ p.rep) hDM := by
    simp only [projMap]; split_ifs with h0
    · exact absurd h0 hDM
    · rfl
  rw [hp_eq, hDM_eq, Projectivization.smul_mk]
  congr 1
  exact (Matrix.mulVec_mulVec _ _ _).symm

private lemma measurable_projMap {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ) :
    Measurable (projMap M) := by
  let X := ℙ ℝ (Fin d → ℝ)
  let Z : Set X := {p | p.rep ∈ LinearMap.ker (Matrix.mulVecLin M)}
  have hZ_closed : IsClosed Z := isClosed_projectiveSubspace _
  have hZc_open : IsOpen Zᶜ := hZ_closed.isOpen_compl
  have hopen_inter (W : Set X) (hW : IsOpen W) : IsOpen ((projMap M ⁻¹' W) ∩ Zᶜ) := by
    rw [← Projectivization.isQuotientMap_mk'.isOpen_preimage]
    let Uvec : Set {v : Fin d → ℝ // v ≠ 0} := {v | M *ᵥ v.val ≠ 0}
    have hUvec_open : IsOpen Uvec :=
      isOpen_ne.preimage (continuous_const.matrix_mulVec continuous_subtypeVal)
    let ψ : Uvec → X := fun u ↦ Projectivization.mk ℝ (M *ᵥ u.val.val) u.property
    have hψ_cont : Continuous ψ :=
      Projectivization.continuous_mk
        (continuous_const.matrix_mulVec (continuous_subtypeVal.comp continuous_subtypeVal))
        (fun u ↦ u.property)
    have himg_open : IsOpen ((Subtype.val : Uvec → {v : Fin d → ℝ // v ≠ 0}) '' (ψ ⁻¹' W)) :=
      hUvec_open.isOpenMap_subtypeVal _ (hW.preimage hψ_cont)
    have heq_set : (Subtype.val : Uvec → {v : Fin d → ℝ // v ≠ 0}) '' (ψ ⁻¹' W) =
        (Projectivization.mk' ℝ) ⁻¹' ((projMap M ⁻¹' W) ∩ Zᶜ) := by
      ext ⟨v, hv⟩
      simp only [mem_image, mem_preimage, mem_inter_iff, mem_compl_iff]
      have hz_iff : Projectivization.mk ℝ v hv ∉ Z ↔ M *ᵥ v ≠ 0 := by
        change (Projectivization.mk ℝ v hv).rep ∉ LinearMap.ker (Matrix.mulVecLin M) ↔ _
        rw [mem_submodule_rep_iff (LinearMap.ker (Matrix.mulVecLin M)) hv, LinearMap.mem_ker,
          Matrix.mulVecLin_apply]
      refine ⟨?_, ?_⟩
      · rintro ⟨⟨⟨v', hv'⟩, hv'M⟩, hψW, hval⟩
        cases Subtype.mk.inj hval
        refine ⟨?_, hz_iff.mpr hv'M⟩
        change projMap M (Projectivization.mk ℝ v hv) ∈ W
        rwa [projMap_mk_of_ne_zero M hv hv'M]
      · rintro ⟨hpW, hnotZ⟩
        have hvM : M *ᵥ v ≠ 0 := hz_iff.mp hnotZ
        refine ⟨⟨⟨v, hv⟩, hvM⟩, ?_, rfl⟩
        change Projectivization.mk ℝ (M *ᵥ v) hvM ∈ W
        rwa [← projMap_mk_of_ne_zero M hv hvM]
    rwa [← heq_set]
  let g_good : ↑(Zᶜ) → X := fun q ↦ projMap M q.val
  have hg_cont : Continuous g_good := continuous_def.mpr fun W hW ↦ by
    have hpre : g_good ⁻¹' W = (Subtype.val : ↑(Zᶜ) → X) ⁻¹' ((projMap M ⁻¹' W) ∩ Zᶜ) := by
      ext ⟨p, hp⟩; simp [g_good]
    rw [hpre]; exact (hopen_inter W hW).preimage continuous_subtypeVal
  intro B hB
  have hpre_eq : projMap M ⁻¹' B = (B ∩ Z) ∪ (Subtype.val : ↑(Zᶜ) → X) '' (g_good ⁻¹' B) := by
    ext p
    by_cases hpZ : p ∈ Z
    · have h0 : M *ᵥ p.rep = 0 := hpZ
      have hp_id : projMap M p = p := by simp [projMap, h0]
      simp [hpZ, hp_id]
    · simp only [mem_preimage, mem_union, mem_inter_iff, hpZ, and_false, false_or, mem_image]
      exact ⟨fun h ↦ ⟨⟨p, hpZ⟩, h, rfl⟩, by rintro ⟨⟨q, hq⟩, h, rfl⟩; exact h⟩
  rw [hpre_eq]
  exact (hB.inter hZ_closed.measurableSet).union
    (hZc_open.measurableSet.subtype_image (hg_cont.measurable hB))

private def projProb {d : ℕ} (ν : Measure (ℙ ℝ (Fin d → ℝ))) [IsProbabilityMeasure ν]
    (M : Matrix (Fin d) (Fin d) ℝ) : ProbabilityMeasure (ℙ ℝ (Fin d → ℝ)) :=
  ⟨ν.map (projMap M),
    (Measure.isProbabilityMeasure_map_iff (measurable_projMap M).aemeasurable).mpr inferInstance⟩

private lemma exists_mulVec_ne_zero_of_ne_zero {d : ℕ} {M : Matrix (Fin d) (Fin d) ℝ}
    (hM : M ≠ 0) : ∃ v : Fin d → ℝ, M *ᵥ v ≠ 0 := by
  by_contra hall; push Not at hall; apply hM
  ext i j
  have hj := congrFun (hall (Pi.single j (1 : ℝ))) i
  simpa [Matrix.mulVec, dotProduct, Pi.single_apply] using hj

private lemma tendsto_projMap_of_mulVec_ne_zero {d : ℕ} {Mseq : ℕ → Matrix (Fin d) (Fin d) ℝ}
    {M : Matrix (Fin d) (Fin d) ℝ} (hMseq : Tendsto Mseq atTop (𝓝 M))
    {p : ℙ ℝ (Fin d → ℝ)} (hp : M *ᵥ p.rep ≠ 0) :
    Tendsto (fun r ↦ projMap (Mseq r) p) atTop (𝓝 (projMap M p)) := by
  have hvec : Tendsto (fun r ↦ Mseq r *ᵥ p.rep) atTop (𝓝 (M *ᵥ p.rep)) :=
    ((continuous_id.matrix_mulVec continuous_const).tendsto M).comp hMseq
  have hev : ∀ᶠ r in atTop, Mseq r *ᵥ p.rep ≠ 0 := hvec.eventually (isOpen_ne.mem_nhds hp)
  classical
  let wseq : ℕ → {w : Fin d → ℝ // w ≠ 0} := fun r ↦
    if hr : Mseq r *ᵥ p.rep = 0 then ⟨M *ᵥ p.rep, hp⟩ else ⟨Mseq r *ᵥ p.rep, hr⟩
  have hw_val : Tendsto (fun r ↦ (wseq r : Fin d → ℝ)) atTop (𝓝 (M *ᵥ p.rep)) := by
    refine hvec.congr' ?_
    filter_upwards [hev] with r hr
    dsimp only [wseq]; split_ifs with hbad
    · exact absurd hbad hr
    · rfl
  have hw : Tendsto wseq atTop (𝓝 ⟨M *ᵥ p.rep, hp⟩) := tendsto_subtype_rng.mpr hw_val
  have hmk_lim : Projectivization.mk' ℝ ⟨M *ᵥ p.rep, hp⟩ = projMap M p := by
    simp only [Projectivization.mk'_eq_mk, projMap]; split_ifs with h0
    · exact absurd h0 hp
    · rfl
  have hmk_tend :=
    (Projectivization.continuous_mk' (K := ℝ) (V := Fin d → ℝ).tendsto ⟨M *ᵥ p.rep, hp⟩).comp hw
  rw [hmk_lim] at hmk_tend
  refine hmk_tend.congr' ?_
  filter_upwards [hev] with r hr
  dsimp only [Function.comp_def, wseq, projMap]
  split_ifs with h1
  · exact absurd h1 hr
  · rfl

private lemma tendsto_projProb_of_tendsto {d : ℕ}
    {ν : Measure (ℙ ℝ (Fin d → ℝ))} [IsProbabilityMeasure ν]
    (hnull : ∀ V : Submodule ℝ (Fin d → ℝ), V ≠ ⊤ → ν {p | p.rep ∈ V} = 0)
    {Mseq : ℕ → Matrix (Fin d) (Fin d) ℝ} {M : Matrix (Fin d) (Fin d) ℝ}
    (hM : M ≠ 0) (hMseq : Tendsto Mseq atTop (𝓝 M)) :
    Tendsto (fun r ↦ projProb ν (Mseq r)) atTop (𝓝 (projProb ν M)) := by
  have hker_ne_top : LinearMap.ker (Matrix.mulVecLin M) ≠ ⊤ := by
    obtain ⟨v, hv⟩ := exists_mulVec_ne_zero_of_ne_zero hM
    exact fun htop ↦ hv (LinearMap.mem_ker.mp (htop.symm ▸ Submodule.mem_top))
  have hae_ne : ∀ᵐ p ∂ν, M *ᵥ p.rep ≠ 0 := by
    rw [ae_iff]
    simpa [LinearMap.mem_ker, Matrix.mulVecLin_apply] using
      hnull (LinearMap.ker (Matrix.mulVecLin M)) hker_ne_top
  rw [ProbabilityMeasure.tendsto_iff_forall_integral_tendsto]
  intro f
  have hint_eq (N : Matrix (Fin d) (Fin d) ℝ) :
      ∫ x, f x ∂(projProb ν N : Measure (ℙ ℝ (Fin d → ℝ))) = ∫ p, f (projMap N p) ∂ν :=
    integral_map (measurable_projMap N).aemeasurable
      (BoundedContinuousFunction.integrable _ f).aestronglyMeasurable
  simp_rw [hint_eq]
  refine tendsto_integral_of_dominated_convergence (fun _ ↦ ‖f‖)
    (fun r ↦ (f.continuous.measurable.comp (measurable_projMap (Mseq r))).aestronglyMeasurable)
    (integrable_const ‖f‖)
    (fun r ↦ .of_forall fun p ↦ f.norm_coe_le_norm (projMap (Mseq r) p)) ?_
  filter_upwards [hae_ne] with p hp
  exact (f.continuous.tendsto _).comp (tendsto_projMap_of_mulVec_ne_zero hMseq hp)

private lemma continuous_projProb_mul {d : ℕ}
    {ν : Measure (ℙ ℝ (Fin d → ℝ))} [IsProbabilityMeasure ν]
    (hnull : ∀ V : Submodule ℝ (Fin d → ℝ), V ≠ ⊤ → ν {p | p.rep ∈ V} = 0)
    {A : Matrix (Fin d) (Fin d) ℝ} (hA : A ≠ 0) :
    Continuous (fun g : Matrix.GeneralLinearGroup (Fin d) ℝ ↦
      projProb ν (A * (g : Matrix (Fin d) (Fin d) ℝ))) := by
  have : FirstCountableTopology (Matrix.GeneralLinearGroup (Fin d) ℝ) :=
    (IsOpenUnits.isOpenEmbedding_unitsVal
      (M := Matrix (Fin d) (Fin d) ℝ)).isEmbedding.firstCountableTopology
  rw [continuous_iff_seqContinuous]
  intro gseq g hg
  have hAg : A * (g : Matrix (Fin d) (Fin d) ℝ) ≠ 0 := fun h0 ↦ hA <| by
    calc A = (A * (g : Matrix (Fin d) (Fin d) ℝ)) * (↑(g⁻¹) : Matrix (Fin d) (Fin d) ℝ) := by
          rw [mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.mul_one]
      _ = 0 := by rw [h0, zero_mul]
  exact tendsto_projProb_of_tendsto hnull hAg
    (tendsto_const_nhds.mul ((Units.continuous_val.tendsto g).comp hg))

private lemma eq_dirac_of_mem_range {d : ℕ}
    {ν : Measure (ℙ ℝ (Fin d → ℝ))} [IsProbabilityMeasure ν]
    (hnull : ∀ V : Submodule ℝ (Fin d → ℝ), V ≠ ⊤ → ν {p | p.rep ∈ V} = 0)
    {A : Matrix (Fin d) (Fin d) ℝ}
    {ξ : ProbabilityMeasure (ℙ ℝ (Fin d → ℝ))}
    {U : Set (Matrix.GeneralLinearGroup (Fin d) ℝ)} (hU_open : IsOpen U)
    {W₀ : Matrix.GeneralLinearGroup (Fin d) ℝ} (hW₀ : W₀ ∈ U)
    (hU_eq : ∀ g ∈ U, projProb ν (A * (g : Matrix (Fin d) (Fin d) ℝ)) = ξ)
    {u : Fin d → ℝ} (hu_range : u ∈ LinearMap.range (Matrix.mulVecLin A)) (hu : u ≠ 0) :
    (ξ : Measure (ℙ ℝ (Fin d → ℝ))) = Measure.dirac (Projectivization.mk ℝ u hu) := by
  let G := Matrix.GeneralLinearGroup (Fin d) ℝ
  let X := ℙ ℝ (Fin d → ℝ)
  let B₀ : Matrix (Fin d) (Fin d) ℝ := A * (W₀ : Matrix (Fin d) (Fin d) ℝ)
  obtain ⟨xA, hxA⟩ := LinearMap.mem_range.mp hu_range
  let x₀ : Fin d → ℝ := (↑(W₀⁻¹) : Matrix (Fin d) (Fin d) ℝ) *ᵥ xA
  have hx₀ : B₀ *ᵥ x₀ = u := by
    calc B₀ *ᵥ x₀
        = (A * (W₀ : Matrix (Fin d) (Fin d) ℝ)) *ᵥ
            ((↑(W₀⁻¹) : Matrix (Fin d) (Fin d) ℝ) *ᵥ xA) := rfl
      _ = ((A * (W₀ : Matrix (Fin d) (Fin d) ℝ)) *
            (↑(W₀⁻¹) : Matrix (Fin d) (Fin d) ℝ)) *ᵥ xA := by
          rw [Matrix.mulVec_mulVec]
      _ = (A * ((W₀ : Matrix (Fin d) (Fin d) ℝ) * (↑(W₀⁻¹) : Matrix (Fin d) (Fin d) ℝ))) *ᵥ
            xA := by
          rw [mul_assoc]
      _ = u := by rw [← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.mul_one]; exact hxA
  obtain ⟨i₀, hi₀⟩ : ∃ i₀ : Fin d, u i₀ ≠ 0 := Function.ne_iff.mp hu
  let EP : Matrix (Fin d) (Fin d) ℝ := Matrix.of fun i j ↦ if j = i₀ then (u i₀)⁻¹ * u i else 0
  let EQ : Matrix (Fin d) (Fin d) ℝ := Matrix.of fun i j ↦ ((u i₀)⁻¹ * B₀ i₀ j) * x₀ i
  have hEP_vec (v : Fin d → ℝ) : EP *ᵥ v = ((u i₀)⁻¹ * v i₀) • u := by
    ext i
    simp only [EP, Matrix.mulVec, dotProduct, Matrix.of_apply, ite_mul, zero_mul,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Pi.smul_apply, smul_eq_mul]
    ring
  have hEP_u : EP *ᵥ u = u := by rw [hEP_vec, inv_mul_cancel₀ hi₀, one_smul]
  have hEQ_vec (x : Fin d → ℝ) : EQ *ᵥ x = ((u i₀)⁻¹ * (B₀ *ᵥ x) i₀) • x₀ := by
    ext i
    simp only [EQ, Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.smul_apply, smul_eq_mul,
      Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  have hidem_mul (a b : ℝ) (hab : a + b + a * b = 0) : (1 + a • EP) * (1 + b • EP) = 1 := by
    apply Matrix.mulVec_injective; funext v
    rw [← Matrix.mulVec_mulVec, Matrix.one_mulVec]
    simp only [Matrix.add_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec,
      Matrix.mulVec_add, Matrix.mulVec_smul, hEP_vec v, hEP_u]
    ext i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    linear_combination ((u i₀)⁻¹ * v i₀ * u i) * hab
  have hopen_valU : IsOpen ((Units.val : G → Matrix (Fin d) (Fin d) ℝ) '' U) :=
    (IsOpenUnits.isOpenEmbedding_unitsVal (M := Matrix (Fin d) (Fin d) ℝ)).isOpenMap U hU_open
  let γ : ℝ → Matrix (Fin d) (Fin d) ℝ :=
    fun δ ↦ (W₀ : Matrix (Fin d) (Fin d) ℝ) * (1 + δ • EQ)
  have hγ_cont : Continuous γ :=
    continuous_const.mul (continuous_const.add (continuous_id.smul continuous_const))
  have hγ0 : γ 0 ∈ (Units.val : G → Matrix (Fin d) (Fin d) ℝ) '' U := ⟨W₀, hW₀, by simp [γ]⟩
  obtain ⟨ε, hε_pos, hball⟩ :=
    Metric.mem_nhds_iff.mp ((hopen_valU.preimage hγ_cont).mem_nhds hγ0)
  let δ : ℝ := ε / 2
  have hδ_pos : 0 < δ := half_pos hε_pos
  have hδ_mem : δ ∈ Metric.ball (0 : ℝ) ε := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hδ_pos]; exact half_lt_self hε_pos
  obtain ⟨W₁, hW₁U, hW₁_val⟩ := hball hδ_mem
  let Qδ : G := W₀⁻¹ * W₁
  have hQδ_val : (Qδ : Matrix (Fin d) (Fin d) ℝ) = 1 + δ • EQ := by
    calc (Qδ : Matrix (Fin d) (Fin d) ℝ)
        = (↑(W₀⁻¹) : Matrix (Fin d) (Fin d) ℝ) * γ δ := by rw [← hW₁_val]; rfl
      _ = 1 + δ • EQ := by
          simp only [γ, ← mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul]
  have hW₀Qδ_mem : W₀ * Qδ ∈ U := by simpa [Qδ, mul_assoc] using hW₁U
  have h1δ_ne : 1 + δ ≠ 0 := by linarith
  let cinv : ℝ := -(δ / (1 + δ))
  have hscalar_cancel : δ + cinv + δ * cinv = 0 := by simp only [cinv]; field_simp; ring
  let Dδ : G := ⟨1 + δ • EP, 1 + cinv • EP, hidem_mul δ cinv hscalar_cancel,
    hidem_mul cinv δ (by linarith [mul_comm δ cinv, hscalar_cancel])⟩
  have hcomm_B₀ : (Dδ : Matrix (Fin d) (Fin d) ℝ) * B₀ = B₀ * (Qδ : Matrix (Fin d) (Fin d) ℝ) := by
    apply Matrix.mulVec_injective; funext x
    have hDδ_val : (Dδ : Matrix (Fin d) (Fin d) ℝ) = 1 + δ • EP := rfl
    calc ((Dδ : Matrix (Fin d) (Fin d) ℝ) * B₀) *ᵥ x
        = (1 + δ • EP) *ᵥ (B₀ *ᵥ x) := by rw [← Matrix.mulVec_mulVec, hDδ_val]
      _ = B₀ *ᵥ x + δ • (EP *ᵥ (B₀ *ᵥ x)) := by
          rw [Matrix.add_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec]
      _ = B₀ *ᵥ x + δ • (((u i₀)⁻¹ * (B₀ *ᵥ x) i₀) • u) := by rw [hEP_vec (B₀ *ᵥ x)]
      _ = B₀ *ᵥ x + δ • (((u i₀)⁻¹ * (B₀ *ᵥ x) i₀) • (B₀ *ᵥ x₀)) := by rw [hx₀]
      _ = B₀ *ᵥ (x + δ • (((u i₀)⁻¹ * (B₀ *ᵥ x) i₀) • x₀)) := by
          simp only [Matrix.mulVec_add, Matrix.mulVec_smul]
      _ = (B₀ * (Qδ : Matrix (Fin d) (Fin d) ℝ)) *ᵥ x := by
          rw [hQδ_val, ← Matrix.mulVec_mulVec (M := B₀), Matrix.add_mulVec,
            Matrix.one_mulVec, Matrix.smul_mulVec, hEQ_vec x]
  have hξ_B₀ : projProb ν B₀ = ξ := hU_eq W₀ hW₀
  have hξ_DB₀ : projProb ν ((Dδ : Matrix (Fin d) (Fin d) ℝ) * B₀) = ξ := by
    have h1 := hU_eq (W₀ * Qδ) hW₀Qδ_mem
    have hmulA : A * (↑(W₀ * Qδ) : Matrix (Fin d) (Fin d) ℝ) =
        (Dδ : Matrix (Fin d) (Fin d) ℝ) * B₀ := by
      rw [Units.val_mul, ← mul_assoc, ← hcomm_B₀]
    rwa [hmulA] at h1
  have hB₀_ne : B₀ ≠ 0 := fun h0 ↦ hu (by rw [← hx₀, h0, Matrix.zero_mulVec])
  have hae_B₀_ne : ∀ᵐ q ∂ν, B₀ *ᵥ q.rep ≠ 0 := by
    have hker_ne : LinearMap.ker (Matrix.mulVecLin B₀) ≠ ⊤ := by
      obtain ⟨v, hv⟩ := exists_mulVec_ne_zero_of_ne_zero hB₀_ne
      exact fun htop ↦ hv (LinearMap.mem_ker.mp (htop.symm ▸ Submodule.mem_top))
    rw [ae_iff]
    simpa [LinearMap.mem_ker, Matrix.mulVecLin_apply] using
      hnull (LinearMap.ker (Matrix.mulVecLin B₀)) hker_ne
  have hξ_inv : (ξ : Measure X).map (fun p : X ↦ Dδ • p) = (ξ : Measure X) := by
    have h1 : (ξ : Measure X) = ν.map (projMap B₀) :=
      congrArg ProbabilityMeasure.toMeasure hξ_B₀.symm
    have h2 : (ξ : Measure X) = ν.map (projMap ((Dδ : Matrix (Fin d) (Fin d) ℝ) * B₀)) :=
      congrArg ProbabilityMeasure.toMeasure hξ_DB₀.symm
    conv_lhs => rw [h1]
    conv_rhs => rw [h2]
    rw [Measure.map_map (continuous_const_smul Dδ).measurable (measurable_projMap B₀)]
    refine Measure.map_congr ?_
    filter_upwards [hae_B₀_ne] with q hq
    exact (projMap_gl_mul_of_ne_zero Dδ B₀ hq).symm
  have hξ_pow (k : ℕ) : (ξ : Measure X).map (fun p : X ↦ (Dδ ^ k) • p) = (ξ : Measure X) := by
    induction k with
    | zero => simp [one_smul]
    | succ k ih =>
      have hfn : (fun p : X ↦ (Dδ ^ (k + 1)) • p) =
          (fun p : X ↦ (Dδ ^ k) • p) ∘ (fun p : X ↦ Dδ • p) := by
        ext p; simp [pow_succ, mul_smul]
      rw [hfn, ← Measure.map_map (continuous_const_smul _).measurable
        (continuous_const_smul _).measurable, hξ_inv, ih]
  have hDpow_act (k : ℕ) (c : ℝ) {y : Fin d → ℝ} (hy0 : y i₀ = 0) :
      ((↑(Dδ ^ k) : Matrix (Fin d) (Fin d) ℝ) *ᵥ (c • u + y)) =
        ((1 + δ) ^ k * c) • u + y := by
    have hEP_y : EP *ᵥ y = 0 := by rw [hEP_vec, hy0, mul_zero, zero_smul]
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', Units.val_mul, ← Matrix.mulVec_mulVec, ih]
      change (1 + δ • EP) *ᵥ (((1 + δ) ^ k * c) • u + y) = _
      simp only [Matrix.add_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec,
        Matrix.mulVec_add, Matrix.mulVec_smul, hEP_u, hEP_y, smul_zero, add_zero]
      rw [smul_add, smul_smul]
      have hsc : ((1 + δ) ^ k * c) • u + (δ * ((1 + δ) ^ k * c)) • u =
          ((1 + δ) ^ (k + 1) * c) • u := by rw [← add_smul]; congr 1; ring
      ext i
      have hsci := congrFun hsc i
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hsci ⊢
      linarith
  let φ_i₀ : (Fin d → ℝ) →ₗ[ℝ] ℝ := (LinearMap.proj i₀).comp (Matrix.mulVecLin B₀)
  let Vbad : Submodule ℝ (Fin d → ℝ) := LinearMap.ker φ_i₀
  have hVbad_ne : Vbad ≠ ⊤ := fun htop ↦ hi₀ <| by
    have hmem : x₀ ∈ Vbad := htop.symm ▸ Submodule.mem_top
    simpa [Vbad, φ_i₀, hx₀] using hmem
  have hae_good : ∀ᵐ q ∂ν, (B₀ *ᵥ q.rep) i₀ ≠ 0 := by
    rw [ae_iff]; simpa [Vbad, φ_i₀] using hnull Vbad hVbad_ne
  have htend_dirac : ∀ᵐ q ∂ν,
      Tendsto (fun k : ℕ ↦ (Dδ ^ k) • projMap B₀ q) atTop
        (𝓝 (Projectivization.mk ℝ u hu)) := by
    filter_upwards [hae_good, hae_B₀_ne] with q hq_good hq_B₀
    let c : ℝ := (u i₀)⁻¹ * (B₀ *ᵥ q.rep) i₀
    have hc_ne : c ≠ 0 := mul_ne_zero (inv_ne_zero hi₀) hq_good
    let y : Fin d → ℝ := B₀ *ᵥ q.rep - c • u
    have hy0 : y i₀ = 0 := by
      simp only [y, c, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      rw [mul_right_comm, inv_mul_cancel₀ hi₀, one_mul, sub_self]
    have hB₀q_decomp : B₀ *ᵥ q.rep = c • u + y := by simp [y]
    have hscale_tend : Tendsto (fun k : ℕ ↦ ((1 + δ) ^ k * c)⁻¹) atTop (𝓝 0) := by
      have hinv : Tendsto (fun k : ℕ ↦ ((1 + δ) ^ k)⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp (tendsto_pow_atTop_atTop_of_one_lt (by linarith))
      simpa only [mul_inv, zero_mul] using hinv.mul_const c⁻¹
    have hw_tend : Tendsto (fun k : ℕ ↦ u + ((1 + δ) ^ k * c)⁻¹ • y) atTop (𝓝 u) := by
      simpa only [zero_smul, add_zero] using tendsto_const_nhds.add (hscale_tend.smul_const y)
    have hne_ev : ∀ᶠ k : ℕ in atTop, u + ((1 + δ) ^ k * c)⁻¹ • y ≠ 0 :=
      hw_tend.eventually (isOpen_ne.mem_nhds hu)
    classical
    let vseq : ℕ → {v : Fin d → ℝ // v ≠ 0} := fun k ↦
      if hk : u + ((1 + δ) ^ k * c)⁻¹ • y = 0 then ⟨u, hu⟩
      else ⟨u + ((1 + δ) ^ k * c)⁻¹ • y, hk⟩
    have hv_val : Tendsto (fun k ↦ (vseq k : Fin d → ℝ)) atTop (𝓝 u) := by
      refine hw_tend.congr' ?_
      filter_upwards [hne_ev] with k hk
      dsimp only [vseq]; split_ifs with hbad
      · exact absurd hbad hk
      · rfl
    have hmk_tend :=
      ((@Projectivization.continuous_mk' ℝ (Fin d → ℝ) _ _ _).tendsto ⟨u, hu⟩).comp
        (tendsto_subtype_rng.mpr hv_val)
    refine hmk_tend.congr' ?_
    filter_upwards [hne_ev] with k hk
    have h1δk_ne : (1 + δ) ^ k * c ≠ 0 := mul_ne_zero (pow_ne_zero k (by linarith)) hc_ne
    have hp_mk : projMap B₀ q = Projectivization.mk ℝ (B₀ *ᵥ q.rep) hq_B₀ := by
      simp only [projMap]; split_ifs with h0
      · exact absurd h0 hq_B₀
      · rfl
    dsimp only [Function.comp_def, vseq]
    split_ifs with hbad
    · exact absurd hbad hk
    · rw [Projectivization.mk'_eq_mk, hp_mk, Projectivization.smul_mk,
        Projectivization.mk_eq_mk_iff]
      refine ⟨Units.mk0 ((1 + δ) ^ k * c)⁻¹ (inv_ne_zero h1δk_ne), ?_⟩
      have hsmul_eq : (Dδ ^ k) • (B₀ *ᵥ q.rep) = ((1 + δ) ^ k * c) • u + y := by
        change ((↑(Dδ ^ k) : Matrix (Fin d) (Fin d) ℝ) *ᵥ (B₀ *ᵥ q.rep)) = _
        rw [hB₀q_decomp]; exact hDpow_act k c hy0
      dsimp only [Subtype.coe_mk]
      rw [Units.smul_def, Units.val_mk0, hsmul_eq, smul_add, inv_smul_smul₀ h1δk_ne]
  apply ext_of_forall_integral_eq_of_IsFiniteMeasure
  intro f
  have hconst_k (k : ℕ) : ∫ p, f p ∂(ξ : Measure X) = ∫ q, f ((Dδ ^ k) • projMap B₀ q) ∂ν := by
    have h1 : (ξ : Measure X) = ν.map (projMap B₀) :=
      congrArg ProbabilityMeasure.toMeasure hξ_B₀.symm
    conv_lhs => rw [← hξ_pow k]
    rw [integral_map (continuous_const_smul (Dδ ^ k)).measurable.aemeasurable
      (BoundedContinuousFunction.integrable _ f).aestronglyMeasurable, h1]
    exact integral_map (measurable_projMap B₀).aemeasurable
      ((f.continuous.comp (continuous_const_smul (Dδ ^ k))).measurable.aestronglyMeasurable)
  have hlim : Tendsto (fun k : ℕ ↦ ∫ q, f ((Dδ ^ k) • projMap B₀ q) ∂ν)
      atTop (𝓝 (∫ _, f (Projectivization.mk ℝ u hu) ∂ν)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ ‖f‖)
      (fun k ↦ ((f.continuous.comp (continuous_const_smul (Dδ ^ k))).measurable.comp
        (measurable_projMap B₀)).aestronglyMeasurable)
      (integrable_const ‖f‖) (fun k ↦ .of_forall fun q ↦ f.norm_coe_le_norm _) ?_
    filter_upwards [htend_dirac] with q hq
    exact (f.continuous.tendsto _).comp hq
  simp_rw [← hconst_k] at hlim
  rw [tendsto_nhds_unique tendsto_const_nhds hlim, integral_const, probReal_univ, one_smul,
    integral_dirac]

end ProjectiveQuasiMapAndDiracContraction

/-! ### 2. Furstenberg Reverse Martingale Contraction and Unique Stationarity -/

section ReverseMartingaleAndUniqueStationarity

private instance instFirstCountableGL (d : ℕ) :
    FirstCountableTopology (Matrix.GeneralLinearGroup (Fin d) ℝ) :=
  (IsOpenUnits.isOpenEmbedding_unitsVal
    (M := Matrix (Fin d) (Fin d) ℝ)).isEmbedding.firstCountableTopology

private instance instSecondCountableGL (d : ℕ) :
    SecondCountableTopology (Matrix.GeneralLinearGroup (Fin d) ℝ) :=
  (IsOpenUnits.isOpenEmbedding_unitsVal
    (M := Matrix (Fin d) (Fin d) ℝ)).isEmbedding.secondCountableTopology

private instance instMeasurableMul₂GL (d : ℕ) :
    MeasurableMul₂ (Matrix.GeneralLinearGroup (Fin d) ℝ) :=
  ContinuousMul.measurableMul₂

private def finRightProd {G : Type*} [Monoid G] : ∀ n : ℕ, (Finset.range n → G) → G
  | 0, _ => 1
  | n + 1, u =>
    finRightProd n (Finset.restrict₂ (π := fun _ ↦ G) (Finset.range_mono n.le_succ) u) *
      u ⟨n, Finset.mem_range.mpr n.lt_succ_self⟩

private lemma measurable_finRightProd {G : Type*} [Monoid G] [MeasurableSpace G]
    [MeasurableMul₂ G] : ∀ n : ℕ, Measurable (finRightProd (G := G) n)
  | 0 => measurable_const
  | n + 1 =>
    ((measurable_finRightProd n).comp
      (Finset.measurable_restrict₂ (X := fun _ ↦ G) (Finset.range_mono n.le_succ))).mul
      (measurable_pi_apply (⟨n, Finset.mem_range.mpr n.lt_succ_self⟩ : Finset.range (n + 1)))

private def rightProd {G : Type*} [Monoid G] (ω : ℕ → G) : ℕ → G
  | 0 => 1
  | n + 1 => rightProd ω n * ω n

private lemma finRightProd_restrict {G : Type*} [Monoid G] (ω : ℕ → G) :
    ∀ n : ℕ, finRightProd n (Finset.restrict (Finset.range n) ω) = rightProd ω n
  | 0 => rfl
  | n + 1 => congrArg (· * ω n) (finRightProd_restrict ω n)

private lemma measurable_rightProd {G : Type*} [Monoid G] [MeasurableSpace G]
    [MeasurableMul₂ G] (n : ℕ) : Measurable (fun ω : ℕ → G ↦ rightProd ω n) := by
  have heq : (fun ω : ℕ → G ↦ rightProd ω n) =
      finRightProd n ∘ Finset.restrict (Finset.range n) :=
    funext fun ω ↦ (finRightProd_restrict ω n).symm
  rw [heq]
  exact (measurable_finRightProd n).comp (Finset.measurable_restrict _)

private def coordFiltration (G : Type*) [MeasurableSpace G] :
    Filtration ℕ (inferInstance : MeasurableSpace (ℕ → G)) where
  seq n := MeasurableSpace.comap (Finset.restrict (Finset.range n)) inferInstance
  mono' m n hmn := by
    dsimp only
    have hcomp : (Finset.restrict (Finset.range m) : (ℕ → G) → _) =
        Finset.restrict₂ (π := fun _ ↦ G) (Finset.range_mono hmn) ∘
          Finset.restrict (Finset.range n) := rfl
    rw [hcomp, ← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono
      (Finset.measurable_restrict₂ (X := fun _ ↦ G) (Finset.range_mono hmn)).comap_le
  le' n := (Finset.measurable_restrict (Finset.range n)).comap_le

private lemma map_restrict_prod_eval_infinitePi {G : Type*} [MeasurableSpace G]
    (μ : Measure G) [IsProbabilityMeasure μ] (n : ℕ) :
    (Measure.infinitePi (fun _ : ℕ ↦ μ)).map
      (fun ω : ℕ → G ↦ (Finset.restrict (Finset.range n) ω, ω n)) =
      (Measure.pi fun _ : Finset.range n ↦ μ).prod μ := by
  let P := Measure.infinitePi (fun _ : ℕ ↦ μ)
  have hi := iIndepFun_infinitePi (P := fun _ : ℕ ↦ μ) (X := fun _ (g : G) ↦ g)
    (fun _ ↦ measurable_id)
  have hdisj : Disjoint (Finset.range n) ({n} : Finset ℕ) :=
    Finset.disjoint_singleton_right.mpr (by simp)
  have hind0 := hi.indepFun_finset (Finset.range n) ({n} : Finset ℕ) hdisj
    (fun _ ↦ measurable_pi_apply _)
  let singleProj : (({n} : Finset ℕ) → G) → G := fun v ↦ v ⟨n, Finset.mem_singleton_self n⟩
  have hind : IndepFun (Finset.restrict (Finset.range n)) (fun ω : ℕ → G ↦ ω n) P :=
    hind0.comp measurable_id
      (measurable_pi_apply (⟨n, Finset.mem_singleton_self n⟩ : ({n} : Finset ℕ)) :
        Measurable singleProj)
  rw [hind.map_prod_eq_prod_map_map (Finset.measurable_restrict _).aemeasurable
    (measurable_pi_apply n).aemeasurable, Measure.infinitePi_map_restrict,
    Measure.infinitePi_map_eval]

private lemma map_restrict_prod_pair_infinitePi {G : Type*} [MeasurableSpace G]
    (μ : Measure G) [IsProbabilityMeasure μ] (n : ℕ) :
    (Measure.infinitePi (fun _ : ℕ ↦ μ)).map
      (fun ω : ℕ → G ↦ (Finset.restrict (Finset.range n) ω, (ω n, ω (n + 1)))) =
      (Measure.pi fun _ : Finset.range n ↦ μ).prod (μ.prod μ) := by
  let P := Measure.infinitePi (fun _ : ℕ ↦ μ)
  have hi := iIndepFun_infinitePi (P := fun _ : ℕ ↦ μ) (X := fun _ (g : G) ↦ g)
    (fun _ ↦ measurable_id)
  have hdisj : Disjoint (Finset.range n) ({n, n + 1} : Finset ℕ) := by
    rw [Finset.disjoint_left]
    intro k hk hpair
    simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_singleton] at hk hpair; omega
  have hind0 := hi.indepFun_finset (Finset.range n) ({n, n + 1} : Finset ℕ) hdisj
    (fun _ ↦ measurable_pi_apply _)
  let pairProj : (({n, n + 1} : Finset ℕ) → G) → G × G := fun v ↦
    (v ⟨n, by simp⟩, v ⟨n + 1, by simp⟩)
  have hind : IndepFun (Finset.restrict (Finset.range n))
      (fun ω : ℕ → G ↦ (ω n, ω (n + 1))) P :=
    hind0.comp measurable_id ((measurable_pi_apply _).prodMk (measurable_pi_apply _) :
      Measurable pairProj)
  rw [hind.map_prod_eq_prod_map_map (Finset.measurable_restrict _).aemeasurable
    ((measurable_pi_apply n).prodMk (measurable_pi_apply (n + 1))).aemeasurable,
    Measure.infinitePi_map_restrict,
    Measure.infinitePi_map_eval_prod (Nat.ne_of_lt n.lt_succ_self)]

private lemma continuous_integral_smul {G X : Type*} [TopologicalSpace G] [FirstCountableTopology G]
    [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    [SMul G X] [ContinuousSMul G X]
    (ν : Measure X) [IsProbabilityMeasure ν] (f : C(X, ℝ)) :
    Continuous (fun g : G ↦ ∫ x, f (g • x) ∂ν) := by
  let fb : X →ᵇ ℝ := BoundedContinuousFunction.mkOfCompact f
  rw [continuous_iff_seqContinuous]
  intro gseq g hg
  refine tendsto_integral_of_dominated_convergence (fun _ ↦ ‖fb‖)
    (fun r ↦ (f.continuous.comp (continuous_const_smul (gseq r))).aestronglyMeasurable)
    (integrable_const ‖fb‖) (fun r ↦ .of_forall fun x ↦ fb.norm_coe_le_norm ((gseq r) • x))
    (.of_forall fun x ↦ (f.continuous.tendsto (g • x)).comp (hg.smul_const x))

private def rightWalkMartingale {G X : Type*} [Monoid G] [TopologicalSpace X] [MeasurableSpace X]
    [SMul G X] (ν : Measure X) (f : C(X, ℝ)) (n : ℕ) (ω : ℕ → G) : ℝ :=
  ∫ x, f (rightProd ω n • x) ∂ν

private lemma martingale_rightWalkMartingale {d : ℕ}
    {μ : Measure (Matrix.GeneralLinearGroup (Fin d) ℝ)} [IsProbabilityMeasure μ]
    {ν : Measure (ℙ ℝ (Fin d → ℝ))} [IsProbabilityMeasure ν]
    (hν : IsActionStationary μ ν) (f : C(ℙ ℝ (Fin d → ℝ), ℝ)) :
    Martingale (rightWalkMartingale ν f)
      (coordFiltration (Matrix.GeneralLinearGroup (Fin d) ℝ))
      (Measure.infinitePi (fun _ : ℕ ↦ μ)) := by
  let G := Matrix.GeneralLinearGroup (Fin d) ℝ
  let X := ℙ ℝ (Fin d → ℝ)
  let P := Measure.infinitePi (fun _ : ℕ ↦ μ)
  let fb : X →ᵇ ℝ := BoundedContinuousFunction.mkOfCompact f
  let H : G → ℝ := fun g ↦ ∫ x, f (g • x) ∂ν
  have hH_cont : Continuous H := continuous_integral_smul ν f
  have hH_bdd (g : G) : ‖H g‖ ≤ ‖fb‖ := by
    calc ‖∫ x, f (g • x) ∂ν‖
        ≤ ∫ x, ‖f (g • x)‖ ∂ν := norm_integral_le_integral_norm _
      _ ≤ ∫ _, ‖fb‖ ∂ν := integral_mono_of_nonneg (.of_forall fun _ ↦ norm_nonneg _)
          (integrable_const ‖fb‖) (.of_forall fun x ↦ fb.norm_coe_le_norm (g • x))
      _ = ‖fb‖ := by rw [integral_const, probReal_univ, one_smul]
  have hadp : StronglyAdapted (coordFiltration G) (rightWalkMartingale ν f) := fun n ↦ by
    have heq_n : rightWalkMartingale ν f n =
        (fun u : Finset.range n → G ↦ H (finRightProd n u)) ∘ Finset.restrict (Finset.range n) :=
      funext fun ω ↦ by simp [rightWalkMartingale, H, finRightProd_restrict]
    rw [heq_n]
    exact ((hH_cont.measurable.comp (measurable_finRightProd n)).comp
      (measurable_iff_comap_le.mpr le_rfl)).stronglyMeasurable
  have hint (n : ℕ) : Integrable (rightWalkMartingale ν f n) P :=
    Integrable.of_bound ((hadp n).mono ((coordFiltration G).le n)).aestronglyMeasurable ‖fb‖
      (.of_forall fun ω ↦ hH_bdd (rightProd ω n))
  refine martingale_nat hadp hint fun n ↦ ?_
  have : SigmaFinite (P.trim ((coordFiltration G).le n)) :=
    (inferInstance : IsFiniteMeasure (P.trim ((coordFiltration G).le n))).toSigmaFinite
  refine ae_eq_condExp_of_forall_setIntegral_eq ((coordFiltration G).le n) (hint (n + 1))
    (fun s _ _ ↦ (hint n).integrableOn) ?_ ((hadp n).aestronglyMeasurable)
  rintro s ⟨A, hA_meas, rfl⟩ _
  let Pn : Measure (Finset.range n → G) := Measure.pi fun _ : Finset.range n ↦ μ
  have hstep_H (g₀ : G) : ∫ g, H (g₀ * g) ∂μ = H g₀ := by
    have hfg_cont : Continuous (fun x : X ↦ f (g₀ • x)) :=
      f.continuous.comp (continuous_const_smul g₀)
    have hint_prod : Integrable (fun q : G × X ↦ f (g₀ • (q.1 • q.2))) (μ.prod ν) :=
      Integrable.of_bound (hfg_cont.comp continuous_smul).measurable.aestronglyMeasurable ‖fb‖
        (.of_forall fun _ ↦ fb.norm_coe_le_norm _)
    calc ∫ g, H (g₀ * g) ∂μ
        = ∫ g, (∫ x, f (g₀ • (g • x)) ∂ν) ∂μ := by simp_rw [H, mul_smul]
      _ = ∫ q : G × X, f (g₀ • (q.1 • q.2)) ∂(μ.prod ν) := (integral_prod _ hint_prod).symm
      _ = ∫ y, f (g₀ • y) ∂(actionConv μ ν) :=
          (integral_actionConv
            (BoundedContinuousFunction.mkOfCompact ⟨_, hfg_cont⟩ |>
              BoundedContinuousFunction.integrable _).aestronglyMeasurable).symm
      _ = H g₀ := by rw [isActionStationary_iff.mp hν]
  have h1m : Measurable (fun q : (Finset.range n → G) × G ↦ H (finRightProd n q.1 * q.2)) :=
    hH_cont.measurable.comp (((measurable_finRightProd n).comp measurable_fst).mul measurable_snd)
  have h1 : ∫ ω in Finset.restrict (Finset.range n) ⁻¹' A,
      rightWalkMartingale ν f (n + 1) ω ∂P =
      ∫ q : (Finset.range n → G) × G,
        A.indicator (fun u ↦ H (finRightProd n u * q.2)) q.1 ∂(Pn.prod μ) := by
    rw [← integral_indicator ((Finset.measurable_restrict _) hA_meas),
      ← map_restrict_prod_eval_infinitePi μ n,
      integral_map ((Finset.measurable_restrict _).prodMk (measurable_pi_apply n)).aemeasurable
        (h1m.indicator (hA_meas.preimage measurable_fst)).aestronglyMeasurable]
    refine integral_congr_ae (.of_forall fun ω ↦ ?_)
    by_cases hω : Finset.restrict (Finset.range n) ω ∈ A
    · have hω' : ω ∈ Finset.restrict (Finset.range n) ⁻¹' A := hω
      simp [hω, hω', rightWalkMartingale, rightProd, finRightProd_restrict, H]
    · have hω' : ω ∉ Finset.restrict (Finset.range n) ⁻¹' A := hω
      simp [hω, hω']
  have h2 : ∫ ω in Finset.restrict (Finset.range n) ⁻¹' A,
      rightWalkMartingale ν f n ω ∂P =
      ∫ u : Finset.range n → G, A.indicator (fun u ↦ H (finRightProd n u)) u ∂Pn := by
    rw [← integral_indicator ((Finset.measurable_restrict _) hA_meas)]
    have hmap2 : P.map (Finset.restrict (Finset.range n)) = Pn :=
      Measure.infinitePi_map_restrict (fun _ : ℕ ↦ μ)
    rw [← hmap2, integral_map (Finset.measurable_restrict _).aemeasurable
        ((hH_cont.measurable.comp (measurable_finRightProd n)).indicator hA_meas
          ).aestronglyMeasurable]
    refine integral_congr_ae (.of_forall fun ω ↦ ?_)
    by_cases hω : Finset.restrict (Finset.range n) ω ∈ A
    · have hω' : ω ∈ Finset.restrict (Finset.range n) ⁻¹' A := hω
      simp [hω, hω', rightWalkMartingale, finRightProd_restrict, H]
    · have hω' : ω ∉ Finset.restrict (Finset.range n) ⁻¹' A := hω
      simp [hω, hω']
  rw [h2, h1]
  have hint_ind : Integrable (fun q : (Finset.range n → G) × G ↦
      A.indicator (fun u ↦ H (finRightProd n u * q.2)) q.1) (Pn.prod μ) := by
    refine Integrable.of_bound
      (h1m.indicator (hA_meas.preimage measurable_fst)).aestronglyMeasurable ‖fb‖
      (.of_forall fun q ↦ ?_)
    by_cases hq : q.1 ∈ A
    · rw [indicator_of_mem hq]; exact hH_bdd _
    · simp [hq]
  rw [integral_prod _ hint_ind]
  refine integral_congr_ae (.of_forall fun u ↦ ?_)
  by_cases hu : u ∈ A
  · simp only [indicator_of_mem hu]; exact (hstep_H (finRightProd n u)).symm
  · simp [hu]

private lemma tendsto_probMeasure_of_dense_continuousMap {X : Type*}
    [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    {fseq : ℕ → C(X, ℝ)} (hdense : DenseRange fseq)
    {ρseq : ℕ → ProbabilityMeasure X} {ξ : ProbabilityMeasure X}
    (htend : ∀ k : ℕ, Tendsto (fun j ↦ ∫ x, fseq k x ∂(ρseq j : Measure X))
      atTop (𝓝 (∫ x, fseq k x ∂(ξ : Measure X)))) :
    Tendsto ρseq atTop (𝓝 ξ) := by
  rw [ProbabilityMeasure.tendsto_iff_forall_integral_tendsto]
  intro f
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hε3 : 0 < ε / 3 := by linarith
  obtain ⟨k, hk_dist⟩ := Metric.mem_closure_range_iff.mp (hdense f.toContinuousMap) (ε / 3) hε3
  have hsup (x : X) : |f x - fseq k x| ≤ ε / 3 := by
    have hd : dist f (BoundedContinuousFunction.mkOfCompact (fseq k)) < ε / 3 := by
      have hf_eq : f = BoundedContinuousFunction.mkOfCompact f.toContinuousMap := by ext y; rfl
      rw [hf_eq, BoundedContinuousFunction.dist_mkOfCompact]; exact hk_dist
    rw [dist_eq_norm] at hd
    exact ((f - BoundedContinuousFunction.mkOfCompact (fseq k)).norm_coe_le_norm x).trans hd.le
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp (htend k)) (ε / 3) hε3
  refine ⟨N, fun j hj ↦ ?_⟩
  rw [Real.dist_eq]
  have hbd_ρ (μ' : Measure X) [IsProbabilityMeasure μ'] :
      |(∫ x, f x ∂μ') - ∫ x, fseq k x ∂μ'| ≤ ε / 3 := by
    have hfk_eq : (fun x ↦ fseq k x) = (BoundedContinuousFunction.mkOfCompact (fseq k)) := rfl
    rw [hfk_eq, ← integral_sub (BoundedContinuousFunction.integrable _ f)
      (BoundedContinuousFunction.integrable _ (BoundedContinuousFunction.mkOfCompact (fseq k))),
      ← Real.norm_eq_abs]
    calc ‖∫ x, (f x - BoundedContinuousFunction.mkOfCompact (fseq k) x) ∂μ'‖
        ≤ ∫ x, ‖f x - BoundedContinuousFunction.mkOfCompact (fseq k) x‖ ∂μ' :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ _, (ε / 3) ∂μ' := integral_mono_of_nonneg (.of_forall fun _ ↦ norm_nonneg _)
          (integrable_const _) (.of_forall fun x ↦ by
            change |f x - fseq k x| ≤ ε / 3; exact hsup x)
      _ = ε / 3 := by rw [integral_const, probReal_univ, one_smul]
  have hmid : |(∫ x, fseq k x ∂(ρseq j : Measure X)) - ∫ x, fseq k x ∂(ξ : Measure X)| <
      ε / 3 := by simpa [Real.dist_eq] using hN j hj
  have hb1 := hbd_ρ (ρseq j : Measure X)
  have hb2 := hbd_ρ (ξ : Measure X)
  have hsplit : (∫ x, f x ∂(ρseq j : Measure X)) - ∫ x, f x ∂(ξ : Measure X) =
      ((∫ x, f x ∂(ρseq j : Measure X)) - ∫ x, fseq k x ∂(ρseq j : Measure X)) +
      ((∫ x, fseq k x ∂(ρseq j : Measure X)) - ∫ x, fseq k x ∂(ξ : Measure X)) -
      ((∫ x, f x ∂(ξ : Measure X)) - ∫ x, fseq k x ∂(ξ : Measure X)) := by ring
  rw [hsplit]
  linarith [abs_sub
    (((∫ x, f x ∂(ρseq j : Measure X)) - ∫ x, fseq k x ∂(ρseq j : Measure X)) +
      ((∫ x, fseq k x ∂(ρseq j : Measure X)) - ∫ x, fseq k x ∂(ξ : Measure X)))
    ((∫ x, f x ∂(ξ : Measure X)) - ∫ x, fseq k x ∂(ξ : Measure X)),
    abs_add_le
      ((∫ x, f x ∂(ρseq j : Measure X)) - ∫ x, fseq k x ∂(ρseq j : Measure X))
      ((∫ x, fseq k x ∂(ρseq j : Measure X)) - ∫ x, fseq k x ∂(ξ : Measure X))]

private def twoStepSqDiff {d : ℕ} (ν : Measure (ℙ ℝ (Fin d → ℝ)))
    (f : C(ℙ ℝ (Fin d → ℝ), ℝ)) (n : ℕ)
    (z : (ℕ → Matrix.GeneralLinearGroup (Fin d) ℝ) ×
      (Matrix.GeneralLinearGroup (Fin d) ℝ × Matrix.GeneralLinearGroup (Fin d) ℝ)) : ℝ :=
  ((∫ x, f ((rightProd z.1 n * (z.2.1 * z.2.2)) • x) ∂ν) - rightWalkMartingale ν f n z.1) ^ 2

private lemma measurable_twoStepSqDiff {d : ℕ} (ν : Measure (ℙ ℝ (Fin d → ℝ)))
    [IsProbabilityMeasure ν] (f : C(ℙ ℝ (Fin d → ℝ), ℝ)) (n : ℕ) :
    Measurable (twoStepSqDiff ν f n) := by
  have hH := continuous_integral_smul (G := Matrix.GeneralLinearGroup (Fin d) ℝ) ν f
  have hrp := measurable_rightProd (G := Matrix.GeneralLinearGroup (Fin d) ℝ) n
  exact ((hH.measurable.comp ((hrp.comp measurable_fst).mul (measurable_mul.comp measurable_snd))
    ).sub (hH.measurable.comp (hrp.comp measurable_fst))).pow_const 2

private lemma ae_martingale_and_twoStep_diff {d : ℕ}
    {μ : Measure (Matrix.GeneralLinearGroup (Fin d) ℝ)} [IsProbabilityMeasure μ]
    {ν : Measure (ℙ ℝ (Fin d → ℝ))} [IsProbabilityMeasure ν]
    (hν : IsActionStationary μ ν) (f : C(ℙ ℝ (Fin d → ℝ), ℝ)) :
    let P := Measure.infinitePi (fun _ : ℕ ↦ μ)
    (∀ᵐ ω ∂P, ∃ c : ℝ, Tendsto (fun n ↦ rightWalkMartingale ν f n ω) atTop (𝓝 c)) ∧
      Tendsto (fun n : ℕ ↦ ∫ z, twoStepSqDiff ν f n z ∂(P.prod (μ.prod μ))) atTop (𝓝 0) := by
  let G := Matrix.GeneralLinearGroup (Fin d) ℝ
  let X := ℙ ℝ (Fin d → ℝ)
  let P := Measure.infinitePi (fun _ : ℕ ↦ μ)
  let fb : X →ᵇ ℝ := BoundedContinuousFunction.mkOfCompact f
  let M := rightWalkMartingale (G := G) ν f
  have hMart : Martingale M (coordFiltration G) P := martingale_rightWalkMartingale hν f
  have hM_bdd (n : ℕ) (ω : ℕ → G) : ‖M n ω‖ ≤ ‖fb‖ := by
    calc ‖∫ x, f (rightProd ω n • x) ∂ν‖
        ≤ ∫ x, ‖f (rightProd ω n • x)‖ ∂ν := norm_integral_le_integral_norm _
      _ ≤ ∫ _, ‖fb‖ ∂ν := integral_mono_of_nonneg (.of_forall fun _ ↦ norm_nonneg _)
          (integrable_const ‖fb‖) (.of_forall fun _ ↦ fb.norm_coe_le_norm _)
      _ = ‖fb‖ := by rw [integral_const, probReal_univ, one_smul]
  have heLp (n : ℕ) : eLpNorm (M n) 1 P ≤ ENNReal.ofReal ‖fb‖ := by
    simpa using eLpNorm_le_of_ae_bound
      ((hMart.stronglyAdapted n).mono ((coordFiltration G).le n)).aestronglyMeasurable
      (ae_of_all P (hM_bdd n))
  have hae_conv := hMart.submartingale.ae_tendsto_limitProcess
    ((iSup_le heLp).trans_lt ENNReal.ofReal_lt_top)
  refine ⟨?_, ?_⟩
  · filter_upwards [hae_conv] with ω hω; exact ⟨_, hω⟩
  · let H : G → ℝ := fun g ↦ ∫ x, f (g • x) ∂ν
    have hH_cont : Continuous H := continuous_integral_smul ν f
    have heq_int (n : ℕ) :
        ∫ z, twoStepSqDiff ν f n z ∂(P.prod (μ.prod μ)) = ∫ ω, (M (n + 2) ω - M n ω) ^ 2 ∂P := by
      let Pn : Measure (Finset.range n → G) := Measure.pi fun _ : Finset.range n ↦ μ
      let Φ : (Finset.range n → G) × (G × G) → ℝ :=
        fun q ↦ (H (finRightProd n q.1 * (q.2.1 * q.2.2)) - H (finRightProd n q.1)) ^ 2
      have hΦ_meas : Measurable Φ :=
        ((hH_cont.measurable.comp (((measurable_finRightProd n).comp measurable_fst).mul
          (measurable_mul.comp measurable_snd))).sub
          (hH_cont.measurable.comp ((measurable_finRightProd n).comp measurable_fst))).pow_const 2
      have hmap1 : (P.prod (μ.prod μ)).map
          (Prod.map (Finset.restrict (Finset.range n)) id) =
          Pn.prod (μ.prod μ) := by
        rw [← Measure.map_prod_map P (μ.prod μ) (Finset.measurable_restrict (Finset.range n))
          measurable_id, Measure.infinitePi_map_restrict, Measure.map_id]
      have hlhs : ∫ z, twoStepSqDiff ν f n z ∂(P.prod (μ.prod μ)) =
          ∫ q, Φ q ∂(Pn.prod (μ.prod μ)) := by
        rw [← hmap1, integral_map
          ((Finset.measurable_restrict (Finset.range n)).prodMap measurable_id).aemeasurable
          hΦ_meas.aestronglyMeasurable]
        exact integral_congr_ae (.of_forall fun z ↦ by
          simp [Φ, twoStepSqDiff, rightWalkMartingale, H, finRightProd_restrict])
      have hrhs : ∫ ω, (M (n + 2) ω - M n ω) ^ 2 ∂P = ∫ q, Φ q ∂(Pn.prod (μ.prod μ)) := by
        rw [← map_restrict_prod_pair_infinitePi μ n, integral_map
          ((Finset.measurable_restrict _).prodMk
            ((measurable_pi_apply n).prodMk (measurable_pi_apply (n + 1)))).aemeasurable
          hΦ_meas.aestronglyMeasurable]
        refine integral_congr_ae (.of_forall fun ω ↦ ?_)
        change (H (rightProd ω (n + 2)) - H (rightProd ω n)) ^ 2 =
          (H (finRightProd n ((Finset.range n).restrict ω) * (ω n * ω (n + 1))) -
            H (finRightProd n ((Finset.range n).restrict ω))) ^ 2
        rw [finRightProd_restrict, rightProd, rightProd, mul_assoc]
      exact hlhs.trans hrhs.symm
    have heq_int' : (fun n : ℕ ↦ ∫ z, twoStepSqDiff ν f n z ∂(P.prod (μ.prod μ))) =
        fun n : ℕ ↦ ∫ ω, (M (n + 2) ω - M n ω) ^ 2 ∂P := funext heq_int
    have h0_P : (0 : ℝ) = ∫ _ : ℕ → G, (0 : ℝ) ∂P := (@integral_zero (ℕ → G) ℝ _ _ _ P).symm
    rw [heq_int', h0_P]
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ (2 * ‖fb‖) ^ 2)
      (fun n ↦ ((continuous_pow 2).comp_stronglyMeasurable
        (((hMart.stronglyAdapted (n + 2)).mono ((coordFiltration G).le (n + 2))).sub
          ((hMart.stronglyAdapted n).mono ((coordFiltration G).le n)))).aestronglyMeasurable)
      (integrable_const ((2 * ‖fb‖) ^ 2) : Integrable _ P) (fun n ↦ .of_forall fun ω ↦ ?_) ?_
    · rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      have hb1 : |M (n + 2) ω| ≤ ‖fb‖ := by simpa [Real.norm_eq_abs] using hM_bdd (n + 2) ω
      have hb2 : |M n ω| ≤ ‖fb‖ := by simpa [Real.norm_eq_abs] using hM_bdd n ω
      have hsub : |M (n + 2) ω - M n ω| ≤ 2 * ‖fb‖ := by
        linarith [abs_sub (M (n + 2) ω) (M n ω)]
      nlinarith [abs_nonneg (M (n + 2) ω - M n ω), sq_abs (M (n + 2) ω - M n ω)]
    · filter_upwards [hae_conv] with ω hω
      simpa using (((tendsto_add_atTop_iff_nat 2).mpr hω).sub hω).pow 2

private lemma ae_tendsto_projProb_and_twoStep {d : ℕ} [NeZero d]
    {μ : Measure (Matrix.GeneralLinearGroup (Fin d) ℝ)} [IsProbabilityMeasure μ]
    {fseq : ℕ → C(ℙ ℝ (Fin d → ℝ), ℝ)} (hdense : DenseRange fseq)
    {nseq : ℕ → ℕ} (hnseq_mono : StrictMono nseq)
    {ν : Measure (ℙ ℝ (Fin d → ℝ))} [IsProbabilityMeasure ν] (hν : IsActionStationary μ ν)
    (hbd : ∀ k j : ℕ, k ≤ j →
      ∫ z, twoStepSqDiff ν (fseq k) (nseq j) z
        ∂((Measure.infinitePi fun _ : ℕ ↦ μ).prod (μ.prod μ)) ≤ (1 / 2 : ℝ) ^ j) :
    ∀ᵐ ω ∂(Measure.infinitePi fun _ : ℕ ↦ μ), ∃ ξ : ProbabilityMeasure (ℙ ℝ (Fin d → ℝ)),
      Tendsto (fun n ↦ projProb ν ((rightProd ω n : Matrix.GeneralLinearGroup (Fin d) ℝ) :
        Matrix (Fin d) (Fin d) ℝ)) atTop (𝓝 ξ) ∧
      ∀ᵐ g ∂(μ.prod μ),
        Tendsto (fun j ↦ projProb ν
          ((rightProd ω (nseq j) * (g.1 * g.2) : Matrix.GeneralLinearGroup (Fin d) ℝ) :
            Matrix (Fin d) (Fin d) ℝ)) atTop (𝓝 ξ) := by
  let G := Matrix.GeneralLinearGroup (Fin d) ℝ
  let X := ℙ ℝ (Fin d → ℝ)
  have : Nonempty X := nonempty_projective_fin d
  let P : Measure (ℕ → G) := Measure.infinitePi (fun _ : ℕ ↦ μ)
  let Q : Measure ((ℕ → G) × (G × G)) := P.prod (μ.prod μ)
  have hae_m : ∀ᵐ ω ∂P, ∀ k : ℕ, ∃ c : ℝ,
      Tendsto (fun n ↦ rightWalkMartingale ν (fseq k) n ω) atTop (𝓝 c) :=
    ae_all_iff.mpr fun k ↦ (ae_martingale_and_twoStep_diff hν (fseq k)).1
  have hQ_all : ∀ᵐ z ∂Q, ∀ k : ℕ,
      Tendsto (fun j ↦ twoStepSqDiff ν (fseq k) (nseq j) z) atTop (𝓝 0) := by
    rw [ae_all_iff]
    intro k
    have htsum_lt : (∫⁻ z, ∑' r : ℕ,
        ENNReal.ofReal (twoStepSqDiff ν (fseq k) (nseq (r + k)) z) ∂Q) < ⊤ := by
      rw [lintegral_tsum fun r ↦
        (measurable_twoStepSqDiff ν (fseq k) (nseq (r + k))).ennreal_ofReal.aemeasurable]
      have hterm (r : ℕ) :
          ∫⁻ z, ENNReal.ofReal (twoStepSqDiff ν (fseq k) (nseq (r + k)) z) ∂Q ≤
            ENNReal.ofReal ((1 / 2 : ℝ) ^ (r + k)) := by
        let fb := BoundedContinuousFunction.mkOfCompact (fseq k)
        have hint_bdd : Integrable (twoStepSqDiff ν (fseq k) (nseq (r + k))) Q := by
          refine Integrable.of_bound
            (measurable_twoStepSqDiff ν (fseq k) (nseq (r + k))).aestronglyMeasurable
            ((2 * ‖fb‖) ^ 2) (.of_forall fun z ↦ ?_)
          rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
          have hb_int (g : G) : |∫ x, fseq k (g • x) ∂ν| ≤ ‖fb‖ := by
            rw [← Real.norm_eq_abs]
            exact (norm_integral_le_integral_norm _).trans <|
              (integral_mono_of_nonneg (.of_forall fun _ ↦ norm_nonneg _) (integrable_const ‖fb‖)
                (.of_forall fun _ ↦ fb.norm_coe_le_norm _)).trans
              (by rw [integral_const, probReal_univ, one_smul])
          have h1b := hb_int (rightProd z.1 (nseq (r + k)) * (z.2.1 * z.2.2))
          have h2b := hb_int (rightProd z.1 (nseq (r + k)))
          have hsub : |(∫ x, fseq k ((rightProd z.1 (nseq (r + k)) * (z.2.1 * z.2.2)) • x) ∂ν) -
              rightWalkMartingale ν (fseq k) (nseq (r + k)) z.1| ≤ 2 * ‖fb‖ := by
            change |(_ : ℝ) - ∫ x, fseq k (rightProd z.1 (nseq (r + k)) • x) ∂ν| ≤ _
            linarith [abs_sub
              (∫ x, fseq k ((rightProd z.1 (nseq (r + k)) * (z.2.1 * z.2.2)) • x) ∂ν)
              (∫ x, fseq k (rightProd z.1 (nseq (r + k)) • x) ∂ν)]
          have hsq : ((∫ x, fseq k ((rightProd z.1 (nseq (r + k)) * (z.2.1 * z.2.2)) • x) ∂ν) -
              rightWalkMartingale ν (fseq k) (nseq (r + k)) z.1) ^ 2 ≤ (2 * ‖fb‖) ^ 2 := by
            nlinarith [abs_nonneg ((∫ x, fseq k ((rightProd z.1 (nseq (r + k)) *
              (z.2.1 * z.2.2)) • x) ∂ν) - rightWalkMartingale ν (fseq k) (nseq (r + k)) z.1),
              sq_abs ((∫ x, fseq k ((rightProd z.1 (nseq (r + k)) *
                (z.2.1 * z.2.2)) • x) ∂ν) - rightWalkMartingale ν (fseq k) (nseq (r + k)) z.1)]
          exact hsq
        rw [← ofReal_integral_eq_lintegral_ofReal hint_bdd (.of_forall fun _ ↦ sq_nonneg _)]
        exact ENNReal.ofReal_le_ofReal (hbd k (r + k) (Nat.le_add_left k r))
      calc (∑' r : ℕ, ∫⁻ z, ENNReal.ofReal (twoStepSqDiff ν (fseq k) (nseq (r + k)) z) ∂Q)
          ≤ ∑' r : ℕ, ENNReal.ofReal ((1 / 2 : ℝ) ^ (r + k)) :=
            tsum_le_tsum hterm
        _ ≤ ∑' m : ℕ, ((1 / 2 : ℝ≥0∞) ^ m) := by
            have hterm_eq : (fun r : ℕ ↦ ENNReal.ofReal ((1 / 2 : ℝ) ^ (r + k))) =
                fun r : ℕ ↦ (1 / 2 : ℝ≥0∞) ^ (r + k) := by
              ext r
              rw [ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_div_of_pos zero_lt_two,
                ENNReal.ofReal_one, ENNReal.ofReal_ofNat]
            rw [hterm_eq]
            exact tsum_comp_le_tsum_of_injective (fun a b h ↦ add_right_cancel h)
              fun m ↦ (1 / 2 : ℝ≥0∞) ^ m
        _ < ⊤ := by simp [ENNReal.tsum_geometric]
    have hae_fin := ae_lt_top (Measurable.tsum fun r ↦
      (measurable_twoStepSqDiff ν (fseq k) (nseq (r + k))).ennreal_ofReal) htsum_lt.ne
    filter_upwards [hae_fin] with z hz
    have h0_en := ENNReal.tendsto_atTop_zero_of_tsum_ne_top hz.ne
    have hto : Tendsto
        (fun r ↦ (ENNReal.ofReal (twoStepSqDiff ν (fseq k) (nseq (r + k)) z)).toReal)
        atTop (𝓝 0) :=
      (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp h0_en
    have hto' : Tendsto (fun r ↦ twoStepSqDiff ν (fseq k) (nseq (r + k)) z) atTop (𝓝 0) := by
      refine hto.congr fun r ↦ ENNReal.toReal_ofReal (sq_nonneg _)
    exact (tendsto_add_atTop_iff_nat k).mp hto'
  have hmeas_set : MeasurableSet {z : (ℕ → G) × (G × G) |
      ∀ k : ℕ, Tendsto (fun j ↦ twoStepSqDiff ν (fseq k) (nseq j) z) atTop (𝓝 0)} := by
    have heq : {z : (ℕ → G) × (G × G) |
        ∀ k : ℕ, Tendsto (fun j ↦ twoStepSqDiff ν (fseq k) (nseq j) z) atTop (𝓝 0)} =
        ⋂ k : ℕ, {z | Tendsto (fun j ↦ twoStepSqDiff ν (fseq k) (nseq j) z)
          atTop (𝓝 ((fun _ ↦ (0 : ℝ)) z))} := by
      ext z; simp only [mem_ofPred_eq, mem_iInter]; rfl
    rw [heq]
    exact MeasurableSet.iInter fun k ↦
      measurableSet_tendsto_fun (fun j ↦ measurable_twoStepSqDiff ν (fseq k) (nseq j))
        measurable_const
  have hae_d := (Measure.ae_prod_iff_ae_ae hmeas_set).mp hQ_all
  filter_upwards [hae_m, hae_d] with ω hm hd
  let ρ : ℕ → ProbabilityMeasure X :=
    fun n ↦ projProb ν ((rightProd ω n : G) : Matrix (Fin d) (Fin d) ℝ)
  obtain ⟨ξ, _, ψ, hψ_mono, hψ_tend⟩ := isCompact_univ.isSeqCompact (fun n ↦ mem_univ (ρ n))
  have hρ_int (g : G) (k : ℕ) :
      ∫ x, fseq k x ∂(projProb ν (g : Matrix (Fin d) (Fin d) ℝ) : Measure X) =
        ∫ x, fseq k (g • x) ∂ν := by
    change ∫ x, fseq k x ∂(ν.map (projMap (g : Matrix (Fin d) (Fin d) ℝ))) = _
    rw [integral_map (measurable_projMap _).aemeasurable
      (fseq k).continuous.aestronglyMeasurable]
    simp_rw [projMap_gl_eq_smul]
  have hfull_k (k : ℕ) :
      Tendsto (fun n ↦ ∫ x, fseq k x ∂(ρ n : Measure X))
        atTop (𝓝 (∫ x, fseq k x ∂(ξ : Measure X))) := by
    obtain ⟨c, hc⟩ := hm k
    have heq_n : (fun n ↦ ∫ x, fseq k x ∂(ρ n : Measure X)) =
        fun n ↦ rightWalkMartingale ν (fseq k) n ω :=
      funext fun n ↦ hρ_int (rightProd ω n) k
    have hc' : Tendsto (fun n ↦ ∫ x, fseq k x ∂(ρ n : Measure X)) atTop (𝓝 c) :=
      heq_n ▸ hc
    have hsub_ξ := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hψ_tend)
      (BoundedContinuousFunction.mkOfCompact (fseq k))
    rwa [tendsto_nhds_unique (hc'.comp hψ_mono.tendsto_atTop) hsub_ξ] at hc'
  refine ⟨ξ, tendsto_probMeasure_of_dense_continuousMap hdense hfull_k, ?_⟩
  filter_upwards [hd] with g hg
  refine tendsto_probMeasure_of_dense_continuousMap hdense fun k ↦ ?_
  have hsqrt := (Real.continuous_sqrt.tendsto 0).comp (hg k)
  simp only [Function.comp_def, twoStepSqDiff, Real.sqrt_sq_eq_abs, Real.sqrt_zero] at hsqrt
  have hdiff0 : Tendsto (fun j ↦
      (∫ x, fseq k ((rightProd ω (nseq j) * (g.1 * g.2)) • x) ∂ν) -
        rightWalkMartingale ν (fseq k) (nseq j) ω) atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr (by simpa [Real.norm_eq_abs] using hsqrt)
  have hbase_j : Tendsto (fun j ↦ rightWalkMartingale ν (fseq k) (nseq j) ω)
      atTop (𝓝 (∫ x, fseq k x ∂(ξ : Measure X))) := by
    have heq_j : (fun j ↦ rightWalkMartingale ν (fseq k) (nseq j) ω) =
        fun j ↦ ∫ x, fseq k x ∂(ρ (nseq j) : Measure X) :=
      funext fun j ↦ (hρ_int (rightProd ω (nseq j)) k).symm
    exact heq_j ▸ (hfull_k k).comp hnseq_mono.tendsto_atTop
  have hsum := hdiff0.add hbase_j
  simp only [zero_add, sub_add_cancel] at hsum
  have heq_target : (fun j ↦ ∫ x, fseq k x ∂(projProb ν
      ((rightProd ω (nseq j) * (g.1 * g.2) : G) : Matrix (Fin d) (Fin d) ℝ) : Measure X)) =
      fun j ↦ ∫ x, fseq k ((rightProd ω (nseq j) * (g.1 * g.2)) • x) ∂ν :=
    funext fun j ↦ hρ_int (rightProd ω (nseq j) * (g.1 * g.2)) k
  exact heq_target ▸ hsum

private lemma tendsto_sum_range_zero {α : Type*} [AddCommMonoid α] [TopologicalSpace α]
    [ContinuousAdd α] (m : ℕ) (u : ℕ → ℕ → α) (hu : ∀ k, Tendsto (u k) atTop (𝓝 0)) :
    Tendsto (fun n ↦ ∑ k ∈ Finset.range m, u k n) atTop (𝓝 0) := by
  induction m with
  | zero => simp [tendsto_const_nhds]
  | succ m ih =>
    simp_rw [Finset.sum_range_succ]
    simpa only [add_zero] using ih.add (hu m)

/-- **Benoist–Quint unique projective stationarity for absolutely continuous laws on `GL_d(ℝ)`**:
for every `d ≥ 1` and every Borel probability measure `μ` on `GL (Fin d) ℝ` whose pushforward to
`Matrix (Fin d) (Fin d) ℝ` is absolutely continuous with respect to Lebesgue measure `volume`,
there exists a unique `μ`-stationary Borel probability measure on `ℙ ℝ (Fin d → ℝ)`. -/
theorem hasUniqueActionStationaryProb_projective_of_absolutelyContinuous
    {d : ℕ} [NeZero d]
    {μ : Measure (Matrix.GeneralLinearGroup (Fin d) ℝ)} [IsProbabilityMeasure μ]
    (hAC : μ.map
      (Units.val : Matrix.GeneralLinearGroup (Fin d) ℝ → Matrix (Fin d) (Fin d) ℝ) ≪
      (volume : Measure (Matrix (Fin d) (Fin d) ℝ))) :
    HasUniqueActionStationaryProb μ (ℙ ℝ (Fin d → ℝ)) := by
  let G := Matrix.GeneralLinearGroup (Fin d) ℝ
  let X := ℙ ℝ (Fin d → ℝ)
  have : Nonempty X := nonempty_projective_fin d
  obtain ⟨ν₀, hν₀_prob, hν₀_stat⟩ := exists_isActionStationary_of_compactSpace (X := X) μ
  refine ⟨ν₀, hν₀_prob, hν₀_stat, fun ν₁ hν₁_prob hν₁_stat ↦ ?_⟩
  let P : Measure (ℕ → G) := Measure.infinitePi (fun _ : ℕ ↦ μ)
  let Q : Measure ((ℕ → G) × (G × G)) := P.prod (μ.prod μ)
  obtain ⟨s_dense, hs_cnt, hs_dense⟩ := TopologicalSpace.exists_countable_dense C(X, ℝ)
  obtain ⟨e_enum, he_surj⟩ := (Set.countable_iff_exists_surjective hs_dense.nonempty).mp hs_cnt
  let fseq : ℕ → C(X, ℝ) := fun k ↦ (e_enum k).val
  have hdense_fseq : DenseRange fseq := by
    have hrange : range fseq = s_dense := Set.ext fun f ↦
      ⟨by rintro ⟨k, rfl⟩; exact (e_enum k).property,
        fun hf ↦ let ⟨k, hk⟩ := he_surj ⟨f, hf⟩; ⟨k, congrArg Subtype.val hk⟩⟩
    rwa [DenseRange, hrange]
  have h0 := fun k ↦ @ae_martingale_and_twoStep_diff d μ _ ν₀ hν₀_prob hν₀_stat (fseq k)
  have h1 := fun k ↦ @ae_martingale_and_twoStep_diff d μ _ ν₁ hν₁_prob hν₁_stat (fseq k)
  have hex_step (j prev : ℕ) :
      ∃ n > prev, ∑ k ∈ Finset.range (j + 1),
        ((∫ z, twoStepSqDiff ν₀ (fseq k) n z ∂Q) +
          ∫ z, twoStepSqDiff ν₁ (fseq k) n z ∂Q) < (1 / 2 : ℝ) ^ j := by
    have hsum : Tendsto (fun n : ℕ ↦ ∑ k ∈ Finset.range (j + 1),
        ((∫ z, twoStepSqDiff ν₀ (fseq k) n z ∂Q) +
          ∫ z, twoStepSqDiff ν₁ (fseq k) n z ∂Q)) atTop (𝓝 0) :=
      tendsto_sum_range_zero (j + 1)
        (fun k n ↦ (∫ z, twoStepSqDiff ν₀ (fseq k) n z ∂Q) +
          ∫ z, twoStepSqDiff ν₁ (fseq k) n z ∂Q)
        fun k ↦ by simpa only [add_zero] using (h0 k).2.add (h1 k).2
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hsum ((1 / 2 : ℝ) ^ j) (by positivity)
    refine ⟨max (prev + 1) N, by omega, ?_⟩
    have hm := hN (max (prev + 1) N) (le_max_right _ _)
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg (Finset.sum_nonneg fun k _ ↦
      add_nonneg (integral_nonneg fun _ ↦ sq_nonneg _) (integral_nonneg fun _ ↦ sq_nonneg _))] at hm
  let nseq : ℕ → ℕ := fun j ↦
    Nat.recOn j (hex_step 0 0).choose fun r prev ↦ (hex_step (r + 1) prev).choose
  have hnseq_mono : StrictMono nseq :=
    strictMono_nat_of_lt_succ fun j ↦ (hex_step (j + 1) (nseq j)).choose_spec.1
  have hnseq_bd (j : ℕ) :
      ∑ k ∈ Finset.range (j + 1),
        ((∫ z, twoStepSqDiff ν₀ (fseq k) (nseq j) z ∂Q) +
          ∫ z, twoStepSqDiff ν₁ (fseq k) (nseq j) z ∂Q) < (1 / 2 : ℝ) ^ j := by
    cases j with
    | zero => exact (hex_step 0 0).choose_spec.2
    | succ r => exact (hex_step (r + 1) (nseq r)).choose_spec.2
  have hbd0 (k j : ℕ) (hkj : k ≤ j) :
      ∫ z, twoStepSqDiff ν₀ (fseq k) (nseq j) z ∂Q ≤ (1 / 2 : ℝ) ^ j := by
    have hle : (∫ z, twoStepSqDiff ν₀ (fseq k) (nseq j) z ∂Q) +
          (∫ z, twoStepSqDiff ν₁ (fseq k) (nseq j) z ∂Q) ≤
        ∑ m ∈ Finset.range (j + 1),
          ((∫ z, twoStepSqDiff ν₀ (fseq m) (nseq j) z ∂Q) +
            ∫ z, twoStepSqDiff ν₁ (fseq m) (nseq j) z ∂Q) :=
      Finset.single_le_sum
        (f := fun m ↦ (∫ z, twoStepSqDiff ν₀ (fseq m) (nseq j) z ∂Q) +
          ∫ z, twoStepSqDiff ν₁ (fseq m) (nseq j) z ∂Q)
        (fun m _ ↦ add_nonneg (integral_nonneg fun _ ↦ sq_nonneg _)
          (integral_nonneg fun _ ↦ sq_nonneg _))
        (Finset.mem_range.mpr (by omega))
    have hnn1 : 0 ≤ ∫ z, twoStepSqDiff ν₁ (fseq k) (nseq j) z ∂Q :=
      integral_nonneg fun _ ↦ sq_nonneg _
    linarith [hnseq_bd j]
  have hbd1 (k j : ℕ) (hkj : k ≤ j) :
      ∫ z, twoStepSqDiff ν₁ (fseq k) (nseq j) z ∂Q ≤ (1 / 2 : ℝ) ^ j := by
    have hle : (∫ z, twoStepSqDiff ν₀ (fseq k) (nseq j) z ∂Q) +
          (∫ z, twoStepSqDiff ν₁ (fseq k) (nseq j) z ∂Q) ≤
        ∑ m ∈ Finset.range (j + 1),
          ((∫ z, twoStepSqDiff ν₀ (fseq m) (nseq j) z ∂Q) +
            ∫ z, twoStepSqDiff ν₁ (fseq m) (nseq j) z ∂Q) :=
      Finset.single_le_sum
        (f := fun m ↦ (∫ z, twoStepSqDiff ν₀ (fseq m) (nseq j) z ∂Q) +
          ∫ z, twoStepSqDiff ν₁ (fseq m) (nseq j) z ∂Q)
        (fun m _ ↦ add_nonneg (integral_nonneg fun _ ↦ sq_nonneg _)
          (integral_nonneg fun _ ↦ sq_nonneg _))
        (Finset.mem_range.mpr (by omega))
    have hnn0 : 0 ≤ ∫ z, twoStepSqDiff ν₀ (fseq k) (nseq j) z ∂Q :=
      integral_nonneg fun _ ↦ sq_nonneg _
    linarith [hnseq_bd j]
  have hae0 : ∀ᵐ ω ∂P, ∃ ξ : ProbabilityMeasure X,
      Tendsto (fun n ↦ @projProb d ν₀ hν₀_prob ((rightProd ω n : G) : Matrix (Fin d) (Fin d) ℝ))
        atTop (𝓝 ξ) ∧
      ∀ᵐ g ∂(μ.prod μ),
        Tendsto (fun j ↦ @projProb d ν₀ hν₀_prob
          ((rightProd ω (nseq j) * (g.1 * g.2) : G) : Matrix (Fin d) (Fin d) ℝ))
          atTop (𝓝 ξ) :=
    @ae_tendsto_projProb_and_twoStep d _ μ _ fseq hdense_fseq nseq hnseq_mono
      ν₀ hν₀_prob hν₀_stat hbd0
  have hae1 : ∀ᵐ ω ∂P, ∃ ξ : ProbabilityMeasure X,
      Tendsto (fun n ↦ @projProb d ν₁ hν₁_prob ((rightProd ω n : G) : Matrix (Fin d) (Fin d) ℝ))
        atTop (𝓝 ξ) ∧
      ∀ᵐ g ∂(μ.prod μ),
        Tendsto (fun j ↦ @projProb d ν₁ hν₁_prob
          ((rightProd ω (nseq j) * (g.1 * g.2) : G) : Matrix (Fin d) (Fin d) ℝ))
          atTop (𝓝 ξ) :=
    @ae_tendsto_projProb_and_twoStep d _ μ _ fseq hdense_fseq nseq hnseq_mono
      ν₁ hν₁_prob hν₁_stat hbd1
  have hnull0 :=
    @measure_projectiveSubspace_eq_zero_of_absolutelyContinuous d μ _ hAC ν₀ hν₀_prob hν₀_stat
  have hnull1 :=
    @measure_projectiveSubspace_eq_zero_of_absolutelyContinuous d μ _ hAC ν₁ hν₁_prob hν₁_stat
  have hae_eq_lim : ∀ᵐ ω ∂P, ∃ zω : X,
      Tendsto (fun n ↦ @projProb d ν₀ hν₀_prob ((rightProd ω n : G) : Matrix (Fin d) (Fin d) ℝ))
        atTop (𝓝 ⟨Measure.dirac zω, Measure.dirac.isProbabilityMeasure⟩) ∧
      Tendsto (fun n ↦ @projProb d ν₁ hν₁_prob ((rightProd ω n : G) : Matrix (Fin d) (Fin d) ℝ))
        atTop (𝓝 ⟨Measure.dirac zω, Measure.dirac.isProbabilityMeasure⟩) := by
    open scoped Matrix.Norms.L2Operator in
    filter_upwards [hae0, hae1] with ω hω0 hω1
    rcases hω0 with ⟨ξ₀, hξ₀_tend, hξ₀_ae⟩
    rcases hω1 with ⟨ξ₁, hξ₁_tend, hξ₁_ae⟩
    have hnorm_pos (g : G) : 0 < ‖(g : Matrix (Fin d) (Fin d) ℝ)‖ := by
      rw [norm_pos_iff]; intro h0
      have h1 : (1 : Matrix (Fin d) (Fin d) ℝ) = 0 := by
        rw [← Units.val_one, ← mul_inv_cancel g, Units.val_mul, h0, zero_mul]
      have hid0 := congrFun
        (congrArg (fun M : Matrix (Fin d) (Fin d) ℝ ↦ M *ᵥ Pi.single (0 : Fin d) (1 : ℝ)) h1)
        (0 : Fin d)
      simp at hid0
    let Aseq : ℕ → Matrix (Fin d) (Fin d) ℝ := fun j ↦
      ‖((rightProd ω (nseq j) : G) : Matrix (Fin d) (Fin d) ℝ)‖⁻¹ •
        ((rightProd ω (nseq j) : G) : Matrix (Fin d) (Fin d) ℝ)
    have hAseq_mem (j : ℕ) : Aseq j ∈ Metric.sphere (0 : Matrix (Fin d) (Fin d) ℝ) 1 := by
      rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs, abs_inv, abs_norm,
        inv_mul_cancel₀ (hnorm_pos (rightProd ω (nseq j))).ne']
    obtain ⟨Ainf, hAinf_mem, τ, hτ_mono, hτ_tend⟩ :=
      (isCompact_sphere (0 : Matrix (Fin d) (Fin d) ℝ) 1).isSeqCompact hAseq_mem
    have hAinf_ne : Ainf ≠ 0 := fun h0 ↦ zero_ne_one <| by
      rw [mem_sphere_zero_iff_norm, h0, norm_zero] at hAinf_mem; exact hAinf_mem
    obtain ⟨x₀, hx₀⟩ := exists_mulVec_ne_zero_of_ne_zero hAinf_ne
    let zω : X := Projectivization.mk ℝ (Ainf *ᵥ x₀) hx₀
    have hdirac_of (ν : Measure X) (hprob : IsProbabilityMeasure ν)
        (hnull : ∀ V : Submodule ℝ (Fin d → ℝ), V ≠ ⊤ → ν {p | p.rep ∈ V} = 0)
        (ξ : ProbabilityMeasure X)
        (hξ_ae : ∀ᵐ g ∂(μ.prod μ),
          Tendsto (fun j ↦ @projProb d ν hprob
            ((rightProd ω (nseq j) * (g.1 * g.2) : G) : Matrix (Fin d) (Fin d) ℝ))
            atTop (𝓝 ξ)) :
        ξ = ⟨Measure.dirac zω, Measure.dirac.isProbabilityMeasure⟩ := by
      let S : Set G := {g | @projProb d ν hprob (Ainf * (g : Matrix (Fin d) (Fin d) ℝ)) = ξ}
      have hS_closed : IsClosed S :=
        isClosed_eq (@continuous_projProb_mul d ν hprob hnull Ainf hAinf_ne) continuous_const
      have hS_ae : ∀ᵐ g ∂(μ.prod μ), g.1 * g.2 ∈ S := by
        filter_upwards [hξ_ae] with g hg
        have hsub1 := hg.comp hτ_mono.tendsto_atTop
        have hAg_ne : Ainf * (↑(g.1 * g.2) : Matrix (Fin d) (Fin d) ℝ) ≠ 0 :=
          fun h0 ↦ hAinf_ne <| by
          calc Ainf = (Ainf * (↑(g.1 * g.2) : Matrix (Fin d) (Fin d) ℝ)) *
                (↑((g.1 * g.2)⁻¹) : Matrix (Fin d) (Fin d) ℝ) := by
                rw [mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.mul_one]
            _ = 0 := by rw [h0, zero_mul]
        have hsub2 := @tendsto_projProb_of_tendsto d ν hprob hnull _ _ hAg_ne
          (hτ_tend.mul tendsto_const_nhds)
        have heq_seq (r : ℕ) :
            @projProb d ν hprob (Aseq (τ r) * (↑(g.1 * g.2) : Matrix (Fin d) (Fin d) ℝ)) =
              @projProb d ν hprob
                ((rightProd ω (nseq (τ r)) * (g.1 * g.2) : G) : Matrix (Fin d) (Fin d) ℝ) := by
          apply Subtype.ext
          change ν.map (projMap _) = ν.map (projMap _)
          have hsc : Aseq (τ r) * (↑(g.1 * g.2) : Matrix (Fin d) (Fin d) ℝ) =
              ‖((rightProd ω (nseq (τ r)) : G) : Matrix (Fin d) (Fin d) ℝ)‖⁻¹ •
                ((rightProd ω (nseq (τ r)) * (g.1 * g.2) : G) : Matrix (Fin d) (Fin d) ℝ) := by
            dsimp only [Aseq]; rw [smul_mul_assoc, ← Units.val_mul]
          have hfn : projMap (Aseq (τ r) * (↑(g.1 * g.2) : Matrix (Fin d) (Fin d) ℝ)) =
              projMap ((rightProd ω (nseq (τ r)) * (g.1 * g.2) : G) :
                Matrix (Fin d) (Fin d) ℝ) := by
            ext p; rw [hsc, projMap_smul (inv_ne_zero (hnorm_pos (rightProd ω (nseq (τ r)))).ne')]
          rw [hfn]
        simp_rw [Function.comp_def, ← heq_seq] at hsub1
        exact tendsto_nhds_unique hsub2 hsub1
      obtain ⟨U, hU_open, ⟨W₀, hW₀⟩, hU_sub⟩ :=
        exists_open_nonempty_subset_of_closed_ae_mul hAC hS_closed hS_ae
      exact Subtype.ext (@eq_dirac_of_mem_range d ν hprob hnull Ainf ξ U hU_open W₀ hW₀
        (fun g hg ↦ hU_sub hg) (Ainf *ᵥ x₀) (LinearMap.mem_range.mpr ⟨x₀, rfl⟩) hx₀)
    rw [hdirac_of ν₀ hν₀_prob hnull0 ξ₀ hξ₀_ae] at hξ₀_tend
    rw [hdirac_of ν₁ hν₁_prob hnull1 ξ₁ hξ₁_ae] at hξ₁_tend
    exact ⟨zω, hξ₀_tend, hξ₁_tend⟩
  apply @ext_of_forall_integral_eq_of_IsFiniteMeasure X _ _ _ _ ν₁ ν₀
    inferInstance inferInstance
  intro f
  have hconst_exp (ν : Measure X) (hprob : IsProbabilityMeasure ν)
      (hstat : IsActionStationary μ ν) (n : ℕ) :
      ∫ ω, rightWalkMartingale ν f.toContinuousMap n ω ∂P = ∫ x, f x ∂ν := by
    have hMart := @martingale_rightWalkMartingale d μ _ ν hprob hstat f.toContinuousMap
    have hset := hMart.setIntegral_eq (Nat.zero_le n) MeasurableSet.univ
    simp only [Measure.restrict_univ] at hset
    rw [← hset]
    change ∫ ω : ℕ → G, (∫ x, f ((1 : G) • x) ∂ν) ∂P = ∫ x, f x ∂ν
    simp_rw [one_smul]; rw [integral_const, probReal_univ, one_smul]
  have hMart1 := @martingale_rightWalkMartingale d μ _ ν₁ hν₁_prob hν₁_stat f.toContinuousMap
  have hMart0 := @martingale_rightWalkMartingale d μ _ ν₀ hν₀_prob hν₀_stat f.toContinuousMap
  have hdiff_tend : Tendsto (fun n : ℕ ↦
      ∫ ω, (rightWalkMartingale ν₁ f.toContinuousMap n ω -
        rightWalkMartingale ν₀ f.toContinuousMap n ω) ∂P) atTop (𝓝 0) := by
    have h0_eq : (0 : ℝ) = ∫ _ : ℕ → G, (0 : ℝ) ∂P := by rw [integral_zero]
    rw [h0_eq]
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ 2 * ‖f‖)
      (fun n ↦ (((hMart1.stronglyAdapted n).mono ((coordFiltration G).le n)).sub
        ((hMart0.stronglyAdapted n).mono ((coordFiltration G).le n))).aestronglyMeasurable)
      (integrable_const _) (fun n ↦ .of_forall fun ω ↦ ?_) ?_
    · have hb (ν : Measure X) (hprob : IsProbabilityMeasure ν) :
          |rightWalkMartingale ν f.toContinuousMap n ω| ≤ ‖f‖ := by
        have : IsProbabilityMeasure ν := hprob
        rw [← Real.norm_eq_abs]
        exact (norm_integral_le_integral_norm _).trans <|
          (integral_mono_of_nonneg (.of_forall fun _ ↦ norm_nonneg _) (integrable_const ‖f‖)
            (.of_forall fun _ ↦ f.norm_coe_le_norm _)).trans
          (by rw [integral_const, probReal_univ, one_smul])
      rw [Real.norm_eq_abs]
      linarith [abs_sub (rightWalkMartingale ν₁ f.toContinuousMap n ω)
        (rightWalkMartingale ν₀ f.toContinuousMap n ω), hb ν₁ hν₁_prob, hb ν₀ hν₀_prob]
    · filter_upwards [hae_eq_lim] with ω ⟨zω, hz0, hz1⟩
      have hconv (ν : Measure X) (hprob : IsProbabilityMeasure ν)
          (hz : Tendsto (fun n ↦ @projProb d ν hprob ((rightProd ω n : G) :
              Matrix (Fin d) (Fin d) ℝ))
            atTop (𝓝 ⟨Measure.dirac zω, Measure.dirac.isProbabilityMeasure⟩)) :
          Tendsto (fun n ↦ rightWalkMartingale ν f.toContinuousMap n ω) atTop (𝓝 (f zω)) := by
        have : IsProbabilityMeasure ν := hprob
        have hf_t := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hz) f
        have heq_n (n : ℕ) :
            ∫ x, f x ∂(@projProb d ν hprob ((rightProd ω n : G) : Matrix (Fin d) (Fin d) ℝ) :
              Measure X) = rightWalkMartingale ν f.toContinuousMap n ω := by
          change ∫ x, f x ∂(ν.map (projMap ((rightProd ω n : G) : Matrix (Fin d) (Fin d) ℝ))) = _
          rw [integral_map (measurable_projMap _).aemeasurable
            (BoundedContinuousFunction.integrable _ f).aestronglyMeasurable]
          simp_rw [projMap_gl_eq_smul]; rfl
        simp_rw [heq_n] at hf_t
        simpa [ProbabilityMeasure.coe_mk, integral_dirac] using hf_t
      have hsub_tend := (hconv ν₁ hν₁_prob hz1).sub (hconv ν₀ hν₀_prob hz0)
      simpa only [sub_self] using hsub_tend
  have hdiff_const (n : ℕ) :
      ∫ ω, (rightWalkMartingale ν₁ f.toContinuousMap n ω -
        rightWalkMartingale ν₀ f.toContinuousMap n ω) ∂P =
        (∫ x, f x ∂ν₁) - ∫ x, f x ∂ν₀ := by
    rw [integral_sub (hMart1.integrable n) (hMart0.integrable n),
      hconst_exp ν₁ hν₁_prob hν₁_stat n, hconst_exp ν₀ hν₀_prob hν₀_stat n]
  simp_rw [hdiff_const] at hdiff_tend
  linarith [tendsto_nhds_unique tendsto_const_nhds hdiff_tend]

end ReverseMartingaleAndUniqueStationarity

end ProbabilityTheory
