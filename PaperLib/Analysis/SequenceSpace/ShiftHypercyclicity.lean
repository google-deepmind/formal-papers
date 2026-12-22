/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.SequenceSpace.FrechetShift
public import PaperLib.Dynamics.LinearDynamics.Chaos.Hypercyclicity
public import TauCeti.Topology.ContinuousMap.ZeroAtInfty.Discrete
public import TauCeti.Analysis.Normed.Lp.Basic

import Mathlib.Topology.Baire.CompleteMetrizable

/-!
# Bilateral Weighted Shifts on `C₀(ℤ, 𝕜)` and `ℓ^p(ℤ, 𝕜)`: Hypercyclicity and Mixing

Canonical Fréchet sequence space and bilateral basis instances on `C₀(ℤ, 𝕜)` and `ℓ^p(ℤ, 𝕜)`,
separability, bundled invertible bilateral weighted backward shifts, the Salas–Rolewicz
topological transitivity and hypercyclicity criteria, and the Grosse-Erdmann–Peris topological
mixing characterization on Fréchet sequence spaces with a bilateral basis.

## Main declarations

* `SequenceSpace.HasBilateralBasisInt.tendsto_pow_e_of_isTopologicallyMixing`,
  `SequenceSpace.HasBilateralBasisInt.tendsto_symm_pow_e_of_isTopologicallyMixing`,
  `SequenceSpace.HasBilateralBasisInt.isTopologicallyMixing_iff`: Grosse-Erdmann–Peris topological
  mixing necessary condition and full characterization on Fréchet sequence spaces.
* `SequenceSpace.HasBilateralBasisInt.isTopologicallyTransitive_of_tendsto_pow_e`,
  `SequenceSpace.HasBilateralBasisInt.isHypercyclic_of_tendsto_pow_e`: abstract bilateral
  shift transitivity and hypercyclicity criteria.
* `SequenceSpace.instIsFrechetSequenceSpaceC0Int`, `SequenceSpace.instHasBilateralBasisIntC0`,
  `SequenceSpace.separableSpace_c0_int`, `SequenceSpace.c0BiWeightedBackwardShiftCLE`,
  `SequenceSpace.norm_c0BiWeightedBackwardShiftCLE_pow_single`,
  `SequenceSpace.norm_c0BiWeightedBackwardShiftCLE_symm_pow_single`,
  `SequenceSpace.isTopologicallyTransitive_c0BiWeightedBackwardShiftCLE`,
  `SequenceSpace.isHypercyclic_c0BiWeightedBackwardShiftCLE`.
* `SequenceSpace.instIsFrechetSequenceSpaceLpInt`, `SequenceSpace.hasBilateralBasisIntLp`,
  `SequenceSpace.separableSpace_lp_int`, `SequenceSpace.lpBiWeightedBackwardShiftCLE`,
  `SequenceSpace.norm_lpBiWeightedBackwardShiftCLE_pow_single`,
  `SequenceSpace.norm_lpBiWeightedBackwardShiftCLE_symm_pow_single`,
  `SequenceSpace.isTopologicallyTransitive_lpBiWeightedBackwardShiftCLE`,
  `SequenceSpace.isHypercyclic_lpBiWeightedBackwardShiftCLE`.

## References

* Nilson C. Bernardes Jr., Félix Martínez-Giménez, Francisco Rodenas, *On Notions of Expansivity
  for Operators on Locally Convex Spaces*, arXiv:2509.12410 (2025) (source licensed under CC BY
  4.0).
-/

public section

open Filter Set Topology UniformSpace
open scoped BigOperators ENNReal NNReal Uniformity ZeroAtInfty

namespace SequenceSpace

/-! ### Section 1: Grosse-Erdmann–Peris Mixing Condition & Abstract Shift Criteria -/

private lemma cle_pow_symm_pow_apply {𝕜 E : Type*} [Semiring 𝕜] [AddCommGroup E] [Module 𝕜 E]
    [TopologicalSpace E] (B : E ≃L[𝕜] E) (m : ℕ) (y : E) :
    ((B : E →L[𝕜] E) ^ m) (((B.symm : E →L[𝕜] E) ^ m) y) = y := by
  induction m generalizing y with
  | zero => simp
  | succ m ih => rw [pow_succ', pow_succ, mul_apply_eq_comp, mul_apply_eq_comp, ih]; simp

private lemma half_lt_norm_of_norm_sub_one_lt_half {𝕜 : Type*} [RCLike 𝕜] {z : 𝕜}
    (hz : ‖z - 1‖ < 1 / 2) : 1 / 2 < ‖z‖ := by
  have h1 : (1 : ℝ) = ‖(1 : 𝕜)‖ := norm_one.symm
  have h2 : ‖(1 : 𝕜)‖ ≤ ‖z‖ + ‖1 - z‖ := norm_le_insert' 1 z
  rw [norm_sub_rev] at h2; linarith

section AbstractDynamics

variable {𝕜 E : Type*} [RCLike 𝕜] [AddCommGroup E] [Module 𝕜 E] [UniformSpace E]
  [hFS : IsFrechetSequenceSpace 𝕜 ℤ E] [HasBilateralBasisInt 𝕜 E]

/-- **Grosse-Erdmann–Peris topological mixing necessary condition (forward powers)**: if a
bilateral weighted backward shift `B_w` on a Fréchet sequence space `E` with canonical bilateral
basis `(e_j)_{j ∈ ℤ}` is topologically mixing, then `B_w^n e_j → 0` as `n → ∞` for every `j : ℤ`. -/
theorem HasBilateralBasisInt.tendsto_pow_e_of_isTopologicallyMixing {w : ℤ → 𝕜}
    (hmem : IsBiBackwardInv 𝕜 E w)
    (hmix : Dynamics.IsTopologicallyMixing ⇑(biBackwardShiftCLM w hmem)) (j : ℤ) :
    Tendsto (fun n : ℕ ↦ ((biBackwardShiftCLM w hmem) ^ n)
      (HasBilateralBasisInt.e (𝕜 := 𝕜) (E := E) j)) atTop (𝓝 0) := by
  have := hFS.toIsFrechetSpace.isUniformAddGroup
  obtain ⟨q, hq_mono, hq⟩ := hFS.toIsFrechetSpace.exists_monotone_nat
  refine (hq.tendsto_nhds _ 0).mpr fun k ε hε ↦ ?_
  obtain ⟨m, D, hD, hbound⟩ := HasBilateralBasisInt.exists_bound_coord_smul_e hq hq_mono k
  let B := biBackwardShiftCLM w hmem
  let U : Set E := {x : E | ‖seqCoord 𝕜 ℤ j x - 1‖ < 1 / 2}
  let V : Set E := {y : E | q m y < ε / (2 * D)}
  have hU_open : IsOpen U :=
    isOpen_lt ((seqCoord 𝕜 ℤ (E := E) j).continuous.sub continuous_const).norm continuous_const
  have hU_ne : U.Nonempty := ⟨HasBilateralBasisInt.e (𝕜 := 𝕜) (E := E) j, by simp [U]⟩
  have hV_open : IsOpen V := isOpen_lt (hq.continuous_seminorm m) continuous_const
  have hV_ne : V.Nonempty := ⟨0, by simp only [V, mem_ofPred_eq, map_zero]; positivity⟩
  obtain ⟨N, hN⟩ := (Dynamics.isTopologicallyMixing_clm_iff B).mp hmix U V hU_open hU_ne hV_open
    hV_ne
  refine eventually_atTop.mpr ⟨N, fun n hn ↦ ?_⟩
  obtain ⟨_, ⟨x, hxU, rfl⟩, hxV⟩ := hN n hn
  have hx_norm : 1 / 2 < ‖seqCoord 𝕜 ℤ j x‖ := half_lt_norm_of_norm_sub_one_lt_half hxU
  have hid : seqCoord 𝕜 ℤ (j - (n : ℤ)) ((B ^ n) x) •
      HasBilateralBasisInt.e (𝕜 := 𝕜) (E := E) (j - (n : ℤ)) =
      seqCoord 𝕜 ℤ j x • ((B ^ n) (HasBilateralBasisInt.e (𝕜 := 𝕜) (E := E) j)) := by
    rw [coord_biBackwardShiftCLM_pow, show j - (n : ℤ) + (n : ℤ) = j by ring,
      biBackwardShiftCLM_pow_e, smul_smul, mul_comm]
  have hle1 : (1 / 2) * q k ((B ^ n) (HasBilateralBasisInt.e (𝕜 := 𝕜) (E := E) j)) ≤
      D * q m ((B ^ n) x) := by
    calc (1 / 2) * q k ((B ^ n) (HasBilateralBasisInt.e (𝕜 := 𝕜) (E := E) j))
        ≤ ‖seqCoord 𝕜 ℤ j x‖ * q k ((B ^ n) (HasBilateralBasisInt.e (𝕜 := 𝕜) (E := E) j)) :=
          mul_le_mul_of_nonneg_right hx_norm.le (apply_nonneg _ _)
      _ = q k (seqCoord 𝕜 ℤ (j - (n : ℤ)) ((B ^ n) x) •
            HasBilateralBasisInt.e (𝕜 := 𝕜) (E := E) (j - (n : ℤ))) := by
          rw [hid, map_smul_eq_mul]
      _ ≤ D * q m ((B ^ n) x) := hbound ((B ^ n) x) (j - (n : ℤ))
  have hlt : D * q m ((B ^ n) x) < ε / 2 := by
    calc D * q m ((B ^ n) x) < D * (ε / (2 * D)) := mul_lt_mul_of_pos_left hxV hD
      _ = ε / 2 := by field_simp [hD.ne']
  rw [sub_zero]; linarith

/-- **Grosse-Erdmann–Peris topological mixing necessary condition (inverse powers)**: if an
invertible bilateral weighted backward shift `B_w` on `E` is topologically mixing, then
`(B_w⁻¹)^n e_j → 0` as `n → ∞` for every `j : ℤ`. -/
theorem HasBilateralBasisInt.tendsto_symm_pow_e_of_isTopologicallyMixing {w : ℤ → 𝕜}
    (hw : ∀ j : ℤ, w j ≠ 0) (hmem : IsBiBackwardInv 𝕜 E w) (hinv : IsBiBackwardSymmInv 𝕜 E w)
    (hmix : Dynamics.IsTopologicallyMixing ⇑(biBackwardShiftCLE w hw hmem hinv)) (j : ℤ) :
    Tendsto (fun n : ℕ ↦ (((biBackwardShiftCLE w hw hmem hinv).symm : E →L[𝕜] E) ^ n)
      (HasBilateralBasisInt.e (𝕜 := 𝕜) (E := E) j)) atTop (𝓝 0) := by
  have := hFS.toIsFrechetSpace.isUniformAddGroup
  obtain ⟨q, hq_mono, hq⟩ := hFS.toIsFrechetSpace.exists_monotone_nat
  refine (hq.tendsto_nhds _ 0).mpr fun k ε hε ↦ ?_
  obtain ⟨m, D, hD, hbound⟩ := HasBilateralBasisInt.exists_bound_coord_smul_e hq hq_mono k
  let B := biBackwardShiftCLE w hw hmem hinv
  let U : Set E := {x : E | q m x < ε / (2 * D)}
  let V : Set E := {y : E | ‖seqCoord 𝕜 ℤ j y - 1‖ < 1 / 2}
  have hU_open : IsOpen U := isOpen_lt (hq.continuous_seminorm m) continuous_const
  have hU_ne : U.Nonempty := ⟨0, by simp only [U, mem_ofPred_eq, map_zero]; positivity⟩
  have hV_open : IsOpen V :=
    isOpen_lt ((seqCoord 𝕜 ℤ (E := E) j).continuous.sub continuous_const).norm continuous_const
  have hV_ne : V.Nonempty := ⟨HasBilateralBasisInt.e (𝕜 := 𝕜) (E := E) j, by simp [V]⟩
  have hmix' : Dynamics.IsTopologicallyMixing ⇑(B : E →L[𝕜] E) := hmix
  obtain ⟨N, hN⟩ := (Dynamics.isTopologicallyMixing_clm_iff (B : E →L[𝕜] E)).mp hmix' U V
    hU_open hU_ne hV_open hV_ne
  refine eventually_atTop.mpr ⟨N, fun n hn ↦ ?_⟩
  obtain ⟨_, ⟨x, hxU, rfl⟩, hyV⟩ := hN n hn
  have hy_norm : 1 / 2 < ‖seqCoord 𝕜 ℤ j (((B : E →L[𝕜] E) ^ n) x)‖ :=
    half_lt_norm_of_norm_sub_one_lt_half hyV
  have hprod_cancel : (∏ i ∈ Finset.range n, w (j + (i : ℤ) + 1)) *
      (∏ i ∈ Finset.range n, (w (j + (i : ℤ) + 1))⁻¹) = 1 := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_eq_one fun i _ ↦ mul_inv_cancel₀ (hw (j + (i : ℤ) + 1))
  have hid : seqCoord 𝕜 ℤ j (((B : E →L[𝕜] E) ^ n) x) •
      (((B.symm : E →L[𝕜] E) ^ n) (HasBilateralBasisInt.e (𝕜 := 𝕜) (E := E) j)) =
      seqCoord 𝕜 ℤ (j + (n : ℤ)) x • HasBilateralBasisInt.e (𝕜 := 𝕜) (E := E) (j + (n : ℤ)) := by
    rw [biBackwardShiftCLE_toContinuousLinearMap, coord_biBackwardShiftCLM_pow,
      biBackwardShiftCLE_symm_pow_e, smul_smul, mul_right_comm, hprod_cancel, one_mul]
  have hle1 : (1 / 2) *
      q k (((B.symm : E →L[𝕜] E) ^ n) (HasBilateralBasisInt.e (𝕜 := 𝕜) (E := E) j)) ≤
      D * q m x := by
    calc (1 / 2) * q k (((B.symm : E →L[𝕜] E) ^ n) (HasBilateralBasisInt.e (𝕜 := 𝕜) (E := E) j))
        ≤ ‖seqCoord 𝕜 ℤ j (((B : E →L[𝕜] E) ^ n) x)‖ *
            q k (((B.symm : E →L[𝕜] E) ^ n) (HasBilateralBasisInt.e (𝕜 := 𝕜) (E := E) j)) :=
          mul_le_mul_of_nonneg_right hy_norm.le (apply_nonneg _ _)
      _ = q k (seqCoord 𝕜 ℤ (j + (n : ℤ)) x •
            HasBilateralBasisInt.e (𝕜 := 𝕜) (E := E) (j + (n : ℤ))) := by
          rw [← hid, map_smul_eq_mul]
      _ ≤ D * q m x := hbound x (j + (n : ℤ))
  have hlt : D * q m x < ε / 2 := by
    calc D * q m x < D * (ε / (2 * D)) := mul_lt_mul_of_pos_left hxU hD
      _ = ε / 2 := by field_simp [hD.ne']
  rw [sub_zero]; linarith

private lemma tendsto_span_e_of_tendsto_e {T : ℕ → E →L[𝕜] E}
    (hT : ∀ j : ℤ, Tendsto (fun k : ℕ ↦ T k (HasBilateralBasisInt.e (𝕜 := 𝕜) (E := E) j))
      atTop (𝓝 0)) {x : E}
    (hx : x ∈ (Submodule.span 𝕜 (Set.range (HasBilateralBasisInt.e (𝕜 := 𝕜) (E := E))) : Set E)) :
    Tendsto (fun k : ℕ ↦ T k x) atTop (𝓝 0) := by
  have := hFS.toIsFrechetSpace.isUniformAddGroup
  have : ContinuousSMul 𝕜 E := (PolynormableSpace.withSeminorms 𝕜 E).continuousSMul
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
  · rintro _ ⟨j, rfl⟩; exact hT j
  · simp only [map_zero]; exact tendsto_const_nhds
  · intro u v _ _ hu hv; simpa only [map_add, add_zero] using hu.add hv
  · intro c u _ hu; simpa only [map_smul, smul_zero] using hu.const_smul c

/-- **Topological transitivity criterion on Fréchet bilateral sequence spaces**: if an invertible
continuous linear operator `B : E ≃L[𝕜] E` satisfies `B^{n_k} e_j → 0` and `(B⁻¹)^{n_k} e_j → 0`
along a sequence `n : ℕ → ℕ` for every canonical vector `e_j`, then `B` is topologically
transitive. -/
theorem HasBilateralBasisInt.isTopologicallyTransitive_of_tendsto_pow_e (B : E ≃L[𝕜] E)
    {n : ℕ → ℕ}
    (hfwd : ∀ j : ℤ, Tendsto (fun k : ℕ ↦ ((B : E →L[𝕜] E) ^ n k)
      (HasBilateralBasisInt.e (𝕜 := 𝕜) (E := E) j)) atTop (𝓝 0))
    (hsymm : ∀ j : ℤ, Tendsto (fun k : ℕ ↦ ((B.symm : E →L[𝕜] E) ^ n k)
      (HasBilateralBasisInt.e (𝕜 := 𝕜) (E := E) j)) atTop (𝓝 0)) :
    Dynamics.IsTopologicallyTransitive ⇑B := by
  have := hFS.toIsFrechetSpace.isUniformAddGroup
  have hD := HasBilateralBasisInt.dense_span_e (𝕜 := 𝕜) (E := E)
  exact Dynamics.isTopologicallyTransitive_clm_of_dense_tendsto_zero (T := (B : E →L[𝕜] E)) hD hD
    (n := n) (S := fun k y ↦ ((B.symm : E →L[𝕜] E) ^ n k) y)
    (fun _ hx ↦ tendsto_span_e_of_tendsto_e hfwd hx)
    (fun _ hy ↦ tendsto_span_e_of_tendsto_e hsymm hy)
    (fun y _ ↦ tendsto_const_nhds.congr fun k ↦ (cle_pow_symm_pow_apply B (n k) y).symm)

/-- **Hypercyclicity criterion on separable Fréchet bilateral sequence spaces**: if `E` is
separable and `B^{n_k} e_j → 0` and `(B⁻¹)^{n_k} e_j → 0` for all `j : ℤ`, then `B` is
hypercyclic. -/
theorem HasBilateralBasisInt.isHypercyclic_of_tendsto_pow_e [TopologicalSpace.SeparableSpace E]
    (B : E ≃L[𝕜] E) {n : ℕ → ℕ}
    (hfwd : ∀ j : ℤ, Tendsto (fun k : ℕ ↦ ((B : E →L[𝕜] E) ^ n k)
      (HasBilateralBasisInt.e (𝕜 := 𝕜) (E := E) j)) atTop (𝓝 0))
    (hsymm : ∀ j : ℤ, Tendsto (fun k : ℕ ↦ ((B.symm : E →L[𝕜] E) ^ n k)
      (HasBilateralBasisInt.e (𝕜 := 𝕜) (E := E) j)) atTop (𝓝 0)) :
    Dynamics.IsHypercyclic (B : E →L[𝕜] E) := by
  have := hFS.toIsFrechetSpace.isUniformAddGroup
  have := hFS.toIsFrechetSpace.firstCountableTopology
  have : (𝓤 E).IsCountablyGenerated := IsUniformAddGroup.uniformity_countably_generated
  have := UniformSpace.secondCountable_of_separable E
  have := hFS.toIsFrechetSpace.baireSpace
  exact (HasBilateralBasisInt.isTopologicallyTransitive_of_tendsto_pow_e B hfwd hsymm).isHypercyclic

/-- **Grosse-Erdmann–Peris topological mixing characterization**: an invertible bilateral weighted
backward shift `B_w` on `E` is topologically mixing if and only if `B_w^n e_j → 0` and
`(B_w⁻¹)^n e_j → 0` as `n → ∞` for every `j : ℤ`. -/
theorem HasBilateralBasisInt.isTopologicallyMixing_iff {w : ℤ → 𝕜} (hw : ∀ j : ℤ, w j ≠ 0)
    (hmem : IsBiBackwardInv 𝕜 E w) (hinv : IsBiBackwardSymmInv 𝕜 E w) :
    Dynamics.IsTopologicallyMixing ⇑(biBackwardShiftCLE w hw hmem hinv) ↔
      (∀ j : ℤ, Tendsto (fun n : ℕ ↦ ((biBackwardShiftCLM w hmem) ^ n)
        (HasBilateralBasisInt.e (𝕜 := 𝕜) (E := E) j)) atTop (𝓝 0)) ∧
      (∀ j : ℤ, Tendsto (fun n : ℕ ↦
        (((biBackwardShiftCLE w hw hmem hinv).symm : E →L[𝕜] E) ^ n)
          (HasBilateralBasisInt.e (𝕜 := 𝕜) (E := E) j)) atTop (𝓝 0)) := by
  have := hFS.toIsFrechetSpace.isUniformAddGroup
  let B := biBackwardShiftCLE w hw hmem hinv
  have hcoe : (B : E →L[𝕜] E) = biBackwardShiftCLM w hmem :=
    biBackwardShiftCLE_toContinuousLinearMap w hw hmem hinv
  have hfn : (⇑B : E → E) = ⇑(biBackwardShiftCLM w hmem) := congrArg DFunLike.coe hcoe
  refine ⟨fun hmix ↦ ⟨HasBilateralBasisInt.tendsto_pow_e_of_isTopologicallyMixing hmem (hfn ▸ hmix),
    HasBilateralBasisInt.tendsto_symm_pow_e_of_isTopologicallyMixing hw hmem hinv hmix⟩, ?_⟩
  rintro ⟨hfwd, hsymm⟩
  have hfwd' : ∀ j : ℤ, Tendsto (fun k : ℕ ↦ ((B : E →L[𝕜] E) ^ k)
      (HasBilateralBasisInt.e (𝕜 := 𝕜) (E := E) j)) atTop (𝓝 0) := by
    simpa only [hcoe] using hfwd
  have hD := HasBilateralBasisInt.dense_span_e (𝕜 := 𝕜) (E := E)
  exact Dynamics.isTopologicallyMixing_clm_of_dense_tendsto_zero (T := (B : E →L[𝕜] E)) hD hD
    (S := fun k y ↦ ((B.symm : E →L[𝕜] E) ^ k) y)
    (fun _ hx ↦ tendsto_span_e_of_tendsto_e hfwd' hx)
    (fun _ hy ↦ tendsto_span_e_of_tendsto_e hsymm hy)
    (fun y _ ↦ tendsto_const_nhds.congr fun k ↦ (cle_pow_symm_pow_apply B k y).symm)

end AbstractDynamics

/-! ### Section 2: Separability of `RCLike` Scalars -/

private theorem separableSpace_rcLike (𝕜 : Type*) [RCLike 𝕜] :
    TopologicalSpace.SeparableSpace 𝕜 := by
  let φ : ℝ × ℝ → 𝕜 := fun p ↦ (p.1 : 𝕜) + (p.2 : 𝕜) * RCLike.I
  have hcont : Continuous φ :=
    (RCLike.continuous_ofReal.comp continuous_fst).add
      ((RCLike.continuous_ofReal.comp continuous_snd).mul continuous_const)
  have hrange : Set.range φ = Set.univ :=
    Set.eq_univ_of_forall fun z ↦ ⟨(RCLike.re z, RCLike.im z), RCLike.re_add_im z⟩
  rw [← TopologicalSpace.isSeparable_univ_iff, ← hrange]
  exact TopologicalSpace.isSeparable_range hcont

/-! ### Section 3: Canonical Instances, Shifts, and Salas–Rolewicz Criteria on `C₀(ℤ, 𝕜)` -/

section C0Int

/-- Canonical `IsFrechetSequenceSpace` structure on `C₀(ℤ, 𝕜)` with point evaluations
`ZeroAtInftyContinuousMap.evalCLM 𝕜`. -/
noncomputable instance instIsFrechetSequenceSpaceC0Int (𝕜 : Type*) [RCLike 𝕜] :
    IsFrechetSequenceSpace 𝕜 ℤ C₀(ℤ, 𝕜) where
  toIsFrechetSpace := IsFrechetSpace.of_normed
  coord := ZeroAtInftyContinuousMap.evalCLM 𝕜
  coord_injective _ _ h := DFunLike.ext _ _ fun j ↦ by
    simpa only [ZeroAtInftyContinuousMap.evalCLM_apply] using congrFun h j

@[simp, grind =] theorem seqCoord_c0_apply {𝕜 : Type*} [RCLike 𝕜] (j : ℤ) (f : C₀(ℤ, 𝕜)) :
    seqCoord 𝕜 ℤ j f = f j :=
  ZeroAtInftyContinuousMap.evalCLM_apply 𝕜 j f

/-- Canonical `HasBilateralBasisInt` structure on `C₀(ℤ, 𝕜)` given by
`e_j = ZeroAtInftyContinuousMap.single j 1`. -/
noncomputable instance instHasBilateralBasisIntC0 (𝕜 : Type*) [RCLike 𝕜] :
    HasBilateralBasisInt 𝕜 C₀(ℤ, 𝕜) :=
  HasBilateralBasisInt.ofHasSum (fun j : ℤ ↦ ZeroAtInftyContinuousMap.single j (1 : 𝕜))
    (fun i j ↦ by rw [seqCoord_c0_apply, ZeroAtInftyContinuousMap.single_apply])
    (fun f ↦ (ZeroAtInftyContinuousMap.hasSum_smul_single_one f).congr fun s ↦
      Finset.sum_congr rfl fun j _ ↦ by dsimp only; rw [seqCoord_c0_apply])

@[simp, grind =] theorem e_c0_eq_single (𝕜 : Type*) [RCLike 𝕜] (j : ℤ) :
    HasBilateralBasisInt.e (𝕜 := 𝕜) (E := C₀(ℤ, 𝕜)) j =
      ZeroAtInftyContinuousMap.single j (1 : 𝕜) :=
  IsFrechetSequenceSpace.ext (𝕜 := 𝕜) (J := ℤ) fun i ↦ by
    rw [HasBilateralBasisInt.coord_e, seqCoord_c0_apply, ZeroAtInftyContinuousMap.single_apply]

/-- `C₀(ℤ, 𝕜)` is separable for every `[RCLike 𝕜]`. -/
theorem separableSpace_c0_int (𝕜 : Type*) [RCLike 𝕜] :
    TopologicalSpace.SeparableSpace C₀(ℤ, 𝕜) := by
  have : TopologicalSpace.SeparableSpace 𝕜 := separableSpace_rcLike 𝕜
  set S : Set C₀(ℤ, 𝕜) := ⋃ j : ℤ, Set.range (ZeroAtInftyContinuousMap.singleCLM ℕ j)
  have hS : TopologicalSpace.IsSeparable S := .iUnion fun j ↦
    TopologicalSpace.isSeparable_range (ZeroAtInftyContinuousMap.singleCLM ℕ j).continuous
  rw [← TopologicalSpace.isSeparable_univ_iff]
  refine (hS.span (R := ℕ)).closure.mono fun f _ ↦
    mem_closure_of_tendsto (ZeroAtInftyContinuousMap.hasSum_single f)
      (Eventually.of_forall fun s ↦ Submodule.sum_mem _ fun j _ ↦
        Submodule.subset_span (Set.mem_iUnion.mpr ⟨j, f j,
          ZeroAtInftyContinuousMap.singleCLM_apply j (f j)⟩))

/-- Canonical `SeparableSpace` instance on `C₀(ℤ, 𝕜)` for every `[RCLike 𝕜]`. -/
instance instSeparableSpaceC0Int (𝕜 : Type*) [RCLike 𝕜] :
    TopologicalSpace.SeparableSpace C₀(ℤ, 𝕜) := separableSpace_c0_int 𝕜

private theorem tendsto_mul_shift_cofinite {𝕜 : Type*} [RCLike 𝕜] {u : ℤ → 𝕜}
    (hu : ∃ M : ℝ, ∀ j : ℤ, ‖u j‖ ≤ M) (e : ℤ ≃ ℤ) (f : C₀(ℤ, 𝕜)) :
    Tendsto (fun j : ℤ ↦ u j * f (e j)) cofinite (𝓝 0) := by
  obtain ⟨M, hM⟩ := hu
  have hf : Tendsto (fun j : ℤ ↦ ‖f (e j)‖) cofinite (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mp (f.tendsto_cofinite.comp e.injective.tendsto_cofinite)
  refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero (fun _ ↦ norm_nonneg _)
    (fun j ↦ ?_) (by simpa only [mul_zero] using hf.const_mul (max M 0)))
  rw [norm_mul]
  exact mul_le_mul ((hM j).trans (le_max_left M 0)) le_rfl (norm_nonneg _) (le_max_right M 0)

private theorem isBiBackwardInv_c0 {𝕜 : Type*} [RCLike 𝕜] {w : ℤ → 𝕜}
    (hbdd : ∃ M : ℝ, ∀ j : ℤ, ‖w j‖ ≤ M) : IsBiBackwardInv 𝕜 C₀(ℤ, 𝕜) w := fun f ↦
  let ⟨M, hM⟩ := hbdd
  ⟨ZeroAtInftyContinuousMap.mkOfDiscrete (fun j ↦ w (j + 1) * f (j + 1))
    (tendsto_mul_shift_cofinite ⟨M, fun j ↦ hM (j + 1)⟩ (Equiv.addRight 1) f),
    fun j ↦ by
      rw [seqCoord_c0_apply, seqCoord_c0_apply]
      exact congrFun (ZeroAtInftyContinuousMap.coe_mkOfDiscrete _ _) j⟩

private theorem isBiBackwardSymmInv_c0 {𝕜 : Type*} [RCLike 𝕜] {w : ℤ → 𝕜}
    (hpos : ∃ m : ℝ, 0 < m ∧ ∀ j : ℤ, m ≤ ‖w j‖) : IsBiBackwardSymmInv 𝕜 C₀(ℤ, 𝕜) w := fun f ↦ by
  obtain ⟨m, hm, hmw⟩ := hpos
  refine ⟨ZeroAtInftyContinuousMap.mkOfDiscrete (fun j ↦ (w j)⁻¹ * f (j - 1))
    (tendsto_mul_shift_cofinite ⟨m⁻¹, fun j ↦ ?_⟩ (Equiv.subRight 1) f), fun j ↦ ?_⟩
  · rw [norm_inv]; exact inv_anti₀ hm (hmw j)
  · rw [seqCoord_c0_apply, seqCoord_c0_apply]
    exact congrFun (ZeroAtInftyContinuousMap.coe_mkOfDiscrete _ _) j

private theorem ne_zero_of_pos_norm_lb {𝕜 : Type*} [NormedField 𝕜] {w : ℤ → 𝕜}
    (hpos : ∃ m : ℝ, 0 < m ∧ ∀ j : ℤ, m ≤ ‖w j‖) (j : ℤ) : w j ≠ 0 := by
  obtain ⟨m, hm, hmw⟩ := hpos
  exact norm_pos_iff.mp (hm.trans_le (hmw j))

/-- **Invertible bilateral weighted backward shift on `C₀(ℤ, 𝕜)`**: when `w : ℤ → 𝕜` is bounded
above and bounded away from `0`, `B_w(f)_j = w (j + 1) * f (j + 1)` defines a topological linear
automorphism `C₀(ℤ, 𝕜) ≃L[𝕜] C₀(ℤ, 𝕜)`. -/
noncomputable def c0BiWeightedBackwardShiftCLE {𝕜 : Type*} [RCLike 𝕜] (w : ℤ → 𝕜)
    (hbdd : ∃ M : ℝ, ∀ j : ℤ, ‖w j‖ ≤ M) (hpos : ∃ m : ℝ, 0 < m ∧ ∀ j : ℤ, m ≤ ‖w j‖) :
    C₀(ℤ, 𝕜) ≃L[𝕜] C₀(ℤ, 𝕜) :=
  biBackwardShiftCLE w (ne_zero_of_pos_norm_lb hpos) (isBiBackwardInv_c0 hbdd)
    (isBiBackwardSymmInv_c0 hpos)

@[simp, grind =] theorem c0BiWeightedBackwardShiftCLE_apply {𝕜 : Type*} [RCLike 𝕜] (w : ℤ → 𝕜)
    (hbdd : ∃ M : ℝ, ∀ j : ℤ, ‖w j‖ ≤ M) (hpos : ∃ m : ℝ, 0 < m ∧ ∀ j : ℤ, m ≤ ‖w j‖)
    (f : C₀(ℤ, 𝕜)) (j : ℤ) :
    c0BiWeightedBackwardShiftCLE w hbdd hpos f j = w (j + 1) * f (j + 1) := by
  have h := coord_biBackwardShiftCLE (𝕜 := 𝕜) (E := C₀(ℤ, 𝕜)) w (ne_zero_of_pos_norm_lb hpos)
    (isBiBackwardInv_c0 hbdd) (isBiBackwardSymmInv_c0 hpos) f j
  rwa [seqCoord_c0_apply, seqCoord_c0_apply, ← c0BiWeightedBackwardShiftCLE] at h

@[simp, grind =] theorem c0BiWeightedBackwardShiftCLE_symm_apply {𝕜 : Type*} [RCLike 𝕜]
    (w : ℤ → 𝕜) (hbdd : ∃ M : ℝ, ∀ j : ℤ, ‖w j‖ ≤ M)
    (hpos : ∃ m : ℝ, 0 < m ∧ ∀ j : ℤ, m ≤ ‖w j‖) (f : C₀(ℤ, 𝕜)) (j : ℤ) :
    (c0BiWeightedBackwardShiftCLE w hbdd hpos).symm f j = (w j)⁻¹ * f (j - 1) := by
  have h := coord_biBackwardShiftCLE_symm (𝕜 := 𝕜) (E := C₀(ℤ, 𝕜)) w (ne_zero_of_pos_norm_lb hpos)
    (isBiBackwardInv_c0 hbdd) (isBiBackwardSymmInv_c0 hpos) f j
  rwa [seqCoord_c0_apply, seqCoord_c0_apply, ← c0BiWeightedBackwardShiftCLE] at h

/-- Exact action of `B_w^n` on a canonical unit vector `single j 1` in `C₀(ℤ, 𝕜)`. -/
theorem c0BiWeightedBackwardShiftCLE_pow_single {𝕜 : Type*} [RCLike 𝕜] (w : ℤ → 𝕜)
    (hbdd : ∃ M : ℝ, ∀ j : ℤ, ‖w j‖ ≤ M) (hpos : ∃ m : ℝ, 0 < m ∧ ∀ j : ℤ, m ≤ ‖w j‖)
    (n : ℕ) (j : ℤ) :
    ((c0BiWeightedBackwardShiftCLE w hbdd hpos : C₀(ℤ, 𝕜) →L[𝕜] C₀(ℤ, 𝕜)) ^ n)
        (ZeroAtInftyContinuousMap.single j (1 : 𝕜)) =
      ZeroAtInftyContinuousMap.single (j - (n : ℤ))
        (∏ i ∈ Finset.range n, w (j - (n : ℤ) + (i : ℤ) + 1)) := by
  have h := biBackwardShiftCLM_pow_e (𝕜 := 𝕜) (E := C₀(ℤ, 𝕜)) w (isBiBackwardInv_c0 hbdd) n j
  rw [e_c0_eq_single, e_c0_eq_single, ZeroAtInftyContinuousMap.smul_single_one] at h
  rwa [c0BiWeightedBackwardShiftCLE, biBackwardShiftCLE_toContinuousLinearMap]

/-- Exact action of `(B_w⁻¹)^n` on a canonical unit vector `single j 1` in `C₀(ℤ, 𝕜)`. -/
theorem c0BiWeightedBackwardShiftCLE_symm_pow_single {𝕜 : Type*} [RCLike 𝕜] (w : ℤ → 𝕜)
    (hbdd : ∃ M : ℝ, ∀ j : ℤ, ‖w j‖ ≤ M) (hpos : ∃ m : ℝ, 0 < m ∧ ∀ j : ℤ, m ≤ ‖w j‖)
    (n : ℕ) (j : ℤ) :
    (((c0BiWeightedBackwardShiftCLE w hbdd hpos).symm : C₀(ℤ, 𝕜) →L[𝕜] C₀(ℤ, 𝕜)) ^ n)
        (ZeroAtInftyContinuousMap.single j (1 : 𝕜)) =
      ZeroAtInftyContinuousMap.single (j + (n : ℤ))
        (∏ i ∈ Finset.range n, (w (j + (i : ℤ) + 1))⁻¹) := by
  have h := biBackwardShiftCLE_symm_pow_e (𝕜 := 𝕜) (E := C₀(ℤ, 𝕜)) w
    (ne_zero_of_pos_norm_lb hpos) (isBiBackwardInv_c0 hbdd) (isBiBackwardSymmInv_c0 hpos) n j
  rwa [e_c0_eq_single, e_c0_eq_single, ZeroAtInftyContinuousMap.smul_single_one,
    ← c0BiWeightedBackwardShiftCLE] at h

/-- Exact single-vector norm formula `‖B_w^n e_j‖ = ∏_{i=0}^{n-1} ‖w (j - n + i + 1)‖` on
`C₀(ℤ, 𝕜)`. -/
@[simp, grind =] theorem norm_c0BiWeightedBackwardShiftCLE_pow_single {𝕜 : Type*} [RCLike 𝕜]
    (w : ℤ → 𝕜) (hbdd : ∃ M : ℝ, ∀ j : ℤ, ‖w j‖ ≤ M)
    (hpos : ∃ m : ℝ, 0 < m ∧ ∀ j : ℤ, m ≤ ‖w j‖) (n : ℕ) (j : ℤ) :
    ‖((c0BiWeightedBackwardShiftCLE w hbdd hpos : C₀(ℤ, 𝕜) →L[𝕜] C₀(ℤ, 𝕜)) ^ n)
        (ZeroAtInftyContinuousMap.single j (1 : 𝕜))‖ =
      ∏ i ∈ Finset.range n, ‖w (j - (n : ℤ) + (i : ℤ) + 1)‖ := by
  rw [c0BiWeightedBackwardShiftCLE_pow_single, ZeroAtInftyContinuousMap.norm_single, norm_prod]

/-- Exact single-vector inverse norm formula
`‖(B_w⁻¹)^n e_j‖ = ∏_{i=0}^{n-1} ‖w (j + i + 1)‖⁻¹` on `C₀(ℤ, 𝕜)`. -/
@[simp, grind =] theorem norm_c0BiWeightedBackwardShiftCLE_symm_pow_single {𝕜 : Type*} [RCLike 𝕜]
    (w : ℤ → 𝕜) (hbdd : ∃ M : ℝ, ∀ j : ℤ, ‖w j‖ ≤ M)
    (hpos : ∃ m : ℝ, 0 < m ∧ ∀ j : ℤ, m ≤ ‖w j‖) (n : ℕ) (j : ℤ) :
    ‖(((c0BiWeightedBackwardShiftCLE w hbdd hpos).symm : C₀(ℤ, 𝕜) →L[𝕜] C₀(ℤ, 𝕜)) ^ n)
        (ZeroAtInftyContinuousMap.single j (1 : 𝕜))‖ =
      ∏ i ∈ Finset.range n, ‖w (j + (i : ℤ) + 1)‖⁻¹ := by
  rw [c0BiWeightedBackwardShiftCLE_symm_pow_single, ZeroAtInftyContinuousMap.norm_single,
    norm_prod]
  exact Finset.prod_congr rfl fun _ _ ↦ norm_inv _

/-- **Salas–Rolewicz topological transitivity criterion on `C₀(ℤ, 𝕜)`**: if there exists a strictly
increasing sequence `n : ℕ → ℕ` along which `‖B_w^{n_k} e_j‖ → 0` and `‖(B_w⁻¹)^{n_k} e_j‖ → 0`
for every `j : ℤ`, then `B_w` is topologically transitive. -/
theorem isTopologicallyTransitive_c0BiWeightedBackwardShiftCLE {𝕜 : Type*} [RCLike 𝕜]
    (w : ℤ → 𝕜) (hbdd : ∃ M : ℝ, ∀ j : ℤ, ‖w j‖ ≤ M)
    (hpos : ∃ m : ℝ, 0 < m ∧ ∀ j : ℤ, m ≤ ‖w j‖)
    (h : ∃ n : ℕ → ℕ, StrictMono n ∧
      (∀ j : ℤ, Tendsto (fun k : ℕ ↦
        ‖((c0BiWeightedBackwardShiftCLE w hbdd hpos : C₀(ℤ, 𝕜) →L[𝕜] C₀(ℤ, 𝕜)) ^ n k)
          (ZeroAtInftyContinuousMap.single j (1 : 𝕜))‖) atTop (𝓝 0)) ∧
      (∀ j : ℤ, Tendsto (fun k : ℕ ↦
        ‖(((c0BiWeightedBackwardShiftCLE w hbdd hpos).symm : C₀(ℤ, 𝕜) →L[𝕜] C₀(ℤ, 𝕜)) ^ n k)
          (ZeroAtInftyContinuousMap.single j (1 : 𝕜))‖) atTop (𝓝 0))) :
    Dynamics.IsTopologicallyTransitive ⇑(c0BiWeightedBackwardShiftCLE w hbdd hpos) := by
  obtain ⟨n, -, hfwd, hsymm⟩ := h
  refine HasBilateralBasisInt.isTopologicallyTransitive_of_tendsto_pow_e
    (c0BiWeightedBackwardShiftCLE w hbdd hpos) (n := n) (fun j ↦ ?_) (fun j ↦ ?_)
  · rw [e_c0_eq_single]; exact tendsto_zero_iff_norm_tendsto_zero.mpr (hfwd j)
  · rw [e_c0_eq_single]; exact tendsto_zero_iff_norm_tendsto_zero.mpr (hsymm j)

/-- **Salas–Rolewicz hypercyclicity criterion on `C₀(ℤ, 𝕜)`**: if there exists `StrictMono n` such
that `‖B_w^{n_k} e_j‖ → 0` and `‖(B_w⁻¹)^{n_k} e_j‖ → 0` for every `j : ℤ`, then `B_w` is
hypercyclic. -/
theorem isHypercyclic_c0BiWeightedBackwardShiftCLE {𝕜 : Type*} [RCLike 𝕜]
    (w : ℤ → 𝕜) (hbdd : ∃ M : ℝ, ∀ j : ℤ, ‖w j‖ ≤ M)
    (hpos : ∃ m : ℝ, 0 < m ∧ ∀ j : ℤ, m ≤ ‖w j‖)
    (h : ∃ n : ℕ → ℕ, StrictMono n ∧
      (∀ j : ℤ, Tendsto (fun k : ℕ ↦
        ‖((c0BiWeightedBackwardShiftCLE w hbdd hpos : C₀(ℤ, 𝕜) →L[𝕜] C₀(ℤ, 𝕜)) ^ n k)
          (ZeroAtInftyContinuousMap.single j (1 : 𝕜))‖) atTop (𝓝 0)) ∧
      (∀ j : ℤ, Tendsto (fun k : ℕ ↦
        ‖(((c0BiWeightedBackwardShiftCLE w hbdd hpos).symm : C₀(ℤ, 𝕜) →L[𝕜] C₀(ℤ, 𝕜)) ^ n k)
          (ZeroAtInftyContinuousMap.single j (1 : 𝕜))‖) atTop (𝓝 0))) :
    Dynamics.IsHypercyclic
      (c0BiWeightedBackwardShiftCLE w hbdd hpos : C₀(ℤ, 𝕜) →L[𝕜] C₀(ℤ, 𝕜)) := by
  obtain ⟨n, -, hfwd, hsymm⟩ := h
  refine HasBilateralBasisInt.isHypercyclic_of_tendsto_pow_e
    (c0BiWeightedBackwardShiftCLE w hbdd hpos) (n := n) (fun j ↦ ?_) (fun j ↦ ?_)
  · rw [e_c0_eq_single]; exact tendsto_zero_iff_norm_tendsto_zero.mpr (hfwd j)
  · rw [e_c0_eq_single]; exact tendsto_zero_iff_norm_tendsto_zero.mpr (hsymm j)

end C0Int

/-! ### Section 4: Canonical Instances, Shifts, and Salas–Rolewicz Criteria on `ℓ^p(ℤ, 𝕜)` -/

section LpInt

/-- Canonical `IsFrechetSequenceSpace` structure on `lp (fun _ : ℤ ↦ 𝕜) p` (`1 ≤ p ≤ ∞`) with
point evaluations `lp.evalCLM 𝕜 (fun _ : ℤ ↦ 𝕜) p`. -/
noncomputable instance instIsFrechetSequenceSpaceLpInt (𝕜 : Type*) [RCLike 𝕜] (p : ℝ≥0∞)
    [Fact (1 ≤ p)] : IsFrechetSequenceSpace 𝕜 ℤ (lp (fun _ : ℤ ↦ 𝕜) p) where
  toIsFrechetSpace := IsFrechetSpace.of_normed
  coord := lp.evalCLM 𝕜 (fun _ : ℤ ↦ 𝕜) p
  coord_injective _ _ h := lp.ext (funext fun j ↦ by
    simpa only [lp.evalCLM_apply] using congrFun h j)

@[simp, grind =] theorem seqCoord_lp_apply {𝕜 : Type*} [RCLike 𝕜] {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (j : ℤ) (f : lp (fun _ : ℤ ↦ 𝕜) p) : seqCoord 𝕜 ℤ j f = f j :=
  lp.evalCLM_apply j f

/-- Canonical `HasBilateralBasisInt` structure on `lp (fun _ : ℤ ↦ 𝕜) p` for `1 ≤ p < ∞`
(`p ≠ ⊤`), with canonical vectors `e_j = lp.single p j 1`. -/
@[instance_reducible] noncomputable def hasBilateralBasisIntLp (𝕜 : Type*) [RCLike 𝕜] (p : ℝ≥0∞)
    [Fact (1 ≤ p)] (hp : p ≠ ⊤) : HasBilateralBasisInt 𝕜 (lp (fun _ : ℤ ↦ 𝕜) p) :=
  HasBilateralBasisInt.ofHasSum (fun j : ℤ ↦ lp.single p j (1 : 𝕜))
    (fun i j ↦ by rw [seqCoord_lp_apply, lp.single_apply, Pi.single_apply])
    (fun f ↦ (lp.hasSum_single hp f).congr fun s ↦ Finset.sum_congr rfl fun j _ ↦
      lp.ext <| funext fun i ↦ by
        rw [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, seqCoord_lp_apply,
          lp.single_apply, lp.single_apply, Pi.single_apply, Pi.single_apply, mul_ite, mul_one,
          mul_zero])

/-- The `j`-th canonical bilateral basis vector of `hasBilateralBasisIntLp` is `lp.single p j 1`. -/
theorem hasBilateralBasisIntLp_e (𝕜 : Type*) [RCLike 𝕜] (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ⊤)
    (j : ℤ) : (hasBilateralBasisIntLp 𝕜 p hp).e j = lp.single p j (1 : 𝕜) :=
  IsFrechetSequenceSpace.ext (𝕜 := 𝕜) (J := ℤ) fun i ↦ by
    rw [@HasBilateralBasisInt.coord_e 𝕜 _ (lp (fun _ : ℤ ↦ 𝕜) p) _ _ _ _
      (hasBilateralBasisIntLp 𝕜 p hp), seqCoord_lp_apply, lp.single_apply, Pi.single_apply]

/-- `lp (fun _ : ℤ ↦ 𝕜) p` is separable whenever `[Fact (1 ≤ p)]` and `p ≠ ⊤`. -/
theorem separableSpace_lp_int (𝕜 : Type*) [RCLike 𝕜] (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ⊤) :
    TopologicalSpace.SeparableSpace (lp (fun _ : ℤ ↦ 𝕜) p) := by
  have : TopologicalSpace.SeparableSpace 𝕜 := separableSpace_rcLike 𝕜
  exact lp.separableSpace hp

private theorem memℓp_mul_equiv {𝕜 : Type*} [RCLike 𝕜] {p : ℝ≥0∞} [Fact (1 ≤ p)] {u : ℤ → 𝕜}
    (hu : ∃ M : ℝ, ∀ j : ℤ, ‖u j‖ ≤ M) (e : ℤ ≃ ℤ) (f : lp (fun _ : ℤ ↦ 𝕜) p) :
    Memℓp (fun j : ℤ ↦ u j * f (e j)) p := by
  obtain ⟨M, hM⟩ := hu
  let C : ℝ := max M 0
  have hC : 0 ≤ C := le_max_right M 0
  have hpt (j : ℤ) : ‖u j * f (e j)‖ ≤ C * ‖f (e j)‖ := by
    rw [norm_mul]
    exact mul_le_mul ((hM j).trans (le_max_left M 0)) le_rfl (norm_nonneg _) hC
  rcases eq_or_ne p ⊤ with rfl | hp_top
  · obtain ⟨B, hB⟩ := f.memℓp.bddAbove
    refine memℓp_infty ⟨C * max B 0, ?_⟩
    rintro _ ⟨j, rfl⟩
    exact (hpt j).trans (mul_le_mul_of_nonneg_left ((hB ⟨e j, rfl⟩).trans (le_max_left B 0)) hC)
  · have hp_pos : 0 < p.toReal :=
      ENNReal.toReal_pos (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne' hp_top
    have hsum : Summable (fun j : ℤ ↦ C ^ p.toReal * ‖f (e j)‖ ^ p.toReal) :=
      (e.summable_iff.mpr (f.memℓp.summable hp_pos)).mul_left (C ^ p.toReal)
    refine memℓp_gen (hsum.of_nonneg_of_le (fun _ ↦ by positivity) fun j ↦ ?_)
    calc ‖u j * f (e j)‖ ^ p.toReal
        ≤ (C * ‖f (e j)‖) ^ p.toReal := Real.rpow_le_rpow (norm_nonneg _) (hpt j) hp_pos.le
      _ = C ^ p.toReal * ‖f (e j)‖ ^ p.toReal := Real.mul_rpow hC (norm_nonneg _)

private theorem isBiBackwardInv_lp {𝕜 : Type*} [RCLike 𝕜] {p : ℝ≥0∞} [Fact (1 ≤ p)] {w : ℤ → 𝕜}
    (hbdd : ∃ M : ℝ, ∀ j : ℤ, ‖w j‖ ≤ M) :
    IsBiBackwardInv 𝕜 (lp (fun _ : ℤ ↦ 𝕜) p) w := fun f ↦
  let ⟨M, hM⟩ := hbdd
  ⟨⟨fun j ↦ w (j + 1) * f (j + 1),
    memℓp_mul_equiv ⟨M, fun j ↦ hM (j + 1)⟩ (Equiv.addRight 1) f⟩,
    fun j ↦ by rw [seqCoord_lp_apply, seqCoord_lp_apply]; rfl⟩

private theorem isBiBackwardSymmInv_lp {𝕜 : Type*} [RCLike 𝕜] {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {w : ℤ → 𝕜} (hpos : ∃ m : ℝ, 0 < m ∧ ∀ j : ℤ, m ≤ ‖w j‖) :
    IsBiBackwardSymmInv 𝕜 (lp (fun _ : ℤ ↦ 𝕜) p) w := fun f ↦ by
  obtain ⟨m, hm, hmw⟩ := hpos
  refine ⟨⟨fun j ↦ (w j)⁻¹ * f (j - 1),
    memℓp_mul_equiv ⟨m⁻¹, fun j ↦ ?_⟩ (Equiv.subRight 1) f⟩,
    fun j ↦ by rw [seqCoord_lp_apply, seqCoord_lp_apply]; rfl⟩
  rw [norm_inv]; exact inv_anti₀ hm (hmw j)

/-- **Invertible bilateral weighted backward shift on `lp (fun _ : ℤ ↦ 𝕜) p`** (`1 ≤ p ≤ ∞`):
when `w : ℤ → 𝕜` is bounded above and bounded away from `0`, `B_w(f)_j = w (j + 1) * f (j + 1)`
defines a topological linear automorphism `lp (fun _ : ℤ ↦ 𝕜) p ≃L[𝕜] lp (fun _ : ℤ ↦ 𝕜) p`. -/
noncomputable def lpBiWeightedBackwardShiftCLE {𝕜 : Type*} [RCLike 𝕜] (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (w : ℤ → 𝕜) (hbdd : ∃ M : ℝ, ∀ j : ℤ, ‖w j‖ ≤ M)
    (hpos : ∃ m : ℝ, 0 < m ∧ ∀ j : ℤ, m ≤ ‖w j‖) :
    lp (fun _ : ℤ ↦ 𝕜) p ≃L[𝕜] lp (fun _ : ℤ ↦ 𝕜) p :=
  biBackwardShiftCLE w (ne_zero_of_pos_norm_lb hpos) (isBiBackwardInv_lp hbdd)
    (isBiBackwardSymmInv_lp hpos)

@[simp, grind =] theorem lpBiWeightedBackwardShiftCLE_apply {𝕜 : Type*} [RCLike 𝕜] (p : ℝ≥0∞)
    [Fact (1 ≤ p)] (w : ℤ → 𝕜) (hbdd : ∃ M : ℝ, ∀ j : ℤ, ‖w j‖ ≤ M)
    (hpos : ∃ m : ℝ, 0 < m ∧ ∀ j : ℤ, m ≤ ‖w j‖) (f : lp (fun _ : ℤ ↦ 𝕜) p) (j : ℤ) :
    lpBiWeightedBackwardShiftCLE p w hbdd hpos f j = w (j + 1) * f (j + 1) := by
  have h := coord_biBackwardShiftCLE (𝕜 := 𝕜) (E := lp (fun _ : ℤ ↦ 𝕜) p) w
    (ne_zero_of_pos_norm_lb hpos) (isBiBackwardInv_lp hbdd) (isBiBackwardSymmInv_lp hpos) f j
  rwa [seqCoord_lp_apply, seqCoord_lp_apply, ← lpBiWeightedBackwardShiftCLE] at h

@[simp, grind =] theorem lpBiWeightedBackwardShiftCLE_symm_apply {𝕜 : Type*} [RCLike 𝕜] (p : ℝ≥0∞)
    [Fact (1 ≤ p)] (w : ℤ → 𝕜) (hbdd : ∃ M : ℝ, ∀ j : ℤ, ‖w j‖ ≤ M)
    (hpos : ∃ m : ℝ, 0 < m ∧ ∀ j : ℤ, m ≤ ‖w j‖) (f : lp (fun _ : ℤ ↦ 𝕜) p) (j : ℤ) :
    (lpBiWeightedBackwardShiftCLE p w hbdd hpos).symm f j = (w j)⁻¹ * f (j - 1) := by
  have h := coord_biBackwardShiftCLE_symm (𝕜 := 𝕜) (E := lp (fun _ : ℤ ↦ 𝕜) p) w
    (ne_zero_of_pos_norm_lb hpos) (isBiBackwardInv_lp hbdd) (isBiBackwardSymmInv_lp hpos) f j
  rwa [seqCoord_lp_apply, seqCoord_lp_apply, ← lpBiWeightedBackwardShiftCLE] at h

/-- Exact action of `B_w^n` on `lp.single p j 1` in `lp (fun _ : ℤ ↦ 𝕜) p` (`1 ≤ p ≤ ∞`). -/
theorem lpBiWeightedBackwardShiftCLE_pow_single {𝕜 : Type*} [RCLike 𝕜] (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (w : ℤ → 𝕜) (hbdd : ∃ M : ℝ, ∀ j : ℤ, ‖w j‖ ≤ M)
    (hpos : ∃ m : ℝ, 0 < m ∧ ∀ j : ℤ, m ≤ ‖w j‖) (n : ℕ) (j : ℤ) :
    ((lpBiWeightedBackwardShiftCLE p w hbdd hpos :
        lp (fun _ : ℤ ↦ 𝕜) p →L[𝕜] lp (fun _ : ℤ ↦ 𝕜) p) ^ n) (lp.single p j (1 : 𝕜)) =
      lp.single p (j - (n : ℤ)) (∏ i ∈ Finset.range n, w (j - (n : ℤ) + (i : ℤ) + 1)) := by
  refine lp.ext (funext fun m ↦ ?_)
  have h1 := coord_biBackwardShiftCLM_pow (𝕜 := 𝕜) (E := lp (fun _ : ℤ ↦ 𝕜) p) w
    (isBiBackwardInv_lp hbdd) n (lp.single p j (1 : 𝕜)) m
  rw [seqCoord_lp_apply, seqCoord_lp_apply, lp.single_apply, Pi.single_apply] at h1
  rw [lpBiWeightedBackwardShiftCLE, biBackwardShiftCLE_toContinuousLinearMap, h1,
    lp.single_apply, Pi.single_apply]
  by_cases hm : m = j - (n : ℤ)
  · subst hm; simp
  · have hmn : m + (n : ℤ) ≠ j := by omega
    simp [hm, hmn]

/-- Exact action of `(B_w⁻¹)^n` on `lp.single p j 1` in `lp (fun _ : ℤ ↦ 𝕜) p` (`1 ≤ p ≤ ∞`). -/
theorem lpBiWeightedBackwardShiftCLE_symm_pow_single {𝕜 : Type*} [RCLike 𝕜] (p : ℝ≥0∞)
    [Fact (1 ≤ p)] (w : ℤ → 𝕜) (hbdd : ∃ M : ℝ, ∀ j : ℤ, ‖w j‖ ≤ M)
    (hpos : ∃ m : ℝ, 0 < m ∧ ∀ j : ℤ, m ≤ ‖w j‖) (n : ℕ) (j : ℤ) :
    (((lpBiWeightedBackwardShiftCLE p w hbdd hpos).symm :
        lp (fun _ : ℤ ↦ 𝕜) p →L[𝕜] lp (fun _ : ℤ ↦ 𝕜) p) ^ n) (lp.single p j (1 : 𝕜)) =
      lp.single p (j + (n : ℤ)) (∏ i ∈ Finset.range n, (w (j + (i : ℤ) + 1))⁻¹) := by
  refine lp.ext (funext fun m ↦ ?_)
  have h1 := coord_biBackwardShiftCLE_symm_pow (𝕜 := 𝕜) (E := lp (fun _ : ℤ ↦ 𝕜) p) w
    (ne_zero_of_pos_norm_lb hpos) (isBiBackwardInv_lp hbdd) (isBiBackwardSymmInv_lp hpos) n
    (lp.single p j (1 : 𝕜)) m
  rw [seqCoord_lp_apply, seqCoord_lp_apply, lp.single_apply, Pi.single_apply] at h1
  rw [lpBiWeightedBackwardShiftCLE, h1, lp.single_apply, Pi.single_apply]
  by_cases hm : m = j + (n : ℤ)
  · subst hm; simp [add_sub_cancel_right]
  · have hmn : m - (n : ℤ) ≠ j := by omega
    simp [hm, hmn]

/-- Exact single-vector norm formula `‖B_w^n e_j‖ = ∏_{i=0}^{n-1} ‖w (j - n + i + 1)‖` on
`lp (fun _ : ℤ ↦ 𝕜) p` (`1 ≤ p ≤ ∞`). -/
@[simp, grind =] theorem norm_lpBiWeightedBackwardShiftCLE_pow_single {𝕜 : Type*} [RCLike 𝕜]
    (p : ℝ≥0∞) [Fact (1 ≤ p)] (w : ℤ → 𝕜) (hbdd : ∃ M : ℝ, ∀ j : ℤ, ‖w j‖ ≤ M)
    (hpos : ∃ m : ℝ, 0 < m ∧ ∀ j : ℤ, m ≤ ‖w j‖) (n : ℕ) (j : ℤ) :
    ‖((lpBiWeightedBackwardShiftCLE p w hbdd hpos :
        lp (fun _ : ℤ ↦ 𝕜) p →L[𝕜] lp (fun _ : ℤ ↦ 𝕜) p) ^ n) (lp.single p j (1 : 𝕜))‖ =
      ∏ i ∈ Finset.range n, ‖w (j - (n : ℤ) + (i : ℤ) + 1)‖ := by
  rw [lpBiWeightedBackwardShiftCLE_pow_single,
    lp.norm_single (zero_lt_one.trans_le (Fact.out : 1 ≤ p)), norm_prod]

/-- Exact single-vector inverse norm formula
`‖(B_w⁻¹)^n e_j‖ = ∏_{i=0}^{n-1} ‖w (j + i + 1)‖⁻¹` on `lp (fun _ : ℤ ↦ 𝕜) p` (`1 ≤ p ≤ ∞`). -/
@[simp, grind =] theorem norm_lpBiWeightedBackwardShiftCLE_symm_pow_single {𝕜 : Type*} [RCLike 𝕜]
    (p : ℝ≥0∞) [Fact (1 ≤ p)] (w : ℤ → 𝕜) (hbdd : ∃ M : ℝ, ∀ j : ℤ, ‖w j‖ ≤ M)
    (hpos : ∃ m : ℝ, 0 < m ∧ ∀ j : ℤ, m ≤ ‖w j‖) (n : ℕ) (j : ℤ) :
    ‖(((lpBiWeightedBackwardShiftCLE p w hbdd hpos).symm :
        lp (fun _ : ℤ ↦ 𝕜) p →L[𝕜] lp (fun _ : ℤ ↦ 𝕜) p) ^ n) (lp.single p j (1 : 𝕜))‖ =
      ∏ i ∈ Finset.range n, ‖w (j + (i : ℤ) + 1)‖⁻¹ := by
  rw [lpBiWeightedBackwardShiftCLE_symm_pow_single,
    lp.norm_single (zero_lt_one.trans_le (Fact.out : 1 ≤ p)), norm_prod]
  exact Finset.prod_congr rfl fun _ _ ↦ norm_inv _

/-- **Salas–Rolewicz topological transitivity criterion on `lp (fun _ : ℤ ↦ 𝕜) p`** (`1 ≤ p < ∞`):
if there exists `StrictMono n` such that `‖B_w^{n_k} e_j‖ → 0` and `‖(B_w⁻¹)^{n_k} e_j‖ → 0` for
every `j : ℤ`, then `B_w` is topologically transitive. -/
theorem isTopologicallyTransitive_lpBiWeightedBackwardShiftCLE {𝕜 : Type*} [RCLike 𝕜] (p : ℝ≥0∞)
    [Fact (1 ≤ p)] (hp : p ≠ ⊤) (w : ℤ → 𝕜) (hbdd : ∃ M : ℝ, ∀ j : ℤ, ‖w j‖ ≤ M)
    (hpos : ∃ m : ℝ, 0 < m ∧ ∀ j : ℤ, m ≤ ‖w j‖)
    (h : ∃ n : ℕ → ℕ, StrictMono n ∧
      (∀ j : ℤ, Tendsto (fun k : ℕ ↦
        ‖((lpBiWeightedBackwardShiftCLE p w hbdd hpos :
            lp (fun _ : ℤ ↦ 𝕜) p →L[𝕜] lp (fun _ : ℤ ↦ 𝕜) p) ^ n k)
          (lp.single p j (1 : 𝕜))‖) atTop (𝓝 0)) ∧
      (∀ j : ℤ, Tendsto (fun k : ℕ ↦
        ‖(((lpBiWeightedBackwardShiftCLE p w hbdd hpos).symm :
            lp (fun _ : ℤ ↦ 𝕜) p →L[𝕜] lp (fun _ : ℤ ↦ 𝕜) p) ^ n k)
          (lp.single p j (1 : 𝕜))‖) atTop (𝓝 0))) :
    Dynamics.IsTopologicallyTransitive ⇑(lpBiWeightedBackwardShiftCLE p w hbdd hpos) := by
  let instB : HasBilateralBasisInt 𝕜 (lp (fun _ : ℤ ↦ 𝕜) p) := hasBilateralBasisIntLp 𝕜 p hp
  have he (j : ℤ) : @HasBilateralBasisInt.e 𝕜 _ (lp (fun _ : ℤ ↦ 𝕜) p) _ _ _ _ instB j =
      lp.single p j (1 : 𝕜) := hasBilateralBasisIntLp_e 𝕜 p hp j
  obtain ⟨n, -, hfwd, hsymm⟩ := h
  exact @HasBilateralBasisInt.isTopologicallyTransitive_of_tendsto_pow_e 𝕜 (lp (fun _ : ℤ ↦ 𝕜) p)
    _ _ _ _ _ instB (lpBiWeightedBackwardShiftCLE p w hbdd hpos) n
    (fun j ↦ by rw [he j]; exact tendsto_zero_iff_norm_tendsto_zero.mpr (hfwd j))
    (fun j ↦ by rw [he j]; exact tendsto_zero_iff_norm_tendsto_zero.mpr (hsymm j))

/-- **Salas–Rolewicz hypercyclicity criterion on `lp (fun _ : ℤ ↦ 𝕜) p`** (`1 ≤ p < ∞`): if there
exists `StrictMono n` such that `‖B_w^{n_k} e_j‖ → 0` and `‖(B_w⁻¹)^{n_k} e_j‖ → 0` for every
`j : ℤ`, then `B_w` is hypercyclic. -/
theorem isHypercyclic_lpBiWeightedBackwardShiftCLE {𝕜 : Type*} [RCLike 𝕜] (p : ℝ≥0∞)
    [Fact (1 ≤ p)] (hp : p ≠ ⊤) (w : ℤ → 𝕜) (hbdd : ∃ M : ℝ, ∀ j : ℤ, ‖w j‖ ≤ M)
    (hpos : ∃ m : ℝ, 0 < m ∧ ∀ j : ℤ, m ≤ ‖w j‖)
    (h : ∃ n : ℕ → ℕ, StrictMono n ∧
      (∀ j : ℤ, Tendsto (fun k : ℕ ↦
        ‖((lpBiWeightedBackwardShiftCLE p w hbdd hpos :
            lp (fun _ : ℤ ↦ 𝕜) p →L[𝕜] lp (fun _ : ℤ ↦ 𝕜) p) ^ n k)
          (lp.single p j (1 : 𝕜))‖) atTop (𝓝 0)) ∧
      (∀ j : ℤ, Tendsto (fun k : ℕ ↦
        ‖(((lpBiWeightedBackwardShiftCLE p w hbdd hpos).symm :
            lp (fun _ : ℤ ↦ 𝕜) p →L[𝕜] lp (fun _ : ℤ ↦ 𝕜) p) ^ n k)
          (lp.single p j (1 : 𝕜))‖) atTop (𝓝 0))) :
    Dynamics.IsHypercyclic (lpBiWeightedBackwardShiftCLE p w hbdd hpos :
      lp (fun _ : ℤ ↦ 𝕜) p →L[𝕜] lp (fun _ : ℤ ↦ 𝕜) p) := by
  let instB : HasBilateralBasisInt 𝕜 (lp (fun _ : ℤ ↦ 𝕜) p) := hasBilateralBasisIntLp 𝕜 p hp
  let instS : TopologicalSpace.SeparableSpace (lp (fun _ : ℤ ↦ 𝕜) p) := separableSpace_lp_int 𝕜 p hp
  have he (j : ℤ) : @HasBilateralBasisInt.e 𝕜 _ (lp (fun _ : ℤ ↦ 𝕜) p) _ _ _ _ instB j =
      lp.single p j (1 : 𝕜) := hasBilateralBasisIntLp_e 𝕜 p hp j
  obtain ⟨n, -, hfwd, hsymm⟩ := h
  exact @HasBilateralBasisInt.isHypercyclic_of_tendsto_pow_e 𝕜 (lp (fun _ : ℤ ↦ 𝕜) p) _ _ _ _ _
    instB instS (lpBiWeightedBackwardShiftCLE p w hbdd hpos) n
    (fun j ↦ by rw [he j]; exact tendsto_zero_iff_norm_tendsto_zero.mpr (hfwd j))
    (fun j ↦ by rw [he j]; exact tendsto_zero_iff_norm_tendsto_zero.mpr (hsymm j))

end LpInt

/-! ### Section 5: Examples -/

section Examples

/-- The unweighted bilateral backward shift (`w ≡ 1`) on `C₀(ℤ, 𝕜)` is not topologically mixing,
because `‖B^n e_0‖ = 1 ↛ 0`. -/
theorem not_isTopologicallyMixing_unweighted_c0 (𝕜 : Type*) [RCLike 𝕜] :
    ¬ Dynamics.IsTopologicallyMixing ⇑(c0BiWeightedBackwardShiftCLE (fun _ : ℤ ↦ (1 : 𝕜))
      ⟨1, fun _ ↦ by simp⟩ ⟨1, zero_lt_one, fun _ ↦ by simp⟩) := fun hmix ↦ by
  have hfn : (⇑(c0BiWeightedBackwardShiftCLE (fun _ : ℤ ↦ (1 : 𝕜))
      ⟨1, fun _ ↦ by simp⟩ ⟨1, zero_lt_one, fun _ ↦ by simp⟩) : C₀(ℤ, 𝕜) → C₀(ℤ, 𝕜)) =
      ⇑(biBackwardShiftCLM (fun _ : ℤ ↦ (1 : 𝕜))
        (isBiBackwardInv_c0 ⟨1, fun _ ↦ by simp⟩)) :=
    congrArg DFunLike.coe (biBackwardShiftCLE_toContinuousLinearMap _ _ _ _)
  have h0 := (HasBilateralBasisInt.tendsto_pow_e_of_isTopologicallyMixing
    (isBiBackwardInv_c0 (𝕜 := 𝕜) (w := fun _ ↦ 1) ⟨1, fun _ ↦ by simp⟩) (hfn ▸ hmix) 0).norm
  have h1 : ∀ n : ℕ, ‖((biBackwardShiftCLM (E := C₀(ℤ, 𝕜)) (fun _ : ℤ ↦ (1 : 𝕜))
      (isBiBackwardInv_c0 ⟨1, fun _ ↦ by simp⟩)) ^ n)
        (HasBilateralBasisInt.e (𝕜 := 𝕜) (E := C₀(ℤ, 𝕜)) 0)‖ = 1 := fun n ↦ by
    have hp := norm_c0BiWeightedBackwardShiftCLE_pow_single (fun _ : ℤ ↦ (1 : 𝕜))
      ⟨1, fun _ ↦ by simp⟩ ⟨1, zero_lt_one, fun _ ↦ by simp⟩ n 0
    rw [c0BiWeightedBackwardShiftCLE, biBackwardShiftCLE_toContinuousLinearMap,
      ← e_c0_eq_single] at hp
    exact hp.trans (by simp)
  simp only [h1, norm_zero] at h0
  exact one_ne_zero (tendsto_const_nhds_iff.mp h0)

/-- The two-step weight `w j = 1 / 2` (`j ≤ 0`) and `w j = 2` (`1 ≤ j`) defines a topologically
mixing and hypercyclic bilateral weighted backward shift on `C₀(ℤ, 𝕜)`. -/
theorem exists_isHypercyclic_c0BiWeightedBackwardShiftCLE (𝕜 : Type*) [RCLike 𝕜] :
    ∃ (w : ℤ → 𝕜) (hbdd : ∃ M : ℝ, ∀ j : ℤ, ‖w j‖ ≤ M)
      (hpos : ∃ m : ℝ, 0 < m ∧ ∀ j : ℤ, m ≤ ‖w j‖),
      Nontrivial C₀(ℤ, 𝕜) ∧
        Dynamics.IsTopologicallyMixing ⇑(c0BiWeightedBackwardShiftCLE w hbdd hpos) ∧
        Dynamics.IsHypercyclic
          (c0BiWeightedBackwardShiftCLE w hbdd hpos : C₀(ℤ, 𝕜) →L[𝕜] C₀(ℤ, 𝕜)) := by
  let w : ℤ → 𝕜 := fun j ↦ if j ≤ 0 then (2 : 𝕜)⁻¹ else 2
  have hbdd : ∃ M : ℝ, ∀ j : ℤ, ‖w j‖ ≤ M := ⟨2, fun j ↦ by
    dsimp only [w]; split_ifs <;> norm_num⟩
  have hpos : ∃ m : ℝ, 0 < m ∧ ∀ j : ℤ, m ≤ ‖w j‖ := ⟨2⁻¹, by positivity, fun j ↦ by
    dsimp only [w]; split_ifs <;> norm_num⟩
  have hw_ne : ∀ j : ℤ, w j ≠ 0 := ne_zero_of_pos_norm_lb hpos
  have hgeom (K : ℕ) : Tendsto (fun n : ℕ ↦ (4 : ℝ) ^ K * (2⁻¹ : ℝ) ^ n) atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (2⁻¹ : ℝ))
        (by positivity) (by norm_num)).const_mul ((4 : ℝ) ^ K)
  have hfwd (j : ℤ) : Tendsto (fun n : ℕ ↦
      ‖((c0BiWeightedBackwardShiftCLE w hbdd hpos : C₀(ℤ, 𝕜) →L[𝕜] C₀(ℤ, 𝕜)) ^ n)
        (ZeroAtInftyContinuousMap.single j (1 : 𝕜))‖) atTop (𝓝 0) := by
    let K : ℕ := j.toNat
    refine squeeze_zero_norm' (eventually_atTop.mpr ⟨K, fun n hn ↦ ?_⟩) (hgeom K)
    rw [Real.norm_of_nonneg (norm_nonneg _), norm_c0BiWeightedBackwardShiftCLE_pow_single]
    let L : ℕ := n - K
    have hn_eq : n = L + K := (Nat.sub_add_cancel hn).symm
    have hsplit : ∏ i ∈ Finset.range n, ‖w (j - (n : ℤ) + (i : ℤ) + 1)‖ ≤
        ∏ i ∈ Finset.range n, if i < L then (2⁻¹ : ℝ) else 2 := by
      gcongr with i hi
      rw [Finset.mem_range] at hi; dsimp only [w, L, K]
      split_ifs with h1 h2 h2
      · norm_num
      · norm_num
      · omega
      · norm_num
    have hprod_eq : (∏ i ∈ Finset.range n, if i < L then (2⁻¹ : ℝ) else 2) =
        (4 : ℝ) ^ K * (2⁻¹ : ℝ) ^ n := by
      rw [hn_eq, Finset.prod_range_add]
      have hL : (∏ i ∈ Finset.range L, if i < L then (2⁻¹ : ℝ) else 2) = (2⁻¹ : ℝ) ^ L := by
        rw [Finset.prod_congr rfl fun i hi ↦ ite_eq_left_iff.mpr fun h ↦
          absurd (Finset.mem_range.mp hi) h, Finset.prod_const, Finset.card_range]
      have hK : (∏ i ∈ Finset.range K, if L + i < L then (2⁻¹ : ℝ) else 2) = (2 : ℝ) ^ K := by
        rw [Finset.prod_congr rfl fun i _ ↦ ite_eq_right_iff.mpr fun h ↦ absurd h (by omega),
          Finset.prod_const, Finset.card_range]
      have h4 : (4 : ℝ) ^ K * (2⁻¹ : ℝ) ^ K = (2 : ℝ) ^ K := by rw [← mul_pow]; norm_num
      rw [hL, hK, pow_add, ← h4]; ring
    exact hsplit.trans hprod_eq.le
  have hsymm (j : ℤ) : Tendsto (fun n : ℕ ↦
      ‖(((c0BiWeightedBackwardShiftCLE w hbdd hpos).symm : C₀(ℤ, 𝕜) →L[𝕜] C₀(ℤ, 𝕜)) ^ n)
        (ZeroAtInftyContinuousMap.single j (1 : 𝕜))‖) atTop (𝓝 0) := by
    let M : ℕ := (-j).toNat
    refine squeeze_zero_norm' (eventually_atTop.mpr ⟨M, fun n hn ↦ ?_⟩) (hgeom M)
    rw [Real.norm_of_nonneg (norm_nonneg _), norm_c0BiWeightedBackwardShiftCLE_symm_pow_single]
    let L : ℕ := n - M
    have hn_eq : n = M + L := (Nat.add_sub_of_le hn).symm
    have hsplit : ∏ i ∈ Finset.range n, ‖w (j + (i : ℤ) + 1)‖⁻¹ ≤
        ∏ i ∈ Finset.range n, if i < M then (2 : ℝ) else 2⁻¹ := by
      gcongr with i
      dsimp only [w, M]
      split_ifs with h1 h2 h2
      · norm_num
      · omega
      · norm_num
      · norm_num
    have hprod_eq : (∏ i ∈ Finset.range n, if i < M then (2 : ℝ) else 2⁻¹) =
        (4 : ℝ) ^ M * (2⁻¹ : ℝ) ^ n := by
      rw [hn_eq, Finset.prod_range_add]
      have hM : (∏ i ∈ Finset.range M, if i < M then (2 : ℝ) else 2⁻¹) = (2 : ℝ) ^ M := by
        rw [Finset.prod_congr rfl fun i hi ↦ ite_eq_left_iff.mpr fun h ↦
          absurd (Finset.mem_range.mp hi) h, Finset.prod_const, Finset.card_range]
      have hL : (∏ i ∈ Finset.range L, if M + i < M then (2 : ℝ) else 2⁻¹) = (2⁻¹ : ℝ) ^ L := by
        rw [Finset.prod_congr rfl fun i _ ↦ ite_eq_right_iff.mpr fun h ↦ absurd h (by omega),
          Finset.prod_const, Finset.card_range]
      have h4 : (4 : ℝ) ^ M * (2⁻¹ : ℝ) ^ M = (2 : ℝ) ^ M := by rw [← mul_pow]; norm_num
      rw [hM, hL, pow_add, ← h4]; ring
    exact hsplit.trans hprod_eq.le
  have hmix : Dynamics.IsTopologicallyMixing ⇑(c0BiWeightedBackwardShiftCLE w hbdd hpos) :=
    (HasBilateralBasisInt.isTopologicallyMixing_iff hw_ne (isBiBackwardInv_c0 hbdd)
      (isBiBackwardSymmInv_c0 hpos)).mpr
      ⟨fun j ↦ by
        have ht := tendsto_zero_iff_norm_tendsto_zero.mpr (hfwd j)
        rwa [c0BiWeightedBackwardShiftCLE, biBackwardShiftCLE_toContinuousLinearMap,
          ← e_c0_eq_single] at ht,
       fun j ↦ by
        have ht := tendsto_zero_iff_norm_tendsto_zero.mpr (hsymm j)
        rwa [c0BiWeightedBackwardShiftCLE, ← e_c0_eq_single] at ht⟩
  exact ⟨w, hbdd, hpos, HasBilateralBasisInt.nontrivial 𝕜, hmix,
    isHypercyclic_c0BiWeightedBackwardShiftCLE w hbdd hpos ⟨id, strictMono_id, hfwd, hsymm⟩⟩

end Examples

end SequenceSpace
