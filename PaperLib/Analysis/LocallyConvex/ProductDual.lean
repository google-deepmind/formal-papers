module

public import Mathlib.Analysis.Normed.Field.Lemmas
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic

import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Continuous Dual of Arbitrary Products of Topological Vector Spaces

This module establishes the algebraic isomorphism between the continuous dual space of an arbitrary
product of topological modules over a nontrivially normed field `𝕜` and the algebraic direct sum of
the individual continuous dual spaces, together with its specialization to Hausdorff
finite-dimensional topological vector spaces over a complete nontrivially normed field.

Specifically, for an arbitrary indexed family `(E i)_{i ∈ ι}` of topological `𝕜`-modules over a
nontrivially normed field `𝕜`:
- Every continuous linear functional `φ : StrongDual 𝕜 (∀ i, E i)` vanishes outside a finite set of
  coordinates `F : Finset ι` and expands on `x : ∀ i, E i` as a finite sum over `i ∈ F` of single
  coordinate evaluations `φ (singleCLM i (x i))`.
- `StrongDual.piEquivDirectSum` identifies `StrongDual 𝕜 (∀ i, E i)` linearly with the algebraic
  direct sum `⨁ i, StrongDual 𝕜 (E i)`.
- When `𝕜` is complete and each `E i` is a Hausdorff finite-dimensional topological vector space
  over `𝕜`, every algebraic linear functional on `E i` is continuous, yielding the linear
  equivalence `StrongDual.piEquivDirectSumDual` with `⨁ i, Module.Dual 𝕜 (E i)`.

## Main declarations

- `StrongDual.singleCLM`: single-coordinate continuous linear inclusion `E i →L[𝕜] (∀ j, E j)`.
- `StrongDual.piEquivDirectSum`: canonical `𝕜`-linear equivalence
  `StrongDual 𝕜 (∀ i, E i) ≃ₗ[𝕜] ⨁ i, StrongDual 𝕜 (E i)`.
- `StrongDual.piEquivDirectSumDual`: finite-dimensional specialization
  `StrongDual 𝕜 (∀ i, E i) ≃ₗ[𝕜] ⨁ i, Module.Dual 𝕜 (E i)`.
- `StrongDual.piEquivDirectSum_comp_proj`: evaluates `piEquivDirectSum` on
  `ψ.comp (ContinuousLinearMap.proj i)`.
- `StrongDual.piEquivDirectSumDual_comp_proj`: evaluates `piEquivDirectSumDual` on
  `ψ.comp (ContinuousLinearMap.proj i)`.

## References

* Xinxing Wu, Guting Wang, *Shadowing and metric expansivity on Fréchet spaces*,
  arXiv:2607.28705 (2026) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

namespace StrongDual

open DirectSum Filter Topology

section General

variable {𝕜 ι : Type*} [NontriviallyNormedField 𝕜]
  {E : ι → Type*} [∀ i, AddCommGroup (E i)] [∀ i, Module 𝕜 (E i)] [∀ i, TopologicalSpace (E i)]

/-- Single-coordinate continuous linear inclusion `E i →L[𝕜] (∀ j, E j)` sending `v : E i` to the
family supported at `i` with value `v` and `0` elsewhere, defined without requiring a `DecidableEq`
instance on the index type `ι`. -/
def singleCLM (i : ι) : E i →L[𝕜] (∀ j, E j) := by
  classical
  refine
    { toLinearMap := LinearMap.single 𝕜 E i
      cont := continuous_pi fun j ↦ ?_ }
  change Continuous fun v : E i ↦ (Pi.single i v : ∀ k, E k) j
  by_cases hji : j = i
  · subst hji
    simpa only [Pi.single_eq_same] using (continuous_id' : Continuous fun v : E j ↦ v)
  · simpa only [Pi.single_eq_of_ne hji] using
      (continuous_const : Continuous fun _ : E i ↦ (0 : E j))

/-- Defining characterization of `StrongDual.singleCLM` at coordinate `j`. -/
theorem singleCLM_def (i : ι) (v : E i) (j : ι) :
    (singleCLM i : E i →L[𝕜] ∀ k, E k) v j =
      @Pi.single ι E _ (Classical.typeDecidableEq ι) i v j := by
  classical
  change LinearMap.single 𝕜 E i v j = _
  congr

@[simp, grind =]
theorem singleCLM_apply [DecidableEq ι] (i : ι) (v : E i) :
    (singleCLM i : E i →L[𝕜] ∀ k, E k) v = Pi.single i v := by
  ext j
  rw [singleCLM_def]
  congr

@[simp]
theorem singleCLM_apply_same (i : ι) (v : E i) :
    (singleCLM i : E i →L[𝕜] ∀ k, E k) v i = v := by
  classical
  simp

theorem singleCLM_apply_of_ne {i j : ι} (hji : j ≠ i) (v : E i) :
    (singleCLM i : E i →L[𝕜] ∀ k, E k) v j = 0 := by
  classical
  simp [Pi.single_eq_of_ne hji]

/-- If `φ : StrongDual 𝕜 (∀ i, E i)` maps `{x | ∀ i ∈ F, x i ∈ U i}` into the open unit ball of
`𝕜`, and `y` vanishes on `F`, then `φ y = 0`. -/
private lemma apply_eq_zero_of_forall_mem_eq_zero {φ : StrongDual 𝕜 (∀ i, E i)}
    {F : Finset ι} {U : ∀ i, Set (E i)} (hU0 : ∀ i ∈ F, (0 : E i) ∈ U i)
    (hsub : (F : Set ι).pi U ⊆ φ ⁻¹' Metric.ball (0 : 𝕜) 1)
    {y : ∀ i, E i} (hy : ∀ i ∈ F, y i = 0) : φ y = 0 := by
  by_contra hne
  have hnorm_pos : 0 < ‖φ y‖ := norm_pos_iff.mpr hne
  obtain ⟨c, hc⟩ := NormedField.exists_lt_norm 𝕜 (1 / ‖φ y‖)
  have hcy_mem : c • y ∈ (F : Set ι).pi U := by
    intro i hi
    simp [hy i (Finset.mem_coe.mp hi), hU0 i (Finset.mem_coe.mp hi)]
  have hlt : ‖φ (c • y)‖ < 1 := by
    simpa [Metric.mem_ball, dist_zero_right] using hsub hcy_mem
  rw [φ.map_smul, smul_eq_mul, norm_mul] at hlt
  have hge : 1 < ‖c‖ * ‖φ y‖ := (div_lt_iff₀ hnorm_pos).mp hc
  exact hlt.not_gt hge

/-- Every continuous linear functional on `∀ i, E i` over a nontrivially normed field `𝕜` is
supported on a finite set of coordinates `F : Finset ι` and equals the finite sum of its single
coordinate restrictions over `F`. -/
private lemma exists_finset_support_strongDual (φ : StrongDual 𝕜 (∀ i, E i)) :
    ∃ F : Finset ι,
      (∀ i ∉ F, φ.comp (singleCLM i) = 0) ∧
      ∀ x : ∀ i, E i, φ x = ∑ i ∈ F, φ ((singleCLM i : E i →L[𝕜] ∀ k, E k) (x i)) := by
  classical
  have hball : Metric.ball (0 : 𝕜) 1 ∈ 𝓝 (φ 0) := by
    rw [map_zero]
    exact Metric.ball_mem_nhds 0 zero_lt_one
  have hnhds : φ ⁻¹' Metric.ball (0 : 𝕜) 1 ∈ 𝓝 (0 : ∀ i, E i) :=
    φ.continuous.continuousAt.preimage_mem_nhds hball
  rw [nhds_pi, Filter.mem_pi'] at hnhds
  rcases hnhds with ⟨F, U, hU, hsub⟩
  have hU0 : ∀ i ∈ F, (0 : E i) ∈ U i := fun i _ ↦ mem_of_mem_nhds (hU i)
  refine ⟨F, fun i hi ↦ ?_, fun x ↦ ?_⟩
  · ext v
    simp only [ContinuousLinearMap.comp_apply, _root_.zero_apply]
    refine apply_eq_zero_of_forall_mem_eq_zero hU0 hsub fun j hj ↦ ?_
    have hji : j ≠ i := fun h ↦ hi (h ▸ hj)
    exact singleCLM_apply_of_ne hji v
  · let y : ∀ i, E i := fun j ↦ if j ∈ F then 0 else x j
    have hx_decomp : x = (∑ i ∈ F, (singleCLM i : E i →L[𝕜] ∀ k, E k) (x i)) + y := by
      ext j
      simp only [Pi.add_apply, Finset.sum_apply, singleCLM_apply, y]
      by_cases hj : j ∈ F
      · simp [hj]
      · simp only [hj, ↓reduceIte]
        have hsum0 : ∑ i ∈ F, Pi.single i (x i) j = 0 :=
          Finset.sum_eq_zero fun i hi ↦ Pi.single_eq_of_ne (fun h : j = i ↦ hj (h ▸ hi)) (x i)
        rw [hsum0, zero_add]
    have hy0 : φ y = 0 :=
      apply_eq_zero_of_forall_mem_eq_zero hU0 hsub fun j hj ↦ by simp [y, hj]
    conv_lhs => rw [hx_decomp]
    rw [map_add, hy0, add_zero, map_sum]

/-- Forward map of `StrongDual.piEquivDirectSum`, sending `φ : StrongDual 𝕜 (∀ i, E i)` to its
finitely supported family of coordinate restrictions `i ↦ φ.comp (singleCLM i)`. -/
private def toDirectSumAux (φ : StrongDual 𝕜 (∀ i, E i)) :
    ⨁ i, StrongDual 𝕜 (E i) := by
  classical
  let F : Finset ι := (exists_finset_support_strongDual φ).choose
  exact ∑ i ∈ F, DirectSum.lof 𝕜 ι (fun j ↦ StrongDual 𝕜 (E j)) i (φ.comp (singleCLM i))

private lemma toDirectSumAux_apply (φ : StrongDual 𝕜 (∀ i, E i)) (i : ι) :
    toDirectSumAux φ i = φ.comp (singleCLM i) := by
  unfold toDirectSumAux
  classical
  let F : Finset ι := (exists_finset_support_strongDual φ).choose
  have hF : ∀ j ∉ F, φ.comp (singleCLM j) = 0 :=
    (exists_finset_support_strongDual φ).choose_spec.1
  rw [DirectSum.sum_apply]
  by_cases hi : i ∈ F
  · rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hji
      rw [DirectSum.lof_eq_of, DirectSum.of_eq_of_ne j i _ hji.symm]
    · intro hi'
      exact False.elim (hi' hi)
  · rw [hF i hi]
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    have hij : i ≠ j := fun h ↦ hi (h ▸ hj)
    rw [DirectSum.lof_eq_of, DirectSum.of_eq_of_ne j i _ hij]

/-- Inverse map of `StrongDual.piEquivDirectSum`, assembling `ψ : ⨁ i, StrongDual 𝕜 (E i)` into
the finite coordinate sum `∑ i ∈ ψ.support, (ψ i).comp (ContinuousLinearMap.proj i)`. -/
private def ofDirectSumAux (ψ : ⨁ i, StrongDual 𝕜 (E i)) :
    StrongDual 𝕜 (∀ i, E i) := by
  classical
  exact DirectSum.toAddMonoid
    (fun i ↦
      { toFun := fun f ↦ f.comp (ContinuousLinearMap.proj i)
        map_zero' := by ext x; simp
        map_add' := fun f g ↦ by ext x; simp }) ψ

private lemma ofDirectSumAux_eq_sum_of_support_subset [DecidableEq ι]
    [∀ (i : ι) (x : StrongDual 𝕜 (E i)), Decidable (x ≠ 0)]
    (ψ : ⨁ i, StrongDual 𝕜 (E i)) {F : Finset ι} (hF : ψ.support ⊆ F) :
    ofDirectSumAux ψ = ∑ i ∈ F, (ψ i).comp (ContinuousLinearMap.proj i) := by
  unfold ofDirectSumAux
  have hψ : ψ = ∑ i ∈ F,
      @DirectSum.of ι (fun j ↦ StrongDual 𝕜 (E j)) _ (Classical.typeDecidableEq ι) i (ψ i) := by
    refine DirectSum.ext fun j ↦ ?_
    rw [DirectSum.sum_apply]
    by_cases hj : j ∈ F
    · rw [Finset.sum_eq_single j]
      · exact (@DirectSum.of_eq_same ι (fun k ↦ StrongDual 𝕜 (E k)) _
          (Classical.typeDecidableEq ι) j (ψ j)).symm
      · intro i _ hij
        exact @DirectSum.of_eq_of_ne ι (fun k ↦ StrongDual 𝕜 (E k)) _
          (Classical.typeDecidableEq ι) i j (ψ i) hij.symm
      · intro hj'
        exact False.elim (hj' hj)
    · have hzero : ψ j = 0 := by
        by_contra hne
        exact hj (hF ((DFinsupp.mem_support_toFun ψ j).mpr hne))
      rw [hzero]
      symm
      refine Finset.sum_eq_zero fun i hi ↦ ?_
      have hji : j ≠ i := fun h ↦ hj (h ▸ hi)
      exact @DirectSum.of_eq_of_ne ι (fun k ↦ StrongDual 𝕜 (E k)) _
        (Classical.typeDecidableEq ι) i j (ψ i) hji
  conv_lhs => rw [hψ]
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  exact @DirectSum.toAddMonoid_of ι (fun j ↦ StrongDual 𝕜 (E j)) _
    (Classical.typeDecidableEq ι) _ _ _ i (ψ i)

private lemma ofDirectSumAux_toDirectSumAux (φ : StrongDual 𝕜 (∀ i, E i)) :
    ofDirectSumAux (toDirectSumAux φ) = φ := by
  classical
  obtain ⟨F, _, hsum⟩ := exists_finset_support_strongDual φ
  have hsub : (toDirectSumAux φ).support ⊆ F := by
    intro i hi
    by_contra hiF
    rw [DFinsupp.mem_support_toFun, toDirectSumAux_apply] at hi
    have h0 : φ.comp (singleCLM i) = 0 := by
      ext v
      have hv : φ ((singleCLM i : E i →L[𝕜] ∀ k, E k) v) =
          ∑ j ∈ F, φ ((singleCLM j : E j →L[𝕜] ∀ k, E k)
            ((singleCLM i : E i →L[𝕜] ∀ k, E k) v j)) := hsum _
      rw [ContinuousLinearMap.comp_apply, _root_.zero_apply, hv]
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      have hji : j ≠ i := fun h ↦ hiF (h ▸ hj)
      rw [singleCLM_apply_of_ne hji, map_zero, map_zero]
    exact hi h0
  rw [ofDirectSumAux_eq_sum_of_support_subset (toDirectSumAux φ) hsub]
  ext x
  simp only [_root_.sum_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.proj_apply, toDirectSumAux_apply]
  exact (hsum x).symm

private lemma toDirectSumAux_ofDirectSumAux (ψ : ⨁ i, StrongDual 𝕜 (E i)) :
    toDirectSumAux (ofDirectSumAux ψ) = ψ := by
  classical
  ext i v
  rw [toDirectSumAux_apply, ContinuousLinearMap.comp_apply,
    ofDirectSumAux_eq_sum_of_support_subset ψ Finset.Subset.rfl]
  simp only [_root_.sum_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply]
  by_cases hi : i ∈ ψ.support
  · rw [Finset.sum_eq_single i]
    · rw [singleCLM_apply_same]
    · intro j _ hji
      rw [singleCLM_apply_of_ne hji, map_zero]
    · intro hi'
      exact False.elim (hi' hi)
  · have hzero : ψ i = 0 := by simpa using hi
    rw [hzero, _root_.zero_apply]
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    have hji : j ≠ i := fun h ↦ hi (h ▸ hj)
    rw [singleCLM_apply_of_ne hji, map_zero]

/-- Canonical `𝕜`-linear equivalence between the continuous dual `StrongDual 𝕜 (∀ i, E i)` of an
arbitrary product of topological modules over a nontrivially normed field `𝕜` and the algebraic
direct sum `⨁ i, StrongDual 𝕜 (E i)` of the coordinate continuous duals. -/
def piEquivDirectSum :
    StrongDual 𝕜 (∀ i, E i) ≃ₗ[𝕜] ⨁ i, StrongDual 𝕜 (E i) where
  toFun := toDirectSumAux
  map_add' φ₁ φ₂ := by
    ext i x
    rw [DirectSum.add_apply, toDirectSumAux_apply, toDirectSumAux_apply, toDirectSumAux_apply]
    rfl
  map_smul' c φ := by
    ext i x
    rw [RingHom.id_apply, DirectSum.smul_apply, toDirectSumAux_apply, toDirectSumAux_apply]
    rfl
  invFun := ofDirectSumAux
  left_inv := ofDirectSumAux_toDirectSumAux
  right_inv := toDirectSumAux_ofDirectSumAux

/-- Defining characterization of `StrongDual.piEquivDirectSum` on coordinates. -/
theorem piEquivDirectSum_def (φ : StrongDual 𝕜 (∀ i, E i)) (i : ι) :
    piEquivDirectSum φ i = φ.comp (singleCLM i) :=
  toDirectSumAux_apply φ i

@[simp, grind =]
theorem piEquivDirectSum_apply_apply (φ : StrongDual 𝕜 (∀ i, E i)) (i : ι) :
    piEquivDirectSum φ i = φ.comp (singleCLM i) :=
  toDirectSumAux_apply φ i

@[simp, grind =]
theorem piEquivDirectSum_symm_apply [DecidableEq ι]
    [∀ (i : ι) (x : StrongDual 𝕜 (E i)), Decidable (x ≠ 0)]
    (ψ : ⨁ i, StrongDual 𝕜 (E i)) (x : ∀ i, E i) :
    piEquivDirectSum.symm ψ x = ∑ i ∈ ψ.support, ψ i (x i) := by
  change ofDirectSumAux ψ x = _
  rw [ofDirectSumAux_eq_sum_of_support_subset ψ Finset.Subset.rfl]
  simp

/-- Evaluating `StrongDual.piEquivDirectSum.symm` on a single direct summand `DirectSum.lof`
recovers precomposition with the `i`-th coordinate projection. -/
theorem piEquivDirectSum_symm_lof [DecidableEq ι] (i : ι) (ψ : StrongDual 𝕜 (E i)) :
    piEquivDirectSum.symm (DirectSum.lof 𝕜 ι (fun j ↦ StrongDual 𝕜 (E j)) i ψ) =
      ψ.comp (ContinuousLinearMap.proj i) := by
  apply piEquivDirectSum.injective
  rw [LinearEquiv.apply_symm_apply]
  ext j v
  rw [piEquivDirectSum_apply_apply, DirectSum.lof_eq_of, DirectSum.of_apply]
  by_cases hij : i = j
  · subst hij
    simp
  · simp [hij]

/-- Evaluating `StrongDual.piEquivDirectSum` on a coordinate-projection composite
`ψ.comp (ContinuousLinearMap.proj i)` recovers the single direct summand `DirectSum.lof`. -/
theorem piEquivDirectSum_comp_proj [DecidableEq ι] (i : ι) (ψ : StrongDual 𝕜 (E i)) :
    piEquivDirectSum (ψ.comp (ContinuousLinearMap.proj i)) =
      DirectSum.lof 𝕜 ι (fun j ↦ StrongDual 𝕜 (E j)) i ψ := by
  rw [← piEquivDirectSum_symm_lof i ψ, LinearEquiv.apply_symm_apply]

end General

section FiniteDimensional

variable {𝕜 ι : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
  {E : ι → Type*} [∀ i, AddCommGroup (E i)] [∀ i, Module 𝕜 (E i)] [∀ i, TopologicalSpace (E i)]
  [∀ i, IsTopologicalAddGroup (E i)] [∀ i, ContinuousSMul 𝕜 (E i)]
  [∀ i, T2Space (E i)] [∀ i, FiniteDimensional 𝕜 (E i)]

/-- Canonical `𝕜`-linear equivalence between the continuous dual `StrongDual 𝕜 (∀ i, E i)` of an
arbitrary product of Hausdorff finite-dimensional topological vector spaces over a complete
nontrivially normed field `𝕜` and the algebraic direct sum `⨁ i, Module.Dual 𝕜 (E i)` of the
coordinate algebraic dual spaces. -/
def piEquivDirectSumDual : StrongDual 𝕜 (∀ i, E i) ≃ₗ[𝕜] ⨁ i, Module.Dual 𝕜 (E i) :=
  piEquivDirectSum.trans
    (DFinsupp.mapRange.linearEquiv fun i ↦
      (LinearMap.toContinuousLinearMap : Module.Dual 𝕜 (E i) ≃ₗ[𝕜] StrongDual 𝕜 (E i)).symm)

/-- Defining characterization of `StrongDual.piEquivDirectSumDual` on coordinates. -/
theorem piEquivDirectSumDual_def (φ : StrongDual 𝕜 (∀ i, E i)) (i : ι) :
    piEquivDirectSumDual φ i = (φ.comp (singleCLM i)).toLinearMap := by
  change (DFinsupp.mapRange.linearEquiv
    (fun j ↦ (LinearMap.toContinuousLinearMap :
      Module.Dual 𝕜 (E j) ≃ₗ[𝕜] StrongDual 𝕜 (E j)).symm)
    (piEquivDirectSum φ)) i = _
  rw [DFinsupp.mapRange.linearEquiv_apply, DFinsupp.mapRange_apply, piEquivDirectSum_apply_apply]
  rfl

@[simp, grind =]
theorem piEquivDirectSumDual_apply_apply (φ : StrongDual 𝕜 (∀ i, E i)) (i : ι) :
    piEquivDirectSumDual φ i = (φ.comp (singleCLM i)).toLinearMap :=
  piEquivDirectSumDual_def φ i

@[simp, grind =]
theorem piEquivDirectSumDual_symm_apply [DecidableEq ι]
    [∀ (i : ι) (x : Module.Dual 𝕜 (E i)), Decidable (x ≠ 0)]
    (ψ : ⨁ i, Module.Dual 𝕜 (E i)) (x : ∀ i, E i) :
    piEquivDirectSumDual.symm ψ x = ∑ i ∈ ψ.support, ψ i (x i) := by
  let e : ∀ i, Module.Dual 𝕜 (E i) ≃ₗ[𝕜] StrongDual 𝕜 (E i) := fun _ ↦
    LinearMap.toContinuousLinearMap
  let decSD : ∀ (i : ι) (y : StrongDual 𝕜 (E i)), Decidable (y ≠ 0) := fun _ y ↦
    Classical.dec (y ≠ 0)
  let ψ' : ⨁ i, StrongDual 𝕜 (E i) := DFinsupp.mapRange.linearEquiv e ψ
  have hsymm : piEquivDirectSumDual.symm ψ x = piEquivDirectSum.symm ψ' x := rfl
  rw [hsymm, @piEquivDirectSum_symm_apply 𝕜 ι _ E _ _ _ _ decSD ψ' x]
  have hsup : @DFinsupp.support ι (fun i ↦ StrongDual 𝕜 (E i)) _ _ decSD ψ' = ψ.support := by
    ext i
    rw [@DFinsupp.mem_support_toFun ι (fun i ↦ StrongDual 𝕜 (E i)) _ _ decSD ψ' i,
      DFinsupp.mem_support_toFun ψ i]
    simp [ψ', e]
  rw [hsup]
  rfl

/-- Evaluating `StrongDual.piEquivDirectSumDual.symm` on a single direct summand `DirectSum.lof`
at `x : ∀ j, E j` applies `ψ : Module.Dual 𝕜 (E i)` to the `i`-th coordinate `x i`. -/
theorem piEquivDirectSumDual_symm_lof [DecidableEq ι] (i : ι) (ψ : Module.Dual 𝕜 (E i))
    (x : ∀ j, E j) :
    piEquivDirectSumDual.symm (DirectSum.lof 𝕜 ι (fun j ↦ Module.Dual 𝕜 (E j)) i ψ) x =
      ψ (x i) := by
  have heq : piEquivDirectSumDual.symm (DirectSum.lof 𝕜 ι (fun j ↦ Module.Dual 𝕜 (E j)) i ψ) =
      (LinearMap.toContinuousLinearMap ψ : StrongDual 𝕜 (E i)).comp
        (ContinuousLinearMap.proj i) := by
    apply piEquivDirectSumDual.injective
    rw [LinearEquiv.apply_symm_apply]
    ext j v
    rw [piEquivDirectSumDual_apply_apply, DirectSum.lof_eq_of, DirectSum.of_apply]
    by_cases hij : i = j
    · subst hij
      simp
    · simp [hij]
  rw [heq]
  rfl

/-- Evaluating `StrongDual.piEquivDirectSumDual` on a coordinate-projection composite
`ψ.comp (ContinuousLinearMap.proj i)` recovers the single direct summand `DirectSum.lof` of
`ψ.toLinearMap`. -/
theorem piEquivDirectSumDual_comp_proj [DecidableEq ι] (i : ι) (ψ : StrongDual 𝕜 (E i)) :
    piEquivDirectSumDual (ψ.comp (ContinuousLinearMap.proj i)) =
      DirectSum.lof 𝕜 ι (fun j ↦ Module.Dual 𝕜 (E j)) i ψ.toLinearMap := by
  ext j v
  rw [piEquivDirectSumDual_apply_apply, DirectSum.lof_eq_of, DirectSum.of_apply]
  by_cases hij : i = j
  · subst hij
    simp
  · simp [hij]

end FiniteDimensional

end StrongDual

end
