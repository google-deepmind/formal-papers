/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.Riemannian.HodgeSobolev
public import PaperLib.Geometry.Riemannian.ManifoldMeasure

import Mathlib.Geometry.Manifold.SmoothApprox
import TauCeti.Geometry.Manifold.DifferentialForm.Integration.Positivity

/-!
# Smooth Density, `L²` Inclusion, Hilbert Hodge Star, and Continuous–`L²` Wedge Pairing

On a compact oriented Riemannian manifold `(M, g, o)` of dimension `m = k + l`, this module
establishes:
1. Uniform smooth approximation of continuous differential forms in the `C⁰` Banach norm
   (`DifferentialForm.ContinuousForm.exists_smoothForm_norm_sub_lt` and
   `DifferentialForm.ContinuousForm.denseRange_ofSmoothForm`).
2. The continuous injective `L²` inclusion `DifferentialForm.ContinuousForm.toHodgeL2` with exact
   Bochner integral norm and inner-product formulas.
3. The Hilbert Hodge star linear isometric equivalence `DifferentialForm.hodgeStarL2` and the
   continuous bilinear `L²` wedge pairing `DifferentialForm.continuousFormHodgePairing`.

## Main declarations

* `DifferentialForm.ContinuousForm.exists_smoothForm_norm_sub_lt`,
  `DifferentialForm.ContinuousForm.denseRange_ofSmoothForm`.
* `DifferentialForm.ContinuousForm.toHodgeL2`,
  `DifferentialForm.ContinuousForm.inner_toHodgeL2_toH`,
  `DifferentialForm.ContinuousForm.toHodgeL2_ofSmoothForm`,
  `DifferentialForm.ContinuousForm.norm_toHodgeL2_le`,
  `DifferentialForm.ContinuousForm.norm_toHodgeL2_sq`,
  `DifferentialForm.ContinuousForm.inner_toHodgeL2`,
  `DifferentialForm.ContinuousForm.toHodgeL2_injective`,
  `DifferentialForm.ContinuousForm.norm_hodgeStar_toHodgeL2`.
* `DifferentialForm.hodgeStarL2`, `DifferentialForm.hodgeStarL2_toH`,
  `DifferentialForm.hodgeStarL2_toHodgeL2`, `DifferentialForm.hodgeStarL2_hodgeStarL2`,
  `DifferentialForm.hodgeStarL2_symm_toH`, `DifferentialForm.inner_hodgeStarL2_left`,
  `DifferentialForm.inner_hodgeStarL2_right`.
* `DifferentialForm.continuousFormHodgePairing`,
  `DifferentialForm.continuousFormHodgePairing_apply`,
  `DifferentialForm.continuousFormHodgePairing_ofSmoothForm_toH`,
  `DifferentialForm.continuousFormHodgePairing_toHodgeL2`,
  `DifferentialForm.continuousFormHodgePairing_hodgeStarL2`,
  `DifferentialForm.abs_continuousFormHodgePairing_le`,
  `DifferentialForm.abs_continuousFormHodgePairing_le_norm`.

## References

* Ryohei Chihara, *Proximal algorithm and calibrated cycles*, arXiv:2312.11304 (2023) (source
  licensed under CC BY 4.0).
-/

public section

noncomputable section

open Bundle Filter MeasureTheory Module Set TopologicalSpace
open scoped ContDiff Manifold RealInnerProductSpace Topology

namespace DifferentialForm

/-! ### Section 1: Uniform smooth approximation of continuous forms -/

section SmoothApprox

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {k : ℕ}

private lemma fiber_trivializationAt_symmL_eval (x₀ y z : M)
    (hz_e : z ∈ (trivializationAt E (TangentSpace I) x₀).baseSet)
    (hz_ey : z ∈ (trivializationAt E (TangentSpace I) y).baseSet)
    (A : E [⋀^Fin k]→L[ℝ] ℝ) (v : Fin k → E) :
    let e := trivializationAt E (TangentSpace I) x₀
    let ey := trivializationAt E (TangentSpace I) y
    let F := E [⋀^Fin k]→L[ℝ] ℝ
    let V := fun w : M ↦ TangentSpace I w [⋀^Fin k]→L[ℝ] ℝ
    let eA := trivializationAt F V x₀
    (eA.symmL ℝ z A) (ey.symmL ℝ z ∘ v) = A (fun j ↦ (ey.coordChangeL ℝ e z) (v j)) := by
  intro e ey F V eA
  have hzA : z ∈ eA.baseSet := by
    rw [FiberBundle.trivializationAt_continuousAlternatingMap_baseSet]
    exact ⟨hz_e, by simp [Bundle.Trivial.eq_trivialization]⟩
  have h1 : e.symmL ℝ z ∘ (fun j ↦ (ey.coordChangeL ℝ e z) (v j)) = ey.symmL ℝ z ∘ v := by
    funext j
    change e.symmL ℝ z (ey.coordChangeL ℝ e z (v j)) = ey.symmL ℝ z (v j)
    rw [Trivialization.coordChangeL_apply ey e ⟨hz_ey, hz_e⟩ (v j),
      ← ey.symmL_apply (R := ℝ) hz_ey (v j),
      ← e.continuousLinearMapAt_apply_of_mem (R := ℝ) hz_e (ey.symmL ℝ z (v j))]
    exact e.symmL_continuousLinearMapAt (R := ℝ) hz_e _
  rw [← h1]
  have hsnd : (eA ⟨z, eA.symmL ℝ z A⟩).2 =
      (eA.symmL ℝ z A).compContinuousLinearMap (e.symmL ℝ z) := by
    simpa only [F, V, eA, e] using
      FiberBundle.trivializationAt_continuousAlternatingMap_apply_snd x₀ (eA.symmL ℝ z A)
  have hAeq : (eA.symmL ℝ z A).compContinuousLinearMap (e.symmL ℝ z) = A := by
    rw [← hsnd]
    have hinv := eA.continuousLinearMapAt_symmL (R := ℝ) hzA A
    rwa [eA.continuousLinearMapAt_apply_of_mem (R := ℝ) hzA] at hinv
  exact congrArg (fun (η : F) ↦ η fun j ↦ (ey.coordChangeL ℝ e z) (v j)) hAeq

variable [FiniteDimensional ℝ E]

private def smoothTrivForm (x₀ : M) (χ : C^∞⟮I, M; 𝓘(ℝ), ℝ⟯)
    (hχ : tsupport χ ⊆ (trivializationAt E (TangentSpace I) x₀).baseSet)
    (g : C^∞⟮I, M; 𝓘(ℝ, E [⋀^Fin k]→L[ℝ] ℝ), E [⋀^Fin k]→L[ℝ] ℝ⟯) :
    TauCeti.SmoothForm I M ℝ k := by
  let F := E [⋀^Fin k]→L[ℝ] ℝ
  let V := fun z : M ↦ TangentSpace I z [⋀^Fin k]→L[ℝ] ℝ
  let e := trivializationAt E (TangentSpace I) x₀
  let eA := trivializationAt F V x₀
  have hsm : TauCeti.IsSmoothForm I ∞ (fun z ↦ χ z • eA.symmL ℝ z (g z)) := by
    have _ : IsManifold I (∞ + 1) M := by simpa using (inferInstance : IsManifold I ∞ M)
    rw [TauCeti.isSmoothForm_iff_forall_contMDiffAt_trivializationAt_apply]
    intro y v
    by_cases hy : y ∈ tsupport χ
    · let ey := trivializationAt E (TangentSpace I) y
      have hy_e : y ∈ e.baseSet := hχ hy
      have hy_ey : y ∈ ey.baseSet := FiberBundle.mem_baseSet_trivializationAt' y
      have hU : e.baseSet ∩ ey.baseSet ∈ 𝓝 y :=
        (e.open_baseSet.inter ey.open_baseSet).mem_nhds ⟨hy_e, hy_ey⟩
      let d := Module.finrank ℝ F
      let bF : Module.Basis (Fin d) ℝ F := Module.finBasis ℝ F
      have hcoord (j : Fin k) : ContMDiffAt I 𝓘(ℝ, E) ∞
          (fun z ↦ (ey.coordChangeL ℝ e z) (v j)) y := by
        have hcc := ContMDiffOn.coordChangeL (n := ∞) (IM := I) (IB := I) (e := ey) (e' := e)
          (s := e.baseSet ∩ ey.baseSet) (contMDiffOn_id (I := I))
          (fun _ hz ↦ hz.2) (fun _ hz ↦ hz.1)
        have hcc_at : ContMDiffAt I 𝓘(ℝ, E →L[ℝ] E) ∞
            (fun z ↦ (ey.coordChangeL ℝ e z : E →L[ℝ] E)) y := hcc.contMDiffAt hU
        exact hcc_at.clm_apply contMDiffAt_const
      have hvec : ContMDiffAt I 𝓘(ℝ, Fin k → E) ∞
          (fun z (j : Fin k) ↦ (ey.coordChangeL ℝ e z) (v j)) y :=
        contMDiffAt_pi_module_iff.2 hcoord
      have hterm (r : Fin d) : ContMDiffAt I 𝓘(ℝ, ℝ) ∞
          (fun z ↦ bF.coord r (g z) * (bF r) (fun j ↦ (ey.coordChangeL ℝ e z) (v j))) y := by
        have hg_r : ContMDiffAt I 𝓘(ℝ, ℝ) ∞ (fun z ↦ (bF.coord r).toContinuousLinearMap (g z)) y :=
          ((bF.coord r).toContinuousLinearMap.contDiff.contDiffAt.contMDiffAt).comp y
            (g.contMDiff.contMDiffAt)
        have hmult : ContDiff ℝ ∞ (fun u : Fin k → E ↦ (bF r).toContinuousMultilinearMap u) :=
          (bF r).toContinuousMultilinearMap.contDiff
        exact hg_r.mul ((hmult.contDiffAt.contMDiffAt).comp y hvec)
      have hsum : ContMDiffAt I 𝓘(ℝ, ℝ) ∞
          (fun z ↦ ∑ r : Fin d,
            bF.coord r (g z) * (bF r) (fun j ↦ (ey.coordChangeL ℝ e z) (v j))) y :=
        ContMDiffAt.sum fun r _ ↦ hterm r
      refine (χ.contMDiff.contMDiffAt.mul hsum).congr_of_eventuallyEq ?_
      filter_upwards [hU] with z hz
      simp only [smul_apply, smul_eq_mul]
      dsimp only [eA, ey, e]
      rw [fiber_trivializationAt_symmL_eval x₀ y z hz.1 hz.2 (g z) v]
      have hrepr : g z = ∑ r : Fin d, bF.coord r (g z) • bF r := (bF.sum_repr (g z)).symm
      congr 1
      conv_lhs => rw [hrepr]
      dsimp only [F]
      rw [sum_apply]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [smul_apply, smul_eq_mul]
    · refine (contMDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [(isClosed_tsupport χ).isOpen_compl.mem_nhds hy] with z hz
      simp [image_eq_zero_of_notMem_tsupport hz]
  exact ⟨fun z ↦ χ z • eA.symmL ℝ z (g z), hsm.mem_smoothBundleForms⟩

private lemma smoothTrivForm_apply (x₀ : M) (χ : C^∞⟮I, M; 𝓘(ℝ), ℝ⟯)
    (hχ : tsupport χ ⊆ (trivializationAt E (TangentSpace I) x₀).baseSet)
    (g : C^∞⟮I, M; 𝓘(ℝ, E [⋀^Fin k]→L[ℝ] ℝ), E [⋀^Fin k]→L[ℝ] ℝ⟯) (x : M) :
    (smoothTrivForm x₀ χ hχ g).val x =
      χ x • (trivializationAt (E [⋀^Fin k]→L[ℝ] ℝ)
        (fun z : M ↦ TangentSpace I z [⋀^Fin k]→L[ℝ] ℝ) x₀).symmL ℝ x (g x) := rfl

variable [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)] [CompactSpace M]

/-- Every continuous `k`-form on a compact Hausdorff smooth Riemannian manifold can be uniformly
approximated in the `C⁰` supremum norm by smooth `k`-forms. -/
theorem ContinuousForm.exists_smoothForm_norm_sub_lt [T2Space M]
    (ρ : ContinuousForm I M k) {ε : ℝ} (hε : 0 < ε) :
    ∃ α : TauCeti.SmoothForm I M ℝ k, ‖ρ - ContinuousForm.ofSmoothForm α‖ < ε := by
  let F := E [⋀^Fin k]→L[ℝ] ℝ
  let V := fun x : M ↦ TangentSpace I x [⋀^Fin k]→L[ℝ] ℝ
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover
    (fun x : M ↦ (trivializationAt E (TangentSpace I) x).baseSet)
    (fun x ↦ (trivializationAt E (TangentSpace I) x).open_baseSet)
    (fun x _ ↦ mem_iUnion.2 ⟨x, FiberBundle.mem_baseSet_trivializationAt' x⟩)
  let N := s.card
  let eqv : Fin N ≃ s := s.equivFin.symm
  let c : Fin N → M := fun i ↦ (eqv i).val
  let U : Fin N → Set M := fun i ↦ (trivializationAt E (TangentSpace I) (c i)).baseSet
  have hU_open (i : Fin N) : IsOpen (U i) :=
    (trivializationAt E (TangentSpace I) (c i)).open_baseSet
  have hU_cov : (Set.univ : Set M) ⊆ ⋃ i : Fin N, U i := fun x hx ↦ by
    obtain ⟨y, hys, hxy⟩ := mem_iUnion₂.1 (hs hx)
    exact mem_iUnion.2 ⟨eqv.symm ⟨y, hys⟩, by simpa [U, c] using hxy⟩
  obtain ⟨χ, hχ⟩ := SmoothPartitionOfUnity.exists_isSubordinate I isClosed_univ U hU_open hU_cov
  have hχ_sub (i : Fin N) : tsupport (χ i) ⊆ U i := hχ i
  have he_sub (i : Fin N) :
      U i ⊆ (trivializationAt F V (c i)).baseSet := fun y hy ↦ by
    rw [FiberBundle.trivializationAt_continuousAlternatingMap_baseSet]
    exact ⟨hy, by simp [Bundle.Trivial.eq_trivialization]⟩
  have hex_g (i : Fin N) : ∃ g : C(M, F), ∀ x ∈ tsupport (χ i),
      g x = (trivializationAt F V (c i)).continuousLinearMapAt ℝ x (ρ x) := by
    let eA := trivializationAt F V (c i)
    obtain ⟨W, hW_open, hχW, hclW⟩ := normal_exists_closure_subset
      (isClosed_tsupport (χ i)) (hU_open i) (hχ_sub i)
    obtain ⟨η, hη0, hη1, _⟩ := exists_continuous_zero_one_of_isClosed
      hW_open.isClosed_compl (isClosed_tsupport (χ i)) (disjoint_compl_left.mono_right hχW)
    refine ⟨⟨fun x ↦ η x • eA.continuousLinearMapAt ℝ x (ρ x),
      continuous_iff_continuousAt.mpr fun x ↦ ?_⟩,
      fun x hx ↦ by simp only [ContinuousMap.coe_mk, hη1 hx, Pi.one_apply, one_smul]; rfl⟩
    by_cases hx : x ∈ U i
    · exact (η.continuousAt x).smul (((continuous_snd.comp_continuousOn
        (eA.continuousOn.comp ρ.isSmoothForm_zero.contMDiff.continuous.continuousOn
          fun y hy ↦ eA.mem_source.2 (he_sub i hy))).congr fun y hy ↦
        eA.continuousLinearMapAt_apply_of_mem (R := ℝ) (he_sub i hy) (ρ y)).continuousAt
        ((hU_open i).mem_nhds hx))
    · refine (continuousAt_const (y := (0 : F))).congr ?_
      filter_upwards [isClosed_closure.isOpen_compl.mem_nhds fun hcl ↦ hx (hclW hcl)] with y hy
      simp [hη0 fun hy' ↦ hy (subset_closure hy')]
  choose g hg using hex_g
  let d := Module.finrank ℝ F
  let bF : Module.Basis (Fin d) ℝ F := Module.finBasis ℝ F
  let g_basis : Fin d → C^∞⟮I, M; 𝓘(ℝ, E [⋀^Fin k]→L[ℝ] ℝ), E [⋀^Fin k]→L[ℝ] ℝ⟯ :=
    fun r ↦ ⟨fun _ ↦ bF r, contMDiff_const⟩
  let φ_basis : Fin N → Fin d → TauCeti.SmoothForm I M ℝ k := fun i r ↦
    smoothTrivForm (c i) (χ i) (hχ_sub i) (g_basis r)
  let Mbound : Fin N → ℝ := fun i ↦
    ∑ r : Fin d, ‖(bF.coord r).toContinuousLinearMap‖ *
      ‖ContinuousForm.ofSmoothForm (φ_basis i r)‖
  have hM_nonneg (i : Fin N) : 0 ≤ Mbound i :=
    Finset.sum_nonneg fun r _ ↦ mul_nonneg (norm_nonneg _) (norm_nonneg _)
  have hex_h (i : Fin N) :
      ∃ h : C^∞⟮I, M; 𝓘(ℝ, F), F⟯,
        ∀ x : M, dist (h x) (g i x) < ε / ((N + 1 : ℝ) * (Mbound i + 1)) := by
    have hδ : 0 < ε / ((N + 1 : ℝ) * (Mbound i + 1)) := by
      have hN1 : (0 : ℝ) < N + 1 := add_pos_of_nonneg_of_pos (Nat.cast_nonneg N) zero_lt_one
      have hM1 : 0 < Mbound i + 1 := add_pos_of_nonneg_of_pos (hM_nonneg i) zero_lt_one
      exact div_pos hε (mul_pos hN1 hM1)
    have _ : IsManifold I (↑(⊤ : ℕ∞)) M := by
      simpa using (inferInstance : IsManifold I ∞ M)
    obtain ⟨h, hh, -⟩ := (g i).continuous.exists_contMDiff_approx (I := I) (⊤ : ℕ∞)
      continuous_const (fun _ ↦ hδ)
    exact ⟨h, hh⟩
  choose h hh using hex_h
  let α : TauCeti.SmoothForm I M ℝ k := ∑ i : Fin N, smoothTrivForm (c i) (χ i) (hχ_sub i) (h i)
  refine ⟨α, ?_⟩
  have hbound : ‖ρ - ContinuousForm.ofSmoothForm α‖ ≤ (N : ℝ) * (ε / (N + 1 : ℝ)) := by
    have hN1_nn : (0 : ℝ) ≤ (N : ℝ) + 1 := add_nonneg (Nat.cast_nonneg N) zero_le_one
    refine (ContinuousForm.norm_le_iff
      (mul_nonneg (Nat.cast_nonneg N) (div_nonneg hε.le hN1_nn))).mpr fun x ↦ ?_
    have hcoe_sum :
        (α : TauCeti.RoughForm I M ℝ k) x =
          ∑ i : Fin N, χ i x • (trivializationAt F V (c i)).symmL ℝ x (h i x) := by
      change (∑ i : Fin N, smoothTrivForm (c i) (χ i) (hχ_sub i) (h i)).val x = _
      induction (Finset.univ : Finset (Fin N)) using Finset.induction_on with
      | empty => simp only [Finset.sum_empty]; rfl
      | insert a t ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha]
        change (smoothTrivForm (c a) (χ a) (hχ_sub a) (h a) +
          ∑ i ∈ t, smoothTrivForm (c i) (χ i) (hχ_sub i) (h i)).val x = _
        rw [TauCeti.SmoothForm.add_toRoughForm, Pi.add_apply, smoothTrivForm_apply, ih]
    have hdiff_eq : (ρ - ContinuousForm.ofSmoothForm α) x =
        ∑ i : Fin N, χ i x • (trivializationAt F V (c i)).symmL ℝ x (g i x - h i x) := by
      rw [ContinuousForm.sub_apply, ContinuousForm.ofSmoothForm_apply, hcoe_sum]
      have hsum_ρ : ρ x = ∑ i : Fin N, χ i x • ρ x := by
        rw [← Finset.sum_smul]
        have h1 : ∑ i : Fin N, χ i x = 1 := by
          have hfin := χ.sum_eq_one' x (mem_univ x)
          rw [finsum_eq_sum_of_fintype] at hfin
          exact hfin
        rw [h1, one_smul]
      conv_lhs => rw [hsum_ρ, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      by_cases hx : x ∈ tsupport (χ i)
      · have hxA : x ∈ (trivializationAt F V (c i)).baseSet := he_sub i (hχ_sub i hx)
        rw [hg i x hx, map_sub, smul_sub,
          (trivializationAt F V (c i)).symmL_continuousLinearMapAt (R := ℝ) hxA]
      · simp [image_eq_zero_of_notMem_tsupport hx]
    have hpiece_bound (i : Fin N) :
        fiberEuclidNorm (TangentSpace I x)
            (χ i x • (trivializationAt F V (c i)).symmL ℝ x (g i x - h i x)) ≤
          ε / (N + 1 : ℝ) := by
      let A : F := g i x - h i x
      have hA_repr : A = ∑ r : Fin d, (bF.coord r A) • bF r := (bF.sum_repr A).symm
      have hterm_eq : χ i x • (trivializationAt F V (c i)).symmL ℝ x A =
          ∑ r : Fin d, (bF.coord r A) • (φ_basis i r).val x := by
        conv_lhs => rw [hA_repr, map_sum, Finset.smul_sum]
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        dsimp only [φ_basis]
        rw [map_smul, smul_comm]
        have happ := smoothTrivForm_apply (c i) (χ i) (hχ_sub i) (g_basis r) x
        change (bF.coord r A) • (χ i x • (trivializationAt F V (c i)).symmL ℝ x (bF r)) =
          (bF.coord r A) • (smoothTrivForm (c i) (χ i) (hχ_sub i) (g_basis r)).val x
        rw [happ]
        rfl
      rw [hterm_eq]
      have htri : ∀ (t : Finset (Fin d)) (u : Fin d → TangentSpace I x [⋀^Fin k]→L[ℝ] ℝ),
          fiberEuclidNorm (TangentSpace I x) (∑ r ∈ t, u r) ≤
            ∑ r ∈ t, fiberEuclidNorm (TangentSpace I x) (u r) := by
        intro t u
        classical
        induction t using Finset.induction_on with
        | empty => simp only [Finset.sum_empty, fiberEuclidNorm_zero, le_refl]
        | insert a s ha ih =>
          rw [Finset.sum_insert ha, Finset.sum_insert ha]
          exact (fiberEuclidNorm_add_le _ _).trans (add_le_add le_rfl ih)
      calc fiberEuclidNorm (TangentSpace I x) (∑ r : Fin d, (bF.coord r A) • (φ_basis i r).val x)
          ≤ ∑ r : Fin d, fiberEuclidNorm (TangentSpace I x) ((bF.coord r A) •
              (φ_basis i r).val x) :=
            htri Finset.univ _
        _ ≤ ∑ r : Fin d,
              ‖(bF.coord r).toContinuousLinearMap‖ * ‖ContinuousForm.ofSmoothForm (φ_basis i r)‖ *
                ‖A‖ := Finset.sum_le_sum fun r _ ↦ by
            rw [fiberEuclidNorm_smul]
            have h1 : |bF.coord r A| ≤ ‖(bF.coord r).toContinuousLinearMap‖ * ‖A‖ :=
              (bF.coord r).toContinuousLinearMap.le_opNorm A
            have h2 : fiberEuclidNorm (TangentSpace I x) ((φ_basis i r).val x) ≤
                ‖ContinuousForm.ofSmoothForm (φ_basis i r)‖ := by
              rw [← ContinuousForm.ofSmoothForm_apply]
              exact ContinuousForm.fiberEuclidNorm_apply_le_norm
                (ContinuousForm.ofSmoothForm (φ_basis i r)) x
            exact (mul_le_mul h1 h2 (fiberEuclidNorm_nonneg _)
              (mul_nonneg (norm_nonneg _) (norm_nonneg _))).trans_eq (by ring)
        _ = Mbound i * ‖A‖ := by rw [← Finset.sum_mul]
        _ ≤ Mbound i * (ε / ((N + 1 : ℝ) * (Mbound i + 1))) := by
            have hAn : ‖A‖ < ε / ((N + 1 : ℝ) * (Mbound i + 1)) := by
              simpa only [A, dist_eq_norm, norm_sub_rev] using hh i x
            exact mul_le_mul_of_nonneg_left hAn.le (hM_nonneg i)
        _ ≤ (Mbound i + 1) * (ε / ((N + 1 : ℝ) * (Mbound i + 1))) := by
            have hdenom_pos : 0 ≤ ε / ((N + 1 : ℝ) * (Mbound i + 1)) :=
              div_nonneg hε.le (mul_nonneg hN1_nn (add_nonneg (hM_nonneg i) zero_le_one))
            exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hdenom_pos
        _ = ε / (N + 1 : ℝ) := by
            have hM1 : Mbound i + 1 ≠ 0 :=
              (add_pos_of_nonneg_of_pos (hM_nonneg i) zero_lt_one).ne'
            calc (Mbound i + 1) * (ε / ((N + 1 : ℝ) * (Mbound i + 1)))
                = (ε * (Mbound i + 1)) / ((N + 1 : ℝ) * (Mbound i + 1)) := by ring
              _ = ε / (N + 1 : ℝ) := mul_div_mul_right _ _ hM1
    have htriN : ∀ (t : Finset (Fin N)) (u : Fin N → TangentSpace I x [⋀^Fin k]→L[ℝ] ℝ),
        fiberEuclidNorm (TangentSpace I x) (∑ i ∈ t, u i) ≤
          ∑ i ∈ t, fiberEuclidNorm (TangentSpace I x) (u i) := by
      intro t u
      classical
      induction t using Finset.induction_on with
      | empty => simp only [Finset.sum_empty, fiberEuclidNorm_zero, le_refl]
      | insert a s ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha]
        exact (fiberEuclidNorm_add_le _ _).trans (add_le_add le_rfl ih)
    rw [hdiff_eq]
    calc fiberEuclidNorm (TangentSpace I x)
          (∑ i : Fin N, χ i x • (trivializationAt F V (c i)).symmL ℝ x (g i x - h i x))
        ≤ ∑ i : Fin N, fiberEuclidNorm (TangentSpace I x)
            (χ i x • (trivializationAt F V (c i)).symmL ℝ x (g i x - h i x)) :=
          htriN Finset.univ _
      _ ≤ ∑ _i : Fin N, ε / (N + 1 : ℝ) := Finset.sum_le_sum fun i _ ↦ hpiece_bound i
      _ = (N : ℝ) * (ε / (N + 1 : ℝ)) := by
          rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
  refine hbound.trans_lt ?_
  have hN1 : (0 : ℝ) < N + 1 := add_pos_of_nonneg_of_pos (Nat.cast_nonneg N) zero_lt_one
  rw [mul_div_assoc', div_lt_iff₀ hN1]
  nlinarith

/-- Smooth forms are dense in `ContinuousForm I M k` under the `C⁰` Banach norm. -/
theorem ContinuousForm.denseRange_ofSmoothForm [T2Space M] :
    DenseRange (ContinuousForm.ofSmoothForm : TauCeti.SmoothForm I M ℝ k → ContinuousForm I M k) :=
  Metric.denseRange_iff.mpr fun ρ ε hε ↦ by
    obtain ⟨α, hα⟩ := ρ.exists_smoothForm_norm_sub_lt hε
    exact ⟨α, by simpa only [dist_eq_norm, norm_sub_rev] using hα⟩

end SmoothApprox

/-! ### Section 2: Continuous `L²` inclusion `ContinuousForm.toHodgeL2` -/

section SmoothInnerFunctional

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [CompactSpace M]

private lemma integrable_continuous_smooth {f : M → ℝ} (hf : Continuous f) :
    let _ : MeasurableSpace M := borel M
    MeasureTheory.Integrable f
      (let _ := IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle
        (IB := I) (n := ∞) (F := E) (V := fun x : M ↦ TangentSpace I x)
       manifoldMeasure I M) := by
  let _ := IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle
    (IB := I) (n := ∞) (F := E) (V := fun x : M ↦ TangentSpace I x)
  let _ : MeasurableSpace M := borel M
  have _ : BorelSpace M := ⟨rfl⟩
  have _ : IsFiniteMeasure (manifoldMeasure I M) := isFiniteMeasure_manifoldMeasure
  exact hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

variable {k : ℕ}

private lemma integral_alternatingFormInner_sq_le (ρ : ContinuousForm I M k)
    (α : TauCeti.SmoothForm I M ℝ k) :
    let _ : MeasurableSpace M := borel M
    (∫ x, TauCeti.alternatingFormInner (TangentSpace I x) k (ρ x) (α.val x)
        ∂(let _ := IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle
            (IB := I) (n := ∞) (F := E) (V := fun x : M ↦ TangentSpace I x)
          manifoldMeasure I M)) ^ 2 ≤
      (∫ x, fiberEuclidNorm (TangentSpace I x) (ρ x) ^ 2
        ∂(let _ := IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle
            (IB := I) (n := ∞) (F := E) (V := fun x : M ↦ TangentSpace I x)
          manifoldMeasure I M)) *
        (∫ x, fiberEuclidNorm (TangentSpace I x) (α.val x) ^ 2
          ∂(let _ := IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle
              (IB := I) (n := ∞) (F := E) (V := fun x : M ↦ TangentSpace I x)
            manifoldMeasure I M)) := by
  let _ := IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle
    (IB := I) (n := ∞) (F := E) (V := fun x : M ↦ TangentSpace I x)
  let _ : MeasurableSpace M := borel M
  have _ : BorelSpace M := ⟨rfl⟩
  let μ := manifoldMeasure I M
  let αc : ContinuousForm I M k := ContinuousForm.ofSmoothForm α
  have hcr : Continuous (fun x : M ↦ fiberEuclidNorm (TangentSpace I x) (ρ x) ^ 2) :=
    (ContinuousForm.continuous_fiberEuclidNorm ρ).pow 2
  have hca : Continuous (fun x : M ↦ fiberEuclidNorm (TangentSpace I x) (α.val x) ^ 2) := by
    have h := ContinuousForm.continuous_fiberEuclidNorm (ContinuousForm.ofSmoothForm α)
    exact (h.mul h).congr fun x ↦ by
      simp only [Pi.mul_apply, ContinuousForm.ofSmoothForm_apply, sq]
  have hcp : Continuous (fun x : M ↦
      TauCeti.alternatingFormInner (TangentSpace I x) k (ρ x) (α.val x)) := by
    simpa only [αc, ContinuousForm.ofSmoothForm_apply] using
      ContinuousForm.continuous_alternatingFormInner ρ αc
  have hir : Integrable (fun x ↦ fiberEuclidNorm (TangentSpace I x) (ρ x) ^ 2) μ :=
    integrable_continuous_smooth (I := I) hcr
  have hia : Integrable (fun x ↦ fiberEuclidNorm (TangentSpace I x) (α.val x) ^ 2) μ :=
    integrable_continuous_smooth (I := I) hca
  have hip : Integrable (fun x ↦
      TauCeti.alternatingFormInner (TangentSpace I x) k (ρ x) (α.val x)) μ :=
    integrable_continuous_smooth (I := I) hcp
  set R : ℝ := ∫ x, fiberEuclidNorm (TangentSpace I x) (ρ x) ^ 2 ∂μ
  set A : ℝ := ∫ x, fiberEuclidNorm (TangentSpace I x) (α.val x) ^ 2 ∂μ
  set P : ℝ := ∫ x, TauCeti.alternatingFormInner (TangentSpace I x) k (ρ x) (α.val x) ∂μ
  have hR_nn : 0 ≤ R := integral_nonneg fun _ ↦ sq_nonneg _
  have hA_nn : 0 ≤ A := integral_nonneg fun _ ↦ sq_nonneg _
  have hquad (t : ℝ) : 0 ≤ t ^ 2 * A - 2 * t * P + R := by
    have hpt (x : M) : 0 ≤ t ^ 2 * fiberEuclidNorm (TangentSpace I x) (α.val x) ^ 2 -
        2 * t * TauCeti.alternatingFormInner (TangentSpace I x) k (ρ x) (α.val x) +
        fiberEuclidNorm (TangentSpace I x) (ρ x) ^ 2 := by
      have hcs := (abs_le.mp (abs_alternatingFormInner_le_fiberEuclidNorm (ρ x) (α.val x))).2
      have hcs' := (abs_le.mp (abs_alternatingFormInner_le_fiberEuclidNorm (ρ x) (α.val x))).1
      nlinarith [sq_nonneg (|t| * fiberEuclidNorm (TangentSpace I x) (α.val x) -
        fiberEuclidNorm (TangentSpace I x) (ρ x)), abs_mul_abs_self t,
        le_abs_self t, neg_le_abs t]
    have hsub_int : Integrable (fun x ↦ t ^ 2 * fiberEuclidNorm (TangentSpace I x) (α.val x) ^ 2 -
        2 * t * TauCeti.alternatingFormInner (TangentSpace I x) k (ρ x) (α.val x)) μ :=
      (hia.const_mul _).sub (hip.const_mul _)
    have hint : ∫ x, (t ^ 2 * fiberEuclidNorm (TangentSpace I x) (α.val x) ^ 2 -
        2 * t * TauCeti.alternatingFormInner (TangentSpace I x) k (ρ x) (α.val x) +
        fiberEuclidNorm (TangentSpace I x) (ρ x) ^ 2) ∂μ = t ^ 2 * A - 2 * t * P + R := by
      rw [integral_add hsub_int hir,
        integral_sub (hia.const_mul (t ^ 2)) (hip.const_mul (2 * t)),
        integral_const_mul, integral_const_mul]
    rw [← hint]
    exact integral_nonneg hpt
  rcases eq_or_lt_of_le hA_nn with hA0 | hA_pos
  · have hP0 : P = 0 := by
      by_contra hne
      have ht := hquad ((R + 1) / (2 * P))
      rw [← hA0, mul_zero, zero_sub] at ht
      have hdiv : 2 * ((R + 1) / (2 * P)) * P = R + 1 := by field_simp
      linarith
    rw [hP0, ← hA0]; norm_num
  · have ht := hquad (P / A)
    have hcalc : (P / A) ^ 2 * A - 2 * (P / A) * P + R = R - P ^ 2 / A := by
      field_simp; ring
    rw [hcalc] at ht
    have hle : P ^ 2 / A ≤ R := by linarith
    exact (div_le_iff₀ hA_pos).mp hle

private noncomputable def smoothInnerFunctional
    (ρ : ContinuousForm I M k) : TauCeti.SmoothForm I M ℝ k →ₗ[ℝ] ℝ where
  toFun α := @MeasureTheory.integral M ℝ _ _ (borel M)
    (let _ := IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle
      (IB := I) (n := ∞) (F := E) (V := fun x : M ↦ TangentSpace I x)
     manifoldMeasure I M)
    (fun x ↦ TauCeti.alternatingFormInner (TangentSpace I x) k (ρ x) (α.val x))
  map_add' α₁ α₂ := by
    let _ := IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle
      (IB := I) (n := ∞) (F := E) (V := fun x : M ↦ TangentSpace I x)
    let _ : MeasurableSpace M := borel M
    have _ : BorelSpace M := ⟨rfl⟩
    have _ : IsFiniteMeasure (manifoldMeasure I M) := isFiniteMeasure_manifoldMeasure
    let β₁ := ContinuousForm.ofSmoothForm α₁
    let β₂ := ContinuousForm.ofSmoothForm α₂
    have hi₁ : Integrable (fun x ↦ TauCeti.alternatingFormInner (TangentSpace I x) k
        (ρ x) (α₁.val x)) (manifoldMeasure I M) := by
      simpa only [β₁, ContinuousForm.ofSmoothForm_apply] using
        (ContinuousForm.continuous_alternatingFormInner ρ β₁).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
    have hi₂ : Integrable (fun x ↦ TauCeti.alternatingFormInner (TangentSpace I x) k
        (ρ x) (α₂.val x)) (manifoldMeasure I M) := by
      simpa only [β₂, ContinuousForm.ofSmoothForm_apply] using
        (ContinuousForm.continuous_alternatingFormInner ρ β₂).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
    have hfun : (fun x ↦ TauCeti.alternatingFormInner (TangentSpace I x) k
          (ρ x) ((α₁ + α₂).val x)) =
        fun x ↦ TauCeti.alternatingFormInner (TangentSpace I x) k (ρ x) (α₁.val x) +
          TauCeti.alternatingFormInner (TangentSpace I x) k (ρ x) (α₂.val x) := by
      funext x
      rw [TauCeti.SmoothForm.add_toRoughForm, Pi.add_apply, map_add]
    rw [hfun, integral_add hi₁ hi₂]
  map_smul' c α := by
    let _ := IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle
      (IB := I) (n := ∞) (F := E) (V := fun x : M ↦ TangentSpace I x)
    let _ : MeasurableSpace M := borel M
    have _ : BorelSpace M := ⟨rfl⟩
    have hfun : (fun x ↦ TauCeti.alternatingFormInner (TangentSpace I x) k
          (ρ x) ((c • α).val x)) =
        fun x ↦ c * TauCeti.alternatingFormInner (TangentSpace I x) k (ρ x) (α.val x) := by
      funext x; simp [map_smul]
    rw [hfun, integral_const_mul, RingHom.id_apply, smul_eq_mul]

end SmoothInnerFunctional

section ContinuousToHodgeL2

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [CompactSpace M] {m k l : ℕ}

private lemma smoothInnerFunctional_bound [NeZero m]
    (o : TauCeti.Manifold.Orientation I M (Fin m)) (hkl : k + l = m)
    (ρ : ContinuousForm I M k) (α : TauCeti.SmoothForm I M ℝ k) :
    ‖smoothInnerFunctional ρ α‖ ≤
      Real.sqrt
          (@MeasureTheory.integral M ℝ _ _ (borel M)
            (let _ := IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle
              (IB := I) (n := ∞) (F := E) (V := fun x : M ↦ TangentSpace I x)
             manifoldMeasure I M)
            (fun x ↦ fiberEuclidNorm (TangentSpace I x) (ρ x) ^ 2)) *
        ‖TauCeti.toH o hkl α‖ := by
  let _ := IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle
    (IB := I) (n := ∞) (F := E) (V := fun x : M ↦ TangentSpace I x)
  let _ : MeasurableSpace M := borel M
  have _ : BorelSpace M := ⟨rfl⟩
  have hnorm_α : ‖TauCeti.toH o hkl α‖ ^ 2 = ∫ x, fiberEuclidNorm (TangentSpace I x) (α.val x) ^ 2
      ∂(manifoldMeasure I M) := by
    rw [TauCeti.norm_toH_sq, TauCeti.hodgeInner_def]
    have hcont : Continuous (fun x : M ↦ fiberEuclidNorm (TangentSpace I x) (α.val x) ^ 2) := by
      have h := ContinuousForm.continuous_fiberEuclidNorm (ContinuousForm.ofSmoothForm α)
      exact (h.mul h).congr fun x ↦ by
        simp only [Pi.mul_apply, ContinuousForm.ofSmoothForm_apply, sq]
    rw [← integralTopForm_smul_riemannianVolumeForm_eq_manifoldMeasure o hcont]
    congr 1; funext x; rw [fiberEuclidNorm_sq]
  have hC_nn : 0 ≤ Real.sqrt (∫ x, fiberEuclidNorm (TangentSpace I x) (ρ x) ^ 2
      ∂(manifoldMeasure I M)) := Real.sqrt_nonneg _
  rw [← sq_le_sq₀ (norm_nonneg _) (mul_nonneg hC_nn (norm_nonneg _)), mul_pow,
    Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _), Real.norm_eq_abs, sq_abs, hnorm_α]
  exact integral_alternatingFormInner_sq_le ρ α

/-- Continuous linear inclusion `ContinuousForm I M k →L[ℝ] TauCeti.HodgeL2 o hkl` defined by
Riesz representation of the `L²` pairing `α ↦ ∫ ⟨ρ, α⟩ ∂manifoldMeasure`. -/
def ContinuousForm.toHodgeL2 [NeZero m] (o : TauCeti.Manifold.Orientation I M (Fin m))
    (hkl : k + l = m) :
    let _ := IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle
      (IB := I) (n := ∞) (F := E) (V := fun x : M ↦ TangentSpace I x)
    ContinuousForm I M k →L[ℝ] TauCeti.HodgeL2 o hkl :=
  let _ := IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle
    (IB := I) (n := ∞) (F := E) (V := fun x : M ↦ TangentSpace I x)
  let _ : MeasurableSpace M := borel M
  have _ : BorelSpace M := ⟨rfl⟩
  have _ : IsFiniteMeasure (manifoldMeasure I M) := isFiniteMeasure_manifoldMeasure
  let measVol : ℝ := Measure.real (manifoldMeasure I M) Set.univ
  LinearMap.mkContinuous
    { toFun := fun ρ ↦
        (InnerProductSpace.toDual ℝ (TauCeti.HodgeL2 o hkl)).symm <|
          LinearMap.extendOfNorm (smoothInnerFunctional ρ) (TauCeti.toH o hkl)
      map_add' := fun ρ₁ ρ₂ ↦ by
        apply (InnerProductSpace.toDual ℝ (TauCeti.HodgeL2 o hkl)).injective
        rw [map_add, LinearIsometryEquiv.apply_symm_apply, LinearIsometryEquiv.apply_symm_apply,
          LinearIsometryEquiv.apply_symm_apply]
        refine ContinuousLinearMap.ext fun u ↦ ?_
        refine (TauCeti.denseRange_toH o hkl).induction_on u
          (isClosed_eq (by fun_prop) (by fun_prop)) fun α ↦ ?_
        change LinearMap.extendOfNorm (smoothInnerFunctional (ρ₁ + ρ₂)) (TauCeti.toH o hkl)
            (TauCeti.toH o hkl α) =
          LinearMap.extendOfNorm (smoothInnerFunctional ρ₁) (TauCeti.toH o hkl)
            (TauCeti.toH o hkl α) +
          LinearMap.extendOfNorm (smoothInnerFunctional ρ₂) (TauCeti.toH o hkl)
            (TauCeti.toH o hkl α)
        rw [LinearMap.extendOfNorm_eq (TauCeti.denseRange_toH o hkl)
            ⟨_, smoothInnerFunctional_bound o hkl (ρ₁ + ρ₂)⟩ α,
          LinearMap.extendOfNorm_eq (TauCeti.denseRange_toH o hkl)
            ⟨_, smoothInnerFunctional_bound o hkl ρ₁⟩ α,
          LinearMap.extendOfNorm_eq (TauCeti.denseRange_toH o hkl)
            ⟨_, smoothInnerFunctional_bound o hkl ρ₂⟩ α]
        simp only [smoothInnerFunctional, LinearMap.coe_mk, AddHom.coe_mk]
        have hi₁ : Integrable (fun x ↦ TauCeti.alternatingFormInner (TangentSpace I x) k
            (ρ₁ x) (α.val x)) (manifoldMeasure I M) := by
          simpa only [ContinuousForm.ofSmoothForm_apply] using
            (ContinuousForm.continuous_alternatingFormInner ρ₁
              (ContinuousForm.ofSmoothForm α)).integrable_of_hasCompactSupport
                (HasCompactSupport.of_compactSpace _)
        have hi₂ : Integrable (fun x ↦ TauCeti.alternatingFormInner (TangentSpace I x) k
            (ρ₂ x) (α.val x)) (manifoldMeasure I M) := by
          simpa only [ContinuousForm.ofSmoothForm_apply] using
            (ContinuousForm.continuous_alternatingFormInner ρ₂
              (ContinuousForm.ofSmoothForm α)).integrable_of_hasCompactSupport
                (HasCompactSupport.of_compactSpace _)
        have hfun : (fun x ↦ TauCeti.alternatingFormInner (TangentSpace I x) k
              ((ρ₁ + ρ₂) x) (α.val x)) =
            fun x ↦ TauCeti.alternatingFormInner (TangentSpace I x) k (ρ₁ x) (α.val x) +
              TauCeti.alternatingFormInner (TangentSpace I x) k (ρ₂ x) (α.val x) := by
          funext x; simp only [ContinuousForm.add_apply, map_add, LinearMap.add_apply]
        rw [hfun, integral_add hi₁ hi₂]
      map_smul' := fun c ρ ↦ by
        apply (InnerProductSpace.toDual ℝ (TauCeti.HodgeL2 o hkl)).injective
        rw [RingHom.id_apply, map_smul, LinearIsometryEquiv.apply_symm_apply,
          LinearIsometryEquiv.apply_symm_apply]
        refine ContinuousLinearMap.ext fun u ↦ ?_
        refine (TauCeti.denseRange_toH o hkl).induction_on u
          (isClosed_eq (by fun_prop) (by fun_prop)) fun α ↦ ?_
        change LinearMap.extendOfNorm (smoothInnerFunctional (c • ρ)) (TauCeti.toH o hkl)
            (TauCeti.toH o hkl α) =
          c • LinearMap.extendOfNorm (smoothInnerFunctional ρ) (TauCeti.toH o hkl)
            (TauCeti.toH o hkl α)
        rw [LinearMap.extendOfNorm_eq (TauCeti.denseRange_toH o hkl)
            ⟨_, smoothInnerFunctional_bound o hkl (c • ρ)⟩ α,
          LinearMap.extendOfNorm_eq (TauCeti.denseRange_toH o hkl)
            ⟨_, smoothInnerFunctional_bound o hkl ρ⟩ α]
        simp only [smoothInnerFunctional, LinearMap.coe_mk, AddHom.coe_mk, smul_eq_mul]
        have hfun : (fun x ↦ TauCeti.alternatingFormInner (TangentSpace I x) k
              ((c • ρ) x) (α.val x)) =
            fun x ↦ c * TauCeti.alternatingFormInner (TangentSpace I x) k (ρ x) (α.val x) := by
          funext x
          simp only [ContinuousForm.smul_apply, map_smul, LinearMap.smul_apply, smul_eq_mul]
        rw [hfun, integral_const_mul] }
    (Real.sqrt measVol) fun ρ ↦ by
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
      rw [LinearIsometryEquiv.norm_map]
      refine ContinuousLinearMap.opNorm_le_bound _
        (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)) fun u ↦ ?_
      refine (TauCeti.denseRange_toH o hkl).induction_on u
        (isClosed_le (by fun_prop) (by fun_prop)) fun α ↦ ?_
      rw [LinearMap.extendOfNorm_eq (TauCeti.denseRange_toH o hkl)
          ⟨_, smoothInnerFunctional_bound o hkl ρ⟩ α]
      refine (smoothInnerFunctional_bound o hkl ρ α).trans ?_
      refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
      rw [← Real.sqrt_sq (norm_nonneg ρ), ← Real.sqrt_mul measureReal_nonneg]
      refine Real.sqrt_le_sqrt ?_
      have hi_le : ∫ x, fiberEuclidNorm (TangentSpace I x) (ρ x) ^ 2 ∂(manifoldMeasure I M) ≤
          ∫ _x : M, ‖ρ‖ ^ 2 ∂(manifoldMeasure I M) :=
        integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _)
          (integrable_const _) (Filter.Eventually.of_forall fun x ↦ pow_le_pow_left₀
            (fiberEuclidNorm_nonneg _) (ContinuousForm.fiberEuclidNorm_apply_le_norm ρ x) 2)
      rw [integral_const, smul_eq_mul] at hi_le
      simpa only [measVol, mul_comm] using hi_le

/-- Inner product of `ρ.toHodgeL2 o hkl` against any smooth form `TauCeti.toH o hkl α`. -/
theorem ContinuousForm.inner_toHodgeL2_toH [NeZero m]
    (o : TauCeti.Manifold.Orientation I M (Fin m)) (hkl : k + l = m)
    (ρ : ContinuousForm I M k) (α : TauCeti.SmoothForm I M ℝ k) :
    ⟪ContinuousForm.toHodgeL2 o hkl ρ, TauCeti.toH o hkl α⟫ =
      @MeasureTheory.integral M ℝ _ _ (borel M)
        (let _ := IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle
          (IB := I) (n := ∞) (F := E) (V := fun x : M ↦ TangentSpace I x)
         manifoldMeasure I M)
        (fun x ↦ TauCeti.alternatingFormInner (TangentSpace I x) k (ρ x) (α.val x)) := by
  let _ := IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle
    (IB := I) (n := ∞) (F := E) (V := fun x : M ↦ TangentSpace I x)
  let _ : MeasurableSpace M := borel M
  have _ : BorelSpace M := ⟨rfl⟩
  change ⟪(InnerProductSpace.toDual ℝ (TauCeti.HodgeL2 o hkl)).symm
      (LinearMap.extendOfNorm (smoothInnerFunctional ρ) (TauCeti.toH o hkl)),
    TauCeti.toH o hkl α⟫ = _
  rw [InnerProductSpace.toDual_symm_apply]
  exact LinearMap.extendOfNorm_eq (TauCeti.denseRange_toH o hkl)
    ⟨_, smoothInnerFunctional_bound o hkl ρ⟩ α

/-- `ContinuousForm.toHodgeL2` agrees with `TauCeti.toH` on smooth forms. -/
@[simp]
theorem ContinuousForm.toHodgeL2_ofSmoothForm [NeZero m]
    (o : TauCeti.Manifold.Orientation I M (Fin m)) (hkl : k + l = m)
    (α : TauCeti.SmoothForm I M ℝ k) :
    ContinuousForm.toHodgeL2 o hkl (ContinuousForm.ofSmoothForm α) = TauCeti.toH o hkl α := by
  let _ := IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle
    (IB := I) (n := ∞) (F := E) (V := fun x : M ↦ TangentSpace I x)
  refine (TauCeti.denseRange_toH o hkl).eq_of_inner_right ℝ fun β ↦ ?_
  rw [real_inner_comm (ContinuousForm.toHodgeL2 o hkl (ContinuousForm.ofSmoothForm α))
      (TauCeti.toH o hkl β),
    real_inner_comm (TauCeti.toH o hkl α) (TauCeti.toH o hkl β),
    ContinuousForm.inner_toHodgeL2_toH, TauCeti.inner_toH, TauCeti.hodgeInner_def]
  have hcont : Continuous (fun x : M ↦
      TauCeti.alternatingFormInner (TangentSpace I x) k (α.val x) (β.val x)) := by
    simpa only [ContinuousForm.ofSmoothForm_apply] using
      ContinuousForm.continuous_alternatingFormInner (ContinuousForm.ofSmoothForm α)
        (ContinuousForm.ofSmoothForm β)
  rw [integralTopForm_smul_riemannianVolumeForm_eq_manifoldMeasure o hcont]
  simp only [ContinuousForm.ofSmoothForm_apply]

/-- Operator-norm bound `‖ContinuousForm.toHodgeL2 o hkl ρ‖ ≤ √(μ M) * ‖ρ‖`. -/
theorem ContinuousForm.norm_toHodgeL2_le [NeZero m]
    (o : TauCeti.Manifold.Orientation I M (Fin m)) (hkl : k + l = m)
    (ρ : ContinuousForm I M k) :
    ‖ContinuousForm.toHodgeL2 o hkl ρ‖ ≤
      Real.sqrt
          (@MeasureTheory.Measure.real M (borel M)
            (let _ := IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle
              (IB := I) (n := ∞) (F := E) (V := fun x : M ↦ TangentSpace I x)
             manifoldMeasure I M)
            Set.univ) *
        ‖ρ‖ := by
  let _ := IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle
    (IB := I) (n := ∞) (F := E) (V := fun x : M ↦ TangentSpace I x)
  let _ : MeasurableSpace M := borel M
  have _ : BorelSpace M := ⟨rfl⟩
  have hnorm_op : ‖ContinuousForm.toHodgeL2 o hkl‖ ≤
      Real.sqrt (Measure.real (manifoldMeasure I M) Set.univ) := by
    unfold ContinuousForm.toHodgeL2
    exact LinearMap.mkContinuous_norm_le _ (Real.sqrt_nonneg _) _
  exact (ContinuousLinearMap.le_opNorm _ ρ).trans
    (mul_le_mul_of_nonneg_right hnorm_op (norm_nonneg ρ))

/-- Squared Hilbert norm of `ContinuousForm.toHodgeL2 o hkl ρ`. -/
theorem ContinuousForm.norm_toHodgeL2_sq [T2Space M] [NeZero m]
    (o : TauCeti.Manifold.Orientation I M (Fin m)) (hkl : k + l = m)
    (ρ : ContinuousForm I M k) :
    ‖ContinuousForm.toHodgeL2 o hkl ρ‖ ^ 2 =
      @MeasureTheory.integral M ℝ _ _ (borel M)
        (let _ := IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle
          (IB := I) (n := ∞) (F := E) (V := fun x : M ↦ TangentSpace I x)
         manifoldMeasure I M)
        (fun x ↦ fiberEuclidNorm (TangentSpace I x) (ρ x) ^ 2) := by
  let _ := IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle
    (IB := I) (n := ∞) (F := E) (V := fun x : M ↦ TangentSpace I x)
  let _ : MeasurableSpace M := borel M
  have _ : BorelSpace M := ⟨rfl⟩
  have _ : IsFiniteMeasure (manifoldMeasure I M) := isFiniteMeasure_manifoldMeasure
  let F := LinearMap.extendOfNorm (smoothInnerFunctional ρ) (TauCeti.toH o hkl)
  have hF_norm : ‖ContinuousForm.toHodgeL2 o hkl ρ‖ = ‖F‖ := by
    change ‖(InnerProductSpace.toDual ℝ (TauCeti.HodgeL2 o hkl)).symm F‖ = ‖F‖
    exact LinearIsometryEquiv.norm_map _ _
  have hupper : ‖F‖ ^ 2 ≤ ∫ x, fiberEuclidNorm (TangentSpace I x) (ρ x) ^ 2
      ∂(manifoldMeasure I M) := by
    have hbn := LinearMap.opNorm_extendOfNorm_le (TauCeti.denseRange_toH o hkl)
      (Real.sqrt_nonneg _) (smoothInnerFunctional_bound o hkl ρ)
    exact (pow_le_pow_left₀ (norm_nonneg F) hbn 2).trans_eq
      (Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _))
  refine le_antisymm (hF_norm ▸ hupper) ?_
  by_contra! hlt
  let μ := manifoldMeasure I M
  let measVol : ℝ := (μ Set.univ).toReal
  let ε : ℝ := (∫ x, fiberEuclidNorm (TangentSpace I x) (ρ x) ^ 2 ∂μ) -
    ‖ContinuousForm.toHodgeL2 o hkl ρ‖ ^ 2
  have hε_pos : 0 < ε := sub_pos.2 hlt
  let C : ℝ := ‖ContinuousForm.toHodgeL2 o hkl ρ‖ * Real.sqrt measVol + ‖ρ‖ * measVol + 1
  have hC_pos : 0 < C := by positivity
  obtain ⟨α, hα⟩ := ρ.exists_smoothForm_norm_sub_lt (div_pos hε_pos hC_pos)
  let δ : ℝ := ‖ρ - ContinuousForm.ofSmoothForm α‖
  have hδ_lt : δ < ε / C := hα
  have hα_toH : ‖TauCeti.toH o hkl α‖ ≤
      ‖ContinuousForm.toHodgeL2 o hkl ρ‖ + Real.sqrt measVol * δ := by
    have hsub : TauCeti.toH o hkl α = ContinuousForm.toHodgeL2 o hkl ρ -
        ContinuousForm.toHodgeL2 o hkl (ρ - ContinuousForm.ofSmoothForm α) := by
      rw [map_sub, ContinuousForm.toHodgeL2_ofSmoothForm]; abel
    rw [hsub]
    refine (norm_sub_le _ _).trans (add_le_add le_rfl ?_)
    simpa only [measVol, Measure.real_def] using
      ContinuousForm.norm_toHodgeL2_le o hkl (ρ - ContinuousForm.ofSmoothForm α)
  have hsplit : ∫ x, fiberEuclidNorm (TangentSpace I x) (ρ x) ^ 2 ∂μ =
      ⟪ContinuousForm.toHodgeL2 o hkl ρ, TauCeti.toH o hkl α⟫ +
        ∫ x, TauCeti.alternatingFormInner (TangentSpace I x) k
          (ρ x) ((ρ - ContinuousForm.ofSmoothForm α) x) ∂μ := by
    rw [ContinuousForm.inner_toHodgeL2_toH]
    have hi₁ : Integrable (fun x ↦ TauCeti.alternatingFormInner (TangentSpace I x) k
        (ρ x) (α.val x)) μ := by
      simpa only [ContinuousForm.ofSmoothForm_apply] using
        (ContinuousForm.continuous_alternatingFormInner ρ
          (ContinuousForm.ofSmoothForm α)).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
    have hi₂ : Integrable (fun x ↦ TauCeti.alternatingFormInner (TangentSpace I x) k
        (ρ x) ((ρ - ContinuousForm.ofSmoothForm α) x)) μ :=
      (ContinuousForm.continuous_alternatingFormInner ρ
        (ρ - ContinuousForm.ofSmoothForm α)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    rw [← integral_add hi₁ hi₂]
    congr 1; funext x
    rw [← LinearMap.map_add, ContinuousForm.sub_apply, ContinuousForm.ofSmoothForm_apply,
      add_sub_cancel, fiberEuclidNorm_sq]
  have hterm1 : ⟪ContinuousForm.toHodgeL2 o hkl ρ, TauCeti.toH o hkl α⟫ ≤
      ‖ContinuousForm.toHodgeL2 o hkl ρ‖ ^ 2 +
        ‖ContinuousForm.toHodgeL2 o hkl ρ‖ * Real.sqrt measVol * δ := by
    calc ⟪ContinuousForm.toHodgeL2 o hkl ρ, TauCeti.toH o hkl α⟫
        ≤ ‖ContinuousForm.toHodgeL2 o hkl ρ‖ * ‖TauCeti.toH o hkl α‖ :=
          real_inner_le_norm _ _
      _ ≤ ‖ContinuousForm.toHodgeL2 o hkl ρ‖ *
            (‖ContinuousForm.toHodgeL2 o hkl ρ‖ + Real.sqrt measVol * δ) :=
          mul_le_mul_of_nonneg_left hα_toH (norm_nonneg _)
      _ = ‖ContinuousForm.toHodgeL2 o hkl ρ‖ ^ 2 +
            ‖ContinuousForm.toHodgeL2 o hkl ρ‖ * Real.sqrt measVol * δ := by ring
  have hterm2 : ∫ x, TauCeti.alternatingFormInner (TangentSpace I x) k
        (ρ x) ((ρ - ContinuousForm.ofSmoothForm α) x) ∂μ ≤ ‖ρ‖ * measVol * δ := by
    have hi : Integrable (fun x ↦ TauCeti.alternatingFormInner (TangentSpace I x) k
        (ρ x) ((ρ - ContinuousForm.ofSmoothForm α) x)) μ :=
      (ContinuousForm.continuous_alternatingFormInner ρ
        (ρ - ContinuousForm.ofSmoothForm α)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    calc ∫ x, TauCeti.alternatingFormInner (TangentSpace I x) k
            (ρ x) ((ρ - ContinuousForm.ofSmoothForm α) x) ∂μ
        ≤ ∫ _x : M, ‖ρ‖ * δ ∂μ := integral_mono hi (integrable_const _) fun x ↦ by
            refine (le_abs_self _).trans
              ((abs_alternatingFormInner_le_fiberEuclidNorm _ _).trans ?_)
            exact mul_le_mul (ContinuousForm.fiberEuclidNorm_apply_le_norm ρ x)
              (ContinuousForm.fiberEuclidNorm_apply_le_norm _ x)
              (fiberEuclidNorm_nonneg _) (norm_nonneg _)
      _ = ‖ρ‖ * measVol * δ := by
          rw [integral_const, smul_eq_mul, Measure.real_def]
          dsimp only [measVol]; ring
  have hlt_eps : (‖ContinuousForm.toHodgeL2 o hkl ρ‖ * Real.sqrt measVol + ‖ρ‖ * measVol) * δ <
      ε := by
    have hcoeff : ‖ContinuousForm.toHodgeL2 o hkl ρ‖ * Real.sqrt measVol + ‖ρ‖ * measVol < C := by
      dsimp only [C]; linarith
    have hmul : (‖ContinuousForm.toHodgeL2 o hkl ρ‖ * Real.sqrt measVol + ‖ρ‖ * measVol) * δ ≤
        C * δ := mul_le_mul_of_nonneg_right hcoeff.le (norm_nonneg _)
    have hCδ : C * δ < ε := (lt_div_iff₀ hC_pos).mp hδ_lt |>.trans_eq' (mul_comm δ C)
    linarith
  linarith [hsplit, hterm1, hterm2, hlt_eps]

/-- `L²` inner product of two continuous forms under `ContinuousForm.toHodgeL2`. -/
theorem ContinuousForm.inner_toHodgeL2 [T2Space M] [NeZero m]
    (o : TauCeti.Manifold.Orientation I M (Fin m)) (hkl : k + l = m)
    (ρ₁ ρ₂ : ContinuousForm I M k) :
    ⟪ContinuousForm.toHodgeL2 o hkl ρ₁, ContinuousForm.toHodgeL2 o hkl ρ₂⟫ =
      @MeasureTheory.integral M ℝ _ _ (borel M)
        (let _ := IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle
          (IB := I) (n := ∞) (F := E) (V := fun x : M ↦ TangentSpace I x)
         manifoldMeasure I M)
        (fun x ↦ TauCeti.alternatingFormInner (TangentSpace I x) k (ρ₁ x) (ρ₂ x)) := by
  let _ := IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle
    (IB := I) (n := ∞) (F := E) (V := fun x : M ↦ TangentSpace I x)
  let _ : MeasurableSpace M := borel M
  have _ : BorelSpace M := ⟨rfl⟩
  have hpol : ⟪ContinuousForm.toHodgeL2 o hkl ρ₁, ContinuousForm.toHodgeL2 o hkl ρ₂⟫ =
      (‖ContinuousForm.toHodgeL2 o hkl (ρ₁ + ρ₂)‖ ^ 2 -
        ‖ContinuousForm.toHodgeL2 o hkl ρ₁‖ ^ 2 -
        ‖ContinuousForm.toHodgeL2 o hkl ρ₂‖ ^ 2) / 2 := by
    rw [map_add, norm_add_sq_real]; ring
  rw [hpol, ContinuousForm.norm_toHodgeL2_sq, ContinuousForm.norm_toHodgeL2_sq,
    ContinuousForm.norm_toHodgeL2_sq]
  have hi₁ : Integrable (fun x ↦ fiberEuclidNorm (TangentSpace I x) (ρ₁ x) ^ 2)
      (manifoldMeasure I M) :=
    integrable_continuous_smooth (I := I) ((ContinuousForm.continuous_fiberEuclidNorm ρ₁).pow 2)
  have hi₂ : Integrable (fun x ↦ fiberEuclidNorm (TangentSpace I x) (ρ₂ x) ^ 2)
      (manifoldMeasure I M) :=
    integrable_continuous_smooth (I := I) ((ContinuousForm.continuous_fiberEuclidNorm ρ₂).pow 2)
  have hi₁₂ : Integrable (fun x ↦
      TauCeti.alternatingFormInner (TangentSpace I x) k (ρ₁ x) (ρ₂ x)) (manifoldMeasure I M) :=
    integrable_continuous_smooth (I := I) (ContinuousForm.continuous_alternatingFormInner ρ₁ ρ₂)
  have hexp : (fun x ↦ fiberEuclidNorm (TangentSpace I x) ((ρ₁ + ρ₂) x) ^ 2) =
      fun x ↦ fiberEuclidNorm (TangentSpace I x) (ρ₁ x) ^ 2 +
        fiberEuclidNorm (TangentSpace I x) (ρ₂ x) ^ 2 +
        2 * TauCeti.alternatingFormInner (TangentSpace I x) k (ρ₁ x) (ρ₂ x) := by
    funext x
    rw [fiberEuclidNorm_sq, fiberEuclidNorm_sq, fiberEuclidNorm_sq, ContinuousForm.add_apply,
      map_add, LinearMap.map_add₂, LinearMap.map_add₂,
      TauCeti.alternatingFormInner_comm (V := TangentSpace I x) (ρ₂ x) (ρ₁ x)]
    ring
  have hi12_sum : Integrable (fun x ↦ fiberEuclidNorm (TangentSpace I x) (ρ₁ x) ^ 2 +
      fiberEuclidNorm (TangentSpace I x) (ρ₂ x) ^ 2) (manifoldMeasure I M) :=
    hi₁.add hi₂
  rw [hexp, integral_add hi12_sum (hi₁₂.const_mul 2), integral_add hi₁ hi₂,
    integral_const_mul]
  ring

/-- `ContinuousForm.toHodgeL2` is injective on compact Hausdorff manifolds. -/
theorem ContinuousForm.toHodgeL2_injective [T2Space M] [NeZero m]
    (o : TauCeti.Manifold.Orientation I M (Fin m)) (hkl : k + l = m) :
    Function.Injective (ContinuousForm.toHodgeL2 o hkl :
      ContinuousForm I M k → TauCeti.HodgeL2 o hkl) := by
  let _ := IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle
    (IB := I) (n := ∞) (F := E) (V := fun x : M ↦ TangentSpace I x)
  let _ : MeasurableSpace M := borel M
  have _ : BorelSpace M := ⟨rfl⟩
  let _ : IsManifold I ((0 : ℕ∞ω) + 1) M := by
    simpa only [zero_add] using (inferInstance : IsManifold I 1 M)
  let _ : IsContMDiffRiemannianBundle I 0 E (fun x : M ↦ TangentSpace I x) :=
    Bundle.IsContinuousRiemannianBundle.toIsContMDiffZero
  rw [injective_iff_map_eq_zero]
  intro ρ hρ
  have hint0 : ∫ x, fiberEuclidNorm (TangentSpace I x) (ρ x) ^ 2 ∂(manifoldMeasure I M) = 0 := by
    rw [← ContinuousForm.norm_toHodgeL2_sq o hkl ρ, hρ, norm_zero, sq, mul_zero]
  have hcont : Continuous (fun x : M ↦ fiberEuclidNorm (TangentSpace I x) (ρ x) ^ 2) :=
    (ContinuousForm.continuous_fiberEuclidNorm ρ).pow 2
  have htop0 : TauCeti.integralTopForm o
      (fun x ↦ (fiberEuclidNorm (TangentSpace I x) (ρ x) ^ 2) •
        TauCeti.riemannianVolumeForm o x) = 0 := by
    rw [integralTopForm_smul_riemannianVolumeForm_eq_manifoldMeasure o hcont, hint0]
  refine ContinuousForm.ext (funext fun x₀ ↦ ?_)
  by_contra hx₀
  have hx₀' : fiberEuclidNorm (TangentSpace I x₀) (ρ x₀) ≠ 0 :=
    fiberEuclidNorm_eq_zero_iff.not.mpr hx₀
  have hpos : 0 < fiberEuclidNorm (TangentSpace I x₀) (ρ x₀) ^ 2 :=
    sq_pos_of_pos (lt_of_le_of_ne (fiberEuclidNorm_nonneg _) hx₀'.symm)
  have hsm : TauCeti.IsSmoothForm I 0 (fun x ↦
      (fiberEuclidNorm (TangentSpace I x) (ρ x) ^ 2) • TauCeti.riemannianVolumeForm o x) :=
    (TauCeti.isSmoothForm_riemannianVolumeForm (n := 0) o).fun_smul (contMDiff_zero_iff.mpr hcont)
  let _ := o.fact_finrank_tangentSpace x₀
  let b := (o.orientationAt x₀).finOrthonormalBasis (NeZero.pos m) Fact.out
  have hb : b.toBasis.orientation = o.orientationAt x₀ :=
    Orientation.finOrthonormalBasis_orientation (NeZero.pos m) Fact.out (o.orientationAt x₀)
  have hlt := TauCeti.integralTopForm_pos o hsm
    (isCompact_univ.of_isClosed_subset (_root_.isClosed_tsupport _) (Set.subset_univ _))
    (fun x c hc ↦ by
      let _ := o.fact_finrank_tangentSpace x
      rw [_root_.smul_apply, smul_eq_mul, TauCeti.riemannianVolumeForm_apply]
      exact mul_nonneg (sq_nonneg _) (Orientation.volumeForm_apply_pos_iff.mpr hc).le)
    ⟨x₀, b.toBasis, hb, by
      rw [_root_.smul_apply, smul_eq_mul, OrthonormalBasis.coe_toBasis,
        TauCeti.riemannianVolumeForm_apply_orthonormal o x₀ b hb, mul_one]
      exact hpos⟩
  exact hlt.ne' htop0

/-- `ContinuousForm.hodgeStar` preserves the `L²` Hilbert norm. -/
@[simp]
theorem ContinuousForm.norm_hodgeStar_toHodgeL2 [T2Space M] [NeZero m]
    (o : TauCeti.Manifold.Orientation I M (Fin m)) (hkl : k + l = m) (hlk : l + k = m)
    (ρ : ContinuousForm I M k) :
    ‖ContinuousForm.toHodgeL2 o hlk
        (let _ := IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle
          (IB := I) (n := ∞) (F := E) (V := fun x : M ↦ TangentSpace I x)
         ρ.hodgeStar o hkl)‖ =
      ‖ContinuousForm.toHodgeL2 o hkl ρ‖ := by
  let _ := IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle
    (IB := I) (n := ∞) (F := E) (V := fun x : M ↦ TangentSpace I x)
  refine sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _) |>.mp ?_
  rw [ContinuousForm.norm_toHodgeL2_sq, ContinuousForm.norm_toHodgeL2_sq]
  congr 1; funext x
  let _ := o.fact_finrank_tangentSpace x
  rw [ContinuousForm.hodgeStar_apply, fiberEuclidNorm_formHodgeStar]

end ContinuousToHodgeL2

/-! ### Section 3: Hilbert Hodge star and continuous–`L²` wedge pairing -/

section HodgeStarAndPairing

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] {m k l : ℕ}

private lemma hodgeInner_hodgeStar (o : TauCeti.Manifold.Orientation I M (Fin m)) (hkl : k + l = m)
    (α β : TauCeti.SmoothForm I M ℝ k) :
    TauCeti.hodgeInner o (TauCeti.SmoothForm.hodgeStar o hkl α)
        (TauCeti.SmoothForm.hodgeStar o hkl β) =
      TauCeti.hodgeInner o α β := by
  rw [TauCeti.hodgeInner_def, TauCeti.hodgeInner_def]
  congr 1; funext x
  let _ := o.fact_finrank_tangentSpace x
  simp_rw [TauCeti.SmoothForm.coe_hodgeStar, TauCeti.RoughForm.hodgeStar_apply]
  congr 1
  exact (o.orientationAt x).alternatingFormInner_formHodgeStar
    (hkl.trans (o.fact_finrank_tangentSpace x).out.symm) (α.val x) (β.val x)

variable [CompactSpace M]

private noncomputable def hodgeStarPreToHodgeL2 [NeZero m]
    (o : TauCeti.Manifold.Orientation I M (Fin m)) (hkl : k + l = m) (hlk : l + k = m) :
    TauCeti.SmoothForm I M ℝ k →ₗ[ℝ] TauCeti.HodgeL2 o hlk :=
  (TauCeti.toH o hlk).comp (TauCeti.SmoothForm.hodgeStar o hkl)

private lemma norm_hodgeStarPreToHodgeL2 [NeZero m]
    (o : TauCeti.Manifold.Orientation I M (Fin m)) (hkl : k + l = m) (hlk : l + k = m)
    (α : TauCeti.SmoothForm I M ℝ k) :
    ‖hodgeStarPreToHodgeL2 o hkl hlk α‖ = 1 * ‖TauCeti.toH o hkl α‖ := by
  rw [one_mul]
  refine sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _) |>.mp ?_
  rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
  change ⟪TauCeti.toH o hlk (TauCeti.SmoothForm.hodgeStar o hkl α),
      TauCeti.toH o hlk (TauCeti.SmoothForm.hodgeStar o hkl α)⟫ =
    ⟪TauCeti.toH o hkl α, TauCeti.toH o hkl α⟫
  rw [TauCeti.inner_toH, TauCeti.inner_toH, hodgeInner_hodgeStar]

private noncomputable def hodgeStarL2CLM [NeZero m]
    (o : TauCeti.Manifold.Orientation I M (Fin m)) (hkl : k + l = m) (hlk : l + k = m) :
    TauCeti.HodgeL2 o hkl →L[ℝ] TauCeti.HodgeL2 o hlk :=
  LinearMap.extendOfNorm (hodgeStarPreToHodgeL2 o hkl hlk) (TauCeti.toH o hkl)

private lemma hodgeStarL2CLM_toH [NeZero m]
    (o : TauCeti.Manifold.Orientation I M (Fin m)) (hkl : k + l = m) (hlk : l + k = m)
    (α : TauCeti.SmoothForm I M ℝ k) :
    hodgeStarL2CLM o hkl hlk (TauCeti.toH o hkl α) =
      TauCeti.toH o hlk (TauCeti.SmoothForm.hodgeStar o hkl α) :=
  LinearMap.extendOfNorm_eq (TauCeti.denseRange_toH o hkl)
    ⟨1, fun α ↦ (norm_hodgeStarPreToHodgeL2 o hkl hlk α).le⟩ α

private lemma hodgeStarL2CLM_hodgeStarL2CLM [NeZero m]
    (o : TauCeti.Manifold.Orientation I M (Fin m)) (hkl : k + l = m) (hlk : l + k = m)
    (w : TauCeti.HodgeL2 o hkl) :
    hodgeStarL2CLM o hlk hkl (hodgeStarL2CLM o hkl hlk w) = (-1 : ℝ) ^ (k * l) • w := by
  refine (TauCeti.denseRange_toH o hkl).induction_on w
    (isClosed_eq (by fun_prop) (by fun_prop)) fun α ↦ ?_
  rw [hodgeStarL2CLM_toH, hodgeStarL2CLM_toH, TauCeti.SmoothForm.hodgeStar_hodgeStar o hkl hlk,
    map_smul]

private lemma norm_hodgeStarL2CLM [NeZero m]
    (o : TauCeti.Manifold.Orientation I M (Fin m)) (hkl : k + l = m) (hlk : l + k = m)
    (w : TauCeti.HodgeL2 o hkl) :
    ‖hodgeStarL2CLM o hkl hlk w‖ = ‖w‖ := by
  refine (TauCeti.denseRange_toH o hkl).induction_on w
    (isClosed_eq (by fun_prop) continuous_norm) fun α ↦ ?_
  rw [hodgeStarL2CLM_toH]
  have hnorm : ‖TauCeti.toH o hlk (TauCeti.SmoothForm.hodgeStar o hkl α)‖ =
      1 * ‖TauCeti.toH o hkl α‖ :=
    norm_hodgeStarPreToHodgeL2 o hkl hlk α
  simpa only [one_mul] using hnorm

private lemma neg_one_pow_mul_self_l2 (k l : ℕ) :
    ((-1 : ℝ) ^ (k * l)) * ((-1 : ℝ) ^ (k * l)) = 1 := by
  rw [← mul_pow]; norm_num

/-- The Hilbert Hodge star linear isometric equivalence
`TauCeti.HodgeL2 o hkl ≃ₗᵢ[ℝ] TauCeti.HodgeL2 o hlk`. -/
def hodgeStarL2 [NeZero m] (o : TauCeti.Manifold.Orientation I M (Fin m))
    (hkl : k + l = m) (hlk : l + k = m) :
    TauCeti.HodgeL2 o hkl ≃ₗᵢ[ℝ] TauCeti.HodgeL2 o hlk where
  toLinearEquiv :=
    { toFun := hodgeStarL2CLM o hkl hlk
      invFun := (-1 : ℝ) ^ (k * l) • hodgeStarL2CLM o hlk hkl
      map_add' := map_add _
      map_smul' := map_smul _
      left_inv := fun w ↦ by
        change (-1 : ℝ) ^ (k * l) • hodgeStarL2CLM o hlk hkl (hodgeStarL2CLM o hkl hlk w) = w
        rw [hodgeStarL2CLM_hodgeStarL2CLM, smul_smul, neg_one_pow_mul_self_l2, one_smul]
      right_inv := fun w ↦ by
        change hodgeStarL2CLM o hkl hlk ((-1 : ℝ) ^ (k * l) • hodgeStarL2CLM o hlk hkl w) = w
        rw [map_smul, hodgeStarL2CLM_hodgeStarL2CLM, smul_smul, mul_comm l k,
          neg_one_pow_mul_self_l2, one_smul] }
  norm_map' := norm_hodgeStarL2CLM o hkl hlk

/-- Action of `hodgeStarL2` on smooth forms. -/
@[simp]
theorem hodgeStarL2_toH [NeZero m] (o : TauCeti.Manifold.Orientation I M (Fin m))
    (hkl : k + l = m) (hlk : l + k = m) (α : TauCeti.SmoothForm I M ℝ k) :
    hodgeStarL2 o hkl hlk (TauCeti.toH o hkl α) =
      TauCeti.toH o hlk (TauCeti.SmoothForm.hodgeStar o hkl α) :=
  hodgeStarL2CLM_toH o hkl hlk α

/-- Action of `hodgeStarL2` on continuous forms embedded in `L²`. -/
@[simp]
theorem hodgeStarL2_toHodgeL2 [NeZero m] (o : TauCeti.Manifold.Orientation I M (Fin m))
    (hkl : k + l = m) (hlk : l + k = m) (ρ : ContinuousForm I M k) :
    hodgeStarL2 o hkl hlk (ContinuousForm.toHodgeL2 o hkl ρ) =
      ContinuousForm.toHodgeL2 o hlk
        (let _ := IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle
          (IB := I) (n := ∞) (F := E) (V := fun x : M ↦ TangentSpace I x)
         ρ.hodgeStar o hkl) := by
  let _ := IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle
    (IB := I) (n := ∞) (F := E) (V := fun x : M ↦ TangentSpace I x)
  refine (TauCeti.denseRange_toH o hlk).eq_of_inner_right ℝ fun β ↦ ?_
  rw [real_inner_comm (hodgeStarL2 o hkl hlk (ContinuousForm.toHodgeL2 o hkl ρ))
      (TauCeti.toH o hlk β),
    real_inner_comm (ContinuousForm.toHodgeL2 o hlk (ρ.hodgeStar o hkl)) (TauCeti.toH o hlk β)]
  have h1 : ⟪hodgeStarL2 o hkl hlk (ContinuousForm.toHodgeL2 o hkl ρ), TauCeti.toH o hlk β⟫ =
      ⟪ContinuousForm.toHodgeL2 o hkl ρ, (hodgeStarL2 o hkl hlk).symm (TauCeti.toH o hlk β)⟫ :=
    (hodgeStarL2 o hkl hlk).inner_map_eq_flip _ _
  have hsymm : (hodgeStarL2 o hkl hlk).symm (TauCeti.toH o hlk β) =
      (-1 : ℝ) ^ (k * l) • TauCeti.toH o hkl (TauCeti.SmoothForm.hodgeStar o hlk β) := by
    change (-1 : ℝ) ^ (k * l) • hodgeStarL2CLM o hlk hkl (TauCeti.toH o hlk β) = _
    rw [hodgeStarL2CLM_toH]
  rw [h1, hsymm, inner_smul_right, ContinuousForm.inner_toHodgeL2_toH,
    ContinuousForm.inner_toHodgeL2_toH]
  let _ : MeasurableSpace M := borel M
  have _ : BorelSpace M := ⟨rfl⟩
  rw [← integral_const_mul]
  congr 1; funext x
  let _ := o.fact_finrank_tangentSpace x
  rw [ContinuousForm.hodgeStar_apply, TauCeti.SmoothForm.coe_hodgeStar,
    TauCeti.RoughForm.hodgeStar_apply]
  have hid := o.orientationAt x |>.alternatingFormInner_formHodgeStar
    (hkl.trans (o.fact_finrank_tangentSpace x).out.symm) (ρ x)
    ((-1 : ℝ) ^ (k * l) • (o.orientationAt x).formHodgeStar
      (hlk.trans (o.fact_finrank_tangentSpace x).out.symm) (β.val x))
  rw [map_smul, Orientation.formHodgeStar_formHodgeStar, smul_smul, mul_comm l k,
    neg_one_pow_mul_self_l2, one_smul] at hid
  rw [map_smul, smul_eq_mul] at hid
  exact hid.symm

/-- Involution formula `hodgeStarL2 (hodgeStarL2 w) = (-1) ^ (k * l) • w`. -/
@[simp]
theorem hodgeStarL2_hodgeStarL2 [NeZero m] (o : TauCeti.Manifold.Orientation I M (Fin m))
    (hkl : k + l = m) (hlk : l + k = m) (w : TauCeti.HodgeL2 o hkl) :
    hodgeStarL2 o hlk hkl (hodgeStarL2 o hkl hlk w) = (-1 : ℝ) ^ (k * l) • w :=
  hodgeStarL2CLM_hodgeStarL2CLM o hkl hlk w

/-- Action of `(hodgeStarL2 o hkl hlk).symm` on smooth forms. -/
@[simp]
theorem hodgeStarL2_symm_toH [NeZero m] (o : TauCeti.Manifold.Orientation I M (Fin m))
    (hkl : k + l = m) (hlk : l + k = m) (β : TauCeti.SmoothForm I M ℝ l) :
    (hodgeStarL2 o hkl hlk).symm (TauCeti.toH o hlk β) =
      (-1 : ℝ) ^ (k * l) • TauCeti.toH o hkl (TauCeti.SmoothForm.hodgeStar o hlk β) := by
  change (-1 : ℝ) ^ (k * l) • hodgeStarL2CLM o hlk hkl (TauCeti.toH o hlk β) = _
  rw [hodgeStarL2CLM_toH]

/-- Adjointness of `hodgeStarL2` on the left: `⟪⋆w, η⟫ = (-1)^(k*l) * ⟪w, ⋆η⟫`. -/
theorem inner_hodgeStarL2_left [NeZero m] (o : TauCeti.Manifold.Orientation I M (Fin m))
    (hkl : k + l = m) (hlk : l + k = m)
    (w : TauCeti.HodgeL2 o hkl) (η : TauCeti.HodgeL2 o hlk) :
    ⟪hodgeStarL2 o hkl hlk w, η⟫ =
      (-1 : ℝ) ^ (k * l) * ⟪w, hodgeStarL2 o hlk hkl η⟫ := by
  have h := (hodgeStarL2 o hkl hlk).inner_map_eq_flip w η
  rw [h]
  change ⟪w, (-1 : ℝ) ^ (k * l) • hodgeStarL2CLM o hlk hkl η⟫ = _
  rw [inner_smul_right]
  rfl

/-- Adjointness of `hodgeStarL2` on the right: `⟪η, ⋆w⟫ = (-1)^(k*l) * ⟪⋆η, w⟫`. -/
theorem inner_hodgeStarL2_right [NeZero m] (o : TauCeti.Manifold.Orientation I M (Fin m))
    (hkl : k + l = m) (hlk : l + k = m)
    (η : TauCeti.HodgeL2 o hlk) (w : TauCeti.HodgeL2 o hkl) :
    ⟪η, hodgeStarL2 o hkl hlk w⟫ =
      (-1 : ℝ) ^ (k * l) * ⟪hodgeStarL2 o hlk hkl η, w⟫ := by
  rw [real_inner_comm, inner_hodgeStarL2_left, real_inner_comm]

/-- The bounded bilinear wedge pairing `(ρ, w) ↦ ∫_M ρ ∧ w` between `ContinuousForm I M k`
and `TauCeti.HodgeL2 o hlk` (`k + l = m`), realized via Riesz duality as
`⟪(ρ.hodgeStar o hkl).toHodgeL2 o hlk, w⟫`. -/
def continuousFormHodgePairing [NeZero m] (o : TauCeti.Manifold.Orientation I M (Fin m))
    (hkl : k + l = m) (hlk : l + k = m) :
    let _ := IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle
      (IB := I) (n := ∞) (F := E) (V := fun x : M ↦ TangentSpace I x)
    ContinuousForm I M k →L[ℝ] TauCeti.HodgeL2 o hlk →L[ℝ] ℝ :=
  let _ := IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle
    (IB := I) (n := ∞) (F := E) (V := fun x : M ↦ TangentSpace I x)
  let dualMap : TauCeti.HodgeL2 o hlk →L[ℝ] TauCeti.HodgeL2 o hlk →L[ℝ] ℝ :=
    (InnerProductSpace.toDual ℝ (TauCeti.HodgeL2 o hlk)
      ).toContinuousLinearEquiv.toContinuousLinearMap
  dualMap.comp ((ContinuousForm.toHodgeL2 o hlk).comp (ContinuousForm.hodgeStarCLM o hkl))

/-- Evaluation of `continuousFormHodgePairing` as an `L²` inner product. -/
@[simp]
theorem continuousFormHodgePairing_apply [NeZero m]
    (o : TauCeti.Manifold.Orientation I M (Fin m)) (hkl : k + l = m) (hlk : l + k = m)
    (ρ : ContinuousForm I M k) (w : TauCeti.HodgeL2 o hlk) :
    continuousFormHodgePairing o hkl hlk ρ w =
      ⟪ContinuousForm.toHodgeL2 o hlk
          (let _ := IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle
            (IB := I) (n := ∞) (F := E) (V := fun x : M ↦ TangentSpace I x)
           ρ.hodgeStar o hkl),
        w⟫ := by
  let _ := IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle
    (IB := I) (n := ∞) (F := E) (V := fun x : M ↦ TangentSpace I x)
  dsimp only [continuousFormHodgePairing]
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    ContinuousForm.coe_hodgeStarCLM]
  exact InnerProductSpace.toDual_apply_apply

/-- Integral representation of `continuousFormHodgePairing` against a smooth `l`-form. -/
theorem continuousFormHodgePairing_ofSmoothForm_toH [NeZero m]
    (o : TauCeti.Manifold.Orientation I M (Fin m)) (hkl : k + l = m) (hlk : l + k = m)
    (ρ : ContinuousForm I M k) (α : TauCeti.SmoothForm I M ℝ l) :
    continuousFormHodgePairing o hkl hlk ρ (TauCeti.toH o hlk α) =
      @MeasureTheory.integral M ℝ _ _ (borel M)
        (let _ := IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle
          (IB := I) (n := ∞) (F := E) (V := fun x : M ↦ TangentSpace I x)
         manifoldMeasure I M)
        (fun x ↦
          let _ := o.fact_finrank_tangentSpace x
          ExteriorCalculus.topFormCoeff (o.orientationAt x)
            (hkl.trans (o.fact_finrank_tangentSpace x).out.symm) ((ρ x).wedge (α.val x))) := by
  let _ := IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle
    (IB := I) (n := ∞) (F := E) (V := fun x : M ↦ TangentSpace I x)
  rw [continuousFormHodgePairing_apply, ContinuousForm.inner_toHodgeL2_toH]
  congr 1; funext x
  let _ := o.fact_finrank_tangentSpace x
  rw [ContinuousForm.hodgeStar_apply, ExteriorCalculus.topFormCoeff_wedge_eq_inner_formHodgeStar]

/-- Integral representation of `continuousFormHodgePairing` against a continuous `l`-form. -/
theorem continuousFormHodgePairing_toHodgeL2 [T2Space M] [NeZero m]
    (o : TauCeti.Manifold.Orientation I M (Fin m)) (hkl : k + l = m) (hlk : l + k = m)
    (ρ : ContinuousForm I M k) (η : ContinuousForm I M l) :
    continuousFormHodgePairing o hkl hlk ρ (ContinuousForm.toHodgeL2 o hlk η) =
      @MeasureTheory.integral M ℝ _ _ (borel M)
        (let _ := IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle
          (IB := I) (n := ∞) (F := E) (V := fun x : M ↦ TangentSpace I x)
         manifoldMeasure I M)
        (fun x ↦
          let _ := o.fact_finrank_tangentSpace x
          ExteriorCalculus.topFormCoeff (o.orientationAt x)
            (hkl.trans (o.fact_finrank_tangentSpace x).out.symm) ((ρ x).wedge (η x))) := by
  let _ := IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle
    (IB := I) (n := ∞) (F := E) (V := fun x : M ↦ TangentSpace I x)
  rw [continuousFormHodgePairing_apply, ContinuousForm.inner_toHodgeL2]
  congr 1; funext x
  let _ := o.fact_finrank_tangentSpace x
  rw [ContinuousForm.hodgeStar_apply, ExteriorCalculus.topFormCoeff_wedge_eq_inner_formHodgeStar]

/-- Identity `continuousFormHodgePairing o hkl hlk ρ (hodgeStarL2 o hkl hlk w) =
⟪ρ.toHodgeL2 o hkl, w⟫`. -/
theorem continuousFormHodgePairing_hodgeStarL2 [NeZero m]
    (o : TauCeti.Manifold.Orientation I M (Fin m)) (hkl : k + l = m) (hlk : l + k = m)
    (ρ : ContinuousForm I M k) (w : TauCeti.HodgeL2 o hkl) :
    continuousFormHodgePairing o hkl hlk ρ (hodgeStarL2 o hkl hlk w) =
      ⟪ContinuousForm.toHodgeL2 o hkl ρ, w⟫ := by
  let _ := IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle
    (IB := I) (n := ∞) (F := E) (V := fun x : M ↦ TangentSpace I x)
  rw [continuousFormHodgePairing_apply, ← hodgeStarL2_toHodgeL2,
    (hodgeStarL2 o hkl hlk).inner_map_map]

/-- Cauchy–Schwarz bound `|continuousFormHodgePairing o hkl hlk ρ w| ≤ ‖ρ.toHodgeL2‖ * ‖w‖`. -/
theorem abs_continuousFormHodgePairing_le [T2Space M] [NeZero m]
    (o : TauCeti.Manifold.Orientation I M (Fin m)) (hkl : k + l = m) (hlk : l + k = m)
    (ρ : ContinuousForm I M k) (w : TauCeti.HodgeL2 o hlk) :
    |continuousFormHodgePairing o hkl hlk ρ w| ≤
      ‖ContinuousForm.toHodgeL2 o hkl ρ‖ * ‖w‖ := by
  let _ := IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle
    (IB := I) (n := ∞) (F := E) (V := fun x : M ↦ TangentSpace I x)
  rw [continuousFormHodgePairing_apply, ← ContinuousForm.norm_hodgeStar_toHodgeL2 o hkl hlk ρ]
  exact abs_real_inner_le_norm _ _

/-- `C⁰`–`L²` bound `|continuousFormHodgePairing o hkl hlk ρ w| ≤ √(μ M) * ‖ρ‖ * ‖w‖`. -/
theorem abs_continuousFormHodgePairing_le_norm [T2Space M] [NeZero m]
    (o : TauCeti.Manifold.Orientation I M (Fin m)) (hkl : k + l = m) (hlk : l + k = m)
    (ρ : ContinuousForm I M k) (w : TauCeti.HodgeL2 o hlk) :
    |continuousFormHodgePairing o hkl hlk ρ w| ≤
      Real.sqrt
          (@MeasureTheory.Measure.real M (borel M)
            (let _ := IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle
              (IB := I) (n := ∞) (F := E) (V := fun x : M ↦ TangentSpace I x)
             manifoldMeasure I M)
            Set.univ) *
        ‖ρ‖ * ‖w‖ := by
  let _ := IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle
    (IB := I) (n := ∞) (F := E) (V := fun x : M ↦ TangentSpace I x)
  exact (abs_continuousFormHodgePairing_le o hkl hlk ρ w).trans
    (mul_le_mul_of_nonneg_right (ContinuousForm.norm_toHodgeL2_le o hkl ρ) (norm_nonneg w))

end HodgeStarAndPairing

end DifferentialForm

end
