module

public import PaperLib.Dynamics.Ergodic.SmoothPesin.RiemannianSurface
public import PaperLib.Dynamics.Torus.KroneckerClosure
public import Mathlib.Topology.Covering.Basic

import PaperLib.Dynamics.Torus.Automorphism
import PaperLib.Topology.BorsukUlam.InvarianceDomain
import Mathlib.Topology.Covering.AddCircle
import Mathlib.Topology.Homotopy.Lifting
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Basic
import TauCeti.Geometry.Manifold.Topology
import TauCeti.Topology.Covering.Comp
import TauCeti.Topology.Covering.Degree
import TauCeti.Topology.Covering.Prod

/-!
# Covering Maps, Equivariant Lifts, and Degree Bounds on the Two-Torus

This module develops covering-space lifting and degree infrastructure for continuous and `C^1`
self-maps of the two-dimensional unit additive torus `UnitAddTorus (Fin 2) = (ℝ / ℤ)²`:

1. **Covering maps (`UnitAddTorus`)**:
   - `UnitAddTorus.isCoveringMap_torusMk`: the canonical quotient projection
     `torusMk : (Fin 2 → ℝ) → UnitAddTorus (Fin 2)` is a covering map.
   - `UnitAddTorus.isCoveringMap_of_contMDiff_bijective`: every `C^1` everywhere-immersive self-map
     of `UnitAddTorus (Fin 2)` is a covering map.
   - `UnitAddTorus.finite_fiber_of_isCoveringMap`, `UnitAddTorus.surjective_of_isCoveringMap`:
     every covering self-map of `UnitAddTorus (Fin 2)` is surjective with finite fibers.
2. **Integer-matrix lifts and degree lower bounds (`UnitAddTorus`)**:
   - `UnitAddTorus.exists_lift_intMatrix_of_continuous`: every continuous self-map lifts
     continuously to `Fin 2 → ℝ` equivariantly under an integer matrix
     `E : Matrix (Fin 2) (Fin 2) ℤ`.
   - `UnitAddTorus.not_bijective_of_lift_det_gt_one`,
     `UnitAddTorus.two_le_natAbs_det_of_isCoveringMap_not_bijective`,
     `UnitAddTorus.two_le_ncard_fiber_of_isCoveringMap_not_bijective`,
     `UnitAddTorus.two_le_ncard_fiber_of_lift_det_gt_one`: non-invertible covering maps correspond
     to `|det E| ≥ 2` and have at least `2` preimages in every fiber.

## Main declarations

- `UnitAddTorus.isCoveringMap_torusMk`, `UnitAddTorus.isCoveringMap_of_contMDiff_bijective`,
  `UnitAddTorus.finite_fiber_of_isCoveringMap`, `UnitAddTorus.surjective_of_isCoveringMap`.
- `UnitAddTorus.exists_lift_intMatrix_of_continuous`,
  `UnitAddTorus.not_bijective_of_lift_det_gt_one`,
  `UnitAddTorus.two_le_natAbs_det_of_isCoveringMap_not_bijective`,
  `UnitAddTorus.two_le_ncard_fiber_of_isCoveringMap_not_bijective`,
  `UnitAddTorus.two_le_ncard_fiber_of_lift_det_gt_one`.

## References

* Victor Janeiro, *Existence of robust non-uniformly hyperbolic endomorphism in homotopy
  classes*, arXiv:2301.02180 (2023) (source licensed under CC BY 4.0).
-/

public section

open PaperLib Filter Function Matrix Metric Set Topology
open scoped ContDiff Manifold Topology

namespace UnitAddTorus

private abbrev T2 := UnitAddTorus (Fin 2)

private noncomputable abbrev M2 := Manifold.unitTorusModel (Fin 2)

private abbrev R2 := Fin 2 → ℝ

private abbrev S1 := UnitAddCircle

private noncomputable abbrev mkT2 : R2 → T2 := torusMk

private noncomputable abbrev torusMfderiv (g : T2 → T2) (y : T2) := mfderiv M2 M2 g y

private lemma contractibleSpace_R2 : ContractibleSpace R2 := by
  rw [contractible_iff_id_nullhomotopic]
  refine ⟨0, ⟨⟨fun p ↦ (1 - (p.1 : ℝ)) • p.2, ?_⟩, fun x ↦ ?_, fun x ↦ ?_⟩⟩
  · exact (continuous_const.sub (continuous_subtypeVal.comp continuous_fst)).smul continuous_snd
  · simp
  · simp

private lemma exists_int_vec_not_mem_range_mulVec {E : Matrix (Fin 2) (Fin 2) ℤ}
    (hE : 1 < Int.natAbs E.det) : ∃ m : Fin 2 → ℤ, ∀ n : Fin 2 → ℤ, E *ᵥ n ≠ m := by
  by_contra! hall
  obtain ⟨n₀, hn₀⟩ := hall ![1, 0]
  obtain ⟨n₁, hn₁⟩ := hall ![0, 1]
  let N : Matrix (Fin 2) (Fin 2) ℤ := Matrix.of fun i j : Fin 2 ↦
    if j = 0 then n₀ i else n₁ i
  have hEN : E * N = 1 := by
    ext i j
    fin_cases i <;> fin_cases j
    · simpa [N, Matrix.mul_apply, mulVec, dotProduct, Fin.sum_univ_two] using congrFun hn₀ 0
    · simpa [N, Matrix.mul_apply, mulVec, dotProduct, Fin.sum_univ_two] using congrFun hn₁ 0
    · simpa [N, Matrix.mul_apply, mulVec, dotProduct, Fin.sum_univ_two] using congrFun hn₀ 1
    · simpa [N, Matrix.mul_apply, mulVec, dotProduct, Fin.sum_univ_two] using congrFun hn₁ 1
  have habs : Int.natAbs E.det * Int.natAbs N.det = 1 := by
    rw [← Int.natAbs_mul, ← det_mul, hEN, det_one]
    rfl
  have h1 := Nat.eq_one_of_mul_eq_one_right habs
  omega

/-- The quotient projection `torusMk : (Fin 2 → ℝ) → UnitAddTorus (Fin 2)` is a covering map. -/
theorem isCoveringMap_torusMk : IsCoveringMap (torusMk : (Fin 2 → ℝ) → UnitAddTorus (Fin 2)) := by
  let eR : R2 ≃ₜ ℝ × ℝ :=
    { toFun := fun x ↦ (x 0, x 1)
      invFun := fun p ↦ ![p.1, p.2]
      left_inv := fun x ↦ by ext i; fin_cases i <;> rfl
      right_inv := fun p ↦ by ext <;> rfl
      continuous_toFun := (continuous_apply 0).prodMk (continuous_apply 1)
      continuous_invFun := continuous_pi fun i ↦ by fin_cases i <;> fun_prop }
  let eT : S1 × S1 ≃ₜ T2 :=
    { toFun := fun p ↦ ![p.1, p.2]
      invFun := fun x ↦ (x 0, x 1)
      left_inv := fun p ↦ by ext <;> rfl
      right_inv := fun x ↦ by ext i; fin_cases i <;> rfl
      continuous_toFun := continuous_pi fun i ↦ by fin_cases i <;> fun_prop
      continuous_invFun := (continuous_apply 0).prodMk (continuous_apply 1) }
  have hcov : IsCoveringMap (Prod.map ((↑) : ℝ → S1) ((↑) : ℝ → S1)) :=
    (AddCircle.isCoveringMap_coe (1 : ℝ)).prodMap (AddCircle.isCoveringMap_coe (1 : ℝ))
  have hcomp : eT ∘ Prod.map ((↑) : ℝ → S1) ((↑) : ℝ → S1) ∘ eR = mkT2 := by
    ext x i
    fin_cases i <;> rfl
  change IsCoveringMap mkT2
  exact hcomp ▸ (hcov.comp_homeomorph eR).homeomorph_comp eT

/-- Every `C^1` map `f : UnitAddTorus (Fin 2) → UnitAddTorus (Fin 2)` whose derivative is
everywhere bijective is a covering map. -/
theorem isCoveringMap_of_contMDiff_bijective {f : UnitAddTorus (Fin 2) → UnitAddTorus (Fin 2)}
    (hcd : ContMDiff (Manifold.unitTorusModel (Fin 2)) (Manifold.unitTorusModel (Fin 2)) 1 f)
    (hbij : ∀ x : UnitAddTorus (Fin 2),
      Function.Bijective
        (mfderiv (Manifold.unitTorusModel (Fin 2)) (Manifold.unitTorusModel (Fin 2)) f x)) :
    IsCoveringMap f := by
  refine isLocalHomeomorph_iff_isCoveringMap.mp ?_
  have hld : IsLocalDiffeomorph M2 M2 1 f :=
    TauCeti.isLocalDiffeomorph_of_mfderiv_eq hcd le_rfl fun y ↦
      ⟨(LinearEquiv.ofBijective (torusMfderiv f y).toLinearMap (hbij y)).toContinuousLinearEquiv,
        by ext v; rfl⟩
  exact hld.isLocalHomeomorph

/-- Every fiber of a covering map `f : UnitAddTorus (Fin 2) → UnitAddTorus (Fin 2)` is finite. -/
theorem finite_fiber_of_isCoveringMap {f : UnitAddTorus (Fin 2) → UnitAddTorus (Fin 2)}
    (hf : IsCoveringMap f) (x : UnitAddTorus (Fin 2)) : (f ⁻¹' {x}).Finite := by
  have hdisc : DiscreteTopology (f ⁻¹' {x}) := (hf x).discreteTopology_fiber
  have hcomp : IsCompact (f ⁻¹' {x}) := (isClosed_singleton.preimage hf.continuous).isCompact
  exact finite_univ_iff.mp (isCompact_iff_isCompact_univ.mp hcomp).finite_of_discrete

/-- Every covering map `f : UnitAddTorus (Fin 2) → UnitAddTorus (Fin 2)` is surjective. -/
theorem surjective_of_isCoveringMap {f : UnitAddTorus (Fin 2) → UnitAddTorus (Fin 2)}
    (hf : IsCoveringMap f) : Function.Surjective f := by
  have hl : IsLocallyConstant (fun x : T2 ↦ Nat.card ↥(f ⁻¹' {x})) :=
    hf.isLocallyConstant_natCard_fiber
  have himg : IsPreconnected (univ : Set T2) := by
    have h := isPreconnected_univ.image mkT2 continuous_torusMk.continuousOn
    rwa [Set.image_univ, surjective_torusMk.range_eq] at h
  have hfin := finite_fiber_of_isCoveringMap hf (f 0)
  have hpos : 0 < Nat.card ↥(f ⁻¹' {f 0}) := by
    have : Finite ↥(f ⁻¹' {f 0}) := hfin
    have : Nonempty ↥(f ⁻¹' {f 0}) := ⟨⟨0, rfl⟩⟩
    exact Nat.card_pos
  intro x
  have hcard : Nat.card ↥(f ⁻¹' {x}) = Nat.card ↥(f ⁻¹' {f 0}) :=
    hl.apply_eq_of_isPreconnected himg (Set.mem_univ x) (Set.mem_univ (f 0))
  have : Finite ↥(f ⁻¹' {x}) := finite_fiber_of_isCoveringMap hf x
  by_contra hnot
  have hemp : IsEmpty ↥(f ⁻¹' {x}) := ⟨fun ⟨y, hy⟩ ↦ hnot ⟨y, hy⟩⟩
  have h0 : Nat.card ↥(f ⁻¹' {x}) = 0 := Nat.card_of_isEmpty
  omega

/-- Every continuous self-map `f : UnitAddTorus (Fin 2) → UnitAddTorus (Fin 2)` lifts to a
continuous map `F : (Fin 2 → ℝ) → (Fin 2 → ℝ)` equivariant under an integer matrix `E`. -/
theorem exists_lift_intMatrix_of_continuous {f : UnitAddTorus (Fin 2) → UnitAddTorus (Fin 2)}
    (hf : Continuous f) :
    ∃ (F : (Fin 2 → ℝ) → (Fin 2 → ℝ)) (E : Matrix (Fin 2) (Fin 2) ℤ),
      Continuous F ∧
      (∀ z : Fin 2 → ℝ, f (torusMk z) = torusMk (F z)) ∧
      ∀ (z : Fin 2 → ℝ) (m : Fin 2 → ℤ),
        F (z + fun i ↦ (m i : ℝ)) = F z + (E.map (Int.cast : ℤ → ℝ)) *ᵥ (fun i ↦ (m i : ℝ)) := by
  have hcov : IsCoveringMap ((↑) : ℝ → S1) := AddCircle.isCoveringMap_coe (1 : ℝ)
  have : ContractibleSpace R2 := contractibleSpace_R2
  have : SimplyConnectedSpace R2 := SimplyConnectedSpace.ofContractible R2
  have : LocallyPathConnectedSpace R2 := ModelWithCorners.locallyPathConnectedSpace 𝓘(ℝ, R2)
  have hlift_i : ∀ i : Fin 2, ∃ g : C(R2, ℝ),
      ∀ z : R2, ((g z : ℝ) : S1) = f (mkT2 z) i := fun i ↦ by
    let fi : C(R2, S1) :=
      ⟨fun z ↦ f (mkT2 z) i, (continuous_apply i).comp (hf.comp continuous_torusMk)⟩
    obtain ⟨y₀, hy₀⟩ := QuotientAddGroup.mk_surjective (fi 0)
    obtain ⟨g, ⟨_, hgl⟩, _⟩ := hcov.existsUnique_continuousMap_lifts fi 0 y₀ hy₀
    exact ⟨g, fun z ↦ congrFun hgl z⟩
  choose g hg using hlift_i
  let F : R2 → R2 := fun z i ↦ g i z
  have hF_cont : Continuous F := continuous_pi fun i ↦ (g i).continuous
  have hF_lift : ∀ z : R2, f (mkT2 z) = mkT2 (F z) := fun z ↦ by
    ext i
    exact (hg i z).symm
  have hdiff_int : ∀ (k : Fin 2 → ℤ) (z : R2) (i : Fin 2),
      ∃ m : ℤ, F (z + fun j ↦ (k j : ℝ)) i - F z i = (m : ℝ) := fun k z i ↦ by
    have hmk : mkT2 (F (z + fun j ↦ (k j : ℝ))) = mkT2 (F z) := by
      rw [← hF_lift, ← hF_lift]
      exact congrArg f (torusMk_add_intCast z k)
    obtain ⟨m, hm⟩ := torusMk_eq_iff.mp hmk
    exact ⟨-m i, by
      have hmi := congrFun hm i
      dsimp only [Pi.add_apply] at hmi
      push_cast
      linarith⟩
  have hconst : ∀ (k : Fin 2 → ℤ) (z : R2),
      F (z + fun j ↦ (k j : ℝ)) - F z = F (fun j ↦ (k j : ℝ)) - F 0 := fun k z ↦ by
    ext i
    let φ : R2 → ℤ := fun u ↦ (hdiff_int k u i).choose
    have hφ_eq : ∀ u : R2, (φ u : ℝ) = F (u + fun j ↦ (k j : ℝ)) i - F u i := fun u ↦
      (hdiff_int k u i).choose_spec.symm
    have hφ_cont : Continuous φ := by
      have hc : Continuous (fun u : R2 ↦ (φ u : ℝ)) := by
        simp only [hφ_eq]
        exact ((continuous_apply i).comp (hF_cont.comp (continuous_id.add continuous_const))).sub
          ((continuous_apply i).comp hF_cont)
      exact Real.isClosedEmbedding_intCast.isInducing.continuous_iff.mpr hc
    have hloc : IsLocallyConstant φ := (IsLocallyConstant.iff_continuous φ).mpr hφ_cont
    have h0 := hloc.apply_eq_of_isPreconnected isPreconnected_univ (Set.mem_univ z) (Set.mem_univ 0)
    have h0R := congrArg (Int.cast : ℤ → ℝ) h0
    rw [hφ_eq z, hφ_eq 0, zero_add] at h0R
    exact h0R
  choose ψ hψ using fun k : Fin 2 → ℤ ↦ torusMk_eq_iff.mp
    (by rw [← hF_lift, ← hF_lift, show mkT2 (fun j ↦ (k j : ℝ)) = mkT2 0 by simp] :
      mkT2 (F 0) = mkT2 (F (fun j ↦ (k j : ℝ))))
  have hψ_add : ∀ k₁ k₂ : Fin 2 → ℤ, ψ (k₁ + k₂) = ψ k₁ + ψ k₂ := fun k₁ k₂ ↦ by
    have h12 : (fun i ↦ ((ψ (k₁ + k₂) i : ℤ) : ℝ)) =
        fun i ↦ (((ψ k₁ + ψ k₂) i : ℤ) : ℝ) := by
      have hc := hconst k₂ (fun j ↦ (k₁ j : ℝ))
      have hsum : (fun j ↦ (k₁ j : ℝ)) + (fun j ↦ (k₂ j : ℝ)) =
          fun j ↦ ((k₁ + k₂) j : ℝ) := by
        ext j
        simp
      rw [hsum] at hc
      have e1 := hψ (k₁ + k₂)
      have e2 := hψ k₁
      have e3 := hψ k₂
      ext i
      simp only [Pi.add_apply, Int.cast_add]
      have hci := congrFun hc i
      have e1i := congrFun e1 i
      have e2i := congrFun e2 i
      have e3i := congrFun e3 i
      dsimp at hci e1i e2i e3i
      linarith
    ext i
    exact_mod_cast congrFun h12 i
  let E : Matrix (Fin 2) (Fin 2) ℤ := Matrix.of fun i j ↦ ψ (Pi.single j 1) i
  have hE_mul : ∀ k : Fin 2 → ℤ, E *ᵥ k = ψ k := fun k ↦ by
    have hψ_zero : ψ 0 = 0 := by
      have h := hψ 0
      simp only [Pi.zero_apply, Int.cast_zero,
        show (fun _ : Fin 2 ↦ (0 : ℝ)) = 0 from rfl] at h
      ext i
      exact_mod_cast (by have hi := congrFun h i; dsimp at hi; linarith : ((ψ 0 i : ℤ) : ℝ) = 0)
    have hlin : ∀ (n : ℤ) (v : Fin 2 → ℤ), ψ (n • v) = n • ψ v := fun n v ↦ by
      let hom : (Fin 2 → ℤ) →+ (Fin 2 → ℤ) :=
        { toFun := ψ, map_zero' := hψ_zero, map_add' := hψ_add }
      exact map_zsmul hom n v
    have hk : k = k 0 • Pi.single 0 1 + k 1 • Pi.single 1 1 := by
      ext i
      fin_cases i <;> simp
    rw [hk, hψ_add, hlin, hlin]
    ext i
    fin_cases i <;> simp [E, mulVec, dotProduct, Fin.sum_univ_two, mul_comm]
  refine ⟨F, E, hF_cont, hF_lift, fun z m ↦ ?_⟩
  have hF_m : F (z + fun j ↦ (m j : ℝ)) = F z + (F (fun j ↦ (m j : ℝ)) - F 0) := by
    have hc := congrArg (· + F z) (hconst m z)
    simpa [sub_add_cancel, add_comm] using hc
  rw [hF_m, hψ m, add_sub_cancel_left, ← hE_mul m]
  ext i
  fin_cases i <;> simp [mulVec, dotProduct, Fin.sum_univ_two]

/-- If `f : UnitAddTorus (Fin 2) → UnitAddTorus (Fin 2)` admits a continuous lift equivariant under
an integer matrix `E` with `1 < Int.natAbs E.det`, then `f` is not bijective. -/
theorem not_bijective_of_lift_det_gt_one {E : Matrix (Fin 2) (Fin 2) ℤ}
    (hE : 1 < Int.natAbs E.det) {f : UnitAddTorus (Fin 2) → UnitAddTorus (Fin 2)}
    {F : (Fin 2 → ℝ) → (Fin 2 → ℝ)} (hF_cont : Continuous F)
    (hF_lift : ∀ z : Fin 2 → ℝ, f (torusMk z) = torusMk (F z))
    (hF_eq : ∀ (z : Fin 2 → ℝ) (m : Fin 2 → ℤ),
      F (z + fun i ↦ (m i : ℝ)) = F z + (E.map (Int.cast : ℤ → ℝ)) *ᵥ (fun i ↦ (m i : ℝ))) :
    ¬ Function.Bijective f := by
  intro hf_bij
  let Eℝ : Matrix (Fin 2) (Fin 2) ℝ := E.map (Int.castRingHom ℝ)
  have hdet_unit : IsUnit Eℝ.det := isUnit_iff_ne_zero.mpr (by
    have hE_eq : Eℝ.det = (E.det : ℝ) := by simp [Eℝ, det_fin_two]
    exact hE_eq ▸ Int.cast_ne_zero.mpr fun h0 ↦ by simp [h0] at hE)
  have hF_inj : Injective F := fun z₁ z₂ hFz ↦ by
    obtain ⟨m, hm⟩ := torusMk_eq_iff.mp
      (hf_bij.1 ((hF_lift z₁).trans ((congrArg mkT2 hFz).trans (hF_lift z₂).symm)))
    have h1 : F z₁ = F z₁ + Eℝ *ᵥ (fun i ↦ (m i : ℝ)) := by
      conv_lhs => rw [hFz, hm]
      exact hF_eq z₁ m
    have hEm0 : Eℝ *ᵥ (fun i ↦ (m i : ℝ)) = 0 := by simpa using (congrArg (· - F z₁) h1).symm
    have hm0 : (fun i ↦ (m i : ℝ)) = 0 := by
      rw [← one_mulVec (fun i ↦ (m i : ℝ)), ← nonsing_inv_mul Eℝ hdet_unit,
        ← mulVec_mulVec, hEm0, mulVec_zero]
    rw [hm, hm0, add_zero]
  let P : R2 → R2 := fun z ↦ F z - Eℝ *ᵥ z
  have hP_cont : Continuous P := hF_cont.sub (toLin' Eℝ).continuous_of_finiteDimensional
  have hP_per : ∀ (z : R2) (m : Fin 2 → ℤ), P (z + fun i ↦ (m i : ℝ)) = P z := fun z m ↦ by
    change F (z + fun i ↦ (m i : ℝ)) - Eℝ *ᵥ (z + fun i ↦ (m i : ℝ)) = F z - Eℝ *ᵥ z
    rw [hF_eq z m, mulVec_add]
    change F z + Eℝ *ᵥ _ - (Eℝ *ᵥ z + Eℝ *ᵥ _) = _
    abel
  obtain ⟨C₀, hC₀⟩ := (isCompact_closedBall (0 : R2) 1).bddAbove_image hP_cont.norm.continuousOn
  let C := max C₀ 0
  have hP_all : ∀ z : R2, ‖P z‖ ≤ C := fun z ↦ by
    let u : R2 := z - fun i ↦ (⌊z i⌋ : ℝ)
    have hu_mem : u ∈ closedBall (0 : R2) 1 := by
      rw [mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one]
      intro i
      rw [Real.norm_eq_abs, abs_le]
      change -1 ≤ Int.fract (z i) ∧ Int.fract (z i) ≤ 1
      exact ⟨by linarith [Int.fract_nonneg (z i)], (Int.fract_lt_one (z i)).le⟩
    rw [show z = u + fun i ↦ (⌊z i⌋ : ℝ) by simp [u], hP_per u (fun i ↦ ⌊z i⌋)]
    exact (hC₀ (mem_image_of_mem _ hu_mem)).trans (le_max_left _ _)
  let L_inv : R2 →L[ℝ] R2 := LinearMap.toContinuousLinearMap (toLin' Eℝ⁻¹)
  have hF_coercive : ∀ z : R2, ‖z‖ ≤ ‖L_inv‖ * (‖F z‖ + C) := fun z ↦ by
    have hlin : z = L_inv (F z - P z) := by
      change z = Eℝ⁻¹ *ᵥ (F z - (F z - Eℝ *ᵥ z))
      rw [sub_sub_cancel, mulVec_mulVec, nonsing_inv_mul Eℝ hdet_unit, one_mulVec]
    calc ‖z‖ = ‖L_inv (F z - P z)‖ := congrArg norm hlin
      _ ≤ ‖L_inv‖ * ‖F z - P z‖ := L_inv.le_opNorm _
      _ ≤ ‖L_inv‖ * (‖F z‖ + C) := by
        gcongr
        exact (norm_sub_le _ _).trans (add_le_add_right (hP_all z) _)
  have hF_closed : IsClosed (range F) := by
    refine isSeqClosed_iff_isClosed.mp fun seq y hseq hy ↦ ?_
    choose z hz using hseq
    obtain ⟨N, hN⟩ := tendsto_atTop_nhds.mp hy (ball y 1) (mem_ball_self zero_lt_one) isOpen_ball
    let B : ℝ := ‖y‖ + 1 + ∑ k ∈ Finset.range (N + 1), ‖F (z k)‖
    have hB : ∀ k : ℕ, ‖F (z k)‖ ≤ B := fun k ↦ by
      have h0 : 0 ≤ ‖y‖ + 1 := by positivity
      have hs0 : 0 ≤ ∑ j ∈ Finset.range (N + 1), ‖F (z j)‖ :=
        Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
      by_cases hk : k ≤ N
      · have := Finset.single_le_sum (f := fun j ↦ ‖F (z j)‖) (fun _ _ ↦ norm_nonneg _)
          (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))
        linarith
      · have hlt := hN k (by omega)
        rw [mem_ball, dist_eq_norm, ← hz k] at hlt
        have := norm_sub_norm_le (F (z k)) y
        linarith
    obtain ⟨z₀, _, φ, hφ_mono, hφ_lim⟩ :=
      (isCompact_closedBall (0 : R2) (‖L_inv‖ * (B + C))).tendsto_subseq fun k ↦ by
        rw [mem_closedBall, dist_zero_right]
        exact (hF_coercive (z k)).trans (by gcongr; exact hB k)
    exact ⟨z₀, tendsto_nhds_unique ((hF_cont.tendsto z₀).comp hφ_lim)
      (by
        rw [show F ∘ z ∘ φ = seq ∘ φ from funext fun k ↦ hz (φ k)]
        exact hy.comp hφ_mono.tendsto_atTop)⟩
  have huniv : range F = univ := IsClopen.eq_univ
    ⟨hF_closed, (isOpenMap_of_continuous_injective_pi hF_cont hF_inj).isOpen_range⟩ ⟨F 0, 0, rfl⟩
  obtain ⟨m, hm⟩ := exists_int_vec_not_mem_range_mulVec hE
  obtain ⟨z, hz⟩ : ∃ z, F z = F 0 + fun i ↦ (m i : ℝ) := by
    rw [← mem_range, huniv]
    trivial
  have hfz0 : f (mkT2 z) = f (mkT2 0) := by
    rw [hF_lift z, hF_lift 0, hz]
    exact torusMk_add_intCast (F 0) m
  obtain ⟨n, hn⟩ := torusMk_eq_zero_iff.mp (hf_bij.1 hfz0)
  have hFn : F z = F 0 + Eℝ *ᵥ (fun i ↦ (n i : ℝ)) := by
    have hstep := hF_eq 0 n
    rw [zero_add] at hstep
    rw [hn, hstep]
    rfl
  have hvec : Eℝ *ᵥ (fun i ↦ (n i : ℝ)) = fun i ↦ (m i : ℝ) := by
    simpa using (congrArg (· - F 0) (hz.symm.trans hFn)).symm
  refine hm n (funext fun i ↦ ?_)
  have hi := congrFun hvec i
  simp only [Eℝ, mulVec, dotProduct, Fin.sum_univ_two, map_apply, Int.coe_castRingHom] at hi ⊢
  exact_mod_cast hi

/-- For any non-bijective covering map `f : UnitAddTorus (Fin 2) → UnitAddTorus (Fin 2)` with an
equivariant continuous lift `F` of integer matrix `E`, one has `2 ≤ Int.natAbs E.det`. -/
theorem two_le_natAbs_det_of_isCoveringMap_not_bijective
    {f : UnitAddTorus (Fin 2) → UnitAddTorus (Fin 2)} (hf_cov : IsCoveringMap f)
    (hf_nbij : ¬ Function.Bijective f) {F : (Fin 2 → ℝ) → (Fin 2 → ℝ)}
    {E : Matrix (Fin 2) (Fin 2) ℤ} (hF_cont : Continuous F)
    (hF_lift : ∀ z : Fin 2 → ℝ, f (torusMk z) = torusMk (F z))
    (hF_eq : ∀ (z : Fin 2 → ℝ) (m : Fin 2 → ℤ),
      F (z + fun i ↦ (m i : ℝ)) = F z + (E.map (Int.cast : ℤ → ℝ)) *ᵥ (fun i ↦ (m i : ℝ))) :
    2 ≤ Int.natAbs E.det := by
  have : ContractibleSpace R2 := contractibleSpace_R2
  have : SimplyConnectedSpace R2 := SimplyConnectedSpace.ofContractible R2
  have : LocallyPathConnectedSpace R2 := ModelWithCorners.locallyPathConnectedSpace 𝓘(ℝ, R2)
  have hf_surj := surjective_of_isCoveringMap hf_cov
  let p : R2 → T2 := f ∘ mkT2
  have hp_cov : IsCoveringMap p :=
    hf_cov.comp isCoveringMap_torusMk (finite_fiber_of_isCoveringMap hf_cov)
  obtain ⟨y₀, hy₀⟩ := hf_surj 0
  obtain ⟨e₀, he₀⟩ := surjective_torusMk y₀
  have hp_e₀ : p e₀ = mkT2 0 := by
    change f (torusMk e₀) = torusMk 0
    rw [he₀, hy₀, torusMk_zero]
  obtain ⟨G, ⟨_, hG_lifts⟩, _⟩ :=
    hp_cov.existsUnique_continuousMap_lifts ⟨mkT2, continuous_torusMk⟩ 0 e₀ hp_e₀
  have hFG_diff : ∀ z : R2, ∃ k : Fin 2 → ℤ, F (G z) - z = fun i ↦ (k i : ℝ) := fun z ↦ by
    have hmk : mkT2 z = mkT2 (F (G z)) := by
      have h1 := congrFun hG_lifts z
      simpa [p, hF_lift] using h1.symm
    obtain ⟨k, hk⟩ := torusMk_eq_iff.mp hmk
    exact ⟨k, sub_eq_iff_eq_add'.mpr hk⟩
  have hFG_const : ∃ k₀ : Fin 2 → ℤ, ∀ z : R2, F (G z) = z + fun i ↦ (k₀ i : ℝ) := by
    choose k hk using hFG_diff
    have hconst_i : ∀ (i : Fin 2) (z : R2), k z i = k 0 i := fun i z ↦ by
      let φ : R2 → ℤ := fun u ↦ k u i
      have hφ_eq : ∀ u : R2, (φ u : ℝ) = F (G u) i - u i := fun u ↦
        (congrFun (hk u) i).symm
      have hc : Continuous (fun u : R2 ↦ (φ u : ℝ)) := by
        simp only [hφ_eq]
        exact ((continuous_apply i).comp (hF_cont.comp G.continuous)).sub (continuous_apply i)
      have hloc : IsLocallyConstant φ :=
        (IsLocallyConstant.iff_continuous φ).mpr
          (Real.isClosedEmbedding_intCast.isInducing.continuous_iff.mpr hc)
      exact hloc.apply_eq_of_isPreconnected isPreconnected_univ (Set.mem_univ z) (Set.mem_univ 0)
    exact ⟨k 0, fun z ↦ by
      have hz := eq_add_of_sub_eq (hk z)
      ext i
      rw [congrFun hz i]
      simp [hconst_i i z, add_comm]⟩
  obtain ⟨k₀, hk₀⟩ := hFG_const
  let Eℝ : Matrix (Fin 2) (Fin 2) ℝ := E.map (Int.castRingHom ℝ)
  let P : R2 → R2 := fun z ↦ F z - Eℝ *ᵥ z
  have hP_cont : Continuous P := hF_cont.sub (toLin' Eℝ).continuous_of_finiteDimensional
  have hP_per : ∀ (z : R2) (m : Fin 2 → ℤ), P (z + fun i ↦ (m i : ℝ)) = P z := fun z m ↦ by
    ext i
    dsimp only [P, Pi.sub_apply]
    have hm := congrFun (hF_eq z m) i
    dsimp only [Pi.add_apply] at hm
    have hE_add : (Eℝ *ᵥ (z + fun j ↦ (m j : ℝ))) i =
        (Eℝ *ᵥ z) i + ((E.map (Int.cast : ℤ → ℝ)) *ᵥ (fun j ↦ (m j : ℝ))) i := by
      change (Eℝ *ᵥ (z + fun j ↦ (m j : ℝ))) i = (Eℝ *ᵥ z) i + (Eℝ *ᵥ (fun j ↦ (m j : ℝ))) i
      rw [mulVec_add]
      rfl
    linarith
  obtain ⟨C₀, hC₀⟩ := (isCompact_closedBall (0 : R2) 1).bddAbove_image hP_cont.norm.continuousOn
  let C := max C₀ 0
  have hP_bdd : ∀ z : R2, ‖P z‖ ≤ C := fun z ↦ by
    let u : R2 := z - fun i ↦ (⌊z i⌋ : ℝ)
    have hu : u ∈ closedBall (0 : R2) 1 := by
      rw [mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one]
      intro i
      rw [Real.norm_eq_abs, abs_le]
      change -1 ≤ Int.fract (z i) ∧ Int.fract (z i) ≤ 1
      exact ⟨by linarith [Int.fract_nonneg (z i)], (Int.fract_lt_one (z i)).le⟩
    rw [show z = u + fun i ↦ (⌊z i⌋ : ℝ) by simp [u], hP_per u (fun i ↦ ⌊z i⌋)]
    exact (hC₀ (mem_image_of_mem _ hu)).trans (le_max_left _ _)
  have hE_ne0 : E.det ≠ 0 := by
    intro hdet0
    have hdet0_eq : E 0 0 * E 1 1 - E 0 1 * E 1 0 = 0 := by simpa [det_fin_two] using hdet0
    have hlin_bdd : ∀ (a b : ℤ),
        (∀ u : R2, (a : ℝ) * (Eℝ *ᵥ u) 0 + (b : ℝ) * (Eℝ *ᵥ u) 1 = 0) →
        ∀ z : R2, |(a : ℝ) * (z 0 + (k₀ 0 : ℝ)) + (b : ℝ) * (z 1 + (k₀ 1 : ℝ))| ≤
          (|(a : ℝ)| + |(b : ℝ)|) * C := fun a b hab z ↦ by
      have hFG_eq : F (G z) = Eℝ *ᵥ (G z) + P (G z) := by dsimp [P]; abel
      have h0 := congrFun (hFG_eq.symm.trans (hk₀ z)) 0
      have h1 := congrFun (hFG_eq.symm.trans (hk₀ z)) 1
      dsimp only [Pi.add_apply] at h0 h1
      have hcomb : (a : ℝ) * (z 0 + (k₀ 0 : ℝ)) + (b : ℝ) * (z 1 + (k₀ 1 : ℝ)) =
          (a : ℝ) * P (G z) 0 + (b : ℝ) * P (G z) 1 := by
        have habG := hab (G z)
        linear_combination (a : ℝ) * h0.symm + (b : ℝ) * h1.symm + habG
      rw [hcomb]
      have hP0_pi : |P (G z) 0| ≤ ‖P (G z)‖ := by
        simpa [Real.norm_eq_abs] using norm_le_pi_norm (P (G z)) 0
      have hP1_pi : |P (G z) 1| ≤ ‖P (G z)‖ := by
        simpa [Real.norm_eq_abs] using norm_le_pi_norm (P (G z)) 1
      have hP0 : |P (G z) 0| ≤ C := hP0_pi.trans (hP_bdd (G z))
      have hP1 : |P (G z) 1| ≤ C := hP1_pi.trans (hP_bdd (G z))
      calc |(a : ℝ) * P (G z) 0 + (b : ℝ) * P (G z) 1|
          ≤ |(a : ℝ) * P (G z) 0| + |(b : ℝ) * P (G z) 1| := abs_add_le _ _
        _ = |(a : ℝ)| * |P (G z) 0| + |(b : ℝ)| * |P (G z) 1| := by rw [abs_mul, abs_mul]
        _ ≤ |(a : ℝ)| * C + |(b : ℝ)| * C := by gcongr
        _ = (|(a : ℝ)| + |(b : ℝ)|) * C := by ring
    have hcontra : ∀ (a b : ℤ), (a ≠ 0 ∨ b ≠ 0) →
        (∀ u : R2, (a : ℝ) * (Eℝ *ᵥ u) 0 + (b : ℝ) * (Eℝ *ᵥ u) 1 = 0) → False := by
      intro a b hne hab
      let R : ℝ := ((|(a : ℝ)| + |(b : ℝ)|) * C + |(a : ℝ) * (k₀ 0 : ℝ) +
        (b : ℝ) * (k₀ 1 : ℝ)| + 1) / ((a : ℝ) ^ 2 + (b : ℝ) ^ 2)
      have hsq_pos : 0 < (a : ℝ) ^ 2 + (b : ℝ) ^ 2 := by
        rcases hne with ha | hb <;> positivity
      have hbnd := hlin_bdd a b hab ![R * (a : ℝ), R * (b : ℝ)]
      have hval : (a : ℝ) * (R * (a : ℝ) + (k₀ 0 : ℝ)) + (b : ℝ) * (R * (b : ℝ) + (k₀ 1 : ℝ)) =
          (|(a : ℝ)| + |(b : ℝ)|) * C + |(a : ℝ) * (k₀ 0 : ℝ) + (b : ℝ) * (k₀ 1 : ℝ)| + 1 +
            ((a : ℝ) * (k₀ 0 : ℝ) + (b : ℝ) * (k₀ 1 : ℝ)) := by
        dsimp [R]
        field_simp [hsq_pos.ne']
        ring
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hbnd
      rw [hval] at hbnd
      linarith [le_abs_self ((|(a : ℝ)| + |(b : ℝ)|) * C +
        |(a : ℝ) * (k₀ 0 : ℝ) + (b : ℝ) * (k₀ 1 : ℝ)| + 1 +
        ((a : ℝ) * (k₀ 0 : ℝ) + (b : ℝ) * (k₀ 1 : ℝ))),
        neg_abs_le ((a : ℝ) * (k₀ 0 : ℝ) + (b : ℝ) * (k₀ 1 : ℝ))]
    by_cases hrow0 : E 0 0 = 0 ∧ E 0 1 = 0
    · exact hcontra 1 0 (Or.inl one_ne_zero) fun u ↦ by
        simp [Eℝ, mulVec, dotProduct, Fin.sum_univ_two, hrow0.1, hrow0.2]
    · by_cases hcol0 : E 1 0 ≠ 0 ∨ E 0 0 ≠ 0
      · refine hcontra (E 1 0) (-E 0 0) ?_ fun u ↦ ?_
        · rcases hcol0 with h | h
          · exact Or.inl h
          · exact Or.inr (neg_ne_zero.mpr h)
        · simp only [Eℝ, mulVec, dotProduct, Fin.sum_univ_two, map_apply, Int.coe_castRingHom,
            Int.cast_neg]
          have hdet_r : (E 0 0 : ℝ) * (E 1 1 : ℝ) - (E 0 1 : ℝ) * (E 1 0 : ℝ) = 0 := by
            exact_mod_cast hdet0_eq
          linear_combination -u 1 * hdet_r
      · push Not at hcol0
        have hcol1 : E 1 1 ≠ 0 ∨ E 0 1 ≠ 0 := by
          by_contra hnot
          push Not at hnot
          exact hrow0 ⟨hcol0.2, hnot.2⟩
        refine hcontra (E 1 1) (-E 0 1) ?_ fun u ↦ ?_
        · rcases hcol1 with h | h
          · exact Or.inl h
          · exact Or.inr (neg_ne_zero.mpr h)
        · simp only [Eℝ, mulVec, dotProduct, Fin.sum_univ_two, map_apply, Int.coe_castRingHom,
            Int.cast_neg]
          have hdet_r : (E 0 0 : ℝ) * (E 1 1 : ℝ) - (E 0 1 : ℝ) * (E 1 0 : ℝ) = 0 := by
            exact_mod_cast hdet0_eq
          linear_combination u 0 * hdet_r
  have hE_ne1 : Int.natAbs E.det ≠ 1 := by
    intro h1
    have hdet_sq : E.det * E.det = 1 := by
      rcases Int.natAbs_eq_iff.mp h1 with h | h <;> simp [h]
    let Einv : Matrix (Fin 2) (Fin 2) ℤ := E.det • E.adjugate
    have hEEinv : E * Einv = 1 := by
      dsimp [Einv]
      rw [Matrix.mul_smul, Matrix.mul_adjugate, smul_smul, hdet_sq, one_smul]
    let m₀ : Fin 2 → ℤ := Einv *ᵥ (-k₀)
    let G' : C(R2, R2) :=
      ⟨fun z ↦ G z + fun i ↦ (m₀ i : ℝ), G.continuous.add continuous_const⟩
    have hpG' : p ∘ G' = mkT2 := by
      funext z
      exact (congrArg f (torusMk_add_intCast (G z) m₀)).trans (congrFun hG_lifts z)
    let τ : C(R2, R2) := G'.comp ⟨F, hF_cont⟩
    have hpτ : p ∘ τ = p := by
      funext z
      change p (G' (F z)) = p z
      have hpG'_F : p (G' (F z)) = mkT2 (F z) := congrFun hpG' (F z)
      rw [hpG'_F]
      exact (hF_lift z).symm
    obtain ⟨σ, ⟨hσ0, hσp⟩, _⟩ :=
      hp_cov.existsUnique_continuousMap_lifts ⟨p, hp_cov.continuous⟩ (τ 0) 0
        (congrFun hpτ 0).symm
    have hστ_eq : σ.comp τ = ContinuousMap.id R2 :=
      (hp_cov.existsUnique_continuousMap_lifts ⟨p, hp_cov.continuous⟩ 0 0 rfl).unique
        ⟨by simp [hσ0], by
          rw [ContinuousMap.coe_comp, ← Function.comp_assoc, hσp]
          exact hpτ⟩
        ⟨rfl, rfl⟩
    have hF_inj : Injective F := fun z₁ z₂ hFz ↦ by
      have hτ_eq : τ z₁ = τ z₂ := congrArg (fun w ↦ G' w) hFz
      have h1 := congrFun (congrArg DFunLike.coe hστ_eq) z₁
      have h2 := congrFun (congrArg DFunLike.coe hστ_eq) z₂
      dsimp at h1 h2
      rw [← h1, ← h2, hτ_eq]
    have hf_inj : Injective f := fun y₁ y₂ hy ↦ by
      obtain ⟨z₁, rfl⟩ := surjective_torusMk y₁
      obtain ⟨z₂, rfl⟩ := surjective_torusMk y₂
      have hmk : mkT2 (F z₁) = mkT2 (F z₂) := (hF_lift z₁).symm.trans (hy.trans (hF_lift z₂))
      obtain ⟨n, hn⟩ := torusMk_eq_iff.mp hmk
      let m : Fin 2 → ℤ := Einv *ᵥ n
      have hEm : (E.map (Int.cast : ℤ → ℝ)) *ᵥ (fun i ↦ (m i : ℝ)) = fun i ↦ (n i : ℝ) := by
        have hm_int : E *ᵥ m = n := by
          dsimp [m]
          rw [mulVec_mulVec, hEEinv, one_mulVec]
        ext i
        have hi := congrFun hm_int i
        simp only [mulVec, dotProduct, Fin.sum_univ_two, map_apply] at hi ⊢
        exact_mod_cast hi
      have hF_eq_z2 : F (z₁ + fun i ↦ (m i : ℝ)) = F z₂ := by
        rw [hF_eq z₁ m, hEm, ← hn]
      rw [← hF_inj hF_eq_z2, torusMk_add_intCast]
    exact hf_nbij ⟨hf_inj, hf_surj⟩
  have hpos : 0 < Int.natAbs E.det := Int.natAbs_pos.mpr hE_ne0
  omega

/-- Every fiber of a non-bijective covering map `f : UnitAddTorus (Fin 2) → UnitAddTorus (Fin 2)`
contains at least `2` points. -/
theorem two_le_ncard_fiber_of_isCoveringMap_not_bijective
    {f : UnitAddTorus (Fin 2) → UnitAddTorus (Fin 2)} (hf_cov : IsCoveringMap f)
    (hf_nbij : ¬ Function.Bijective f) (x : UnitAddTorus (Fin 2)) :
    2 ≤ (f ⁻¹' {x}).ncard := by
  have hf_surj := surjective_of_isCoveringMap hf_cov
  have hfin_x := finite_fiber_of_isCoveringMap hf_cov x
  have hne_x : (f ⁻¹' {x}).Nonempty := by
    obtain ⟨y, hy⟩ := hf_surj x
    exact ⟨y, hy⟩
  have hcard_pos : 0 < (f ⁻¹' {x}).ncard := (Set.ncard_pos hfin_x).mpr hne_x
  by_contra hlt
  have hcard1 : (f ⁻¹' {x}).ncard = 1 := by omega
  have hl : IsLocallyConstant (fun y : T2 ↦ Nat.card ↥(f ⁻¹' {y})) :=
    hf_cov.isLocallyConstant_natCard_fiber
  have himg : IsPreconnected (univ : Set T2) := by
    have h := isPreconnected_univ.image mkT2 continuous_torusMk.continuousOn
    rwa [Set.image_univ, surjective_torusMk.range_eq] at h
  have hf_inj : Function.Injective f := fun y₁ y₂ hy ↦ by
    have hcard_y : Nat.card ↥(f ⁻¹' {f y₁}) = Nat.card ↥(f ⁻¹' {x}) :=
      hl.apply_eq_of_isPreconnected himg (Set.mem_univ (f y₁)) (Set.mem_univ x)
    have hnc : (f ⁻¹' {f y₁}).ncard = 1 := by
      rw [← Nat.card_coe_set_eq, hcard_y, Nat.card_coe_set_eq]
      exact hcard1
    obtain ⟨z, hz⟩ := Set.ncard_eq_one.mp hnc
    have hy₁z : y₁ = z := by
      rw [← Set.mem_singleton_iff, ← hz]
      exact rfl
    have hy₂z : y₂ = z := by
      rw [← Set.mem_singleton_iff, ← hz]
      exact hy.symm
    exact hy₁z.trans hy₂z.symm
  exact hf_nbij ⟨hf_inj, hf_surj⟩

/-- Every fiber of a covering map `f : UnitAddTorus (Fin 2) → UnitAddTorus (Fin 2)` admitting an
equivariant continuous lift of integer matrix `E` with `1 < Int.natAbs E.det` contains at least `2`
points. -/
theorem two_le_ncard_fiber_of_lift_det_gt_one
    {f : UnitAddTorus (Fin 2) → UnitAddTorus (Fin 2)} (hf_cov : IsCoveringMap f)
    {F : (Fin 2 → ℝ) → (Fin 2 → ℝ)} {E : Matrix (Fin 2) (Fin 2) ℤ}
    (hE : 1 < Int.natAbs E.det) (hF_cont : Continuous F)
    (hF_lift : ∀ z : Fin 2 → ℝ, f (torusMk z) = torusMk (F z))
    (hF_eq : ∀ (z : Fin 2 → ℝ) (m : Fin 2 → ℤ),
      F (z + fun i ↦ (m i : ℝ)) = F z + (E.map (Int.cast : ℤ → ℝ)) *ᵥ (fun i ↦ (m i : ℝ)))
    (x : UnitAddTorus (Fin 2)) :
    2 ≤ (f ⁻¹' {x}).ncard :=
  two_le_ncard_fiber_of_isCoveringMap_not_bijective hf_cov
    (not_bijective_of_lift_det_gt_one hE hF_cont hF_lift hF_eq) x

end UnitAddTorus
