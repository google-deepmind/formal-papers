module

public import Mathlib.Analysis.InnerProductSpace.Positive
public import Mathlib.Analysis.VonNeumannAlgebra.Basic
public import TauCeti.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Kaplansky
public import TauCeti.Analysis.InnerProductSpace.UltraweakTopology
public import TauCeti.Analysis.VonNeumannAlgebra.Kaplansky

import TauCeti.Analysis.LocallyConvex.WeakOperatorTopology

/-!
# Kaplansky's Density Theorem and Ultrastrong/Ultraweak Operator Closures

This module provides strong-operator `ContinuousOn` / `mem_closure` corollaries for
`cfc TauCeti.kaplanskyFun`, the set-intersection unit-ball SOT self-adjoint form of Kaplansky's
density theorem, the unbounded positive-cone SOT and WOT closures, and the unbounded ultrastrong
and ultraweak closures of any unital `⋆`-subalgebra `S : StarSubalgebra ℂ (H →L[ℂ] H)` on a
complex Hilbert space `H`.

The general-radius Kaplansky density theorems are re-exported from
`TauCeti.Analysis.VonNeumannAlgebra.Kaplansky`.

## Main declarations

- `TauCeti.continuousOn_toPointwiseConvergenceCLM_cfc_kaplanskyFun`,
  `TauCeti.toPointwiseConvergenceCLM_cfc_kaplanskyFun_mem_closure`: SOT continuity corollaries.
- `StarSubalgebra.closure_image_toPointwiseConvergenceCLM_inter_selfAdjoint_inter_closedBall`:
  SOT Kaplansky density for the self-adjoint unit ball in set-intersection form.
- `StarSubalgebra.closure_image_toPointwiseConvergenceCLM_inter_nonneg` and
  `StarSubalgebra.closure_image_ofCLM_inter_nonneg`: SOT/WOT closures of the positive cone.
- `StarSubalgebra.closure_image_ultrastrongOfCLM`, `StarSubalgebra.closure_image_ultraweakOfCLM`,
  `StarSubalgebra.double_commutant_iff_isClosed_image_ultrastrongOfCLM`,
  `StarSubalgebra.double_commutant_iff_isClosed_image_ultraweakOfCLM`,
  `VonNeumannAlgebra.isClosed_image_ultrastrongOfCLM`, and
  `VonNeumannAlgebra.isClosed_image_ultraweakOfCLM`: USOT/UWT closures and closedness.

## References

* Mikaël Pichot, Erik Séguin, *Positive definite maps on amenable groups*, arXiv:2202.00597
  (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Topology
open scoped InnerProductSpace InnerProduct

namespace TauCeti

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- On the subspace of self-adjoint operators in the strong operator topology `H →Lₚₜ[ℂ] H`, the
continuous functional calculus map `T ↦ cfc kaplanskyFun T` is continuous without any operator-norm
bound. -/
theorem continuousOn_toPointwiseConvergenceCLM_cfc_kaplanskyFun :
    ContinuousOn
      (fun T : H →Lₚₜ[ℂ] H ↦ ContinuousLinearMap.toPointwiseConvergenceCLM ℂ (RingHom.id ℂ) H H
        (cfc kaplanskyFun (T : H →L[ℂ] H)))
      (ContinuousLinearMap.toPointwiseConvergenceCLM ℂ (RingHom.id ℂ) H H ''
        (selfAdjoint (H →L[ℂ] H) : Set (H →L[ℂ] H))) := by
  rintro _ ⟨y, hy, rfl⟩
  refine tendsto_toPointwiseConvergenceCLM_cfc_kaplanskyFun ?_ hy
    (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id)
  filter_upwards [eventually_mem_nhdsWithin] with T ⟨a, ha, hTa⟩
  exact hTa ▸ ha

/-- If a self-adjoint operator `a` lies in the strong-operator closure of a subset `s` of
self-adjoint operators and `cfc kaplanskyFun` maps `s` into `t`, then `cfc kaplanskyFun a` lies in
the strong-operator closure of `t`. -/
theorem toPointwiseConvergenceCLM_cfc_kaplanskyFun_mem_closure
    {s t : Set (H →L[ℂ] H)} (hs : s ⊆ selfAdjoint (H →L[ℂ] H))
    {a : H →L[ℂ] H} (ha : IsSelfAdjoint a)
    (hmem : ContinuousLinearMap.toPointwiseConvergenceCLM ℂ (RingHom.id ℂ) H H a ∈
      closure (ContinuousLinearMap.toPointwiseConvergenceCLM ℂ (RingHom.id ℂ) H H '' s))
    (ht : ∀ x ∈ s, cfc kaplanskyFun x ∈ t) :
    ContinuousLinearMap.toPointwiseConvergenceCLM ℂ (RingHom.id ℂ) H H (cfc kaplanskyFun a) ∈
      closure (ContinuousLinearMap.toPointwiseConvergenceCLM ℂ (RingHom.id ℂ) H H '' t) :=
  ((continuousOn_toPointwiseConvergenceCLM_cfc_kaplanskyFun _ ⟨a, ha, rfl⟩).mono
    (Set.image_mono hs)).mem_closure hmem (by rintro _ ⟨x, hx, rfl⟩; exact ⟨_, ht x hx, rfl⟩)

end TauCeti

namespace StarSubalgebra

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- **Kaplansky's density theorem (self-adjoint contractions, SOT).** The strong-operator closure of
the self-adjoint unit ball of `S` equals the self-adjoint unit ball of `S''`. -/
theorem closure_image_toPointwiseConvergenceCLM_inter_selfAdjoint_inter_closedBall
    (S : StarSubalgebra ℂ (H →L[ℂ] H)) :
    closure (ContinuousLinearMap.toPointwiseConvergenceCLM ℂ (RingHom.id ℂ) H H ''
      ((S : Set (H →L[ℂ] H)) ∩ selfAdjoint (H →L[ℂ] H) ∩ Metric.closedBall 0 1)) =
      ContinuousLinearMap.toPointwiseConvergenceCLM ℂ (RingHom.id ℂ) H H ''
        ((S : Set (H →L[ℂ] H)).centralizer.centralizer ∩ selfAdjoint (H →L[ℂ] H) ∩
          Metric.closedBall 0 1) := by
  convert S.closure_selfAdjoint_closedBall_eq_selfAdjoint_closedBall_double_centralizer 1 using 3
  · ext x; simp [Set.mem_inter_iff, selfAdjoint.mem_iff, IsSelfAdjoint, and_assoc]
  · ext x; simp [Set.mem_inter_iff, selfAdjoint.mem_iff, IsSelfAdjoint, and_assoc]

/-- **Kaplansky's density theorem (positive cone, SOT).** The strong-operator closure of the
positive cone of `S` equals the positive cone of `S''`. -/
theorem closure_image_toPointwiseConvergenceCLM_inter_nonneg
    (S : StarSubalgebra ℂ (H →L[ℂ] H)) :
    closure (ContinuousLinearMap.toPointwiseConvergenceCLM ℂ (RingHom.id ℂ) H H ''
      ((S : Set (H →L[ℂ] H)) ∩ {x | 0 ≤ x})) =
      ContinuousLinearMap.toPointwiseConvergenceCLM ℂ (RingHom.id ℂ) H H ''
        ((S : Set (H →L[ℂ] H)).centralizer.centralizer ∩ {x | 0 ≤ x}) := by
  let q := ContinuousLinearMap.toPointwiseConvergenceCLM ℂ (RingHom.id ℂ) H H
  have hcl : IsClosed (ContinuousLinearMapWOT.ofCLM ''
      ((S : Set (H →L[ℂ] H)).centralizer.centralizer ∩ {x | 0 ≤ x})) := by
    rw [Set.image_inter ContinuousLinearMapWOT.ofCLM_injective]
    exact (S : Set (H →L[ℂ] H)).centralizer.isClosed_image_ofCLM_centralizer.inter
      (ContinuousLinearMapWOT.isClosed_image_ofCLM_Ici (a := (0 : H →L[ℂ] H)))
  refine Set.Subset.antisymm (closure_minimal
    (Set.image_mono (Set.inter_subset_inter_left _ Set.subset_centralizer_centralizer))
    (ContinuousLinearMapWOT.isClosed_image_toPointwiseConvergenceCLM_of_isClosed_image_ofCLM
      hcl)) ?_
  rintro _ ⟨b, ⟨hb_cc, hb_pos⟩, rfl⟩
  have hb_mem : q b ∈ closure (q ''
      ((S : Set (H →L[ℂ] H)) ∩ Set.Ici 0 ∩ Metric.closedBall 0 ‖b‖)) := by
    rw [S.closure_image_toPointwiseConvergenceCLM_inter_Ici_zero_inter_closedBall ‖b‖]
    exact ⟨b, ⟨⟨hb_cc, hb_pos⟩, by simp⟩, rfl⟩
  exact closure_mono (Set.image_mono Set.inter_subset_left) hb_mem

/-- **Kaplansky's density theorem (positive cone, WOT).** The weak-operator closure of the positive
cone of `S` equals the positive cone of `S''`. -/
theorem closure_image_ofCLM_inter_nonneg (S : StarSubalgebra ℂ (H →L[ℂ] H)) :
    closure (ContinuousLinearMapWOT.ofCLM '' ((S : Set (H →L[ℂ] H)) ∩ {x | 0 ≤ x})) =
      ContinuousLinearMapWOT.ofCLM ''
        ((S : Set (H →L[ℂ] H)).centralizer.centralizer ∩ {x | 0 ≤ x}) := by
  refine ContinuousLinearMapWOT.closure_image_ofCLM_eq_of_subset_closure_toPointwiseConvergenceCLM
    (Set.inter_subset_inter_left _ Set.subset_centralizer_centralizer) ?_
    S.closure_image_toPointwiseConvergenceCLM_inter_nonneg.ge
  rw [Set.image_inter ContinuousLinearMapWOT.ofCLM_injective]
  exact (S : Set (H →L[ℂ] H)).centralizer.isClosed_image_ofCLM_centralizer.inter
    (ContinuousLinearMapWOT.isClosed_image_ofCLM_Ici (a := (0 : H →L[ℂ] H)))

/-! #### Ultrastrong and Ultraweak Closures -/

private lemma isClosed_image_ultraweakOfCLM_centralizer (s : Set (H →L[ℂ] H)) :
    IsClosed (TauCeti.ContinuousLinearMapUltraweak.ofCLM '' s.centralizer) := by
  convert (s.isClosed_image_ofCLM_centralizer).preimage
    TauCeti.ContinuousLinearMapUltraweak.continuous_toWOT using 1
  ext ⟨x⟩; simp [ContinuousLinearMapWOT.ofCLM_injective.mem_set_image]

private lemma isClosed_image_ultrastrongOfCLM_centralizer (s : Set (H →L[ℂ] H)) :
    IsClosed (TauCeti.ContinuousLinearMapUltrastrong.ofCLM '' s.centralizer) := by
  convert (isClosed_image_ultraweakOfCLM_centralizer s).preimage
    TauCeti.ContinuousLinearMapUltraweak.continuous_ofUltrastrong using 1
  ext ⟨x⟩; simp

/-- The ultrastrong closure of a unital `⋆`-subalgebra `S` of bounded operators on `H` equals its
double commutant `S''`. -/
theorem closure_image_ultrastrongOfCLM (S : StarSubalgebra ℂ (H →L[ℂ] H)) :
    closure (TauCeti.ContinuousLinearMapUltrastrong.ofCLM '' (S : Set (H →L[ℂ] H))) =
      TauCeti.ContinuousLinearMapUltrastrong.ofCLM ''
        (S : Set (H →L[ℂ] H)).centralizer.centralizer := by
  refine Set.Subset.antisymm
    (closure_minimal (Set.image_mono Set.subset_centralizer_centralizer)
      (isClosed_image_ultrastrongOfCLM_centralizer _)) ?_
  rintro _ ⟨x, hx, rfl⟩
  have hx_mem : TauCeti.ContinuousLinearMapUltrastrong.ofCLM x ∈
      closure (TauCeti.ContinuousLinearMapUltrastrong.ofCLM ''
        ((S : Set (H →L[ℂ] H)) ∩ Metric.closedBall 0 ‖x‖)) := by
    rw [S.closure_image_ultrastrongOfCLM_inter_closedBall ‖x‖]
    exact ⟨x, ⟨hx, by simp⟩, rfl⟩
  exact closure_mono (Set.image_mono Set.inter_subset_left) hx_mem

/-- The ultraweak closure of a unital `⋆`-subalgebra `S` of bounded operators on `H` equals its
double commutant `S''`. -/
theorem closure_image_ultraweakOfCLM (S : StarSubalgebra ℂ (H →L[ℂ] H)) :
    closure (TauCeti.ContinuousLinearMapUltraweak.ofCLM '' (S : Set (H →L[ℂ] H))) =
      TauCeti.ContinuousLinearMapUltraweak.ofCLM ''
        (S : Set (H →L[ℂ] H)).centralizer.centralizer := by
  refine Set.Subset.antisymm
    (closure_minimal (Set.image_mono Set.subset_centralizer_centralizer)
      (isClosed_image_ultraweakOfCLM_centralizer _)) ?_
  rintro _ ⟨x, hx, rfl⟩
  have hx_mem : TauCeti.ContinuousLinearMapUltraweak.ofCLM x ∈
      closure (TauCeti.ContinuousLinearMapUltraweak.ofCLM ''
        ((S : Set (H →L[ℂ] H)) ∩ Metric.closedBall 0 ‖x‖)) := by
    rw [S.closure_image_ultraweakOfCLM_inter_closedBall ‖x‖]
    exact ⟨x, ⟨hx, by simp⟩, rfl⟩
  exact closure_mono (Set.image_mono Set.inter_subset_left) hx_mem

/-- A unital `⋆`-subalgebra of bounded operators on `H` equals its double commutant if and only if
it is closed in the ultrastrong operator topology. -/
theorem double_commutant_iff_isClosed_image_ultrastrongOfCLM
    (S : StarSubalgebra ℂ (H →L[ℂ] H)) :
    (S : Set (H →L[ℂ] H)).centralizer.centralizer = S ↔
      IsClosed (TauCeti.ContinuousLinearMapUltrastrong.ofCLM '' (S : Set (H →L[ℂ] H))) := by
  rw [← closure_eq_iff_isClosed, S.closure_image_ultrastrongOfCLM]
  have hinj :=
    (TauCeti.ContinuousLinearMapUltrastrong.equiv (𝕜 := ℂ) (E := H) (F := H)).symm.injective
  exact (Set.image_injective.mpr hinj).eq_iff.symm

/-- A unital `⋆`-subalgebra of bounded operators on `H` equals its double commutant if and only if
it is closed in the ultraweak operator topology. -/
theorem double_commutant_iff_isClosed_image_ultraweakOfCLM
    (S : StarSubalgebra ℂ (H →L[ℂ] H)) :
    (S : Set (H →L[ℂ] H)).centralizer.centralizer = S ↔
      IsClosed (TauCeti.ContinuousLinearMapUltraweak.ofCLM '' (S : Set (H →L[ℂ] H))) := by
  rw [← closure_eq_iff_isClosed, S.closure_image_ultraweakOfCLM]
  have hinj :=
    (TauCeti.ContinuousLinearMapUltraweak.equiv (𝕜 := ℂ) (E := H) (F := H)).symm.injective
  exact (Set.image_injective.mpr hinj).eq_iff.symm

end StarSubalgebra

namespace VonNeumannAlgebra

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Every concrete von Neumann algebra is closed in the ultrastrong operator topology. -/
theorem isClosed_image_ultrastrongOfCLM (M : VonNeumannAlgebra H) :
    IsClosed (TauCeti.ContinuousLinearMapUltrastrong.ofCLM '' (M : Set (H →L[ℂ] H))) := by
  rw [← closure_eq_iff_isClosed, ← M.coe_toStarSubalgebra,
    M.toStarSubalgebra.closure_image_ultrastrongOfCLM, coe_toStarSubalgebra,
    M.centralizer_centralizer]

/-- Every concrete von Neumann algebra is closed in the ultraweak operator topology. -/
theorem isClosed_image_ultraweakOfCLM (M : VonNeumannAlgebra H) :
    IsClosed (TauCeti.ContinuousLinearMapUltraweak.ofCLM '' (M : Set (H →L[ℂ] H))) := by
  rw [← closure_eq_iff_isClosed, ← M.coe_toStarSubalgebra,
    M.toStarSubalgebra.closure_image_ultraweakOfCLM, coe_toStarSubalgebra,
    M.centralizer_centralizer]

end VonNeumannAlgebra
