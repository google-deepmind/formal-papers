module

public import PaperLib.Analysis.Spectral.LebesgueDecomposition.Basic

import Mathlib.MeasureTheory.Measure.Decomposition.Lebesgue
import TauCeti.Analysis.InnerProductSpace.ProjValMeasure.Null

/-!
# Two-Way and Three-Way Spectral Lebesgue Decompositions and Local Purity

Building on the spectral subspaces and projections from
`PaperLib.Analysis.Spectral.LebesgueDecomposition.Basic`, this module establishes the two-way
continuous/pure-point orthogonal decomposition, the three-way orthogonal Hilbert-space Lebesgue
decomposition `H = ℋ_ac(P) ⊕ ℋ_sc(P) ⊕ ℋ_pp(P)`, invariance of each spectral subspace under
spectral projections, commutation of `acProjection`, `scProjection`, and `ppProjection` with all
bounded Borel spectral integrals, the unique three-way scalar measure decomposition of `P.diag ψ`,
and subspace/projection/cyclic-set characterizations of local spectral purity on measurable sets.

## Main declarations

- Two-way decomposition (`TauCeti.ProjValMeasure`): `countable_positiveSingletons_diag`,
  `purePointSubspace_eq_topologicalClosure_iSup_range`,
  `purePointSubspace_eq_continuousSubspace_orthogonal`,
  `continuousSubspace_eq_purePointSubspace_orthogonal`,
  `isCompl_continuousSubspace_purePointSubspace`, `continuousSubspace_sup_purePointSubspace`,
  `starProjection_continuousSubspace_add_ppProjection`.
- Three-way orthogonal decomposition, invariance, and commutation (`TauCeti.ProjValMeasure`):
  `absolutelyContinuousSubspace_le_continuousSubspace`, `orthogonal_absolutelyContinuousSubspace`,
  `orthogonal_singularSubspace`, `singularContinuousSubspace_eq_inf_orthogonal`,
  `isOrtho_absolutelyContinuousSubspace_singularContinuousSubspace`,
  `isOrtho_absolutelyContinuousSubspace_purePointSubspace`,
  `isOrtho_singularContinuousSubspace_purePointSubspace`, `sup_spectralSubspaces_eq_top`,
  `acProjection_add_scProjection`, `acProjection_add_scProjection_add_ppProjection`,
  `image_proj_absolutelyContinuousSubspace_subset`, `commute_acProjection_proj`,
  `commute_scProjection_proj`, `commute_ppProjection_proj`, `commute_acProjection_integral`,
  `commute_scProjection_integral`, `commute_ppProjection_integral`.
- Scalar measure decomposition and uniqueness (`TauCeti.ProjValMeasure`):
  `diag_acProjection_absolutelyContinuous`, `positiveSingletons_diag_scProjection`,
  `mutuallySingular_diag_scProjection`, `diag_ppProjection_compl_positiveSingletons`,
  `diag_eq_add_diag_projections`, `eq_diag_projections_of_measure_decomp`.
- Local purity and cyclic criteria (`TauCeti.ProjValMeasure`):
  `isPurelyAbsolutelyContinuousOn_iff_range_le`,
  `isPurelyAbsolutelyContinuousOn_iff_proj_mul_eq_zero`, `isPurelyAtomicOn_iff_range_le`,
  `isPurelyAtomicOn_iff_proj_mul_eq_zero`, `isPurelyAbsolutelyContinuousOn_iff_forall_mem`,
  `isPurelyAtomicOn_iff_forall_mem`.

## References

* Michael Landrigan, Matthew Powell, *Fine dimensional properties of spectral measures*,
  arXiv:2107.10883 (2021) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open MeasureTheory Filter Set Topology
open scoped InnerProductSpace ENNReal

/-! ### Measure-theoretic and orthogonal-projection helpers -/

private lemma measure_eq_zero_of_countable_of_forall_singleton {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {s : Set X} (hs : s.Countable) (h : ∀ x ∈ s, μ {x} = 0) : μ s = 0 := by
  have : Countable ↥s := hs.to_subtype
  have hcov : s = ⋃ x : ↥s, ({(x : X)} : Set X) := by ext; simp
  rw [hcov]; exact measure_iUnion_null fun x ↦ h x x.property

private lemma measure_compl_positiveSingletons_eq_zero_of_countable {X : Type*}
    [MeasurableSpace X] {μ : Measure X} {D : Set X} (hD : D.Countable) (hμ : μ Dᶜ = 0) :
    μ (Measure.positiveSingletons μ)ᶜ = 0 := by
  have hsub : (Measure.positiveSingletons μ)ᶜ ⊆ Dᶜ ∪ (D \ Measure.positiveSingletons μ) := by
    intro x hx; by_cases hxD : x ∈ D
    · exact Or.inr ⟨hxD, hx⟩
    · exact Or.inl hxD
  refine measure_mono_null hsub (measure_union_null hμ ?_)
  refine measure_eq_zero_of_countable_of_forall_singleton (hD.mono sdiff_subset) fun x hx ↦ ?_
  simpa using (hx.2 : x ∉ Measure.positiveSingletons μ)

private lemma mutuallySingular_volume_of_compl_positiveSingletons {ν : Measure ℝ} [SFinite ν]
    (h : ν (Measure.positiveSingletons ν)ᶜ = 0) : ν.MutuallySingular volume := by
  have hAc := Measure.countable_positiveSingletons ν
  refine ⟨(Measure.positiveSingletons ν)ᶜ, hAc.measurableSet.compl, h, ?_⟩
  rw [compl_compl]
  exact measure_eq_zero_of_countable_of_forall_singleton hAc fun _ _ ↦ Real.volume_singleton

private lemma eq_of_add_eq_add_of_null_aux {X : Type*} [MeasurableSpace X]
    {α₁ β₁ α₂ β₂ : Measure X} {S : Set X} (hS : MeasurableSet S) (hsum : α₁ + β₁ = α₂ + β₂)
    (hα₁ : α₁ S = 0) (hα₂ : α₂ S = 0) (hβ₁ : β₁ Sᶜ = 0) (hβ₂ : β₂ Sᶜ = 0) : β₁ = β₂ := by
  ext B hB
  have hcalc (α β : Measure X) (hα : α S = 0) (hβ : β Sᶜ = 0) : β B = (α + β) (B ∩ S) := by
    have hsplit : β B = β (B ∩ S) + β (B ∩ Sᶜ) := by
      conv_lhs => rw [← inter_union_compl B S]
      exact measure_union (disjoint_compl_right.mono inf_le_right inf_le_right) (hB.inter hS.compl)
    rw [hsplit, measure_mono_null inter_subset_right hβ, add_zero, add_apply,
      measure_mono_null inter_subset_right hα, zero_add]
  rw [hcalc α₁ β₁ hα₁ hβ₁, hcalc α₂ β₂ hα₂ hβ₂, hsum]

private lemma eq_of_add_eq_add_of_null {X : Type*} [MeasurableSpace X]
    {α₁ β₁ α₂ β₂ : Measure X} {S : Set X} (hS : MeasurableSet S) (hsum : α₁ + β₁ = α₂ + β₂)
    (hα₁ : α₁ S = 0) (hα₂ : α₂ S = 0) (hβ₁ : β₁ Sᶜ = 0) (hβ₂ : β₂ Sᶜ = 0) :
    α₁ = α₂ ∧ β₁ = β₂ := by
  refine ⟨?_, eq_of_add_eq_add_of_null_aux hS hsum hα₁ hα₂ hβ₁ hβ₂⟩
  have hsum' : β₁ + α₁ = β₂ + α₂ := by rw [add_comm β₁, add_comm β₂, hsum]
  exact eq_of_add_eq_add_of_null_aux hS.compl hsum' hβ₁ hβ₂
    (by simpa using hα₁) (by simpa using hα₂)

private lemma starProjection_apply_eq_zero_of_mem_orthogonal {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] {K : Submodule ℂ H}
    [K.HasOrthogonalProjection] {v : H} (hv : v ∈ Kᗮ) : K.starProjection v = 0 :=
  K.eq_starProjection_of_mem_orthogonal K.zero_mem (by simpa using hv)

private lemma starProjection_mul_starProjection_eq_zero {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] {K L : Submodule ℂ H}
    [K.HasOrthogonalProjection] [L.HasOrthogonalProjection] (h : L ≤ Kᗮ) :
    K.starProjection * L.starProjection = 0 := by
  ext ψ; exact starProjection_apply_eq_zero_of_mem_orthogonal (h (L.starProjection_apply_mem ψ))

private lemma commute_starProjection_of_decomp {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] {K : Submodule ℂ H}
    [K.HasOrthogonalProjection] {Q R T : H →L[ℂ] H}
    (hsum : ∀ ψ : H, K.starProjection ψ + Q ψ + R ψ = ψ)
    (hK : ∀ ψ : H, T (K.starProjection ψ) ∈ K)
    (hQ : ∀ ψ : H, T (Q ψ) ∈ Kᗮ) (hR : ∀ ψ : H, T (R ψ) ∈ Kᗮ) :
    Commute K.starProjection T := by
  ext ψ; change K.starProjection (T ψ) = T (K.starProjection ψ)
  refine K.eq_starProjection_of_mem_orthogonal (hK ψ) ?_
  have hsub : T ψ - T (K.starProjection ψ) = T (Q ψ) + T (R ψ) := by
    conv_lhs => enter [1, 2]; rw [← hsum ψ]
    simp only [map_add]; abel
  rw [hsub]; exact Kᗮ.add_mem (hQ ψ) (hR ψ)

private lemma range_le_iff_mul_eq_zero_of_decomp {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] {K : Submodule ℂ H} {P₁ P₂ P₃ T : H →L[ℂ] H}
    (hsum : ∀ ψ : H, P₁ ψ + P₂ ψ + P₃ ψ = ψ) (hT₁ : ∀ ψ : H, T (P₁ ψ) ∈ K)
    (hcomm₂ : Commute P₂ T) (hcomm₃ : Commute P₃ T)
    (horth₂ : ∀ w ∈ K, P₂ w = 0) (horth₃ : ∀ w ∈ K, P₃ w = 0) :
    T.range ≤ K ↔ T * P₂ = 0 ∧ T * P₃ = 0 := by
  refine ⟨fun h ↦ ⟨?_, ?_⟩, fun ⟨h₂, h₃⟩ ↦ ?_⟩
  · rw [← hcomm₂.eq]; ext ψ; exact horth₂ (T ψ) (h ⟨ψ, rfl⟩)
  · rw [← hcomm₃.eq]; ext ψ; exact horth₃ (T ψ) (h ⟨ψ, rfl⟩)
  · rintro _ ⟨ψ, rfl⟩; change T ψ ∈ K
    have h₂' : T (P₂ ψ) = 0 := by simpa [mul_apply_eq_comp] using DFunLike.congr_fun h₂ ψ
    have h₃' : T (P₃ ψ) = 0 := by simpa [mul_apply_eq_comp] using DFunLike.congr_fun h₃ ψ
    rw [← hsum ψ, map_add, map_add, h₂', h₃', add_zero, add_zero]; exact hT₁ ψ

namespace TauCeti.ProjValMeasure

section Decomposition

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-! ### Continuous and pure-point orthogonal decomposition
-/

/-- For every `ψ`, the atom set of its diagonal scalar measure `P.diag ψ` is countable. -/
theorem countable_positiveSingletons_diag (P : ProjValMeasure ℝ H) (ψ : H) :
    (Measure.positiveSingletons (P.diag ψ)).Countable :=
  Measure.countable_positiveSingletons (P.diag ψ)

private lemma range_proj_singleton_le_purePointSubspace (P : ProjValMeasure ℝ H) (x : ℝ) :
    (P.proj {x} (measurableSet_singleton x)).range ≤ P.purePointSubspace := by
  rintro _ ⟨ψ, rfl⟩
  change P.proj {x} (measurableSet_singleton x) ψ ∈ P.purePointSubspace
  rw [mem_purePointSubspace_iff, P.diag_proj {x} (measurableSet_singleton x)]
  refine measure_compl_positiveSingletons_eq_zero_of_countable (countable_singleton x) ?_
  rw [Measure.restrict_apply (measurableSet_singleton x).compl, compl_inter_self, measure_empty]

private lemma orthogonal_topologicalClosure_iSup_range_singleton (P : ProjValMeasure ℝ H) :
    (⨆ x : ℝ, (P.proj {x} (measurableSet_singleton x)).range).topologicalClosureᗮ =
      P.continuousSubspace := by
  ext ψ; rw [Submodule.orthogonal_closure, ← Submodule.iInf_orthogonal, Submodule.mem_iInf,
    mem_continuousSubspace_iff_proj_singleton]
  refine forall_congr' fun x ↦ ?_
  rw [Submodule.mem_orthogonal]
  refine ⟨fun h ↦ ?_, fun h u hu ↦ ?_⟩
  · have hself := h (P.proj {x} (measurableSet_singleton x) ψ) ⟨ψ, rfl⟩
    have hsym : ⟪ψ, P.proj {x} (measurableSet_singleton x) ψ⟫_ℂ = 0 :=
      ((P.isSelfAdjoint_proj {x} (measurableSet_singleton x)).isSymmetric ψ ψ).symm.trans hself
    rwa [P.inner_proj_eq_inner_proj_proj {x} (measurableSet_singleton x) ψ ψ,
      inner_self_eq_zero] at hsym
  · obtain ⟨φ, rfl⟩ := hu
    calc
      ⟪P.proj {x} (measurableSet_singleton x) φ, ψ⟫_ℂ =
          ⟪φ, P.proj {x} (measurableSet_singleton x) ψ⟫_ℂ :=
        (P.isSelfAdjoint_proj {x} (measurableSet_singleton x)).isSymmetric φ ψ
      _ = 0 := by rw [h, inner_zero_right]

private lemma purePointSubspace_le_continuousSubspace_orthogonal (P : ProjValMeasure ℝ H) :
    P.purePointSubspace ≤ P.continuousSubspaceᗮ := by
  intro ψ hψ; rw [Submodule.mem_orthogonal]; intro φ hφ
  rw [mem_purePointSubspace_iff] at hψ
  rw [mem_continuousSubspace_iff] at hφ
  let A := Measure.positiveSingletons (P.diag ψ)
  have hAc : A.Countable := P.countable_positiveSingletons_diag ψ
  have hAm : MeasurableSet A := hAc.measurableSet
  have hψA : P.proj A hAm ψ = ψ := (P.proj_apply_eq_self_iff_diag_compl_eq_zero hAm ψ).2 hψ
  have hφA : P.proj A hAm φ = 0 :=
    (P.diag_apply_eq_zero_iff hAm φ).1
      (measure_eq_zero_of_countable_of_forall_singleton hAc fun x _ ↦ hφ x)
  calc
    ⟪φ, ψ⟫_ℂ = ⟪φ, P.proj A hAm ψ⟫_ℂ := by rw [hψA]
    _ = ⟪P.proj A hAm φ, ψ⟫_ℂ := ((P.isSelfAdjoint_proj A hAm).isSymmetric φ ψ).symm
    _ = 0 := by rw [hφA, inner_zero_left]

/-- The pure-point spectral subspace equals the closed linear span of the ranges of all singleton
spectral projections `P({x})`. -/
theorem purePointSubspace_eq_topologicalClosure_iSup_range (P : ProjValMeasure ℝ H) :
    P.purePointSubspace =
      (⨆ x : ℝ, (P.proj {x} (measurableSet_singleton x)).range).topologicalClosure := by
  let M := (⨆ x : ℝ, (P.proj {x} (measurableSet_singleton x)).range).topologicalClosure
  refine le_antisymm ?_
    (Submodule.topologicalClosure_minimal _
      (iSup_le P.range_proj_singleton_le_purePointSubspace) P.isClosed_purePointSubspace)
  calc
    P.purePointSubspace ≤ P.continuousSubspaceᗮ :=
      P.purePointSubspace_le_continuousSubspace_orthogonal
    _ = Mᗮᗮ := by rw [P.orthogonal_topologicalClosure_iSup_range_singleton]
    _ = M := M.orthogonal_orthogonal

/-- The pure-point spectral subspace is the orthogonal complement of the continuous spectral
subspace. -/
theorem purePointSubspace_eq_continuousSubspace_orthogonal (P : ProjValMeasure ℝ H) :
    P.purePointSubspace = P.continuousSubspaceᗮ := by
  rw [P.purePointSubspace_eq_topologicalClosure_iSup_range,
    ← P.orthogonal_topologicalClosure_iSup_range_singleton, Submodule.orthogonal_orthogonal]

/-- The continuous spectral subspace is the orthogonal complement of the pure-point spectral
subspace. -/
theorem continuousSubspace_eq_purePointSubspace_orthogonal (P : ProjValMeasure ℝ H) :
    P.continuousSubspace = P.purePointSubspaceᗮ := by
  rw [P.purePointSubspace_eq_continuousSubspace_orthogonal, Submodule.orthogonal_orthogonal]

/-- The continuous and pure-point spectral subspaces are orthogonal complements in `H`. -/
theorem isCompl_continuousSubspace_purePointSubspace (P : ProjValMeasure ℝ H) :
    IsCompl P.continuousSubspace P.purePointSubspace := by
  rw [P.purePointSubspace_eq_continuousSubspace_orthogonal]
  exact P.continuousSubspace.isCompl_orthogonal

/-- The continuous and pure-point spectral subspaces span `H`. -/
theorem continuousSubspace_sup_purePointSubspace (P : ProjValMeasure ℝ H) :
    P.continuousSubspace ⊔ P.purePointSubspace = ⊤ :=
  P.isCompl_continuousSubspace_purePointSubspace.sup_eq_top

/-- The orthogonal projections onto `ℋ_c(P)` and `ℋ_pp(P)` sum to the identity operator on `H`. -/
theorem starProjection_continuousSubspace_add_ppProjection (P : ProjValMeasure ℝ H) :
    P.continuousSubspace.starProjection + P.ppProjection = ContinuousLinearMap.id ℂ H := by
  have hpp : P.ppProjection = P.continuousSubspaceᗮ.starProjection := by
    rw [ppProjection_def]; congr 1; exact P.purePointSubspace_eq_continuousSubspace_orthogonal
  rw [hpp, Submodule.starProjection_orthogonal, add_sub_cancel]

/-! ### Three-way orthogonal Lebesgue decomposition and commutation
-/

/-- Every vector with an absolutely continuous diagonal measure has a continuous diagonal measure,
so `ℋ_ac(P) ≤ ℋ_c(P)`. -/
theorem absolutelyContinuousSubspace_le_continuousSubspace (P : ProjValMeasure ℝ H) :
    P.absolutelyContinuousSubspace ≤ P.continuousSubspace :=
  fun _ hψ ↦ (mem_continuousSubspace_iff P _).2 fun _ ↦
    (mem_absolutelyContinuousSubspace_iff P _).1 hψ Real.volume_singleton

private lemma singularSubspace_le_orthogonal_absolutelyContinuousSubspace
    (P : ProjValMeasure ℝ H) : P.singularSubspace ≤ P.absolutelyContinuousSubspaceᗮ := by
  intro η hη; rw [Submodule.mem_orthogonal]; intro φ hφ
  rw [mem_singularSubspace_iff] at hη
  rw [mem_absolutelyContinuousSubspace_iff] at hφ
  let N := hη.nullSetᶜ
  have hNm : MeasurableSet N := hη.measurableSet_nullSet.compl
  have hηN : P.proj N hNm η = η :=
    (P.proj_apply_eq_self_iff_diag_compl_eq_zero hNm η).2 (by simp [N])
  have hφN : P.proj N hNm φ = 0 :=
    (P.diag_apply_eq_zero_iff hNm φ).1 (hφ hη.measure_compl_nullSet)
  calc
    ⟪φ, η⟫_ℂ = ⟪φ, P.proj N hNm η⟫_ℂ := by rw [hηN]
    _ = ⟪P.proj N hNm φ, η⟫_ℂ := ((P.isSelfAdjoint_proj N hNm).isSymmetric φ η).symm
    _ = 0 := by rw [hφN, inner_zero_left]

/-- The orthogonal complement of the absolutely continuous spectral subspace is the singular
spectral subspace: `ℋ_ac(P)ᗮ = ℋ_s(P)`. -/
theorem orthogonal_absolutelyContinuousSubspace (P : ProjValMeasure ℝ H) :
    P.absolutelyContinuousSubspaceᗮ = P.singularSubspace := by
  refine le_antisymm ?_ P.singularSubspace_le_orthogonal_absolutelyContinuousSubspace
  intro ψ hψ
  have hms := Measure.mutuallySingular_singularPart (P.diag ψ) volume
  let N := hms.nullSetᶜ
  have hNm : MeasurableSet N := hms.measurableSet_nullSet.compl
  let ψ_ac := P.proj Nᶜ hNm.compl ψ
  let ψ_s := P.proj N hNm ψ
  have h_decomp : ψ_ac + ψ_s = ψ := by
    simp only [ψ_ac, ψ_s, P.proj_compl N hNm, sub_apply, ContinuousLinearMap.id_apply,
      sub_add_cancel]
  have h_ac_mem : ψ_ac ∈ P.absolutelyContinuousSubspace := by
    rw [mem_absolutelyContinuousSubspace_iff, P.diag_proj Nᶜ hNm.compl]
    refine Measure.AbsolutelyContinuous.mk fun B hB hBvol ↦ ?_
    rw [Measure.restrict_apply hB, Measure.haveLebesgueDecomposition_add (P.diag ψ) volume,
      add_apply]
    have h1 : (P.diag ψ).singularPart volume (B ∩ Nᶜ) = 0 :=
      measure_mono_null (inter_subset_right.trans (by simp [N])) hms.measure_nullSet
    have h2 : volume.withDensity ((P.diag ψ).rnDeriv volume) (B ∩ Nᶜ) = 0 :=
      withDensity_absolutelyContinuous volume _ (measure_mono_null inter_subset_left hBvol)
    rw [h1, h2, add_zero]
  have h_s_mem : ψ_s ∈ P.singularSubspace := by
    rw [mem_singularSubspace_iff, P.diag_proj N hNm]
    refine ⟨Nᶜ, hNm.compl, ?_, by simp [N]⟩
    rw [Measure.restrict_apply hNm.compl, compl_inter_self, measure_empty]
  have h_ac_orth : ψ_ac ∈ P.absolutelyContinuousSubspaceᗮ := by
    rw [eq_sub_of_add_eq h_decomp]
    exact P.absolutelyContinuousSubspaceᗮ.sub_mem hψ
      (P.singularSubspace_le_orthogonal_absolutelyContinuousSubspace h_s_mem)
  have h_ac_zero : ψ_ac = 0 :=
    Submodule.disjoint_def.1 P.absolutelyContinuousSubspace.orthogonal_disjoint ψ_ac
      h_ac_mem h_ac_orth
  rw [← h_decomp, h_ac_zero, zero_add]; exact h_s_mem

/-- The orthogonal complement of the singular spectral subspace is the absolutely continuous
spectral subspace: `ℋ_s(P)ᗮ = ℋ_ac(P)`. -/
theorem orthogonal_singularSubspace (P : ProjValMeasure ℝ H) :
    P.singularSubspaceᗮ = P.absolutelyContinuousSubspace := by
  rw [← P.orthogonal_absolutelyContinuousSubspace, Submodule.orthogonal_orthogonal]

/-- The singular continuous spectral subspace equals `ℋ_c(P) ⊓ ℋ_ac(P)ᗮ`. -/
theorem singularContinuousSubspace_eq_inf_orthogonal (P : ProjValMeasure ℝ H) :
    P.singularContinuousSubspace = P.continuousSubspace ⊓ P.absolutelyContinuousSubspaceᗮ := by
  rw [singularContinuousSubspace_def, P.orthogonal_absolutelyContinuousSubspace]

private theorem singularContinuousSubspace_le_orthogonal_absolutelyContinuousSubspace
    (P : ProjValMeasure ℝ H) : P.singularContinuousSubspace ≤ P.absolutelyContinuousSubspaceᗮ := by
  rw [P.singularContinuousSubspace_eq_inf_orthogonal]; exact inf_le_right

private theorem purePointSubspace_le_orthogonal_absolutelyContinuousSubspace
    (P : ProjValMeasure ℝ H) : P.purePointSubspace ≤ P.absolutelyContinuousSubspaceᗮ := by
  rw [P.purePointSubspace_eq_continuousSubspace_orthogonal]
  exact Submodule.orthogonal_le P.absolutelyContinuousSubspace_le_continuousSubspace

private theorem purePointSubspace_le_orthogonal_singularContinuousSubspace
    (P : ProjValMeasure ℝ H) : P.purePointSubspace ≤ P.singularContinuousSubspaceᗮ := by
  rw [P.purePointSubspace_eq_continuousSubspace_orthogonal, singularContinuousSubspace_def]
  exact Submodule.orthogonal_le inf_le_left

/-- `ℋ_ac(P)` and `ℋ_sc(P)` are mutually orthogonal subspaces of `H`. -/
theorem isOrtho_absolutelyContinuousSubspace_singularContinuousSubspace (P : ProjValMeasure ℝ H) :
    P.absolutelyContinuousSubspace.IsOrtho P.singularContinuousSubspace :=
  Submodule.isOrtho_iff_le.2 (Submodule.le_orthogonal_iff_le_orthogonal.2
    P.singularContinuousSubspace_le_orthogonal_absolutelyContinuousSubspace)

/-- The absolutely continuous and pure-point spectral subspaces are mutually orthogonal. -/
theorem isOrtho_absolutelyContinuousSubspace_purePointSubspace (P : ProjValMeasure ℝ H) :
    P.absolutelyContinuousSubspace.IsOrtho P.purePointSubspace :=
  Submodule.isOrtho_iff_le.2 (Submodule.le_orthogonal_iff_le_orthogonal.2
    P.purePointSubspace_le_orthogonal_absolutelyContinuousSubspace)

/-- The singular continuous and pure-point spectral subspaces are mutually orthogonal. -/
theorem isOrtho_singularContinuousSubspace_purePointSubspace (P : ProjValMeasure ℝ H) :
    P.singularContinuousSubspace.IsOrtho P.purePointSubspace :=
  Submodule.isOrtho_iff_le.2 (Submodule.le_orthogonal_iff_le_orthogonal.2
    P.purePointSubspace_le_orthogonal_singularContinuousSubspace)

/-- The continuous spectral subspace splits orthogonally as `ℋ_ac(P) ⊔ ℋ_sc(P)`. -/
theorem absolutelyContinuousSubspace_sup_singularContinuousSubspace (P : ProjValMeasure ℝ H) :
    P.absolutelyContinuousSubspace ⊔ P.singularContinuousSubspace = P.continuousSubspace := by
  rw [P.singularContinuousSubspace_eq_inf_orthogonal, inf_comm]
  exact Submodule.sup_orthogonal_inf_of_hasOrthogonalProjection
    P.absolutelyContinuousSubspace_le_continuousSubspace

/-- The three spectral subspaces `ℋ_ac(P)`, `ℋ_sc(P)`, and `ℋ_pp(P)` span `H`. -/
theorem sup_spectralSubspaces_eq_top (P : ProjValMeasure ℝ H) :
    P.absolutelyContinuousSubspace ⊔ P.singularContinuousSubspace ⊔ P.purePointSubspace = ⊤ := by
  rw [P.absolutelyContinuousSubspace_sup_singularContinuousSubspace,
    P.continuousSubspace_sup_purePointSubspace]

/-- The projections `P.acProjection` and `P.scProjection` satisfy `P_ac * P_sc = 0`. -/
@[simp] theorem acProjection_mul_scProjection (P : ProjValMeasure ℝ H) :
    P.acProjection * P.scProjection = 0 := by
  rw [acProjection_def, scProjection_def]
  exact starProjection_mul_starProjection_eq_zero
    P.singularContinuousSubspace_le_orthogonal_absolutelyContinuousSubspace

/-- The projections `P.scProjection` and `P.acProjection` satisfy `P_sc * P_ac = 0`. -/
@[simp] theorem scProjection_mul_acProjection (P : ProjValMeasure ℝ H) :
    P.scProjection * P.acProjection = 0 := by
  rw [scProjection_def, acProjection_def]
  exact starProjection_mul_starProjection_eq_zero (Submodule.le_orthogonal_iff_le_orthogonal.2
    P.singularContinuousSubspace_le_orthogonal_absolutelyContinuousSubspace)

/-- The projections `P.acProjection` and `P.ppProjection` satisfy `P_ac * P_pp = 0`. -/
@[simp] theorem acProjection_mul_ppProjection (P : ProjValMeasure ℝ H) :
    P.acProjection * P.ppProjection = 0 := by
  rw [acProjection_def, ppProjection_def]
  exact starProjection_mul_starProjection_eq_zero
    P.purePointSubspace_le_orthogonal_absolutelyContinuousSubspace

/-- The projections `P.ppProjection` and `P.acProjection` satisfy `P_pp * P_ac = 0`. -/
@[simp] theorem ppProjection_mul_acProjection (P : ProjValMeasure ℝ H) :
    P.ppProjection * P.acProjection = 0 := by
  rw [ppProjection_def, acProjection_def]
  exact starProjection_mul_starProjection_eq_zero (Submodule.le_orthogonal_iff_le_orthogonal.2
    P.purePointSubspace_le_orthogonal_absolutelyContinuousSubspace)

/-- The projections `P.scProjection` and `P.ppProjection` satisfy `P_sc * P_pp = 0`. -/
@[simp] theorem scProjection_mul_ppProjection (P : ProjValMeasure ℝ H) :
    P.scProjection * P.ppProjection = 0 := by
  rw [scProjection_def, ppProjection_def]
  exact starProjection_mul_starProjection_eq_zero
    P.purePointSubspace_le_orthogonal_singularContinuousSubspace

/-- The projections `P.ppProjection` and `P.scProjection` satisfy `P_pp * P_sc = 0`. -/
@[simp] theorem ppProjection_mul_scProjection (P : ProjValMeasure ℝ H) :
    P.ppProjection * P.scProjection = 0 := by
  rw [ppProjection_def, scProjection_def]
  exact starProjection_mul_starProjection_eq_zero (Submodule.le_orthogonal_iff_le_orthogonal.2
    P.purePointSubspace_le_orthogonal_singularContinuousSubspace)

/-- The sum of the absolutely continuous and singular continuous projections equals the orthogonal
projection onto `ℋ_c(P)`. -/
theorem acProjection_add_scProjection (P : ProjValMeasure ℝ H) :
    P.acProjection + P.scProjection = P.continuousSubspace.starProjection := by
  ext ψ; symm
  refine P.continuousSubspace.eq_starProjection_of_mem_orthogonal
    (P.continuousSubspace.add_mem
      (P.absolutelyContinuousSubspace_le_continuousSubspace (P.acProjection_apply_mem ψ))
      ((mem_continuousSubspace_iff P _).2
        ((mem_singularContinuousSubspace_iff P _).1 (P.scProjection_apply_mem ψ)).1)) ?_
  rw [add_apply, ← P.absolutelyContinuousSubspace_sup_singularContinuousSubspace,
    ← Submodule.inf_orthogonal, Submodule.mem_inf]
  refine ⟨?_, ?_⟩
  · have hsub : ψ - (P.acProjection ψ + P.scProjection ψ) =
        (ψ - P.absolutelyContinuousSubspace.starProjection ψ) - P.scProjection ψ := by
      rw [acProjection_def]; abel
    rw [hsub]; exact P.absolutelyContinuousSubspaceᗮ.sub_mem
      (P.absolutelyContinuousSubspace.sub_starProjection_mem_orthogonal ψ)
      (P.singularContinuousSubspace_le_orthogonal_absolutelyContinuousSubspace
        (P.scProjection_apply_mem ψ))
  · have hsub : ψ - (P.acProjection ψ + P.scProjection ψ) =
        (ψ - P.singularContinuousSubspace.starProjection ψ) - P.acProjection ψ := by
      rw [scProjection_def]; abel
    rw [hsub]; exact P.singularContinuousSubspaceᗮ.sub_mem
      (P.singularContinuousSubspace.sub_starProjection_mem_orthogonal ψ)
      (Submodule.le_orthogonal_iff_le_orthogonal.2
        P.singularContinuousSubspace_le_orthogonal_absolutelyContinuousSubspace
        (P.acProjection_apply_mem ψ))

/-- The spectral projections `P_ac`, `P_sc`, and `P_pp` sum to the identity on `H`. -/
theorem acProjection_add_scProjection_add_ppProjection (P : ProjValMeasure ℝ H) :
    P.acProjection + P.scProjection + P.ppProjection = ContinuousLinearMap.id ℂ H := by
  rw [P.acProjection_add_scProjection, P.starProjection_continuousSubspace_add_ppProjection]

/-- Every vector in `H` decomposes as the sum of its absolutely continuous, singular continuous,
and pure-point projections. -/
theorem acProjection_apply_add_scProjection_apply_add_ppProjection_apply
    (P : ProjValMeasure ℝ H) (ψ : H) :
    P.acProjection ψ + P.scProjection ψ + P.ppProjection ψ = ψ := by
  simpa using DFunLike.congr_fun P.acProjection_add_scProjection_add_ppProjection ψ

/-! ### Invariance under spectral projections and commutation with Borel calculus -/

/-- For measurable `U`, `P.proj U hU` preserves membership in `P.continuousSubspace`. -/
theorem proj_apply_mem_continuousSubspace (P : ProjValMeasure ℝ H) {U : Set ℝ}
    (hU : MeasurableSet U) {ψ : H} (hψ : ψ ∈ P.continuousSubspace) :
    P.proj U hU ψ ∈ P.continuousSubspace := by
  rw [mem_continuousSubspace_iff] at hψ ⊢; intro x
  rw [P.diag_proj U hU]; exact le_antisymm ((Measure.restrict_apply_le _ _).trans (hψ x).le) zero_le

/-- For measurable `U`, `P.proj U hU` preserves membership in `P.purePointSubspace`. -/
theorem proj_apply_mem_purePointSubspace (P : ProjValMeasure ℝ H) {U : Set ℝ}
    (hU : MeasurableSet U) {ψ : H} (hψ : ψ ∈ P.purePointSubspace) :
    P.proj U hU ψ ∈ P.purePointSubspace := by
  rw [mem_purePointSubspace_iff] at hψ ⊢; rw [P.diag_proj U hU]
  exact measure_compl_positiveSingletons_eq_zero_of_countable
    (P.countable_positiveSingletons_diag ψ)
    (le_antisymm ((Measure.restrict_apply_le _ _).trans hψ.le) zero_le)

/-- For measurable `U`, `P.proj U hU` preserves membership in `P.absolutelyContinuousSubspace`. -/
theorem proj_apply_mem_absolutelyContinuousSubspace (P : ProjValMeasure ℝ H) {U : Set ℝ}
    (hU : MeasurableSet U) {ψ : H} (hψ : ψ ∈ P.absolutelyContinuousSubspace) :
    P.proj U hU ψ ∈ P.absolutelyContinuousSubspace := by
  rw [mem_absolutelyContinuousSubspace_iff] at hψ ⊢; rw [P.diag_proj U hU]
  exact Measure.restrict_le_self.absolutelyContinuous.trans hψ

/-- For measurable `U`, `P.proj U hU` preserves membership in `P.singularSubspace`. -/
theorem proj_apply_mem_singularSubspace (P : ProjValMeasure ℝ H) {U : Set ℝ}
    (hU : MeasurableSet U) {ψ : H} (hψ : ψ ∈ P.singularSubspace) :
    P.proj U hU ψ ∈ P.singularSubspace := by
  rw [mem_singularSubspace_iff] at hψ ⊢; rw [P.diag_proj U hU]; exact hψ.restrict U

/-- For measurable `U`, `P.proj U hU` preserves membership in `P.singularContinuousSubspace`. -/
theorem proj_apply_mem_singularContinuousSubspace (P : ProjValMeasure ℝ H) {U : Set ℝ}
    (hU : MeasurableSet U) {ψ : H} (hψ : ψ ∈ P.singularContinuousSubspace) :
    P.proj U hU ψ ∈ P.singularContinuousSubspace := by
  rw [singularContinuousSubspace_def] at hψ ⊢
  exact ⟨P.proj_apply_mem_continuousSubspace hU hψ.1, P.proj_apply_mem_singularSubspace hU hψ.2⟩

/-- Every spectral projection maps `ℋ_ac(P)` into `ℋ_ac(P)`. -/
theorem image_proj_absolutelyContinuousSubspace_subset (P : ProjValMeasure ℝ H) {U : Set ℝ}
    (hU : MeasurableSet U) :
    P.proj U hU '' (P.absolutelyContinuousSubspace : Set H) ⊆
      (P.absolutelyContinuousSubspace : Set H) := by
  rintro _ ⟨ψ, hψ, rfl⟩; exact P.proj_apply_mem_absolutelyContinuousSubspace hU hψ

/-- Every spectral projection maps `ℋ_sc(P)` into `ℋ_sc(P)`. -/
theorem image_proj_singularContinuousSubspace_subset (P : ProjValMeasure ℝ H) {U : Set ℝ}
    (hU : MeasurableSet U) :
    P.proj U hU '' (P.singularContinuousSubspace : Set H) ⊆
      (P.singularContinuousSubspace : Set H) := by
  rintro _ ⟨ψ, hψ, rfl⟩; exact P.proj_apply_mem_singularContinuousSubspace hU hψ

/-- Every spectral projection maps `ℋ_pp(P)` into `ℋ_pp(P)`. -/
theorem image_proj_purePointSubspace_subset (P : ProjValMeasure ℝ H) {U : Set ℝ}
    (hU : MeasurableSet U) :
    P.proj U hU '' (P.purePointSubspace : Set H) ⊆ (P.purePointSubspace : Set H) := by
  rintro _ ⟨ψ, hψ, rfl⟩; exact P.proj_apply_mem_purePointSubspace hU hψ

/-- For measurable `U`, the submodule image of `ℋ_ac(P)` under `P.proj U hU` lies in `ℋ_ac(P)`. -/
theorem map_proj_absolutelyContinuousSubspace_le (P : ProjValMeasure ℝ H) {U : Set ℝ}
    (hU : MeasurableSet U) :
    P.absolutelyContinuousSubspace.map (P.proj U hU : H →ₗ[ℂ] H) ≤
      P.absolutelyContinuousSubspace :=
  Submodule.map_le_iff_le_comap.2 fun _ hψ ↦ P.proj_apply_mem_absolutelyContinuousSubspace hU hψ

/-- For measurable `U`, the submodule image of `ℋ_sc(P)` under `P.proj U hU` lies in `ℋ_sc(P)`. -/
theorem map_proj_singularContinuousSubspace_le (P : ProjValMeasure ℝ H) {U : Set ℝ}
    (hU : MeasurableSet U) :
    P.singularContinuousSubspace.map (P.proj U hU : H →ₗ[ℂ] H) ≤ P.singularContinuousSubspace :=
  Submodule.map_le_iff_le_comap.2 fun _ hψ ↦ P.proj_apply_mem_singularContinuousSubspace hU hψ

/-- For measurable `U`, the submodule image of `ℋ_pp(P)` under `P.proj U hU` lies in `ℋ_pp(P)`. -/
theorem map_proj_purePointSubspace_le (P : ProjValMeasure ℝ H) {U : Set ℝ}
    (hU : MeasurableSet U) :
    P.purePointSubspace.map (P.proj U hU : H →ₗ[ℂ] H) ≤ P.purePointSubspace :=
  Submodule.map_le_iff_le_comap.2 fun _ hψ ↦ P.proj_apply_mem_purePointSubspace hU hψ

/-- The absolutely continuous projection `P_ac` commutes with every `P(U)`. -/
theorem commute_acProjection_proj (P : ProjValMeasure ℝ H) {U : Set ℝ} (hU : MeasurableSet U) :
    Commute P.acProjection (P.proj U hU) := by
  rw [acProjection_def]
  exact commute_starProjection_of_decomp
    (fun ψ ↦ by
      rw [← acProjection_def]
      exact P.acProjection_apply_add_scProjection_apply_add_ppProjection_apply ψ)
    (fun ψ ↦ P.proj_apply_mem_absolutelyContinuousSubspace hU
      (Submodule.starProjection_apply_mem _ ψ))
    (fun ψ ↦ P.singularContinuousSubspace_le_orthogonal_absolutelyContinuousSubspace
      (P.proj_apply_mem_singularContinuousSubspace hU (P.scProjection_apply_mem ψ)))
    (fun ψ ↦ P.purePointSubspace_le_orthogonal_absolutelyContinuousSubspace
      (P.proj_apply_mem_purePointSubspace hU (P.ppProjection_apply_mem ψ)))

/-- The singular continuous projection `P_sc` commutes with every spectral projection `P(U)`. -/
theorem commute_scProjection_proj (P : ProjValMeasure ℝ H) {U : Set ℝ} (hU : MeasurableSet U) :
    Commute P.scProjection (P.proj U hU) := by
  rw [scProjection_def]
  exact commute_starProjection_of_decomp
    (fun ψ ↦ by
      rw [← scProjection_def, add_comm (P.scProjection ψ) (P.acProjection ψ)]
      exact P.acProjection_apply_add_scProjection_apply_add_ppProjection_apply ψ)
    (fun ψ ↦ P.proj_apply_mem_singularContinuousSubspace hU
      (Submodule.starProjection_apply_mem _ ψ))
    (fun ψ ↦ Submodule.le_orthogonal_iff_le_orthogonal.2
      P.singularContinuousSubspace_le_orthogonal_absolutelyContinuousSubspace
      (P.proj_apply_mem_absolutelyContinuousSubspace hU (P.acProjection_apply_mem ψ)))
    (fun ψ ↦ P.purePointSubspace_le_orthogonal_singularContinuousSubspace
      (P.proj_apply_mem_purePointSubspace hU (P.ppProjection_apply_mem ψ)))

/-- The pure-point projection `P_pp` commutes with every spectral projection `P(U)`. -/
theorem commute_ppProjection_proj (P : ProjValMeasure ℝ H) {U : Set ℝ} (hU : MeasurableSet U) :
    Commute P.ppProjection (P.proj U hU) := by
  rw [ppProjection_def]
  exact commute_starProjection_of_decomp
    (fun ψ ↦ by
      rw [← ppProjection_def]
      have h := P.acProjection_apply_add_scProjection_apply_add_ppProjection_apply ψ
      abel_nf at h ⊢; exact h)
    (fun ψ ↦ P.proj_apply_mem_purePointSubspace hU (Submodule.starProjection_apply_mem _ ψ))
    (fun ψ ↦ Submodule.le_orthogonal_iff_le_orthogonal.2
      P.purePointSubspace_le_orthogonal_absolutelyContinuousSubspace
      (P.proj_apply_mem_absolutelyContinuousSubspace hU (P.acProjection_apply_mem ψ)))
    (fun ψ ↦ Submodule.le_orthogonal_iff_le_orthogonal.2
      P.purePointSubspace_le_orthogonal_singularContinuousSubspace
      (P.proj_apply_mem_singularContinuousSubspace hU (P.scProjection_apply_mem ψ)))

/-- The absolutely continuous projection `P_ac` commutes with every bounded Borel spectral
integral `P.integral φ`. -/
theorem commute_acProjection_integral (P : ProjValMeasure ℝ H) (φ : BoundedBorelFunction ℝ) :
    Commute P.acProjection (P.integral φ) :=
  (P.forall_commute_integral_iff P.acProjection).2 (fun _ hB ↦ P.commute_acProjection_proj hB) φ

/-- The singular continuous projection `P_sc` commutes with every bounded Borel spectral integral
`P.integral φ`. -/
theorem commute_scProjection_integral (P : ProjValMeasure ℝ H) (φ : BoundedBorelFunction ℝ) :
    Commute P.scProjection (P.integral φ) :=
  (P.forall_commute_integral_iff P.scProjection).2 (fun _ hB ↦ P.commute_scProjection_proj hB) φ

/-- The pure-point projection `P_pp` commutes with every bounded Borel spectral integral
`P.integral φ`. -/
theorem commute_ppProjection_integral (P : ProjValMeasure ℝ H) (φ : BoundedBorelFunction ℝ) :
    Commute P.ppProjection (P.integral φ) :=
  (P.forall_commute_integral_iff P.ppProjection).2 (fun _ hB ↦ P.commute_ppProjection_proj hB) φ

/-! ### Three-way scalar measure decomposition and uniqueness -/

/-- For every `ψ`, `P.diag (P.acProjection ψ)` is absolutely continuous relative to `volume`. -/
theorem diag_acProjection_absolutelyContinuous (P : ProjValMeasure ℝ H) (ψ : H) :
    P.diag (P.acProjection ψ) ≪ volume :=
  (mem_absolutelyContinuousSubspace_iff P _).1 (P.acProjection_apply_mem ψ)

/-- For every `ψ`, the diagonal scalar measure of `P.scProjection ψ` has no atoms. -/
@[simp] theorem positiveSingletons_diag_scProjection (P : ProjValMeasure ℝ H) (ψ : H) :
    Measure.positiveSingletons (P.diag (P.scProjection ψ)) = ∅ := by
  ext x; simp [((mem_singularContinuousSubspace_iff P _).1 (P.scProjection_apply_mem ψ)).1 x]

/-- For every `ψ`, `P.diag (P.scProjection ψ)` is mutually singular with respect to `volume`. -/
theorem mutuallySingular_diag_scProjection (P : ProjValMeasure ℝ H) (ψ : H) :
    (P.diag (P.scProjection ψ)).MutuallySingular volume :=
  ((mem_singularContinuousSubspace_iff P _).1 (P.scProjection_apply_mem ψ)).2

/-- For every `ψ`, the diagonal scalar measure of `P.ppProjection ψ` vanishes outside its atom
set. -/
@[simp] theorem diag_ppProjection_compl_positiveSingletons (P : ProjValMeasure ℝ H) (ψ : H) :
    P.diag (P.ppProjection ψ) (Measure.positiveSingletons (P.diag (P.ppProjection ψ)))ᶜ = 0 :=
  (mem_purePointSubspace_iff P _).1 (P.ppProjection_apply_mem ψ)

/-- Every diagonal scalar measure `P.diag ψ` decomposes into the sum of the diagonal measures of
`P_ac ψ`, `P_sc ψ`, and `P_pp ψ`. -/
theorem diag_eq_add_diag_projections (P : ProjValMeasure ℝ H) (ψ : H) :
    P.diag ψ = P.diag (P.acProjection ψ) + P.diag (P.scProjection ψ) +
      P.diag (P.ppProjection ψ) := by
  conv_lhs => rw [← P.acProjection_apply_add_scProjection_apply_add_ppProjection_apply ψ]
  have h12 : P.diag (P.acProjection ψ + P.scProjection ψ) =
      P.diag (P.acProjection ψ) + P.diag (P.scProjection ψ) :=
    P.diag_add_of_forall_inner_proj_eq_zero fun B hB ↦
      (Submodule.mem_orthogonal _ _).1
        (P.singularContinuousSubspace_le_orthogonal_absolutelyContinuousSubspace
          (P.proj_apply_mem_singularContinuousSubspace hB (P.scProjection_apply_mem ψ)))
        _ (P.acProjection_apply_mem ψ)
  have h123 : P.diag (P.acProjection ψ + P.scProjection ψ + P.ppProjection ψ) =
      P.diag (P.acProjection ψ + P.scProjection ψ) + P.diag (P.ppProjection ψ) := by
    refine P.diag_add_of_forall_inner_proj_eq_zero fun B hB ↦ ?_
    rw [inner_add_left]
    have h_ac_pp : ⟪P.acProjection ψ, P.proj B hB (P.ppProjection ψ)⟫_ℂ = 0 :=
      (Submodule.mem_orthogonal _ _).1
        (P.purePointSubspace_le_orthogonal_absolutelyContinuousSubspace
          (P.proj_apply_mem_purePointSubspace hB (P.ppProjection_apply_mem ψ)))
        _ (P.acProjection_apply_mem ψ)
    have h_sc_pp : ⟪P.scProjection ψ, P.proj B hB (P.ppProjection ψ)⟫_ℂ = 0 :=
      (Submodule.mem_orthogonal _ _).1
        (P.purePointSubspace_le_orthogonal_singularContinuousSubspace
          (P.proj_apply_mem_purePointSubspace hB (P.ppProjection_apply_mem ψ)))
        _ (P.scProjection_apply_mem ψ)
    rw [h_ac_pp, h_sc_pp, add_zero]
  rw [h123, h12]

/-- Uniqueness of the three-way Lebesgue decomposition of `P.diag ψ`: if
`P.diag ψ = ν_ac + ν_sc + ν_pp` with `ν_ac ≪ volume`, `Measure.positiveSingletons ν_sc = ∅`,
`ν_sc ⟂ₘ volume`, and `ν_pp (Measure.positiveSingletons ν_pp)ᶜ = 0`, then `ν_ac`, `ν_sc`, and
`ν_pp` coincide with `P.diag (P.acProjection ψ)`, `P.diag (P.scProjection ψ)`, and
`P.diag (P.ppProjection ψ)`. -/
theorem eq_diag_projections_of_measure_decomp (P : ProjValMeasure ℝ H) (ψ : H)
    {ν_ac ν_sc ν_pp : Measure ℝ} (hsum : P.diag ψ = ν_ac + ν_sc + ν_pp) (hac : ν_ac ≪ volume)
    (hsc_cont : Measure.positiveSingletons ν_sc = ∅) (hsc_sing : ν_sc.MutuallySingular volume)
    (hpp : ν_pp (Measure.positiveSingletons ν_pp)ᶜ = 0) :
    ν_ac = P.diag (P.acProjection ψ) ∧ ν_sc = P.diag (P.scProjection ψ) ∧
      ν_pp = P.diag (P.ppProjection ψ) := by
  have hle_pp : ν_pp ≤ P.diag ψ := by rw [hsum]; exact Measure.le_add_left le_rfl
  have : IsFiniteMeasure ν_pp := isFiniteMeasure_of_le (P.diag ψ) hle_pp
  let μ_ac := P.diag (P.acProjection ψ)
  let μ_sc := P.diag (P.scProjection ψ)
  let μ_pp := P.diag (P.ppProjection ψ)
  have hμsum : ν_ac + (ν_sc + ν_pp) = μ_ac + (μ_sc + μ_pp) := by
    rw [← add_assoc, ← hsum, P.diag_eq_add_diag_projections ψ, add_assoc]
  have hν_s : (ν_sc + ν_pp).MutuallySingular volume :=
    hsc_sing.add_left (mutuallySingular_volume_of_compl_positiveSingletons hpp)
  have hμ_s : (μ_sc + μ_pp).MutuallySingular volume :=
    (P.mutuallySingular_diag_scProjection ψ).add_left
      (mutuallySingular_volume_of_compl_positiveSingletons
        (P.diag_ppProjection_compl_positiveSingletons ψ))
  let S := hν_s.nullSet ∩ hμ_s.nullSet
  have hSm : MeasurableSet S := hν_s.measurableSet_nullSet.inter hμ_s.measurableSet_nullSet
  have hS_vol : volume Sᶜ = 0 := by
    rw [compl_inter]; exact measure_union_null hν_s.measure_compl_nullSet hμ_s.measure_compl_nullSet
  obtain ⟨h_sing_eq, hac_eq⟩ := eq_of_add_eq_add_of_null hSm
    (by rw [add_comm (ν_sc + ν_pp), add_comm (μ_sc + μ_pp), hμsum])
    (measure_mono_null inter_subset_left hν_s.measure_nullSet)
    (measure_mono_null inter_subset_right hμ_s.measure_nullSet)
    (hac hS_vol) (P.diag_acProjection_absolutelyContinuous ψ hS_vol)
  let D := Measure.positiveSingletons ν_pp ∪ Measure.positiveSingletons μ_pp
  have hDc : D.Countable :=
    (Measure.countable_positiveSingletons ν_pp).union (Measure.countable_positiveSingletons μ_pp)
  have hν_sc_D : ν_sc D = 0 := by
    refine measure_eq_zero_of_countable_of_forall_singleton hDc fun x _ ↦ ?_
    by_contra hx
    have hx' : x ∈ Measure.positiveSingletons ν_sc := by
      simpa only [Measure.mem_positiveSingletons_iff] using hx
    rw [hsc_cont] at hx'; exact hx'
  have hμ_sc_D : μ_sc D = 0 :=
    measure_eq_zero_of_countable_of_forall_singleton hDc fun x _ ↦
      ((mem_singularContinuousSubspace_iff P _).1 (P.scProjection_apply_mem ψ)).1 x
  obtain ⟨hsc_eq, hpp_eq⟩ := eq_of_add_eq_add_of_null hDc.measurableSet h_sing_eq
    hν_sc_D hμ_sc_D (measure_mono_null (compl_subset_compl.2 subset_union_left) hpp)
    (measure_mono_null (compl_subset_compl.2 subset_union_right)
      (P.diag_ppProjection_compl_positiveSingletons ψ))
  exact ⟨hac_eq, hsc_eq, hpp_eq⟩

/-! ### Subspace characterizations of local spectral purity and cyclic criterion
-/

/-- For a measurable set `U`, `P` is purely absolutely continuous on `U` if and only if the range
of `P(U)` lies in `ℋ_ac(P)`. -/
theorem isPurelyAbsolutelyContinuousOn_iff_range_le (P : ProjValMeasure ℝ H) {U : Set ℝ}
    (hU : MeasurableSet U) :
    P.IsPurelyAbsolutelyContinuousOn U ↔ (P.proj U hU).range ≤ P.absolutelyContinuousSubspace := by
  rw [isPurelyAbsolutelyContinuousOn_iff]; refine ⟨?_, fun h ψ ↦ ?_⟩
  · rintro h _ ⟨ψ, rfl⟩; change P.proj U hU ψ ∈ P.absolutelyContinuousSubspace
    rw [mem_absolutelyContinuousSubspace_iff, ← P.restrict_diag_eq_diag_proj hU]; exact h ψ
  · rw [P.restrict_diag_eq_diag_proj hU, ← mem_absolutelyContinuousSubspace_iff]; exact h ⟨ψ, rfl⟩

/-- For a measurable set `U`, `P` is purely absolutely continuous on `U` if and only if
`P(U) P_sc = 0` and `P(U) P_pp = 0`. -/
theorem isPurelyAbsolutelyContinuousOn_iff_proj_mul_eq_zero (P : ProjValMeasure ℝ H) {U : Set ℝ}
    (hU : MeasurableSet U) :
    P.IsPurelyAbsolutelyContinuousOn U ↔
      P.proj U hU * P.scProjection = 0 ∧ P.proj U hU * P.ppProjection = 0 := by
  rw [P.isPurelyAbsolutelyContinuousOn_iff_range_le hU]
  exact range_le_iff_mul_eq_zero_of_decomp
    P.acProjection_apply_add_scProjection_apply_add_ppProjection_apply
    (fun ψ ↦ P.proj_apply_mem_absolutelyContinuousSubspace hU (P.acProjection_apply_mem ψ))
    (P.commute_scProjection_proj hU) (P.commute_ppProjection_proj hU)
    (fun w hw ↦ by
      rw [scProjection_def]
      exact starProjection_apply_eq_zero_of_mem_orthogonal
        (Submodule.le_orthogonal_iff_le_orthogonal.2
          P.singularContinuousSubspace_le_orthogonal_absolutelyContinuousSubspace hw))
    (fun w hw ↦ by
      rw [ppProjection_def]
      exact starProjection_apply_eq_zero_of_mem_orthogonal
        (Submodule.le_orthogonal_iff_le_orthogonal.2
          P.purePointSubspace_le_orthogonal_absolutelyContinuousSubspace hw))

/-- For a measurable set `U`, `P` is purely atomic on `U` if and only if the range of `P(U)` lies
in `ℋ_pp(P)`. -/
theorem isPurelyAtomicOn_iff_range_le (P : ProjValMeasure ℝ H) {U : Set ℝ}
    (hU : MeasurableSet U) :
    P.IsPurelyAtomicOn U ↔ (P.proj U hU).range ≤ P.purePointSubspace := by
  rw [isPurelyAtomicOn_iff]; refine ⟨?_, fun h ψ ↦ ?_⟩
  · rintro h _ ⟨ψ, rfl⟩; change P.proj U hU ψ ∈ P.purePointSubspace
    rw [mem_purePointSubspace_iff, ← P.restrict_diag_eq_diag_proj hU]; exact h ψ
  · rw [P.restrict_diag_eq_diag_proj hU, ← mem_purePointSubspace_iff]; exact h ⟨ψ, rfl⟩

/-- For a measurable set `U`, `P` is purely atomic on `U` if and only if `P(U) P_ac = 0` and
`P(U) P_sc = 0`. -/
theorem isPurelyAtomicOn_iff_proj_mul_eq_zero (P : ProjValMeasure ℝ H) {U : Set ℝ}
    (hU : MeasurableSet U) :
    P.IsPurelyAtomicOn U ↔
      P.proj U hU * P.acProjection = 0 ∧ P.proj U hU * P.scProjection = 0 := by
  rw [P.isPurelyAtomicOn_iff_range_le hU]
  exact range_le_iff_mul_eq_zero_of_decomp
    (fun ψ ↦ by
      have h := P.acProjection_apply_add_scProjection_apply_add_ppProjection_apply ψ
      abel_nf at h ⊢; exact h)
    (fun ψ ↦ P.proj_apply_mem_purePointSubspace hU (P.ppProjection_apply_mem ψ))
    (P.commute_acProjection_proj hU) (P.commute_scProjection_proj hU)
    (fun w hw ↦ by
      rw [acProjection_def]
      exact starProjection_apply_eq_zero_of_mem_orthogonal
        (P.purePointSubspace_le_orthogonal_absolutelyContinuousSubspace hw))
    (fun w hw ↦ by
      rw [scProjection_def]
      exact starProjection_apply_eq_zero_of_mem_orthogonal
        (P.purePointSubspace_le_orthogonal_singularContinuousSubspace hw))

/-- Cyclic-set criterion for local absolute continuity: if `S` is `P`-cyclic and `U` is measurable,
then `P` is purely absolutely continuous on `U` if and only if `(P.diag v).restrict U ≪ volume` for
every `v ∈ S`. -/
theorem isPurelyAbsolutelyContinuousOn_iff_forall_mem (P : ProjValMeasure ℝ H) {S : Set H}
    (hS : (Submodule.span ℂ
      {w : H | ∃ (B : Set ℝ) (hB : MeasurableSet B) (v : H),
        v ∈ S ∧ w = P.proj B hB v}).topologicalClosure = ⊤)
    {U : Set ℝ} (hU : MeasurableSet U) :
    P.IsPurelyAbsolutelyContinuousOn U ↔ ∀ v ∈ S, (P.diag v).restrict U ≪ volume := by
  rw [isPurelyAbsolutelyContinuousOn_iff]
  refine ⟨fun h v _ ↦ h v, fun hv ψ ↦ Measure.AbsolutelyContinuous.mk fun E hE hEvol ↦ ?_⟩
  have hproj0 : P.proj (E ∩ U) (hE.inter hU) = 0 := by
    rw [P.proj_eq_zero_iff_forall_mem_diag_eq_zero hS (hE.inter hU)]
    intro v hvS; rw [← Measure.restrict_apply hE]; exact hv v hvS hEvol
  rw [Measure.restrict_apply hE]
  exact (P.proj_eq_zero_iff_forall_diag_apply_eq_zero (E ∩ U) (hE.inter hU)).1 hproj0 ψ

/-- Countable cyclic-set criterion for local pure atomicity: if `S` is a countable `P`-cyclic set
and `U` is measurable, then `P` is purely atomic on `U` if and only if `(P.diag v).restrict U` is
purely atomic for every `v ∈ S`. -/
theorem isPurelyAtomicOn_iff_forall_mem (P : ProjValMeasure ℝ H) {S : Set H} (hSc : S.Countable)
    (hS : (Submodule.span ℂ
      {w : H | ∃ (B : Set ℝ) (hB : MeasurableSet B) (v : H),
        v ∈ S ∧ w = P.proj B hB v}).topologicalClosure = ⊤)
    {U : Set ℝ} (hU : MeasurableSet U) :
    P.IsPurelyAtomicOn U ↔ ∀ v ∈ S,
      ((P.diag v).restrict U) (Measure.positiveSingletons ((P.diag v).restrict U))ᶜ = 0 := by
  rw [isPurelyAtomicOn_iff]
  refine ⟨fun h v _ ↦ h v, fun hv ψ ↦ ?_⟩
  have : Countable ↥S := hSc.to_subtype
  let A_U : Set ℝ := ⋃ v : ↥S, Measure.positiveSingletons ((P.diag (v : H)).restrict U)
  have hAc : A_U.Countable :=
    countable_iUnion fun v ↦ Measure.countable_positiveSingletons ((P.diag (v : H)).restrict U)
  have hAm : MeasurableSet A_U := hAc.measurableSet
  have hproj0 : P.proj (A_Uᶜ ∩ U) (hAm.compl.inter hU) = 0 := by
    rw [P.proj_eq_zero_iff_forall_mem_diag_eq_zero hS (hAm.compl.inter hU)]
    intro v hvS; rw [← Measure.restrict_apply hAm.compl]
    exact measure_mono_null (compl_subset_compl.2 (subset_iUnion _ ⟨v, hvS⟩)) (hv v hvS)
  refine measure_compl_positiveSingletons_eq_zero_of_countable hAc ?_
  rw [Measure.restrict_apply hAm.compl]
  exact (P.proj_eq_zero_iff_forall_diag_apply_eq_zero (A_Uᶜ ∩ U) (hAm.compl.inter hU)).1
    hproj0 ψ

end Decomposition

end TauCeti.ProjValMeasure
