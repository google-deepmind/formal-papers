module

public import TauCeti.Analysis.InnerProductSpace.ProjValMeasure.Integral
public import TauCeti.MeasureTheory.Measure.Decomposition.Atomic

import TauCeti.Analysis.InnerProductSpace.ProjValMeasure.Additivity
public import TauCeti.Analysis.InnerProductSpace.ProjValMeasure.Null

/-!
# Spectral Subspaces, Projections, and Basic PVM Identities

For a projection-valued measure `P : TauCeti.ProjValMeasure X H` on a complex Hilbert space `H`,
this module develops foundational diagonal-measure and spectral-projection identities and, on the
real line `X = ℝ`, defines the five spectral subspaces with respect to Borel Lebesgue measure
`volume`, proves their closedness, constructs the orthogonal spectral projections `acProjection`,
`scProjection`, and `ppProjection`, and defines local absolute continuity and pure atomicity on
Borel energy sets.

## Main declarations

- General PVM identities (`TauCeti.ProjValMeasure`): `diag_apply_eq_zero_iff`,
  `proj_apply_eq_self_iff_diag_compl_eq_zero`, `mem_range_proj_iff`,
  `restrict_diag_eq_diag_proj`, `proj_eq_zero_iff_forall_mem_diag_eq_zero`,
  `integral_apply_mem_topologicalClosure_span_proj`.
- Spectral subspaces (`TauCeti.ProjValMeasure`): `continuousSubspace`, `purePointSubspace`,
  `absolutelyContinuousSubspace`, `singularSubspace`, `singularContinuousSubspace`, together with
  `mem_continuousSubspace_iff_proj_singleton`, `continuousSubspace_eq_iInf_ker`, and their
  `IsClosed` instances.
- Orthogonal projections and local purity (`TauCeti.ProjValMeasure`): `acProjection`,
  `scProjection`, `ppProjection`, `IsPurelyAbsolutelyContinuousOn`, `IsPurelyAtomicOn`.
-/

public section

noncomputable section

open MeasureTheory Filter Set Topology
open scoped InnerProductSpace ENNReal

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

namespace TauCeti.ProjValMeasure

/-! ### General diagonal measure and projection identities -/

section GeneralPVM

variable {X H : Type*} [MeasurableSpace X]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private lemma diag_add_apply_eq_zero (P : ProjValMeasure X H) {B : Set X} (hB : MeasurableSet B)
    {ψ φ : H} (hψ : P.diag ψ B = 0) (hφ : P.diag φ B = 0) : P.diag (ψ + φ) B = 0 := by
  rw [P.diag_apply_eq_zero_iff hB] at hψ hφ ⊢; rw [map_add, hψ, hφ, add_zero]

private lemma diag_smul_apply_eq_zero (P : ProjValMeasure X H) {B : Set X} (hB : MeasurableSet B)
    (c : ℂ) {ψ : H} (hψ : P.diag ψ B = 0) : P.diag (c • ψ) B = 0 := by
  rw [P.diag_apply_eq_zero_iff hB] at hψ ⊢; rw [map_smul, hψ, smul_zero]

/-- A spectral projection fixes a vector `ψ` if and only if the diagonal measure at `ψ` vanishes on
the complement of the measurable set. -/
theorem proj_apply_eq_self_iff_diag_compl_eq_zero (P : ProjValMeasure X H) {B : Set X}
    (hB : MeasurableSet B) (ψ : H) : P.proj B hB ψ = ψ ↔ P.diag ψ Bᶜ = 0 := by
  rw [P.diag_apply_eq_zero_iff hB.compl, P.proj_compl B hB, sub_apply,
    ContinuousLinearMap.id_apply, sub_eq_zero, eq_comm]

/-- Membership in the range of a spectral projection `P.proj B hB` is equivalent to being fixed by
`P.proj B hB`. -/
theorem mem_range_proj_iff (P : ProjValMeasure X H) {B : Set X} (hB : MeasurableSet B) (ψ : H) :
    ψ ∈ (P.proj B hB).range ↔ P.proj B hB ψ = ψ := by
  refine ⟨?_, fun h ↦ ⟨ψ, h⟩⟩; rintro ⟨φ, rfl⟩; exact P.proj_apply_proj B hB φ

/-- Restricting a diagonal scalar measure `P.diag ψ` to a measurable set `U` gives the diagonal
scalar measure at `P.proj U hU ψ`. -/
theorem restrict_diag_eq_diag_proj (P : ProjValMeasure X H) {U : Set X} (hU : MeasurableSet U)
    (ψ : H) : (P.diag ψ).restrict U = P.diag (P.proj U hU ψ) :=
  (P.diag_proj U hU ψ).symm

/-- On a `P`-cyclic set `S` (whose spectral projections span a dense subspace of `H`), a measurable
set `B` has vanishing spectral projection `P.proj B hB = 0` if and only if `P.diag v B = 0` for
every `v ∈ S`. -/
theorem proj_eq_zero_iff_forall_mem_diag_eq_zero (P : ProjValMeasure X H) {S : Set H}
    (hS : (Submodule.span ℂ
      {w : H | ∃ (B : Set X) (hB : MeasurableSet B) (v : H),
        v ∈ S ∧ w = P.proj B hB v}).topologicalClosure = ⊤)
    {B : Set X} (hB : MeasurableSet B) :
    P.proj B hB = 0 ↔ ∀ v ∈ S, P.diag v B = 0 := by
  refine ⟨fun h v _ ↦ by rw [P.diag_apply_eq_zero_iff hB, h, zero_apply], fun h ↦ ?_⟩
  have hker : (⊤ : Submodule ℂ H) ≤ (P.proj B hB).ker := by
    rw [← hS]
    refine Submodule.topologicalClosure_minimal _ (Submodule.span_le.2 ?_)
      (P.proj B hB).isClosed_ker
    rintro w ⟨B', hB', v, hvS, rfl⟩
    change P.proj B hB (P.proj B' hB' v) = 0
    rw [← mul_apply_eq_comp, P.proj_mul_comm B B' hB hB', mul_apply_eq_comp,
      (P.diag_apply_eq_zero_iff hB v).1 (h v hvS), map_zero]
  ext ψ; exact hker trivial

/-- Applying any bounded Borel spectral integral `P.integral f` to a vector `v ∈ S` produces a
vector in the closed linear span of `{P.proj B hB u | B measurable, u ∈ S}`. -/
theorem integral_apply_mem_topologicalClosure_span_proj (P : ProjValMeasure X H) {S : Set H}
    {v : H} (hv : v ∈ S) (f : BoundedBorelFunction X) :
    P.integral f v ∈ (Submodule.span ℂ
      {w : H | ∃ (B : Set X) (hB : MeasurableSet B) (u : H),
        u ∈ S ∧ w = P.proj B hB u}).topologicalClosure := by
  let L := Submodule.span ℂ
    {w : H | ∃ (B : Set X) (hB : MeasurableSet B) (u : H), u ∈ S ∧ w = P.proj B hB u}
  change P.integral f v ∈ L.topologicalClosure
  induction f using BoundedBorelFunction.denseRange_ofSimpleFunc.induction_on with
  | hp =>
    exact (Submodule.isClosed_topologicalClosure L).preimage
      ((ContinuousLinearMap.apply ℂ H v).continuous.comp P.continuous_integral)
  | ih s =>
    rw [P.integral_ofSimpleFunc, sum_apply]
    refine L.topologicalClosure.sum_mem fun c _ ↦ ?_
    rw [smul_apply]
    exact L.topologicalClosure.smul_mem c
      (L.le_topologicalClosure
        (Submodule.subset_span ⟨s ⁻¹' {c}, s.measurableSet_fiber c, v, hv, rfl⟩))

end GeneralPVM

/-! ### Spectral subspaces, orthogonal projections, and local purity
-/

section RealPVM

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The continuous spectral subspace `ℋ_c(P)` of a Borel projection-valued measure `P` on `ℝ`,
consisting of vectors whose diagonal scalar measure assigns zero mass to every singleton. -/
def continuousSubspace (P : ProjValMeasure ℝ H) : Submodule ℂ H where
  carrier := {ψ : H | ∀ x : ℝ, P.diag ψ {x} = 0}
  zero_mem' x := by simp
  add_mem' {ψ φ} hψ hφ x := P.diag_add_apply_eq_zero (measurableSet_singleton x) (hψ x) (hφ x)
  smul_mem' c {ψ} hψ x := P.diag_smul_apply_eq_zero (measurableSet_singleton x) c (hψ x)

/-- Carrier set of `P.continuousSubspace`. -/
theorem continuousSubspace_def (P : ProjValMeasure ℝ H) :
    (P.continuousSubspace : Set H) = {ψ : H | ∀ x : ℝ, P.diag ψ {x} = 0} := (rfl)

/-- Membership criterion for the continuous spectral subspace `P.continuousSubspace`. -/
@[simp, grind =] theorem mem_continuousSubspace_iff (P : ProjValMeasure ℝ H) (ψ : H) :
    ψ ∈ P.continuousSubspace ↔ ∀ x : ℝ, P.diag ψ {x} = 0 := (Iff.rfl)

/-- The pure-point spectral subspace `ℋ_pp(P)` of a Borel projection-valued measure `P` on `ℝ`,
consisting of vectors whose diagonal scalar measure vanishes outside its atom set. -/
def purePointSubspace (P : ProjValMeasure ℝ H) : Submodule ℂ H where
  carrier := {ψ : H | P.diag ψ (Measure.positiveSingletons (P.diag ψ))ᶜ = 0}
  zero_mem' := by simp
  add_mem' {ψ φ} hψ hφ := by
    let D := Measure.positiveSingletons (P.diag ψ) ∪ Measure.positiveSingletons (P.diag φ)
    have hDc : D.Countable :=
      (Measure.countable_positiveSingletons (P.diag ψ)).union
        (Measure.countable_positiveSingletons (P.diag φ))
    exact measure_compl_positiveSingletons_eq_zero_of_countable hDc
      (P.diag_add_apply_eq_zero hDc.measurableSet.compl
        (measure_mono_null (compl_subset_compl.2 subset_union_left) hψ)
        (measure_mono_null (compl_subset_compl.2 subset_union_right) hφ))
  smul_mem' c {ψ} hψ := by
    have hDc := Measure.countable_positiveSingletons (P.diag ψ)
    exact measure_compl_positiveSingletons_eq_zero_of_countable hDc
      (P.diag_smul_apply_eq_zero hDc.measurableSet.compl c hψ)

/-- Carrier set of `P.purePointSubspace`. -/
theorem purePointSubspace_def (P : ProjValMeasure ℝ H) :
    (P.purePointSubspace : Set H) =
      {ψ : H | P.diag ψ (Measure.positiveSingletons (P.diag ψ))ᶜ = 0} := (rfl)

/-- Membership criterion for the pure-point spectral subspace `P.purePointSubspace`. -/
@[simp, grind =] theorem mem_purePointSubspace_iff (P : ProjValMeasure ℝ H) (ψ : H) :
    ψ ∈ P.purePointSubspace ↔ P.diag ψ (Measure.positiveSingletons (P.diag ψ))ᶜ = 0 := (Iff.rfl)

/-- The absolutely continuous spectral subspace `ℋ_ac(P)` of a Borel projection-valued measure `P`
on `ℝ`, consisting of vectors whose diagonal scalar measure is absolutely continuous with respect
to Lebesgue measure `volume`. -/
def absolutelyContinuousSubspace (P : ProjValMeasure ℝ H) : Submodule ℂ H where
  carrier := {ψ : H | P.diag ψ ≪ volume}
  zero_mem' := by simp [Measure.AbsolutelyContinuous.zero]
  add_mem' {ψ φ} hψ hφ :=
    Measure.AbsolutelyContinuous.mk fun _ hs hsv ↦ P.diag_add_apply_eq_zero hs (hψ hsv) (hφ hsv)
  smul_mem' c {ψ} hψ :=
    Measure.AbsolutelyContinuous.mk fun _ hs hsv ↦ P.diag_smul_apply_eq_zero hs c (hψ hsv)

/-- Carrier set of `P.absolutelyContinuousSubspace`. -/
theorem absolutelyContinuousSubspace_def (P : ProjValMeasure ℝ H) :
    (P.absolutelyContinuousSubspace : Set H) = {ψ : H | P.diag ψ ≪ volume} := (rfl)

/-- Membership criterion for the absolutely continuous spectral subspace
`P.absolutelyContinuousSubspace`. -/
@[simp, grind =] theorem mem_absolutelyContinuousSubspace_iff (P : ProjValMeasure ℝ H) (ψ : H) :
    ψ ∈ P.absolutelyContinuousSubspace ↔ P.diag ψ ≪ volume := (Iff.rfl)

/-- The singular spectral subspace `ℋ_s(P)` of a Borel projection-valued measure `P` on `ℝ`,
consisting of vectors whose diagonal scalar measure is mutually singular with respect to Lebesgue
measure `volume`. -/
def singularSubspace (P : ProjValMeasure ℝ H) : Submodule ℂ H where
  carrier := {ψ : H | (P.diag ψ).MutuallySingular volume}
  zero_mem' := by simp
  add_mem' {ψ φ} hψ hφ := by
    refine ⟨hψ.nullSet ∩ hφ.nullSet, hψ.measurableSet_nullSet.inter hφ.measurableSet_nullSet,
      P.diag_add_apply_eq_zero (hψ.measurableSet_nullSet.inter hφ.measurableSet_nullSet)
        (measure_mono_null inter_subset_left hψ.measure_nullSet)
        (measure_mono_null inter_subset_right hφ.measure_nullSet), ?_⟩
    rw [compl_inter]; exact measure_union_null hψ.measure_compl_nullSet hφ.measure_compl_nullSet
  smul_mem' c {ψ} hψ :=
    ⟨hψ.nullSet, hψ.measurableSet_nullSet,
      P.diag_smul_apply_eq_zero hψ.measurableSet_nullSet c hψ.measure_nullSet,
      hψ.measure_compl_nullSet⟩

/-- Carrier set of `P.singularSubspace`. -/
theorem singularSubspace_def (P : ProjValMeasure ℝ H) :
    (P.singularSubspace : Set H) = {ψ : H | (P.diag ψ).MutuallySingular volume} := (rfl)

/-- Membership criterion for the singular spectral subspace `P.singularSubspace`. -/
@[simp, grind =] theorem mem_singularSubspace_iff (P : ProjValMeasure ℝ H) (ψ : H) :
    ψ ∈ P.singularSubspace ↔ (P.diag ψ).MutuallySingular volume := (Iff.rfl)

/-- The singular continuous spectral subspace `ℋ_sc(P) = ℋ_c(P) ⊓ ℋ_s(P)` of a Borel
projection-valued measure `P` on `ℝ`. -/
def singularContinuousSubspace (P : ProjValMeasure ℝ H) : Submodule ℂ H :=
  P.continuousSubspace ⊓ P.singularSubspace

/-- Definitional equality for `P.singularContinuousSubspace`. -/
theorem singularContinuousSubspace_def (P : ProjValMeasure ℝ H) :
    P.singularContinuousSubspace = P.continuousSubspace ⊓ P.singularSubspace := (rfl)

/-- Membership criterion for the singular continuous spectral subspace
`P.singularContinuousSubspace`. -/
@[simp, grind =] theorem mem_singularContinuousSubspace_iff (P : ProjValMeasure ℝ H) (ψ : H) :
    ψ ∈ P.singularContinuousSubspace ↔
      (∀ x : ℝ, P.diag ψ {x} = 0) ∧ (P.diag ψ).MutuallySingular volume := (Iff.rfl)

/-! ### Closedness of the five spectral subspaces and orthogonal projections -/

/-- A vector belongs to `P.continuousSubspace` if and only if every singleton spectral projection
annihilates it. -/
theorem mem_continuousSubspace_iff_proj_singleton (P : ProjValMeasure ℝ H) (ψ : H) :
    ψ ∈ P.continuousSubspace ↔ ∀ x : ℝ, P.proj {x} (measurableSet_singleton x) ψ = 0 := by
  simp only [mem_continuousSubspace_iff, P.diag_apply_eq_zero_iff (measurableSet_singleton _)]

/-- The continuous spectral subspace is the intersection of the kernels of all singleton spectral
projections. -/
theorem continuousSubspace_eq_iInf_ker (P : ProjValMeasure ℝ H) :
    P.continuousSubspace = ⨅ x : ℝ, (P.proj {x} (measurableSet_singleton x)).ker := by
  ext ψ; rw [P.mem_continuousSubspace_iff_proj_singleton, Submodule.mem_iInf]; rfl

/-- The continuous spectral subspace `P.continuousSubspace` is closed in `H`. -/
instance isClosed_continuousSubspace (P : ProjValMeasure ℝ H) :
    IsClosed (P.continuousSubspace : Set H) := by
  have hset : (P.continuousSubspace : Set H) =
      ⋂ x : ℝ, ((P.proj {x} (measurableSet_singleton x)).ker : Set H) := by
    ext ψ; rw [SetLike.mem_coe, P.mem_continuousSubspace_iff_proj_singleton, mem_iInter]; rfl
  rw [hset]; exact isClosed_iInter fun x ↦ (P.proj {x} (measurableSet_singleton x)).isClosed_ker

/-- The pure-point spectral subspace `P.purePointSubspace` is closed in `H`. -/
instance isClosed_purePointSubspace (P : ProjValMeasure ℝ H) :
    IsClosed (P.purePointSubspace : Set H) := by
  refine IsSeqClosed.isClosed fun u ψ hu hlim ↦ ?_
  let D : Set ℝ := ⋃ n : ℕ, Measure.positiveSingletons (P.diag (u n))
  have hDc : D.Countable :=
    countable_iUnion fun n ↦ Measure.countable_positiveSingletons (P.diag (u n))
  have hDm : MeasurableSet D := hDc.measurableSet
  have hu0 (n : ℕ) : P.proj Dᶜ hDm.compl (u n) = 0 :=
    (P.diag_apply_eq_zero_iff hDm.compl _).1
      (measure_mono_null (compl_subset_compl.2 (subset_iUnion _ n)) (hu n))
  have hψ0 : P.proj Dᶜ hDm.compl ψ = 0 :=
    tendsto_nhds_unique (((P.proj Dᶜ hDm.compl).continuous.tendsto ψ).comp hlim)
      (by simp [Function.comp_def, hu0])
  exact measure_compl_positiveSingletons_eq_zero_of_countable hDc
    ((P.diag_apply_eq_zero_iff hDm.compl ψ).2 hψ0)

/-- The absolutely continuous spectral subspace `P.absolutelyContinuousSubspace` is closed. -/
instance isClosed_absolutelyContinuousSubspace (P : ProjValMeasure ℝ H) :
    IsClosed (P.absolutelyContinuousSubspace : Set H) := by
  have hset : (P.absolutelyContinuousSubspace : Set H) =
      ⋂ (B : Set ℝ) (hB : MeasurableSet B) (_ : volume B = 0), ((P.proj B hB).ker : Set H) := by
    ext ψ
    simp only [SetLike.mem_coe, mem_absolutelyContinuousSubspace_iff, mem_iInter]
    exact ⟨fun h B hB hvol ↦ (P.diag_apply_eq_zero_iff hB ψ).1 (h hvol),
      fun h ↦ Measure.AbsolutelyContinuous.mk fun B hB hvol ↦
        (P.diag_apply_eq_zero_iff hB ψ).2 (h B hB hvol)⟩
  rw [hset]
  exact isClosed_iInter fun B ↦ isClosed_iInter fun hB ↦ isClosed_iInter fun _ ↦
    (P.proj B hB).isClosed_ker

/-- The singular spectral subspace `P.singularSubspace` is closed in `H`. -/
instance isClosed_singularSubspace (P : ProjValMeasure ℝ H) :
    IsClosed (P.singularSubspace : Set H) := by
  refine IsSeqClosed.isClosed fun u ψ hu hlim ↦ ?_
  let S : Set ℝ := ⋂ n : ℕ, (hu n).nullSet
  have hSm : MeasurableSet S := MeasurableSet.iInter fun n ↦ (hu n).measurableSet_nullSet
  have hu0 (n : ℕ) : P.proj S hSm (u n) = 0 :=
    (P.diag_apply_eq_zero_iff hSm _).1
      (measure_mono_null (iInter_subset _ n) (hu n).measure_nullSet)
  have hψ0 : P.proj S hSm ψ = 0 :=
    tendsto_nhds_unique (((P.proj S hSm).continuous.tendsto ψ).comp hlim)
      (by simp [Function.comp_def, hu0])
  refine ⟨S, hSm, (P.diag_apply_eq_zero_iff hSm ψ).2 hψ0, ?_⟩
  rw [compl_iInter]; exact measure_iUnion_null fun n ↦ (hu n).measure_compl_nullSet

/-- The singular continuous spectral subspace `P.singularContinuousSubspace` is closed in `H`. -/
instance isClosed_singularContinuousSubspace (P : ProjValMeasure ℝ H) :
    IsClosed (P.singularContinuousSubspace : Set H) :=
  P.isClosed_continuousSubspace.inter P.isClosed_singularSubspace

/-- Orthogonal projection onto the absolutely continuous spectral subspace `ℋ_ac(P)`. -/
def acProjection (P : ProjValMeasure ℝ H) : H →L[ℂ] H :=
  P.absolutelyContinuousSubspace.starProjection

/-- Definitional equality for `P.acProjection`. -/
theorem acProjection_def (P : ProjValMeasure ℝ H) :
    P.acProjection = P.absolutelyContinuousSubspace.starProjection := (rfl)

/-- For every `ψ : H`, `P.acProjection ψ` belongs to `P.absolutelyContinuousSubspace`. -/
theorem acProjection_apply_mem (P : ProjValMeasure ℝ H) (ψ : H) :
    P.acProjection ψ ∈ P.absolutelyContinuousSubspace := Submodule.starProjection_apply_mem _ ψ

/-- A vector is fixed by `P.acProjection` if and only if it belongs to
`P.absolutelyContinuousSubspace`. -/
@[simp] theorem acProjection_eq_self_iff (P : ProjValMeasure ℝ H) (ψ : H) :
    P.acProjection ψ = ψ ↔ ψ ∈ P.absolutelyContinuousSubspace :=
  Submodule.starProjection_eq_self_iff

/-- Orthogonal projection onto the singular continuous spectral subspace `ℋ_sc(P)`. -/
def scProjection (P : ProjValMeasure ℝ H) : H →L[ℂ] H :=
  P.singularContinuousSubspace.starProjection

/-- Definitional equality for `P.scProjection`. -/
theorem scProjection_def (P : ProjValMeasure ℝ H) :
    P.scProjection = P.singularContinuousSubspace.starProjection := (rfl)

/-- For every `ψ : H`, `P.scProjection ψ` belongs to `P.singularContinuousSubspace`. -/
theorem scProjection_apply_mem (P : ProjValMeasure ℝ H) (ψ : H) :
    P.scProjection ψ ∈ P.singularContinuousSubspace := Submodule.starProjection_apply_mem _ ψ

/-- A vector is fixed by `P.scProjection` if and only if it belongs to
`P.singularContinuousSubspace`. -/
@[simp] theorem scProjection_eq_self_iff (P : ProjValMeasure ℝ H) (ψ : H) :
    P.scProjection ψ = ψ ↔ ψ ∈ P.singularContinuousSubspace := Submodule.starProjection_eq_self_iff

/-- Orthogonal projection onto the pure-point spectral subspace `ℋ_pp(P)`. -/
def ppProjection (P : ProjValMeasure ℝ H) : H →L[ℂ] H := P.purePointSubspace.starProjection

/-- Definitional equality for `P.ppProjection`. -/
theorem ppProjection_def (P : ProjValMeasure ℝ H) :
    P.ppProjection = P.purePointSubspace.starProjection := (rfl)

/-- For every `ψ : H`, `P.ppProjection ψ` belongs to `P.purePointSubspace`. -/
theorem ppProjection_apply_mem (P : ProjValMeasure ℝ H) (ψ : H) :
    P.ppProjection ψ ∈ P.purePointSubspace := Submodule.starProjection_apply_mem _ ψ

/-- A vector is fixed by `P.ppProjection` if and only if it belongs to `P.purePointSubspace`. -/
@[simp] theorem ppProjection_eq_self_iff (P : ProjValMeasure ℝ H) (ψ : H) :
    P.ppProjection ψ = ψ ↔ ψ ∈ P.purePointSubspace := Submodule.starProjection_eq_self_iff

/-- A Borel projection-valued measure `P` on `ℝ` is purely absolutely continuous on `U` if the
restriction of every diagonal scalar measure to `U` is absolutely continuous with respect to
Lebesgue measure `volume`. -/
def IsPurelyAbsolutelyContinuousOn (P : ProjValMeasure ℝ H) (U : Set ℝ) : Prop :=
  ∀ ψ : H, (P.diag ψ).restrict U ≪ volume

/-- Definitional equality for `P.IsPurelyAbsolutelyContinuousOn U`. -/
theorem isPurelyAbsolutelyContinuousOn_def (P : ProjValMeasure ℝ H) (U : Set ℝ) :
    P.IsPurelyAbsolutelyContinuousOn U = ∀ ψ : H, (P.diag ψ).restrict U ≪ volume := (rfl)

/-- Characterization of `P.IsPurelyAbsolutelyContinuousOn U` in terms of restricted diagonal
measures. -/
@[simp, grind =] theorem isPurelyAbsolutelyContinuousOn_iff (P : ProjValMeasure ℝ H) (U : Set ℝ) :
    P.IsPurelyAbsolutelyContinuousOn U ↔ ∀ ψ : H, (P.diag ψ).restrict U ≪ volume := (Iff.rfl)

/-- A Borel projection-valued measure `P` on `ℝ` is purely atomic on `U` if the restriction of
every diagonal scalar measure to `U` vanishes outside its set of positive-mass singletons. -/
def IsPurelyAtomicOn (P : ProjValMeasure ℝ H) (U : Set ℝ) : Prop :=
  ∀ ψ : H, ((P.diag ψ).restrict U) (Measure.positiveSingletons ((P.diag ψ).restrict U))ᶜ = 0

/-- Definitional equality for `P.IsPurelyAtomicOn U`. -/
theorem isPurelyAtomicOn_def (P : ProjValMeasure ℝ H) (U : Set ℝ) :
    P.IsPurelyAtomicOn U = ∀ ψ : H,
      ((P.diag ψ).restrict U) (Measure.positiveSingletons ((P.diag ψ).restrict U))ᶜ = 0 := (rfl)

/-- Characterization of `P.IsPurelyAtomicOn U` in terms of restricted diagonal measures. -/
@[simp, grind =] theorem isPurelyAtomicOn_iff (P : ProjValMeasure ℝ H) (U : Set ℝ) :
    P.IsPurelyAtomicOn U ↔ ∀ ψ : H,
      ((P.diag ψ).restrict U) (Measure.positiveSingletons ((P.diag ψ).restrict U))ᶜ = 0 := (Iff.rfl)

end RealPVM

end TauCeti.ProjValMeasure
