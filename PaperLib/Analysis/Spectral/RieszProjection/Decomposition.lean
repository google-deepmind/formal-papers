module

public import PaperLib.Analysis.Spectral.RieszProjection.Basic
public import TauCeti.Topology.Algebra.Module.LinearPMap.Restrict
import TauCeti.Analysis.Contour.Cycle.Grid

/-!
# Riesz Spectral Decomposition Theorem for Closed Operators

Building on `PaperLib.Analysis.Spectral.RieszProjection.Basic`, this module establishes the
Riesz spectral decomposition theorem for a closed operator `A : E →ₗ.[ℂ] E` on a complex Banach
space `E` along a compact clopen spectral component `W ⊆ A.spectrum` isolated by a spectral cycle
`C`: the range `M` and kernel `N` of `P = A.rieszProjection C` are complementary closed
`A`-invariant subspaces (`E = M ⊕ N`), `M ⊆ A.domain`, `A` restricts to a bounded linear operator
`A_M : M →L[ℂ] M` with `spectrum ℂ A_M = W`, and `A` restricts to a closed partial linear map
`A_N : N →ₗ.[ℂ] N` with `A_N.spectrum = A.spectrum \ W`.

## Main declarations

* `LinearPMap.isClosed_range_rieszProjection`, `LinearPMap.isClosed_ker_rieszProjection`,
  `LinearPMap.isCompl_range_ker_rieszProjection`, `LinearPMap.range_rieszProjection_le_domain`:
  direct-sum splitting `E = M ⊕ N` into closed subspaces with `M ⊆ A.domain`.
* `LinearPMap.spectralPartOnRange`, `LinearPMap.coe_spectralPartOnRange_apply`: bounded
  restriction `A_M : M →L[ℂ] M` agreeing with `A` on `M`.
* `LinearPMap.isInvariant_ker_rieszProjection`, `LinearPMap.spectralPartOnKer`,
  `LinearPMap.isClosed_spectralPartOnKer`: closed restriction `A_N : N →ₗ.[ℂ] N`.
* `LinearPMap.spectrum_spectralPartOnRange`, `LinearPMap.spectrum_toPMap_spectralPartOnRange`,
  `LinearPMap.spectrum_spectralPartOnKer`: `σ(A_M) = W` and `σ(A_N) = σ(A) \ W`.
* `LinearPMap.rieszProjection_ne_zero_of_nonempty`: non-vanishing of `P` for nonempty `W`.
-/

public section

noncomputable section

open Complex Metric Set Topology TauCeti.Contour
open scoped Real

namespace LinearPMap

section SpectralDecomposition

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- For any cycle `C`, the kernel of `A.rieszProjection C` is closed. -/
theorem isClosed_ker_rieszProjection (A : E →ₗ.[ℂ] E) (C : Cycle) :
    _root_.IsClosed (LinearMap.ker (A.rieszProjection C).toLinearMap : Set E) :=
  (A.rieszProjection C).isClosed_ker

variable [CompleteSpace E]

/-- For a spectral cycle `C`, the range of `A.rieszProjection C` is closed. -/
theorem isClosed_range_rieszProjection {A : E →ₗ.[ℂ] E} {W : Set ℂ} {C : Cycle}
    (hC : A.IsSpectralCycle W C) :
    _root_.IsClosed (LinearMap.range (A.rieszProjection C).toLinearMap : Set E) := by
  have heq : (LinearMap.range (A.rieszProjection C).toLinearMap : Set E) =
      {x : E | A.rieszProjection C x = x} := by
    ext x
    constructor
    · rintro ⟨y, rfl⟩
      exact rieszProjection_apply_idem hC y
    · intro hx
      exact ⟨x, hx⟩
  rw [heq]
  exact isClosed_eq (A.rieszProjection C).continuous continuous_id

/-- **Direct-sum decomposition `E = M ⊕ N`.** The range and kernel of a Riesz projection are
complementary closed subspaces of `E`. -/
theorem isCompl_range_ker_rieszProjection {A : E →ₗ.[ℂ] E} {W : Set ℂ} {C : Cycle}
    (hC : A.IsSpectralCycle W C) :
    IsCompl (LinearMap.range (A.rieszProjection C).toLinearMap)
      (LinearMap.ker (A.rieszProjection C).toLinearMap) := by
  refine ⟨?_, ?_⟩
  · rw [Submodule.disjoint_def]
    rintro x ⟨y, rfl⟩ hx
    change A.rieszProjection C (A.rieszProjection C y) = 0 at hx
    rwa [rieszProjection_apply_idem hC] at hx
  · rw [codisjoint_iff, eq_top_iff]
    intro x _
    have hsplit : x = A.rieszProjection C x + (x - A.rieszProjection C x) := by abel
    rw [hsplit]
    refine Submodule.add_mem_sup ⟨x, rfl⟩ ?_
    change A.rieszProjection C (x - A.rieszProjection C x) = 0
    rw [(A.rieszProjection C).map_sub, rieszProjection_apply_idem hC, sub_self]

/-- The range of `A.rieszProjection C` is contained in `A.domain`. -/
theorem range_rieszProjection_le_domain {A : E →ₗ.[ℂ] E} {W : Set ℂ} {C : Cycle}
    (hC : A.IsSpectralCycle W C) :
    LinearMap.range (A.rieszProjection C).toLinearMap ≤ A.domain := by
  rintro x ⟨y, rfl⟩
  exact rieszProjection_mem_domain hC.isIn_resolventSet y

/-- The operator `A.rieszIntegral id C` maps into the range of `A.rieszProjection C`. -/
private theorem rieszIntegral_id_mem_range_rieszProjection {A : E →ₗ.[ℂ] E} {W : Set ℂ}
    {C : Cycle} (hC : A.IsSpectralCycle W C) (x : E) :
    A.rieszIntegral id C x ∈ LinearMap.range (A.rieszProjection C).toLinearMap := by
  have hmul : A.rieszProjection C * A.rieszIntegral id C = A.rieszIntegral id C := by
    simpa only [rieszProjection_def, one_mul] using
      rieszIntegral_mul_rieszIntegral isOpen_univ (differentiableOn_const 1) differentiableOn_id hC
        (Cycle.isIn_iff.mpr (subset_univ _)) (Cycle.isNullHomologous_univ _)
  exact ⟨A.rieszIntegral id C x, DFunLike.congr_fun hmul x⟩

/-- The **bounded part of `A` on the spectral subspace `M = range P`**, defined as the restriction
of `A.rieszIntegral id C` to `M`. -/
def spectralPartOnRange {A : E →ₗ.[ℂ] E} {W : Set ℂ} {C : Cycle}
    (hC : A.IsSpectralCycle W C) :
    LinearMap.range (A.rieszProjection C).toLinearMap →L[ℂ]
      LinearMap.range (A.rieszProjection C).toLinearMap :=
  ((A.rieszIntegral id C).comp
    (LinearMap.range (A.rieszProjection C).toLinearMap).subtypeL).codRestrict
      (LinearMap.range (A.rieszProjection C).toLinearMap)
      fun y ↦ rieszIntegral_id_mem_range_rieszProjection hC (y : E)

/-- Unfolding lemma for `LinearPMap.spectralPartOnRange`. -/
theorem spectralPartOnRange_def {A : E →ₗ.[ℂ] E} {W : Set ℂ} {C : Cycle}
    (hC : A.IsSpectralCycle W C) (y : LinearMap.range (A.rieszProjection C).toLinearMap) :
    (spectralPartOnRange hC y : E) = A.rieszIntegral id C (y : E) := by
  rw [spectralPartOnRange]
  rfl

/-- `spectralPartOnRange hC` agrees with `A` on `M = range P`. -/
@[simp]
theorem coe_spectralPartOnRange_apply {A : E →ₗ.[ℂ] E} {W : Set ℂ} {C : Cycle}
    (hC : A.IsSpectralCycle W C) (y : LinearMap.range (A.rieszProjection C).toLinearMap) :
    (spectralPartOnRange hC y : E) =
        A ⟨(y : E), range_rieszProjection_le_domain hC y.property⟩ := by
  obtain ⟨z, hz⟩ := y.property
  have hyP : A.rieszProjection C (y : E) = (y : E) := by
    have hz' : A.rieszProjection C z = (y : E) := hz
    rw [← hz', rieszProjection_apply_idem hC]
  have hEq : (⟨A.rieszProjection C (y : E),
      rieszProjection_mem_domain hC.isIn_resolventSet (y : E)⟩ : A.domain) =
      ⟨(y : E), range_rieszProjection_le_domain hC y.property⟩ :=
    Subtype.ext hyP
  rw [spectralPartOnRange_def, ← apply_rieszProjection hC.isIn_resolventSet (y : E), hEq]

/-- The kernel `N = ker P` of the Riesz projection is invariant under `A`. -/
theorem isInvariant_ker_rieszProjection {A : E →ₗ.[ℂ] E} {C : Cycle}
    (hC : C.IsIn A.continuousResolventSet) :
    A.IsInvariant (LinearMap.ker (A.rieszProjection C).toLinearMap) := by
  rw [isInvariant_iff]
  intro x hx
  change A.rieszProjection C (A x) = 0
  rw [rieszProjection_apply_comm hC x]
  have hx0 : (⟨A.rieszProjection C (x : E),
      rieszProjection_mem_domain hC (x : E)⟩ : A.domain) = 0 :=
    Subtype.ext hx
  rw [hx0, map_zero]

/-- The **closed part of `A` on the complementary subspace `N = ker P`**, defined via
`LinearPMap.restrict`. -/
def spectralPartOnKer {A : E →ₗ.[ℂ] E} {C : Cycle} (hC : C.IsIn A.continuousResolventSet) :
    LinearMap.ker (A.rieszProjection C).toLinearMap →ₗ.[ℂ]
      LinearMap.ker (A.rieszProjection C).toLinearMap :=
  A.restrict (isInvariant_ker_rieszProjection hC).apply_mem

/-- Unfolding lemma for `LinearPMap.spectralPartOnKer`. -/
theorem spectralPartOnKer_def {A : E →ₗ.[ℂ] E} {C : Cycle}
    (hC : C.IsIn A.continuousResolventSet) :
    spectralPartOnKer hC = A.restrict (isInvariant_ker_rieszProjection hC).apply_mem := by
  rw [spectralPartOnKer]

/-- Membership in the domain of `spectralPartOnKer hC`. -/
@[simp]
theorem mem_spectralPartOnKer_domain {A : E →ₗ.[ℂ] E} {C : Cycle}
    (hC : C.IsIn A.continuousResolventSet)
    {x : LinearMap.ker (A.rieszProjection C).toLinearMap} :
    x ∈ (spectralPartOnKer hC).domain ↔ (x : E) ∈ A.domain := by
  rw [spectralPartOnKer_def, mem_restrict_domain]

/-- Action of `spectralPartOnKer hC` in the ambient space `E`. -/
@[simp]
theorem coe_spectralPartOnKer_apply {A : E →ₗ.[ℂ] E} {C : Cycle}
    (hC : C.IsIn A.continuousResolventSet)
    (x : (spectralPartOnKer hC).domain) :
    ((spectralPartOnKer hC x : LinearMap.ker (A.rieszProjection C).toLinearMap) : E) =
      A ⟨((x : LinearMap.ker (A.rieszProjection C).toLinearMap) : E),
        (mem_spectralPartOnKer_domain hC).1 x.property⟩ := by
  unfold spectralPartOnKer
  exact coe_restrict_apply (isInvariant_ker_rieszProjection hC).apply_mem x

/-- The restriction of a closed operator `A` to `N = ker P` is closed. -/
theorem isClosed_spectralPartOnKer {A : E →ₗ.[ℂ] E} (hA : A.IsClosed) {C : Cycle}
    (hC : C.IsIn A.continuousResolventSet) :
    (spectralPartOnKer hC).IsClosed :=
  hA.restrict (isInvariant_ker_rieszProjection hC).apply_mem

/-- For `z ∈ A.continuousResolventSet`, the resolvent of `A` maps `M = range P` into itself and
inverts `z • 1 - A_M`. -/
theorem mem_resolventSet_spectralPartOnRange_of_mem {A : E →ₗ.[ℂ] E} {W : Set ℂ} {C : Cycle}
    (hC : A.IsSpectralCycle W C) {z : ℂ} (hz : z ∈ A.continuousResolventSet) :
    z ∈ _root_.resolventSet ℂ (spectralPartOnRange hC) := by
  let M := LinearMap.range (A.rieszProjection C).toLinearMap
  let R_M : M →L[ℂ] M :=
    ((A.resolvent z).comp M.subtypeL).codRestrict M fun y ↦ by
      obtain ⟨u, hu⟩ := y.property
      refine ⟨A.resolvent z u, ?_⟩
      change (A.rieszProjection C * A.resolvent z) u = A.resolvent z (y : E)
      rw [rieszProjection_comm_resolvent hC.isIn_resolventSet hz]
      exact congrArg (A.resolvent z) hu
  have hright : (algebraMap ℂ (M →L[ℂ] M) z - spectralPartOnRange hC) * R_M = 1 := by
    ext y
    change z • A.resolvent z (y : E) - (spectralPartOnRange hC (R_M y) : E) = (y : E)
    rw [coe_spectralPartOnRange_apply]
    exact smul_sub_apply_resolvent hz (y : E)
  have hleft : R_M * (algebraMap ℂ (M →L[ℂ] M) z - spectralPartOnRange hC) = 1 := by
    ext y
    change A.resolvent z (z • (y : E) - (spectralPartOnRange hC y : E)) = (y : E)
    rw [coe_spectralPartOnRange_apply]
    exact resolvent_smul_sub_apply hz ⟨(y : E), range_rieszProjection_le_domain hC y.property⟩
  exact _root_.spectrum.mem_resolventSet_of_left_right_inverse hright hleft

/-- For `z ∈ A.continuousResolventSet`, the resolvent of `A` restricts to a continuous resolvent
of `A_N` on `N = ker P`. -/
theorem isResolventAt_spectralPartOnKer_of_mem {A : E →ₗ.[ℂ] E} {C : Cycle}
    (hC : C.IsIn A.continuousResolventSet) {z : ℂ} (hz : z ∈ A.continuousResolventSet) :
    IsResolventAt (spectralPartOnKer hC) z
      (((A.resolvent z).comp
        (LinearMap.ker (A.rieszProjection C).toLinearMap).subtypeL).codRestrict
          (LinearMap.ker (A.rieszProjection C).toLinearMap) fun y ↦ by
            change (A.rieszProjection C * A.resolvent z) (y : E) = 0
            rw [rieszProjection_comm_resolvent hC hz]
            change A.resolvent z (A.rieszProjection C (y : E)) = 0
            rw [show A.rieszProjection C (y : E) = 0 from y.property,
              (A.resolvent z).map_zero]) where
  mem_domain y := (mem_spectralPartOnKer_domain hC).mpr (resolvent_mem_domain hz (y : E))
  smul_sub_apply y := Subtype.ext <| by
    change z • A.resolvent z (y : E) -
      ((spectralPartOnKer hC ⟨_, _⟩ : LinearMap.ker (A.rieszProjection C).toLinearMap) : E) =
      (y : E)
    rw [coe_spectralPartOnKer_apply]
    exact smul_sub_apply_resolvent hz (y : E)
  apply_smul_sub x := Subtype.ext <| by
    change A.resolvent z (z • ((x : LinearMap.ker (A.rieszProjection C).toLinearMap) : E) -
      ((spectralPartOnKer hC x : LinearMap.ker (A.rieszProjection C).toLinearMap) : E)) =
      ((x : LinearMap.ker (A.rieszProjection C).toLinearMap) : E)
    rw [coe_spectralPartOnKer_apply]
    exact resolvent_smul_sub_apply hz ⟨((x : LinearMap.ker (A.rieszProjection C).toLinearMap) : E),
      (mem_spectralPartOnKer_domain hC).1 x.property⟩

/-- For `z ∈ A.continuousResolventSet`, the resolvent of `A_N` agrees with `A.resolvent z` on
`N = ker P`. -/
theorem coe_resolvent_spectralPartOnKer_apply {A : E →ₗ.[ℂ] E} {C : Cycle}
    (hC : C.IsIn A.continuousResolventSet) {z : ℂ} (hz : z ∈ A.continuousResolventSet)
    (y : LinearMap.ker (A.rieszProjection C).toLinearMap) :
    ((spectralPartOnKer hC).resolvent z y : E) = A.resolvent z (y : E) := by
  rw [resolvent_eq_of_isResolventAt (isResolventAt_spectralPartOnKer_of_mem hC hz)]
  rfl

/-- If `z` lies in the resolvent sets of both `A_M` and `A_N`, then
`z ∈ A.continuousResolventSet`. -/
theorem mem_resolventSet_of_mem_range_ker {A : E →ₗ.[ℂ] E} {W : Set ℂ} {C : Cycle}
    (hC : A.IsSpectralCycle W C) {z : ℂ}
    (hM : z ∈ _root_.resolventSet ℂ (spectralPartOnRange hC))
    (hN : z ∈ (spectralPartOnKer hC.isIn_resolventSet).continuousResolventSet) :
    z ∈ A.continuousResolventSet := by
  let P := A.rieszProjection C
  let M := LinearMap.range P.toLinearMap
  let N := LinearMap.ker P.toLinearMap
  let P_M : E →L[ℂ] M := P.codRestrict M fun x ↦ ⟨x, rfl⟩
  let Q_N : E →L[ℂ] N := (1 - P).codRestrict N fun x ↦ by
    change P (x - P x) = 0
    rw [P.map_sub, rieszProjection_apply_idem hC, sub_self]
  have hMres := IsUnit.isResolventAt_toPMap_top hM
  let R_M : M →L[ℂ] M := ((hM.unit⁻¹ : (M →L[ℂ] M)ˣ) : M →L[ℂ] M)
  let R_N : N →L[ℂ] N := (spectralPartOnKer hC.isIn_resolventSet).resolvent z
  let R : E →L[ℂ] E := M.subtypeL ∘L R_M ∘L P_M + N.subtypeL ∘L R_N ∘L Q_N
  have hRM_right : ∀ u : M, z • (R_M u : E) - (spectralPartOnRange hC (R_M u) : E) = (u : E) :=
    fun u ↦ congrArg Subtype.val (hMres.smul_sub_apply u)
  have hRM_left : ∀ u : M, R_M (z • u - spectralPartOnRange hC u) = u :=
    fun u ↦ hMres.apply_smul_sub ⟨u, Submodule.mem_top⟩
  refine IsResolventAt.mem_continuousResolventSet (R := R) ⟨fun y ↦ ?_, fun y ↦ ?_, fun x ↦ ?_⟩
  · exact A.domain.add_mem (range_rieszProjection_le_domain hC (R_M (P_M y)).property)
      ((mem_spectralPartOnKer_domain hC.isIn_resolventSet).1 (resolvent_mem_domain hN (Q_N y)))
  · have hmem1 : (R_M (P_M y) : E) ∈ A.domain :=
      range_rieszProjection_le_domain hC (R_M (P_M y)).property
    have hmem2 : (R_N (Q_N y) : E) ∈ A.domain :=
      (mem_spectralPartOnKer_domain hC.isIn_resolventSet).1 (resolvent_mem_domain hN (Q_N y))
    have hsum : (⟨R y, A.domain.add_mem hmem1 hmem2⟩ : A.domain) =
        ⟨(R_M (P_M y) : E), hmem1⟩ + ⟨(R_N (Q_N y) : E), hmem2⟩ := rfl
    rw [hsum, map_add]
    have hA1 : A ⟨(R_M (P_M y) : E), hmem1⟩ = (spectralPartOnRange hC (R_M (P_M y)) : E) :=
      (coe_spectralPartOnRange_apply hC (R_M (P_M y))).symm
    have hN_eq : z • (R_N (Q_N y) : E) - A ⟨(R_N (Q_N y) : E), hmem2⟩ = (Q_N y : E) := by
      have h := congrArg Subtype.val (smul_sub_apply_resolvent hN (Q_N y))
      change z • (R_N (Q_N y) : E) -
          ((spectralPartOnKer hC.isIn_resolventSet
            ⟨R_N (Q_N y), resolvent_mem_domain hN (Q_N y)⟩ : N) : E) = (Q_N y : E) at h
      rw [coe_spectralPartOnKer_apply] at h
      exact h
    have hy_split : (P_M y : E) + (Q_N y : E) = y := by
      change P y + (y - P y) = y
      abel
    calc z • R y - (A ⟨(R_M (P_M y) : E), hmem1⟩ + A ⟨(R_N (Q_N y) : E), hmem2⟩)
        = (z • (R_M (P_M y) : E) - (spectralPartOnRange hC (R_M (P_M y)) : E)) +
          (z • (R_N (Q_N y) : E) - A ⟨(R_N (Q_N y) : E), hmem2⟩) := by
          rw [hA1]
          change z • ((R_M (P_M y) : E) + (R_N (Q_N y) : E)) - _ = _
          rw [smul_add]
          abel
      _ = (P_M y : E) + (Q_N y : E) := by rw [hRM_right (P_M y), hN_eq]
      _ = y := hy_split
  · have hPx_dom : P (x : E) ∈ A.domain := rieszProjection_mem_domain hC.isIn_resolventSet (x : E)
    have hQx_dom : (Q_N (x : E) : E) ∈ A.domain := A.domain.sub_mem x.property hPx_dom
    have hPM_eq : P_M (z • (x : E) - A x) =
        z • P_M (x : E) - spectralPartOnRange hC (P_M (x : E)) := by
      apply Subtype.ext
      change P (z • (x : E) - A x) = z • P (x : E) - (spectralPartOnRange hC (P_M (x : E)) : E)
      rw [P.map_sub, P.map_smul, rieszProjection_apply_comm hC.isIn_resolventSet x,
        coe_spectralPartOnRange_apply]
      rfl
    have hQN_eq : Q_N (z • (x : E) - A x) =
        z • Q_N (x : E) - spectralPartOnKer hC.isIn_resolventSet
          ⟨Q_N (x : E), (mem_spectralPartOnKer_domain hC.isIn_resolventSet).2 hQx_dom⟩ := by
      apply Subtype.ext
      change (z • (x : E) - A x) - P (z • (x : E) - A x) =
        z • ((x : E) - P (x : E)) -
          ((spectralPartOnKer hC.isIn_resolventSet ⟨Q_N (x : E), _⟩ : N) : E)
      rw [coe_spectralPartOnKer_apply]
      have hsub_dom : (⟨((⟨Q_N (x : E),
          (mem_spectralPartOnKer_domain hC.isIn_resolventSet).2 hQx_dom⟩ :
            (spectralPartOnKer hC.isIn_resolventSet).domain).val : E), hQx_dom⟩ : A.domain) =
          x - ⟨P (x : E), hPx_dom⟩ := rfl
      rw [hsub_dom, map_sub, P.map_sub, P.map_smul,
        rieszProjection_apply_comm hC.isIn_resolventSet x, smul_sub]
      abel
    have hRN_eq : R_N (Q_N (z • (x : E) - A x)) = Q_N (x : E) := by
      rw [hQN_eq]
      exact resolvent_smul_sub_apply hN
        ⟨Q_N (x : E), (mem_spectralPartOnKer_domain hC.isIn_resolventSet).2 hQx_dom⟩
    change (R_M (P_M (z • (x : E) - A x)) : E) + (R_N (Q_N (z • (x : E) - A x)) : E) = (x : E)
    rw [hPM_eq, hRM_left, hRN_eq]
    change P (x : E) + ((x : E) - P (x : E)) = (x : E)
    abel

/-- Every point outside `W` lies in the resolvent set of the bounded part `A_M`. -/
private theorem mem_resolventSet_spectralPartOnRange_of_notMem {A : E →ₗ.[ℂ] E} {W : Set ℂ}
    {C : Cycle} (hC : A.IsSpectralCycle W C) {z : ℂ} (hz : z ∉ W) :
    z ∈ _root_.resolventSet ℂ (spectralPartOnRange hC) := by
  let P := A.rieszProjection C
  let M := LinearMap.range P.toLinearMap
  set G := (A.spectrum \ W)ᶜ ∩ ({z} : Set ℂ)ᶜ
  have hG : IsOpen G := hC.isClosed_sdiff.isOpen_compl.inter isClosed_singleton.isOpen_compl
  have hWG : W ⊆ G := fun s hs ↦ ⟨fun h ↦ h.2 hs, fun h ↦ hz (mem_singleton_iff.mp h ▸ hs)⟩
  obtain ⟨Γ, hΓ, hnΓ, hwΓ⟩ := hC.isCompact.exists_cycle_windingNumber_eq_one hG hWG
  have hscΓ : A.IsSpectralCycle W Γ :=
    { isIn_resolventSet := Cycle.isIn_iff.mpr fun s hs ↦ by
        have hs' := Cycle.isIn_iff.mp hΓ hs
        exact not_not.mp ((mem_spectrum_iff A s).not.mp fun hA ↦ hs'.1.1 ⟨hA, hs'.2⟩)
      subset_spectrum := hC.subset_spectrum
      isCompact := hC.isCompact
      isClosed_sdiff := hC.isClosed_sdiff
      windingNumber_eq_one := hwΓ
      windingNumber_eq_zero := fun s hs ↦ Cycle.isNullHomologous_iff.mp hnΓ s (fun h ↦ h.1 hs) }
  have hP_eq : A.rieszProjection Γ = P := rieszProjection_eq_of_isSpectralCycle hscΓ hC
  have hz_not_tr : z ∉ Cycle.trace Γ := fun hztr ↦
    (Cycle.isIn_iff.mp hΓ hztr).1.2 (mem_singleton z)
  have hsub_ne : ∀ s ∈ Cycle.trace Γ, z - s ≠ 0 := fun s hs ↦
    sub_ne_zero.mpr fun h ↦ hz_not_tr (h ▸ hs)
  let ψ : ℂ → ℂ := fun s ↦ (z - s)⁻¹
  have hψ_diff : DifferentiableOn ℂ ψ G :=
    (differentiableOn_const z |>.sub differentiableOn_id).inv fun s hs ↦
      sub_ne_zero.mpr fun h ↦ hs.2 (mem_singleton_iff.mpr h.symm)
  have hψ_cont : ContinuousOn ψ (Cycle.trace Γ) :=
    hψ_diff.continuousOn.mono fun s hs ↦ (Cycle.isIn_iff.mp hΓ hs).1
  let S : E →L[ℂ] E := A.rieszIntegral ψ Γ
  have hPS : P * S = S := by
    rw [← hP_eq, rieszProjection_def]
    simpa only [one_mul] using rieszIntegral_mul_rieszIntegral hG (differentiableOn_const 1)
      hψ_diff hscΓ (Cycle.isIn_iff.mpr fun s hs ↦ (Cycle.isIn_iff.mp hΓ hs).1) hnΓ
  let S_M : M →L[ℂ] M := (S.comp M.subtypeL).codRestrict M fun y ↦ ⟨S (y : E),
    DFunLike.congr_fun hPS (y : E)⟩
  have hwind_z : Cycle.windingNumber z Γ = 0 :=
    Cycle.isNullHomologous_iff.mp hnΓ z (fun h ↦ h.2 (mem_singleton z))
  have hint_ψ : Cycle.integral ψ Γ = 0 := by
    have hcongr : Cycle.integral ψ Γ = -Cycle.integral (fun s ↦ (s - z)⁻¹) Γ := by
      rw [← neg_one_smul ℂ, ← Cycle.integral_smul]
      refine Cycle.integral_congr fun s _ ↦ ?_
      dsimp only [ψ]
      rw [← neg_sub s z, inv_neg, neg_one_smul]
    have hwn := Cycle.windingNumber_eq_integral_of_not_mem_trace Γ hz_not_tr
    rw [hwind_z] at hwn
    have h2pi : (2 * (Real.pi : ℂ) * Complex.I)⁻¹ ≠ 0 :=
      inv_ne_zero (by simp [Real.pi_ne_zero, Complex.I_ne_zero])
    have h0 : Cycle.integral (fun s ↦ (s - z)⁻¹) Γ = 0 :=
      (mul_eq_zero.mp hwn.symm).resolve_left h2pi
    rw [hcongr, h0, neg_zero]
  have hkey : ∀ x : E,
      z • S x - A ⟨S x, rieszIntegral_mem_domain hscΓ.isIn_resolventSet hψ_cont x⟩ = P x :=
    fun x ↦ by
      rw [apply_rieszIntegral hscΓ.isIn_resolventSet hψ_cont x, hint_ψ, mul_zero, zero_smul,
        sub_zero]
      have hsub_eq : z • S x - A.rieszIntegral (fun s ↦ s * ψ s) Γ x =
          A.rieszIntegral (fun s ↦ (z - s) * ψ s) Γ x := by
        have h1 : A.rieszIntegral (fun s ↦ z * ψ s) Γ x = z • S x := by
          rw [rieszIntegral_const_smul]; rfl
        have hcont1 : ContinuousOn (fun s ↦ z * ψ s) (Cycle.trace Γ) :=
          continuousOn_const.mul hψ_cont
        have hcont2 : ContinuousOn (fun s ↦ s * ψ s) (Cycle.trace Γ) :=
          continuousOn_id.mul hψ_cont
        rw [← h1, ← _root_.sub_apply, ← rieszIntegral_sub hscΓ.isIn_resolventSet hcont1 hcont2]
        exact DFunLike.congr_fun (rieszIntegral_congr fun s _ ↦ by ring) x
      rw [hsub_eq, ← hP_eq, rieszProjection_def]
      exact DFunLike.congr_fun (rieszIntegral_congr fun s hs ↦ mul_inv_cancel₀ (hsub_ne s hs)) x
  have hright : (algebraMap ℂ (M →L[ℂ] M) z - spectralPartOnRange hC) * S_M = 1 := by
    ext y
    change z • S (y : E) - (spectralPartOnRange hC (S_M y) : E) = (y : E)
    rw [coe_spectralPartOnRange_apply]
    change z • S (y : E) - A ⟨S (y : E), _⟩ = (y : E)
    rw [hkey (y : E)]
    obtain ⟨u, hu⟩ := y.property
    have hu' : P u = (y : E) := hu
    rw [← hu', rieszProjection_apply_idem hC]
  have hleft : S_M * (algebraMap ℂ (M →L[ℂ] M) z - spectralPartOnRange hC) = 1 := by
    ext y
    change S (z • (y : E) - (spectralPartOnRange hC y : E)) = (y : E)
    rw [coe_spectralPartOnRange_apply, S.map_sub, S.map_smul,
      rieszIntegral_apply_comm hscΓ.isIn_resolventSet hψ_cont
        ⟨(y : E), range_rieszProjection_le_domain hC y.property⟩, hkey (y : E)]
    obtain ⟨u, hu⟩ := y.property
    have hu' : P u = (y : E) := hu
    rw [← hu', rieszProjection_apply_idem hC]
  exact _root_.spectrum.mem_resolventSet_of_left_right_inverse hright hleft

/-- Every point of `W` lies in the resolvent set of the complementary part `A_N`. -/
private theorem mem_resolventSet_spectralPartOnKer_of_mem {A : E →ₗ.[ℂ] E} {W : Set ℂ}
    {C : Cycle} (hC : A.IsSpectralCycle W C) {z : ℂ} (hz : z ∈ W) :
    z ∈ (spectralPartOnKer hC.isIn_resolventSet).continuousResolventSet := by
  let P := A.rieszProjection C
  let N := LinearMap.ker P.toLinearMap
  have hz_not_tr : z ∉ Cycle.trace C := fun hztr ↦
    (mem_spectrum_iff A z).mp (hC.subset_spectrum hz) (Cycle.isIn_iff.mp hC.isIn_resolventSet hztr)
  have hsub_ne : ∀ s ∈ Cycle.trace C, s - z ≠ 0 := fun s hs ↦
    sub_ne_zero.mpr fun h ↦ hz_not_tr (h ▸ hs)
  let ψ : ℂ → ℂ := fun s ↦ (s - z)⁻¹
  have hψ_cont : ContinuousOn ψ (Cycle.trace C) :=
    (continuousOn_id.sub continuousOn_const).inv₀ hsub_ne
  let T : E →L[ℂ] E := A.rieszIntegral ψ C
  have hPT : P * T = T * P := by
    dsimp only [P, T]
    rw [rieszProjection_def]
    exact rieszIntegral_comm_rieszIntegral hC.isIn_resolventSet continuousOn_const
      hC.isIn_resolventSet hψ_cont
  let T_N : N →L[ℂ] N := (T.comp N.subtypeL).codRestrict N fun y ↦ by
    change (P * T) (y : E) = 0
    rw [hPT]
    change T (P (y : E)) = 0
    rw [show P (y : E) = 0 from y.property, T.map_zero]
  have hint_ψ : (2 * (Real.pi : ℂ) * Complex.I)⁻¹ * Cycle.integral ψ C = 1 := by
    rw [← Cycle.windingNumber_eq_integral_of_not_mem_trace C hz_not_tr,
      hC.windingNumber_eq_one z hz]
  have hkey : ∀ x : E,
      z • T x - A ⟨T x, rieszIntegral_mem_domain hC.isIn_resolventSet hψ_cont x⟩ = x - P x :=
    fun x ↦ by
      rw [apply_rieszIntegral hC.isIn_resolventSet hψ_cont x, hint_ψ, one_smul]
      have hsub_eq : z • T x - A.rieszIntegral (fun s ↦ s * ψ s) C x = -P x := by
        have h1 : A.rieszIntegral (fun s ↦ z * ψ s) C x = z • T x := by
          rw [rieszIntegral_const_smul]; rfl
        have hcont1 : ContinuousOn (fun s ↦ z * ψ s) (Cycle.trace C) :=
          continuousOn_const.mul hψ_cont
        have hcont2 : ContinuousOn (fun s ↦ s * ψ s) (Cycle.trace C) :=
          continuousOn_id.mul hψ_cont
        rw [← h1, ← _root_.sub_apply, ← rieszIntegral_sub hC.isIn_resolventSet hcont1 hcont2]
        have hcongr : A.rieszIntegral (fun s ↦ z * ψ s - s * ψ s) C = (-1 : ℂ) • P := by
          dsimp only [P]
          rw [rieszProjection_def, ← rieszIntegral_const_smul]
          refine rieszIntegral_congr fun s hs ↦ ?_
          have hne := hsub_ne s hs
          calc z * (s - z)⁻¹ - s * (s - z)⁻¹ = -(s - z) * (s - z)⁻¹ := by ring
            _ = -1 * 1 := by rw [neg_mul, mul_inv_cancel₀ hne, mul_one]
        rw [hcongr]
        simp
      calc z • T x - (A.rieszIntegral (fun s ↦ s * ψ s) C x - x)
          = (z • T x - A.rieszIntegral (fun s ↦ s * ψ s) C x) + x := by abel
        _ = -P x + x := by rw [hsub_eq]
        _ = x - P x := by abel
  refine IsResolventAt.mem_continuousResolventSet (R := T_N) ⟨fun y ↦ ?_, fun y ↦ ?_, fun x ↦ ?_⟩
  · exact (mem_spectralPartOnKer_domain hC.isIn_resolventSet).2
      (rieszIntegral_mem_domain hC.isIn_resolventSet hψ_cont (y : E))
  · refine Subtype.ext ?_
    change z • T (y : E) - ((spectralPartOnKer hC.isIn_resolventSet ⟨T_N y, _⟩ : N) : E) = (y : E)
    rw [coe_spectralPartOnKer_apply]
    have hy := hkey (y : E)
    rw [show P (y : E) = 0 from y.property, sub_zero] at hy
    exact hy
  · refine Subtype.ext ?_
    have hxdom : ((x : N) : E) ∈ A.domain :=
      (mem_spectralPartOnKer_domain hC.isIn_resolventSet).1 x.property
    change T (z • ((x : N) : E) - ((spectralPartOnKer hC.isIn_resolventSet x : N) : E)) =
      ((x : N) : E)
    rw [coe_spectralPartOnKer_apply, T.map_sub, T.map_smul,
      rieszIntegral_apply_comm hC.isIn_resolventSet hψ_cont ⟨_, hxdom⟩, hkey _,
      show P ((x : N) : E) = 0 from x.val.property, sub_zero]

/-- **Spectral Decomposition Theorem (bounded part).** The spectrum of the bounded restriction
`A_M = spectralPartOnRange hC` equals `W`. -/
theorem spectrum_spectralPartOnRange {A : E →ₗ.[ℂ] E} {W : Set ℂ} {C : Cycle}
    (hC : A.IsSpectralCycle W C) :
    _root_.spectrum ℂ (spectralPartOnRange hC) = W := by
  ext z
  constructor
  · intro hz
    by_contra hzW
    exact hz (mem_resolventSet_spectralPartOnRange_of_notMem hC hzW)
  · intro hzW hzres
    have hzA := mem_resolventSet_of_mem_range_ker hC hzres
      (mem_resolventSet_spectralPartOnKer_of_mem hC hzW)
    exact (mem_spectrum_iff A z).mp (hC.subset_spectrum hzW) hzA

/-- The partial-map spectrum of `A_M` equals `W`. -/
theorem spectrum_toPMap_spectralPartOnRange {A : E →ₗ.[ℂ] E} {W : Set ℂ} {C : Cycle}
    (hC : A.IsSpectralCycle W C) :
    ((spectralPartOnRange hC).toLinearMap.toPMap ⊤).spectrum = W := by
  rw [ContinuousLinearMap.spectrum_toPMap_top, spectrum_spectralPartOnRange hC]

/-- **Spectral Decomposition Theorem (closed complementary part).** The spectrum of the closed
restriction `A_N = spectralPartOnKer hC.isIn_resolventSet` equals `A.spectrum \ W`. -/
theorem spectrum_spectralPartOnKer {A : E →ₗ.[ℂ] E} {W : Set ℂ} {C : Cycle}
    (hC : A.IsSpectralCycle W C) :
    (spectralPartOnKer hC.isIn_resolventSet).spectrum = A.spectrum \ W := by
  ext z
  constructor
  · intro hz
    rw [mem_spectrum_iff] at hz
    have hzA : z ∈ A.spectrum := by
      rw [mem_spectrum_iff]
      intro hzres
      have hres := isResolventAt_spectralPartOnKer_of_mem hC.isIn_resolventSet hzres
      exact hz hres.mem_continuousResolventSet
    refine ⟨hzA, fun hzW ↦ hz (mem_resolventSet_spectralPartOnKer_of_mem hC hzW)⟩
  · rintro ⟨hzA, hzW⟩
    rw [mem_spectrum_iff] at hzA ⊢
    intro hzN
    exact hzA (mem_resolventSet_of_mem_range_ker hC
      (mem_resolventSet_spectralPartOnRange_of_notMem hC hzW) hzN)

/-- A Riesz projection associated with a nonempty compact spectral component `W` is nonzero. -/
theorem rieszProjection_ne_zero_of_nonempty {A : E →ₗ.[ℂ] E} {W : Set ℂ} {C : Cycle}
    (hC : A.IsSpectralCycle W C) (hW : W.Nonempty) :
    A.rieszProjection C ≠ 0 := by
  intro h0
  obtain ⟨z, hz⟩ := hW
  have hz_spec : z ∈ _root_.spectrum ℂ (spectralPartOnRange hC) := by
    rwa [spectrum_spectralPartOnRange hC]
  have hsub : Subsingleton (LinearMap.range (A.rieszProjection C).toLinearMap) := by
    refine ⟨fun a b ↦ Subtype.ext ?_⟩
    obtain ⟨u, hu⟩ := a.property
    obtain ⟨v, hv⟩ := b.property
    have hu' : A.rieszProjection C u = (a : E) := hu
    have hv' : A.rieszProjection C v = (b : E) := hv
    rw [← hu', ← hv', h0]
    simp
  have hunit : IsUnit (algebraMap ℂ _ z - spectralPartOnRange hC) :=
    _root_.spectrum.mem_resolventSet_of_left_right_inverse (b := 0) (c := 0)
      (ContinuousLinearMap.ext fun _ ↦ Subsingleton.elim _ _)
      (ContinuousLinearMap.ext fun _ ↦ Subsingleton.elim _ _)
  exact hz_spec hunit

end SpectralDecomposition

end LinearPMap

end
