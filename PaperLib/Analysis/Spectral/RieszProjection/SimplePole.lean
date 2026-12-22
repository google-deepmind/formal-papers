module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Meromorphic.Order
public import PaperLib.Analysis.Spectral.RieszProjection.Decomposition
import Mathlib.Analysis.Analytic.Linear

/-!
# Isolated Spectral Points, Simple Spectral Poles, and Residue Calculus

Building on `PaperLib.Analysis.Spectral.RieszProjection.Decomposition`, this module develops
the canonical Riesz projection `A.pointRieszProjection s₀` and simple-pole predicate
`A.IsSimpleSpectralPole s₀` at an isolated spectral point `s₀` of a closed linear operator
`A : E →ₗ.[ℂ] E` on a complex Banach space `E`.

At a simple spectral pole `s₀` (Riesz index `ν(s₀) = 1`), the resolvent admits the local Laurent
decomposition `A.resolvent z = (z - s₀)⁻¹ • A.pointRieszProjection s₀ + H z` with `H` analytic on
an isolating ball `Metric.ball s₀ r`, so `A.resolvent` is meromorphic at `s₀` of exact order `-1`.
Consequently, the Dunford–Riesz contour integral evaluates to `φ s₀ • A.pointRieszProjection s₀`
for a single simple pole and to `∑ s ∈ W, φ s • A.pointRieszProjection s` for any finite set of
simple spectral poles enclosed by a spectral cycle (including rectangle contours).

Concrete positive and negative witnesses on `EuclideanSpace ℂ (Fin 2)` (a diagonal operator with
distinct eigenvalues and a nilpotent `2 × 2` Jordan block) are included at the end of the file.

## Main declarations

* `LinearPMap.IsIsolatedSpectralPoint`, `LinearPMap.pointRieszProjection`,
  `LinearPMap.pointRieszProjection_eq_rieszProjection`,
  `LinearPMap.pointRieszProjection_eq_circleCycle`: isolated spectral points and radius-independent
  canonical point Riesz projections.
* `LinearPMap.IsSimpleSpectralPole`,
  `LinearPMap.isSimpleSpectralPole_iff_spectralPartOnRange_eq_smul`,
  `LinearPMap.isSimpleSpectralPole_iff_range_eq_eigenspace`: characterization of simple spectral
  poles (`ν(s₀) = 1`, equivalently `A_M = s₀ • 1` or `range P_{s₀} = ker(s₀ • I - A)`).
* `LinearPMap.exists_analyticOnNhd_resolvent_eq_simplePole`,
  `LinearPMap.meromorphicAt_resolvent_of_isSimpleSpectralPole`,
  `LinearPMap.meromorphicOn_resolvent_of_forall_isSimpleSpectralPole`,
  `LinearPMap.meromorphicOrderAt_resolvent_of_isSimpleSpectralPole`: simple-pole resolvent
  decomposition and exact meromorphic order `-1`.
* `LinearPMap.rieszIntegral_eq_smul_pointRieszProjection`,
  `LinearPMap.rieszIntegral_eq_sum_pointRieszProjection`,
  `LinearPMap.rieszIntegral_rectPolygon_eq_sum_pointRieszProjection`: residue evaluation of
  Dunford–Riesz contour integrals at simple spectral poles.
* `LinearPMap.diagTwoOp`, `LinearPMap.jordanTwoOp`,
  `LinearPMap.pointRieszProjection_diagTwoOp_left`,
  `LinearPMap.isSimpleSpectralPole_diagTwoOp_left`,
  `LinearPMap.not_isSimpleSpectralPole_jordanTwoOp_zero`: concrete witnesses on
  `EuclideanSpace ℂ (Fin 2)`.
-/

public section

noncomputable section

open Complex MeasureTheory Metric Set Topology TauCeti.Contour
open scoped Interval Real

namespace LinearPMap

/-! ## Isolated spectral points and simple-pole functional calculus -/

section SimplePole

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- A scalar `s₀ : ℂ` is an **isolated spectral point** of `A` if there exists `r > 0` such that
`Metric.ball s₀ r ∩ A.spectrum = {s₀}`. -/
def IsIsolatedSpectralPoint (A : E →ₗ.[ℂ] E) (s₀ : ℂ) : Prop :=
  ∃ r > 0, Metric.ball s₀ r ∩ A.spectrum = {s₀}

/-- Unfolding lemma for `LinearPMap.IsIsolatedSpectralPoint`. -/
theorem isIsolatedSpectralPoint_iff {A : E →ₗ.[ℂ] E} {s₀ : ℂ} :
    A.IsIsolatedSpectralPoint s₀ ↔ ∃ r > 0, Metric.ball s₀ r ∩ A.spectrum = {s₀} :=
  Iff.rfl

/-- An isolated spectral point lies in `A.spectrum`. -/
theorem IsIsolatedSpectralPoint.mem_spectrum {A : E →ₗ.[ℂ] E} {s₀ : ℂ}
    (h : A.IsIsolatedSpectralPoint s₀) : s₀ ∈ A.spectrum := by
  obtain ⟨r, _, hr⟩ := h
  have : s₀ ∈ Metric.ball s₀ r ∩ A.spectrum := hr.symm ▸ mem_singleton s₀
  exact this.2

/-- The **canonical point Riesz projection** of `A` at an isolated spectral point `s₀`, defined via
an isolating circle and proven independent of radius and choice of isolating cycle in
`LinearPMap.pointRieszProjection_eq_rieszProjection`. Outside isolated spectral points it defaults
to `0`. -/
def pointRieszProjection (A : E →ₗ.[ℂ] E) (s₀ : ℂ) : E →L[ℂ] E := by
  classical
  exact if h : A.IsIsolatedSpectralPoint s₀ then
    A.rieszProjection (circleCycle s₀ ((isIsolatedSpectralPoint_iff.mp h).choose / 2))
  else 0

/-- Unfolding lemma for `LinearPMap.pointRieszProjection`. -/
theorem pointRieszProjection_def (A : E →ₗ.[ℂ] E) (s₀ : ℂ) :
    A.pointRieszProjection s₀ =
      @dite _ (A.IsIsolatedSpectralPoint s₀) (Classical.propDecidable _)
        (fun h ↦ A.rieszProjection (circleCycle s₀ ((isIsolatedSpectralPoint_iff.mp h).choose / 2)))
        (fun _ ↦ 0) := by
  rw [pointRieszProjection]

/-- An isolated spectral point `s₀` is a **simple spectral pole** of `A` (Riesz index `ν(s₀) = 1`)
if `A` acts as scalar multiplication by `s₀` on the range of its point Riesz projection
`A.pointRieszProjection s₀`. -/
structure IsSimpleSpectralPole (A : E →ₗ.[ℂ] E) (s₀ : ℂ) : Prop where
  /-- `s₀` is an isolated point of `A.spectrum`. -/
  isIsolated : A.IsIsolatedSpectralPoint s₀
  /-- `A` acts as `s₀ • I` on the range of `A.pointRieszProjection s₀`. -/
  mem_graph : ∀ x : E,
    (A.pointRieszProjection s₀ x, s₀ • A.pointRieszProjection s₀ x) ∈ A.graph

/-- Unfolding lemma for `LinearPMap.IsSimpleSpectralPole`. -/
theorem isSimpleSpectralPole_iff {A : E →ₗ.[ℂ] E} {s₀ : ℂ} :
    A.IsSimpleSpectralPole s₀ ↔
      A.IsIsolatedSpectralPoint s₀ ∧
        ∀ x : E, (A.pointRieszProjection s₀ x, s₀ • A.pointRieszProjection s₀ x) ∈ A.graph :=
  ⟨fun h ↦ ⟨h.isIsolated, h.mem_graph⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, h2⟩⟩

variable [CompleteSpace E]

/-- Every isolated spectral point admits an isolating circle spectral cycle. -/
theorem IsIsolatedSpectralPoint.exists_isSpectralCycle {A : E →ₗ.[ℂ] E} {s₀ : ℂ}
    (h : A.IsIsolatedSpectralPoint s₀) :
    ∃ C : Cycle, A.IsSpectralCycle {s₀} C := by
  obtain ⟨r, hr, hiso⟩ := h
  exact ⟨circleCycle s₀ (r / 2), isSpectralCycle_circleCycle hiso (half_pos hr) (half_lt_self hr)⟩

/-- **Cycle independence of `pointRieszProjection`.** For any spectral cycle `C` isolating `{s₀}`,
`A.pointRieszProjection s₀ = A.rieszProjection C`. -/
theorem pointRieszProjection_eq_rieszProjection {A : E →ₗ.[ℂ] E} {s₀ : ℂ} {C : Cycle}
    (hiso : A.IsIsolatedSpectralPoint s₀) (hC : A.IsSpectralCycle {s₀} C) :
    A.pointRieszProjection s₀ = A.rieszProjection C := by
  classical
  rw [pointRieszProjection_def, dite_eq_left hiso]
  obtain ⟨hr, hball⟩ := (isIsolatedSpectralPoint_iff.mp hiso).choose_spec
  exact rieszProjection_eq_of_isSpectralCycle
    (isSpectralCycle_circleCycle hball (half_pos hr) (half_lt_self hr)) hC

/-- **Radius independence of `pointRieszProjection`.** For any isolating ball `ball s₀ r` and any
`0 < ρ < r`, `A.pointRieszProjection s₀ = A.rieszProjection (circleCycle s₀ ρ)`. -/
theorem pointRieszProjection_eq_circleCycle {A : E →ₗ.[ℂ] E} {s₀ : ℂ} {r ρ : ℝ}
    (hball : Metric.ball s₀ r ∩ A.spectrum = {s₀}) (hρ0 : 0 < ρ) (hρr : ρ < r) :
    A.pointRieszProjection s₀ = A.rieszProjection (circleCycle s₀ ρ) :=
  pointRieszProjection_eq_rieszProjection ⟨r, hρ0.trans hρr, hball⟩
    (isSpectralCycle_circleCycle hball hρ0 hρr)

/-- The point Riesz projection at an isolated spectral point is idempotent. -/
theorem pointRieszProjection_mul_self {A : E →ₗ.[ℂ] E} {s₀ : ℂ}
    (hiso : A.IsIsolatedSpectralPoint s₀) :
    A.pointRieszProjection s₀ * A.pointRieszProjection s₀ = A.pointRieszProjection s₀ := by
  obtain ⟨C, hC⟩ := hiso.exists_isSpectralCycle
  rw [pointRieszProjection_eq_rieszProjection hiso hC]
  exact rieszProjection_mul_self hC

/-- The point Riesz projection at an isolated spectral point is nonzero. -/
theorem pointRieszProjection_ne_zero {A : E →ₗ.[ℂ] E} {s₀ : ℂ}
    (hiso : A.IsIsolatedSpectralPoint s₀) :
    A.pointRieszProjection s₀ ≠ 0 := by
  obtain ⟨C, hC⟩ := hiso.exists_isSpectralCycle
  rw [pointRieszProjection_eq_rieszProjection hiso hC]
  exact rieszProjection_ne_zero_of_nonempty hC (singleton_nonempty s₀)

/-- The point Riesz projection at an isolated spectral point maps into `A.domain`. -/
theorem pointRieszProjection_mem_domain {A : E →ₗ.[ℂ] E} {s₀ : ℂ}
    (hiso : A.IsIsolatedSpectralPoint s₀) (x : E) :
    A.pointRieszProjection s₀ x ∈ A.domain := by
  obtain ⟨C, hC⟩ := hiso.exists_isSpectralCycle
  rw [pointRieszProjection_eq_rieszProjection hiso hC]
  exact rieszProjection_mem_domain hC.isIn_resolventSet x

/-- Action of `A` on the point Riesz projection at a simple spectral pole:
`A (P_{s₀} x) = s₀ • P_{s₀} x`. -/
theorem IsSimpleSpectralPole.apply_pointRieszProjection {A : E →ₗ.[ℂ] E} {s₀ : ℂ}
    (hsp : A.IsSimpleSpectralPole s₀) (x : E) :
    A ⟨A.pointRieszProjection s₀ x, pointRieszProjection_mem_domain hsp.isIsolated x⟩ =
      s₀ • A.pointRieszProjection s₀ x :=
  ((image_iff _).2 (hsp.mem_graph x)).symm

/-- For an isolated spectral point `s₀` and isolating cycle `C`, `s₀` is a simple spectral pole
if and only if the bounded spectral part `A_M = spectralPartOnRange hC` equals `s₀ • 1`. -/
theorem isSimpleSpectralPole_iff_spectralPartOnRange_eq_smul {A : E →ₗ.[ℂ] E} {s₀ : ℂ} {C : Cycle}
    (hiso : A.IsIsolatedSpectralPoint s₀) (hC : A.IsSpectralCycle {s₀} C) :
    A.IsSimpleSpectralPole s₀ ↔ spectralPartOnRange hC = s₀ • (1 : _ →L[ℂ] _) := by
  have hP : A.pointRieszProjection s₀ = A.rieszProjection C :=
    pointRieszProjection_eq_rieszProjection hiso hC
  let M := LinearMap.range (A.rieszProjection C).toLinearMap
  constructor
  · intro hsp
    ext y
    change (spectralPartOnRange hC y : E) = s₀ • (y : E)
    rw [coe_spectralPartOnRange_apply]
    obtain ⟨u, hu⟩ := y.property
    have hu' : A.pointRieszProjection s₀ u = (y : E) := by simpa [hP] using hu
    have hdom : (⟨(y : E), range_rieszProjection_le_domain hC y.property⟩ : A.domain) =
        ⟨A.pointRieszProjection s₀ u, pointRieszProjection_mem_domain hiso u⟩ :=
      Subtype.ext hu'.symm
    rw [hdom, hsp.apply_pointRieszProjection u, hu']
  · intro hAM
    refine ⟨hiso, fun x ↦ ?_⟩
    rw [hP]
    let y : M := ⟨A.rieszProjection C x, ⟨x, rfl⟩⟩
    have hval := congrArg (fun T : M →L[ℂ] M ↦ (T y : E)) hAM
    rw [coe_spectralPartOnRange_apply] at hval
    simp only [_root_.smul_apply, one_apply_eq_self, SetLike.val_smul, y] at hval
    rw [← hval]
    exact A.mem_graph ⟨A.rieszProjection C x, rieszProjection_mem_domain hC.isIn_resolventSet x⟩

/-- Every eigenvector of `A` with isolated eigenvalue `s₀` lies in the range of
`A.pointRieszProjection s₀`. -/
theorem eigenspace_subset_range_pointRieszProjection {A : E →ₗ.[ℂ] E} {s₀ : ℂ}
    (hiso : A.IsIsolatedSpectralPoint s₀) {x : A.domain} (hx : A x = s₀ • (x : E)) :
    (x : E) ∈ LinearMap.range (A.pointRieszProjection s₀).toLinearMap := by
  obtain ⟨C, hC⟩ := hiso.exists_isSpectralCycle
  rw [pointRieszProjection_eq_rieszProjection hiso hC]
  let P := A.rieszProjection C
  let N := LinearMap.ker P.toLinearMap
  have hy_ker : (x : E) - P (x : E) ∈ N := by
    change P ((x : E) - P (x : E)) = 0
    rw [P.map_sub, rieszProjection_apply_idem hC, sub_self]
  have hy_dom : (x : E) - P (x : E) ∈ A.domain :=
    A.domain.sub_mem x.property (rieszProjection_mem_domain hC.isIn_resolventSet (x : E))
  let y : (spectralPartOnKer hC.isIn_resolventSet).domain :=
    ⟨⟨(x : E) - P (x : E), hy_ker⟩, (mem_spectralPartOnKer_domain hC.isIn_resolventSet).2 hy_dom⟩
  have hAy : spectralPartOnKer hC.isIn_resolventSet y = s₀ • (y : N) := by
    apply Subtype.ext
    rw [coe_spectralPartOnKer_apply]
    have hsub_dom : (⟨((y : N) : E), hy_dom⟩ : A.domain) =
        x - ⟨P (x : E), rieszProjection_mem_domain hC.isIn_resolventSet (x : E)⟩ := rfl
    change A ⟨((y : N) : E), hy_dom⟩ = s₀ • ((x : E) - P (x : E))
    rw [hsub_dom, map_sub, ← rieszProjection_apply_comm hC.isIn_resolventSet x, hx, P.map_smul,
      smul_sub]
  have hs₀N : s₀ ∈ (spectralPartOnKer hC.isIn_resolventSet).continuousResolventSet := by
    by_contra hnot
    have hspec : s₀ ∈ (spectralPartOnKer hC.isIn_resolventSet).spectrum :=
      (mem_spectrum_iff _ _).mpr hnot
    rw [spectrum_spectralPartOnKer hC] at hspec
    exact hspec.2 (mem_singleton s₀)
  have hy0 : y = 0 := eq_zero_of_apply_eq_smul hs₀N y hAy
  have hdiff0 : (x : E) - P (x : E) = 0 :=
    congrArg (fun u : (spectralPartOnKer hC.isIn_resolventSet).domain ↦ ((u : N) : E)) hy0
  exact ⟨(x : E), (sub_eq_zero.mp hdiff0).symm⟩

/-- **Range–eigenspace characterization of simple spectral poles.** At an isolated spectral point
`s₀`, `A.IsSimpleSpectralPole s₀` holds if and only if the range of `A.pointRieszProjection s₀`
equals the eigenspace `ker (s₀ • I - A)`. -/
theorem isSimpleSpectralPole_iff_range_eq_eigenspace {A : E →ₗ.[ℂ] E} {s₀ : ℂ}
    (hiso : A.IsIsolatedSpectralPoint s₀) :
    A.IsSimpleSpectralPole s₀ ↔
      LinearMap.range (A.pointRieszProjection s₀).toLinearMap =
        Submodule.map A.domain.subtype (LinearMap.ker (s₀ • A.domain.subtype - A.toFun)) := by
  constructor
  · intro hsp
    ext x
    constructor
    · rintro ⟨u, rfl⟩
      refine ⟨⟨A.pointRieszProjection s₀ u, pointRieszProjection_mem_domain hiso u⟩, ?_, rfl⟩
      rw [SetLike.mem_coe, LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply,
        Submodule.coe_subtype]
      exact sub_eq_zero.mpr (hsp.apply_pointRieszProjection u).symm
    · rintro ⟨u, hu, rfl⟩
      rw [SetLike.mem_coe, LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply,
        Submodule.coe_subtype, sub_eq_zero] at hu
      exact eigenspace_subset_range_pointRieszProjection hiso hu.symm
  · intro hEq
    refine ⟨hiso, fun x ↦ ?_⟩
    have hmem : A.pointRieszProjection s₀ x ∈
        Submodule.map A.domain.subtype (LinearMap.ker (s₀ • A.domain.subtype - A.toFun)) :=
      hEq ▸ ⟨x, rfl⟩
    obtain ⟨u, hu, hux⟩ := hmem
    rw [SetLike.mem_coe, LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply,
      Submodule.coe_subtype, sub_eq_zero] at hu
    have hux' : (u : E) = A.pointRieszProjection s₀ x := hux
    rw [← hux', hu]
    exact A.mem_graph u

/-- **Simple-Pole Resolvent Theorem.** If `s₀` is a simple spectral pole of `A` isolated in
`Metric.ball s₀ r`, then there exists an operator-valued function `H : ℂ → E →L[ℂ] E` analytic on
`Metric.ball s₀ r` such that for every `z ∈ Metric.ball s₀ r \ {s₀}`,
`A.resolvent z = (z - s₀)⁻¹ • A.pointRieszProjection s₀ + H z`. -/
theorem exists_analyticOnNhd_resolvent_eq_simplePole {A : E →ₗ.[ℂ] E} {s₀ : ℂ} {r : ℝ}
    (hsp : A.IsSimpleSpectralPole s₀) (hr : 0 < r)
    (hiso : Metric.ball s₀ r ∩ A.spectrum = {s₀}) :
    ∃ H : ℂ → E →L[ℂ] E, AnalyticOnNhd ℂ H (Metric.ball s₀ r) ∧
      ∀ z ∈ Metric.ball s₀ r \ {s₀},
        A.resolvent z = (z - s₀)⁻¹ • A.pointRieszProjection s₀ + H z := by
  let C := circleCycle s₀ (r / 2)
  have hC : A.IsSpectralCycle {s₀} C :=
    isSpectralCycle_circleCycle hiso (half_pos hr) (half_lt_self hr)
  have hP_eq : A.pointRieszProjection s₀ = A.rieszProjection C :=
    pointRieszProjection_eq_rieszProjection hsp.isIsolated hC
  let P := A.rieszProjection C
  let N := LinearMap.ker P.toLinearMap
  have : CompleteSpace N := (isClosed_ker_rieszProjection A C).completeSpace_coe
  let Q_N : E →L[ℂ] N := (1 - P).codRestrict N fun x ↦ by
    change P (x - P x) = 0
    rw [P.map_sub, rieszProjection_apply_idem hC, sub_self]
  let Φ : (N →L[ℂ] N) →L[ℂ] (E →L[ℂ] E) :=
    (ContinuousLinearMap.compL ℂ E N E N.subtypeL).comp
      ((ContinuousLinearMap.compL ℂ E N N).flip Q_N)
  let H : ℂ → E →L[ℂ] E := fun z ↦ Φ ((spectralPartOnKer hC.isIn_resolventSet).resolvent z)
  have hball_sub :
      Metric.ball s₀ r ⊆ (spectralPartOnKer hC.isIn_resolventSet).continuousResolventSet := by
    intro z hz
    by_contra hnot
    have hzspec : z ∈ (spectralPartOnKer hC.isIn_resolventSet).spectrum :=
      (mem_spectrum_iff _ _).mpr hnot
    rw [spectrum_spectralPartOnKer hC] at hzspec
    exact hzspec.2 (hiso ▸ ⟨hz, hzspec.1⟩)
  refine ⟨H, fun z hz ↦ (Φ.analyticAt _).comp
    ((spectralPartOnKer hC.isIn_resolventSet).analyticOnNhd_resolvent z (hball_sub hz)),
    fun z hz ↦ ?_⟩
  have hzR : z ∈ A.continuousResolventSet := by
    by_contra hnot
    have hzA : z ∈ A.spectrum := (mem_spectrum_iff A z).mpr hnot
    exact hz.2 (hiso ▸ ⟨hz.1, hzA⟩)
  ext x
  have hx_split : x = P x + (Q_N x : E) := by
    change x = P x + (x - P x)
    abel
  have hPx_eig : A ⟨P x, rieszProjection_mem_domain hC.isIn_resolventSet x⟩ = s₀ • P x := by
    have h := hsp.apply_pointRieszProjection x
    simpa only [hP_eq] using h
  have hres_P : A.resolvent z (P x) = (z - s₀)⁻¹ • P x :=
    resolvent_apply_of_apply_eq_smul hzR ⟨P x, rieszProjection_mem_domain hC.isIn_resolventSet x⟩
      hPx_eig
  have hres_Q : A.resolvent z (Q_N x : E) = H z x := by
    change A.resolvent z (Q_N x : E) =
      ((spectralPartOnKer hC.isIn_resolventSet).resolvent z (Q_N x) : E)
    exact (coe_resolvent_spectralPartOnKer_apply hC.isIn_resolventSet hzR (Q_N x)).symm
  calc A.resolvent z x
      = A.resolvent z (P x + (Q_N x : E)) := by rw [← hx_split]
    _ = A.resolvent z (P x) + A.resolvent z (Q_N x : E) := (A.resolvent z).map_add _ _
    _ = (z - s₀)⁻¹ • A.pointRieszProjection s₀ x + H z x := by rw [hres_P, hres_Q, hP_eq]

/-- The resolvent `A.resolvent` is meromorphic at every simple spectral pole `s₀`. -/
theorem meromorphicAt_resolvent_of_isSimpleSpectralPole {A : E →ₗ.[ℂ] E} {s₀ : ℂ}
    (hsp : A.IsSimpleSpectralPole s₀) :
    MeromorphicAt A.resolvent s₀ := by
  obtain ⟨r, hr, hiso⟩ := hsp.isIsolated
  obtain ⟨H, hH, hdecomp⟩ := exists_analyticOnNhd_resolvent_eq_simplePole hsp hr hiso
  have hnhds : Metric.ball s₀ r \ {s₀} ∈ 𝓝[≠] s₀ :=
    sdiff_mem_nhdsWithin_compl (Metric.ball_mem_nhds s₀ hr) {s₀}
  have hev : A.resolvent =ᶠ[𝓝[≠] s₀]
      fun z ↦ (z - s₀)⁻¹ • A.pointRieszProjection s₀ + H z :=
    Filter.eventually_of_mem hnhds hdecomp
  have hpolar : MeromorphicAt (fun z ↦ (z - s₀)⁻¹ • A.pointRieszProjection s₀) s₀ :=
    ((MeromorphicAt.id s₀).sub (.const s₀ s₀)).inv.smul (.const (A.pointRieszProjection s₀) s₀)
  exact (hpolar.add (hH s₀ (Metric.mem_ball_self hr)).meromorphicAt).congr hev.symm

/-- If every spectral point of `A` in `U` is a simple spectral pole, then `A.resolvent` is
meromorphic on `U`. -/
theorem meromorphicOn_resolvent_of_forall_isSimpleSpectralPole {A : E →ₗ.[ℂ] E} {U : Set ℂ}
    (hsimple : ∀ s ∈ U ∩ A.spectrum, A.IsSimpleSpectralPole s) :
    MeromorphicOn A.resolvent U := by
  intro z hzU
  by_cases hzA : z ∈ A.spectrum
  · exact meromorphicAt_resolvent_of_isSimpleSpectralPole (hsimple z ⟨hzU, hzA⟩)
  · exact (A.analyticOnNhd_resolvent z
      (not_not.mp ((mem_spectrum_iff A z).not.mp hzA))).meromorphicAt

/-- **Exact pole order `-1`.** At every simple spectral pole `s₀`, the meromorphic order of
`A.resolvent` at `s₀` equals `-1` (since `A.pointRieszProjection s₀ ≠ 0`). -/
theorem meromorphicOrderAt_resolvent_of_isSimpleSpectralPole {A : E →ₗ.[ℂ] E} {s₀ : ℂ}
    (hsp : A.IsSimpleSpectralPole s₀) :
    meromorphicOrderAt A.resolvent s₀ = (-1 : ℤ) := by
  classical
  obtain ⟨r, hr, hiso⟩ := hsp.isIsolated
  obtain ⟨H, hH, hdecomp⟩ := exists_analyticOnNhd_resolvent_eq_simplePole hsp hr hiso
  have hnhds : Metric.ball s₀ r \ {s₀} ∈ 𝓝[≠] s₀ :=
    sdiff_mem_nhdsWithin_compl (Metric.ball_mem_nhds s₀ hr) {s₀}
  have hev : A.resolvent =ᶠ[𝓝[≠] s₀]
      fun z ↦ (z - s₀)⁻¹ • A.pointRieszProjection s₀ + H z :=
    Filter.eventually_of_mem hnhds hdecomp
  have hPne : A.pointRieszProjection s₀ ≠ 0 := pointRieszProjection_ne_zero hsp.isIsolated
  have hord_polar :
      meromorphicOrderAt (fun z ↦ (z - s₀)⁻¹ • A.pointRieszProjection s₀) s₀ = (-1 : ℤ) := by
    have hinv : MeromorphicAt (fun z : ℂ ↦ (z - s₀)⁻¹) s₀ :=
      ((MeromorphicAt.id s₀).sub (.const s₀ s₀)).inv
    have hord_inv : meromorphicOrderAt (fun z : ℂ ↦ (z - s₀)⁻¹) s₀ = (-1 : ℤ) := by
      change meromorphicOrderAt (fun z : ℂ ↦ z - s₀)⁻¹ s₀ = (-1 : ℤ)
      rw [meromorphicOrderAt_inv, meromorphicOrderAt_id_sub_const]
      rfl
    change meromorphicOrderAt ((fun z : ℂ ↦ (z - s₀)⁻¹) • fun _ ↦ A.pointRieszProjection s₀) s₀ =
      (-1 : ℤ)
    rw [meromorphicOrderAt_smul hinv (.const (A.pointRieszProjection s₀) s₀),
      hord_inv, meromorphicOrderAt_const s₀ (A.pointRieszProjection s₀), ite_eq_right hPne]
    rfl
  have hord_H : (0 : WithTop ℤ) ≤ meromorphicOrderAt H s₀ :=
    (hH s₀ (Metric.mem_ball_self hr)).meromorphicOrderAt_nonneg
  have hlt : meromorphicOrderAt (fun z ↦ (z - s₀)⁻¹ • A.pointRieszProjection s₀) s₀ <
      meromorphicOrderAt H s₀ := by
    rw [hord_polar]
    exact lt_of_lt_of_le (WithTop.coe_lt_coe.mpr (by omega)) hord_H
  rw [meromorphicOrderAt_congr hev]
  change meromorphicOrderAt ((fun z ↦ (z - s₀)⁻¹ • A.pointRieszProjection s₀) + H) s₀ = (-1 : ℤ)
  rw [meromorphicOrderAt_add_eq_left_of_lt (hH s₀ (Metric.mem_ball_self hr)).meromorphicAt hlt,
    hord_polar]

/-- **Single simple-pole residue evaluation.** If `s₀` is a simple spectral pole of `A`, `φ` is
holomorphic on an open neighborhood `U` of `s₀`, and `C` is a spectral cycle for `{s₀}` lying in
`U` and null-homologous in `U`, then `A.rieszIntegral φ C = φ s₀ • A.pointRieszProjection s₀`. -/
theorem rieszIntegral_eq_smul_pointRieszProjection {A : E →ₗ.[ℂ] E} {s₀ : ℂ} {U : Set ℂ}
    {φ : ℂ → ℂ} {C : Cycle} (hU : IsOpen U) (hφ : DifferentiableOn ℂ φ U)
    (hC : A.IsSpectralCycle {s₀} C) (hCU : C.IsIn U) (hnull : C.IsNullHomologous U)
    (hsp : A.IsSimpleSpectralPole s₀) :
    A.rieszIntegral φ C = φ s₀ • A.pointRieszProjection s₀ := by
  obtain ⟨r, hr, hiso⟩ := hsp.isIsolated
  obtain ⟨H, hH, hdecomp⟩ := exists_analyticOnNhd_resolvent_eq_simplePole hsp hr hiso
  have hs₀U : s₀ ∈ U := by
    by_contra hnot
    have h0 := Cycle.isNullHomologous_iff.mp hnull s₀ hnot
    rw [hC.windingNumber_eq_one s₀ (mem_singleton s₀)] at h0
    exact one_ne_zero h0
  obtain ⟨δ, hδ, hball_sub⟩ :=
    Metric.isOpen_iff.mp (hU.inter Metric.isOpen_ball) s₀ ⟨hs₀U, Metric.mem_ball_self hr⟩
  set ρ := δ / 2
  have hρ0 : 0 < ρ := half_pos hδ
  have hρδ : ρ < δ := half_lt_self hδ
  have hclosed_sub : Metric.closedBall s₀ ρ ⊆ U ∩ Metric.ball s₀ r :=
    (Metric.closedBall_subset_ball hρδ).trans hball_sub
  have hρr : ρ < r := by
    have hmem : s₀ + (ρ : ℂ) ∈ Metric.ball s₀ r := by
      refine (hclosed_sub ?_).2
      simp [Metric.mem_closedBall, dist_eq_norm, abs_of_pos hρ0]
    simpa [Metric.mem_ball, dist_eq_norm, abs_of_pos hρ0] using hmem
  let Γ := circleCycle s₀ ρ
  have hΓ_sc : A.IsSpectralCycle {s₀} Γ := isSpectralCycle_circleCycle hiso hρ0 hρr
  have hΓ_in : Γ.IsIn (U ∩ Metric.ball s₀ r) := by
    rw [Cycle.isIn_iff, Cycle.trace_circleCycle, abs_of_pos hρ0]
    exact Metric.sphere_subset_closedBall.trans hclosed_sub
  have hΓ_null : Γ.IsNullHomologous (U ∩ Metric.ball s₀ r) := by
    rw [Cycle.isNullHomologous_iff]
    intro z hz
    have hzball : z ∉ Metric.closedBall s₀ ρ := fun h ↦ hz (hclosed_sub h)
    rw [Metric.mem_closedBall, not_le] at hzball
    exact Cycle.windingNumber_circleCycle_eq_zero_of_lt_dist hρ0.le hzball
  rw [rieszIntegral_eq_of_isSpectralCycle hU hφ hC hΓ_sc hCU
    (Cycle.isIn_iff.mpr ((Cycle.isIn_iff.mp hΓ_in).trans inter_subset_left))
    hnull (hΓ_null.mono inter_subset_left), rieszIntegral_def]
  have htr_sub : Cycle.trace Γ ⊆ Metric.ball s₀ r \ {s₀} := by
    rw [Cycle.trace_circleCycle, abs_of_pos hρ0]
    intro z hz
    refine ⟨(hclosed_sub (Metric.sphere_subset_closedBall hz)).2, ?_⟩
    intro heq
    rw [mem_singleton_iff.mp heq, Metric.mem_sphere, dist_self] at hz
    linarith
  have hcongr : Cycle.integral (fun s ↦ φ s • A.resolvent s) Γ =
      Cycle.integral (fun s ↦ (s - s₀)⁻¹ • (φ s • A.pointRieszProjection s₀) + φ s • H s) Γ := by
    refine Cycle.integral_congr fun s hs ↦ ?_
    rw [hdecomp s (htr_sub hs), smul_add, smul_smul, mul_comm (φ s), ← smul_smul]
  have hφ_cont : ContinuousOn φ (Cycle.trace Γ) :=
    hφ.continuousOn.mono ((Cycle.isIn_iff.mp hΓ_in).trans inter_subset_left)
  have hH_cont : ContinuousOn H (Cycle.trace Γ) :=
    hH.continuousOn.mono ((Cycle.isIn_iff.mp hΓ_in).trans inter_subset_right)
  have hinv_cont : ContinuousOn (fun s ↦ (s - s₀)⁻¹) (Cycle.trace Γ) :=
    (continuousOn_id.sub continuousOn_const).inv₀ fun s hs ↦ sub_ne_zero.mpr (htr_sub hs).2
  have hc1 : ContinuousOn (fun s ↦ (s - s₀)⁻¹ • (φ s • A.pointRieszProjection s₀))
      (Cycle.trace Γ) :=
    hinv_cont.smul (hφ_cont.smul continuousOn_const)
  have hc2 : ContinuousOn (fun s ↦ φ s • H s) (Cycle.trace Γ) := hφ_cont.smul hH_cont
  have hcauchy_H : Cycle.integral (fun s ↦ φ s • H s) Γ = 0 :=
    Cycle.homologyCauchyTheorem (hU.inter Metric.isOpen_ball) hΓ_in
      ((hφ.mono inter_subset_left).smul (hH.differentiableOn.mono inter_subset_right)) hΓ_null
  have hs₀_off : s₀ ∉ Cycle.trace Γ := fun h ↦ (htr_sub h).2 rfl
  have hcauchy_P : Cycle.integral (fun s ↦ (s - s₀)⁻¹ • (φ s • A.pointRieszProjection s₀)) Γ =
      (2 * (Real.pi : ℂ) * Complex.I) • (φ s₀ • A.pointRieszProjection s₀) := by
    have h := Cycle.cauchyIntegralFormula_smul_nullHomologous
      (f := fun s ↦ φ s • A.pointRieszProjection s₀) (hU.inter Metric.isOpen_ball)
      ((hφ.mono inter_subset_left).smul (differentiableOn_const _)) hΓ_in hΓ_null hs₀_off
    rwa [hΓ_sc.windingNumber_eq_one s₀ (mem_singleton s₀), mul_one] at h
  rw [hcongr, Cycle.integral_add hc1 hc2, hcauchy_P, hcauchy_H, add_zero, smul_smul,
    inv_mul_cancel₀ (by simp [Real.pi_ne_zero, Complex.I_ne_zero]), one_smul]

/-- **Finite simple-pole sum formula.** If `W : Finset ℂ` consists of simple spectral poles of `A`,
`φ` is holomorphic on an open set `U`, and `C` is a spectral cycle for `(W : Set ℂ)` lying in `U`
and null-homologous in `U`, then `A.rieszIntegral φ C = ∑ s ∈ W, φ s • A.pointRieszProjection s`. -/
theorem rieszIntegral_eq_sum_pointRieszProjection {A : E →ₗ.[ℂ] E} {W : Finset ℂ} {U : Set ℂ}
    {φ : ℂ → ℂ} {C : Cycle} (hU : IsOpen U) (hφ : DifferentiableOn ℂ φ U)
    (hC : A.IsSpectralCycle (W : Set ℂ) C) (hCU : C.IsIn U) (hnull : C.IsNullHomologous U)
    (hsp : ∀ s ∈ W, A.IsSimpleSpectralPole s) :
    A.rieszIntegral φ C = ∑ s ∈ W, φ s • A.pointRieszProjection s := by
  classical
  have hex : ∀ s : ℂ, s ∈ W →
      ∃ Γ : Cycle, A.IsSpectralCycle {s} Γ ∧ Γ.IsIn U ∧ Γ.IsNullHomologous U := by
    intro s hs
    have hsU : s ∈ U := by
      by_contra hnot
      have h0 := Cycle.isNullHomologous_iff.mp hnull s hnot
      rw [hC.windingNumber_eq_one s hs] at h0
      exact one_ne_zero h0
    obtain ⟨r, hr, hiso⟩ := (hsp s hs).isIsolated
    obtain ⟨δ, hδ, hball_sub⟩ :=
      Metric.isOpen_iff.mp (hU.inter Metric.isOpen_ball) s ⟨hsU, Metric.mem_ball_self hr⟩
    set ρ := δ / 2
    have hρ0 : 0 < ρ := half_pos hδ
    have hclosed : Metric.closedBall s ρ ⊆ U ∩ Metric.ball s r :=
      (Metric.closedBall_subset_ball (half_lt_self hδ)).trans hball_sub
    have hρr : ρ < r := by
      have hmem : s + (ρ : ℂ) ∈ Metric.ball s r :=
        (hclosed (by simp [Metric.mem_closedBall, dist_eq_norm, abs_of_pos hρ0])).2
      simpa [Metric.mem_ball, dist_eq_norm, abs_of_pos hρ0] using hmem
    refine ⟨circleCycle s ρ, isSpectralCycle_circleCycle hiso hρ0 hρr, ?_, ?_⟩
    · rw [Cycle.isIn_iff, Cycle.trace_circleCycle, abs_of_pos hρ0]
      exact Metric.sphere_subset_closedBall.trans (hclosed.trans inter_subset_left)
    · rw [Cycle.isNullHomologous_iff]
      intro z hz
      have hzball : z ∉ Metric.closedBall s ρ := fun h ↦ hz (hclosed h).1
      rw [Metric.mem_closedBall, not_le] at hzball
      exact Cycle.windingNumber_circleCycle_eq_zero_of_lt_dist hρ0.le hzball
  let Γ : ℂ → Cycle := fun s ↦ if hs : s ∈ W then (hex s hs).choose else 0
  have hΓ_spec : ∀ s ∈ W,
      A.IsSpectralCycle {s} (Γ s) ∧ (Γ s).IsIn U ∧ (Γ s).IsNullHomologous U := by
    intro s hs
    simpa [Γ, hs] using (hex s hs).choose_spec
  have hsum_sc : ∀ S : Finset ℂ, S ⊆ W →
      A.IsSpectralCycle (S : Set ℂ) (∑ s ∈ S, Γ s) ∧
        (∑ s ∈ S, Γ s).IsIn U ∧ (∑ s ∈ S, Γ s).IsNullHomologous U := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      intro _
      rw [Finset.coe_empty, Finset.sum_empty]
      exact ⟨isSpectralCycle_empty_zero A, Cycle.IsIn.zero U, Cycle.IsNullHomologous.zero U⟩
    | @insert a S ha ih =>
      intro hSW
      have haW : a ∈ W := hSW (Finset.mem_insert_self a S)
      have hSW' : S ⊆ W := fun s hs ↦ hSW (Finset.mem_insert_of_mem hs)
      obtain ⟨hS_sc, hS_in, hS_null⟩ := ih hSW'
      obtain ⟨ha_sc, ha_in, ha_null⟩ := hΓ_spec a haW
      rw [Finset.coe_insert, Finset.sum_insert ha, insert_eq]
      exact ⟨ha_sc.add hS_sc (disjoint_singleton_left.mpr ha), ha_in.add hS_in,
        ha_null.add hS_null⟩
  obtain ⟨hW_sc, hW_in, hW_null⟩ := hsum_sc W Finset.Subset.rfl
  rw [rieszIntegral_eq_of_isSpectralCycle hU hφ hC hW_sc hCU hW_in hnull hW_null,
    rieszIntegral_sum_cycle]
  refine Finset.sum_congr rfl fun s hs ↦ ?_
  obtain ⟨hs_sc, hs_in, hs_null⟩ := hΓ_spec s hs
  exact rieszIntegral_eq_smul_pointRieszProjection hU hφ hs_sc hs_in hs_null (hsp s hs)

/-- **Rectangle-contour simple-pole evaluation.** If `Complex.Rectangle z w ⊆ U` (`z.re < w.re`,
`z.im < w.im`), the frontier of the rectangle lies in `A.continuousResolventSet`, and the spectral
points of `A` inside the rectangle form a finite set `W : Finset ℂ` of simple spectral poles, then
the Dunford–Riesz integral along `(Complex.rectPolygon z w).contourCycle` equals
`∑ s ∈ W, φ s • A.pointRieszProjection s`. -/
theorem rieszIntegral_rectPolygon_eq_sum_pointRieszProjection {A : E →ₗ.[ℂ] E} {W : Finset ℂ}
    {U : Set ℂ} {φ : ℂ → ℂ} {z w : ℂ} (hU : IsOpen U) (hφ : DifferentiableOn ℂ φ U)
    (hre : z.re < w.re) (him : z.im < w.im) (hrectU : Complex.Rectangle z w ⊆ U)
    (hfr : frontier (Complex.Rectangle z w) ⊆ A.continuousResolventSet)
    (hW : (W : Set ℂ) = A.spectrum ∩ Complex.Rectangle z w)
    (hsp : ∀ s ∈ W, A.IsSimpleSpectralPole s) :
    A.rieszIntegral φ (Complex.rectPolygon z w).contourCycle =
      ∑ s ∈ W, φ s • A.pointRieszProjection s := by
  have hC : A.IsSpectralCycle (W : Set ℂ) (Complex.rectPolygon z w).contourCycle :=
    hW.symm ▸ isSpectralCycle_rectPolygon_contourCycle hre him hfr
  have hCU : (Complex.rectPolygon z w).contourCycle.IsIn U := by
    rw [Cycle.isIn_iff, Polygon.trace_contourCycle, Complex.boundary_rectPolygon]
    exact (Complex.isClosed_rectangle z w).frontier_subset.trans hrectU
  have hnull : (Complex.rectPolygon z w).contourCycle.IsNullHomologous U := by
    rw [Polygon.contourCycle_def, Polygon.contourCurve_def, Cycle.isNullHomologous_of_raw_iff,
      Nat.cast_ofNat, ← Complex.rectBoundary_def]
    exact isNullHomologous_rectBoundary hrectU
  exact rieszIntegral_eq_sum_pointRieszProjection hU hφ hC hCU hnull hsp

end SimplePole

/-! ## Concrete positive and negative witnesses on `EuclideanSpace ℂ (Fin 2)` -/

section Witnesses

/-- Diagonal bounded linear operator on `EuclideanSpace ℂ (Fin 2)` with eigenvalues `c₀, c₁`. -/
def diagTwoOp (c₀ c₁ : ℂ) :
    EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x ↦ WithLp.toLp 2 ![c₀ * x 0, c₁ * x 1]
      map_add' := fun x y ↦ by
        ext i; fin_cases i <;> simp [mul_add]
      map_smul' := fun a x ↦ by
        ext i; fin_cases i <;> simp [mul_left_comm] }

/-- Coordinate evaluation of `diagTwoOp` at index `0`. -/
@[simp]
theorem diagTwoOp_apply_zero (c₀ c₁ : ℂ) (x : EuclideanSpace ℂ (Fin 2)) :
    diagTwoOp c₀ c₁ x 0 = c₀ * x 0 := by
  rw [diagTwoOp]; rfl

/-- Coordinate evaluation of `diagTwoOp` at index `1`. -/
@[simp]
theorem diagTwoOp_apply_one (c₀ c₁ : ℂ) (x : EuclideanSpace ℂ (Fin 2)) :
    diagTwoOp c₀ c₁ x 1 = c₁ * x 1 := by
  rw [diagTwoOp]; rfl

/-- Nilpotent `2 × 2` Jordan block `[[0, 1], [0, 0]]` on `EuclideanSpace ℂ (Fin 2)`. -/
def jordanTwoOp :
    EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x ↦ WithLp.toLp 2 ![x 1, 0]
      map_add' := fun x y ↦ by ext i; fin_cases i <;> simp
      map_smul' := fun a x ↦ by ext i; fin_cases i <;> simp }

@[simp]
theorem jordanTwoOp_apply_zero (x : EuclideanSpace ℂ (Fin 2)) :
    jordanTwoOp x 0 = x 1 := by
  rw [jordanTwoOp]; rfl

@[simp]
theorem jordanTwoOp_apply_one (x : EuclideanSpace ℂ (Fin 2)) :
    jordanTwoOp x 1 = 0 := by
  rw [jordanTwoOp]; rfl

/-- Explicit resolvent witness for `diagTwoOp c₀ c₁` off `{c₀, c₁}`. -/
private theorem isResolventAt_diagTwoOp {c₀ c₁ z : ℂ} (hz₀ : z ≠ c₀) (hz₁ : z ≠ c₁) :
    IsResolventAt ((diagTwoOp c₀ c₁).toLinearMap.toPMap ⊤) z
      (diagTwoOp (z - c₀)⁻¹ (z - c₁)⁻¹) where
  mem_domain _ := Submodule.mem_top
  smul_sub_apply y := by
    change z • diagTwoOp (z - c₀)⁻¹ (z - c₁)⁻¹ y -
      diagTwoOp c₀ c₁ (diagTwoOp (z - c₀)⁻¹ (z - c₁)⁻¹ y) = y
    ext i; fin_cases i
    · simp only [Fin.zero_eta, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, diagTwoOp_apply_zero]
      rw [← sub_mul, mul_inv_cancel_left₀ (sub_ne_zero.mpr hz₀)]
    · simp only [Fin.mk_one, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, diagTwoOp_apply_one]
      rw [← sub_mul, mul_inv_cancel_left₀ (sub_ne_zero.mpr hz₁)]
  apply_smul_sub x := by
    change diagTwoOp (z - c₀)⁻¹ (z - c₁)⁻¹ (z • (x : EuclideanSpace ℂ (Fin 2)) -
      diagTwoOp c₀ c₁ (x : EuclideanSpace ℂ (Fin 2))) = (x : EuclideanSpace ℂ (Fin 2))
    ext i; fin_cases i
    · simp only [Fin.zero_eta, diagTwoOp_apply_zero, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
      rw [← sub_mul, inv_mul_cancel_left₀ (sub_ne_zero.mpr hz₀)]
    · simp only [Fin.mk_one, diagTwoOp_apply_one, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
      rw [← sub_mul, inv_mul_cancel_left₀ (sub_ne_zero.mpr hz₁)]

/-- The spectrum of the diagonal `2 × 2` operator `diagTwoOp c₀ c₁` equals `{c₀, c₁}`. -/
theorem spectrum_diagTwoOp (c₀ c₁ : ℂ) :
    ((diagTwoOp c₀ c₁).toLinearMap.toPMap ⊤).spectrum = {c₀, c₁} := by
  set A := (diagTwoOp c₀ c₁).toLinearMap.toPMap ⊤
  ext z
  rw [mem_spectrum_iff]
  constructor
  · intro hnot
    by_contra hne
    rw [mem_insert_iff, mem_singleton_iff, not_or] at hne
    exact hnot (isResolventAt_diagTwoOp hne.1 hne.2).mem_continuousResolventSet
  · rintro (rfl | rfl) hres
    · let e₀ : EuclideanSpace ℂ (Fin 2) := WithLp.toLp 2 ![1, 0]
      have h0 : (⟨e₀, Submodule.mem_top⟩ : A.domain) = 0 :=
        eq_zero_of_apply_eq_smul hres ⟨e₀, Submodule.mem_top⟩
          (by ext i; fin_cases i <;> simp [A, e₀])
      have h1 := congrArg (fun u : A.domain ↦ (u : EuclideanSpace ℂ (Fin 2)) 0) h0
      simp [e₀] at h1
    · let e₁ : EuclideanSpace ℂ (Fin 2) := WithLp.toLp 2 ![0, 1]
      have h0 : (⟨e₁, Submodule.mem_top⟩ : A.domain) = 0 :=
        eq_zero_of_apply_eq_smul hres ⟨e₁, Submodule.mem_top⟩
          (by ext i; fin_cases i <;> simp [A, e₁])
      have h1 := congrArg (fun u : A.domain ↦ (u : EuclideanSpace ℂ (Fin 2)) 1) h0
      simp [e₁] at h1

/-- Explicit resolvent formula for `diagTwoOp c₀ c₁` off `{c₀, c₁}`. -/
theorem resolvent_diagTwoOp {c₀ c₁ z : ℂ} (hz₀ : z ≠ c₀) (hz₁ : z ≠ c₁) :
    ((diagTwoOp c₀ c₁).toLinearMap.toPMap ⊤).resolvent z =
      diagTwoOp (z - c₀)⁻¹ (z - c₁)⁻¹ :=
  resolvent_eq_of_isResolventAt (isResolventAt_diagTwoOp hz₀ hz₁)

/-- **Positive witness.** For distinct eigenvalues `c₀ ≠ c₁`, the point Riesz projection of
`diagTwoOp c₀ c₁` at `c₀` equals `diagTwoOp 1 0`. -/
theorem pointRieszProjection_diagTwoOp_left {c₀ c₁ : ℂ} (hne : c₀ ≠ c₁) :
    ((diagTwoOp c₀ c₁).toLinearMap.toPMap ⊤).pointRieszProjection c₀ = diagTwoOp 1 0 := by
  set A := (diagTwoOp c₀ c₁).toLinearMap.toPMap ⊤
  set r := dist c₀ c₁
  have hr : 0 < r := dist_pos.mpr hne
  have hiso : Metric.ball c₀ r ∩ A.spectrum = {c₀} := by
    rw [spectrum_diagTwoOp]
    ext z
    simp only [mem_inter_iff, Metric.mem_ball, mem_insert_iff, mem_singleton_iff]
    constructor
    · rintro ⟨hz, rfl | rfl⟩
      · rfl
      · rw [dist_comm] at hz; exact (lt_irrefl r hz).elim
    · rintro rfl
      exact ⟨by simpa using hr, Or.inl rfl⟩
  set ρ := r / 2
  have hρ0 : 0 < ρ := half_pos hr
  have hρr : ρ < r := half_lt_self hr
  rw [pointRieszProjection_eq_circleCycle hiso hρ0 hρr, rieszProjection_def, rieszIntegral_def]
  have htr : ∀ s ∈ Cycle.trace (circleCycle c₀ ρ), s ≠ c₀ ∧ s ≠ c₁ := by
    intro s hs
    rw [Cycle.trace_circleCycle, abs_of_pos hρ0, Metric.mem_sphere] at hs
    refine ⟨fun h ↦ by linarith [(show dist s c₀ = 0 by simp [h])], fun h ↦ ?_⟩
    subst h
    rw [dist_comm] at hs
    linarith
  have hdecomp : Cycle.integral (fun s ↦ (1 : ℂ) • A.resolvent s) (circleCycle c₀ ρ) =
      Cycle.integral (fun s ↦ (s - c₀)⁻¹ • diagTwoOp 1 0 + (s - c₁)⁻¹ • diagTwoOp 0 1)
        (circleCycle c₀ ρ) := by
    refine Cycle.integral_congr fun s hs ↦ ?_
    rw [one_smul, resolvent_diagTwoOp (htr s hs).1 (htr s hs).2]
    ext x i
    fin_cases i <;> simp
  have hc0 : ContinuousOn (fun s ↦ (s - c₀)⁻¹ • diagTwoOp 1 0) (Cycle.trace (circleCycle c₀ ρ)) :=
    ((continuousOn_id.sub continuousOn_const).inv₀ fun s hs ↦
      sub_ne_zero.mpr (htr s hs).1).smul continuousOn_const
  have hc1 : ContinuousOn (fun s ↦ (s - c₁)⁻¹ • diagTwoOp 0 1) (Cycle.trace (circleCycle c₀ ρ)) :=
    ((continuousOn_id.sub continuousOn_const).inv₀ fun s hs ↦
      sub_ne_zero.mpr (htr s hs).2).smul continuousOn_const
  have hI0 : Cycle.integral (fun s ↦ (s - c₀)⁻¹) (circleCycle c₀ ρ) =
      2 * (Real.pi : ℂ) * Complex.I := by
    rw [Cycle.integral_circleCycle]
    exact circleIntegral.integral_sub_center_inv c₀ hρ0.ne'
  have hI1 : Cycle.integral (fun s ↦ (s - c₁)⁻¹) (circleCycle c₀ ρ) = 0 := by
    have h := Cycle.windingNumber_eq_integral_of_not_mem_trace (circleCycle c₀ ρ)
      (fun h ↦ (htr c₁ h).2 rfl)
    rw [Cycle.windingNumber_circleCycle_eq_zero_of_lt_dist hρ0.le (by rw [dist_comm]; exact hρr)]
      at h
    exact (mul_eq_zero.mp h.symm).resolve_left
      (inv_ne_zero (by simp [Real.pi_ne_zero, Complex.I_ne_zero]))
  rw [hdecomp, Cycle.integral_add hc0 hc1, Cycle.integral_smul_const, Cycle.integral_smul_const,
    hI0, hI1, zero_smul, add_zero, smul_smul,
    inv_mul_cancel₀ (by simp [Real.pi_ne_zero, Complex.I_ne_zero]), one_smul]

/-- **Positive witness for `IsSimpleSpectralPole`.** For distinct `c₀ ≠ c₁`, `c₀` is a simple
spectral pole of `diagTwoOp c₀ c₁`. -/
theorem isSimpleSpectralPole_diagTwoOp_left {c₀ c₁ : ℂ} (hne : c₀ ≠ c₁) :
    ((diagTwoOp c₀ c₁).toLinearMap.toPMap ⊤).IsSimpleSpectralPole c₀ := by
  set A := (diagTwoOp c₀ c₁).toLinearMap.toPMap ⊤
  have hr : 0 < dist c₀ c₁ := dist_pos.mpr hne
  have hiso : A.IsIsolatedSpectralPoint c₀ := by
    refine ⟨dist c₀ c₁, hr, ?_⟩
    rw [spectrum_diagTwoOp]
    ext z
    simp only [mem_inter_iff, Metric.mem_ball, mem_insert_iff, mem_singleton_iff]
    constructor
    · rintro ⟨hz, rfl | rfl⟩
      · rfl
      · rw [dist_comm] at hz; exact (lt_irrefl _ hz).elim
    · rintro rfl
      exact ⟨by simpa using hr, Or.inl rfl⟩
  refine ⟨hiso, fun x ↦ ?_⟩
  rw [pointRieszProjection_diagTwoOp_left hne]
  have hAx : A ⟨diagTwoOp 1 0 x, Submodule.mem_top⟩ = c₀ • diagTwoOp 1 0 x := by
    ext i; fin_cases i <;> simp [A]
  rw [← hAx]
  exact A.mem_graph ⟨diagTwoOp 1 0 x, Submodule.mem_top⟩

/-- **Positive witness for `rieszIntegral`.** For distinct `c₀ ≠ c₁`, any holomorphic `φ` on an
open neighborhood `U` of `c₀`, and any spectral cycle `C` for `{c₀}` null-homologous in `U`,
the Dunford–Riesz integral of `diagTwoOp c₀ c₁` equals `φ c₀ • diagTwoOp 1 0`. -/
theorem rieszIntegral_diagTwoOp_left {c₀ c₁ : ℂ} (hne : c₀ ≠ c₁) {U : Set ℂ} {φ : ℂ → ℂ}
    {C : Cycle} (hU : IsOpen U) (hφ : DifferentiableOn ℂ φ U)
    (hC : ((diagTwoOp c₀ c₁).toLinearMap.toPMap ⊤).IsSpectralCycle {c₀} C) (hCU : C.IsIn U)
    (hnull : C.IsNullHomologous U) :
    ((diagTwoOp c₀ c₁).toLinearMap.toPMap ⊤).rieszIntegral φ C = φ c₀ • diagTwoOp 1 0 := by
  rw [rieszIntegral_eq_smul_pointRieszProjection hU hφ hC hCU hnull
    (isSimpleSpectralPole_diagTwoOp_left hne), pointRieszProjection_diagTwoOp_left hne]

/-- Explicit resolvent witness for `jordanTwoOp` at `z ≠ 0`. -/
private theorem isResolventAt_jordanTwoOp {z : ℂ} (hz : z ≠ 0) :
    IsResolventAt (jordanTwoOp.toLinearMap.toPMap ⊤) z
      (z⁻¹ • (1 : _ →L[ℂ] _) + (z ^ 2)⁻¹ • jordanTwoOp) where
  mem_domain _ := Submodule.mem_top
  smul_sub_apply y := by
    change z • (z⁻¹ • y + (z ^ 2)⁻¹ • jordanTwoOp y) -
      jordanTwoOp (z⁻¹ • y + (z ^ 2)⁻¹ • jordanTwoOp y) = y
    ext i; fin_cases i
    · simp only [Fin.zero_eta, PiLp.sub_apply, PiLp.smul_apply, PiLp.add_apply, smul_eq_mul,
        jordanTwoOp_apply_zero, jordanTwoOp_apply_one, mul_zero, add_zero]
      field_simp [hz]; ring
    · simp only [Fin.mk_one, PiLp.sub_apply, PiLp.smul_apply, PiLp.add_apply, smul_eq_mul,
        jordanTwoOp_apply_one, mul_zero, add_zero, sub_zero]
      exact mul_inv_cancel_left₀ hz _
  apply_smul_sub x := by
    change z⁻¹ • (z • (x : EuclideanSpace ℂ (Fin 2)) -
        jordanTwoOp (x : EuclideanSpace ℂ (Fin 2))) +
      (z ^ 2)⁻¹ • jordanTwoOp (z • (x : EuclideanSpace ℂ (Fin 2)) -
        jordanTwoOp (x : EuclideanSpace ℂ (Fin 2))) = (x : EuclideanSpace ℂ (Fin 2))
    ext i; fin_cases i
    · simp only [Fin.zero_eta, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
        jordanTwoOp_apply_zero, jordanTwoOp_apply_one, sub_zero]
      field_simp [hz]; ring
    · simp only [Fin.mk_one, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
        jordanTwoOp_apply_one, sub_zero, mul_zero, add_zero]
      exact inv_mul_cancel_left₀ hz _

/-- The spectrum of the nilpotent Jordan block `jordanTwoOp` equals `{0}`. -/
theorem spectrum_jordanTwoOp :
    (jordanTwoOp.toLinearMap.toPMap ⊤).spectrum = {0} := by
  set A := jordanTwoOp.toLinearMap.toPMap ⊤
  ext z
  rw [mem_spectrum_iff, mem_singleton_iff]
  constructor
  · intro hnot
    by_contra hz
    exact hnot (isResolventAt_jordanTwoOp hz).mem_continuousResolventSet
  · rintro rfl hres
    let e₀ : EuclideanSpace ℂ (Fin 2) := WithLp.toLp 2 ![1, 0]
    have h0 : (⟨e₀, Submodule.mem_top⟩ : A.domain) = 0 :=
      eq_zero_of_apply_eq_smul hres ⟨e₀, Submodule.mem_top⟩
        (by ext i; fin_cases i <;> simp [A, e₀])
    have h1 := congrArg (fun u : A.domain ↦ (u : EuclideanSpace ℂ (Fin 2)) 0) h0
    simp [e₀] at h1

/-- Explicit resolvent formula for `jordanTwoOp` at `z ≠ 0`. -/
theorem resolvent_jordanTwoOp {z : ℂ} (hz : z ≠ 0) :
    (jordanTwoOp.toLinearMap.toPMap ⊤).resolvent z =
      z⁻¹ • (1 : _ →L[ℂ] _) + (z ^ 2)⁻¹ • jordanTwoOp :=
  resolvent_eq_of_isResolventAt (isResolventAt_jordanTwoOp hz)

/-- **Negative witness.** Zero is an isolated spectral point of the nilpotent Jordan block
`jordanTwoOp` on `EuclideanSpace ℂ (Fin 2)` with `pointRieszProjection 0 = 1`, yet it is not a
simple spectral pole (`ν(0) = 2`). -/
theorem not_isSimpleSpectralPole_jordanTwoOp_zero :
    (jordanTwoOp.toLinearMap.toPMap ⊤).IsIsolatedSpectralPoint 0 ∧
      ¬ (jordanTwoOp.toLinearMap.toPMap ⊤).IsSimpleSpectralPole 0 := by
  set A := jordanTwoOp.toLinearMap.toPMap ⊤
  have hiso_ball : Metric.ball (0 : ℂ) 1 ∩ A.spectrum = {0} := by
    rw [spectrum_jordanTwoOp]
    ext z
    simp [Metric.mem_ball]
  have hiso : A.IsIsolatedSpectralPoint 0 := ⟨1, zero_lt_one, hiso_ball⟩
  have hP : A.pointRieszProjection 0 = 1 := by
    rw [pointRieszProjection_eq_circleCycle hiso_ball (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num),
      rieszProjection_def, rieszIntegral_def]
    have htr : ∀ s ∈ Cycle.trace (circleCycle 0 (1 / 2)), s ≠ 0 := by
      intro s hs h0
      subst h0
      rw [Cycle.trace_circleCycle, Metric.mem_sphere, dist_self] at hs
      norm_num at hs
    let idOp : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) := 1
    have hcongr : Cycle.integral (fun s ↦ (1 : ℂ) • A.resolvent s) (circleCycle 0 (1 / 2)) =
        Cycle.integral (fun s ↦ s⁻¹ • idOp + (s ^ 2)⁻¹ • jordanTwoOp)
          (circleCycle 0 (1 / 2)) :=
      Cycle.integral_congr fun s hs ↦ by rw [one_smul, resolvent_jordanTwoOp (htr s hs)]
    have hinv : ContinuousOn (fun s : ℂ ↦ s⁻¹) (Cycle.trace (circleCycle 0 (1 / 2))) :=
      continuousOn_id.inv₀ htr
    have hc1 : ContinuousOn (fun s ↦ s⁻¹ • idOp) (Cycle.trace (circleCycle 0 (1 / 2))) :=
      hinv.smul continuousOn_const
    have hinv2 : ContinuousOn (fun s : ℂ ↦ (s ^ 2)⁻¹) (Cycle.trace (circleCycle 0 (1 / 2))) :=
      (continuousOn_id.pow 2).inv₀ fun s hs ↦ pow_ne_zero 2 (htr s hs)
    have hc2 : ContinuousOn (fun s ↦ (s ^ 2)⁻¹ • jordanTwoOp)
        (Cycle.trace (circleCycle 0 (1 / 2))) :=
      hinv2.smul continuousOn_const
    have hI1 : Cycle.integral (fun s : ℂ ↦ s⁻¹) (circleCycle 0 (1 / 2)) =
        2 * (Real.pi : ℂ) * Complex.I := by
      rw [Cycle.integral_circleCycle]
      simpa using circleIntegral.integral_sub_center_inv (0 : ℂ) (by norm_num : (1 / 2 : ℝ) ≠ 0)
    have hI2 : Cycle.integral (fun s : ℂ ↦ (s ^ 2)⁻¹) (circleCycle 0 (1 / 2)) = 0 := by
      have h := Cycle.cauchyIntegralFormula_deriv_nullHomologous (f := fun _ : ℂ ↦ (1 : ℂ))
        isOpen_univ (differentiableOn_const 1) (Cycle.isIn_iff.mpr (subset_univ _))
        (Cycle.isNullHomologous_univ _) (z := 0) (fun h ↦ htr 0 h rfl)
      simpa [deriv_const, sub_zero, one_div] using h
    rw [hcongr, Cycle.integral_add hc1 hc2, Cycle.integral_smul_const, Cycle.integral_smul_const,
      hI1, hI2, zero_smul, add_zero, smul_smul,
      inv_mul_cancel₀ (by simp [Real.pi_ne_zero, Complex.I_ne_zero]), one_smul]
  refine ⟨hiso, fun hsp ↦ ?_⟩
  let e₁ : EuclideanSpace ℂ (Fin 2) := WithLp.toLp 2 ![0, 1]
  have h0 := hsp.apply_pointRieszProjection e₁
  rw [hP] at h0
  have hcoord := congrArg (fun u : EuclideanSpace ℂ (Fin 2) ↦ u 0) h0
  simp [A, e₁] at hcoord

end Witnesses

end LinearPMap

end
