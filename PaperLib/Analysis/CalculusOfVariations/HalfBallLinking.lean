module

public import PaperLib.Analysis.CalculusOfVariations.CeramiMountainPass

import PaperLib.Analysis.BrouwerDegree.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Rabinowitz Linking Theorem on Real Banach Spaces

This module establishes the classical Rabinowitz linking theorem on arbitrary real Banach spaces
using Brouwer degree theory (`TauCeti.brouwerDegree` in
`PaperLib.Analysis.BrouwerDegree.Basic`) for the topological intersection lemma and the ODE-free
Ekeland--Cerami path-space minimax principle
(`PaperLib.Analysis.CalculusOfVariations.exists_isCeramiSeqAt_minimaxValue` in
`PaperLib.Analysis.CalculusOfVariations.CeramiMountainPass`) for the variational critical-point
construction.

Given a closed splitting $E = Y \oplus Z$ with $\dim_{\mathbb{R}} Y < \infty$, $0 < r_1 < r_2$, and
$y_0 \in Z$ with $\|y_0\| = r_1$, we consider the closed half-ball
$Q = \{ y + t y_0 : y \in Y,\, t \ge 0,\, \|y + t y_0\| \le r_2 \}$ and its relative boundary
$\partial Q$ in $Y \oplus \mathbb{R} y_0$, together with the sphere
$S = \{ z \in Z : \|z\| = r_1 \}$. Every continuous map $\rho \colon Q \to E$ fixing $\partial Q$
pointwise meets $S$ (proved via homotopy invariance and normalization of the Euclidean Brouwer
degree on the interior of $Q$ in $Y \oplus \mathbb{R} y_0$). Consequently, for any $C^1$ functional
$\varphi \colon E \to \mathbb{R}$ separating $\partial Q$ strictly below $S$ and satisfying the
Palais--Smale condition at the linking minimax level $c$, there exists a critical point
$u \in E$ with $\varphi(u) = c$, $D\varphi(u) = 0$, and $c \ge \inf_S \varphi$.

## Main definitions

- `PaperLib.CalculusOfVariations.linkingHalfBall`,
  `PaperLib.CalculusOfVariations.linkingHalfBallBoundary`,
  `PaperLib.CalculusOfVariations.linkingAdmissibleSet`,
  `PaperLib.CalculusOfVariations.linkingMinimaxLevel`: closed linking half-ball $Q$, relative
  boundary $\partial Q$, admissible linking maps, and linking minimax level aligned with
  `TauCeti.minimaxValue`.
- `PaperLib.CalculusOfVariations.linkingCylinder`,
  `PaperLib.CalculusOfVariations.linkingCylinderBoundary`,
  `PaperLib.CalculusOfVariations.linkingCylinderParamSet`,
  `PaperLib.CalculusOfVariations.linkingCylinderParamBoundary`,
  `PaperLib.CalculusOfVariations.linkingCylinderEmbedding`,
  `PaperLib.CalculusOfVariations.linkingCylinderAdmissibleSet`,
  `PaperLib.CalculusOfVariations.linkingCylinderMinimaxLevel`: closed linking cylinder
  $Q_{\mathrm{cyl}}$, relative cylinder boundary $\partial Q_{\mathrm{cyl}}$, parameter cylinder,
  canonical embedding, admissible deformations, and cylinder minimax level on real normed spaces.

## Main results

- `PaperLib.CalculusOfVariations.isCompact_linkingHalfBall`,
  `PaperLib.CalculusOfVariations.isClosed_linkingHalfBall`,
  `PaperLib.CalculusOfVariations.isClosed_linkingHalfBallBoundary`,
  `PaperLib.CalculusOfVariations.isCompact_linkingHalfBallBoundary`: compactness and closedness of
  $Q$ and $\partial Q$.
- `PaperLib.CalculusOfVariations.exists_mem_sphere_inter_of_mem_linkingAdmissibleSet`: topological
  linking intersection theorem via Brouwer degree.
- `PaperLib.CalculusOfVariations.exists_isCeramiSeqAt_linkingMinimaxLevel`,
  `PaperLib.CalculusOfVariations.exists_isPalaisSmaleSeqAt_linkingMinimaxLevel`,
  `PaperLib.CalculusOfVariations.rabinowitz_linking`,
  `PaperLib.CalculusOfVariations.rabinowitz_linking_of_sSup_lt_sInf`: Cerami/Palais--Smale sequence
  existence and Rabinowitz's linking theorem in both separation-constant and
  $\sup_{\partial Q} \varphi < \inf_S \varphi$ forms.
- `PaperLib.CalculusOfVariations.exists_mem_sphere_inter_of_mem_linkingCylinderAdmissibleSet`,
  `PaperLib.CalculusOfVariations.exists_isCeramiSeqAt_linkingCylinderMinimaxLevel`,
  `PaperLib.CalculusOfVariations.exists_isPalaisSmaleSeqAt_linkingCylinderMinimaxLevel`,
  `PaperLib.CalculusOfVariations.rabinowitz_linking_cylinder`: Banach-space cylinder-sphere
  linking intersection (derived by identity extension onto an enclosing half-ball) and cylinder
  Rabinowitz linking theorem.
- `PaperLib.CalculusOfVariations.not_linking_without_boundary_separation`: sharpness counterexample
  on `EuclideanSpace ℝ (Fin 2)` showing strict boundary separation is essential.

## References

- A. Ambrosetti and P. H. Rabinowitz, *Dual variational methods in critical point theory and
  applications* (1973), Journal of Functional Analysis 14(4), 349--381.
- N. Ghoussoub, *Duality and Perturbation Methods in Critical Point Theory* (1993), Cambridge
  University Press.
- M. Struwe, *Variational Methods* (1996), Springer.
* I. Bailleul, H. Eulry, T. Robert, *Variational methods for some singular stochastic elliptic
  PDEs*, arXiv:2202.09628 (2022) (source licensed under CC BY 4.0).
-/

public section

open Filter Metric Set Topology

namespace PaperLib.CalculusOfVariations

/-! ### Linking half-ball, boundary, and compactness -/

section LinkingGeometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The *linking half-ball* of radius `R` generated by a subspace `Y` and direction `y₀`:
`{u : E | ∃ y ∈ Y, ∃ t : ℝ, 0 ≤ t ∧ u = y + t • y₀ ∧ ‖u‖ ≤ R}`. -/
def linkingHalfBall (Y : Submodule ℝ E) (y₀ : E) (R : ℝ) : Set E :=
  {u : E | ∃ y ∈ Y, ∃ t : ℝ, 0 ≤ t ∧ u = y + t • y₀ ∧ ‖u‖ ≤ R}

/-- Definitional equality for `PaperLib.CalculusOfVariations.linkingHalfBall`. -/
theorem linkingHalfBall_def (Y : Submodule ℝ E) (y₀ : E) (R : ℝ) :
    linkingHalfBall Y y₀ R =
      {u : E | ∃ y ∈ Y, ∃ t : ℝ, 0 ≤ t ∧ u = y + t • y₀ ∧ ‖u‖ ≤ R} := by rfl

/-- Membership characterization for `PaperLib.CalculusOfVariations.linkingHalfBall`. -/
@[grind =]
theorem mem_linkingHalfBall_iff {Y : Submodule ℝ E} {y₀ : E} {R : ℝ} {u : E} :
    u ∈ linkingHalfBall Y y₀ R ↔
      ∃ y ∈ Y, ∃ t : ℝ, 0 ≤ t ∧ u = y + t • y₀ ∧ ‖u‖ ≤ R := Iff.rfl

/-- The *relative boundary* of the linking half-ball `linkingHalfBall Y y₀ R`:
`{u : E | ∃ y ∈ Y, ∃ t : ℝ, 0 ≤ t ∧ u = y + t • y₀ ∧ ((t = 0 ∧ ‖u‖ ≤ R) ∨ ‖u‖ = R)}`. -/
def linkingHalfBallBoundary (Y : Submodule ℝ E) (y₀ : E) (R : ℝ) : Set E :=
  {u : E | ∃ y ∈ Y, ∃ t : ℝ, 0 ≤ t ∧ u = y + t • y₀ ∧ ((t = 0 ∧ ‖u‖ ≤ R) ∨ ‖u‖ = R)}

/-- Definitional equality for `PaperLib.CalculusOfVariations.linkingHalfBallBoundary`. -/
theorem linkingHalfBallBoundary_def (Y : Submodule ℝ E) (y₀ : E) (R : ℝ) :
    linkingHalfBallBoundary Y y₀ R =
      {u : E | ∃ y ∈ Y, ∃ t : ℝ, 0 ≤ t ∧ u = y + t • y₀ ∧
        ((t = 0 ∧ ‖u‖ ≤ R) ∨ ‖u‖ = R)} := by rfl

/-- Membership characterization for `PaperLib.CalculusOfVariations.linkingHalfBallBoundary`. -/
@[grind =]
theorem mem_linkingHalfBallBoundary_iff {Y : Submodule ℝ E} {y₀ : E} {R : ℝ} {u : E} :
    u ∈ linkingHalfBallBoundary Y y₀ R ↔
      ∃ y ∈ Y, ∃ t : ℝ, 0 ≤ t ∧ u = y + t • y₀ ∧ ((t = 0 ∧ ‖u‖ ≤ R) ∨ ‖u‖ = R) := Iff.rfl

/-- The relative boundary of a linking half-ball is contained in the linking half-ball. -/
theorem linkingHalfBallBoundary_subset (Y : Submodule ℝ E) (y₀ : E) (R : ℝ) :
    linkingHalfBallBoundary Y y₀ R ⊆ linkingHalfBall Y y₀ R := by
  rintro u ⟨y, hy, t, ht, hu, ⟨-, hle⟩ | heq⟩
  · exact ⟨y, hy, t, ht, hu, hle⟩
  · exact ⟨y, hy, t, ht, hu, heq.le⟩

/-- Zero belongs to `linkingHalfBall Y y₀ R` whenever `0 ≤ R`. -/
theorem zero_mem_linkingHalfBall {Y : Submodule ℝ E} {y₀ : E} {R : ℝ} (hR : 0 ≤ R) :
    (0 : E) ∈ linkingHalfBall Y y₀ R :=
  ⟨0, Y.zero_mem, 0, le_rfl, by simp, by simpa using hR⟩

/-- Zero belongs to `linkingHalfBallBoundary Y y₀ R` whenever `0 ≤ R`. -/
theorem zero_mem_linkingHalfBallBoundary {Y : Submodule ℝ E} {y₀ : E} {R : ℝ} (hR : 0 ≤ R) :
    (0 : E) ∈ linkingHalfBallBoundary Y y₀ R :=
  ⟨0, Y.zero_mem, 0, le_rfl, by simp, Or.inl ⟨rfl, by simpa using hR⟩⟩

/-- `linkingHalfBall Y y₀ R` is nonempty whenever `0 ≤ R`. -/
theorem linkingHalfBall_nonempty {Y : Submodule ℝ E} {y₀ : E} {R : ℝ} (hR : 0 ≤ R) :
    (linkingHalfBall Y y₀ R).Nonempty :=
  ⟨0, zero_mem_linkingHalfBall hR⟩

/-- `linkingHalfBallBoundary Y y₀ R` is nonempty whenever `0 ≤ R`. -/
theorem linkingHalfBallBoundary_nonempty {Y : Submodule ℝ E} {y₀ : E} {R : ℝ} (hR : 0 ≤ R) :
    (linkingHalfBallBoundary Y y₀ R).Nonempty :=
  ⟨0, zero_mem_linkingHalfBallBoundary hR⟩

/-- Every element of `linkingHalfBall Y y₀ R` lies in `Y ⊔ Submodule.span ℝ {y₀}`. -/
theorem linkingHalfBall_subset_sup_span (Y : Submodule ℝ E) (y₀ : E) (R : ℝ) :
    linkingHalfBall Y y₀ R ⊆ (Y ⊔ Submodule.span ℝ {y₀} : Submodule ℝ E) := by
  rintro u ⟨y, hy, t, -, rfl, -⟩
  exact Submodule.add_mem _ (Submodule.mem_sup_left hy)
    (Submodule.mem_sup_right (Submodule.smul_mem _ t (Submodule.subset_span (mem_singleton y₀))))

private lemma isCompl_comap_span {Y : Submodule ℝ E} {y₀ : E} (hy₀ : y₀ ∉ Y) :
    IsCompl (Y.comap (Y ⊔ Submodule.span ℝ {y₀}).subtype)
      ((Submodule.span ℝ {y₀}).comap (Y ⊔ Submodule.span ℝ {y₀}).subtype) := by
  have hdisj : Disjoint Y (Submodule.span ℝ {y₀}) := by
    rw [Submodule.disjoint_def]
    intro x hxY hxspan
    obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.mp hxspan
    by_cases ht : t = 0
    · simp [ht]
    · exfalso
      have hmem : t⁻¹ • (t • y₀) ∈ Y := Y.smul_mem t⁻¹ hxY
      rw [inv_smul_smul₀ ht] at hmem
      exact hy₀ hmem
  rw [isCompl_iff, disjoint_iff, codisjoint_iff]
  constructor
  · rw [eq_bot_iff]
    rintro ⟨x, hxV⟩ ⟨hxY, hxL⟩
    exact Subtype.ext (Submodule.disjoint_def.mp hdisj x hxY hxL)
  · rw [eq_top_iff]
    rintro ⟨x, hxV⟩ -
    obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.mp hxV
    have hadd : (⟨y + z, hxV⟩ : ↥(Y ⊔ Submodule.span ℝ {y₀})) =
        ⟨y, Submodule.mem_sup_left hy⟩ + ⟨z, Submodule.mem_sup_right hz⟩ := rfl
    rw [hadd]
    exact Submodule.add_mem_sup hy hz

/-- When `y₀ ∉ Y` and `Y` is finite-dimensional, the continuous linear functional extracting the
`y₀`-coordinate on `Y ⊔ Submodule.span ℝ {y₀}`. -/
private noncomputable def coordOnSpan {Y : Submodule ℝ E} [FiniteDimensional ℝ Y] {y₀ : E}
    (hy₀ : y₀ ∉ Y) : ↥(Y ⊔ Submodule.span ℝ {y₀}) →L[ℝ] ℝ := by
  have hy₀_ne : y₀ ≠ 0 := fun h ↦ hy₀ (h ▸ Y.zero_mem)
  have : FiniteDimensional ℝ ↥(Y ⊔ Submodule.span ℝ {y₀}) :=
    Submodule.finiteDimensional_sup Y (Submodule.span ℝ {y₀})
  let V := Y ⊔ Submodule.span ℝ {y₀}
  let e : (Submodule.span ℝ {y₀}) ≃ₗ[ℝ] ℝ :=
    (LinearEquiv.toSpanNonzeroSingleton ℝ E y₀ hy₀_ne).symm
  let pL : V →ₗ[ℝ] ((Submodule.span ℝ {y₀}).comap V.subtype) :=
    ((Submodule.span ℝ {y₀}).comap V.subtype).projectionOnto
      (Y.comap V.subtype) (isCompl_comap_span hy₀).symm
  let toSpan : ((Submodule.span ℝ {y₀}).comap V.subtype) →ₗ[ℝ] Submodule.span ℝ {y₀} :=
    { toFun := fun z ↦ ⟨z.val.val, z.property⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  exact (e.toLinearMap.comp (toSpan.comp pL)).toContinuousLinearMap

private lemma coordOnSpan_apply {Y : Submodule ℝ E} [FiniteDimensional ℝ Y] {y₀ : E}
    (hy₀ : y₀ ∉ Y) {y : E} (hy : y ∈ Y) (t : ℝ)
    (hmem : y + t • y₀ ∈ Y ⊔ Submodule.span ℝ {y₀}) :
    coordOnSpan hy₀ ⟨y + t • y₀, hmem⟩ = t := by
  have hy₀_ne : y₀ ≠ 0 := fun h ↦ hy₀ (h ▸ Y.zero_mem)
  set V := Y ⊔ Submodule.span ℝ {y₀}
  have hyV : y ∈ V := Submodule.mem_sup_left hy
  have htV : t • y₀ ∈ V :=
    Submodule.mem_sup_right (Submodule.smul_mem _ t (Submodule.subset_span (mem_singleton y₀)))
  have hsplit : (⟨y + t • y₀, hmem⟩ : V) = ⟨y, hyV⟩ + ⟨t • y₀, htV⟩ := rfl
  rw [hsplit, map_add]
  have hzero : coordOnSpan hy₀ ⟨y, hyV⟩ = 0 := by
    simp only [coordOnSpan, LinearMap.coe_toContinuousLinearMap', LinearMap.comp_apply]
    rw [Submodule.projectionOnto_apply_of_mem_right (isCompl_comap_span hy₀).symm hy]
    simp
  have hone : coordOnSpan hy₀ ⟨t • y₀, htV⟩ = t := by
    simp only [coordOnSpan, LinearMap.coe_toContinuousLinearMap', LinearMap.comp_apply]
    have hmemL : (⟨t • y₀, htV⟩ : V) ∈ (Submodule.span ℝ {y₀}).comap V.subtype :=
      Submodule.smul_mem _ t (Submodule.subset_span (mem_singleton y₀))
    rw [Submodule.projectionOnto_apply_of_mem_left (isCompl_comap_span hy₀).symm hmemL]
    have harg : (⟨t • y₀, hmemL⟩ : Submodule.span ℝ {y₀}) =
        LinearEquiv.toSpanNonzeroSingleton ℝ E y₀ hy₀_ne t := rfl
    change (LinearEquiv.toSpanNonzeroSingleton ℝ E y₀ hy₀_ne).symm ⟨t • y₀, hmemL⟩ = t
    rw [harg, LinearEquiv.symm_apply_apply]
  rw [hzero, zero_add, hone]

/-- **Compactness of the linking half-ball**: whenever `Y` is finite-dimensional,
`linkingHalfBall Y y₀ R` is compact in `E`. -/
theorem isCompact_linkingHalfBall {Y : Submodule ℝ E} [FiniteDimensional ℝ Y] (y₀ : E) (R : ℝ) :
    IsCompact (linkingHalfBall Y y₀ R) := by
  let V : Submodule ℝ E := Y ⊔ Submodule.span ℝ {y₀}
  have hfinV : FiniteDimensional ℝ V := Submodule.finiteDimensional_sup Y (Submodule.span ℝ {y₀})
  have hV_closed : IsClosed (V : Set E) := V.isClosed_of_finiteDimensional
  have hQ_sub : linkingHalfBall Y y₀ R ⊆ closedBall (0 : E) R ∩ (V : Set E) := fun u hu ↦
    ⟨by rcases hu with ⟨_, _, _, _, _, hnorm⟩; simpa [mem_closedBall, dist_zero_right] using hnorm,
      linkingHalfBall_subset_sup_span Y y₀ R hu⟩
  have hcomp_ballV : IsCompact (closedBall (0 : E) R ∩ (V : Set E)) := by
    have heq : closedBall (0 : E) R ∩ (V : Set E) = Subtype.val '' (closedBall (0 : V) R) := by
      ext x
      constructor
      · rintro ⟨hxball, hxV⟩
        exact ⟨⟨x, hxV⟩, by simpa [mem_closedBall, dist_zero_right] using hxball, rfl⟩
      · rintro ⟨⟨x, hxV⟩, hxball, rfl⟩
        exact ⟨by simpa [mem_closedBall, dist_zero_right] using hxball, hxV⟩
    rw [heq]
    exact (isCompact_closedBall (0 : V) R).image continuous_subtypeVal
  refine hcomp_ballV.of_isClosed_subset ?_ hQ_sub
  by_cases hy₀ : y₀ ∈ Y
  · have hQ_eq : linkingHalfBall Y y₀ R = closedBall (0 : E) R ∩ (Y : Set E) := by
      ext u
      simp only [mem_linkingHalfBall_iff, mem_inter_iff, mem_closedBall, dist_zero_right,
        SetLike.mem_coe]
      exact ⟨fun ⟨y, hy, t, _, h, hnorm⟩ ↦ ⟨hnorm, h ▸ Y.add_mem hy (Y.smul_mem t hy₀)⟩,
        fun ⟨hnorm, huY⟩ ↦ ⟨u, huY, 0, le_rfl, by simp, hnorm⟩⟩
    rw [hQ_eq]
    exact isClosed_closedBall.inter Y.isClosed_of_finiteDimensional
  · let c : V →L[ℝ] ℝ := coordOnSpan hy₀
    have hpre : (Subtype.val : V → E) ⁻¹' linkingHalfBall Y y₀ R =
        {v : V | 0 ≤ c v ∧ ‖(v : E)‖ ≤ R} := by
      ext v
      simp only [mem_preimage, mem_linkingHalfBall_iff, mem_ofPred_eq]
      constructor
      · rintro ⟨y, hy, t, ht, hv, hnorm⟩
        have hcv : c v = t := by
          have hv' : v = ⟨y + t • y₀, hv ▸ v.property⟩ := Subtype.ext hv
          rw [hv']
          exact coordOnSpan_apply hy₀ hy t (hv ▸ v.property)
        exact ⟨hcv ▸ ht, hnorm⟩
      · rintro ⟨hcv, hnorm⟩
        obtain ⟨y, hy, z, hz, hv⟩ := Submodule.mem_sup.mp v.property
        obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.mp hz
        have hct : c v = t := by
          have hv' : v = ⟨y + t • y₀, hv.symm ▸ v.property⟩ := Subtype.ext hv.symm
          rw [hv']
          exact coordOnSpan_apply hy₀ hy t (hv.symm ▸ v.property)
        exact ⟨y, hy, t, hct ▸ hcv, hv.symm, hnorm⟩
    have hclosed_V : IsClosed ((Subtype.val : V → E) ⁻¹' linkingHalfBall Y y₀ R) := by
      rw [hpre]
      exact (isClosed_le continuous_const c.continuous).inter
        (isClosed_le continuous_subtypeVal.norm continuous_const)
    have himg : Subtype.val '' ((Subtype.val : V → E) ⁻¹' linkingHalfBall Y y₀ R) =
        linkingHalfBall Y y₀ R :=
      image_preimage_eq_of_subset (Subtype.range_coe.symm ▸ linkingHalfBall_subset_sup_span Y y₀ R)
    rw [← himg]
    exact hV_closed.isClosedEmbedding_subtypeVal.isClosedMap _ hclosed_V

/-- **Closedness of the linking half-ball**: whenever `Y` is finite-dimensional,
`linkingHalfBall Y y₀ R` is closed in `E`. -/
theorem isClosed_linkingHalfBall {Y : Submodule ℝ E} [FiniteDimensional ℝ Y] (y₀ : E) (R : ℝ) :
    IsClosed (linkingHalfBall Y y₀ R) :=
  (isCompact_linkingHalfBall y₀ R).isClosed

/-- **Closedness of the linking half-ball boundary**: whenever `Y` is finite-dimensional,
`linkingHalfBallBoundary Y y₀ R` is closed in `E`. -/
theorem isClosed_linkingHalfBallBoundary {Y : Submodule ℝ E} [FiniteDimensional ℝ Y]
    (y₀ : E) (R : ℝ) : IsClosed (linkingHalfBallBoundary Y y₀ R) := by
  have heq : linkingHalfBallBoundary Y y₀ R =
      (closedBall (0 : E) R ∩ (Y : Set E)) ∪
        (linkingHalfBall Y y₀ R ∩ sphere (0 : E) R) := by
    ext u
    simp only [mem_linkingHalfBallBoundary_iff, mem_union, mem_inter_iff, mem_closedBall,
      dist_zero_right, SetLike.mem_coe, mem_linkingHalfBall_iff, mem_sphere_iff_norm, sub_zero]
    constructor
    · rintro ⟨y, hy, t, ht, rfl, ⟨rfl, hnorm⟩ | heq⟩
      · left; simp only [zero_smul, add_zero] at hnorm ⊢; exact ⟨hnorm, hy⟩
      · right; exact ⟨⟨y, hy, t, ht, rfl, heq.le⟩, heq⟩
    · rintro (⟨hnorm, huY⟩ | ⟨⟨y, hy, t, ht, rfl, -⟩, heq⟩)
      · exact ⟨u, huY, 0, le_rfl, by simp, Or.inl ⟨rfl, hnorm⟩⟩
      · exact ⟨y, hy, t, ht, rfl, Or.inr heq⟩
  rw [heq]
  exact (isClosed_closedBall.inter Y.isClosed_of_finiteDimensional).union
    ((isClosed_linkingHalfBall y₀ R).inter isClosed_sphere)

/-- **Compactness of the linking half-ball boundary**: whenever `Y` is finite-dimensional,
`linkingHalfBallBoundary Y y₀ R` is compact in `E`. -/
theorem isCompact_linkingHalfBallBoundary {Y : Submodule ℝ E} [FiniteDimensional ℝ Y]
    (y₀ : E) (R : ℝ) : IsCompact (linkingHalfBallBoundary Y y₀ R) :=
  (isCompact_linkingHalfBall y₀ R).of_isClosed_subset
    (isClosed_linkingHalfBallBoundary y₀ R) (linkingHalfBallBoundary_subset Y y₀ R)

end LinkingGeometry

/-! ### Admissible linking maps and minimax level -/

section LinkingMinimax

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The canonical inclusion map `linkingHalfBall Y y₀ R → E` as a continuous map. -/
def linkingHalfBallInclusion (Y : Submodule ℝ E) (y₀ : E) (R : ℝ) :
    C(linkingHalfBall Y y₀ R, E) :=
  ⟨Subtype.val, continuous_subtypeVal⟩

/-- Definitional equality for `PaperLib.CalculusOfVariations.linkingHalfBallInclusion`. -/
theorem linkingHalfBallInclusion_def (Y : Submodule ℝ E) (y₀ : E) (R : ℝ) :
    (linkingHalfBallInclusion Y y₀ R : linkingHalfBall Y y₀ R → E) = Subtype.val := by rfl

/-- Evaluation of `PaperLib.CalculusOfVariations.linkingHalfBallInclusion`. -/
@[simp, grind =]
theorem linkingHalfBallInclusion_apply (Y : Submodule ℝ E) (y₀ : E) (R : ℝ)
    (u : linkingHalfBall Y y₀ R) :
    linkingHalfBallInclusion Y y₀ R u = u.val := by rfl

/-- The subtype-level boundary `Subtype.val ⁻¹' linkingHalfBallBoundary Y y₀ R` inside
`linkingHalfBall Y y₀ R`. -/
def linkingHalfBallSubtypeBoundary (Y : Submodule ℝ E) (y₀ : E) (R : ℝ) :
    Set (linkingHalfBall Y y₀ R) :=
  Subtype.val ⁻¹' linkingHalfBallBoundary Y y₀ R

/-- Definitional equality for `PaperLib.CalculusOfVariations.linkingHalfBallSubtypeBoundary`. -/
theorem linkingHalfBallSubtypeBoundary_def (Y : Submodule ℝ E) (y₀ : E) (R : ℝ) :
    linkingHalfBallSubtypeBoundary Y y₀ R = Subtype.val ⁻¹' linkingHalfBallBoundary Y y₀ R := by
  rfl

/-- Membership characterization for
`PaperLib.CalculusOfVariations.linkingHalfBallSubtypeBoundary`. -/
@[simp, grind =]
theorem mem_linkingHalfBallSubtypeBoundary_iff {Y : Submodule ℝ E} {y₀ : E} {R : ℝ}
    {u : linkingHalfBall Y y₀ R} :
    u ∈ linkingHalfBallSubtypeBoundary Y y₀ R ↔ u.val ∈ linkingHalfBallBoundary Y y₀ R := Iff.rfl

/-- The subtype-level boundary is closed in `linkingHalfBall Y y₀ R` when `Y` is
finite-dimensional. -/
theorem isClosed_linkingHalfBallSubtypeBoundary {Y : Submodule ℝ E} [FiniteDimensional ℝ Y]
    (y₀ : E) (R : ℝ) : IsClosed (linkingHalfBallSubtypeBoundary Y y₀ R) :=
  (isClosed_linkingHalfBallBoundary y₀ R).preimage continuous_subtypeVal

/-- The set of *admissible linking maps* `ρ : C(linkingHalfBall Y y₀ R, E)` that coincide with the
identity on `linkingHalfBallBoundary Y y₀ R`. -/
def linkingAdmissibleSet (Y : Submodule ℝ E) (y₀ : E) (R : ℝ) :
    Set C(linkingHalfBall Y y₀ R, E) :=
  {ρ | ∀ u : linkingHalfBall Y y₀ R, u.val ∈ linkingHalfBallBoundary Y y₀ R → ρ u = u.val}

/-- Definitional equality for `PaperLib.CalculusOfVariations.linkingAdmissibleSet`. -/
theorem linkingAdmissibleSet_def (Y : Submodule ℝ E) (y₀ : E) (R : ℝ) :
    linkingAdmissibleSet Y y₀ R =
      {ρ | ∀ u : linkingHalfBall Y y₀ R, u.val ∈ linkingHalfBallBoundary Y y₀ R → ρ u = u.val} := by
  rfl

/-- Membership characterization for `PaperLib.CalculusOfVariations.linkingAdmissibleSet`. -/
@[grind =]
theorem mem_linkingAdmissibleSet_iff {Y : Submodule ℝ E} {y₀ : E} {R : ℝ}
    {ρ : C(linkingHalfBall Y y₀ R, E)} :
    ρ ∈ linkingAdmissibleSet Y y₀ R ↔
      ∀ u : linkingHalfBall Y y₀ R, u.val ∈ linkingHalfBallBoundary Y y₀ R → ρ u = u.val := Iff.rfl

/-- `linkingAdmissibleSet Y y₀ R` coincides with `TauCeti.minimaxPathSpace` for the boundary
`linkingHalfBallSubtypeBoundary Y y₀ R` and the inclusion `linkingHalfBallInclusion`. -/
theorem linkingAdmissibleSet_eq_minimaxPathSpace (Y : Submodule ℝ E) (y₀ : E) (R : ℝ) :
    linkingAdmissibleSet Y y₀ R =
      TauCeti.minimaxPathSpace (linkingHalfBallSubtypeBoundary Y y₀ R)
        (linkingHalfBallInclusion Y y₀ R) := by rfl

/-- The canonical inclusion `linkingHalfBallInclusion Y y₀ R` belongs to
`linkingAdmissibleSet Y y₀ R`. -/
theorem id_mem_linkingAdmissibleSet (Y : Submodule ℝ E) (y₀ : E) (R : ℝ) :
    linkingHalfBallInclusion Y y₀ R ∈ linkingAdmissibleSet Y y₀ R :=
  fun _ _ ↦ rfl

/-- The *linking minimax level*
`c = inf_{ρ ∈ linkingAdmissibleSet Y y₀ R} sup_{u ∈ linkingHalfBall Y y₀ R} φ (ρ u)`,
defined to match `TauCeti.minimaxValue` directly. -/
noncomputable def linkingMinimaxLevel (φ : E → ℝ) (Y : Submodule ℝ E) (y₀ : E) (R : ℝ) : ℝ :=
  TauCeti.minimaxValue φ (linkingHalfBallSubtypeBoundary Y y₀ R)
    (linkingHalfBallInclusion Y y₀ R)

/-- Definitional equality for `PaperLib.CalculusOfVariations.linkingMinimaxLevel` in terms of
`TauCeti.minimaxValue`. -/
theorem linkingMinimaxLevel_def (φ : E → ℝ) (Y : Submodule ℝ E) (y₀ : E) (R : ℝ) :
    linkingMinimaxLevel φ Y y₀ R =
      TauCeti.minimaxValue φ (linkingHalfBallSubtypeBoundary Y y₀ R)
        (linkingHalfBallInclusion Y y₀ R) := by rfl

/-- Characterization of `PaperLib.CalculusOfVariations.linkingMinimaxLevel` as
`sInf ((fun ρ ↦ sSup (Set.range (φ ∘ ρ))) '' linkingAdmissibleSet Y y₀ R)`. -/
theorem linkingMinimaxLevel_eq_sInf_sSup (φ : E → ℝ) (Y : Submodule ℝ E) (y₀ : E) (R : ℝ) :
    linkingMinimaxLevel φ Y y₀ R =
      sInf ((fun ρ : C(linkingHalfBall Y y₀ R, E) ↦ sSup (range (φ ∘ ρ))) ''
        linkingAdmissibleSet Y y₀ R) := by rfl

/-- Characterization of `PaperLib.CalculusOfVariations.linkingMinimaxLevel` in subtype
`⨅`/`⨆` form. -/
theorem linkingMinimaxLevel_eq_iInf_iSup (φ : E → ℝ) (Y : Submodule ℝ E) (y₀ : E) (R : ℝ) :
    linkingMinimaxLevel φ Y y₀ R =
      ⨅ ρ : linkingAdmissibleSet Y y₀ R, ⨆ u : linkingHalfBall Y y₀ R, φ (ρ.val u) := by
  rw [linkingMinimaxLevel_eq_sInf_sSup, iInf]
  congr 1
  ext r
  simp only [mem_image, mem_range, Subtype.exists]
  exact ⟨fun ⟨ρ, hρ, h⟩ ↦ ⟨ρ, hρ, h⟩, fun ⟨ρ, hρ, h⟩ ↦ ⟨ρ, hρ, h⟩⟩

end LinkingMinimax

/-! ### Topological linking intersection theorem via Brouwer degree -/

section LinkingIntersection

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Topological linking intersection theorem.** Let `Y, Z` be complementary subspaces of a real
normed space `E` with `Y` finite-dimensional and `Z` closed. Let `0 < r₁ < r₂` and let `y₀ ∈ Z`
satisfy `‖y₀‖ = r₁`. Then every continuous map `ρ ∈ linkingAdmissibleSet Y y₀ r₂` intersects the
sphere `{z ∈ Z | ‖z‖ = r₁}`: there exists `u : linkingHalfBall Y y₀ r₂` such that
`ρ u ∈ Z` and `‖ρ u‖ = r₁`. -/
theorem exists_mem_sphere_inter_of_mem_linkingAdmissibleSet {Y Z : Submodule ℝ E}
    [FiniteDimensional ℝ Y] (hcompl : IsCompl Y Z) (hZ : IsClosed (Z : Set E))
    {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr₁₂ : r₁ < r₂) {y₀ : E} (hy₀ : y₀ ∈ Z) (hy₀_norm : ‖y₀‖ = r₁)
    {ρ : C(linkingHalfBall Y y₀ r₂, E)} (hρ : ρ ∈ linkingAdmissibleSet Y y₀ r₂) :
    ∃ u : linkingHalfBall Y y₀ r₂, ρ u ∈ Z ∧ ‖ρ u‖ = r₁ := by
  classical
  have hy₀_ne : y₀ ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hy₀_norm; linarith
  have hy₀_notY : y₀ ∉ Y := fun hy₀Y ↦
    hy₀_ne (Submodule.disjoint_def.mp hcompl.disjoint y₀ hy₀Y hy₀)
  have htopYZ : Submodule.IsTopCompl Y Z :=
    (Submodule.IsCompl.isTopCompl_of_isClosed_of_finiteDimensional hcompl.symm hZ).symm
  let P : E →L[ℝ] E := Y.projectionL Z htopYZ
  let V : Submodule ℝ E := Y ⊔ Submodule.span ℝ {y₀}
  have hfinV : FiniteDimensional ℝ V := Submodule.finiteDimensional_sup Y (Submodule.span ℝ {y₀})
  let c : V →L[ℝ] ℝ := coordOnSpan hy₀_notY
  let Ω : Set V := {v : V | 0 < c v ∧ ‖(v : E)‖ < r₂}
  let Q_V : Set V := {v : V | 0 ≤ c v ∧ ‖(v : E)‖ ≤ r₂}
  have hΩ_open : IsOpen Ω :=
    (isOpen_lt continuous_const c.continuous).inter
      (isOpen_lt continuous_subtypeVal.norm continuous_const)
  have hΩ_bdd : Bornology.IsBounded Ω :=
    (Metric.isBounded_iff_subset_closedBall (0 : V)).mpr
      ⟨r₂, fun v hv ↦ by simpa [mem_closedBall, dist_zero_right] using hv.2.le⟩
  have hy₀_memV : y₀ ∈ V := Submodule.mem_sup_right (Submodule.subset_span (mem_singleton y₀))
  let v₀ : V := ⟨y₀, hy₀_memV⟩
  have hcv₀ : c v₀ = 1 := by
    have hv₀_eq : v₀ = ⟨0 + (1 : ℝ) • y₀, by simpa using hy₀_memV⟩ := Subtype.ext (by simp [v₀])
    rw [hv₀_eq]
    exact coordOnSpan_apply hy₀_notY Y.zero_mem 1 _
  have hv₀_memΩ : v₀ ∈ Ω := ⟨by rw [hcv₀]; exact one_pos, by simpa [v₀, hy₀_norm] using hr₁₂⟩
  have hmem_QV (v : V) : v ∈ Q_V ↔ (v : E) ∈ linkingHalfBall Y y₀ r₂ := by
    constructor
    · rintro ⟨hcv, hnorm⟩
      obtain ⟨y, hy, z, hz, hv⟩ := Submodule.mem_sup.mp v.property
      obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.mp hz
      have hct : c v = t := by
        have hv' : v = ⟨y + t • y₀, hv.symm ▸ v.property⟩ := Subtype.ext hv.symm
        rw [hv']; exact coordOnSpan_apply hy₀_notY hy t _
      exact ⟨y, hy, t, hct ▸ hcv, hv.symm, hnorm⟩
    · rintro ⟨y, hy, t, ht, hv, hnorm⟩
      have hct : c v = t := by
        have hv' : v = ⟨y + t • y₀, hv ▸ v.property⟩ := Subtype.ext hv
        rw [hv']; exact coordOnSpan_apply hy₀_notY hy t _
      exact ⟨hct ▸ ht, hnorm⟩
  have hcl_eq : closure Ω = Q_V := by
    refine Subset.antisymm
      (closure_minimal (fun v hv ↦ ⟨hv.1.le, hv.2.le⟩)
        ((isClosed_le continuous_const c.continuous).inter
          (isClosed_le continuous_subtypeVal.norm continuous_const)))
      fun v hv ↦ Metric.mem_closure_iff.mpr fun ε hε ↦ ?_
    let θ : ℝ := min (1 / 2) (ε / (2 * (‖v - v₀‖ + 1)))
    have hθ_pos : 0 < θ := lt_min (by norm_num) (div_pos hε (by positivity))
    have hθ_lt1 : θ < 1 := (min_le_left _ _).trans_lt (by norm_num)
    let w : V := (1 - θ) • v + θ • v₀
    refine ⟨w, ⟨?_, ?_⟩, ?_⟩
    · have hcw : c w = (1 - θ) * c v + θ * 1 := by
        simp [w, map_add, map_smul, smul_eq_mul, hcv₀]
      rw [hcw]; nlinarith [hv.1]
    · have hnorm_w : ‖(w : E)‖ ≤ (1 - θ) * ‖(v : E)‖ + θ * ‖y₀‖ := by
        change ‖(1 - θ) • (v : E) + θ • y₀‖ ≤ _
        refine (norm_add_le _ _).trans ?_
        rw [norm_smul, norm_smul, Real.norm_of_nonneg (by linarith), Real.norm_of_nonneg hθ_pos.le]
      rw [hy₀_norm] at hnorm_w; nlinarith [hv.2]
    · have hdiff : v - w = θ • (v - v₀) := by dsimp only [w]; module
      rw [dist_eq_norm, hdiff, norm_smul, Real.norm_of_nonneg hθ_pos.le]
      have h1 : θ * ‖v - v₀‖ ≤ (ε / (2 * (‖v - v₀‖ + 1))) * ‖v - v₀‖ :=
        mul_le_mul_of_nonneg_right (min_le_right _ _) (norm_nonneg _)
      have h2 : (ε / (2 * (‖v - v₀‖ + 1))) * ‖v - v₀‖ < ε := by
        rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]; nlinarith [norm_nonneg (v - v₀)]
      exact h1.trans_lt h2
  have hfront_mem (v : V) (hv : v ∈ frontier Ω) :
      (v : E) ∈ linkingHalfBallBoundary Y y₀ r₂ := by
    rw [hΩ_open.frontier_eq, hcl_eq] at hv
    obtain ⟨y, hy, t, ht, hv_eq, hnorm⟩ := (hmem_QV v).mp hv.1
    have hct : c v = t := by
      have hv' : v = ⟨y + t • y₀, hv_eq ▸ v.property⟩ := Subtype.ext hv_eq
      rw [hv']; exact coordOnSpan_apply hy₀_notY hy t _
    refine ⟨y, hy, t, ht, hv_eq, ?_⟩
    by_cases ht0 : t = 0
    · exact Or.inl ⟨ht0, hnorm⟩
    · right
      have ht_pos : 0 < c v := hct.symm ▸ lt_of_le_of_ne ht (Ne.symm ht0)
      exact le_antisymm hnorm (not_lt.mp fun hlt ↦ hv.2 ⟨ht_pos, hlt⟩)
  let F : V → V := fun v ↦
    if hv : v ∈ Q_V then
      let w : E := ρ ⟨v.val, (hmem_QV v).mp hv⟩
      ⟨P w + (‖w - P w‖ / r₁) • y₀,
        Submodule.add_mem _ (Submodule.mem_sup_left (Submodule.projectionL_apply_mem htopYZ w))
          (Submodule.mem_sup_right
            (Submodule.smul_mem _ _ (Submodule.subset_span (mem_singleton y₀))))⟩
    else 0
  have hF_apply {v : V} (hv : v ∈ Q_V) :
      (F v : E) = P (ρ ⟨v.val, (hmem_QV v).mp hv⟩) +
        (‖ρ ⟨v.val, (hmem_QV v).mp hv⟩ - P (ρ ⟨v.val, (hmem_QV v).mp hv⟩)‖ / r₁) • y₀ := by
    simp [F, hv]
  have hF_cont : ContinuousOn F (closure Ω) := by
    rw [hcl_eq]
    have hρ_cont : Continuous (fun v : Q_V ↦ ρ ⟨v.val.val, (hmem_QV v.val).mp v.property⟩) :=
      ρ.continuous.comp ((continuous_subtypeVal.comp continuous_subtypeVal).subtype_mk _)
    refine continuousOn_iff_continuous_domRestrict.mpr (Continuous.subtype_mk ?_ _)
    have h1 : Continuous (fun v : Q_V ↦ P (ρ ⟨v.val.val, (hmem_QV v.val).mp v.property⟩)) :=
      P.continuous.comp hρ_cont
    have h2 : Continuous (fun v : Q_V ↦
        (‖ρ ⟨v.val.val, (hmem_QV v.val).mp v.property⟩ -
            P (ρ ⟨v.val.val, (hmem_QV v.val).mp v.property⟩)‖ / r₁) • y₀) :=
      (((hρ_cont.sub h1).norm.div_const r₁).smul continuous_const)
    exact (h1.add h2).congr fun v ↦ (hF_apply v.property).symm
  have hF_front (v : V) (hv : v ∈ frontier Ω) : F v = v := by
    have hvQ : v ∈ Q_V := hcl_eq ▸ frontier_subset_closure hv
    have hρv : ρ ⟨v.val, (hmem_QV v).mp hvQ⟩ = v.val :=
      hρ ⟨v.val, (hmem_QV v).mp hvQ⟩ (hfront_mem v hv)
    obtain ⟨y, hy, t, ht, hv_eq, -⟩ := (hmem_QV v).mp hvQ
    apply Subtype.ext
    rw [hF_apply hvQ, hρv, hv_eq]
    have hPy : P y = y := Submodule.projectionL_apply_left htopYZ ⟨y, hy⟩
    have hPy₀ : P y₀ = 0 := Submodule.projectionL_apply_right htopYZ ⟨y₀, hy₀⟩
    have hPv : P (y + t • y₀) = y := by
      rw [map_add, map_smul, hPy, hPy₀, smul_zero, add_zero]
    rw [hPv, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht, hy₀_norm,
      mul_div_cancel_right₀ t hr₁.ne']
  have hdeg_eq : TauCeti.brouwerDegree F Ω v₀ = TauCeti.brouwerDegree id Ω v₀ := by
    refine TauCeti.brouwerDegree_eq_of_segment_ne hΩ_open hΩ_bdd hF_cont continuousOn_id
      fun t _ v hv heq ↦ ?_
    rw [hF_front v hv, id_eq] at heq
    have hsimp : (1 - t) • v + t • v = v := by module
    rw [hsimp] at heq
    exact (hΩ_open.frontier_eq ▸ hv).2 (heq ▸ hv₀_memΩ)
  have hdeg_one : TauCeti.brouwerDegree F Ω v₀ = 1 :=
    hdeg_eq.trans (TauCeti.brouwerDegree_id_of_mem hΩ_open hv₀_memΩ)
  obtain ⟨v, hvΩ, hFv⟩ :=
    TauCeti.exists_mem_and_eq_of_brouwerDegree_ne_zero (by rw [hdeg_one]; exact one_ne_zero)
  have hvQ : v ∈ Q_V := hcl_eq ▸ subset_closure hvΩ
  let u : linkingHalfBall Y y₀ r₂ := ⟨v.val, (hmem_QV v).mp hvQ⟩
  have hFv_val : P (ρ u) + (‖ρ u - P (ρ u)‖ / r₁) • y₀ = y₀ := by
    have h1 := congrArg Subtype.val hFv
    rwa [hF_apply hvQ] at h1
  have hP_zero : P (ρ u) = 0 := by
    have hdiff : P (ρ u) = (1 - ‖ρ u - P (ρ u)‖ / r₁) • y₀ := by
      calc P (ρ u) = y₀ - (‖ρ u - P (ρ u)‖ / r₁) • y₀ := eq_sub_of_add_eq hFv_val
        _ = (1 - ‖ρ u - P (ρ u)‖ / r₁) • y₀ := by module
    exact Submodule.disjoint_def.mp hcompl.disjoint _
      (Submodule.projectionL_apply_mem htopYZ (ρ u)) (hdiff ▸ Z.smul_mem _ hy₀)
  refine ⟨u, (Submodule.projectionL_apply_eq_zero_iff htopYZ).mp hP_zero, ?_⟩
  rw [hP_zero, zero_add, sub_zero] at hFv_val
  have hscal : ‖ρ u‖ / r₁ = 1 := by
    have hsub : (‖ρ u‖ / r₁ - 1) • y₀ = 0 := by rw [sub_smul, one_smul, hFv_val, sub_self]
    rcases smul_eq_zero.mp hsub with h0 | hy0
    · linarith
    · exact (hy₀_ne hy0).elim
  exact (div_eq_one_iff_eq hr₁.ne').mp hscal

/-- Lower bound on every admissible path supremum from a lower bound on the linking sphere
`{z ∈ Z | ‖z‖ = r₁}`. -/
theorem le_pathSupremum_of_mem_linkingAdmissibleSet {Y Z : Submodule ℝ E}
    [FiniteDimensional ℝ Y] (hcompl : IsCompl Y Z) (hZ : IsClosed (Z : Set E))
    {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr₁₂ : r₁ < r₂) {y₀ : E} (hy₀ : y₀ ∈ Z) (hy₀_norm : ‖y₀‖ = r₁)
    {φ : E → ℝ} (hφ : Continuous φ) {α : ℝ} (hsphere : ∀ z ∈ Z, ‖z‖ = r₁ → α ≤ φ z)
    {ρ : C(linkingHalfBall Y y₀ r₂, E)} (hρ : ρ ∈ linkingAdmissibleSet Y y₀ r₂) :
    α ≤ TauCeti.pathSupremum φ ρ := by
  have : CompactSpace (linkingHalfBall Y y₀ r₂) :=
    isCompact_iff_compactSpace.mp (isCompact_linkingHalfBall y₀ r₂)
  obtain ⟨u, huZ, hu_norm⟩ :=
    exists_mem_sphere_inter_of_mem_linkingAdmissibleSet hcompl hZ hr₁ hr₁₂ hy₀ hy₀_norm hρ
  exact (hsphere (ρ u) huZ hu_norm).trans (TauCeti.le_pathSupremum hφ ρ u)

/-- Under a uniform lower bound on the linking sphere, the set of admissible path suprema is
bounded below. -/
theorem bddBelow_pathSupremum_linkingAdmissibleSet {Y Z : Submodule ℝ E}
    [FiniteDimensional ℝ Y] (hcompl : IsCompl Y Z) (hZ : IsClosed (Z : Set E))
    {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr₁₂ : r₁ < r₂) {y₀ : E} (hy₀ : y₀ ∈ Z) (hy₀_norm : ‖y₀‖ = r₁)
    {φ : E → ℝ} (hφ : Continuous φ) {α : ℝ} (hsphere : ∀ z ∈ Z, ‖z‖ = r₁ → α ≤ φ z) :
    BddBelow (TauCeti.pathSupremum φ '' linkingAdmissibleSet Y y₀ r₂) :=
  ⟨α, by rintro _ ⟨ρ, hρ, rfl⟩; exact
    le_pathSupremum_of_mem_linkingAdmissibleSet hcompl hZ hr₁ hr₁₂ hy₀ hy₀_norm hφ hsphere hρ⟩

/-- Any lower bound `α` on the linking sphere `{z ∈ Z | ‖z‖ = r₁}` bounds
`linkingMinimaxLevel φ Y y₀ r₂` from below. -/
theorem le_linkingMinimaxLevel {Y Z : Submodule ℝ E}
    [FiniteDimensional ℝ Y] (hcompl : IsCompl Y Z) (hZ : IsClosed (Z : Set E))
    {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr₁₂ : r₁ < r₂) {y₀ : E} (hy₀ : y₀ ∈ Z) (hy₀_norm : ‖y₀‖ = r₁)
    {φ : E → ℝ} (hφ : Continuous φ) {α : ℝ} (hsphere : ∀ z ∈ Z, ‖z‖ = r₁ → α ≤ φ z) :
    α ≤ linkingMinimaxLevel φ Y y₀ r₂ :=
  TauCeti.le_minimaxValue fun _ hρ ↦
    le_pathSupremum_of_mem_linkingAdmissibleSet hcompl hZ hr₁ hr₁₂ hy₀ hy₀_norm hφ hsphere hρ

end LinkingIntersection

/-! ### Rabinowitz's linking theorem -/

section RabinowitzLinkingTheorem

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- **Existence of a Cerami sequence at the linking minimax level.** Under the linking geometry
and strict boundary-sphere separation, every $C^1$ functional on a real Banach space admits a
Cerami sequence at `linkingMinimaxLevel φ Y y₀ r₂`. -/
theorem exists_isCeramiSeqAt_linkingMinimaxLevel {Y Z : Submodule ℝ E}
    [FiniteDimensional ℝ Y] (hcompl : IsCompl Y Z) (hZ : IsClosed (Z : Set E))
    {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr₁₂ : r₁ < r₂) {y₀ : E} (hy₀ : y₀ ∈ Z) (hy₀_norm : ‖y₀‖ = r₁)
    {φ : E → ℝ} (hφ : ContDiff ℝ 1 φ)
    (hsep : ∃ α : ℝ, (∀ u ∈ linkingHalfBallBoundary Y y₀ r₂, φ u < α) ∧
      (∀ z ∈ Z, ‖z‖ = r₁ → α ≤ φ z)) :
    ∃ u : ℕ → E, PaperLib.Analysis.CalculusOfVariations.IsCeramiSeqAt φ (fderiv ℝ φ)
      (linkingMinimaxLevel φ Y y₀ r₂) u := by
  obtain ⟨α, hbdry, hsphere⟩ := hsep
  have : CompactSpace (linkingHalfBall Y y₀ r₂) :=
    isCompact_iff_compactSpace.mp (isCompact_linkingHalfBall y₀ r₂)
  have : Nonempty (linkingHalfBall Y y₀ r₂) :=
    ⟨⟨0, zero_mem_linkingHalfBall (hr₁.le.trans hr₁₂.le)⟩⟩
  have hα_le : α ≤ linkingMinimaxLevel φ Y y₀ r₂ :=
    le_linkingMinimaxLevel hcompl hZ hr₁ hr₁₂ hy₀ hy₀_norm hφ.continuous hsphere
  have hbdd : BddBelow (TauCeti.pathSupremum φ ''
      TauCeti.minimaxPathSpace (linkingHalfBallSubtypeBoundary Y y₀ r₂)
        (linkingHalfBallInclusion Y y₀ r₂)) :=
    bddBelow_pathSupremum_linkingAdmissibleSet hcompl hZ hr₁ hr₁₂ hy₀ hy₀_norm hφ.continuous hsphere
  exact PaperLib.Analysis.CalculusOfVariations.exists_isCeramiSeqAt_minimaxValue
    (isClosed_linkingHalfBallSubtypeBoundary y₀ r₂)
    (PaperLib.Analysis.CalculusOfVariations.ContDiff.hasWeakStarGateauxDeriv hφ) hbdd
    fun u hu ↦ (hbdry u.val hu).trans_le hα_le

/-- **Existence of a Palais--Smale sequence at the linking minimax level.** Under the linking
geometry and strict boundary-sphere separation, every $C^1$ functional on a real Banach space
admits a Palais--Smale sequence at `linkingMinimaxLevel φ Y y₀ r₂`. -/
theorem exists_isPalaisSmaleSeqAt_linkingMinimaxLevel {Y Z : Submodule ℝ E}
    [FiniteDimensional ℝ Y] (hcompl : IsCompl Y Z) (hZ : IsClosed (Z : Set E))
    {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr₁₂ : r₁ < r₂) {y₀ : E} (hy₀ : y₀ ∈ Z) (hy₀_norm : ‖y₀‖ = r₁)
    {φ : E → ℝ} (hφ : ContDiff ℝ 1 φ)
    (hsep : ∃ α : ℝ, (∀ u ∈ linkingHalfBallBoundary Y y₀ r₂, φ u < α) ∧
      (∀ z ∈ Z, ‖z‖ = r₁ → α ≤ φ z)) :
    ∃ u : ℕ → E, TauCeti.IsPalaisSmaleSeqAt φ (linkingMinimaxLevel φ Y y₀ r₂) u := by
  obtain ⟨u, hu⟩ :=
    exists_isCeramiSeqAt_linkingMinimaxLevel hcompl hZ hr₁ hr₁₂ hy₀ hy₀_norm hφ hsep
  exact ⟨u, hu.isPalaisSmaleSeqAt⟩

/-- **Rabinowitz's Linking Theorem.** Let `E = Y ⊕ Z` be a real Banach space with `Y`
finite-dimensional and `Z` closed. Let `0 < r₁ < r₂`, `y₀ ∈ Z` with `‖y₀‖ = r₁`, and
`φ ∈ C¹(E, ℝ)` satisfy strict separation between `linkingHalfBallBoundary Y y₀ r₂` and the sphere
`{z ∈ Z | ‖z‖ = r₁}`, together with the Palais--Smale condition at
`c = linkingMinimaxLevel φ Y y₀ r₂`. Then `c` is a critical value of `φ` bounded below by every
lower bound of `φ` on `{z ∈ Z | ‖z‖ = r₁}`: there exists `u : E` with `φ u = c`,
`fderiv ℝ φ u = 0`, and `∀ α, (∀ z ∈ Z, ‖z‖ = r₁ → α ≤ φ z) → α ≤ φ u`. -/
theorem rabinowitz_linking {Y Z : Submodule ℝ E}
    [FiniteDimensional ℝ Y] (hcompl : IsCompl Y Z) (hZ : IsClosed (Z : Set E))
    {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr₁₂ : r₁ < r₂) {y₀ : E} (hy₀ : y₀ ∈ Z) (hy₀_norm : ‖y₀‖ = r₁)
    {φ : E → ℝ} (hφ : ContDiff ℝ 1 φ)
    (hsep : ∃ α : ℝ, (∀ u ∈ linkingHalfBallBoundary Y y₀ r₂, φ u < α) ∧
      (∀ z ∈ Z, ‖z‖ = r₁ → α ≤ φ z))
    (hps : TauCeti.IsPalaisSmaleAt φ (linkingMinimaxLevel φ Y y₀ r₂)) :
    ∃ u : E, φ u = linkingMinimaxLevel φ Y y₀ r₂ ∧ fderiv ℝ φ u = 0 ∧
      ∀ α, (∀ z ∈ Z, ‖z‖ = r₁ → α ≤ φ z) → α ≤ φ u := by
  obtain ⟨u_seq, hps_seq⟩ :=
    exists_isPalaisSmaleSeqAt_linkingMinimaxLevel hcompl hZ hr₁ hr₁₂ hy₀ hy₀_norm hφ hsep
  obtain ⟨u, σ, hσ, htend⟩ := (TauCeti.isPalaisSmaleAt_iff.mp hps) u_seq hps_seq
  have hsub := hps_seq.comp_strictMono hσ
  have hφ_eq : φ u = linkingMinimaxLevel φ Y y₀ r₂ :=
    tendsto_nhds_unique ((hφ.continuous.tendsto u).comp htend) hsub.tendsto_apply
  have hfd_zero : fderiv ℝ φ u = 0 :=
    tendsto_nhds_unique (((hφ.continuous_fderiv one_ne_zero).tendsto u).comp htend)
      hsub.tendsto_fderiv
  refine ⟨u, hφ_eq, hfd_zero, fun α hsphere ↦ hφ_eq ▸ ?_⟩
  exact le_linkingMinimaxLevel hcompl hZ hr₁ hr₁₂ hy₀ hy₀_norm hφ.continuous hsphere

/-- **Rabinowitz's Linking Theorem (`sSup < sInf` separation formulation).** Equivalent form using
`sSup (φ '' linkingHalfBallBoundary Y y₀ r₂) < sInf (φ '' {z ∈ Z | ‖z‖ = r₁})` (with `BddBelow` on
the sphere image) in place of an explicit separation constant `α`. -/
theorem rabinowitz_linking_of_sSup_lt_sInf {Y Z : Submodule ℝ E}
    [FiniteDimensional ℝ Y] (hcompl : IsCompl Y Z) (hZ : IsClosed (Z : Set E))
    {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr₁₂ : r₁ < r₂) {y₀ : E} (hy₀ : y₀ ∈ Z) (hy₀_norm : ‖y₀‖ = r₁)
    {φ : E → ℝ} (hφ : ContDiff ℝ 1 φ)
    (hbdd : BddBelow (φ '' {z ∈ Z | ‖z‖ = r₁}))
    (hsep : sSup (φ '' linkingHalfBallBoundary Y y₀ r₂) < sInf (φ '' {z ∈ Z | ‖z‖ = r₁}))
    (hps : TauCeti.IsPalaisSmaleAt φ (linkingMinimaxLevel φ Y y₀ r₂)) :
    ∃ u : E, φ u = linkingMinimaxLevel φ Y y₀ r₂ ∧ fderiv ℝ φ u = 0 ∧
      sInf (φ '' {z ∈ Z | ‖z‖ = r₁}) ≤ φ u := by
  have hbdry_comp : IsCompact (φ '' linkingHalfBallBoundary Y y₀ r₂) :=
    (isCompact_linkingHalfBallBoundary y₀ r₂).image hφ.continuous
  have hsep_const : ∃ α : ℝ, (∀ u ∈ linkingHalfBallBoundary Y y₀ r₂, φ u < α) ∧
      (∀ z ∈ Z, ‖z‖ = r₁ → α ≤ φ z) :=
    ⟨sInf (φ '' {z ∈ Z | ‖z‖ = r₁}),
      fun u hu ↦ (le_csSup hbdry_comp.bddAbove (mem_image_of_mem φ hu)).trans_lt hsep,
      fun z hz hznorm ↦ csInf_le hbdd (mem_image_of_mem φ ⟨hz, hznorm⟩)⟩
  obtain ⟨u, hval, hcrit, hlb⟩ :=
    rabinowitz_linking hcompl hZ hr₁ hr₁₂ hy₀ hy₀_norm hφ hsep_const hps
  exact ⟨u, hval, hcrit, hlb _ fun z hz hznorm ↦ csInf_le hbdd (mem_image_of_mem φ ⟨hz, hznorm⟩)⟩

end RabinowitzLinkingTheorem

/-! ### Linking cylinder geometry and Banach-space cylinder linking theorem -/

section LinkingCylinderGeometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The *linking cylinder* `Q(Y, e, R) = {y + s • e | y ∈ Y, ‖y‖ ≤ R, s ∈ [0, R]}` built over a
subspace `Y` in direction `e` in a real normed space `E`. -/
@[expose] def linkingCylinder (Y : Submodule ℝ E) (e : E) (R : ℝ) : Set E :=
  {u : E | ∃ y ∈ Y, ‖y‖ ≤ R ∧ ∃ s ∈ Icc (0 : ℝ) R, u = y + s • e}

/-- Membership characterization for `PaperLib.CalculusOfVariations.linkingCylinder`. -/
@[grind =]
theorem mem_linkingCylinder_iff {Y : Submodule ℝ E} {e u : E} {R : ℝ} :
    u ∈ linkingCylinder Y e R ↔
      ∃ y ∈ Y, ‖y‖ ≤ R ∧ ∃ s ∈ Icc (0 : ℝ) R, u = y + s • e := Iff.rfl

/-- The *relative boundary* of `linkingCylinder Y e R`, consisting of points `y + s • e` with
`y ∈ Y`, `‖y‖ ≤ R`, `s ∈ [0, R]`, and `‖y‖ = R ∨ s = 0 ∨ s = R`. -/
@[expose] def linkingCylinderBoundary (Y : Submodule ℝ E) (e : E) (R : ℝ) : Set E :=
  {u : E | ∃ y ∈ Y, ‖y‖ ≤ R ∧ ∃ s ∈ Icc (0 : ℝ) R,
    (‖y‖ = R ∨ s = 0 ∨ s = R) ∧ u = y + s • e}

/-- Membership characterization for `PaperLib.CalculusOfVariations.linkingCylinderBoundary`. -/
@[grind =]
theorem mem_linkingCylinderBoundary_iff {Y : Submodule ℝ E} {e u : E} {R : ℝ} :
    u ∈ linkingCylinderBoundary Y e R ↔
      ∃ y ∈ Y, ‖y‖ ≤ R ∧ ∃ s ∈ Icc (0 : ℝ) R,
        (‖y‖ = R ∨ s = 0 ∨ s = R) ∧ u = y + s • e := Iff.rfl

/-- Every point of `linkingCylinderBoundary Y e R` belongs to `linkingCylinder Y e R`. -/
theorem linkingCylinderBoundary_subset_linkingCylinder (Y : Submodule ℝ E) (e : E) (R : ℝ) :
    linkingCylinderBoundary Y e R ⊆ linkingCylinder Y e R := by
  rintro u ⟨y, hy, hyR, s, hs, -, rfl⟩
  exact ⟨y, hy, hyR, s, hs, rfl⟩

/-- Zero belongs to `linkingCylinderBoundary Y e R` whenever `0 ≤ R`. -/
theorem zero_mem_linkingCylinderBoundary (Y : Submodule ℝ E) (e : E) {R : ℝ} (hR : 0 ≤ R) :
    (0 : E) ∈ linkingCylinderBoundary Y e R :=
  ⟨0, Y.zero_mem, by simp [hR], 0, ⟨le_rfl, hR⟩, Or.inr (Or.inl rfl), by simp⟩

/-- Zero belongs to `linkingCylinder Y e R` whenever `0 ≤ R`. -/
theorem zero_mem_linkingCylinder (Y : Submodule ℝ E) (e : E) {R : ℝ} (hR : 0 ≤ R) :
    (0 : E) ∈ linkingCylinder Y e R :=
  linkingCylinderBoundary_subset_linkingCylinder Y e R (zero_mem_linkingCylinderBoundary Y e hR)

/-- For disjoint subspaces `Y, Z`, a unit vector `e ∈ Z`, and `0 < ρ < R`, the cylinder boundary
`linkingCylinderBoundary Y e R` is disjoint from the sphere `{z ∈ Z | ‖z‖ = ρ}`. -/
theorem disjoint_linkingCylinderBoundary_sphere {Y Z : Submodule ℝ E} (hdisj : Disjoint Y Z)
    {e : E} (he : e ∈ Z) (he_norm : ‖e‖ = 1) {ρ R : ℝ} (hρ : 0 < ρ) (hρR : ρ < R) :
    Disjoint (linkingCylinderBoundary Y e R) {z : E | z ∈ Z ∧ ‖z‖ = ρ} := by
  rw [disjoint_left]
  rintro u ⟨y, hy, -, s, hs, hbdy, rfl⟩ ⟨huZ, hu_norm⟩
  have hyZ : y ∈ Z := by simpa using Z.sub_mem huZ (Z.smul_mem s he)
  have hy0 : y = 0 := Submodule.disjoint_def.mp hdisj y hy hyZ
  subst hy0
  rw [zero_add, norm_smul, Real.norm_of_nonneg hs.1, he_norm, mul_one] at hu_norm
  rcases hbdy with hR | rfl | rfl
  · rw [norm_zero] at hR; linarith
  · linarith
  · linarith

/-- The parameter cylinder `closedBall (0 : Y) R ×ˢ Icc (0 : ℝ) R ⊆ Y × ℝ`. -/
@[expose] def linkingCylinderParamSet (Y : Submodule ℝ E) (R : ℝ) : Set (Y × ℝ) :=
  closedBall (0 : Y) R ×ˢ Icc (0 : ℝ) R

/-- Membership characterization for `PaperLib.CalculusOfVariations.linkingCylinderParamSet`. -/
@[grind =]
theorem mem_linkingCylinderParamSet_iff {Y : Submodule ℝ E} {R : ℝ} {q : Y × ℝ} :
    q ∈ linkingCylinderParamSet Y R ↔ ‖q.1‖ ≤ R ∧ q.2 ∈ Icc (0 : ℝ) R := by
  simp [linkingCylinderParamSet, mem_closedBall, dist_zero_right]

/-- The parameter boundary `{p | ‖p.1.1‖ = R ∨ p.1.2 = 0 ∨ p.1.2 = R}` inside
`linkingCylinderParamSet Y R`. -/
@[expose] def linkingCylinderParamBoundary (Y : Submodule ℝ E) (R : ℝ) :
    Set ↥(linkingCylinderParamSet Y R) :=
  {p | ‖p.val.1‖ = R ∨ p.val.2 = 0 ∨ p.val.2 = R}

/-- Membership characterization for
`PaperLib.CalculusOfVariations.linkingCylinderParamBoundary`. -/
@[grind =]
theorem mem_linkingCylinderParamBoundary_iff {Y : Submodule ℝ E} {R : ℝ}
    {p : ↥(linkingCylinderParamSet Y R)} :
    p ∈ linkingCylinderParamBoundary Y R ↔ ‖p.val.1‖ = R ∨ p.val.2 = 0 ∨ p.val.2 = R := Iff.rfl

/-- The parameter boundary `linkingCylinderParamBoundary Y R` is closed in the parameter
cylinder. -/
theorem isClosed_linkingCylinderParamBoundary (Y : Submodule ℝ E) (R : ℝ) :
    IsClosed (linkingCylinderParamBoundary Y R) := by
  have h1 : IsClosed {p : ↥(linkingCylinderParamSet Y R) | ‖p.val.1‖ = R} :=
    isClosed_eq (continuous_norm.comp (continuous_fst.comp continuous_subtypeVal)) continuous_const
  have h2 : IsClosed {p : ↥(linkingCylinderParamSet Y R) | p.val.2 = 0} :=
    isClosed_eq (continuous_snd.comp continuous_subtypeVal) continuous_const
  have h3 : IsClosed {p : ↥(linkingCylinderParamSet Y R) | p.val.2 = R} :=
    isClosed_eq (continuous_snd.comp continuous_subtypeVal) continuous_const
  exact h1.union (h2.union h3)

/-- The canonical continuous embedding `(y, s) ↦ y + s • e` of the parameter cylinder into `E`. -/
@[expose] def linkingCylinderEmbedding (Y : Submodule ℝ E) (e : E) (R : ℝ) :
    C(↥(linkingCylinderParamSet Y R), E) where
  toFun p := (p.val.1 : E) + p.val.2 • e
  continuous_toFun :=
    (continuous_subtypeVal.comp (continuous_fst.comp continuous_subtypeVal)).add
      ((continuous_snd.comp continuous_subtypeVal).smul continuous_const)

/-- Pointwise evaluation of `PaperLib.CalculusOfVariations.linkingCylinderEmbedding`. -/
@[simp, grind =]
theorem linkingCylinderEmbedding_apply (Y : Submodule ℝ E) (e : E) (R : ℝ)
    (p : ↥(linkingCylinderParamSet Y R)) :
    linkingCylinderEmbedding Y e R p = (p.val.1 : E) + p.val.2 • e := rfl

/-- The range of `linkingCylinderEmbedding Y e R` equals `linkingCylinder Y e R`. -/
theorem range_linkingCylinderEmbedding (Y : Submodule ℝ E) (e : E) (R : ℝ) :
    range (linkingCylinderEmbedding Y e R) = linkingCylinder Y e R := by
  ext u
  constructor
  · rintro ⟨⟨⟨y, s⟩, hq⟩, rfl⟩
    rw [mem_linkingCylinderParamSet_iff] at hq
    exact ⟨y, y.property, hq.1, s, hq.2, rfl⟩
  · rintro ⟨y, hy, hyR, s, hs, rfl⟩
    exact ⟨⟨(⟨y, hy⟩, s), mem_linkingCylinderParamSet_iff.mpr ⟨hyR, hs⟩⟩, rfl⟩

/-- The image of `linkingCylinderParamBoundary Y R` under `linkingCylinderEmbedding Y e R` equals
`linkingCylinderBoundary Y e R`. -/
theorem image_linkingCylinderParamBoundary (Y : Submodule ℝ E) (e : E) (R : ℝ) :
    linkingCylinderEmbedding Y e R '' linkingCylinderParamBoundary Y R =
      linkingCylinderBoundary Y e R := by
  ext u
  constructor
  · rintro ⟨⟨⟨y, s⟩, hq⟩, hbdy, rfl⟩
    rw [mem_linkingCylinderParamSet_iff] at hq
    exact ⟨y, y.property, hq.1, s, hq.2, mem_linkingCylinderParamBoundary_iff.mp hbdy, rfl⟩
  · rintro ⟨y, hy, hyR, s, hs, hbdy, rfl⟩
    exact ⟨⟨(⟨y, hy⟩, s), mem_linkingCylinderParamSet_iff.mpr ⟨hyR, hs⟩⟩, hbdy, rfl⟩

/-- The admissible cylinder linking maps agreeing with `linkingCylinderEmbedding Y e R` on
`linkingCylinderParamBoundary Y R`. -/
@[expose] def linkingCylinderAdmissibleSet (Y : Submodule ℝ E) (e : E) (R : ℝ) :
    Set C(↥(linkingCylinderParamSet Y R), E) :=
  TauCeti.minimaxPathSpace (linkingCylinderParamBoundary Y R) (linkingCylinderEmbedding Y e R)

/-- Membership characterization for
`PaperLib.CalculusOfVariations.linkingCylinderAdmissibleSet`. -/
@[grind =]
theorem mem_linkingCylinderAdmissibleSet_iff {Y : Submodule ℝ E} {e : E} {R : ℝ}
    {γ : C(↥(linkingCylinderParamSet Y R), E)} :
    γ ∈ linkingCylinderAdmissibleSet Y e R ↔
      ∀ p ∈ linkingCylinderParamBoundary Y R, γ p = linkingCylinderEmbedding Y e R p := Iff.rfl

/-- The canonical embedding `linkingCylinderEmbedding Y e R` belongs to
`linkingCylinderAdmissibleSet Y e R`. -/
theorem linkingCylinderEmbedding_mem_linkingCylinderAdmissibleSet (Y : Submodule ℝ E)
    (e : E) (R : ℝ) :
    linkingCylinderEmbedding Y e R ∈ linkingCylinderAdmissibleSet Y e R :=
  TauCeti.self_mem_minimaxPathSpace _ _

/-- The cylinder linking minimax level of `φ` across `linkingCylinderAdmissibleSet Y e R`. -/
@[expose] noncomputable def linkingCylinderMinimaxLevel (φ : E → ℝ) (Y : Submodule ℝ E)
    (e : E) (R : ℝ) : ℝ :=
  TauCeti.minimaxValue φ (linkingCylinderParamBoundary Y R) (linkingCylinderEmbedding Y e R)

end LinkingCylinderGeometry

section LinkingCylinderIntersection

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Topological cylinder-sphere linking intersection theorem.** Let `E = Y ⊕ Z` be a real
normed space with `Y` finite-dimensional and `Z` closed, let `e ∈ Z` have unit norm, and let
`0 < ρ < R`. Every admissible map `γ ∈ linkingCylinderAdmissibleSet Y e R` maps some interior
parameter point `p ∉ linkingCylinderParamBoundary Y R` into `{z ∈ Z | ‖z‖ = ρ}`. -/
theorem exists_mem_sphere_inter_of_mem_linkingCylinderAdmissibleSet {Y Z : Submodule ℝ E}
    [FiniteDimensional ℝ Y] (hcompl : IsCompl Y Z) (hZ : IsClosed (Z : Set E))
    {e : E} (he : e ∈ Z) (he_norm : ‖e‖ = 1) {ρ R : ℝ} (hρ : 0 < ρ) (hρR : ρ < R)
    {γ : C(↥(linkingCylinderParamSet Y R), E)}
    (hγ : γ ∈ linkingCylinderAdmissibleSet Y e R) :
    ∃ p : ↥(linkingCylinderParamSet Y R),
      p ∉ linkingCylinderParamBoundary Y R ∧ γ p ∈ Z ∧ ‖γ p‖ = ρ := by
  classical
  let y₀ : E := ρ • e
  have hy₀ : y₀ ∈ Z := Z.smul_mem ρ he
  have hy₀_norm : ‖y₀‖ = ρ := by
    rw [norm_smul, Real.norm_of_nonneg hρ.le, he_norm, mul_one]
  have hr₁₂ : ρ < 3 * R := by linarith
  have htopYZ : Submodule.IsTopCompl Y Z :=
    (Submodule.IsCompl.isTopCompl_of_isClosed_of_finiteDimensional hcompl.symm hZ).symm
  let P : E →L[ℝ] E := Y.projectionL Z htopYZ
  let q : linkingHalfBall Y y₀ (3 * R) → Y × ℝ := fun u ↦
    (⟨P u.val, Submodule.projectionL_apply_mem htopYZ u.val⟩, ‖u.val - P u.val‖)
  have hq_cont : Continuous q := by
    have hP : Continuous (fun u : linkingHalfBall Y y₀ (3 * R) ↦ P u.val) :=
      P.continuous.comp continuous_subtypeVal
    exact (hP.subtype_mk _).prodMk (continuous_subtypeVal.sub hP).norm
  have hq_decomp (u : linkingHalfBall Y y₀ (3 * R)) :
      0 ≤ (q u).2 ∧ ((q u).1 : E) + (q u).2 • e = u.val := by
    obtain ⟨y, hy, t, ht, hu, -⟩ := u.property
    have hPy : P y = y := Submodule.projectionL_apply_left htopYZ ⟨y, hy⟩
    have hPy₀ : P y₀ = 0 := Submodule.projectionL_apply_right htopYZ ⟨y₀, hy₀⟩
    have hPu : P u.val = y := by
      rw [hu, map_add, map_smul, hPy, hPy₀, smul_zero, add_zero]
    have hsub : u.val - P u.val = (t * ρ) • e := by
      rw [hPu, hu, add_sub_cancel_left]; simp [y₀, smul_smul]
    have hnorm : ‖u.val - P u.val‖ = t * ρ := by
      rw [hsub, norm_smul, Real.norm_of_nonneg (mul_nonneg ht hρ.le), he_norm, mul_one]
    refine ⟨norm_nonneg _, ?_⟩
    change P u.val + ‖u.val - P u.val‖ • e = u.val
    rw [hnorm, hPu, hu]; simp [y₀, smul_smul]
  let f : linkingHalfBall Y y₀ (3 * R) → E := fun u ↦
    if h : q u ∈ linkingCylinderParamSet Y R then γ ⟨q u, h⟩ else u.val
  let A : Set (linkingHalfBall Y y₀ (3 * R)) := q ⁻¹' linkingCylinderParamSet Y R
  let B : Set (linkingHalfBall Y y₀ (3 * R)) := {u | R ≤ ‖(q u).1‖ ∨ R ≤ (q u).2}
  have hA_closed : IsClosed A :=
    (isClosed_closedBall.prod isClosed_Icc).preimage hq_cont
  have hB_closed : IsClosed B :=
    (isClosed_le continuous_const (continuous_norm.comp (continuous_fst.comp hq_cont))).union
      (isClosed_le continuous_const (continuous_snd.comp hq_cont))
  have hAB_univ : A ∪ B = univ := by
    ext u
    simp only [mem_union, mem_univ, iff_true, A, B, mem_preimage, mem_linkingCylinderParamSet_iff,
      mem_Icc, mem_ofPred_eq]
    by_cases h1 : ‖(q u).1‖ ≤ R
    · by_cases h2 : (q u).2 ≤ R
      · exact Or.inl ⟨h1, (hq_decomp u).1, h2⟩
      · exact Or.inr (Or.inr (le_of_not_ge h2))
    · exact Or.inr (Or.inl (le_of_not_ge h1))
  have hf_on_A : ContinuousOn f A := by
    have hcomp : Continuous (fun u : A ↦ γ ⟨q u.val, u.property⟩) :=
      γ.continuous.comp ((hq_cont.comp continuous_subtypeVal).subtype_mk fun u ↦ u.property)
    refine continuousOn_iff_continuous_domRestrict.mpr (hcomp.congr fun u ↦ ?_)
    have huA : q u.val ∈ linkingCylinderParamSet Y R := u.property
    change γ ⟨q u.val, huA⟩ = f u.val
    simp [f, huA]
  have hf_on_B : ContinuousOn f B := by
    refine continuous_subtypeVal.continuousOn.congr fun u hu ↦ ?_
    by_cases hq : q u ∈ linkingCylinderParamSet Y R
    · simp only [f, hq, ↓reduceDIte]
      have hq_mem := mem_linkingCylinderParamSet_iff.mp hq
      have hbdy : (⟨q u, hq⟩ : ↥(linkingCylinderParamSet Y R)) ∈
          linkingCylinderParamBoundary Y R := by
        rw [mem_linkingCylinderParamBoundary_iff]
        rcases hu with hR1 | hR2
        · exact Or.inl (le_antisymm hq_mem.1 hR1)
        · exact Or.inr (Or.inr (le_antisymm hq_mem.2.2 hR2))
      rw [mem_linkingCylinderAdmissibleSet_iff.mp hγ _ hbdy, linkingCylinderEmbedding_apply]
      exact (hq_decomp u).2
    · simp [f, hq]
  have hf_cont : Continuous f := by
    rw [← continuousOn_univ, ← hAB_univ]
    exact hf_on_A.union_of_isClosed hf_on_B hA_closed hB_closed
  let ρ_ext : C(linkingHalfBall Y y₀ (3 * R), E) := ⟨f, hf_cont⟩
  have hρ_ext_adm : ρ_ext ∈ linkingAdmissibleSet Y y₀ (3 * R) := by
    intro u hu_bdy
    change f u = u.val
    by_cases hq : q u ∈ linkingCylinderParamSet Y R
    · simp only [f, hq, ↓reduceDIte]
      obtain ⟨y, hy, t, -, hu_eq, ⟨rfl, -⟩ | hnorm⟩ := hu_bdy
      · have hPy : P y = y := Submodule.projectionL_apply_left htopYZ ⟨y, hy⟩
        have hq2 : (q u).2 = 0 := by
          change ‖u.val - P u.val‖ = 0
          rw [hu_eq, zero_smul, add_zero, hPy, sub_self, norm_zero]
        have hbdy : (⟨q u, hq⟩ : ↥(linkingCylinderParamSet Y R)) ∈
            linkingCylinderParamBoundary Y R := Or.inr (Or.inl hq2)
        rw [mem_linkingCylinderAdmissibleSet_iff.mp hγ _ hbdy, linkingCylinderEmbedding_apply]
        exact (hq_decomp u).2
      · exfalso
        have hq_mem := mem_linkingCylinderParamSet_iff.mp hq
        have hle : ‖u.val‖ ≤ 2 * R := by
          rw [← (hq_decomp u).2]
          refine (norm_add_le _ _).trans ?_
          rw [norm_smul, Real.norm_of_nonneg (hq_decomp u).1, he_norm, mul_one]
          have hq1 : ‖((q u).1 : E)‖ ≤ R := hq_mem.1
          linarith [hq1, hq_mem.2.2]
        linarith
    · simp [f, hq]
  obtain ⟨u, huZ, hu_norm⟩ :=
    exists_mem_sphere_inter_of_mem_linkingAdmissibleSet hcompl hZ hρ hr₁₂ hy₀ hy₀_norm hρ_ext_adm
  have hq_mem : q u ∈ linkingCylinderParamSet Y R := by
    by_contra hnot
    have hval : ρ_ext u = u.val := by change f u = u.val; simp [f, hnot]
    rw [hval] at huZ hu_norm
    have hP0 : P u.val = 0 := (Submodule.projectionL_apply_eq_zero_iff htopYZ).mpr huZ
    have hq1_norm : ‖(q u).1‖ = 0 := by
      change ‖(⟨P u.val, _⟩ : Y)‖ = 0
      simp [hP0]
    have hq2_eq : (q u).2 = ρ := by
      change ‖u.val - P u.val‖ = ρ
      rw [hP0, sub_zero, hu_norm]
    exact hnot (mem_linkingCylinderParamSet_iff.mpr
      ⟨by linarith, by rw [hq2_eq]; exact ⟨hρ.le, hρR.le⟩⟩)
  let p : ↥(linkingCylinderParamSet Y R) := ⟨q u, hq_mem⟩
  have hγp : γ p = ρ_ext u := by change γ ⟨q u, hq_mem⟩ = f u; simp [f, hq_mem]
  have hpZ : γ p ∈ Z := hγp ▸ huZ
  have hp_norm : ‖γ p‖ = ρ := hγp ▸ hu_norm
  refine ⟨p, fun hp_bdy ↦ ?_, hpZ, hp_norm⟩
  have hmem_bdy : γ p ∈ linkingCylinderBoundary Y e R := by
    rw [mem_linkingCylinderAdmissibleSet_iff.mp hγ p hp_bdy]
    exact image_linkingCylinderParamBoundary Y e R ▸ mem_image_of_mem _ hp_bdy
  exact (disjoint_left.mp
    (disjoint_linkingCylinderBoundary_sphere hcompl.disjoint he he_norm hρ hρR)
    hmem_bdy) ⟨hpZ, hp_norm⟩

private lemma compactSpace_linkingCylinderParamSet (Y : Submodule ℝ E) [FiniteDimensional ℝ Y]
    (R : ℝ) : CompactSpace ↥(linkingCylinderParamSet Y R) :=
  isCompact_iff_compactSpace.mp ((isCompact_closedBall (0 : Y) R).prod isCompact_Icc)

/-- Under a uniform lower bound on the sphere `{z ∈ Z | ‖z‖ = ρ}`, the cylinder path suprema are
bounded below. -/
theorem bddBelow_pathSupremum_linkingCylinderAdmissibleSet {Y Z : Submodule ℝ E}
    [FiniteDimensional ℝ Y] (hcompl : IsCompl Y Z) (hZ : IsClosed (Z : Set E))
    {e : E} (he : e ∈ Z) (he_norm : ‖e‖ = 1) {ρ R α₀ : ℝ} (hρ : 0 < ρ) (hρR : ρ < R)
    {φ : E → ℝ} (hφ : Continuous φ) (hsph : ∀ z ∈ Z, ‖z‖ = ρ → α₀ ≤ φ z) :
    BddBelow (TauCeti.pathSupremum φ '' linkingCylinderAdmissibleSet Y e R) := by
  let _ : CompactSpace ↥(linkingCylinderParamSet Y R) := compactSpace_linkingCylinderParamSet Y R
  refine ⟨α₀, ?_⟩
  rintro _ ⟨γ, hγ, rfl⟩
  obtain ⟨p, -, hpZ, hp_norm⟩ :=
    exists_mem_sphere_inter_of_mem_linkingCylinderAdmissibleSet hcompl hZ he he_norm hρ hρR hγ
  exact (hsph (γ p) hpZ hp_norm).trans (TauCeti.le_pathSupremum hφ γ p)

/-- Any lower bound `α₀` on `{z ∈ Z | ‖z‖ = ρ}` bounds `linkingCylinderMinimaxLevel φ Y e R` from
below. -/
theorem le_linkingCylinderMinimaxLevel {Y Z : Submodule ℝ E}
    [FiniteDimensional ℝ Y] (hcompl : IsCompl Y Z) (hZ : IsClosed (Z : Set E))
    {e : E} (he : e ∈ Z) (he_norm : ‖e‖ = 1) {ρ R α₀ : ℝ} (hρ : 0 < ρ) (hρR : ρ < R)
    {φ : E → ℝ} (hφ : Continuous φ) (hsph : ∀ z ∈ Z, ‖z‖ = ρ → α₀ ≤ φ z) :
    α₀ ≤ linkingCylinderMinimaxLevel φ Y e R := by
  let _ : CompactSpace ↥(linkingCylinderParamSet Y R) := compactSpace_linkingCylinderParamSet Y R
  refine TauCeti.le_minimaxValue fun γ hγ ↦ ?_
  obtain ⟨p, -, hpZ, hp_norm⟩ :=
    exists_mem_sphere_inter_of_mem_linkingCylinderAdmissibleSet hcompl hZ he he_norm hρ hρR hγ
  exact (hsph (γ p) hpZ hp_norm).trans (TauCeti.le_pathSupremum hφ γ p)

/-- Under the sphere lower bound, there exists `u ∈ linkingCylinder Y e R` with
`linkingCylinderMinimaxLevel φ Y e R ≤ φ u`. -/
theorem exists_mem_linkingCylinder_linkingCylinderMinimaxLevel_le {Y Z : Submodule ℝ E}
    [FiniteDimensional ℝ Y] (hcompl : IsCompl Y Z) (hZ : IsClosed (Z : Set E))
    {e : E} (he : e ∈ Z) (he_norm : ‖e‖ = 1) {ρ R α₀ : ℝ} (hρ : 0 < ρ) (hρR : ρ < R)
    {φ : E → ℝ} (hφ : Continuous φ) (hsph : ∀ z ∈ Z, ‖z‖ = ρ → α₀ ≤ φ z) :
    ∃ u ∈ linkingCylinder Y e R, linkingCylinderMinimaxLevel φ Y e R ≤ φ u := by
  have hR : 0 ≤ R := (hρ.trans hρR).le
  let _ : CompactSpace ↥(linkingCylinderParamSet Y R) := compactSpace_linkingCylinderParamSet Y R
  let _ : Nonempty ↥(linkingCylinderParamSet Y R) :=
    ⟨⟨(0, 0), mem_linkingCylinderParamSet_iff.mpr ⟨by simp [hR], le_rfl, hR⟩⟩⟩
  have hle : linkingCylinderMinimaxLevel φ Y e R ≤
      TauCeti.pathSupremum φ (linkingCylinderEmbedding Y e R) :=
    TauCeti.minimaxValue_le_pathSupremum
      (bddBelow_pathSupremum_linkingCylinderAdmissibleSet hcompl hZ he he_norm hρ hρR hφ hsph)
      (linkingCylinderEmbedding_mem_linkingCylinderAdmissibleSet Y e R)
  obtain ⟨p, hp⟩ := TauCeti.exists_eq_pathSupremum hφ (linkingCylinderEmbedding Y e R)
  exact ⟨linkingCylinderEmbedding Y e R p, range_linkingCylinderEmbedding Y e R ▸ mem_range_self p,
    hp ▸ hle⟩

end LinkingCylinderIntersection

section RabinowitzCylinderLinkingTheorem

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- **Existence of a Cerami sequence at the cylinder linking minimax level.** Under the cylinder
linking geometry and strict separation between `linkingCylinderBoundary Y e R` and
`{z ∈ Z | ‖z‖ = ρ}`, every $C^1$ functional on a real Banach space admits a Cerami sequence at
`linkingCylinderMinimaxLevel φ Y e R`. -/
theorem exists_isCeramiSeqAt_linkingCylinderMinimaxLevel {Y Z : Submodule ℝ E}
    [FiniteDimensional ℝ Y] (hcompl : IsCompl Y Z) (hZ : IsClosed (Z : Set E))
    {e : E} (he : e ∈ Z) (he_norm : ‖e‖ = 1) {ρ R α₀ : ℝ} (hρ : 0 < ρ) (hρR : ρ < R)
    {φ : E → ℝ} (hφ : ContDiff ℝ 1 φ)
    (hbdy : ∀ u ∈ linkingCylinderBoundary Y e R, φ u < α₀)
    (hsph : ∀ z ∈ Z, ‖z‖ = ρ → α₀ ≤ φ z) :
    ∃ u : ℕ → E, PaperLib.Analysis.CalculusOfVariations.IsCeramiSeqAt φ (fderiv ℝ φ)
      (linkingCylinderMinimaxLevel φ Y e R) u := by
  have hR : 0 ≤ R := (hρ.trans hρR).le
  let _ : CompactSpace ↥(linkingCylinderParamSet Y R) := compactSpace_linkingCylinderParamSet Y R
  let _ : Nonempty ↥(linkingCylinderParamSet Y R) :=
    ⟨⟨(0, 0), mem_linkingCylinderParamSet_iff.mpr ⟨by simp [hR], le_rfl, hR⟩⟩⟩
  have hc_ge : α₀ ≤ linkingCylinderMinimaxLevel φ Y e R :=
    le_linkingCylinderMinimaxLevel hcompl hZ he he_norm hρ hρR hφ.continuous hsph
  refine PaperLib.Analysis.CalculusOfVariations.exists_isCeramiSeqAt_minimaxValue
    (isClosed_linkingCylinderParamBoundary Y R)
    (PaperLib.Analysis.CalculusOfVariations.ContDiff.hasWeakStarGateauxDeriv hφ)
    (bddBelow_pathSupremum_linkingCylinderAdmissibleSet hcompl hZ he he_norm hρ hρR
      hφ.continuous hsph) fun p hp ↦ ?_
  have hp_mem : linkingCylinderEmbedding Y e R p ∈ linkingCylinderBoundary Y e R :=
    image_linkingCylinderParamBoundary Y e R ▸ mem_image_of_mem _ hp
  exact (hbdy _ hp_mem).trans_le hc_ge

/-- **Existence of a Palais--Smale sequence at the cylinder linking minimax level.** -/
theorem exists_isPalaisSmaleSeqAt_linkingCylinderMinimaxLevel {Y Z : Submodule ℝ E}
    [FiniteDimensional ℝ Y] (hcompl : IsCompl Y Z) (hZ : IsClosed (Z : Set E))
    {e : E} (he : e ∈ Z) (he_norm : ‖e‖ = 1) {ρ R α₀ : ℝ} (hρ : 0 < ρ) (hρR : ρ < R)
    {φ : E → ℝ} (hφ : ContDiff ℝ 1 φ)
    (hbdy : ∀ u ∈ linkingCylinderBoundary Y e R, φ u < α₀)
    (hsph : ∀ z ∈ Z, ‖z‖ = ρ → α₀ ≤ φ z) :
    ∃ u : ℕ → E, TauCeti.IsPalaisSmaleSeqAt φ (linkingCylinderMinimaxLevel φ Y e R) u := by
  obtain ⟨u, hu⟩ :=
    exists_isCeramiSeqAt_linkingCylinderMinimaxLevel hcompl hZ he he_norm hρ hρR hφ hbdy hsph
  exact ⟨u, hu.isPalaisSmaleSeqAt⟩

/-- **Rabinowitz's Linking Theorem (cylinder formulation on real Banach spaces).** Let
`E = Y ⊕ Z` be a real Banach space with `Y` finite-dimensional and `Z` closed, let `e ∈ Z` have
unit norm, and let `0 < ρ < R`. If `φ ∈ C¹(E, ℝ)` satisfies `φ < α₀` on
`linkingCylinderBoundary Y e R`, `φ ≥ α₀` on `{z ∈ Z | ‖z‖ = ρ}`, and the Palais--Smale condition
at `c = linkingCylinderMinimaxLevel φ Y e R`, then `φ` admits a critical point
`w ∉ linkingCylinderBoundary Y e R` with `φ w = c ≥ α₀` and `φ w ≤ φ u` for some
`u ∈ linkingCylinder Y e R`. -/
theorem rabinowitz_linking_cylinder {Y Z : Submodule ℝ E}
    [FiniteDimensional ℝ Y] (hcompl : IsCompl Y Z) (hZ : IsClosed (Z : Set E))
    {e : E} (he : e ∈ Z) (he_norm : ‖e‖ = 1) {ρ R α₀ : ℝ} (hρ : 0 < ρ) (hρR : ρ < R)
    {φ : E → ℝ} (hφ : ContDiff ℝ 1 φ)
    (hbdy : ∀ u ∈ linkingCylinderBoundary Y e R, φ u < α₀)
    (hsph : ∀ z ∈ Z, ‖z‖ = ρ → α₀ ≤ φ z)
    (hps : TauCeti.IsPalaisSmaleAt φ (linkingCylinderMinimaxLevel φ Y e R)) :
    ∃ w : E, fderiv ℝ φ w = 0 ∧ φ w = linkingCylinderMinimaxLevel φ Y e R ∧ α₀ ≤ φ w ∧
      w ∉ linkingCylinderBoundary Y e R ∧ ∃ u ∈ linkingCylinder Y e R, φ w ≤ φ u := by
  obtain ⟨u_seq, hu_ps⟩ :=
    exists_isPalaisSmaleSeqAt_linkingCylinderMinimaxLevel hcompl hZ he he_norm hρ hρR hφ hbdy hsph
  obtain ⟨w, σ, hσ, hlim⟩ := TauCeti.isPalaisSmaleAt_iff.mp hps u_seq hu_ps
  have hsub := hu_ps.comp_strictMono hσ
  have hφw : φ w = linkingCylinderMinimaxLevel φ Y e R :=
    tendsto_nhds_unique ((hφ.continuous.tendsto w).comp hlim) hsub.tendsto_apply
  have hfd_zero : fderiv ℝ φ w = 0 :=
    tendsto_nhds_unique (((hφ.continuous_fderiv one_ne_zero).tendsto w).comp hlim)
      hsub.tendsto_fderiv
  have hc_ge : α₀ ≤ linkingCylinderMinimaxLevel φ Y e R :=
    le_linkingCylinderMinimaxLevel hcompl hZ he he_norm hρ hρR hφ.continuous hsph
  obtain ⟨u_top, hu_top_mem, hu_top_le⟩ :=
    exists_mem_linkingCylinder_linkingCylinderMinimaxLevel_le hcompl hZ he he_norm hρ hρR
      hφ.continuous hsph
  refine ⟨w, hfd_zero, hφw, hφw.symm ▸ hc_ge, fun hw ↦ by linarith [hbdy w hw],
    u_top, hu_top_mem, hφw.symm ▸ hu_top_le⟩

end RabinowitzCylinderLinkingTheorem

/-! ### Concrete non-degenerate witness and sharpness counterexample -/

section Witnesses

private lemma isCompl_span_single_fin_two :
    IsCompl (Submodule.span ℝ {EuclideanSpace.single (0 : Fin 2) (1 : ℝ)})
      (Submodule.span ℝ {EuclideanSpace.single (1 : Fin 2) (1 : ℝ)}) := by
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
  rw [isCompl_iff, disjoint_iff, codisjoint_iff]
  constructor
  · rw [eq_bot_iff]
    rintro x ⟨hxY, hxZ⟩
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hxY
    obtain ⟨b, hb⟩ := Submodule.mem_span_singleton.mp hxZ
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hb
    simp only [PiLp.smul_apply, smul_eq_mul] at h0
    have h10 : (EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) 0 = 0 := by simp
    have h00 : (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) 0 = 1 := by simp
    rw [h10, h00, mul_zero, mul_one] at h0
    simp [← h0]
  · rw [eq_top_iff]
    rintro x -
    have hdecomp : x = x 0 • e₀ + x 1 • e₁ := by
      ext i; fin_cases i <;> simp [e₀, e₁]
    rw [hdecomp]
    exact Submodule.add_mem_sup (Submodule.smul_mem _ _ (Submodule.subset_span (mem_singleton e₀)))
      (Submodule.smul_mem _ _ (Submodule.subset_span (mem_singleton e₁)))

/-- **Concrete non-degenerate Rabinowitz linking witness on `EuclideanSpace ℝ (Fin 2)`.**
On $E = \mathbb{R}^2$ with the orthogonal splitting $Y = \mathbb{R} e_0$, $Z = \mathbb{R} e_1$,
$y_0 = e_1$, radii $r_1 = 1 < r_2 = 2$, the indefinite quartic saddle functional
$\varphi(x_0, x_1) = -\tfrac{1}{2} x_0^2 + x_1^2 - \tfrac{1}{4} (x_0^2 + x_1^2)^2$
is $C^1$, satisfies $\varphi < \tfrac{3}{4}$ on $\partial Q$ while $\varphi \ge \tfrac{3}{4}$ on
$\{z \in Z : \|z\| = 1\}$, satisfies the Palais--Smale condition at
`linkingMinimaxLevel φ Y y₀ 2`, and admits a critical point $u$ with
$\varphi(u) = \text{linkingMinimaxLevel} \ge \tfrac{3}{4}$ and $D\varphi(u) = 0$. -/
private theorem exists_rabinowitz_linking_witness_euclidean_fin_two :
    ∃ (Y Z : Submodule ℝ (EuclideanSpace ℝ (Fin 2))) (y₀ : EuclideanSpace ℝ (Fin 2))
      (φ : EuclideanSpace ℝ (Fin 2) → ℝ),
      IsCompl Y Z ∧ IsClosed (Z : Set (EuclideanSpace ℝ (Fin 2))) ∧
      y₀ ∈ Z ∧ ‖y₀‖ = 1 ∧ ContDiff ℝ 1 φ ∧
      (∀ u ∈ linkingHalfBallBoundary Y y₀ 2, φ u < 3 / 4) ∧
      (∀ z ∈ Z, ‖z‖ = 1 → (3 / 4 : ℝ) ≤ φ z) ∧
      TauCeti.IsPalaisSmaleAt φ (linkingMinimaxLevel φ Y y₀ 2) ∧
      ∃ u : EuclideanSpace ℝ (Fin 2),
        φ u = linkingMinimaxLevel φ Y y₀ 2 ∧ fderiv ℝ φ u = 0 ∧ (3 / 4 : ℝ) ≤ φ u := by
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
  let Y : Submodule ℝ (EuclideanSpace ℝ (Fin 2)) := Submodule.span ℝ {e₀}
  let Z : Submodule ℝ (EuclideanSpace ℝ (Fin 2)) := Submodule.span ℝ {e₁}
  let φ : EuclideanSpace ℝ (Fin 2) → ℝ :=
    fun x ↦ -(1 / 2) * (x 0) ^ 2 + (x 1) ^ 2 - (1 / 4) * ((x 0) ^ 2 + (x 1) ^ 2) ^ 2
  have he₁_norm : ‖e₁‖ = 1 := by simp [e₁]
  have he₁_memZ : e₁ ∈ Z := Submodule.subset_span (mem_singleton e₁)
  have hcompl : IsCompl Y Z := isCompl_span_single_fin_two
  have hZ_closed : IsClosed (Z : Set (EuclideanSpace ℝ (Fin 2))) := Z.isClosed_of_finiteDimensional
  let c₀ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj 0
  let c₁ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj 1
  have hφ_c1 : ContDiff ℝ 1 φ := by
    have hφ_eq : φ = fun x ↦
        -(1 / 2) * (c₀ x) ^ 2 + (c₁ x) ^ 2 - (1 / 4) * ((c₀ x) ^ 2 + (c₁ x) ^ 2) ^ 2 := rfl
    rw [hφ_eq]
    exact ((contDiff_const.mul (c₀.contDiff.pow 2)).add (c₁.contDiff.pow 2)).sub
      (contDiff_const.mul (((c₀.contDiff.pow 2).add (c₁.contDiff.pow 2)).pow 2))
  have hnorm_sq (x : EuclideanSpace ℝ (Fin 2)) : ‖x‖ ^ 2 = (x 0) ^ 2 + (x 1) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]; simp [Fin.sum_univ_two]
  have hbdry : ∀ u ∈ linkingHalfBallBoundary Y e₁ 2, φ u < 3 / 4 := by
    rintro u ⟨y, hy, t, -, rfl, ⟨rfl, -⟩ | hnorm⟩
    · obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hy
      have hu0 : (a • e₀ + (0 : ℝ) • e₁) 0 = a := by simp [e₀, e₁]
      have hu1 : (a • e₀ + (0 : ℝ) • e₁) 1 = 0 := by simp [e₀, e₁]
      dsimp only [φ]; rw [hu0, hu1]; nlinarith [sq_nonneg a, sq_nonneg (a ^ 2)]
    · have hsq : ((y + t • e₁) 0) ^ 2 + ((y + t • e₁) 1) ^ 2 = 4 := by
        rw [← hnorm_sq, hnorm]; norm_num
      dsimp only [φ]; rw [hsq]; nlinarith [sq_nonneg ((y + t • e₁) 0)]
  have hsphere : ∀ z ∈ Z, ‖z‖ = 1 → (3 / 4 : ℝ) ≤ φ z := by
    intro z hz hznorm
    obtain ⟨b, rfl⟩ := Submodule.mem_span_singleton.mp hz
    have hz0 : (b • e₁) 0 = 0 := by simp [e₁]
    have hz1 : (b • e₁) 1 = b := by simp [e₁]
    have hsq : b ^ 2 = 1 := by
      have := hnorm_sq (b • e₁); rw [hznorm, hz0, hz1] at this; linarith
    dsimp only [φ]; rw [hz0, hz1, hsq]; norm_num
  have hps : TauCeti.IsPalaisSmaleAt φ (linkingMinimaxLevel φ Y e₁ 2) := by
    rw [TauCeti.isPalaisSmaleAt_iff]
    intro u hu
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hu.tendsto_apply) 1 one_pos
    let c := linkingMinimaxLevel φ Y e₁ 2
    let s : Finset ℕ := Finset.range (N + 1)
    let M : ℝ := min (c - 1) (s.inf' ⟨0, Finset.mem_range.mpr (Nat.succ_pos N)⟩ (fun k ↦ φ (u k)))
    have hM (n : ℕ) : M ≤ φ (u n) := by
      by_cases hn : N ≤ n
      · have hdist := hN n hn
        rw [Function.comp_apply, Real.dist_eq, abs_lt] at hdist
        exact (min_le_left _ _).trans (by linarith)
      · exact (min_le_right _ _).trans
          (Finset.inf'_le (f := fun k ↦ φ (u k)) (Finset.mem_range.mpr (by omega)))
    let R : ℝ := max 2 (Real.sqrt (4 * (4 - M)))
    have hR (n : ℕ) : ‖u n‖ ≤ R := by
      have hφ_le : φ (u n) ≤ ‖u n‖ ^ 2 - (1 / 4) * (‖u n‖ ^ 2) ^ 2 := by
        dsimp only [φ]; rw [hnorm_sq (u n)]; nlinarith [sq_nonneg ((u n) 0)]
      have hineq : (1 / 4) * (‖u n‖ ^ 2) ^ 2 - ‖u n‖ ^ 2 + M ≤ 0 := by linarith [hM n]
      by_cases h2 : ‖u n‖ ≤ 2
      · exact h2.trans (le_max_left _ _)
      · push Not at h2
        have hsq_ge : 4 ≤ ‖u n‖ ^ 2 := by nlinarith
        have hbound : ‖u n‖ ^ 2 ≤ 4 * (4 - M) := by nlinarith
        have hle_sqrt : ‖u n‖ ≤ Real.sqrt (4 * (4 - M)) := by
          rw [← Real.sqrt_sq (norm_nonneg (u n))]
          exact Real.sqrt_le_sqrt hbound
        exact hle_sqrt.trans (le_max_right _ _)
    have hcomp : IsCompact (closedBall (0 : EuclideanSpace ℝ (Fin 2)) R) :=
      isCompact_closedBall 0 R
    obtain ⟨x₀, -, σ, hσ, hconv⟩ := hcomp.tendsto_subseq fun n ↦ by
      simpa [mem_closedBall, dist_zero_right] using hR n
    exact ⟨x₀, σ, hσ, hconv⟩
  obtain ⟨u, hval, hcrit, hlb⟩ :=
    rabinowitz_linking hcompl hZ_closed one_pos (by norm_num : (1 : ℝ) < 2) he₁_memZ he₁_norm
      hφ_c1 ⟨3 / 4, hbdry, hsphere⟩ hps
  exact ⟨Y, Z, e₁, φ, hcompl, hZ_closed, he₁_memZ, he₁_norm, hφ_c1, hbdry, hsphere, hps,
    u, hval, hcrit, hlb (3 / 4) hsphere⟩

/-- **Sharpness counterexample: boundary separation is essential.**
Without strict separation between `linkingHalfBallBoundary Y y₀ r₂` and `{z ∈ Z | ‖z‖ = r₁}`,
a $C^1$ functional on a finite-dimensional Hilbert space can satisfy the Palais--Smale condition
at `linkingMinimaxLevel` and have no critical points at all: for the nonzero linear functional
`φ x = x 1` on `EuclideanSpace ℝ (Fin 2)` with `Y = ℝ e₀`, `Z = ℝ e₁`, `y₀ = e₁`, `r₁ = 1 < r₂ = 2`,
strict separation fails, `IsPalaisSmaleAt` holds vacuously (since `‖fderiv ℝ φ x‖ = 1` everywhere),
and `∀ u, fderiv ℝ φ u ≠ 0`. -/
theorem not_linking_without_boundary_separation :
    ∃ (Y Z : Submodule ℝ (EuclideanSpace ℝ (Fin 2))) (y₀ : EuclideanSpace ℝ (Fin 2))
      (φ : EuclideanSpace ℝ (Fin 2) → ℝ),
      IsCompl Y Z ∧ IsClosed (Z : Set (EuclideanSpace ℝ (Fin 2))) ∧
      y₀ ∈ Z ∧ ‖y₀‖ = 1 ∧ ContDiff ℝ 1 φ ∧
      (¬ ∃ α : ℝ, (∀ u ∈ linkingHalfBallBoundary Y y₀ 2, φ u < α) ∧
        (∀ z ∈ Z, ‖z‖ = 1 → α ≤ φ z)) ∧
      TauCeti.IsPalaisSmaleAt φ (linkingMinimaxLevel φ Y y₀ 2) ∧
      (∀ u : EuclideanSpace ℝ (Fin 2), fderiv ℝ φ u ≠ 0) := by
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
  let Y : Submodule ℝ (EuclideanSpace ℝ (Fin 2)) := Submodule.span ℝ {e₀}
  let Z : Submodule ℝ (EuclideanSpace ℝ (Fin 2)) := Submodule.span ℝ {e₁}
  let L : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj 1
  let φ : EuclideanSpace ℝ (Fin 2) → ℝ := L
  have he₁_norm : ‖e₁‖ = 1 := by simp [e₁]
  have he₁_memZ : e₁ ∈ Z := Submodule.subset_span (mem_singleton e₁)
  have hcompl : IsCompl Y Z := isCompl_span_single_fin_two
  have hfd (u : EuclideanSpace ℝ (Fin 2)) : fderiv ℝ φ u = L := L.hasFDerivAt.fderiv
  have hL_ne : L ≠ 0 := fun h0 ↦ by
    have := congrArg (fun f : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ ↦ f e₁) h0
    simp [L, e₁] at this
  have hnosep : ¬ ∃ α : ℝ, (∀ u ∈ linkingHalfBallBoundary Y e₁ 2, φ u < α) ∧
      (∀ z ∈ Z, ‖z‖ = 1 → α ≤ φ z) := by
    rintro ⟨α, hbdry, hsphere⟩
    have h2norm : ‖(2 : ℝ) • e₁‖ = 2 := by
      rw [norm_smul, Real.norm_of_nonneg (by norm_num), he₁_norm]; norm_num
    have h2e₁ : (2 : ℝ) • e₁ ∈ linkingHalfBallBoundary Y e₁ 2 :=
      ⟨0, Y.zero_mem, 2, by norm_num, by simp, Or.inr h2norm⟩
    have h1 := hbdry _ h2e₁
    have h2 := hsphere e₁ he₁_memZ he₁_norm
    have hφ2 : φ ((2 : ℝ) • e₁) = 2 := by simp [φ, L, e₁]
    have hφ1 : φ e₁ = 1 := by simp [φ, L, e₁]
    linarith
  have hps : TauCeti.IsPalaisSmaleAt φ (linkingMinimaxLevel φ Y e₁ 2) := by
    rw [TauCeti.isPalaisSmaleAt_iff]
    intro u hu
    have hnorm_lim := hu.tendsto_norm_fderiv
    have hconst : (fun n ↦ ‖fderiv ℝ φ (u n)‖) = fun _ ↦ ‖L‖ := funext fun n ↦ by rw [hfd]
    rw [hconst] at hnorm_lim
    exact (hL_ne (norm_eq_zero.mp (tendsto_nhds_unique tendsto_const_nhds hnorm_lim))).elim
  exact ⟨Y, Z, e₁, φ, hcompl, Z.isClosed_of_finiteDimensional, he₁_memZ, he₁_norm, L.contDiff,
    hnosep, hps, fun u ↦ by rw [hfd u]; exact hL_ne⟩

end Witnesses

end PaperLib.CalculusOfVariations
