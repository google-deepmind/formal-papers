module

public import Mathlib.Analysis.Convex.Intrinsic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import PaperLib.Optimization.LinearProgramming.RobustDuality
public import PaperLib.Optimization.VariationalAnalysis.InfimalConvolution

import PaperLib.Optimization.VariationalAnalysis.SupportIntersection
import TauCeti.Analysis.Convex.Intrinsic

/-!
# Euclidean Polyhedral Support Functions and Mixed Ellipsoidal–Polyhedral SOCP Duality

Half-space polyhedra in finite-dimensional Euclidean spaces, linear programming strong duality for
their extended-real support functions, mixed Slater interiority qualifications, and exact
second-order cone programming (SOCP) robust counterparts for mixed ellipsoidal–polyhedral
uncertainty sets, proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Euclidean half-space polyhedra**: `PaperLib.Optimization.euclideanPolyhedron H c` bridged to
   `Matrix.matrixPolyhedron H c` via `PaperLib.Optimization.ofLp_mem_matrixPolyhedron_iff` and
   `PaperLib.Optimization.euclideanPolyhedron_nonempty_iff`, together with convexity
   (`PaperLib.Optimization.convex_euclideanPolyhedron`) and topological closedness
   (`PaperLib.Optimization.isClosed_euclideanPolyhedron`).
2. **Polyhedral support-function linear programming duality**: weak duality
   (`PaperLib.Optimization.supportFun_euclideanPolyhedron_le_of_dual`), strong attainment on
   nonempty polyhedra (`PaperLib.Optimization.exists_dual_eq_supportFun_euclideanPolyhedron`), and
   the exact dual infimum representation
   (`PaperLib.Optimization.supportFun_euclideanPolyhedron_eq_iInf`).
3. **Mixed Slater qualifications and ellipsoidal–polyhedral SOCP robust counterparts**: sufficient
   conditions for `(intrinsicInterior ℝ (Metric.closedBall 0 ρ) ∩ euclideanPolyhedron H c).Nonempty`
   across positive and zero radii (`PaperLib.Optimization.mixedSlater_of_pos_of_exists_norm_lt`,
   `PaperLib.Optimization.mixedSlater_zero_of_zero_mem`,
   `PaperLib.Optimization.mixedSlater_of_eq_zero`,
   `PaperLib.Optimization.mixedSlater_of_inter_intrinsicInterior_nonempty`), unconditional
   sufficiency
   (`PaperLib.Optimization.forall_mem_closedBall_inter_euclideanPolyhedron_le_of_exists`), and exact
   mixed SOCP equivalence
   (`PaperLib.Optimization.forall_mem_closedBall_inter_euclideanPolyhedron_le_iff`).

## Main definitions

- `PaperLib.Optimization.euclideanPolyhedron`

## Main results

- `PaperLib.Optimization.mem_euclideanPolyhedron_iff`,
  `PaperLib.Optimization.ofLp_mem_matrixPolyhedron_iff`,
  `PaperLib.Optimization.euclideanPolyhedron_nonempty_iff`,
  `PaperLib.Optimization.convex_euclideanPolyhedron`,
  `PaperLib.Optimization.isClosed_euclideanPolyhedron`
- `PaperLib.Optimization.supportFun_euclideanPolyhedron_le_of_dual`,
  `PaperLib.Optimization.exists_dual_eq_supportFun_euclideanPolyhedron`,
  `PaperLib.Optimization.supportFun_euclideanPolyhedron_eq_iInf`
- `PaperLib.Optimization.mixedSlater_of_pos_of_exists_norm_lt`,
  `PaperLib.Optimization.mixedSlater_zero_of_zero_mem`,
  `PaperLib.Optimization.mixedSlater_of_eq_zero`,
  `PaperLib.Optimization.mixedSlater_of_inter_intrinsicInterior_nonempty`,
  `PaperLib.Optimization.forall_mem_closedBall_inter_euclideanPolyhedron_le_of_exists`,
  `PaperLib.Optimization.forall_mem_closedBall_inter_euclideanPolyhedron_le_iff`

## References

- A. Ben-Tal, L. El Ghaoui, and A. Nemirovski, *Robust Optimization*, Princeton Series in Applied
  Mathematics, Princeton University Press, 2009, doi:10.1515/9781400831050.
- A. Ben-Tal and A. Nemirovski, *Robust solutions of uncertain linear programs*, Operations Research
  Letters **25** (1999), no. 1, 1–13, doi:10.1016/s0167-6377(99)00016-4.
- S. P. Boyd and L. Vandenberghe, *Convex Optimization*, Cambridge University Press, 2004,
  doi:10.1017/cbo9780511804441, ISBN 978-0-521-83378-3.
- R. T. Rockafellar, *Convex Analysis*, Princeton Mathematical Series, no. 28, Princeton University
  Press, 1970, doi:10.1515/9781400873173, ISBN 0-691-08069-0.
* Baichuan Mo, Haris N. Koutsopoulos, Max Zuo-Jun Shen, Jinhua Zhao, *Robust Path
  Recommendations During Public Transit Disruptions Under Demand Uncertainty*, arXiv:2201.01437
  (2022) (source licensed under CC BY 4.0).
-/

public section

open Optimization Set VariationalAnalysis
open scoped InnerProductSpace Matrix Topology

namespace PaperLib.Optimization

section PolyhedralAndMixedSOCP

private lemma supportFun_ne_bot_of_nonempty {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] {S : Set F} (hne : S.Nonempty) (y : F) :
    supportFun (innerₗ F) S y ≠ ⊥ := by
  obtain ⟨z₀, hz₀⟩ := hne
  intro hbot
  have hle := le_supportFun (innerₗ F) hz₀ y
  rw [hbot, le_bot_iff] at hle
  exact EReal.coe_ne_bot _ hle

private lemma supportFun_closedBall_zero {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] {ρ : ℝ} (hρ : 0 ≤ ρ) (y : F) :
    supportFun (innerₗ F) (Metric.closedBall (0 : F) ρ) y = ((ρ * ‖y‖ : ℝ) : EReal) := by
  refine le_antisymm ?_ ?_
  · rw [supportFun_le_iff]
    intro z hz
    rw [Metric.mem_closedBall, dist_zero_right] at hz
    rw [innerₗ_apply_apply, EReal.coe_le_coe_iff]
    exact (real_inner_le_norm z y).trans (mul_le_mul_of_nonneg_right hz (norm_nonneg y))
  · by_cases hy : y = 0
    · subst hy
      simpa using le_supportFun (innerₗ F) (Metric.mem_closedBall_self hρ) 0
    · have hynorm : 0 < ‖y‖ := norm_pos_iff.2 hy
      let z : F := (ρ / ‖y‖) • y
      have hz_mem : z ∈ Metric.closedBall (0 : F) ρ := by
        rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs,
          abs_of_nonneg (div_nonneg hρ hynorm.le), div_mul_cancel₀ ρ hynorm.ne']
      have hz_inner : ⟪z, y⟫_ℝ = ρ * ‖y‖ := by
        simp only [z, inner_smul_left, RCLike.conj_to_real, real_inner_self_eq_norm_sq]
        field_simp
      rw [← hz_inner]
      exact le_supportFun (innerₗ F) hz_mem y

private lemma intrinsicInterior_closedBall_zero_of_pos {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {ρ : ℝ} (hρ : 0 < ρ) :
    intrinsicInterior ℝ (Metric.closedBall (0 : F) ρ) = Metric.ball (0 : F) ρ := by
  rcases subsingleton_or_nontrivial F with hsub | _
  · have hcb : Metric.closedBall (0 : F) ρ = {(0 : F)} := by
      ext x
      rw [Subsingleton.elim x 0]
      simp [hρ.le]
    have hb : Metric.ball (0 : F) ρ = {(0 : F)} := by
      ext x
      rw [Subsingleton.elim x 0]
      simp [hρ]
    rw [hcb, hb, intrinsicInterior_singleton]
  · have hspan : affineSpan ℝ (Metric.closedBall (0 : F) ρ) = ⊤ := by
      rw [eq_top_iff]
      intro x _
      by_cases hx : x = 0
      · subst hx
        exact subset_affineSpan ℝ _ (Metric.mem_closedBall_self hρ.le)
      · have hxnorm : 0 < ‖x‖ := norm_pos_iff.2 hx
        let r : ℝ := ρ / ‖x‖
        have hr_ne : r ≠ 0 := div_ne_zero hρ.ne' hxnorm.ne'
        have hrx : r • x ∈ Metric.closedBall (0 : F) ρ := by
          rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs,
            abs_of_pos (div_pos hρ hxnorm), div_mul_cancel₀ ρ hxnorm.ne']
        have hline := AffineMap.lineMap_mem (k := ℝ) r⁻¹
          (subset_affineSpan ℝ _ (Metric.mem_closedBall_self hρ.le))
          (subset_affineSpan ℝ _ hrx)
        simpa [AffineMap.lineMap_apply_module, smul_smul, inv_mul_cancel₀ hr_ne] using hline
    ext x
    rw [TauCeti.mem_intrinsicInterior_iff_eventually, hspan, ← interior_closedBall (0 : F) hρ.ne',
      mem_interior_iff_mem_nhds]
    simp only [AffineSubspace.mem_top, forall_const, true_and]
    rfl

variable {ι : Type*} [Fintype ι]

/-- The half-space polyhedron `{z : EuclideanSpace ℝ ι | H *ᵥ WithLp.ofLp z ≤ c}` in
`EuclideanSpace ℝ ι` defined by `H : Matrix l ι ℝ` and `c : l → ℝ`. -/
def euclideanPolyhedron {l : Type*} (H : Matrix l ι ℝ) (c : l → ℝ) :
    Set (EuclideanSpace ℝ ι) :=
  {z | H *ᵥ WithLp.ofLp z ≤ c}

/-- Explicit half-space definition of `euclideanPolyhedron H c` in `EuclideanSpace ℝ ι`. -/
theorem euclideanPolyhedron_def {l : Type*} (H : Matrix l ι ℝ) (c : l → ℝ) :
    euclideanPolyhedron H c = {z : EuclideanSpace ℝ ι | H *ᵥ WithLp.ofLp z ≤ c} := by
  rfl

/-- A point `z : EuclideanSpace ℝ ι` belongs to `euclideanPolyhedron H c` if and only if
`H *ᵥ WithLp.ofLp z ≤ c`. -/
@[simp, grind =]
theorem mem_euclideanPolyhedron_iff {l : Type*} {H : Matrix l ι ℝ} {c : l → ℝ}
    {z : EuclideanSpace ℝ ι} : z ∈ euclideanPolyhedron H c ↔ H *ᵥ WithLp.ofLp z ≤ c :=
  Iff.rfl

/-- Coordinate bridge between `PaperLib.Optimization.euclideanPolyhedron` and
`Matrix.matrixPolyhedron`. -/
theorem ofLp_mem_matrixPolyhedron_iff {l : Type*} {H : Matrix l ι ℝ} {c : l → ℝ}
    {z : EuclideanSpace ℝ ι} :
    WithLp.ofLp z ∈ Matrix.matrixPolyhedron H c ↔ z ∈ euclideanPolyhedron H c := by
  simp

/-- `euclideanPolyhedron H c` is nonempty iff `Matrix.matrixPolyhedron H c` is nonempty. -/
theorem euclideanPolyhedron_nonempty_iff {l : Type*} {H : Matrix l ι ℝ} {c : l → ℝ} :
    (euclideanPolyhedron H c).Nonempty ↔ (Matrix.matrixPolyhedron H c).Nonempty :=
  ⟨fun ⟨z, hz⟩ ↦ ⟨WithLp.ofLp z, ofLp_mem_matrixPolyhedron_iff.2 hz⟩,
   fun ⟨s, hs⟩ ↦ ⟨WithLp.toLp 2 s, mem_euclideanPolyhedron_iff.2 hs⟩⟩

/-- Every `euclideanPolyhedron H c` is convex in `EuclideanSpace ℝ ι`. -/
theorem convex_euclideanPolyhedron {l : Type*} (H : Matrix l ι ℝ) (c : l → ℝ) :
    Convex ℝ (euclideanPolyhedron H c) :=
  euclideanPolyhedron_def H c ▸ (Matrix.convex_matrixPolyhedron H c).linear_preimage
    (WithLp.linearEquiv 2 ℝ (ι → ℝ)).toLinearMap

/-- Every `euclideanPolyhedron H c` is closed in `EuclideanSpace ℝ ι`. -/
theorem isClosed_euclideanPolyhedron {l : Type*} (H : Matrix l ι ℝ) (c : l → ℝ) :
    IsClosed (euclideanPolyhedron H c) :=
  euclideanPolyhedron_def H c ▸ (Matrix.isClosed_matrixPolyhedron H c).preimage
    (PiLp.continuous_ofLp 2 _)

private lemma euclideanSpace_inner_eq_dotProduct (x y : EuclideanSpace ℝ ι) :
    ⟪x, y⟫_ℝ = WithLp.ofLp x ⬝ᵥ WithLp.ofLp y := by
  simp [PiLp.inner_apply, dotProduct, mul_comm]

/-- **Weak linear programming duality for the polyhedral support function.** Whenever `0 ≤ u` and
`Hᵀ *ᵥ u = WithLp.ofLp y`, `supportFun (innerₗ _) (euclideanPolyhedron H c) y ≤ c ⬝ᵥ u`. -/
theorem supportFun_euclideanPolyhedron_le_of_dual {l : Type*} [Fintype l]
    {H : Matrix l ι ℝ} {c u : l → ℝ} (hu : 0 ≤ u) {y : EuclideanSpace ℝ ι}
    (hy : Hᵀ *ᵥ u = WithLp.ofLp y) :
    supportFun (innerₗ _) (euclideanPolyhedron H c) y ≤ ((c ⬝ᵥ u : ℝ) : EReal) := by
  rw [supportFun_le_iff]
  intro z hz
  rw [innerₗ_apply_apply, euclideanSpace_inner_eq_dotProduct, dotProduct_comm,
    EReal.coe_le_coe_iff, dotProduct_comm c u]
  exact Matrix.forall_mem_matrixPolyhedron_dotProduct_le_of_exists_nonneg
    ⟨u, hu, hy, le_rfl⟩ (WithLp.ofLp z) (ofLp_mem_matrixPolyhedron_iff.2 hz)

/-- **Strong linear programming attainment for the polyhedral support function.** If
`euclideanPolyhedron H c` is nonempty and its support function at `y` is not `⊤`, then there exists
`u : l → ℝ` with `0 ≤ u`, `Hᵀ *ᵥ u = WithLp.ofLp y`, and
`supportFun (innerₗ _) (euclideanPolyhedron H c) y = c ⬝ᵥ u`. -/
theorem exists_dual_eq_supportFun_euclideanPolyhedron {l : Type*} [Fintype l]
    {H : Matrix l ι ℝ} {c : l → ℝ} (hne : (euclideanPolyhedron H c).Nonempty)
    {y : EuclideanSpace ℝ ι} (hfin : supportFun (innerₗ _) (euclideanPolyhedron H c) y ≠ ⊤) :
    ∃ u : l → ℝ, 0 ≤ u ∧ Hᵀ *ᵥ u = WithLp.ofLp y ∧
      supportFun (innerₗ _) (euclideanPolyhedron H c) y = ((c ⬝ᵥ u : ℝ) : EReal) := by
  set β : ℝ := (supportFun (innerₗ _) (euclideanPolyhedron H c) y).toReal
  have hβ : ((β : ℝ) : EReal) = supportFun (innerₗ _) (euclideanPolyhedron H c) y :=
    EReal.coe_toReal hfin (supportFun_ne_bot_of_nonempty hne y)
  have hprimal : ∀ s ∈ Matrix.matrixPolyhedron H c, WithLp.ofLp y ⬝ᵥ s ≤ β := fun s hs ↦ by
    have hle := le_supportFun (innerₗ _) (mem_euclideanPolyhedron_iff.2 hs) y
    rwa [← hβ, innerₗ_apply_apply, euclideanSpace_inner_eq_dotProduct, WithLp.ofLp_toLp,
      dotProduct_comm, EReal.coe_le_coe_iff] at hle
  obtain ⟨u, hu, hy, huc⟩ := (Matrix.forall_mem_matrixPolyhedron_dotProduct_le_iff
    (euclideanPolyhedron_nonempty_iff.1 hne) (WithLp.ofLp y) β).1 hprimal
  refine ⟨u, hu, hy, le_antisymm (supportFun_euclideanPolyhedron_le_of_dual hu hy) ?_⟩
  rwa [← hβ, dotProduct_comm c u, EReal.coe_le_coe_iff]

/-- **Dual infimum representation of the polyhedral support function.** Whenever
`euclideanPolyhedron H c` is nonempty, its support function at every `y : EuclideanSpace ℝ ι`
equals `⨅ u : {u : l → ℝ // 0 ≤ u ∧ Hᵀ *ᵥ u = WithLp.ofLp y}, ((c ⬝ᵥ u.val : ℝ) : EReal)`. -/
theorem supportFun_euclideanPolyhedron_eq_iInf {l : Type*} [Fintype l]
    {H : Matrix l ι ℝ} {c : l → ℝ} (hne : (euclideanPolyhedron H c).Nonempty)
    (y : EuclideanSpace ℝ ι) :
    supportFun (innerₗ _) (euclideanPolyhedron H c) y =
      ⨅ u : {u : l → ℝ // 0 ≤ u ∧ Hᵀ *ᵥ u = WithLp.ofLp y}, ((c ⬝ᵥ u.val : ℝ) : EReal) := by
  refine le_antisymm
    (le_iInf fun u ↦ supportFun_euclideanPolyhedron_le_of_dual u.property.1 u.property.2) ?_
  rcases eq_or_ne (supportFun (innerₗ _) (euclideanPolyhedron H c) y) ⊤ with htop | hfin
  · rw [htop]
    exact le_top
  · obtain ⟨u, hu, hy, heq⟩ := exists_dual_eq_supportFun_euclideanPolyhedron hne hfin
    exact heq ▸ iInf_le
      (fun v : {u : l → ℝ // 0 ≤ u ∧ Hᵀ *ᵥ u = WithLp.ofLp y} ↦ ((c ⬝ᵥ v.val : ℝ) : EReal))
      ⟨u, hu, hy⟩

/-- If `0 < ρ` and some point of `euclideanPolyhedron H c` has Euclidean norm strictly less than
`ρ`, then `(intrinsicInterior ℝ (Metric.closedBall 0 ρ) ∩ euclideanPolyhedron H c).Nonempty`. -/
theorem mixedSlater_of_pos_of_exists_norm_lt {l : Type*} {ρ : ℝ} (hρ : 0 < ρ)
    {H : Matrix l ι ℝ} {c : l → ℝ}
    (hz : ∃ z : EuclideanSpace ℝ ι, ‖z‖ < ρ ∧ z ∈ euclideanPolyhedron H c) :
    (intrinsicInterior ℝ (Metric.closedBall (0 : EuclideanSpace ℝ ι) ρ) ∩
      euclideanPolyhedron H c).Nonempty := by
  obtain ⟨z, hznorm, hzpoly⟩ := hz
  rw [intrinsicInterior_closedBall_zero_of_pos hρ]
  exact ⟨z, by simpa using hznorm, hzpoly⟩

/-- At radius `ρ = 0`, `(0 : EuclideanSpace ℝ ι) ∈ euclideanPolyhedron H c` implies
`(intrinsicInterior ℝ (Metric.closedBall 0 0) ∩ euclideanPolyhedron H c).Nonempty`. -/
theorem mixedSlater_zero_of_zero_mem {l : Type*} {H : Matrix l ι ℝ} {c : l → ℝ}
    (h0 : (0 : EuclideanSpace ℝ ι) ∈ euclideanPolyhedron H c) :
    (intrinsicInterior ℝ (Metric.closedBall (0 : EuclideanSpace ℝ ι) 0) ∩
      euclideanPolyhedron H c).Nonempty := by
  rw [Metric.closedBall_zero, intrinsicInterior_singleton]
  exact ⟨0, mem_singleton 0, h0⟩

/-- If `ρ = 0` and `(0 : EuclideanSpace ℝ ι) ∈ euclideanPolyhedron H c`, then
`(intrinsicInterior ℝ (Metric.closedBall 0 ρ) ∩ euclideanPolyhedron H c).Nonempty`. -/
theorem mixedSlater_of_eq_zero {l : Type*} {ρ : ℝ} (hρ : ρ = 0) {H : Matrix l ι ℝ} {c : l → ℝ}
    (h0 : (0 : EuclideanSpace ℝ ι) ∈ euclideanPolyhedron H c) :
    (intrinsicInterior ℝ (Metric.closedBall (0 : EuclideanSpace ℝ ι) ρ) ∩
      euclideanPolyhedron H c).Nonempty := by
  subst hρ
  exact mixedSlater_zero_of_zero_mem h0

/-- Rockafellar's two-set relative-interior qualification implies the mixed Slater condition for
`Metric.closedBall 0 ρ` and `euclideanPolyhedron H c`. -/
theorem mixedSlater_of_inter_intrinsicInterior_nonempty {l : Type*} {ρ : ℝ}
    {H : Matrix l ι ℝ} {c : l → ℝ}
    (hri : (intrinsicInterior ℝ (Metric.closedBall (0 : EuclideanSpace ℝ ι) ρ) ∩
      intrinsicInterior ℝ (euclideanPolyhedron H c)).Nonempty) :
    (intrinsicInterior ℝ (Metric.closedBall (0 : EuclideanSpace ℝ ι) ρ) ∩
      euclideanPolyhedron H c).Nonempty :=
  hri.mono (inter_subset_inter_right _ intrinsicInterior_subset)

/-- **Weak sufficiency for the mixed ellipsoidal–polyhedral SOCP robust counterpart.** For every
`ρ ≥ 0`, existence of `y₁ : EuclideanSpace ℝ ι` and `u : l → ℝ` with `0 ≤ u`,
`WithLp.ofLp y₁ + Hᵀ *ᵥ u = WithLp.ofLp w`, and `a₀ + ρ * ‖y₁‖ + c ⬝ᵥ u ≤ b` implies
`a₀ + ⟪w, z⟫_ℝ ≤ b` for all `z ∈ Metric.closedBall 0 ρ ∩ euclideanPolyhedron H c`. -/
theorem forall_mem_closedBall_inter_euclideanPolyhedron_le_of_exists {l : Type*} [Fintype l]
    {ρ : ℝ} (hρ : 0 ≤ ρ) {H : Matrix l ι ℝ} {c : l → ℝ} {a₀ b : ℝ} {w : EuclideanSpace ℝ ι}
    (h : ∃ (y₁ : EuclideanSpace ℝ ι) (u : l → ℝ),
      0 ≤ u ∧ WithLp.ofLp y₁ + Hᵀ *ᵥ u = WithLp.ofLp w ∧ a₀ + ρ * ‖y₁‖ + c ⬝ᵥ u ≤ b) :
    ∀ z ∈ Metric.closedBall (0 : EuclideanSpace ℝ ι) ρ ∩ euclideanPolyhedron H c,
      a₀ + ⟪w, z⟫_ℝ ≤ b := by
  rcases h with ⟨y₁, u, hu, hyw, hbound⟩
  let y₂ : EuclideanSpace ℝ ι := WithLp.toLp 2 (Hᵀ *ᵥ u)
  have hy_sum : y₁ + y₂ = w := by
    ext i
    exact congrFun hyw i
  refine forall_mem_inter_add_inner_le_of_exists ⟨y₁, y₂, hy_sum, ?_⟩
  rw [supportFun_closedBall_zero hρ y₁]
  have hpoly_le := supportFun_euclideanPolyhedron_le_of_dual (c := c) hu (y := y₂) rfl
  refine (add_le_add le_rfl (add_le_add le_rfl hpoly_le)).trans ?_
  rw [← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff]
  linarith

/-- **Mixed ellipsoidal–polyhedral SOCP robust counterpart.** Let `ρ ≥ 0` and assume the mixed
Slater condition
`(intrinsicInterior ℝ (Metric.closedBall 0 ρ) ∩ euclideanPolyhedron H c).Nonempty`.
Then `a₀ + ⟪w, z⟫_ℝ ≤ b` holds for all `z ∈ Metric.closedBall 0 ρ ∩ euclideanPolyhedron H c` if and
only if there exist `y₁ : EuclideanSpace ℝ ι` and `u : l → ℝ` satisfying `0 ≤ u`,
`WithLp.ofLp y₁ + Hᵀ *ᵥ u = WithLp.ofLp w`, and `a₀ + ρ * ‖y₁‖ + c ⬝ᵥ u ≤ b`. -/
theorem forall_mem_closedBall_inter_euclideanPolyhedron_le_iff {l : Type*} [Fintype l]
    {ρ : ℝ} (hρ : 0 ≤ ρ) {H : Matrix l ι ℝ} {c : l → ℝ}
    (hslater : (intrinsicInterior ℝ (Metric.closedBall (0 : EuclideanSpace ℝ ι) ρ) ∩
      euclideanPolyhedron H c).Nonempty)
    (a₀ b : ℝ) (w : EuclideanSpace ℝ ι) :
    (∀ z ∈ Metric.closedBall (0 : EuclideanSpace ℝ ι) ρ ∩ euclideanPolyhedron H c,
      a₀ + ⟪w, z⟫_ℝ ≤ b) ↔
      ∃ (y₁ : EuclideanSpace ℝ ι) (u : l → ℝ),
        0 ≤ u ∧ WithLp.ofLp y₁ + Hᵀ *ᵥ u = WithLp.ofLp w ∧ a₀ + ρ * ‖y₁‖ + c ⬝ᵥ u ≤ b := by
  refine ⟨fun hrob ↦ ?_, forall_mem_closedBall_inter_euclideanPolyhedron_le_of_exists hρ⟩
  obtain ⟨z₀, hz₀_ri, hz₀_poly⟩ := hslater
  rcases eq_or_lt_of_le hρ with rfl | hρ_pos
  · rw [Metric.closedBall_zero, intrinsicInterior_singleton, mem_singleton_iff] at hz₀_ri
    subst hz₀_ri
    have h0_bound : a₀ ≤ b := by
      simpa using hrob 0 ⟨Metric.mem_closedBall_self le_rfl, hz₀_poly⟩
    exact ⟨w, 0, le_rfl, by simp, by simpa using h0_bound⟩
  · -- Step 1: Perturb `z₀` along an open segment toward `z₁ ∈ ri(P)` to meet `ri(B_ρ) ∩ ri(P)`.
    rw [intrinsicInterior_closedBall_zero_of_pos hρ_pos] at hz₀_ri
    have hpoly_conv : Convex ℝ (euclideanPolyhedron H c) := convex_euclideanPolyhedron H c
    obtain ⟨z₁, hz₁_ri⟩ := Set.Nonempty.intrinsicInterior hpoly_conv ⟨z₀, hz₀_poly⟩
    let γ : ℝ → EuclideanSpace ℝ ι := fun t ↦ (1 - t) • z₀ + t • z₁
    have hγ_cont : Continuous γ := by fun_prop
    have hγ_ball : ∀ᶠ t : ℝ in 𝓝 0, γ t ∈ Metric.ball (0 : EuclideanSpace ℝ ι) ρ :=
      hγ_cont.continuousAt.eventually (Metric.isOpen_ball.mem_nhds (by simpa [γ] using hz₀_ri))
    obtain ⟨t, ht_ball, ht_Ioo⟩ :=
      ((hγ_ball.filter_mono nhdsWithin_le_nhds).and (Ioo_mem_nhdsGT zero_lt_one)).exists
    obtain ⟨ht0, ht1⟩ := mem_Ioo.1 ht_Ioo
    have hγt_poly_ri : γ t ∈ intrinsicInterior ℝ (euclideanPolyhedron H c) :=
      hpoly_conv.openSegment_intrinsicInterior_intrinsicClosure_subset_intrinsicInterior
        hz₁_ri (subset_intrinsicClosure hz₀_poly)
        ⟨t, 1 - t, ht0, sub_pos.2 ht1, by ring, by simp [γ, add_comm]⟩
    have hγt_ball_ri : γ t ∈ intrinsicInterior ℝ (Metric.closedBall (0 : _) ρ) := by
      rwa [intrinsicInterior_closedBall_zero_of_pos hρ_pos]
    -- Step 2: Apply infimal-convolution support-function duality and polyhedral LP attainment.
    obtain ⟨y₁, y₂, hy_sum, hy_bound⟩ := (forall_mem_inter_add_inner_le_iff (convex_closedBall _ ρ)
      hpoly_conv ⟨γ t, hγt_ball_ri, hγt_poly_ri⟩ a₀ b w).1 hrob
    rw [supportFun_closedBall_zero hρ_pos.le y₁] at hy_bound
    have hfin : supportFun (innerₗ _) (euclideanPolyhedron H c) y₂ ≠ ⊤ := fun htop ↦ by
      rw [htop, EReal.add_top_of_ne_bot (EReal.coe_ne_bot _),
        EReal.add_top_of_ne_bot (EReal.coe_ne_bot _), top_le_iff] at hy_bound
      exact EReal.coe_ne_top b hy_bound
    obtain ⟨u, hu, hy₂u, hsup_u⟩ :=
      exists_dual_eq_supportFun_euclideanPolyhedron ⟨z₀, hz₀_poly⟩ hfin
    rw [hsup_u, ← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff] at hy_bound
    exact ⟨y₁, u, hu,
      by rw [hy₂u]; ext i; exact congrArg (fun v : EuclideanSpace ℝ ι ↦ v i) hy_sum,
      by linarith⟩

end PolyhedralAndMixedSOCP

example :
    ∃ (H : Matrix (Fin 1) (Fin 2) ℝ) (c : Fin 1 → ℝ) (w : EuclideanSpace ℝ (Fin 2)),
      (intrinsicInterior ℝ (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) ∩
        euclideanPolyhedron H c).Nonempty ∧
      (∀ z ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 ∩ euclideanPolyhedron H c,
        0 + ⟪w, z⟫_ℝ ≤ 0) := by
  let H : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of fun _ j ↦ if j = 0 then 1 else 0
  let c : Fin 1 → ℝ := fun _ ↦ 0
  let w : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 fun i ↦ if i = 0 then 1 else 0
  have h0 : (0 : EuclideanSpace ℝ (Fin 2)) ∈ euclideanPolyhedron H c := by
    simp [mem_euclideanPolyhedron_iff, c]; rfl
  have hsl : (intrinsicInterior ℝ (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) ∩
      euclideanPolyhedron H c).Nonempty :=
    mixedSlater_of_pos_of_exists_norm_lt zero_lt_one ⟨0, by simp, h0⟩
  refine ⟨H, c, w, hsl, (forall_mem_closedBall_inter_euclideanPolyhedron_le_iff zero_le_one
    hsl 0 0 w).2 ⟨0, fun _ ↦ 1, fun _ ↦ zero_le_one, ?_, by simp [c]⟩⟩
  ext i
  fin_cases i <;> simp [H, w, Matrix.mulVec, dotProduct]

end PaperLib.Optimization
