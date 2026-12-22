module

public import PaperLib.Topology.SurfaceMappingClass.TeichmullerInvariants

import PaperLib.Topology.JordanCurve.ArcCrossing
import PaperLib.Topology.SurfaceMappingClass.BlockSpanCurves
import PaperLib.Topology.SurfaceMappingClass.BoundaryOrientation
import PaperLib.Topology.SurfaceMappingClass.DiskChordGeometry
import PaperLib.Topology.SurfaceMappingClass.EquivariantNonLinking
import PaperLib.Topology.SurfaceMappingClass.IdealBoundaryMap
import Mathlib.Topology.Algebra.Order.Field
import TauCeti.Analysis.Complex.UpperHalfPlane.DiscCoordinate
import TauCeti.Analysis.Complex.UpperHalfPlane.Polygon.GaussBonnet
import TauCeti.Analysis.Normed.Module.FilledHull

/-!
# Adjacent-Handle Bridge Curves and Transverse Axis Intersections

Constructs adjacent-handle bridge elements `bridgeElt hg j hj = handleCuff j * handleCuff (j + 1)`
on the regular hyperbolic `4g`-gon (`g ≥ 2`), proves their simplicity via equivariant two-chord
curves, and establishes their transverse axis intersections with the adjacent handle duals.

## Main definitions and results

* `PaperLib.Fuchsian.TeichmullerSpace.bridgeElt`: adjacent-handle bridge element
  `handleCuff j * handleCuff (j + 1)`.
* `PaperLib.Fuchsian.TeichmullerSpace.bridgeElt_ne_one`, `isSimpleElt_bridgeElt`,
  `axesIntersect_bridgeElt_handleDual_left`, `axesIntersect_conj_bridgeElt_handleDual_right`.

*
.

## References

* P. Buser (1992; 2010 reprint), *Geometry and Spectra of Compact Riemann Surfaces*, Progress in
  Mathematics 106, Birkhäuser Boston, Ch. 1 and Ch. 4. DOI: `10.1007/978-0-8176-4992-0`.
* B. Farb and D. Margalit (2012), *A Primer on Mapping Class Groups*, Princeton Mathematical
  Series 49, Princeton Univ. Press, Ch. 1 (Sec. 1.2). DOI: `10.1515/9781400839049`.
* Greg McShane, *Geodesic intersections and isoxial Fuchsian groups*, arXiv:1709.08958 (2017)
  (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter Fuchsian Fuchsian.TeichmullerSpace Metric MulAction OnePoint Real Set Subgroup
  TauCeti TauCeti.SurfaceGroup TauCeti.UpperHalfPlane Topology UpperHalfPlane
open scoped MatrixGroups Pointwise Real

namespace PaperLib

namespace Fuchsian

namespace TeichmullerSpace

/-! ### 1. Bridge Elements and Homology / `S₃` Obstructions -/

section BridgeAlgebra

/-- Adjacent-handle bridge element `e_j = a_j * a_{j+1}` in `hyperbolicSurfaceGroup hg`. -/
def bridgeElt {g : ℕ} (hg : 2 ≤ g) (j : ℕ) (hj : j + 1 < g) : hyperbolicSurfaceGroup hg :=
  handleCuff hg ⟨j, by omega⟩ * handleCuff hg ⟨j + 1, hj⟩

/-- Definitional unfolding of `bridgeElt`. -/
theorem bridgeElt_def {g : ℕ} (hg : 2 ≤ g) (j : ℕ) (hj : j + 1 < g) :
    bridgeElt hg j hj = handleCuff hg ⟨j, by omega⟩ * handleCuff hg ⟨j + 1, hj⟩ := by rfl

private def abelianHom {g : ℕ} (hg : 2 ≤ g) (α β : Fin g → Multiplicative ℤ) :
    hyperbolicSurfaceGroup hg →* Multiplicative ℤ :=
  (Orientable.lift α β Fin.elim0 <| by
    rw [orientableWord_def, List.ofFn_zero, List.prod_nil, mul_one]
    exact List.prod_eq_one fun x hx ↦ by
      obtain ⟨k, rfl⟩ := List.mem_ofFn.mp hx
      simp [mul_comm]).comp (surfaceGroupToOrientable hg)

private def handleCuffCoord {g : ℕ} (hg : 2 ≤ g) (i : Fin g) :
    hyperbolicSurfaceGroup hg →* Multiplicative ℤ := by
  classical
  exact abelianHom hg (fun _ ↦ 1)
    (fun k ↦ if k = Fin.rev i then Multiplicative.ofAdd 1 else 1)

private def handleDualCoord {g : ℕ} (hg : 2 ≤ g) (i : Fin g) :
    hyperbolicSurfaceGroup hg →* Multiplicative ℤ := by
  classical
  exact abelianHom hg
    (fun k ↦ if k = Fin.rev i then Multiplicative.ofAdd 1 else 1) (fun _ ↦ 1)

private lemma handleCuffCoord_cuff {g : ℕ} (hg : 2 ≤ g) (i k : Fin g) :
    handleCuffCoord hg i (handleCuff hg k) = if k = i then Multiplicative.ofAdd 1 else 1 := by
  classical
  simp [handleCuffCoord, abelianHom, surfaceGroupToOrientable_handleCuff, Fin.rev_injective.eq_iff]

private lemma handleCuffCoord_dual {g : ℕ} (hg : 2 ≤ g) (i k : Fin g) :
    handleCuffCoord hg i (handleDual hg k) = 1 := by
  classical simp [handleCuffCoord, abelianHom, surfaceGroupToOrientable_handleDual]

private lemma handleDualCoord_cuff {g : ℕ} (hg : 2 ≤ g) (i k : Fin g) :
    handleDualCoord hg i (handleCuff hg k) = 1 := by
  classical simp [handleDualCoord, abelianHom, surfaceGroupToOrientable_handleCuff]

private lemma handleDualCoord_dual {g : ℕ} (hg : 2 ≤ g) (i k : Fin g) :
    handleDualCoord hg i (handleDual hg k) = if k = i then Multiplicative.ofAdd (-1) else 1 := by
  classical
  simp only [handleDualCoord, abelianHom, MonoidHom.comp_apply, surfaceGroupToOrientable_handleDual,
    map_inv, Orientable.lift_a]
  by_cases h : k = i
  · subst h; simp [← ofAdd_neg]
  · simp [h]

private lemma handleCuffCoord_bridgeElt {g : ℕ} (hg : 2 ≤ g) (j : ℕ) (hj : j + 1 < g) :
    handleCuffCoord hg ⟨j, by omega⟩ (bridgeElt hg j hj) = Multiplicative.ofAdd 1 ∧
      handleCuffCoord hg ⟨j + 1, hj⟩ (bridgeElt hg j hj) = Multiplicative.ofAdd 1 := by
  have hne : (⟨j + 1, hj⟩ : Fin g) ≠ ⟨j, by omega⟩ := fun h ↦ by
    have := congrArg Fin.val h; dsimp at this; omega
  simp [bridgeElt_def, handleCuffCoord_cuff, hne, hne.symm]

/-- Every adjacent-handle bridge element `bridgeElt hg j hj` is nontrivial. -/
theorem bridgeElt_ne_one {g : ℕ} (hg : 2 ≤ g) (j : ℕ) (hj : j + 1 < g) :
    bridgeElt hg j hj ≠ 1 := fun h1 ↦ by
  have h := congrArg (handleCuffCoord hg ⟨j, by omega⟩) h1
  rw [(handleCuffCoord_bridgeElt hg j hj).1, MonoidHom.map_one] at h
  exact (show (1 : ℤ) ≠ 0 by omega) (Multiplicative.ofAdd.injective (h.trans ofAdd_zero.symm))

private lemma bridge_cuff_zpow_ne_dual_zpow {g : ℕ} (hg : 2 ≤ g) (j : ℕ) (hj : j + 1 < g)
    (i : Fin g) {γ : hyperbolicSurfaceGroup hg} {a b m k : ℤ}
    (h0 : handleCuffCoord hg ⟨j, by omega⟩ γ = Multiplicative.ofAdd (a + b))
    (h1 : handleCuffCoord hg ⟨j + 1, hj⟩ γ = Multiplicative.ofAdd m)
    (hab : a ≠ 0) (hb : b = m) (h : γ = handleDual hg i ^ k) : False := by
  have h0' := congrArg (handleCuffCoord hg ⟨j, by omega⟩) h
  have h1' := congrArg (handleCuffCoord hg ⟨j + 1, hj⟩) h
  simp only [h0, h1, map_zpow, handleCuffCoord_dual, one_zpow] at h0' h1'
  have e0 : a + b = 0 := Multiplicative.ofAdd.injective (h0'.trans ofAdd_zero.symm)
  have e1 : m = 0 := Multiplicative.ofAdd.injective (h1'.trans ofAdd_zero.symm)
  omega

private lemma bridgeElt_zpow_mul_cuff_ne_dual_zpow {g : ℕ} (hg : 2 ≤ g) (j : ℕ)
    (hj : j + 1 < g)
    (i : Fin g) (m k : ℤ) :
    bridgeElt hg j hj ^ m * handleCuff hg ⟨j, by omega⟩ ≠ handleDual hg i ^ k := fun h ↦
  bridge_cuff_zpow_ne_dual_zpow hg j hj i (a := 1) (b := m) (m := m) (k := k)
    (by simp [(handleCuffCoord_bridgeElt hg j hj).1, handleCuffCoord_cuff, ← ofAdd_zsmul,
      ← ofAdd_add, add_comm])
    (by simp [(handleCuffCoord_bridgeElt hg j hj).2, handleCuffCoord_cuff,
      show (⟨j, by omega⟩ : Fin g) ≠ ⟨j + 1, hj⟩ by simp [Fin.ext_iff], ← ofAdd_zsmul])
    one_ne_zero rfl h

private lemma cuff_inv_mul_bridgeElt_zpow_ne_dual_zpow {g : ℕ} (hg : 2 ≤ g) (j : ℕ)
    (hj : j + 1 < g) (i : Fin g) (m k : ℤ) :
    (handleCuff hg ⟨j, by omega⟩)⁻¹ * bridgeElt hg j hj ^ m ≠ handleDual hg i ^ k :=
  fun h ↦
  bridge_cuff_zpow_ne_dual_zpow hg j hj i (a := -1) (b := m) (m := m) (k := k)
    (by simp [(handleCuffCoord_bridgeElt hg j hj).1, handleCuffCoord_cuff, ← ofAdd_neg,
      ← ofAdd_zsmul, ← ofAdd_add])
    (by simp [(handleCuffCoord_bridgeElt hg j hj).2, handleCuffCoord_cuff,
      show (⟨j, by omega⟩ : Fin g) ≠ ⟨j + 1, hj⟩ by simp [Fin.ext_iff], ← ofAdd_zsmul])
    (by omega) rfl h

private lemma bridge_zpow_eq_dual_zpow_iff {g : ℕ} (hg : 2 ≤ g) (j : ℕ) (hj : j + 1 < g)
    (i : Fin g) {γ : hyperbolicSurfaceGroup hg}
    (hc : handleCuffCoord hg ⟨j, by omega⟩ γ = Multiplicative.ofAdd 1)
    (hd : handleDualCoord hg i γ = 1) {m k : ℤ} (h : γ ^ m = handleDual hg i ^ k) :
    m = 0 ∧ k = 0 := by
  have h0 := congrArg (handleCuffCoord hg ⟨j, by omega⟩) h
  have h1 := congrArg (handleDualCoord hg i) h
  simp only [map_zpow, hc, hd, handleCuffCoord_dual, handleDualCoord_dual, ↓reduceIte,
    one_zpow] at h0 h1
  have hm : m = 0 := Multiplicative.ofAdd.injective (by simpa [← ofAdd_zsmul] using h0)
  have hk : k * (-1 : ℤ) = 0 :=
    (Multiplicative.ofAdd.injective (by simpa [← ofAdd_zsmul] using h1)).symm
  exact ⟨hm, by omega⟩

private lemma list_prod_ofFn_two_eq {G : Type*} [Group G] {n : ℕ} (f : Fin n → G)
    {i₁ i₂ : Fin n} (hlt : i₁ < i₂) (h1 : ∀ i, i ≠ i₁ → i ≠ i₂ → f i = 1) :
    (List.ofFn f).prod = f i₁ * f i₂ := by
  have hsplit : ∀ (k : ℕ) (hk : k ≤ n),
      (List.ofFn fun i : Fin k ↦ f ⟨i.val, by omega⟩).prod =
        (if i₁.val < k then f i₁ else 1) * (if i₂.val < k then f i₂ else 1) := by
    intro k; induction k with
    | zero => intro _; simp
    | succ k ih =>
      intro hk; rw [List.ofFn_succ', List.prod_concat]
      simp only [Fin.val_castSucc, Fin.val_last]; rw [ih (by omega)]
      by_cases hka : k = i₁.val
      · simp [show (⟨k, by omega⟩ : Fin n) = i₁ from Fin.ext hka,
          show ¬ i₁.val < k by omega,
          show i₁.val < k + 1 by omega, show ¬ i₂.val < k by have := hlt; omega,
          show ¬ i₂.val < k + 1 by have := hlt; omega]
      · by_cases hkb : k = i₂.val
        · simp [show (⟨k, by omega⟩ : Fin n) = i₂ from Fin.ext hkb,
            show i₁.val < k by have := hlt; omega, show i₁.val < k + 1 by have := hlt; omega,
            show ¬ i₂.val < k by omega, show i₂.val < k + 1 by omega]
        · simp [h1 ⟨k, by omega⟩ (fun h ↦ hka (congrArg Fin.val h))
            (fun h ↦ hkb (congrArg Fin.val h)),
            show i₁.val < k + 1 ↔ i₁.val < k by omega,
            show i₂.val < k + 1 ↔ i₂.val < k by omega]
  simpa [i₁.isLt, i₂.isLt] using hsplit n le_rfl

private def twoHandleS3Hom {g : ℕ} (hg : 2 ≤ g) (j : ℕ) (hj : j + 1 < g) :
    hyperbolicSurfaceGroup hg →* Equiv.Perm (Fin 3) := by
  classical
  let s₀ : Equiv.Perm (Fin 3) := Equiv.swap 0 1; let t₀ : Equiv.Perm (Fin 3) := Equiv.swap 1 2
  let i₀ : Fin g := Fin.rev ⟨j, by omega⟩; let i₁ : Fin g := Fin.rev ⟨j + 1, hj⟩
  have hlt : i₁ < i₀ := by change g - (j + 1 + 1) < g - (j + 1); omega
  let α : Fin g → Equiv.Perm (Fin 3) :=
    fun i ↦ if i = i₁ then s₀ else if i = i₀ then t₀ else 1
  let β : Fin g → Equiv.Perm (Fin 3) :=
    fun i ↦ if i = i₁ then t₀ else if i = i₀ then s₀ else 1
  have hrel : orientableWord α β Fin.elim0 = 1 := by
    rw [orientableWord_def, List.ofFn_zero, List.prod_nil, mul_one,
      list_prod_ofFn_two_eq _ hlt (fun i h1 h2 ↦ by simp [α, β, h1, h2])]
    simp only [α, β, ↓reduceIte, ne_of_gt hlt]
    exact (by decide :
      (s₀ * t₀ * s₀⁻¹ * t₀⁻¹) * (t₀ * s₀ * t₀⁻¹ * s₀⁻¹) = 1)
  exact (Orientable.lift α β Fin.elim0 hrel).comp (surfaceGroupToOrientable hg)

private lemma not_commute_bridgeElt_handleDual_left {g : ℕ} (hg : 2 ≤ g) (j : ℕ)
    (hj : j + 1 < g) :
    ¬ Commute (bridgeElt hg j hj) (handleDual hg ⟨j, by omega⟩) := fun hc ↦ by
  have h := congrArg (twoHandleS3Hom hg j hj) hc.eq
  have hne : (Fin.rev ⟨j, by omega⟩ : Fin g) ≠ Fin.rev ⟨j + 1, hj⟩ := fun h' ↦ by
    have := congrArg Fin.val (Fin.rev_injective h'); dsimp at this; omega
  simp only [twoHandleS3Hom, bridgeElt_def, MonoidHom.comp_apply, map_mul, map_inv,
    surfaceGroupToOrientable_handleCuff, surfaceGroupToOrientable_handleDual,
    Orientable.lift_a, Orientable.lift_b, ↓reduceIte, hne] at h
  exact (by decide : (Equiv.swap (0 : Fin 3) 1 * Equiv.swap 1 2) * (Equiv.swap 1 2)⁻¹ ≠
    (Equiv.swap 1 2)⁻¹ * (Equiv.swap 0 1 * Equiv.swap 1 2)) h

private lemma not_commute_conj_bridgeElt_handleDual_right {g : ℕ} (hg : 2 ≤ g) (j : ℕ)
    (hj : j + 1 < g) :
    ¬ Commute
      ((handleCuff hg ⟨j, by omega⟩)⁻¹ * bridgeElt hg j hj * handleCuff hg ⟨j, by omega⟩)
      (handleDual hg ⟨j + 1, hj⟩) := fun hc ↦ by
  have h := congrArg (twoHandleS3Hom hg j hj) hc.eq
  have hne : (Fin.rev ⟨j, by omega⟩ : Fin g) ≠ Fin.rev ⟨j + 1, hj⟩ := fun h' ↦ by
    have := congrArg Fin.val (Fin.rev_injective h'); dsimp at this; omega
  simp only [twoHandleS3Hom, bridgeElt_def, MonoidHom.comp_apply, map_mul, map_inv,
    surfaceGroupToOrientable_handleCuff, surfaceGroupToOrientable_handleDual,
    Orientable.lift_a, Orientable.lift_b, ↓reduceIte, hne] at h
  exact (by decide :
    ((Equiv.swap (0 : Fin 3) 1)⁻¹ * (Equiv.swap 0 1 * Equiv.swap 1 2) * Equiv.swap 0 1) *
        (Equiv.swap 0 1)⁻¹ ≠
      (Equiv.swap 0 1)⁻¹ *
        ((Equiv.swap 0 1)⁻¹ * (Equiv.swap 0 1 * Equiv.swap 1 2) * Equiv.swap 0 1)) h

end BridgeAlgebra

/-! ### 2. Equivariant Two-Chord Bridge Curve, Simplicity, and Intersections -/

section BridgeGeometry

private lemma zpow_smul_eq_of_smul_eq' {G M : Type*} [Group G] [MulAction G M]
    {g : G} {x : M} (h : g • x = x) (n : ℤ) : (g ^ n) • x = x := by
  induction n using Int.induction_on with
  | zero => simp
  | succ m ih => rw [add_comm (m : ℤ) 1, _root_.zpow_add, zpow_one, mul_smul, ih, h]
  | pred m ih =>
    rw [sub_eq_add_neg, add_comm, _root_.zpow_add, zpow_neg_one, mul_smul,
      show (g ^ (-(m : ℤ))) • x = x by simpa using ih, inv_smul_eq_iff]; exact h.symm

private lemma range_geodesicLine_eq_iff_endpoints_eq' {g₁ g₂ : PSL(2, ℝ)} :
    Set.range (geodesicLine g₁) = Set.range (geodesicLine g₂) ↔
      ({g₁ • ((0 : ℝ) : OnePoint ℝ), g₁ • ∞} : Set (OnePoint ℝ)) =
        {g₂ • ((0 : ℝ) : OnePoint ℝ), g₂ • ∞} := by
  refine ⟨fun heq ↦ ?_, fun hpair ↦ ?_⟩
  · rcases TopologicalSpace.eq_mul_dilation_or_pslS_of_range_geodesicLine_eq heq with
      ⟨r, rfl⟩ | ⟨r, rfl⟩
    · simp only [mul_smul, dilation_smul_zero, dilation_smul_infty]
    · simp only [mul_smul, dilation_smul_zero, dilation_smul_infty, pslS_smul_zero,
        pslS_smul_infty, Set.pair_comm]
  · have hne : g₁ • ((0 : ℝ) : OnePoint ℝ) ≠ g₁ • (∞ : OnePoint ℝ) :=
      fun h ↦ OnePoint.coe_ne_infty 0 (MulAction.injective g₁ h)
    rcases mem_insert_iff.1 (hpair ▸ mem_insert _ _) with h0 | h0 <;>
      rcases mem_insert_iff.1 (hpair ▸ mem_insert_of_mem _ (mem_singleton _)) with hi | hi
    · exact absurd (h0.trans hi.symm) hne
    · obtain ⟨s, rfl⟩ := exists_eq_mul_dilation_of_smul_zero_eq_of_smul_infty_eq h0.symm
        (mem_singleton_iff.1 hi).symm
      rw [range_geodesicLine_mul_dilation]
    · obtain ⟨s, hs⟩ := exists_eq_mul_dilation_of_smul_zero_eq_of_smul_infty_eq
        (g := g₂ * pslS) (g' := g₁)
        (by rw [mul_smul, pslS_smul_zero]; exact (mem_singleton_iff.1 h0).symm)
        (by rw [mul_smul, pslS_smul_infty]; exact hi.symm)
      rw [hs, range_geodesicLine_mul_dilation, range_geodesicLine_mul_pslS]
    · exact absurd ((mem_singleton_iff.1 h0).trans (mem_singleton_iff.1 hi).symm) hne

private lemma axesIntersect_psl_symm {u v : PSL(2, ℝ)} (h : AxesIntersect u v) :
    AxesIntersect v u := by
  rw [Fuchsian.axesIntersect_def] at h ⊢; obtain ⟨hu, hv, hne, z, hz1, hz2⟩ := h
  exact ⟨hv, hu, hne.symm, z, hz2, hz1⟩

private lemma diskBoundaryPt_not_mem_ball' (N : ℕ) (x : ℝ) :
    (diskBoundaryPt N x : ℂ) ∉ ball (0 : ℂ) 1 := by
  rw [mem_ball_zero_iff, diskBoundaryPt_eq_exp, Complex.norm_exp_ofReal_mul_I]; exact lt_irrefl 1

private lemma not_mem_diskChord_of_boundary_ne' {N : ℕ} (hN : 0 < N)
    {a b x : ℝ} (ha0 : 0 ≤ a) (haN : a < N) (hb0 : 0 ≤ b) (hbN : b < N)
    (hx0 : 0 ≤ x) (hxN : x < N) (hab : a ≠ b) (hxa : x ≠ a) (hxb : x ≠ b) :
    diskBoundaryPt N x ∉ Set.range (diskChord N a b) := by
  rintro ⟨u, hu⟩; by_cases hu0 : (u : ℝ) = 0
  · rw [show u = ⟨0, le_rfl, zero_le_one⟩ from Subtype.ext hu0, diskChord_zero] at hu
    exact hxa (diskBoundaryPt_injective_on hN ha0 haN hx0 hxN hu).symm
  · by_cases hu1 : (u : ℝ) = 1
    · rw [show u = ⟨1, zero_le_one, le_rfl⟩ from Subtype.ext hu1, diskChord_one] at hu
      exact hxb (diskBoundaryPt_injective_on hN hb0 hbN hx0 hxN hu).symm
    · exact diskBoundaryPt_not_mem_ball' N x (hu ▸ diskChord_mem_ball
        (fun h ↦ hab (diskBoundaryPt_injective_on hN ha0 haN hb0 hbN h))
        (lt_of_le_of_ne u.property.1 (Ne.symm hu0)) (lt_of_le_of_ne u.property.2 hu1))

private lemma bridge_nonVertex {g : ℕ} (hg : 2 ≤ g) {a b : ℝ}
    (ha0 : 0 ≤ a) (haN : a < (4 * g : ℕ)) (hb0 : 0 ≤ b) (hbN : b < (4 * g : ℕ))
    (hab : a ≠ b)
    (ha_not_nat : ∀ n : ℕ, (n : ℝ) ≠ a) (hb_not_nat : ∀ n : ℕ, (n : ℝ) ≠ b) :
    ∀ x ∈ Set.range (diskChord (4 * g) a b), ∀ m : Fin (4 * g),
      x ≠ Homeomorph.MappingClassGroup.polygonArc (4 * g) m ⟨0, le_rfl, zero_le_one⟩ := by
  rintro _ ⟨u, rfl⟩ m heq
  rw [← diskBoundaryPt_eq_polygonArc,
    show ((⟨0, le_rfl, zero_le_one⟩ : Icc (0 : ℝ) 1) : ℝ) = 0 from rfl, add_zero] at heq
  exact not_mem_diskChord_of_boundary_ne' (by omega) ha0 haN hb0 hbN
    (Nat.cast_nonneg m.val) (Nat.cast_lt.mpr m.isLt) hab (ha_not_nat m.val) (hb_not_nat m.val)
    ⟨u, heq⟩

private lemma nat_ne_four_mul_add_quarter (j r : ℕ) (hr : r % 4 ≠ 0) (n : ℕ) :
    (n : ℝ) ≠ 4 * (j : ℝ) + (r : ℝ) / 4 := fun h ↦ by
  have : 4 * n = 16 * j + r := by
    exact_mod_cast (by push_cast; linarith : ((4 * n : ℕ) : ℝ) = ((16 * j + r : ℕ) : ℝ))
  omega

private lemma diskChord_eq_polygonArc_imp {g : ℕ} (hg : 2 ≤ g) {a b : ℝ}
    (ha0 : 0 ≤ a) (haN : a < (4 * g : ℕ)) (hb0 : 0 ≤ b) (hbN : b < (4 * g : ℕ))
    (hab : a ≠ b)
    {u : Icc (0 : ℝ) 1} (hu1 : (u : ℝ) < 1) {m : Fin (4 * g)} {r : Icc (0 : ℝ) 1}
    (hr0 : 0 < (r : ℝ)) (hr1 : (r : ℝ) < 1)
    (hx_arc : diskChord (4 * g) a b u = Homeomorph.MappingClassGroup.polygonArc (4 * g) m r)
    {k : Fin (4 * g)} (hka : (k.val : ℝ) < a) (hak : a < (k.val : ℝ) + 1) :
    (u : ℝ) = 0 ∧ diskChord (4 * g) a b u = diskBoundaryPt (4 * g) a ∧ m = k := by
  have hne_pt : diskBoundaryPt (4 * g) a ≠ diskBoundaryPt (4 * g) b := fun h ↦
    hab (diskBoundaryPt_injective_on (N := 4 * g) (by omega) ha0 haN hb0 hbN h)
  have hu0 : (u : ℝ) = 0 := by
    by_contra hpos
    exact ((diskBoundaryPt_eq_polygonArc (4 * g) m r) ▸
      diskBoundaryPt_not_mem_ball' (4 * g) ((m : ℝ) + (r : ℝ)))
      (hx_arc ▸ diskChord_mem_ball hne_pt (lt_of_le_of_ne u.property.1 (Ne.symm hpos)) hu1)
  have hx_pt : diskChord (4 * g) a b u = diskBoundaryPt (4 * g) a := by
    rw [show u = ⟨0, le_rfl, zero_le_one⟩ from Subtype.ext hu0, diskChord_zero]
  have hmN : (m.val : ℝ) + 1 ≤ (4 * g : ℕ) := by exact_mod_cast (m.isLt : m.val + 1 ≤ 4 * g)
  have hmk : m = k := by
    rw [hx_pt, ← diskBoundaryPt_eq_polygonArc] at hx_arc
    have hkt := diskBoundaryPt_injective_on (N := 4 * g) (by omega) ha0 haN
      (add_nonneg (Nat.cast_nonneg m.val) hr0.le) (by linarith) hx_arc
    have : k.val < m.val + 1 := by exact_mod_cast (by linarith : (k.val : ℝ) < m.val + 1)
    have : m.val < k.val + 1 := by exact_mod_cast (by linarith : (m.val : ℝ) < k.val + 1)
    exact Fin.ext (by omega)
  exact ⟨hu0, hx_pt, hmk⟩

private lemma diskBoundaryPair_of_side {g : ℕ} (hg : 2 ≤ g) (k : Fin (4 * g))
    {t : Icc (0 : ℝ) 1} (ht0 : 0 < (t : ℝ)) (ht1 : (t : ℝ) < 1) {a c : ℝ}
    (ha : a = (k.val : ℝ) + (t : ℝ))
    (hc : c = ((commutatorPair g k).val : ℝ) + (1 - (t : ℝ))) :
    UpperHalfPlane.diskBoundaryPair g (diskBoundaryPt (4 * g) a) = diskBoundaryPt (4 * g) c := by
  rw [ha, diskBoundaryPt_eq_polygonArc, diskBoundaryPair_polygonArc hg k ht0 ht1,
    ← diskBoundaryPt_eq_polygonArc, Homeomorph.MappingClassGroup.flipUnit_val, hc]

private lemma handleCuff_smul_quarter {g : ℕ} (hg : 2 ≤ g) (i : Fin g) :
    (handleCuff hg i : PSL(2, ℝ)) •
      diskToH hg (diskBoundaryPt (4 * g) (4 * (i.val : ℝ) + 1 / 4)) =
    diskToH hg (diskBoundaryPt (4 * g) (4 * (i.val : ℝ) + 11 / 4)) := by
  let k : Fin (4 * g) := ⟨4 * i.val, by omega⟩
  have h := surfaceSideGen_smul_diskToH hg k ⟨1 / 4, by norm_num, by norm_num⟩
  have hp : (commutatorPair g k).val = 4 * i.val + 2 := by simp [commutatorPair_def, k]
  rw [← handleCuff_def hg i] at h
  convert h using 2 <;> [skip; rw [hp]] <;> (dsimp [k]; push_cast; ring)

private def bridgePath {g : ℕ} (hg : 2 ≤ g) (j : ℕ) (hj : j + 1 < g) :
    Path (diskToH hg (diskBoundaryPt (4 * g) (4 * (j : ℝ) + 17 / 4)))
      ((bridgeElt hg j hj : PSL(2, ℝ)) •
        diskToH hg (diskBoundaryPt (4 * g) (4 * (j : ℝ) + 17 / 4))) :=
  (diskChordPath hg (4 * (j : ℝ) + 17 / 4) (4 * (j : ℝ) + 11 / 4)).trans <|
    (smulPath (handleCuff hg ⟨j, by omega⟩ : PSL(2, ℝ))
      (diskChordPath hg (4 * (j : ℝ) + 1 / 4) (4 * (j : ℝ) + 27 / 4))).cast
      (handleCuff_smul_quarter hg ⟨j, by omega⟩).symm (by
        rw [bridgeElt_def, Subgroup.coe_mul, mul_smul]; congr 1
        convert handleCuff_smul_quarter hg ⟨j + 1, hj⟩ using 2 <;> (push_cast; ring))

private def bridgeCurve {g : ℕ} (hg : 2 ≤ g) (j : ℕ) (hj : j + 1 < g) : ℝ → ℍ :=
  extendEquivariantPath (bridgeElt hg j hj : PSL(2, ℝ)) (bridgePath hg j hj)

private lemma continuous_bridgeCurve {g : ℕ} (hg : 2 ≤ g) (j : ℕ) (hj : j + 1 < g) :
    Continuous (bridgeCurve hg j hj) :=
  continuous_extendEquivariantPath (bridgePath hg j hj).continuous <|
    (bridgePath hg j hj).target.trans (congrArg _ (bridgePath hg j hj).source.symm)

private lemma bridgeCurve_add_one {g : ℕ} (hg : 2 ≤ g) (j : ℕ) (hj : j + 1 < g) (t : ℝ) :
    bridgeCurve hg j hj (t + 1) = (bridgeElt hg j hj : PSL(2, ℝ)) • bridgeCurve hg j hj t :=
  extendEquivariantPath_add_one _ _ t

private lemma bridgeCurve_zero {g : ℕ} (hg : 2 ≤ g) (j : ℕ) (hj : j + 1 < g) :
    bridgeCurve hg j hj 0 = diskToH hg (diskBoundaryPt (4 * g) (4 * (j : ℝ) + 17 / 4)) :=
  (extendEquivariantPath_of_mem_Ico _ _ (u := ⟨0, le_rfl, zero_le_one⟩) (by norm_num)).trans
    (bridgePath hg j hj).source

private lemma bridgeCurve_half {g : ℕ} (hg : 2 ≤ g) (j : ℕ) (hj : j + 1 < g) :
    bridgeCurve hg j hj (1 / 2) = diskToH hg (diskBoundaryPt (4 * g) (4 * (j : ℝ) + 11 / 4)) :=
  (extendEquivariantPath_of_mem_Ico _ _ (u := ⟨1 / 2, by norm_num, by norm_num⟩)
    (by norm_num)).trans (path_trans_half _ _)

private lemma bridgeCurve_one {g : ℕ} (hg : 2 ≤ g) (j : ℕ) (hj : j + 1 < g) :
    bridgeCurve hg j hj 1 = (handleCuff hg ⟨j, by omega⟩ : PSL(2, ℝ)) •
      diskToH hg (diskBoundaryPt (4 * g) (4 * (j : ℝ) + 27 / 4)) := by
  have h := bridgeCurve_add_one hg j hj 0
  rw [zero_add, bridgeCurve_zero, bridgeElt_def, Subgroup.coe_mul, mul_smul] at h
  refine h.trans ?_; congr 1
  convert handleCuff_smul_quarter hg ⟨j + 1, hj⟩ using 2 <;> (push_cast; ring)

private def bridgeChordB (g j : ℕ) : Set (closedBall (0 : ℂ) 1) :=
  Set.range (diskChord (4 * g) (4 * (j : ℝ) + 17 / 4) (4 * (j : ℝ) + 11 / 4))

private def bridgeChordA (g j : ℕ) : Set (closedBall (0 : ℂ) 1) :=
  Set.range (diskChord (4 * g) (4 * (j : ℝ) + 1 / 4) (4 * (j : ℝ) + 27 / 4))

private lemma disjoint_bridgeChordB_bridgeChordA {g : ℕ} (j : ℕ) (hj : j + 1 < g) :
    Disjoint (bridgeChordB g j) (bridgeChordA g j) := by
  have hflip : bridgeChordB g j =
      Set.range (diskChord (4 * g) (4 * (j : ℝ) + 11 / 4) (4 * (j : ℝ) + 17 / 4)) :=
    Set.ext fun _ ↦
      ⟨fun ⟨u, hu⟩ ↦ ⟨Homeomorph.MappingClassGroup.flipUnit u,
          hu ▸ diskChord_flipUnit _ _ _ _⟩,
       fun ⟨u, hu⟩ ↦ ⟨Homeomorph.MappingClassGroup.flipUnit u,
          hu ▸ diskChord_flipUnit _ _ _ _⟩⟩
  rw [hflip, bridgeChordA]
  have hbound : 4 * (j : ℝ) + 27 / 4 < (4 * g : ℕ) := by
    have : (j : ℝ) + 2 ≤ g := by exact_mod_cast (show j + 2 ≤ g by omega)
    push_cast; linarith
  exact (disjoint_diskChord_of_nonInterleaving (by omega)
    (by positivity) (by linarith) hbound (by positivity) (by linarith) (by linarith)
    (Or.inr (Or.inr (Or.inl ⟨by linarith, by linarith⟩)))).symm

private lemma bridgeCurve_eval {g : ℕ} (hg : 2 ≤ g) (j : ℕ) (hj : j + 1 < g) (t : ℝ) :
    (t - (⌊t⌋ : ℝ) < 1 / 2 ∧
      ∃ u : Icc (0 : ℝ) 1, (u : ℝ) = 2 * (t - (⌊t⌋ : ℝ)) ∧ (u : ℝ) < 1 ∧
        bridgeCurve hg j hj t =
          ((bridgeElt hg j hj ^ ⌊t⌋ : hyperbolicSurfaceGroup hg) : PSL(2, ℝ)) •
            diskToH hg (diskChord (4 * g) (4 * (j : ℝ) + 17 / 4) (4 * (j : ℝ) + 11 / 4) u)) ∨
    (1 / 2 ≤ t - (⌊t⌋ : ℝ) ∧
      ∃ u : Icc (0 : ℝ) 1, (u : ℝ) = 2 * (t - (⌊t⌋ : ℝ)) - 1 ∧ (u : ℝ) < 1 ∧
        bridgeCurve hg j hj t =
          ((bridgeElt hg j hj ^ ⌊t⌋ * handleCuff hg ⟨j, by omega⟩ :
            hyperbolicSurfaceGroup hg) : PSL(2, ℝ)) •
            diskToH hg (diskChord (4 * g) (4 * (j : ℝ) + 1 / 4) (4 * (j : ℝ) + 27 / 4) u)) := by
  have hf0 : 0 ≤ t - (⌊t⌋ : ℝ) := sub_nonneg.mpr (Int.floor_le t)
  have hf1 : t - (⌊t⌋ : ℝ) < 1 := by linarith [Int.lt_floor_add_one t]
  have heq := extendEquivariantPath_eq (bridgeElt hg j hj : PSL(2, ℝ)) (bridgePath hg j hj)
    (t := t) (n := ⌊t⌋) rfl (u := ⟨t - (⌊t⌋ : ℝ), hf0, hf1.le⟩) rfl
  change bridgeCurve hg j hj t = _ at heq; rw [← Subgroup.coe_zpow] at heq
  by_cases hhalf : t - (⌊t⌋ : ℝ) < 1 / 2
  · refine Or.inl
      ⟨hhalf, ⟨2 * (t - (⌊t⌋ : ℝ)), by linarith, by linarith⟩, rfl, by linarith, ?_⟩
    rw [heq]; congr 1; dsimp only [bridgePath]
    rw [Path.trans_apply, dite_eq_left hhalf.le, diskChordPath_apply]
  · push Not at hhalf
    refine Or.inr
      ⟨hhalf, ⟨2 * (t - (⌊t⌋ : ℝ)) - 1, by linarith, by linarith⟩,
        rfl, by linarith, ?_⟩
    rw [heq, Subgroup.coe_mul, mul_smul]; congr 1
    by_cases hEq : t - (⌊t⌋ : ℝ) = 1 / 2
    · dsimp only [bridgePath]; rw [Path.trans_apply, dite_eq_left hEq.le, diskChordPath_apply]
      rw [show (⟨2 * (t - (⌊t⌋ : ℝ)), by linarith, by linarith⟩ : Icc (0 : ℝ) 1) =
            ⟨1, zero_le_one, le_rfl⟩ from Subtype.ext (by linarith),
          show (⟨2 * (t - (⌊t⌋ : ℝ)) - 1, by linarith, by linarith⟩ : Icc (0 : ℝ) 1) =
            ⟨0, le_rfl, zero_le_one⟩ from Subtype.ext (by linarith),
          diskChord_one, diskChord_zero]
      exact (handleCuff_smul_quarter hg ⟨j, by omega⟩).symm
    · dsimp only [bridgePath]
      rw [Path.trans_apply, dite_eq_right (not_le.mpr (lt_of_le_of_ne hhalf (Ne.symm hEq))),
        Path.cast_coe, smulPath_apply, diskChordPath_apply]

private lemma bridgeCurve_smul_eq_classification {g : ℕ} (hg : 2 ≤ g) (j : ℕ) (hj : j + 1 < g)
    {t : ℝ} {z : closedBall (0 : ℂ) 1} {γ₂ : hyperbolicSurfaceGroup hg}
    (heq : bridgeCurve hg j hj t = (γ₂ : PSL(2, ℝ)) • diskToH hg z) :
    (γ₂ = bridgeElt hg j hj ^ ⌊t⌋ ∧ z ∈ bridgeChordB g j ∧
      (t = (⌊t⌋ : ℝ) → z = diskBoundaryPt (4 * g) (4 * (j : ℝ) + 17 / 4)) ∧
      (t = (⌊t⌋ : ℝ) + 1 / 2 → z = diskBoundaryPt (4 * g) (4 * (j : ℝ) + 11 / 4)) ∧
      (t - (⌊t⌋ : ℝ) ≤ 1 / 2)) ∨
    (γ₂ = bridgeElt hg j hj ^ ⌊t⌋ * handleCuff hg ⟨j, by omega⟩ ∧
      z ∈ bridgeChordA g j ∧
      1 / 2 ≤ t - (⌊t⌋ : ℝ) ∧
      (t = (⌊t⌋ : ℝ) + 1 / 2 → z = diskBoundaryPt (4 * g) (4 * (j : ℝ) + 1 / 4))) ∨
    (t = (⌊t⌋ : ℝ) ∧
      γ₂ = bridgeElt hg j hj ^ (⌊t⌋ - 1) * handleCuff hg ⟨j, by omega⟩ ∧
      z = diskBoundaryPt (4 * g) (4 * (j : ℝ) + 27 / 4)) := by
  have hbound : 4 * (j : ℝ) + 27 / 4 < (4 * g : ℕ) := by
    have : (j : ℝ) + 2 ≤ g := by exact_mod_cast (show j + 2 ≤ g by omega)
    push_cast; linarith
  have hnvB := bridge_nonVertex hg (a := 4 * (j : ℝ) + 17 / 4) (b := 4 * (j : ℝ) + 11 / 4)
    (by positivity) (by linarith) (by positivity) (by linarith) (by linarith)
    (fun n h ↦ nat_ne_four_mul_add_quarter j 17 (by omega) n (by norm_num; exact h))
    (fun n h ↦ nat_ne_four_mul_add_quarter j 11 (by omega) n (by norm_num; exact h))
  have hnvA := bridge_nonVertex hg (a := 4 * (j : ℝ) + 1 / 4) (b := 4 * (j : ℝ) + 27 / 4)
    (by positivity) (by linarith) (by positivity) hbound (by linarith)
    (fun n h ↦ nat_ne_four_mul_add_quarter j 1 (by omega) n (by norm_num; exact h))
    (fun n h ↦ nat_ne_four_mul_add_quarter j 27 (by omega) n (by norm_num; exact h))
  rcases bridgeCurve_eval hg j hj t with
    ⟨hf, u, hu_val, hu1, hcur⟩ | ⟨hf, u, hu_val, hu1, hcur⟩
  · rcases eq_or_eq_sideGen_of_smul_eq hg (hnvB _ (mem_range_self u)) (hcur.symm.trans heq) with
      ⟨rfl, hge⟩ | ⟨m, r, hr0, hr1, hx_arc, hz_pair, hgen⟩
    · refine Or.inl ⟨hge.symm, mem_range_self u, fun htn ↦ ?_, fun _ ↦ by linarith, hf.le⟩
      rw [show u = ⟨0, le_rfl, zero_le_one⟩ from Subtype.ext (by rw [hu_val]; linarith),
        diskChord_zero]
    · obtain ⟨hu0, hx_pt, rfl⟩ := diskChord_eq_polygonArc_imp hg (by positivity) (by linarith)
        (by positivity) (by linarith) (by linarith) hu1 hr0 hr1 hx_arc
        (k := ⟨4 * j + 4, by omega⟩) (by push_cast; linarith) (by push_cast; linarith)
      rw [show surfaceSideGen hg ⟨4 * j + 4, by omega⟩ = handleCuff hg ⟨j + 1, hj⟩ from by
        rw [handleCuff_def]; congr 1] at hgen
      refine Or.inr (Or.inr ⟨by linarith, ?_, ?_⟩)
      · have h1 := congrArg (· * (handleCuff hg ⟨j + 1, hj⟩)⁻¹)
          (show bridgeElt hg j hj ^ ⌊t⌋ = γ₂ * handleCuff hg ⟨j + 1, hj⟩ by
            simpa [mul_assoc] using congrArg (γ₂ * ·) hgen)
        rw [mul_assoc, mul_inv_cancel, mul_one] at h1
        rw [← h1, sub_eq_add_neg, _root_.zpow_add, zpow_neg, zpow_one, bridgeElt_def, mul_inv_rev]
        group
      · rw [hz_pair, hx_pt]
        exact diskBoundaryPair_of_side hg ⟨4 * j + 4, by omega⟩ (t := ⟨1 / 4, by norm_num,
          by norm_num⟩) (by norm_num) (by norm_num) (by push_cast; ring)
          (by rw [show (commutatorPair g ⟨4 * j + 4, by omega⟩).val = 4 * j + 6 by
                simp only [commutatorPair_def, Fin.val_mk]; omega]; push_cast; ring)
  · rcases eq_or_eq_sideGen_of_smul_eq hg (hnvA _ (mem_range_self u)) (hcur.symm.trans heq) with
      ⟨rfl, hge⟩ | ⟨m, r, hr0, hr1, hx_arc, hz_pair, hgen⟩
    · refine Or.inr (Or.inl ⟨hge.symm, mem_range_self u, hf, fun hth ↦ ?_⟩)
      rw [show u = ⟨0, le_rfl, zero_le_one⟩ from Subtype.ext (by rw [hu_val]; linarith),
        diskChord_zero]
    · obtain ⟨hu0, hx_pt, rfl⟩ := diskChord_eq_polygonArc_imp hg (by positivity) (by linarith)
        (by positivity) hbound (by linarith) hu1 hr0 hr1 hx_arc
        (k := ⟨4 * j, by omega⟩) (by push_cast; linarith) (by push_cast; linarith)
      rw [← handleCuff_def hg ⟨j, by omega⟩] at hgen
      have hz_eq : z = diskBoundaryPt (4 * g) (4 * (j : ℝ) + 11 / 4) := by
        rw [hz_pair, hx_pt]
        exact diskBoundaryPair_of_side hg ⟨4 * j, by omega⟩ (t := ⟨1 / 4, by norm_num,
          by norm_num⟩) (by norm_num) (by norm_num) (by push_cast; ring)
          (by rw [show (commutatorPair g ⟨4 * j, by omega⟩).val = 4 * j + 2 by
                simp only [commutatorPair_def, Fin.val_mk]; omega]; push_cast; ring)
      have hγ_eq : γ₂ = bridgeElt hg j hj ^ ⌊t⌋ :=
        (show bridgeElt hg j hj ^ ⌊t⌋ = γ₂ by simpa [mul_assoc] using congrArg (γ₂ * ·) hgen).symm
      refine Or.inl ⟨hγ_eq, hz_eq ▸ ⟨⟨1, zero_le_one, le_rfl⟩, diskChord_one _ _ _⟩,
        fun _ ↦ by linarith, fun _ ↦ hz_eq, by linarith⟩

private lemma disjoint_smul_bridgeCurve {g : ℕ} (hg : 2 ≤ g) (j : ℕ) (hj : j + 1 < g)
    {δ : hyperbolicSurfaceGroup hg} (hδ : ∀ n : ℤ, δ ≠ bridgeElt hg j hj ^ n) :
    Disjoint ((δ : PSL(2, ℝ)) • Set.range (bridgeCurve hg j hj))
      (Set.range (bridgeCurve hg j hj)) := by
  rw [Set.disjoint_left]; rintro _ ⟨_, ⟨t₂, rfl⟩, rfl⟩ ⟨t₁, h12⟩; dsimp only at h12
  have hdisj := disjoint_bridgeChordB_bridgeChordA j hj
  have hq3_mem : diskBoundaryPt (4 * g) (4 * (j : ℝ) + 27 / 4) ∈ bridgeChordA g j :=
    ⟨⟨1, zero_le_one, le_rfl⟩, diskChord_one _ _ _⟩
  have hpow_ne {m n : ℤ} (h : δ * bridgeElt hg j hj ^ n = bridgeElt hg j hj ^ m) : False :=
    hδ (m - n) (by
      rw [sub_eq_add_neg, _root_.zpow_add, zpow_neg, ← h, mul_assoc, mul_inv_cancel, mul_one])
  rcases bridgeCurve_eval hg j hj t₂ with
    ⟨_, u₂, _, _, hcur₂⟩ | ⟨_, u₂, _, _, hcur₂⟩
  · rcases bridgeCurve_smul_eq_classification hg j hj
        (show bridgeCurve hg j hj t₁ =
            ((δ * bridgeElt hg j hj ^ ⌊t₂⌋ : hyperbolicSurfaceGroup hg) : PSL(2, ℝ)) •
              diskToH hg
                (diskChord (4 * g) (4 * (j : ℝ) + 17 / 4) (4 * (j : ℝ) + 11 / 4) u₂) by
          rw [Subgroup.coe_mul, mul_smul, ← hcur₂]; exact h12) with
      ⟨hge, _⟩ | ⟨_, hA, _⟩ | ⟨_, _, hq3⟩
    · exact hpow_ne hge
    · exact Set.disjoint_left.mp hdisj (mem_range_self u₂) hA
    · exact Set.disjoint_left.mp hdisj (mem_range_self u₂) (hq3 ▸ hq3_mem)
  · rcases bridgeCurve_smul_eq_classification hg j hj
        (show bridgeCurve hg j hj t₁ =
            ((δ * (bridgeElt hg j hj ^ ⌊t₂⌋ * handleCuff hg ⟨j, by omega⟩) :
              hyperbolicSurfaceGroup hg) : PSL(2, ℝ)) •
              diskToH hg
                (diskChord (4 * g) (4 * (j : ℝ) + 1 / 4) (4 * (j : ℝ) + 27 / 4) u₂) by
          rw [Subgroup.coe_mul, mul_smul, ← hcur₂]; exact h12) with
      ⟨_, hB, _⟩ | ⟨hge, _⟩ | ⟨_, hge, _⟩
    · exact Set.disjoint_left.mp hdisj hB (mem_range_self u₂)
    · exact hpow_ne (mul_right_cancel (by simpa [mul_assoc] using hge))
    · exact hpow_ne (mul_right_cancel (by simpa [mul_assoc] using hge))

/-- Every adjacent-handle bridge element `bridgeElt hg j hj` represents a simple element in
`Orientable g 0`. -/
theorem isSimpleElt_bridgeElt {g : ℕ} (hg : 2 ≤ g) (j : ℕ) (hj : j + 1 < g) :
    IsSimpleElt hg (hyperbolicSurfaceGroupMulEquiv hg (bridgeElt hg j hj)) := by
  have hγ := bridgeElt_ne_one hg j hj
  have hne : hyperbolicSurfaceGroupMulEquiv hg (bridgeElt hg j hj) ≠ 1 := fun h ↦
    hγ ((hyperbolicSurfaceGroupMulEquiv hg).injective (by simpa using h))
  rw [isSimpleElt_def]
  refine ⟨hne, ?_⟩
  have hh := isHyperbolic_hyperbolicSurfaceGroup hg hγ
  have hs : UpperHalfPlane.IsSimpleAxis (hyperbolicSurfaceGroup hg) hh := by
    rw [isSimpleAxis_iff]; intro δ hδ; let δ' : hyperbolicSurfaceGroup hg := ⟨δ, hδ⟩
    by_cases hpow : ∃ n : ℤ, δ' = bridgeElt hg j hj ^ n
    · obtain ⟨n, hn⟩ := hpow; left
      rw [show δ = (bridgeElt hg j hj : PSL(2, ℝ)) ^ n by
        simpa [δ', Subgroup.coe_zpow] using congrArg Subtype.val hn]
      exact zpow_smul_eq_of_smul_eq' (smul_range_geodesicLine_hyperbolicAxis hh) n
    · push Not at hpow
      by_cases hsame : δ • Set.range (geodesicLine (hyperbolicAxis hh)) =
          Set.range (geodesicLine (hyperbolicAxis hh))
      · exact Or.inl hsame
      · right; let γc : hyperbolicSurfaceGroup hg := δ' * bridgeElt hg j hj * δ'⁻¹
        have hγc : γc ≠ 1 := fun h ↦
          hγ (by simpa [γc, mul_assoc] using congrArg (fun x ↦ δ'⁻¹ * x * δ') h)
        have hhc := isHyperbolic_hyperbolicSurfaceGroup hg hγc
        have hconj : Set.range (geodesicLine (hyperbolicAxis hhc)) =
            δ • Set.range (geodesicLine (hyperbolicAxis hh)) :=
          Eq.trans (by congr 3) (range_geodesicLine_hyperbolicAxis_conj δ hh)
        have hfp : Disjoint ({repellingFixedPoint hh, attractingFixedPoint hh} : Set (OnePoint ℝ))
            {repellingFixedPoint hhc, attractingFixedPoint hhc} := by
          rw [Set.disjoint_left]; intro ξ hξ1 hξ2
          have hpair := (commute_and_eq_fixedPoints_of_shared_fixedPoint (hyperbolicSurfaceGroup hg)
            hγ hγc ((smul_eq_self_iff_of_isHyperbolic hh ξ).mpr hξ1)
            ((smul_eq_self_iff_of_isHyperbolic hhc ξ).mpr hξ2)).2.1
          exact hsame (hconj.symm.trans (range_geodesicLine_eq_iff_endpoints_eq'.mpr (by
            rw [hyperbolicAxis_smul_zero, hyperbolicAxis_smul_infty,
              hyperbolicAxis_smul_zero, hyperbolicAxis_smul_infty]; convert hpair)).symm)
        have hd_ax := ((areUltraparallel_iff_disjoint _ _).mp
          (areUltraparallel_of_disjoint_equivariant_curves hh hhc hfp
            (continuous_bridgeCurve hg j hj) (bridgeCurve_add_one hg j hj)
            (c₂ := fun t ↦ δ • bridgeCurve hg j hj t)
            ((continuous_bridgeCurve hg j hj).const_smul δ)
            (fun t ↦ by
              rw [bridgeCurve_add_one, ← mul_smul, ← mul_smul]
              congr 1; simp [γc, δ', mul_assoc])
            (by simpa only [Set.smul_set_range] using
              (disjoint_smul_bridgeCurve hg j hj hpow).symm))).1
        rw [hconj] at hd_ax; exact hd_ax.symm
  convert hs using 2; simp

/-! #### Ray-join transverse axis intersection machinery -/

private def forwardRayPath' {g : PSL(2, ℝ)} (hg : IsHyperbolic g) {c : ℝ → ℍ}
    (hc_cont : Continuous c) (hc_eq : ∀ t : ℝ, c (t + 1) = g • c t) (t₀ : ℝ) :
    Path (discCoordinate UpperHalfPlane.I (c t₀))
      (cayleyBoundary (attractingFixedPoint hg) : ℂ) where
  toFun u := if u = 1 then (cayleyBoundary (attractingFixedPoint hg) : ℂ)
    else discCoordinate UpperHalfPlane.I (c (t₀ + (u : ℝ) / (1 - (u : ℝ))))
  source' := by simp
  target' := by simp
  continuous_toFun := by
    rw [continuous_iff_continuousAt]; intro u; by_cases hu1 : u = 1
    · subst hu1; rw [continuousAt_iff_punctured_nhds]; simp only [↓reduceIte]
      have hden : Tendsto (fun v : unitInterval ↦ 1 - (v : ℝ)) (𝓝[≠] 1) (𝓝[>] 0) :=
        tendsto_nhdsWithin_iff.2
          ⟨by simpa [sub_self] using (tendsto_const_nhds (x := (1 : ℝ))).sub
                ((continuous_subtypeVal.tendsto (1 : unitInterval)).mono_left nhdsWithin_le_nhds),
           by filter_upwards [self_mem_nhdsWithin] with v hv1
              exact sub_pos.2 (lt_of_le_of_ne v.property.2 fun h ↦ hv1 (Subtype.ext h))⟩
      have htop :
          Tendsto (fun v : unitInterval ↦ t₀ + (v : ℝ) / (1 - (v : ℝ)))
            (𝓝[≠] 1) atTop :=
        tendsto_const_nhds.add_atTop
          ((((continuous_subtypeVal.tendsto (1 : unitInterval)).mono_left
          nhdsWithin_le_nhds).pos_mul_atTop zero_lt_one
            (tendsto_inv_nhdsGT_zero.comp hden)).congr fun _ ↦ (div_eq_mul_inv _ _).symm)
      exact ((tendsto_discCoordinate_I_equivariant_atTop hg hc_cont hc_eq).comp htop).congr'
        (by filter_upwards [self_mem_nhdsWithin] with v hv1; simp [mem_compl_singleton_iff.1 hv1])
    · exact ((continuous_discCoordinate UpperHalfPlane.I).continuousAt.comp
        (hc_cont.continuousAt.comp ((continuousAt_const (y := t₀)).add
          (continuous_subtypeVal.continuousAt.div
            ((continuousAt_const (y := (1 : ℝ))).sub continuous_subtypeVal.continuousAt)
            (sub_ne_zero.2 fun h ↦ hu1 (Subtype.ext h.symm)))))).congr
        (by filter_upwards [isOpen_ne.mem_nhds hu1] with v hv1; simp [hv1])

private lemma range_symm_mem' {α : Type*} [TopologicalSpace α] {a b : α} {P : Path a b} {z : α}
    (hz : z ∈ Set.range P.symm) : z ∈ Set.range P :=
  let ⟨u, hu⟩ := hz; ⟨unitInterval.symm u, by simpa [Path.symm_apply] using hu⟩

private lemma forwardRayPath'_range_subset {g : PSL(2, ℝ)} (hg : IsHyperbolic g) {c : ℝ → ℍ}
    (hc : Continuous c) (hce : ∀ t, c (t + 1) = g • c t) (t₀ : ℝ) (z : ℂ)
    (hz : z ∈ Set.range (forwardRayPath' hg hc hce t₀)) :
    z = (cayleyBoundary (attractingFixedPoint hg) : ℂ) ∨
      z ∈ discCoordinate UpperHalfPlane.I '' (c '' Ici t₀) := by
  obtain ⟨v, rfl⟩ := hz; by_cases hv : v = 1
  · exact Or.inl (by rw [hv]; exact (forwardRayPath' hg hc hce t₀).target)
  · right; simp only [forwardRayPath', Path.coe_mk_mk, hv, ↓reduceIte]
    have hdiv : 0 ≤ (v : ℝ) / (1 - (v : ℝ)) :=
      div_nonneg v.property.1 (sub_pos.2 (lt_of_le_of_ne v.property.2 fun h ↦ hv
          (Subtype.ext h))).le
    exact ⟨c (t₀ + (v : ℝ) / (1 - (v : ℝ))),
      ⟨_, by change t₀ ≤ _; linarith, rfl⟩, rfl⟩

private def backwardRayPath' {g : PSL(2, ℝ)} (hg : IsHyperbolic g) {c : ℝ → ℍ}
    (hc_cont : Continuous c) (hc_eq : ∀ t : ℝ, c (t + 1) = g • c t) (t₀ : ℝ) :
    Path (cayleyBoundary (repellingFixedPoint hg) : ℂ)
      (discCoordinate UpperHalfPlane.I (c t₀)) :=
  (forwardRayPath' (isHyperbolic_inv_iff.2 hg) (c := fun t ↦ c (-t)) (hc_cont.comp continuous_neg)
    (fun t ↦ by have h := hc_eq (-t - 1); rw [show -t - 1 + 1 = -t by ring] at h
                rw [show -(t + 1) = -t - 1 by ring, h, inv_smul_smul]) (-t₀)).symm.cast
    (by rw [attractingFixedPoint_inv]) (by rw [neg_neg])

private lemma backwardRayPath'_range_subset {g : PSL(2, ℝ)} (hg : IsHyperbolic g)
    {c : ℝ → ℍ}
    (hc : Continuous c) (hce : ∀ t, c (t + 1) = g • c t) (t₀ : ℝ) (z : ℂ)
    (hz : z ∈ Set.range (backwardRayPath' hg hc hce t₀)) :
    z = (cayleyBoundary (repellingFixedPoint hg) : ℂ) ∨
      z ∈ discCoordinate UpperHalfPlane.I '' (c '' Iic t₀) := by
  dsimp only [backwardRayPath'] at hz; rw [Path.cast_coe] at hz
  rcases forwardRayPath'_range_subset _ _ _ (-t₀) _ (range_symm_mem' hz) with
    h | ⟨_, ⟨s, hs, rfl⟩, rfl⟩
  · exact Or.inl (by rwa [attractingFixedPoint_inv] at h)
  · exact Or.inr ⟨c (-s), ⟨-s, neg_le.1 hs, rfl⟩, rfl⟩

private lemma not_curveSeparates_rayJoin' {x₀ x₁ x₀' x₁' y₀ y₁ y₀' y₁' : ℍ}
    {e₀ e₁ f₀ f₁ : ℂ}
    (he₀ : e₀ ∈ sphere (0 : ℂ) 1) (he₁ : e₁ ∈ sphere (0 : ℂ) 1)
    (hf₀ : f₀ ∈ sphere (0 : ℂ) 1) (hf₁ : f₁ ∈ sphere (0 : ℂ) 1)
    (h13 : e₀ ≠ f₀) (h14 : e₀ ≠ f₁) (h23 : e₁ ≠ f₀) (h24 : e₁ ≠ f₁)
    (P₀ : Path e₀ (discCoordinate UpperHalfPlane.I x₀)) (E₁ : Path x₀' x₁')
    (hx₀ : x₀ = x₀') (hx₁ : x₁ = x₁')
    (P₁ : Path (discCoordinate UpperHalfPlane.I x₁) e₁)
    (Q₀ : Path f₀ (discCoordinate UpperHalfPlane.I y₀)) (E₂ : Path y₀' y₁')
    (hy₀ : y₀ = y₀') (hy₁ : y₁ = y₁')
    (Q₁ : Path (discCoordinate UpperHalfPlane.I y₁) f₁) {S₀ S₁ T₀ T₁ : Set ℍ}
    (hP₀ : ∀ z ∈ Set.range P₀, z = e₀ ∨ z ∈ discCoordinate UpperHalfPlane.I '' S₀)
    (hP₁ : ∀ z ∈ Set.range P₁, z = e₁ ∨ z ∈ discCoordinate UpperHalfPlane.I '' S₁)
    (hQ₀ : ∀ z ∈ Set.range Q₀, z = f₀ ∨ z ∈ discCoordinate UpperHalfPlane.I '' T₀)
    (hQ₁ : ∀ z ∈ Set.range Q₁, z = f₁ ∨ z ∈ discCoordinate UpperHalfPlane.I '' T₁)
    (h11 : Disjoint S₀ T₀) (h12 : Disjoint S₀ (Set.range E₂)) (h13' : Disjoint S₀ T₁)
    (h21 : Disjoint (Set.range E₁) T₀) (h22 : Disjoint (Set.range E₁) (Set.range E₂))
    (h23' : Disjoint (Set.range E₁) T₁) (h31 : Disjoint S₁ T₀)
    (h32 : Disjoint S₁ (Set.range E₂)) (h33 : Disjoint S₁ T₁) :
    ¬ TauCeti.CurveSeparates (sphere (0 : ℂ) 1) e₀ e₁ f₀ f₁ := by
  subst hx₀ hx₁ hy₀ hy₁; intro hsep
  have hjoin : ∀ {a b : ℂ} {p q : ℍ} {A B : Set ℍ}
      (R₀ : Path a (discCoordinate UpperHalfPlane.I p)) (E : Path p q)
      (R₁ : Path (discCoordinate UpperHalfPlane.I q) b),
      (∀ z ∈ Set.range R₀, z = a ∨ z ∈ discCoordinate UpperHalfPlane.I '' A) →
      (∀ z ∈ Set.range R₁, z = b ∨ z ∈ discCoordinate UpperHalfPlane.I '' B) →
      ∀ z ∈ Set.range
        (R₀.trans ((E.map (continuous_discCoordinate UpperHalfPlane.I)).trans R₁)),
        z = a ∨ z = b ∨ z ∈ discCoordinate UpperHalfPlane.I '' (A ∪ Set.range E ∪ B) := by
    rintro _ _ _ _ _ _ R₀ E R₁ h0 h1 z ⟨u, rfl⟩; rw [Path.trans_apply]; split_ifs
    · exact (h0 _ (mem_range_self _)).elim Or.inl
        fun ⟨w, hw, h⟩ ↦ Or.inr (Or.inr ⟨w, Or.inl (Or.inl hw), h⟩)
    · rw [Path.trans_apply]; split_ifs
      · exact Or.inr (Or.inr ⟨E _, Or.inl (Or.inr (mem_range_self _)), rfl⟩)
      · exact (h1 _ (mem_range_self _)).elim (Or.inr ∘ Or.inl)
          fun ⟨w, hw, h⟩ ↦ Or.inr (Or.inr ⟨w, Or.inr hw, h⟩)
  have hP := hjoin P₀ E₁ P₁ hP₀ hP₁; have hQ := hjoin Q₀ E₂ Q₁ hQ₀ hQ₁
  have hsub : ∀ {a b : ℂ} {S : Set ℍ} (R : Path a b),
      a ∈ sphere (0 : ℂ) 1 → b ∈ sphere (0 : ℂ) 1 →
      (∀ z ∈ Set.range R, z = a ∨ z = b ∨ z ∈ discCoordinate UpperHalfPlane.I '' S) →
      Set.range R ⊆ TauCeti.filledHull (sphere (0 : ℂ) 1) := fun R ha hb hR z hz ↦ by
    rw [TauCeti.filledHull_sphere (0 : ℂ) zero_le_one]
    rcases hR z hz with rfl | rfl | ⟨w, -, rfl⟩
    · exact sphere_subset_closedBall ha
    · exact sphere_subset_closedBall hb
    · exact mem_closedBall_zero_iff.2 (norm_discCoordinate_lt_one UpperHalfPlane.I w).le
  obtain ⟨z, hzP, hzQ⟩ := (TauCeti.isJordanCurve_sphere (0 : ℂ) one_pos)
    |>.range_inter_nonempty_of_curveSeparates_filledHull hsep
    (hsub _ he₀ he₁ hP) (hsub _ hf₀ hf₁ hQ)
  have hdisj : Disjoint (S₀ ∪ Set.range E₁ ∪ S₁) (T₀ ∪ Set.range E₂ ∪ T₁) := by
    simp only [Set.disjoint_union_left, Set.disjoint_union_right]; tauto
  have hnorm {w : ℍ} {c : ℂ} (hc : c ∈ sphere (0 : ℂ) 1)
      (hwc : discCoordinate UpperHalfPlane.I w = c) : False :=
    (norm_discCoordinate_lt_one UpperHalfPlane.I w).ne (hwc ▸ mem_sphere_zero_iff_norm.1 hc)
  rcases hP z hzP with rfl | rfl | ⟨w₁, hw₁, hA⟩ <;>
    rcases hQ z hzQ with rfl | rfl | ⟨w₂, hw₂, hB⟩ <;> first
    | exact h13 rfl | exact h14 rfl | exact h23 rfl | exact h24 rfl
    | exact hnorm he₀ hB | exact hnorm he₁ hB | exact hnorm hf₀ hA | exact hnorm hf₁ hA
    | exact Set.disjoint_left.1 hdisj hw₁
        ((discCoordinate_injective UpperHalfPlane.I (hA.trans hB.symm)) ▸ hw₂)

private abbrev RayDisj {g : ℕ} (hg : 2 ≤ g) (S : Set ℍ) (q : ℝ) : Prop :=
  ∀ a b : ℝ, 0 ≤ a → a < (4 * g : ℕ) → 0 ≤ b → b < (4 * g : ℕ) →
    a ≠ b → q ≠ a → q ≠ b →
    Disjoint S (Set.range (diskChordPath hg a b))

private lemma axesIntersect_of_interleaving_rays {g : ℕ} (hg : 2 ≤ g)
    {γ₀ γ₁ : hyperbolicSurfaceGroup hg} (hγ₀ : γ₀ ≠ 1) (hγ₁ : γ₁ ≠ 1)
    (hnc : ¬ Commute γ₀ γ₁)
    {c₀ c₁ : ℝ → ℍ} (hc₀_cont : Continuous c₀) (hc₁_cont : Continuous c₁)
    (hc₀_eq : ∀ t, c₀ (t + 1) = (γ₀ : PSL(2, ℝ)) • c₀ t)
    (hc₁_eq : ∀ t, c₁ (t + 1) = (γ₁ : PSL(2, ℝ)) • c₁ t)
    {s₀ s₁ u₀ u₁ q₀ q₁ q₂ q₃ : ℝ}
    (hq0 : 0 ≤ q₀) (hq01 : q₀ < q₁) (hq12 : q₁ < q₂) (hq23 : q₂ < q₃)
    (hq3N : q₃ < (4 * g : ℕ))
    (hc₀_s₀ : c₀ s₀ = diskToH hg (diskBoundaryPt (4 * g) q₀))
    (hc₀_s₁ : c₀ s₁ = diskToH hg (diskBoundaryPt (4 * g) q₂))
    (hc₁_u₀ : c₁ u₀ = diskToH hg (diskBoundaryPt (4 * g) q₁))
    (hc₁_u₁ : c₁ u₁ = diskToH hg (diskBoundaryPt (4 * g) q₃))
    (hd₀ : Disjoint (c₀ '' Iic s₀) (c₀ '' Ici s₁))
    (hd₁ : Disjoint (c₁ '' Iic u₀) (c₁ '' Ici u₁))
    (hcross : Disjoint (c₀ '' (Iic s₀ ∪ Ici s₁)) (c₁ '' (Iic u₀ ∪ Ici u₁)))
    (hray₀_lo : RayDisj hg (c₀ '' Iic s₀) q₀)
    (hray₀_hi : RayDisj hg (c₀ '' Ici s₁) q₂)
    (hray₁_lo : RayDisj hg (c₁ '' Iic u₀) q₁)
    (hray₁_hi : RayDisj hg (c₁ '' Ici u₁) q₃) :
    AxesIntersect (γ₀ : PSL(2, ℝ)) (γ₁ : PSL(2, ℝ)) := by
  have h₀ := isHyperbolic_hyperbolicSurfaceGroup hg hγ₀
  have h₁ := isHyperbolic_hyperbolicSurfaceGroup hg hγ₁
  have hfp := disjoint_fixedPoints_of_not_commute_surfaceGroup hg hγ₀ hγ₁
    (fun h ↦ hnc (Commute.eq h))
  let r₀ := (cayleyBoundary (repellingFixedPoint h₀) : ℂ)
  let a₀ := (cayleyBoundary (attractingFixedPoint h₀) : ℂ)
  let r₁ := (cayleyBoundary (repellingFixedPoint h₁) : ℂ)
  let a₁ := (cayleyBoundary (attractingFixedPoint h₁) : ℂ)
  have hne_coe {ξ₁ ξ₂ : OnePoint ℝ} (h : ξ₁ ≠ ξ₂) :
      (cayleyBoundary ξ₁ : ℂ) ≠ (cayleyBoundary ξ₂ : ℂ) :=
    fun heq ↦ h (cayleyBoundary.injective (Subtype.ext heq))
  have hne_fp {ξ₁ ξ₂ : OnePoint ℝ}
      (h1 : ξ₁ = repellingFixedPoint h₀ ∨ ξ₁ = attractingFixedPoint h₀)
      (h2 : ξ₂ = repellingFixedPoint h₁ ∨ ξ₂ = attractingFixedPoint h₁) :
      (cayleyBoundary ξ₁ : ℂ) ≠ (cayleyBoundary ξ₂ : ℂ) := fun heq ↦
    Set.disjoint_left.1 hfp h1 (cayleyBoundary.injective (Subtype.ext heq) ▸ h2)
  have hr₀a₀ := hne_coe (attractingFixedPoint_ne_repellingFixedPoint h₀).symm
  have hr₁a₁ := hne_coe (attractingFixedPoint_ne_repellingFixedPoint h₁).symm
  have hsph (w : Circle) : (w : ℂ) ∈ sphere (0 : ℂ) 1 :=
    mem_sphere_zero_iff_norm.2 (Circle.norm_coe w)
  have hdisj_img {S T : Set (closedBall (0 : ℂ) 1)} (hST : Disjoint S T) :
      Disjoint (diskToH hg '' S) (diskToH hg '' T) :=
    Set.disjoint_left.mpr fun _ ⟨a, ha, h1⟩ ⟨b, hb, h2⟩ ↦
      Set.disjoint_left.mp hST ha ((diskToH_injective hg (h1.trans h2.symm)) ▸ hb)
  have hEdisj1 : Disjoint (Set.range (diskChordPath hg q₀ q₁))
      (Set.range (diskChordPath hg q₂ q₃)) := by
    rw [range_diskChordPath, range_diskChordPath]
    exact hdisj_img (disjoint_diskChord_of_nonInterleaving (by omega)
      hq0 hq01 (by linarith) (by linarith) hq23 hq3N (Or.inl hq12))
  have hEdisj2 : Disjoint (Set.range (diskChordPath hg q₀ q₃))
      (Set.range (diskChordPath hg q₂ q₁)) := by
    rw [range_diskChordPath, range_diskChordPath, show Set.range (diskChord (4 * g) q₂ q₁) =
        Set.range (diskChord (4 * g) q₁ q₂) from Set.ext fun _ ↦
      ⟨fun ⟨u, hu⟩ ↦ ⟨Homeomorph.MappingClassGroup.flipUnit u,
          hu ▸ diskChord_flipUnit _ _ _ _⟩,
       fun ⟨u, hu⟩ ↦ ⟨Homeomorph.MappingClassGroup.flipUnit u,
          hu ▸ diskChord_flipUnit _ _ _ _⟩⟩]
    exact hdisj_img (disjoint_diskChord_of_nonInterleaving (by omega)
      hq0 (by linarith) hq3N (by linarith) hq12 (by linarith)
      (Or.inr (Or.inr (Or.inl ⟨hq01, hq23⟩))))
  have hb₁ := fun z
      (hz : z ∈ Set.range (backwardRayPath' h₁ hc₁_cont hc₁_eq u₀).symm) ↦
    backwardRayPath'_range_subset h₁ hc₁_cont hc₁_eq u₀ _ (range_symm_mem' hz)
  have hf₀ := fun z
      (hz : z ∈ Set.range (forwardRayPath' h₀ hc₀_cont hc₀_eq s₁).symm) ↦
    forwardRayPath'_range_subset h₀ hc₀_cont hc₀_eq s₁ _ (range_symm_mem' hz)
  have hsep1 : ¬ TauCeti.CurveSeparates (sphere (0 : ℂ) 1) r₀ r₁ a₀ a₁ :=
    not_curveSeparates_rayJoin' (hsph _) (hsph _) (hsph _) (hsph _) hr₀a₀
      (hne_fp (Or.inl rfl) (Or.inr rfl)) (hne_fp (Or.inr rfl) (Or.inl rfl)).symm hr₁a₁
      (backwardRayPath' h₀ hc₀_cont hc₀_eq s₀)
      (diskChordPath hg q₀ q₁) hc₀_s₀ hc₁_u₀
      (backwardRayPath' h₁ hc₁_cont hc₁_eq u₀).symm
      (forwardRayPath' h₀ hc₀_cont hc₀_eq s₁).symm
      (diskChordPath hg q₂ q₃) hc₀_s₁ hc₁_u₁
      (forwardRayPath' h₁ hc₁_cont hc₁_eq u₁)
      (backwardRayPath'_range_subset h₀ hc₀_cont hc₀_eq s₀) hb₁ hf₀
      (forwardRayPath'_range_subset h₁ hc₁_cont hc₁_eq u₁) hd₀
      (hray₀_lo q₂ q₃ (by linarith) (by linarith) (by linarith) hq3N hq23.ne (by linarith)
        (by linarith))
      (hcross.mono (Set.image_mono Set.subset_union_left) (Set.image_mono Set.subset_union_right))
      (hray₀_hi q₀ q₁ hq0 (by linarith) (by linarith) (by linarith) hq01.ne (by linarith)
        hq12.ne').symm hEdisj1
      (hray₁_hi q₀ q₁ hq0 (by linarith) (by linarith) (by linarith) hq01.ne (by linarith)
        (by linarith)).symm
      (hcross.mono (Set.image_mono Set.subset_union_right)
        (Set.image_mono Set.subset_union_left)).symm
      (hray₁_lo q₂ q₃ (by linarith) (by linarith) (by linarith) hq3N hq23.ne hq12.ne
        (by linarith)) hd₁
  have hsep2 : ¬ TauCeti.CurveSeparates (sphere (0 : ℂ) 1) r₀ a₁ a₀ r₁ :=
    not_curveSeparates_rayJoin' (hsph _) (hsph _) (hsph _) (hsph _) hr₀a₀
      (hne_fp (Or.inl rfl) (Or.inl rfl)) (hne_fp (Or.inr rfl) (Or.inr rfl)).symm hr₁a₁.symm
      (backwardRayPath' h₀ hc₀_cont hc₀_eq s₀)
      (diskChordPath hg q₀ q₃) hc₀_s₀ hc₁_u₁
      (forwardRayPath' h₁ hc₁_cont hc₁_eq u₁)
      (forwardRayPath' h₀ hc₀_cont hc₀_eq s₁).symm
      (diskChordPath hg q₂ q₁) hc₀_s₁ hc₁_u₀
      (backwardRayPath' h₁ hc₁_cont hc₁_eq u₀).symm
      (backwardRayPath'_range_subset h₀ hc₀_cont hc₀_eq s₀)
      (forwardRayPath'_range_subset h₁ hc₁_cont hc₁_eq u₁) hf₀ hb₁ hd₀
      (hray₀_lo q₂ q₁ (by linarith) (by linarith) (by linarith) (by linarith) hq12.ne'
        (by linarith) hq01.ne)
      (hcross.mono (Set.image_mono Set.subset_union_left) (Set.image_mono Set.subset_union_left))
      (hray₀_hi q₀ q₃ hq0 (by linarith) (by linarith) hq3N (by linarith) (by linarith)
        hq23.ne).symm hEdisj2
      (hray₁_lo q₀ q₃ hq0 (by linarith) (by linarith) hq3N (by linarith) hq01.ne'
        (by linarith)).symm
      (hcross.mono (Set.image_mono Set.subset_union_right)
        (Set.image_mono Set.subset_union_right)).symm
      (hray₁_hi q₂ q₁ (by linarith) (by linarith) (by linarith) (by linarith)
        hq12.ne' hq23.ne'
        (by linarith)) hd₁.symm
  have hsep : TauCeti.CurveSeparates (sphere (0 : ℂ) 1) r₀ a₀ r₁ a₁ := by
    rcases (TauCeti.isJordanCurve_sphere (0 : ℂ) one_pos).curveSeparates_trichotomy
        (hsph _) (hsph _) (hsph _) (hsph _) hr₀a₀ (hne_fp (Or.inl rfl) (Or.inl rfl))
        (hne_fp (Or.inl rfl) (Or.inr rfl)) (hne_fp (Or.inr rfl) (Or.inl rfl))
        (hne_fp (Or.inr rfl) (Or.inr rfl)) hr₁a₁ with h | h | h <;>
      first | exact h | exact absurd h hsep1 | exact absurd h hsep2
  have hfp' : Disjoint ({hyperbolicAxis h₀ • ((0 : ℝ) : OnePoint ℝ),
        hyperbolicAxis h₀ • ∞} : Set (OnePoint ℝ))
      {hyperbolicAxis h₁ • ((0 : ℝ) : OnePoint ℝ), hyperbolicAxis h₁ • ∞} := by
    simpa only [hyperbolicAxis_smul_zero, hyperbolicAxis_smul_infty] using hfp
  have hnot_up : ¬ AreUltraparallel (hyperbolicAxis h₀) (hyperbolicAxis h₁) := by
    rw [areUltraparallel_iff_not_curveSeparates _ _ hfp']; push Not
    simpa only [hyperbolicAxis_smul_zero, hyperbolicAxis_smul_infty] using hsep
  refine (Fuchsian.axesIntersect_iff h₀ h₁).mpr ⟨fun heq ↦ Set.disjoint_left.1 hfp'
    (mem_insert _ _) ((range_geodesicLine_eq_iff_endpoints_eq'.mp heq) ▸ mem_insert _ _), ?_⟩
  rw [← Set.not_disjoint_iff_nonempty_inter]
  exact fun hd ↦ hnot_up ((areUltraparallel_iff_disjoint _ _).mpr ⟨hd, hfp'⟩)

/-! #### Side-chord curve helpers for handle duals -/

private def dualChordPath {g : ℕ} (hg : 2 ≤ g) (i : Fin g) :
    Path (diskToH hg (diskBoundaryPt (4 * g) (4 * (i.val : ℝ) + 3 / 2)))
      ((handleDual hg i : PSL(2, ℝ)) •
        diskToH hg (diskBoundaryPt (4 * g) (4 * (i.val : ℝ) + 3 / 2))) :=
  (diskChordPath hg (4 * (i.val : ℝ) + 3 / 2) (4 * (i.val : ℝ) + 7 / 2)).cast rfl <| by
    let k : Fin (4 * g) := ⟨4 * i.val + 1, by omega⟩
    have h := surfaceSideGen_smul_diskToH hg k ⟨1 / 2, by norm_num, by norm_num⟩
    have hp : (commutatorPair g k).val = 4 * i.val + 3 := by simp [commutatorPair_def, k]; omega
    rw [← handleDual_def hg i] at h
    convert h using 2 <;> [skip; rw [hp]] <;> (dsimp [k]; push_cast; ring)

private def dualChordCurve {g : ℕ} (hg : 2 ≤ g) (i : Fin g) : ℝ → ℍ :=
  extendEquivariantPath (handleDual hg i : PSL(2, ℝ)) (dualChordPath hg i)

private lemma continuous_dualChordCurve {g : ℕ} (hg : 2 ≤ g) (i : Fin g) :
    Continuous (dualChordCurve hg i) :=
  continuous_extendEquivariantPath (dualChordPath hg i).continuous <|
    (dualChordPath hg i).target.trans (congrArg _ (dualChordPath hg i).source.symm)

private lemma dualChordCurve_add_one {g : ℕ} (hg : 2 ≤ g) (i : Fin g) (t : ℝ) :
    dualChordCurve hg i (t + 1) = (handleDual hg i : PSL(2, ℝ)) • dualChordCurve hg i t :=
  extendEquivariantPath_add_one _ _ t

private lemma dualChordCurve_zero {g : ℕ} (hg : 2 ≤ g) (i : Fin g) :
    dualChordCurve hg i 0 = diskToH hg (diskBoundaryPt (4 * g) (4 * (i.val : ℝ) + 3 / 2)) :=
  (extendEquivariantPath_of_mem_Ico _ _ (u := ⟨0, le_rfl, zero_le_one⟩) (by norm_num)).trans
    (dualChordPath hg i).source

private lemma dualChordCurve_one {g : ℕ} (hg : 2 ≤ g) (i : Fin g) :
    dualChordCurve hg i 1 = diskToH hg (diskBoundaryPt (4 * g) (4 * (i.val : ℝ) + 7 / 2)) := by
  have h := dualChordCurve_add_one hg i 0; rw [zero_add, dualChordCurve_zero] at h
  refine h.trans ((dualChordPath hg i).target.symm.trans ?_)
  dsimp only [dualChordPath]; rw [Path.cast_coe]; exact (diskChordPath hg _ _).target

private lemma dualChordCurve_eq_smul {g : ℕ} (hg : 2 ≤ g) (i : Fin g) (t : ℝ) :
    dualChordCurve hg i t =
      ((handleDual hg i ^ ⌊t⌋ : hyperbolicSurfaceGroup hg) : PSL(2, ℝ)) •
        diskToH hg (diskChord (4 * g) (4 * (i.val : ℝ) + 3 / 2) (4 * (i.val : ℝ) + 7 / 2)
          ⟨t - (⌊t⌋ : ℝ), sub_nonneg.mpr (Int.floor_le t),
            by linarith [Int.lt_floor_add_one t]⟩) := by
  change extendEquivariantPath _ (dualChordPath hg i) t = _
  rw [extendEquivariantPath_eq _ (dualChordPath hg i) (n := ⌊t⌋) rfl
    (u := ⟨t - (⌊t⌋ : ℝ),
    sub_nonneg.mpr (Int.floor_le t), by linarith [Int.lt_floor_add_one t]⟩) rfl,
    Subgroup.coe_zpow]; simp [dualChordPath]

private lemma zpow_inj_surfaceGroup {g : ℕ} (hg : 2 ≤ g) {γ : hyperbolicSurfaceGroup hg}
    (hγ : γ ≠ 1) {a b : ℤ} (h : γ ^ a = γ ^ b) : a = b := by
  have h1 : γ ^ (a - b) = 1 := by
    rw [sub_eq_add_neg, _root_.zpow_add, h, zpow_neg, mul_inv_cancel]
  have hz := (zpow_eq_one_iff_of_isHyperbolic (isHyperbolic_hyperbolicSurfaceGroup hg hγ)
    (a - b)).mp (by simpa [Subgroup.coe_zpow] using congrArg Subtype.val h1)
  omega

private lemma dualChord_smul_eq_classification {g : ℕ} (hg : 2 ≤ g) (i : Fin g)
    {t : ℝ} {z : closedBall (0 : ℂ) 1} {γ₂ : hyperbolicSurfaceGroup hg}
    (heq : dualChordCurve hg i t = (γ₂ : PSL(2, ℝ)) • diskToH hg z) :
    (γ₂ = handleDual hg i ^ ⌊t⌋ ∧
      z ∈ Set.range
        (diskChord (4 * g) (4 * (i.val : ℝ) + 3 / 2) (4 * (i.val : ℝ) + 7 / 2)) ∧
      (t = (⌊t⌋ : ℝ) → z = diskBoundaryPt (4 * g) (4 * (i.val : ℝ) + 3 / 2))) ∨
    (t = (⌊t⌋ : ℝ) ∧ γ₂ = handleDual hg i ^ (⌊t⌋ - 1) ∧
      z = diskBoundaryPt (4 * g) (4 * (i.val : ℝ) + 7 / 2)) := by
  let u : Icc (0 : ℝ) 1 := ⟨t - (⌊t⌋ : ℝ), sub_nonneg.mpr (Int.floor_le t),
    by linarith [Int.lt_floor_add_one t]⟩
  have hiN : 4 * (i.val : ℝ) + 7 / 2 < (4 * g : ℕ) := by
    have : (i.val : ℝ) + 1 ≤ g := by exact_mod_cast (i.isLt : i.val + 1 ≤ g)
    push_cast; linarith
  have hnv := bridge_nonVertex hg (a := 4 * (i.val : ℝ) + 3 / 2) (b := 4 * (i.val : ℝ) + 7 / 2)
    (by positivity) (by linarith) (by positivity) hiN (by linarith)
    (fun n h ↦ nat_ne_four_mul_add_quarter i.val 6 (by omega) n (by norm_num; exact h))
    (fun n h ↦ nat_ne_four_mul_add_quarter i.val 14 (by omega) n (by norm_num; exact h))
  rcases eq_or_eq_sideGen_of_smul_eq hg (hnv _ (mem_range_self u))
      ((dualChordCurve_eq_smul hg i t).symm.trans heq) with
    ⟨rfl, hge⟩ | ⟨m, r, hr0, hr1, hx_arc, hz_pair, hgen⟩
  · refine Or.inl ⟨hge.symm, mem_range_self u, fun htn ↦ ?_⟩
    rw [show u = ⟨0, le_rfl, zero_le_one⟩ from Subtype.ext (by
      change t - (⌊t⌋ : ℝ) = 0; rw [htn, Int.floor_intCast, sub_self]), diskChord_zero]
  · obtain ⟨hu0, hx_pt, rfl⟩ := diskChord_eq_polygonArc_imp hg (by positivity) (by linarith)
      (by positivity) hiN (by linarith) (by change t - _ < 1; linarith [Int.lt_floor_add_one t])
      hr0 hr1 hx_arc (k := ⟨4 * i.val + 1, by omega⟩) (by push_cast; linarith)
      (by push_cast; linarith)
    rw [← handleDual_def hg i] at hgen
    refine Or.inr ⟨by change (u : ℝ) = 0 at hu0; linarith,
      by simpa [mul_assoc, _root_.zpow_sub, zpow_one] using (congrArg (· * (handleDual hg i)⁻¹)
          (show handleDual hg i ^ ⌊t⌋ = γ₂ * handleDual hg i by
            simpa [mul_assoc] using congrArg (γ₂ * ·) hgen)).symm, ?_⟩
    rw [hz_pair, hx_pt]
    exact diskBoundaryPair_of_side hg ⟨4 * i.val + 1, by omega⟩ (t := ⟨1 / 2, by norm_num,
      by norm_num⟩) (by norm_num) (by norm_num) (by push_cast; ring)
      (by rw [show (commutatorPair g ⟨4 * i.val + 1, by omega⟩).val = 4 * i.val + 3 by
            simp only [commutatorPair_def, Fin.val_mk]; omega]; push_cast; ring)

private lemma handleDual_ne_one' {g : ℕ} (hg : 2 ≤ g) (i : Fin g) : handleDual hg i ≠ 1 :=
  fun h1 ↦ not_commute_handleCuff_handleDual hg i (h1 ▸ Commute.one_right _)

private lemma dualChord_iic_disjoint_ici {g : ℕ} (hg : 2 ≤ g) (i : Fin g) :
    Disjoint (dualChordCurve hg i '' Iic 0) (dualChordCurve hg i '' Ici 1) := by
  rw [Set.disjoint_left]; rintro _ ⟨t₁, ht₁, rfl⟩ ⟨t₂, ht₂, h12⟩
  have h2 : 1 ≤ ⌊t₂⌋ := Int.le_floor.mpr (by simpa using ht₂)
  have h1 : ⌊t₁⌋ ≤ 0 := Int.floor_le_iff.mpr (by
    have : t₁ ≤ 0 := ht₁; simpa using this.trans_lt zero_lt_one)
  rcases dualChord_smul_eq_classification hg i
      (h12.symm.trans (dualChordCurve_eq_smul hg i t₂)) with ⟨hge, _⟩ | ⟨_, hge, _⟩ <;>
    have := zpow_inj_surfaceGroup hg (handleDual_ne_one' hg i) hge <;> omega

private lemma dualChord_ray_disjoint_chord {g : ℕ} (hg : 2 ≤ g) (i : Fin g) (isIic : Bool) :
    RayDisj hg (dualChordCurve hg i '' cond isIic (Iic 0) (Ici 1))
      (cond isIic (4 * (i.val : ℝ) + 3 / 2) (4 * (i.val : ℝ) + 7 / 2)) := by
  intro a b ha0 haN hb0 hbN hab hxa hxb
  rw [Set.disjoint_left]; rintro _ ⟨t₁, ht₁, rfl⟩ h2
  rw [range_diskChordPath] at h2; obtain ⟨y, hy, h12⟩ := h2
  have heq : dualChordCurve hg i t₁ = ((1 : hyperbolicSurfaceGroup hg) : PSL(2, ℝ)) •
      diskToH hg y := by rw [OneMemClass.coe_one, one_smul]; exact h12.symm
  have hiN : 4 * (i.val : ℝ) + 7 / 2 < (4 * g : ℕ) := by
    have : (i.val : ℝ) + 1 ≤ g := by exact_mod_cast (i.isLt : i.val + 1 ≤ g)
    push_cast; linarith
  cases isIic <;> simp only [Bool.cond_false, Bool.cond_true] at ht₁ hxa hxb ⊢
  · have : 1 ≤ ⌊t₁⌋ := Int.le_floor.mpr (by simpa using ht₁)
    rcases dualChord_smul_eq_classification hg i heq with ⟨hge, _⟩ | ⟨_, _, hy_eq⟩
    · have := zpow_inj_surfaceGroup hg (handleDual_ne_one' hg i) (a := ⌊t₁⌋) (b := 0)
        (by simpa using hge.symm); omega
    · rw [hy_eq] at hy
      exact not_mem_diskChord_of_boundary_ne' (by omega) ha0 haN hb0 hbN (by positivity) hiN
        hab hxa hxb hy
  · have : ⌊t₁⌋ ≤ 0 := Int.floor_le_iff.mpr (by
      have : t₁ ≤ 0 := ht₁; simpa using this.trans_lt zero_lt_one)
    rcases dualChord_smul_eq_classification hg i heq with ⟨hge, _, hpt⟩ | ⟨_, hge, _⟩
    · have hfl0 := zpow_inj_surfaceGroup hg (handleDual_ne_one' hg i) (a := ⌊t₁⌋) (b := 0)
        (by simpa using hge.symm)
      rw [hpt (by rw [le_antisymm ht₁ (by simpa [hfl0] using Int.floor_le t₁),
        Int.floor_zero, Int.cast_zero])] at hy
      exact not_mem_diskChord_of_boundary_ne' (by omega) ha0 haN hb0 hbN (by positivity)
        (by linarith) hab hxa hxb hy
    · have := zpow_inj_surfaceGroup hg (handleDual_ne_one' hg i) (a := ⌊t₁⌋ - 1) (b := 0)
        (by simpa using hge.symm); omega

/-- **Left bridge intersection**: `bridgeElt hg j hj` transversely intersects `handleDual hg j`. -/
theorem axesIntersect_bridgeElt_handleDual_left {g : ℕ} (hg : 2 ≤ g) (j : ℕ)
    (hj : j + 1 < g) :
    AxesIntersect (bridgeElt hg j hj : PSL(2, ℝ))
      (handleDual hg ⟨j, by omega⟩ : PSL(2, ℝ)) := by
  let j₀ : Fin g := ⟨j, by omega⟩
  have hbound : 4 * (j : ℝ) + 27 / 4 < (4 * g : ℕ) := by
    have : (j : ℝ) + 2 ≤ g := by exact_mod_cast (show j + 2 ≤ g by omega)
    push_cast; linarith
  let c₁ : ℝ → ℍ := fun t ↦ bridgeCurve hg j hj (-t)
  have hc₁_cont : Continuous c₁ := (continuous_bridgeCurve hg j hj).comp continuous_neg
  have hc₁_eq : ∀ t, c₁ (t + 1) =
      (((bridgeElt hg j hj)⁻¹ : hyperbolicSurfaceGroup hg) : PSL(2, ℝ)) • c₁ t :=
    fun t ↦ by
    dsimp only [c₁]; have h := bridgeCurve_add_one hg j hj (-t - 1)
    rw [show -t - 1 + 1 = -t by ring] at h
    rw [show -(t + 1) = -t - 1 by ring, h, Subgroup.coe_inv, inv_smul_smul]
  have hd_b : Disjoint (bridgeCurve hg j hj '' Iic 0) (bridgeCurve hg j hj '' Ici (1 / 2)) := by
    rw [Set.disjoint_left]; rintro _ ⟨t₁, ht₁, rfl⟩ ⟨t₂, ht₂, h12⟩
    have hfl1 : ⌊t₁⌋ ≤ 0 := Int.floor_le_iff.mpr (by
      have : t₁ ≤ 0 := ht₁; simpa using this.trans_lt zero_lt_one)
    have hdisj := disjoint_bridgeChordB_bridgeChordA j hj
    have hq3_mem : diskBoundaryPt (4 * g) (4 * (j : ℝ) + 27 / 4) ∈ bridgeChordA g j :=
      ⟨⟨1, zero_le_one, le_rfl⟩, diskChord_one _ _ _⟩
    rcases bridgeCurve_eval hg j hj t₂ with
      ⟨hf2, u₂, _, _, hcur₂⟩ | ⟨_, u₂, _, _, hcur₂⟩
    · have : (0 : ℤ) < ⌊t₂⌋ := by
        have : (1 / 2 : ℝ) ≤ t₂ := ht₂
        exact_mod_cast (by linarith : (0 : ℝ) < (⌊t₂⌋ : ℝ))
      rcases bridgeCurve_smul_eq_classification hg j hj (h12.symm.trans hcur₂) with
        ⟨hge, _⟩ | ⟨_, hA, _⟩ | ⟨_, _, hq3⟩
      · have := zpow_inj_surfaceGroup hg (bridgeElt_ne_one hg j hj) hge; omega
      · exact Set.disjoint_left.mp hdisj (mem_range_self u₂) hA
      · exact Set.disjoint_left.mp hdisj (mem_range_self u₂) (hq3 ▸ hq3_mem)
    · have hfl2 : 0 ≤ ⌊t₂⌋ := Int.le_floor.mpr (by
        have : (1 / 2 : ℝ) ≤ t₂ := ht₂; push_cast; linarith)
      rcases bridgeCurve_smul_eq_classification hg j hj (h12.symm.trans hcur₂) with
        ⟨_, hB, _⟩ | ⟨hge, _, hf1, _⟩ | ⟨_, hge, _⟩
      · exact Set.disjoint_left.mp hdisj hB (mem_range_self u₂)
      · have : ⌊t₁⌋ < 0 := by
          have : t₁ ≤ 0 := ht₁; exact_mod_cast (by linarith : (⌊t₁⌋ : ℝ) < 0)
        have := zpow_inj_surfaceGroup hg (bridgeElt_ne_one hg j hj) (mul_right_cancel hge); omega
      · have := zpow_inj_surfaceGroup hg (bridgeElt_ne_one hg j hj) (mul_right_cancel hge); omega
  have hd₁ : Disjoint (c₁ '' Iic (-1 / 2)) (c₁ '' Ici 0) := by
    rw [Set.disjoint_left]; rintro w ⟨t₁, ht₁, rfl⟩ ⟨t₂, ht₂, h12⟩
    dsimp only [c₁] at h12
    exact Set.disjoint_left.mp hd_b
      ⟨-t₂, by change -t₂ ≤ 0; linarith [show (0 : ℝ) ≤ t₂ from ht₂], h12⟩
      ⟨-t₁, by change (1 / 2 : ℝ) ≤ -t₁; linarith [show t₁ ≤ -1 / 2 from ht₁],
        rfl⟩
  have hcross : Disjoint (dualChordCurve hg j₀ '' (Iic 0 ∪ Ici 1))
      (c₁ '' (Iic (-1 / 2) ∪ Ici 0)) := by
    rw [Set.disjoint_left]; rintro _ ⟨s, -, rfl⟩ ⟨t, ht, hst⟩
    have ht' : -t ≤ 0 ∨ 1 / 2 ≤ -t :=
      ht.elim (fun h ↦ Or.inr (by linarith [show t ≤ -1 / 2 from h]))
        (fun h ↦ Or.inl (by linarith [show (0 : ℝ) ≤ t from h]))
    let u₀ : Icc (0 : ℝ) 1 :=
      ⟨s - (⌊s⌋ : ℝ), sub_nonneg.mpr (Int.floor_le s),
        by linarith [Int.lt_floor_add_one s]⟩
    have hy_mem :
        diskChord (4 * g) (4 * (j₀.val : ℝ) + 3 / 2) (4 * (j₀.val : ℝ) + 7 / 2) u₀ ∈
        Set.range (diskChord (4 * g) (4 * (j : ℝ) + 3 / 2) (4 * (j : ℝ) + 7 / 2)) :=
      mem_range_self u₀
    rcases bridgeCurve_smul_eq_classification hg j hj
        (hst.trans (dualChordCurve_eq_smul hg j₀ s)) with
      ⟨hge, _, hpt0, hpt_half, hle⟩ | ⟨hge, _⟩ | ⟨_, hge, _⟩
    · have ⟨hfl0, _⟩ := bridge_zpow_eq_dual_zpow_iff hg j hj j₀
        (handleCuffCoord_bridgeElt hg j hj).1 (by simp [bridgeElt_def, handleDualCoord_cuff])
        hge.symm
      rcases ht' with hneg | hpos
      · have harg : -t = (⌊-t⌋ : ℝ) := by
          rw [hfl0, Int.cast_zero]
          exact le_antisymm hneg (by simpa [hfl0] using Int.floor_le (-t))
        rw [hpt0 harg] at hy_mem
        exact not_mem_diskChord_of_boundary_ne' (by omega) (by positivity) (by linarith)
          (by positivity) (by linarith) (by positivity) (by linarith) (by linarith) (by linarith)
          (by linarith) hy_mem
      · have harg : -t = (⌊-t⌋ : ℝ) + 1 / 2 := by
          rw [hfl0, Int.cast_zero, sub_zero] at hle; rw [hfl0, Int.cast_zero, zero_add]; linarith
        rw [hpt_half harg] at hy_mem
        exact not_mem_diskChord_of_boundary_ne' (by omega) (by positivity) (by linarith)
          (by positivity) (by linarith) (by positivity) (by linarith) (by linarith) (by linarith)
          (by linarith) hy_mem
    · exact bridgeElt_zpow_mul_cuff_ne_dual_zpow hg j hj j₀ ⌊-t⌋ ⌊s⌋ hge.symm
    · exact bridgeElt_zpow_mul_cuff_ne_dual_zpow hg j hj j₀ (⌊-t⌋ - 1) ⌊s⌋ hge.symm
  have hbridge_ray (isLo : Bool) : RayDisj hg (c₁ '' cond isLo (Iic (-1 / 2)) (Ici 0))
      (cond isLo (4 * (j : ℝ) + 11 / 4) (4 * (j : ℝ) + 17 / 4)) := by
    intro a b ha0 haN hb0 hbN hab hxa hxb
    rw [Set.disjoint_left]; rintro _ ⟨t, ht, rfl⟩ h2
    rw [range_diskChordPath] at h2; obtain ⟨y, hy, h12⟩ := h2
    rcases bridgeCurve_smul_eq_classification hg j hj
        (show bridgeCurve hg j hj (-t) =
            ((1 : hyperbolicSurfaceGroup hg) : PSL(2, ℝ)) • diskToH hg y by
          rw [OneMemClass.coe_one, one_smul]; exact h12.symm) with
      ⟨hge, _, hpt0, hpt_half, hle⟩ | ⟨hge, _⟩ | ⟨_, hge, _⟩
    · have hfl0 := zpow_inj_surfaceGroup hg (bridgeElt_ne_one hg j hj) (a := ⌊-t⌋) (b := 0)
        (by simpa using hge.symm)
      cases isLo <;> simp only [Bool.cond_false, Bool.cond_true] at ht hxa hxb
      · have harg : -t = (⌊-t⌋ : ℝ) := by
          rw [hfl0, Int.cast_zero]
          exact le_antisymm (by linarith [show (0 : ℝ) ≤ t from ht])
            (by simpa [hfl0] using Int.floor_le (-t))
        rw [hpt0 harg] at hy
        exact not_mem_diskChord_of_boundary_ne' (by omega) ha0 haN hb0 hbN
          (by positivity) (by linarith) hab hxa hxb hy
      · have harg : -t = (⌊-t⌋ : ℝ) + 1 / 2 := by
          have : (1 / 2 : ℝ) ≤ -t := by linarith [show t ≤ -1 / 2 from ht]
          rw [hfl0, Int.cast_zero, sub_zero] at hle; rw [hfl0, Int.cast_zero, zero_add]; linarith
        rw [hpt_half harg] at hy
        exact not_mem_diskChord_of_boundary_ne' (by omega) ha0 haN hb0 hbN
          (by positivity) (by linarith) hab hxa hxb hy
    · exact bridgeElt_zpow_mul_cuff_ne_dual_zpow hg j hj j₀ ⌊-t⌋ 0 (by simpa using hge.symm)
    · exact bridgeElt_zpow_mul_cuff_ne_dual_zpow hg j hj j₀ (⌊-t⌋ - 1) 0
        (by simpa using hge.symm)
  have hax := axesIntersect_of_interleaving_rays hg (handleDual_ne_one' hg j₀)
    (inv_ne_one.mpr (bridgeElt_ne_one hg j hj))
    (fun hc ↦ not_commute_bridgeElt_handleDual_left hg j hj (by simpa using hc.inv_right.symm))
    (continuous_dualChordCurve hg j₀) hc₁_cont (dualChordCurve_add_one hg j₀) hc₁_eq
    (s₀ := 0) (s₁ := 1) (u₀ := -1 / 2) (u₁ := 0)
    (q₀ := 4 * (j : ℝ) + 3 / 2) (q₁ := 4 * (j : ℝ) + 11 / 4)
    (q₂ := 4 * (j : ℝ) + 7 / 2) (q₃ := 4 * (j : ℝ) + 17 / 4)
    (by positivity) (by linarith) (by linarith) (by linarith) (by linarith)
    (dualChordCurve_zero hg j₀) (dualChordCurve_one hg j₀)
    (by dsimp [c₁]; norm_num; exact bridgeCurve_half hg j hj)
    (by dsimp [c₁]; norm_num; exact bridgeCurve_zero hg j hj)
    (dualChord_iic_disjoint_ici hg j₀) hd₁ hcross
    (dualChord_ray_disjoint_chord hg j₀ true) (dualChord_ray_disjoint_chord hg j₀ false)
    (hbridge_ray true) (hbridge_ray false)
  have hinv_ax :
      AxesIntersect ((bridgeElt hg j hj : PSL(2, ℝ))⁻¹)
        (handleDual hg j₀ : PSL(2, ℝ)) := by
    simpa [Subgroup.coe_inv] using axesIntersect_psl_symm hax
  rw [Fuchsian.axesIntersect_def] at hinv_ax ⊢
  obtain ⟨h₁, h₂, hne, z, hz1, hz2⟩ := hinv_ax
  have h₁' := isHyperbolic_inv_iff.mp h₁
  exact ⟨h₁', h₂, by simpa [range_geodesicLine_hyperbolicAxis_inv h₁'] using hne, z,
    by simpa [range_geodesicLine_hyperbolicAxis_inv h₁'] using hz1, hz2⟩

/-- **Right bridge intersection**: the conjugate `(handleCuff j)⁻¹ * bridgeElt j * handleCuff j`
transversely intersects `handleDual (j + 1)`. -/
theorem axesIntersect_conj_bridgeElt_handleDual_right {g : ℕ} (hg : 2 ≤ g) (j : ℕ)
    (hj : j + 1 < g) :
    AxesIntersect
      (((handleCuff hg ⟨j, by omega⟩)⁻¹ * bridgeElt hg j hj *
        handleCuff hg ⟨j, by omega⟩ : hyperbolicSurfaceGroup hg) : PSL(2, ℝ))
      (handleDual hg ⟨j + 1, hj⟩ : PSL(2, ℝ)) := by
  let j₀ : Fin g := ⟨j, by omega⟩; let j₁ : Fin g := ⟨j + 1, hj⟩
  let ec : hyperbolicSurfaceGroup hg :=
    (handleCuff hg j₀)⁻¹ * bridgeElt hg j hj * handleCuff hg j₀
  have hec_ne : ec ≠ 1 := fun h ↦ bridgeElt_ne_one hg j hj (by
    simpa [ec, mul_assoc] using
      congrArg (fun x ↦ handleCuff hg j₀ * x * (handleCuff hg j₀)⁻¹) h)
  have hconj_pow (m : ℤ) :
      (handleCuff hg j₀)⁻¹ * bridgeElt hg j hj ^ m * handleCuff hg j₀ =
      ec ^ m := by
    simpa [ec, MulAut.conj_apply] using map_zpow (MulAut.conj (handleCuff hg j₀)⁻¹)
      (bridgeElt hg j hj) m
  have hbound : 4 * (j : ℝ) + 15 / 2 < (4 * g : ℕ) := by
    have : (j : ℝ) + 2 ≤ g := by exact_mod_cast (show j + 2 ≤ g by omega)
    push_cast; linarith
  have hq1_eq : 4 * (j₁.val : ℝ) + 3 / 2 = 4 * (j : ℝ) + 11 / 2 := by
    dsimp [j₁]; push_cast; ring
  have hq3_eq : 4 * (j₁.val : ℝ) + 7 / 2 = 4 * (j : ℝ) + 15 / 2 := by
    dsimp [j₁]; push_cast; ring
  let c₀ : ℝ → ℍ :=
    fun t ↦ ((handleCuff hg j₀ : PSL(2, ℝ))⁻¹) • bridgeCurve hg j hj (t + 1 / 2)
  have hc₀_cont : Continuous c₀ :=
    (continuous_const_smul ((handleCuff hg j₀ : PSL(2, ℝ))⁻¹)).comp
    ((continuous_bridgeCurve hg j hj).comp (continuous_id.add continuous_const))
  have hc₀_eq : ∀ t, c₀ (t + 1) = (ec : PSL(2, ℝ)) • c₀ t := fun t ↦ by
    dsimp only [c₀, ec]; rw [show t + 1 + 1 / 2 = t + 1 / 2 + 1 by ring, bridgeCurve_add_one]
    simp only [Subgroup.coe_mul, Subgroup.coe_inv, ← mul_smul, mul_assoc, mul_inv_cancel, mul_one]
  have hclass : ∀ {t : ℝ} {z : closedBall (0 : ℂ) 1} {γ₂ : hyperbolicSurfaceGroup hg},
      c₀ t = (γ₂ : PSL(2, ℝ)) • diskToH hg z →
      (γ₂ = (handleCuff hg j₀)⁻¹ * bridgeElt hg j hj ^ ⌊t + 1 / 2⌋ ∧
        z ∈ bridgeChordB g j) ∨
      (γ₂ = ec ^ ⌊t + 1 / 2⌋ ∧ z ∈ bridgeChordA g j ∧
        1 / 2 ≤ (t + 1 / 2) - (⌊t + 1 / 2⌋ : ℝ) ∧
        (t = (⌊t + 1 / 2⌋ : ℝ) → z = diskBoundaryPt (4 * g) (4 * (j : ℝ) + 1 / 4))) ∨
      (t + 1 / 2 = (⌊t + 1 / 2⌋ : ℝ) ∧ γ₂ = ec ^ (⌊t + 1 / 2⌋ - 1) ∧
        z = diskBoundaryPt (4 * g) (4 * (j : ℝ) + 27 / 4)) := by
    intro t z γ₂ h
    rcases bridgeCurve_smul_eq_classification hg j hj
        (show bridgeCurve hg j hj (t + 1 / 2) =
            ((handleCuff hg j₀ * γ₂ : hyperbolicSurfaceGroup hg) : PSL(2, ℝ)) •
              diskToH hg z by
          dsimp only [c₀] at h; rw [Subgroup.coe_mul, mul_smul, ← h, smul_inv_smul]) with
      ⟨hge, hB, _⟩ | ⟨hge, hA, hf, hpt⟩ | ⟨ht_int, hge, hq3⟩
    · exact Or.inl
        ⟨by simpa [mul_assoc] using congrArg ((handleCuff hg j₀)⁻¹ * ·) hge, hB⟩
    · refine Or.inr (Or.inl ⟨?_, hA, hf, fun h0 ↦ hpt (by linarith)⟩)
      have h1 := congrArg ((handleCuff hg j₀)⁻¹ * ·) hge
      rw [← mul_assoc, inv_mul_cancel, one_mul, ← mul_assoc] at h1; exact h1.trans (hconj_pow _)
    · refine Or.inr (Or.inr ⟨ht_int, ?_, hq3⟩)
      have h1 := congrArg ((handleCuff hg j₀)⁻¹ * ·) hge
      rw [← mul_assoc, inv_mul_cancel, one_mul, ← mul_assoc] at h1; exact h1.trans (hconj_pow _)
  have hd₀ : Disjoint (c₀ '' Iic 0) (c₀ '' Ici (1 / 2)) := by
    rw [Set.disjoint_left]; rintro _ ⟨t₁, ht₁, rfl⟩ ⟨t₂, ht₂, h12⟩
    have hdisj := disjoint_bridgeChordB_bridgeChordA j hj
    have hq3_mem : diskBoundaryPt (4 * g) (4 * (j : ℝ) + 27 / 4) ∈ bridgeChordA g j :=
      ⟨⟨1, zero_le_one, le_rfl⟩, diskChord_one _ _ _⟩
    have hfl1 : ⌊t₁ + 1 / 2⌋ ≤ 0 := Int.floor_le_iff.mpr (by
      have : t₁ ≤ 0 := ht₁; norm_num; linarith)
    have hfl2 : 1 ≤ ⌊t₂ + 1 / 2⌋ := Int.le_floor.mpr (by
      have : (1 / 2 : ℝ) ≤ t₂ := ht₂; norm_num; linarith)
    rcases bridgeCurve_eval hg j hj (t₂ + 1 / 2) with
      ⟨_, u₂, _, _, hcur₂⟩ | ⟨_, u₂, _, _, hcur₂⟩
    · rcases hclass (show c₀ t₁ =
            (((handleCuff hg j₀)⁻¹ * bridgeElt hg j hj ^ ⌊t₂ + 1 / 2⌋ :
            hyperbolicSurfaceGroup hg) : PSL(2, ℝ)) •
              diskToH hg
                (diskChord (4 * g) (4 * (j : ℝ) + 17 / 4) (4 * (j : ℝ) + 11 / 4) u₂) by
            rw [h12.symm]; dsimp only [c₀]
            rw [hcur₂, Subgroup.coe_mul, Subgroup.coe_inv, mul_smul])
        with ⟨hge, _⟩ | ⟨_, hA, _⟩ | ⟨_, _, hq3⟩
      · have := zpow_inj_surfaceGroup hg (bridgeElt_ne_one hg j hj) (mul_left_cancel hge); omega
      · exact Set.disjoint_left.mp hdisj (mem_range_self u₂) hA
      · exact Set.disjoint_left.mp hdisj (mem_range_self u₂) (hq3 ▸ hq3_mem)
    · rcases hclass (show c₀ t₁ =
            ((ec ^ ⌊t₂ + 1 / 2⌋ : hyperbolicSurfaceGroup hg) : PSL(2, ℝ)) •
              diskToH hg
                (diskChord (4 * g) (4 * (j : ℝ) + 1 / 4) (4 * (j : ℝ) + 27 / 4) u₂) by
            rw [h12.symm]; dsimp only [c₀]; rw [hcur₂, ← hconj_pow]
            simp only [Subgroup.coe_mul, Subgroup.coe_inv, ← mul_smul, mul_assoc]; rfl)
        with ⟨_, hB⟩ | ⟨hge, _⟩ | ⟨_, hge, _⟩
      · exact Set.disjoint_left.mp hdisj hB (mem_range_self u₂)
      · have := zpow_inj_surfaceGroup hg hec_ne hge; omega
      · have := zpow_inj_surfaceGroup hg hec_ne hge; omega
  have hcross : Disjoint (c₀ '' (Iic 0 ∪ Ici (1 / 2)))
      (dualChordCurve hg j₁ '' (Iic 0 ∪ Ici 1)) := by
    rw [Set.disjoint_left]; rintro _ ⟨t, ht, rfl⟩ ⟨s, -, hts⟩
    let u₁ : Icc (0 : ℝ) 1 :=
      ⟨s - (⌊s⌋ : ℝ), sub_nonneg.mpr (Int.floor_le s),
        by linarith [Int.lt_floor_add_one s]⟩
    have hy_mem :
        diskChord (4 * g) (4 * (j₁.val : ℝ) + 3 / 2) (4 * (j₁.val : ℝ) + 7 / 2) u₁ ∈
        Set.range
          (diskChord (4 * g) (4 * (j₁.val : ℝ) + 3 / 2) (4 * (j₁.val : ℝ) + 7 / 2)) :=
      mem_range_self u₁
    rcases hclass (hts.symm.trans (dualChordCurve_eq_smul hg j₁ s)) with
      ⟨hge, _⟩ | ⟨hge, _, hf, hpt⟩ | ⟨_, _, hq3⟩
    · exact cuff_inv_mul_bridgeElt_zpow_ne_dual_zpow hg j hj j₁ ⌊t + 1 / 2⌋ ⌊s⌋ hge.symm
    · have ⟨hfl0, _⟩ := bridge_zpow_eq_dual_zpow_iff hg j hj j₁
        (by simp [ec, j₀, (handleCuffCoord_bridgeElt hg j hj).1, handleCuffCoord_cuff])
        (by simp [ec, bridgeElt_def, handleDualCoord_cuff]) hge.symm
      rcases ht with hle0 | hge_half
      · have harg : t = (⌊t + 1 / 2⌋ : ℝ) := by
          have : t ≤ 0 := hle0; rw [hfl0, Int.cast_zero, sub_zero] at hf
          rw [hfl0, Int.cast_zero]; linarith
        rw [hpt harg, hq1_eq, hq3_eq] at hy_mem
        exact not_mem_diskChord_of_boundary_ne' (by omega) (by positivity) (by linarith)
          (by positivity) hbound (by positivity) (by linarith) (by linarith) (by linarith)
          (by linarith) hy_mem
      · have : 1 ≤ ⌊t + 1 / 2⌋ := Int.le_floor.mpr (by
          have : (1 / 2 : ℝ) ≤ t := hge_half; norm_num; linarith)
        omega
    · rw [hq3, hq1_eq, hq3_eq] at hy_mem
      exact not_mem_diskChord_of_boundary_ne' (by omega) (by positivity) (by linarith)
        (by positivity) hbound (by positivity) (by linarith) (by linarith) (by linarith)
        (by linarith) hy_mem
  have hc0_ray (isLo : Bool) : RayDisj hg (c₀ '' cond isLo (Iic 0) (Ici (1 / 2)))
      (cond isLo (4 * (j : ℝ) + 1 / 4) (4 * (j : ℝ) + 27 / 4)) := by
    intro a b ha0 haN hb0 hbN hab hxa hxb
    rw [Set.disjoint_left]; rintro _ ⟨t, ht, rfl⟩ h2
    rw [range_diskChordPath] at h2; obtain ⟨y, hy, h12⟩ := h2
    rcases hclass (show c₀ t = ((1 : hyperbolicSurfaceGroup hg) : PSL(2, ℝ)) • diskToH hg y by
        rw [OneMemClass.coe_one, one_smul]; exact h12.symm) with
      ⟨hge, _⟩ | ⟨hge, _, hf, hpt⟩ | ⟨_, hge, hq3⟩
    · exact cuff_inv_mul_bridgeElt_zpow_ne_dual_zpow hg j hj j₁ ⌊t + 1 / 2⌋ 0
        (by simpa using hge.symm)
    · have hfl0 := zpow_inj_surfaceGroup hg hec_ne (a := ⌊t + 1 / 2⌋) (b := 0)
        (by simpa using hge.symm)
      cases isLo <;> simp only [Bool.cond_false, Bool.cond_true] at ht hxa hxb
      · have : 1 ≤ ⌊t + 1 / 2⌋ := Int.le_floor.mpr (by
          have : (1 / 2 : ℝ) ≤ t := ht; norm_num; linarith)
        omega
      · have harg : t = (⌊t + 1 / 2⌋ : ℝ) := by
          have : t ≤ 0 := ht; rw [hfl0, Int.cast_zero, sub_zero] at hf
          rw [hfl0, Int.cast_zero]; linarith
        rw [hpt harg] at hy
        exact not_mem_diskChord_of_boundary_ne' (by omega) ha0 haN hb0 hbN
          (by positivity) (by linarith) hab hxa hxb hy
    · have hfl1 := zpow_inj_surfaceGroup hg hec_ne (a := ⌊t + 1 / 2⌋ - 1) (b := 0)
        (by simpa using hge.symm)
      cases isLo <;> simp only [Bool.cond_false, Bool.cond_true] at ht hxa hxb
      · rw [hq3] at hy
        exact not_mem_diskChord_of_boundary_ne' (by omega) ha0 haN hb0 hbN
          (by positivity) (by linarith) hab hxa hxb hy
      · have : ⌊t + 1 / 2⌋ ≤ 0 := Int.floor_le_iff.mpr (by
          have : t ≤ 0 := ht; norm_num; linarith)
        omega
  exact axesIntersect_of_interleaving_rays hg hec_ne (handleDual_ne_one' hg j₁)
    (not_commute_conj_bridgeElt_handleDual_right hg j hj)
    hc₀_cont (continuous_dualChordCurve hg j₁) hc₀_eq (dualChordCurve_add_one hg j₁)
    (s₀ := 0) (s₁ := 1 / 2) (u₀ := 0) (u₁ := 1)
    (q₀ := 4 * (j : ℝ) + 1 / 4) (q₁ := 4 * (j : ℝ) + 11 / 2)
    (q₂ := 4 * (j : ℝ) + 27 / 4) (q₃ := 4 * (j : ℝ) + 15 / 2)
    (by positivity) (by linarith) (by linarith) (by linarith) hbound
    (by dsimp only [c₀]; rw [zero_add, bridgeCurve_half, ← handleCuff_smul_quarter hg j₀,
          inv_smul_smul])
    (by dsimp only [c₀]; rw [show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num, bridgeCurve_one,
          inv_smul_smul])
    (by rw [dualChordCurve_zero, hq1_eq]) (by rw [dualChordCurve_one, hq3_eq])
    hd₀ (dualChord_iic_disjoint_ici hg j₁) hcross (hc0_ray true) (hc0_ray false)
    (by simpa [hq1_eq] using dualChord_ray_disjoint_chord hg j₁ true)
    (by simpa [hq3_eq] using dualChord_ray_disjoint_chord hg j₁ false)

end BridgeGeometry

end TeichmullerSpace

end Fuchsian

end PaperLib
