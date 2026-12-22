module

public import PaperLib.Topology.SurfaceMappingClass.StandardPantsCurves

/-!
# Injectivity of Standard Block-Span Separating Curves

This module proves infinite order of hyperbolic elements (`zpow_eq_one_iff_of_isHyperbolic`),
chord injectivity (`diskChord_injective`), and global injectivity (`sepSpanCurve_injective`) of
the continuous `blockNeck hg a b hb`-equivariant separating curve `sepSpanCurve` with footprint
`blockFootprint g a b ε`.
-/

public section

noncomputable section

open Metric MulAction Set UpperHalfPlane
open scoped MatrixGroups Pointwise Real

namespace TauCeti.UpperHalfPlane

open Homeomorph.MappingClassGroup (polygonArc polygonArc_val flipUnit flipUnit_val)

/-- Every hyperbolic element `g : PSL(2, ℝ)` has infinite order: `g ^ n = 1 ↔ n = 0`. -/
theorem zpow_eq_one_iff_of_isHyperbolic {g : PSL(2, ℝ)} (hg : IsHyperbolic g) (n : ℤ) :
    g ^ n = 1 ↔ n = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by simp [h]⟩
  have hact := congrArg (fun x : PSL(2, ℝ) ↦ x • geodesicLine (hyperbolicAxis hg) 0) h
  rw [one_smul] at hact
  have hshift : ∀ k : ℤ,
      (g ^ k) • geodesicLine (hyperbolicAxis hg) 0 =
        geodesicLine (hyperbolicAxis hg) ((k : ℝ) * translationLength hg) := by
    intro k
    induction k using Int.induction_on with
    | zero => simp
    | succ m ih =>
      rw [show (m : ℤ) + 1 = 1 + (m : ℤ) by ring, zpow_add, zpow_one, mul_smul, ih,
        smul_geodesicLine_hyperbolicAxis]
      congr 1; push_cast; ring
    | pred m ih =>
      have hinv : g⁻¹ • geodesicLine (hyperbolicAxis hg) (-(m : ℝ) * translationLength hg) =
          geodesicLine (hyperbolicAxis hg)
            (-(m : ℝ) * translationLength hg - translationLength hg) := by
        apply (smul_left_cancel_iff (g := g)).1
        rw [smul_inv_smul, smul_geodesicLine_hyperbolicAxis, sub_add_cancel]
      rw [show -(m : ℤ) - 1 = (-1 : ℤ) + -(m : ℤ) by ring, zpow_add, zpow_neg_one, mul_smul]
      have ih' : (g ^ (-(m : ℤ))) • geodesicLine (hyperbolicAxis hg) 0 =
          geodesicLine (hyperbolicAxis hg) (-(m : ℝ) * translationLength hg) := by
        simpa using ih
      rw [ih', hinv]; congr 1; push_cast; ring
  rw [hshift n] at hact
  have h0 := geodesicLine_injective (hyperbolicAxis hg) hact
  exact Int.cast_eq_zero.1 ((mul_eq_zero.1 h0).resolve_right (translationLength_pos hg).ne')

/-- A chord with distinct endpoints is injective on `Icc 0 1`. -/
theorem diskChord_injective {N : ℕ} {a b : ℝ}
    (hne : diskBoundaryPt N a ≠ diskBoundaryPt N b) :
    Function.Injective (diskChord N a b) := by
  intro u₁ u₂ h
  have hv := congrArg Subtype.val h
  simp only [diskChord_val, Complex.ofReal_sub, Complex.ofReal_one] at hv
  have hdiff : (((u₁ : ℝ) - (u₂ : ℝ) : ℝ) : ℂ) *
      ((diskBoundaryPt N b : ℂ) - (diskBoundaryPt N a : ℂ)) = 0 := by
    simp only [Complex.ofReal_sub]
    linear_combination hv
  have hsub_ne : (diskBoundaryPt N b : ℂ) - (diskBoundaryPt N a : ℂ) ≠ 0 :=
    sub_ne_zero.2 fun heq ↦ hne (Subtype.ext heq.symm)
  have hu := Complex.ofReal_eq_zero.1 ((mul_eq_zero.1 hdiff).resolve_right hsub_ne)
  exact Subtype.ext (sub_eq_zero.1 hu)

private theorem path_trans_lt_one {X : Type*} [TopologicalSpace X] {x y z : X}
    (α : Path x y) (β : Path y z) (u : unitInterval) (hu : (u : ℝ) < 1) :
    ((u : ℝ) < 1 / 2 ∧
      ∃ v : unitInterval, (v : ℝ) = 2 * (u : ℝ) ∧ (v : ℝ) < 1 ∧ (α.trans β) u = α v) ∨
    (1 / 2 ≤ (u : ℝ) ∧
      ∃ v : unitInterval, (v : ℝ) = 2 * (u : ℝ) - 1 ∧ (v : ℝ) < 1 ∧ (α.trans β) u = β v) := by
  by_cases hlt : (u : ℝ) < 1 / 2
  · left
    refine ⟨hlt, ⟨2 * (u : ℝ), by linarith [u.property.1], by linarith⟩, rfl, by linarith, ?_⟩
    rw [Path.trans_apply, dite_eq_left hlt.le]
  · push Not at hlt
    right
    refine ⟨hlt, ⟨2 * (u : ℝ) - 1, by linarith, by linarith⟩, rfl, by linarith, ?_⟩
    rw [Path.trans_apply]
    by_cases heq : (u : ℝ) = 1 / 2
    · rw [dite_eq_left heq.le]
      have h1 : (⟨2 * (u : ℝ), by linarith [u.property.1], by linarith⟩ : unitInterval) = 1 :=
        Subtype.ext (by dsimp; linarith)
      have h0 : (⟨2 * (u : ℝ) - 1, by linarith, by linarith⟩ : unitInterval) = 0 :=
        Subtype.ext (by dsimp; linarith)
      rw [h1, h0, α.target, β.source]
    · rw [dite_eq_right (not_le.2 (lt_of_le_of_ne hlt (Ne.symm heq)))]

private theorem side_pair_identity {g : ℕ} (hg : 2 ≤ g) (j : Fin g) {ε : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1 / 2) :
    ((handleDual hg j : PSL(2, ℝ)) •
        diskToH hg (diskBoundaryPt (4 * g) (4 * (j.val : ℝ) + 1 + ε)) =
      diskToH hg (diskBoundaryPt (4 * g) (4 * (j.val : ℝ) + 4 - ε))) ∧
    ((handleCuff hg j : PSL(2, ℝ))⁻¹ •
        diskToH hg (diskBoundaryPt (4 * g) (4 * (j.val : ℝ) + 2 + ε)) =
      diskToH hg (diskBoundaryPt (4 * g) (4 * (j.val : ℝ) + 1 - ε))) ∧
    ((handleDual hg j : PSL(2, ℝ))⁻¹ •
        diskToH hg (diskBoundaryPt (4 * g) (4 * (j.val : ℝ) + 3 + ε)) =
      diskToH hg (diskBoundaryPt (4 * g) (4 * (j.val : ℝ) + 2 - ε))) ∧
    ((handleCuff hg j : PSL(2, ℝ)) •
        diskToH hg (diskBoundaryPt (4 * g) (4 * (j.val : ℝ) + ε)) =
      diskToH hg (diskBoundaryPt (4 * g) (4 * (j.val : ℝ) + 3 - ε))) := by
  let tε : Icc (0 : ℝ) 1 := ⟨ε, hε0.le, by linarith⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h := surfaceSideGen_smul_diskToH hg ⟨4 * j.val + 1, by omega⟩ tε
    have hp : ((commutatorPair g ⟨4 * j.val + 1, by omega⟩ : Fin (4 * g)) : ℝ) =
        4 * (j.val : ℝ) + 3 := by
      simp only [commutatorPair_def, show (4 * j.val + 1) / 4 = j.val by omega,
        show (4 * j.val + 1) % 4 = 1 by omega]; push_cast; ring
    have heq : (4 * (j.val : ℝ) + 1) + ε = (↑(4 * j.val + 1 : ℕ) : ℝ) + (tε : ℝ) := by
      push_cast; ring
    rw [show (handleDual hg j : PSL(2, ℝ)) =
      (surfaceSideGen hg ⟨4 * j.val + 1, by omega⟩ : PSL(2, ℝ)) by rw [← handleDual_def],
      heq, h, hp]
    congr 2; change 4 * (j.val : ℝ) + 3 + (1 - ε) = _; ring
  · have h := surfaceSideGen_smul_diskToH hg ⟨4 * j.val + 2, by omega⟩ tε
    have hg2 : (surfaceSideGen hg ⟨4 * j.val + 2, by omega⟩ : PSL(2, ℝ)) =
        (handleCuff hg j : PSL(2, ℝ))⁻¹ := by
      have hk : (⟨4 * j.val + 2, by omega⟩ : Fin (4 * g)) =
          commutatorPair g ⟨4 * j.val, by omega⟩ := by
        apply Fin.ext
        simp only [commutatorPair_def, show (4 * j.val) / 4 = j.val by omega,
          show (4 * j.val) % 4 = 0 by omega]
      rw [hk, surfaceSideGen_commutatorPair, ← handleCuff_def, Subgroup.coe_inv]
    have hp : ((commutatorPair g ⟨4 * j.val + 2, by omega⟩ : Fin (4 * g)) : ℝ) =
        4 * (j.val : ℝ) := by
      simp only [commutatorPair_def, show (4 * j.val + 2) / 4 = j.val by omega,
        show (4 * j.val + 2) % 4 = 2 by omega]; push_cast; ring
    have heq : (4 * (j.val : ℝ) + 2) + ε = (↑(4 * j.val + 2 : ℕ) : ℝ) + (tε : ℝ) := by
      push_cast; ring
    rw [← hg2, heq, h, hp]
    congr 2; change 4 * (j.val : ℝ) + (1 - ε) = _; ring
  · have h := surfaceSideGen_smul_diskToH hg ⟨4 * j.val + 3, by omega⟩ tε
    have hg3 : (surfaceSideGen hg ⟨4 * j.val + 3, by omega⟩ : PSL(2, ℝ)) =
        (handleDual hg j : PSL(2, ℝ))⁻¹ := by
      have hk : (⟨4 * j.val + 3, by omega⟩ : Fin (4 * g)) =
          commutatorPair g ⟨4 * j.val + 1, by omega⟩ := by
        apply Fin.ext
        simp only [commutatorPair_def, show (4 * j.val + 1) / 4 = j.val by omega,
          show (4 * j.val + 1) % 4 = 1 by omega]
      rw [hk, surfaceSideGen_commutatorPair, ← handleDual_def, Subgroup.coe_inv]
    have hp : ((commutatorPair g ⟨4 * j.val + 3, by omega⟩ : Fin (4 * g)) : ℝ) =
        4 * (j.val : ℝ) + 1 := by
      simp only [commutatorPair_def, show (4 * j.val + 3) / 4 = j.val by omega,
        show (4 * j.val + 3) % 4 = 3 by omega]; push_cast; ring
    have heq : (4 * (j.val : ℝ) + 3) + ε = (↑(4 * j.val + 3 : ℕ) : ℝ) + (tε : ℝ) := by
      push_cast; ring
    rw [← hg3, heq, h, hp]
    congr 2; change 4 * (j.val : ℝ) + 1 + (1 - ε) = _; ring
  · have h := surfaceSideGen_smul_diskToH hg ⟨4 * j.val, by omega⟩ tε
    have hp : ((commutatorPair g ⟨4 * j.val, by omega⟩ : Fin (4 * g)) : ℝ) =
        4 * (j.val : ℝ) + 2 := by
      simp only [commutatorPair_def, show (4 * j.val) / 4 = j.val by omega,
        show (4 * j.val) % 4 = 0 by omega]; push_cast; ring
    have heq : 4 * (j.val : ℝ) + ε = (↑(4 * j.val : ℕ) : ℝ) + (tε : ℝ) := by push_cast; ring
    rw [show (handleCuff hg j : PSL(2, ℝ)) =
      (surfaceSideGen hg ⟨4 * j.val, by omega⟩ : PSL(2, ℝ)) by rw [← handleCuff_def],
      heq, h, hp]
    congr 2; change 4 * (j.val : ℝ) + 2 + (1 - ε) = _; ring

private def sepHandleCornerPath {g : ℕ} (hg : 2 ≤ g) (j : Fin g) (ε : ℝ)
    (hε0 : 0 < ε) (hε1 : ε < 1 / 2) :
    Path (diskToH hg (diskBoundaryPt (4 * g) (4 * (j.val : ℝ) + 4 - ε)))
      ((handleNeck hg j : PSL(2, ℝ)) •
        diskToH hg (diskBoundaryPt (4 * g) (4 * (j.val : ℝ) + ε))) :=
  let s₀ : PSL(2, ℝ) := (handleCuff hg j : PSL(2, ℝ))
  let s₁ : PSL(2, ℝ) := (handleDual hg j : PSL(2, ℝ))
  let hs := side_pair_identity hg j hε0 hε1
  let p1 := (smulPath s₁
    (diskChordPath hg (4 * (j.val : ℝ) + 1 + ε) (4 * (j.val : ℝ) + 1 - ε))).cast hs.1.symm
    (by rw [mul_smul, hs.2.1])
  let p2 := (smulPath (s₁ * s₀⁻¹)
    (diskChordPath hg (4 * (j.val : ℝ) + 2 + ε) (4 * (j.val : ℝ) + 2 - ε))).cast rfl
    (by rw [mul_smul, hs.2.2.1])
  let p3 := (smulPath (s₁ * s₀⁻¹ * s₁⁻¹)
    (diskChordPath hg (4 * (j.val : ℝ) + 3 + ε) (4 * (j.val : ℝ) + 3 - ε))).cast rfl
    (by
      rw [handleNeck_def, Subgroup.coe_mul, Subgroup.coe_mul, Subgroup.coe_mul,
        Subgroup.coe_inv, Subgroup.coe_inv, mul_smul, hs.2.2.2])
  p1.trans (p2.trans p3)

private def sepBlockCornerPath {g : ℕ} (hg : 2 ≤ g) (a : ℕ) :
    (b : ℕ) → a < b → (hb : b ≤ g) → (ε : ℝ) → 0 < ε → ε < 1 / 2 →
      Path (diskToH hg (diskBoundaryPt (4 * g) (4 * (b : ℝ) - ε)))
        ((blockNeck hg a b hb : PSL(2, ℝ)) •
          diskToH hg (diskBoundaryPt (4 * g) (4 * (a : ℝ) + ε)))
  | 0, hab, _, _, _, _ => absurd hab (Nat.not_lt_zero _)
  | b + 1, hab, hb, ε, hε0, hε1 =>
      if hlt : a < b then
        let pHead := (sepHandleCornerPath hg ⟨b, by omega⟩ ε hε0 hε1).cast
          (by congr 2; push_cast; ring) rfl
        let pBridge := smulPath (handleNeck hg ⟨b, by omega⟩ : PSL(2, ℝ))
          (diskChordPath hg (4 * (b : ℝ) + ε) (4 * (b : ℝ) - ε))
        let pTail := (smulPath (handleNeck hg ⟨b, by omega⟩ : PSL(2, ℝ))
          (sepBlockCornerPath hg a b hlt (by omega) ε hε0 hε1)).cast rfl <| by
            rw [← mul_smul, ← Subgroup.coe_mul, blockNeck_succ hg hab hb]
        pHead.trans (pBridge.trans pTail)
      else
        (sepHandleCornerPath hg ⟨b, by omega⟩ ε hε0 hε1).cast
          (by congr 2; push_cast; ring) <| by
            have hba : b = a := by omega
            subst hba
            have hs := blockNeck_single hg ⟨b, by omega⟩
            dsimp only at hs ⊢; rw [hs]

private def sepSpanPath {g : ℕ} (hg : 2 ≤ g) (a b : ℕ) (hab : a < b) (hb : b ≤ g)
    (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε < 1 / 2) :
    Path (diskToH hg (diskBoundaryPt (4 * g) (4 * (a : ℝ) + ε)))
      ((blockNeck hg a b hb : PSL(2, ℝ)) •
        diskToH hg (diskBoundaryPt (4 * g) (4 * (a : ℝ) + ε))) :=
  (diskChordPath hg (4 * (a : ℝ) + ε) (4 * (b : ℝ) - ε)).trans
    (sepBlockCornerPath hg a b hab hb ε hε0 hε1)

/-- Continuous globally injective `blockNeck hg a b hb`-equivariant separating curve in `ℍ`
whose orbit footprint is `blockFootprint g a b ε`. -/
def sepSpanCurve {g : ℕ} (hg : 2 ≤ g) (a b : ℕ) (hab : a < b) (hb : b ≤ g)
    (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε < 1 / 2) : ℝ → ℍ :=
  extendEquivariantPath (blockNeck hg a b hb : PSL(2, ℝ))
    (sepSpanPath hg a b hab hb ε hε0 hε1)

/-- Continuity of `sepSpanCurve`. -/
theorem continuous_sepSpanCurve {g : ℕ} (hg : 2 ≤ g) (a b : ℕ) (hab : a < b) (hb : b ≤ g)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 2) :
    Continuous (sepSpanCurve hg a b hab hb ε hε0 hε1) :=
  continuous_extendEquivariantPath (sepSpanPath hg a b hab hb ε hε0 hε1).continuous
    ((sepSpanPath hg a b hab hb ε hε0 hε1).target.trans
      (congrArg _ (sepSpanPath hg a b hab hb ε hε0 hε1).source.symm))

/-- Equivariance of `sepSpanCurve` under `blockNeck hg a b hb`. -/
theorem sepSpanCurve_add_one {g : ℕ} (hg : 2 ≤ g) (a b : ℕ) (hab : a < b) (hb : b ≤ g)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 2) (t : ℝ) :
    sepSpanCurve hg a b hab hb ε hε0 hε1 (t + 1) =
      (blockNeck hg a b hb : PSL(2, ℝ)) • sepSpanCurve hg a b hab hb ε hε0 hε1 t :=
  extendEquivariantPath_add_one _ _ t

/-- Value of `sepSpanCurve` at `1 / 6` (one-third along the long chord). -/
theorem sepSpanCurve_sixth {g : ℕ} (hg : 2 ≤ g) (a b : ℕ) (hab : a < b) (hb : b ≤ g)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 2) :
    sepSpanCurve hg a b hab hb ε hε0 hε1 (1 / 6) =
      diskToH hg (diskChord (4 * g) (4 * (a : ℝ) + ε) (4 * (b : ℝ) - ε)
        ⟨1 / 3, by norm_num, by norm_num⟩) := by
  have h1 := extendEquivariantPath_of_mem_Ico (blockNeck hg a b hb : PSL(2, ℝ))
    (sepSpanPath hg a b hab hb ε hε0 hε1) (u := ⟨1 / 6, by norm_num, by norm_num⟩) (by norm_num)
  change extendEquivariantPath (blockNeck hg a b hb : PSL(2, ℝ))
    (sepSpanPath hg a b hab hb ε hε0 hε1) (1 / 6) = _
  rw [h1]; dsimp only [sepSpanPath]
  rw [Path.trans_apply, dite_eq_left (by norm_num : (1 / 6 : ℝ) ≤ 1 / 2), diskChordPath_apply]
  congr 2; apply Subtype.ext; norm_num

/-- Value of `sepSpanCurve` at `1 / 3` (two-thirds along the long chord). -/
theorem sepSpanCurve_third {g : ℕ} (hg : 2 ≤ g) (a b : ℕ) (hab : a < b) (hb : b ≤ g)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 2) :
    sepSpanCurve hg a b hab hb ε hε0 hε1 (1 / 3) =
      diskToH hg (diskChord (4 * g) (4 * (a : ℝ) + ε) (4 * (b : ℝ) - ε)
        ⟨2 / 3, by norm_num, by norm_num⟩) := by
  have h1 := extendEquivariantPath_of_mem_Ico (blockNeck hg a b hb : PSL(2, ℝ))
    (sepSpanPath hg a b hab hb ε hε0 hε1) (u := ⟨1 / 3, by norm_num, by norm_num⟩) (by norm_num)
  change extendEquivariantPath (blockNeck hg a b hb : PSL(2, ℝ))
    (sepSpanPath hg a b hab hb ε hε0 hε1) (1 / 3) = _
  rw [h1]; dsimp only [sepSpanPath]
  rw [Path.trans_apply, dite_eq_left (by norm_num : (1 / 3 : ℝ) ≤ 1 / 2), diskChordPath_apply]
  congr 2; apply Subtype.ext; norm_num

private def handleCornerDecode {g : ℕ} (hg : 2 ≤ g) (j : Fin g) (u : unitInterval)
    (hu : (u : ℝ) < 1) :
    hyperbolicSurfaceGroup hg × {v : ℕ // 4 * j.val < v ∧ v < 4 * (j.val + 1)} ×
      {w : unitInterval // (w : ℝ) < 1} :=
  if h1 : (u : ℝ) < 1 / 2 then
    (handleDual hg j, ⟨4 * j.val + 1, by omega, by omega⟩,
      ⟨⟨2 * (u : ℝ), by linarith [u.property.1], by linarith⟩, by dsimp; linarith⟩)
  else if h2 : (u : ℝ) < 3 / 4 then
    (handleDual hg j * (handleCuff hg j)⁻¹, ⟨4 * j.val + 2, by omega, by omega⟩,
      ⟨⟨4 * (u : ℝ) - 2, by linarith, by linarith⟩, by dsimp; linarith⟩)
  else
    (handleDual hg j * (handleCuff hg j)⁻¹ * (handleDual hg j)⁻¹,
      ⟨4 * j.val + 3, by omega, by omega⟩,
      ⟨⟨4 * (u : ℝ) - 3, by linarith, by linarith⟩, by dsimp; linarith⟩)

private theorem handleCornerDecode_spec {g : ℕ} (hg : 2 ≤ g) (j : Fin g) {ε : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1 / 2) (u : unitInterval) (hu : (u : ℝ) < 1) :
    sepHandleCornerPath hg j ε hε0 hε1 u =
      ((handleCornerDecode hg j u hu).1 : PSL(2, ℝ)) •
        diskToH hg (diskChord (4 * g) (((handleCornerDecode hg j u hu).2.1.val : ℝ) + ε)
          (((handleCornerDecode hg j u hu).2.1.val : ℝ) - ε)
          (handleCornerDecode hg j u hu).2.2.val) := by
  dsimp only [sepHandleCornerPath, handleCornerDecode]
  rcases path_trans_lt_one (X := ℍ) _ _ u hu with ⟨h1, v, hv, -, hval⟩ | ⟨h1, u', hu', hu'1, hval⟩
  · rw [dite_eq_left h1, hval, Path.cast_coe, smulPath_apply, diskChordPath_apply]
    congr 3
    · push_cast; rfl
    · push_cast; rfl
    · exact Subtype.ext hv
  · rw [dite_eq_right (not_lt.2 h1), hval]
    rcases path_trans_lt_one (X := ℍ) _ _ u' hu'1 with ⟨h2, w, hw, -, hval'⟩ | ⟨h2, w, hw, -, hval'⟩
    · have hu2 : (u : ℝ) < 3 / 4 := by linarith
      rw [dite_eq_left hu2, hval', Path.cast_coe, smulPath_apply, diskChordPath_apply,
        Subgroup.coe_mul, Subgroup.coe_inv]
      congr 3
      · push_cast; rfl
      · push_cast; rfl
      · exact Subtype.ext (by dsimp; linarith)
    · have hu2 : ¬ (u : ℝ) < 3 / 4 := by linarith
      rw [dite_eq_right hu2, hval', Path.cast_coe, smulPath_apply, diskChordPath_apply,
        Subgroup.coe_mul, Subgroup.coe_mul, Subgroup.coe_inv, Subgroup.coe_inv]
      congr 3
      · push_cast; rfl
      · push_cast; rfl
      · exact Subtype.ext (by dsimp; linarith)

private theorem handleCornerDecode_unique {g : ℕ} (hg : 2 ≤ g) (j : Fin g)
    (u₁ : unitInterval) (hu₁ : (u₁ : ℝ) < 1) (u₂ : unitInterval) (hu₂ : (u₂ : ℝ) < 1)
    (hv : (handleCornerDecode hg j u₁ hu₁).2.1.val = (handleCornerDecode hg j u₂ hu₂).2.1.val)
    (hw : (handleCornerDecode hg j u₁ hu₁).2.2.val = (handleCornerDecode hg j u₂ hu₂).2.2.val) :
    u₁ = u₂ ∧ (handleCornerDecode hg j u₁ hu₁).1 = (handleCornerDecode hg j u₂ hu₂).1 := by
  dsimp only [handleCornerDecode] at hv hw ⊢
  split_ifs at hv hw ⊢ <;> dsimp only at hv
  · have hwv := congrArg Subtype.val hw; dsimp at hwv; exact ⟨Subtype.ext (by linarith), rfl⟩
  · omega
  · omega
  · omega
  · have hwv := congrArg Subtype.val hw; dsimp at hwv; exact ⟨Subtype.ext (by linarith), rfl⟩
  · omega
  · omega
  · omega
  · have hwv := congrArg Subtype.val hw; dsimp at hwv; exact ⟨Subtype.ext (by linarith), rfl⟩

private def blockCornerDecode {g : ℕ} (hg : 2 ≤ g) (a : ℕ) :
    ∀ (b : ℕ) (_ : a < b) (_ : b ≤ g) (u : unitInterval), (u : ℝ) < 1 →
      hyperbolicSurfaceGroup hg × {v : ℕ // 4 * a < v ∧ v < 4 * b} ×
        {w : unitInterval // (w : ℝ) < 1}
  | 0, hab, _, _, _ => absurd hab (Nat.not_lt_zero _)
  | b + 1, hab, hb, u, hu =>
    if hlt : a < b then
      if h1 : (u : ℝ) < 1 / 2 then
        let d := handleCornerDecode hg ⟨b, by omega⟩
          ⟨2 * (u : ℝ), by linarith [u.property.1], by linarith⟩ (by dsimp; linarith)
        (d.1, ⟨d.2.1.val, by have := d.2.1.property.1; dsimp at this; omega,
          by have := d.2.1.property.2; dsimp at this; omega⟩, d.2.2)
      else if h2 : (u : ℝ) < 3 / 4 then
        (handleNeck hg ⟨b, by omega⟩, ⟨4 * b, by omega, by omega⟩,
          ⟨⟨4 * (u : ℝ) - 2, by linarith, by linarith⟩, by dsimp; linarith⟩)
      else
        let d := blockCornerDecode hg a b hlt (by omega)
          ⟨4 * (u : ℝ) - 3, by linarith, by linarith⟩ (by dsimp; linarith)
        (handleNeck hg ⟨b, by omega⟩ * d.1,
          ⟨d.2.1.val, d.2.1.property.1, by have := d.2.1.property.2; omega⟩,
          d.2.2)
    else
      let d := handleCornerDecode hg ⟨b, by omega⟩ u hu
      (d.1, ⟨d.2.1.val, by have := d.2.1.property.1; dsimp at this; omega,
        by have := d.2.1.property.2; dsimp at this; omega⟩, d.2.2)

private theorem blockCornerDecode_spec {g : ℕ} (hg : 2 ≤ g) (a b : ℕ) (hab : a < b) (hb : b ≤ g)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 2) (u : unitInterval) (hu : (u : ℝ) < 1) :
    sepBlockCornerPath hg a b hab hb ε hε0 hε1 u =
      ((blockCornerDecode hg a b hab hb u hu).1 : PSL(2, ℝ)) •
        diskToH hg (diskChord (4 * g) (((blockCornerDecode hg a b hab hb u hu).2.1.val : ℝ) + ε)
          (((blockCornerDecode hg a b hab hb u hu).2.1.val : ℝ) - ε)
          (blockCornerDecode hg a b hab hb u hu).2.2.val) := by
  induction b generalizing u with
  | zero => exact absurd hab (Nat.not_lt_zero _)
  | succ b ih =>
    dsimp only [sepBlockCornerPath, blockCornerDecode]
    by_cases hlt : a < b
    · rw [dite_eq_left hlt, dite_eq_left hlt]
      rcases path_trans_lt_one (X := ℍ) _ _ u hu with
        ⟨h1, u₁, hu₁, hu₁1, hval⟩ | ⟨h1, u', hu', hu'1, hval⟩
      · rw [dite_eq_left h1, hval, Path.cast_coe]
        have heq : u₁ = ⟨2 * (u : ℝ), by linarith [u.property.1], by linarith⟩ := Subtype.ext hu₁
        rw [heq]; exact handleCornerDecode_spec hg ⟨b, by omega⟩ hε0 hε1 _ _
      · rw [dite_eq_right (not_lt.2 h1), hval]
        rcases path_trans_lt_one (X := ℍ) _ _ u' hu'1 with
          ⟨h2, w, hw, -, hval'⟩ | ⟨h2, u₃, hu₃, hu₃1, hval'⟩
        · have hu2 : (u : ℝ) < 3 / 4 := by linarith
          rw [dite_eq_left hu2, hval', smulPath_apply, diskChordPath_apply]
          congr 3
          · push_cast; rfl
          · push_cast; rfl
          · exact Subtype.ext (by dsimp; linarith)
        · have hu2 : ¬ (u : ℝ) < 3 / 4 := by linarith
          rw [dite_eq_right hu2, hval', Path.cast_coe, smulPath_apply]
          have heq : u₃ = ⟨4 * (u : ℝ) - 3, by linarith, by linarith⟩ :=
            Subtype.ext (by dsimp; linarith)
          rw [heq, ih hlt (by omega) _ _, Subgroup.coe_mul, mul_smul]
    · rw [dite_eq_right hlt, dite_eq_right hlt, Path.cast_coe]
      exact handleCornerDecode_spec hg ⟨b, by omega⟩ hε0 hε1 u hu

private theorem blockCornerDecode_unique {g : ℕ} (hg : 2 ≤ g) (a b : ℕ) (hab : a < b) (hb : b ≤ g)
    (u₁ : unitInterval) (hu₁ : (u₁ : ℝ) < 1) (u₂ : unitInterval) (hu₂ : (u₂ : ℝ) < 1)
    (hv : (blockCornerDecode hg a b hab hb u₁ hu₁).2.1.val =
      (blockCornerDecode hg a b hab hb u₂ hu₂).2.1.val)
    (hw : (blockCornerDecode hg a b hab hb u₁ hu₁).2.2.val =
      (blockCornerDecode hg a b hab hb u₂ hu₂).2.2.val) :
    u₁ = u₂ ∧ (blockCornerDecode hg a b hab hb u₁ hu₁).1 =
      (blockCornerDecode hg a b hab hb u₂ hu₂).1 := by
  induction b generalizing u₁ u₂ with
  | zero => exact absurd hab (Nat.not_lt_zero _)
  | succ b ih =>
    dsimp only [blockCornerDecode] at hv hw ⊢
    by_cases hlt : a < b
    · simp only [hlt, ↓reduceDIte] at hv hw ⊢
      by_cases h11 : (u₁ : ℝ) < 1 / 2 <;> by_cases h21 : (u₂ : ℝ) < 1 / 2
      · simp only [h11, h21, ↓reduceDIte] at hv hw ⊢
        obtain ⟨hu, hγ⟩ := handleCornerDecode_unique hg ⟨b, by omega⟩ _ _ _ _ hv hw
        have huv := congrArg Subtype.val hu; dsimp at huv
        exact ⟨Subtype.ext (by linarith), hγ⟩
      · simp only [h11, h21, ↓reduceDIte] at hv
        have hgt := (handleCornerDecode hg ⟨b, by omega⟩
          ⟨2 * (u₁ : ℝ), by linarith [u₁.property.1], by linarith⟩
              (by dsimp; linarith)).2.1.property.1
        dsimp at hgt
        split_ifs at hv with h22
        · dsimp only at hv; omega
        · have hlt2 := (blockCornerDecode hg a b hlt (by omega)
            ⟨4 * (u₂ : ℝ) - 3, by linarith [not_lt.1 h22], by linarith⟩
            (by dsimp; linarith)).2.1.property.2
          dsimp only at hv; omega
      · simp only [h11, h21, ↓reduceDIte] at hv
        have hgt := (handleCornerDecode hg ⟨b, by omega⟩
          ⟨2 * (u₂ : ℝ), by linarith [u₂.property.1], by linarith⟩
              (by dsimp; linarith)).2.1.property.1
        dsimp at hgt
        split_ifs at hv with h12
        · dsimp only at hv; omega
        · have hlt1 := (blockCornerDecode hg a b hlt (by omega)
            ⟨4 * (u₁ : ℝ) - 3, by linarith [not_lt.1 h12], by linarith⟩
            (by dsimp; linarith)).2.1.property.2
          dsimp only at hv; omega
      · simp only [h11, h21, ↓reduceDIte] at hv hw ⊢
        by_cases h12 : (u₁ : ℝ) < 3 / 4 <;> by_cases h22 : (u₂ : ℝ) < 3 / 4
        · simp only [h12, h22, ↓reduceDIte] at hw ⊢
          have hwv := congrArg Subtype.val hw; dsimp at hwv
          exact ⟨Subtype.ext (by linarith), trivial⟩
        · simp only [h12, h22, ↓reduceDIte] at hv
          have hlt2 := (blockCornerDecode hg a b hlt (by omega)
            ⟨4 * (u₂ : ℝ) - 3, by linarith [not_lt.1 h22], by linarith⟩
            (by dsimp; linarith)).2.1.property.2
          omega
        · simp only [h12, h22, ↓reduceDIte] at hv
          have hlt1 := (blockCornerDecode hg a b hlt (by omega)
            ⟨4 * (u₁ : ℝ) - 3, by linarith [not_lt.1 h12], by linarith⟩
            (by dsimp; linarith)).2.1.property.2
          omega
        · simp only [h12, h22, ↓reduceDIte] at hv hw ⊢
          obtain ⟨hu, hγ⟩ := ih hlt (by omega) _ _ _ _ hv hw
          have huv := congrArg Subtype.val hu; dsimp at huv
          exact ⟨Subtype.ext (by linarith), by rw [hγ]⟩
    · simp only [hlt, ↓reduceDIte] at hv hw ⊢
      exact handleCornerDecode_unique hg ⟨b, by omega⟩ u₁ hu₁ u₂ hu₂ hv hw

private theorem sepSpanCurve_decomp {g : ℕ} (hg : 2 ≤ g) (a b : ℕ) (hab : a < b) (hb : b ≤ g)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 2) (t : ℝ) :
    ∃ (n : ℤ) (s : unitInterval) (hs1 : (s : ℝ) < 1)
      (γ : hyperbolicSurfaceGroup hg) (idx : ℕ) (w : unitInterval) (x : closedBall (0 : ℂ) 1),
      t = (n : ℝ) + (s : ℝ) ∧ (w : ℝ) < 1 ∧ x ∈ blockFootprint g a b ε ∧
      sepSpanCurve hg a b hab hb ε hε0 hε1 t =
        ((blockNeck hg a b hb ^ n * γ : hyperbolicSurfaceGroup hg) : PSL(2, ℝ)) • diskToH hg x ∧
      ((idx = 0 ∧ (s : ℝ) < 1 / 2 ∧ (w : ℝ) = 2 * (s : ℝ) ∧ γ = 1 ∧
          x = diskChord (4 * g) (4 * (a : ℝ) + ε) (4 * (b : ℝ) - ε) w) ∨
       (∃ (hs_ge : 1 / 2 ≤ (s : ℝ)), 4 * a < idx ∧ idx < 4 * b ∧
          let d := blockCornerDecode hg a b hab hb
            ⟨2 * (s : ℝ) - 1, by linarith, by linarith⟩ (by dsimp; linarith)
          idx = d.2.1.val ∧ w = d.2.2.val ∧ γ = d.1 ∧
          x = diskChord (4 * g) ((idx : ℝ) + ε) ((idx : ℝ) - ε) w)) := by
  let n : ℤ := ⌊t⌋
  have hs1_raw : t - (n : ℝ) < 1 := sub_lt_iff_lt_add.2 (by linarith [Int.lt_floor_add_one t])
  let s : unitInterval := ⟨t - (n : ℝ), sub_nonneg.2 (Int.floor_le t), hs1_raw.le⟩
  have hs1 : (s : ℝ) < 1 := hs1_raw
  have hts : t = (n : ℝ) + (s : ℝ) := by dsimp [s]; ring
  have heq_t : sepSpanCurve hg a b hab hb ε hε0 hε1 t =
      ((blockNeck hg a b hb ^ n : hyperbolicSurfaceGroup hg) : PSL(2, ℝ)) •
        sepSpanPath hg a b hab hb ε hε0 hε1 s := by
    dsimp only [sepSpanCurve]
    rw [extendEquivariantPath_eq (blockNeck hg a b hb : PSL(2, ℝ))
      (sepSpanPath hg a b hab hb ε hε0 hε1) (n := n) rfl (u := s) rfl, Subgroup.coe_zpow]
  dsimp only [sepSpanPath] at heq_t
  rcases path_trans_lt_one (X := ℍ) _ _ s hs1 with
    ⟨hs_lt, w, hw, hw1, hval⟩ | ⟨hs_ge, u', hu', hu'1, hval⟩
  · refine ⟨n, s, hs1, 1, 0, w, diskChord (4 * g) (4 * (a : ℝ) + ε) (4 * (b : ℝ) - ε) w,
      hts, hw1, mem_blockFootprint_iff_chord.2 (Or.inl (mem_range_self w)), ?_,
      Or.inl ⟨rfl, hs_lt, hw, rfl, rfl⟩⟩
    rw [heq_t, hval, diskChordPath_apply, mul_one]
  · let u : unitInterval := ⟨2 * (s : ℝ) - 1, by linarith, by linarith⟩
    have hu1 : (u : ℝ) < 1 := by dsimp [u]; linarith
    have hu'eq : u' = u := Subtype.ext hu'
    let d := blockCornerDecode hg a b hab hb u hu1
    refine ⟨n, s, hs1, d.1, d.2.1.val, d.2.2.val,
      diskChord (4 * g) ((d.2.1.val : ℝ) + ε) ((d.2.1.val : ℝ) - ε) d.2.2.val,
      hts, d.2.2.property, ?_, ?_, Or.inr ⟨hs_ge, d.2.1.property.1, d.2.1.property.2, rfl, rfl,
          rfl, rfl⟩⟩
    · rw [mem_blockFootprint_iff_chord]
      right
      exact ⟨d.2.1.val, d.2.1.property.1, d.2.1.property.2, flipUnit d.2.2.val, by rw
          [diskChord_flipUnit]⟩
    · rw [heq_t, hval, hu'eq, blockCornerDecode_spec hg a b hab hb hε0 hε1 u hu1,
        Subgroup.coe_mul, mul_smul]

/-- Orbit-footprint containment for `sepSpanCurve`. -/
theorem sepSpanCurve_orb {g : ℕ} (hg : 2 ≤ g) (a b : ℕ) (hab : a < b) (hb : b ≤ g)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 2) :
    ∀ w ∈ Set.range (sepSpanCurve hg a b hab hb ε hε0 hε1),
      ∃ (δ : hyperbolicSurfaceGroup hg) (x : closedBall (0 : ℂ) 1),
        x ∈ blockFootprint g a b ε ∧ w = (δ : PSL(2, ℝ)) • diskToH hg x := by
  rintro _ ⟨t, rfl⟩
  obtain ⟨n, -, -, γ, -, -, x, -, -, hxF, hpt, -⟩ := sepSpanCurve_decomp hg a b hab hb hε0 hε1 t
  exact ⟨blockNeck hg a b hb ^ n * γ, x, hxF, hpt⟩

/-- **Global injectivity of `sepSpanCurve`**: when `blockNeck hg a b hb ≠ 1`, the curve
`sepSpanCurve hg a b hab hb ε hε0 hε1 : ℝ → ℍ` is globally injective. -/
theorem sepSpanCurve_injective {g : ℕ} (hg : 2 ≤ g) (a b : ℕ) (hab : a < b) (hb : b ≤ g)
    (hne : blockNeck hg a b hb ≠ 1) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 2) :
    Function.Injective (sepSpanCurve hg a b hab hb ε hε0 hε1) := by
  intro t₁ t₂ ht
  have h4a_b : 4 * (a : ℝ) + 4 ≤ 4 * (b : ℝ) := by exact_mod_cast (show 4 * a + 4 ≤ 4 * b by omega)
  have h4bN : 4 * (b : ℝ) ≤ (4 * g : ℕ) := by exact_mod_cast (show 4 * b ≤ 4 * g by omega)
  have hlong_ne : diskBoundaryPt (4 * g) (4 * (a : ℝ) + ε) ≠
      diskBoundaryPt (4 * g) (4 * (b : ℝ) - ε) := fun heq ↦ by
    have := diskBoundaryPt_injective_on (by omega) (by positivity)
      (by linarith) (by linarith) (by linarith) heq
    linarith
  have hcorn_ne : ∀ v : ℕ, 4 * a < v → v < 4 * b →
      diskBoundaryPt (4 * g) ((v : ℝ) + ε) ≠ diskBoundaryPt (4 * g) ((v : ℝ) - ε) :=
    fun v hv1 hv2 heq ↦ by
      have hv_l : (1 : ℝ) ≤ (v : ℝ) := by exact_mod_cast (show 1 ≤ v by omega)
      have hv_r : (v : ℝ) + 1 ≤ (4 * g : ℕ) := by exact_mod_cast (show v + 1 ≤ 4 * g by omega)
      have := diskBoundaryPt_injective_on (by omega) (by positivity)
        (by linarith) (by linarith) (by linarith) heq
      linarith
  obtain ⟨n₁, s₁, hs₁1, γ₁, idx₁, w₁, x₁, ht₁, hw₁1, hx₁F, hpt₁, hc₁⟩ :=
    sepSpanCurve_decomp hg a b hab hb hε0 hε1 t₁
  obtain ⟨n₂, s₂, hs₂1, γ₂, idx₂, w₂, x₂, ht₂, hw₂1, hx₂F, hpt₂, hc₂⟩ :=
    sepSpanCurve_decomp hg a b hab hb hε0 hε1 t₂
  have hbdry_param : ∀ (idx : ℕ) (w : unitInterval) (x : closedBall (0 : ℂ) 1),
      (w : ℝ) < 1 →
      ((idx = 0 ∧ x = diskChord (4 * g) (4 * (a : ℝ) + ε) (4 * (b : ℝ) - ε) w) ∨
       (4 * a < idx ∧ idx < 4 * b ∧ x = diskChord (4 * g) ((idx : ℝ) + ε) ((idx : ℝ) - ε) w)) →
      ∀ (k : Fin (4 * g)) (u : Icc (0 : ℝ) 1), 0 < (u : ℝ) → (u : ℝ) < 1 →
        x = polygonArc (4 * g) k u → (u : ℝ) = ε := by
    intro idx w x hw1 hcase k u hu0 hu1 hx_arc
    have hnorm1 : ‖(x : ℂ)‖ = 1 := by
      have harg : (x : ℂ) = Complex.exp
          ((((2 * π * ((k : ℝ) + (u : ℝ)) / (4 * g : ℕ)) : ℝ) : ℂ) * Complex.I) := by
        rw [hx_arc, polygonArc_val]; congr 1; push_cast; ring
      rw [harg, Complex.norm_exp_ofReal_mul_I]
    have hpt_eq : ∀ (m : ℕ) (p q : ℝ), m < 4 * g → p = (m : ℝ) + ε →
        diskBoundaryPt (4 * g) p ≠ diskBoundaryPt (4 * g) q →
        x = diskChord (4 * g) p q w → (u : ℝ) = ε := by
      intro m p q hm hp hne_pq hx
      have hw0 : (w : ℝ) = 0 := by
        by_contra hw_ne
        have hball : (diskChord (4 * g) p q w : ℂ) ∈ ball (0 : ℂ) 1 :=
          diskChord_mem_ball hne_pq (lt_of_le_of_ne w.property.1 (Ne.symm hw_ne)) hw1
        rw [← hx, mem_ball_zero_iff, hnorm1] at hball
        exact lt_irrefl _ hball
      have hxb : x = diskBoundaryPt (4 * g) ((m : ℝ) + ε) := by
        have hw_z : w = ⟨0, le_rfl, zero_le_one⟩ := Subtype.ext hw0
        rw [hx, hw_z, diskChord_zero, hp]
      have hpb : diskBoundaryPt (4 * g) ((m : ℝ) + ε) =
          diskBoundaryPt (4 * g) ((k : ℝ) + (u : ℝ)) := by
        rw [← hxb, hx_arc]; exact (diskBoundaryPt_eq_polygonArc (4 * g) k u).symm
      have hmn : (m : ℝ) + 1 ≤ (4 * g : ℕ) := by exact_mod_cast hm
      have hkn : (k : ℝ) + 1 ≤ (4 * g : ℕ) := by exact_mod_cast k.isLt
      have hreal := diskBoundaryPt_injective_on (by omega)
        (by positivity) (by linarith) (by positivity) (by linarith) hpb
      have hmk : m = k.val := by
        by_contra hne_mk
        rcases lt_or_gt_of_ne hne_mk with hlt | hgt
        · have hm1 : (m : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast hlt
          linarith
        · have hk1 : (k : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast hgt
          linarith
      subst hmk; linarith
    rcases hcase with ⟨-, hx⟩ | ⟨h1, h2, hx⟩
    · exact hpt_eq (4 * a) (4 * (a : ℝ) + ε) (4 * (b : ℝ) - ε) (by omega)
        (by push_cast; rfl) hlong_ne hx
    · exact hpt_eq idx ((idx : ℝ) + ε) ((idx : ℝ) - ε) (by omega) rfl (hcorn_ne idx h1 h2) hx
  have hsmul : ((blockNeck hg a b hb ^ n₁ * γ₁ : hyperbolicSurfaceGroup hg) : PSL(2, ℝ)) •
      diskToH hg x₁ =
      ((blockNeck hg a b hb ^ n₂ * γ₂ : hyperbolicSurfaceGroup hg) : PSL(2, ℝ)) •
        diskToH hg x₂ := by
    rw [← hpt₁, ← hpt₂, ht]
  have h4a0 : (0 : ℝ) ≤ 4 * (a : ℝ) := by positivity
  rcases eq_or_eq_sideGen_of_smul_eq hg
      (blockFootprint_nonVertex hg hab hb hε0 hε1 x₁ hx₁F) hsmul with
    ⟨hx_eq, hγ_eq⟩ | ⟨k, u, hu0, hu1, hx₁_arc, hx₂_pair, -⟩
  · have hidx_w : s₁ = s₂ ∧ γ₁ = γ₂ := by
      rcases hc₁ with
        ⟨rfl, hs₁lt, hw₁eq, rfl, hx₁d⟩ | ⟨hs₁ge, h1a, h1b, hi₁, hw₁e, hγ₁e, hx₁d⟩ <;>
        rcases hc₂ with
          ⟨rfl, hs₂lt, hw₂eq, rfl, hx₂d⟩ | ⟨hs₂ge, h2a, h2b, hi₂, hw₂e, hγ₂e, hx₂d⟩
      · have hw_eq : w₁ = w₂ :=
          diskChord_injective hlong_ne (hx₁d.symm.trans (hx_eq.symm.trans hx₂d))
        have hwv := congrArg Subtype.val hw_eq
        exact ⟨Subtype.ext (by linarith), rfl⟩
      · exfalso
        have h1 : 4 * (a : ℝ) + 1 ≤ (idx₂ : ℝ) := by exact_mod_cast h2a
        have h2 : (idx₂ : ℝ) + 1 ≤ 4 * (b : ℝ) := by exact_mod_cast h2b
        have hdisj := disjoint_diskChord_of_nonInterleaving (N := 4 * g)
          (a₁ := 4 * (a : ℝ) + ε) (b₁ := 4 * (b : ℝ) - ε)
          (a₂ := (idx₂ : ℝ) - ε) (b₂ := (idx₂ : ℝ) + ε)
          (by omega) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
          (by linarith) (Or.inr (Or.inr (Or.inl ⟨by linarith, by linarith⟩)))
        refine Set.disjoint_left.1 hdisj ⟨w₁, hx₁d.symm⟩ ⟨flipUnit w₂, ?_⟩
        rw [diskChord_flipUnit, ← hx₂d, hx_eq]
      · exfalso
        have h1 : 4 * (a : ℝ) + 1 ≤ (idx₁ : ℝ) := by exact_mod_cast h1a
        have h2 : (idx₁ : ℝ) + 1 ≤ 4 * (b : ℝ) := by exact_mod_cast h1b
        have hdisj := disjoint_diskChord_of_nonInterleaving (N := 4 * g)
          (a₁ := 4 * (a : ℝ) + ε) (b₁ := 4 * (b : ℝ) - ε)
          (a₂ := (idx₁ : ℝ) - ε) (b₂ := (idx₁ : ℝ) + ε)
          (by omega) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
          (by linarith) (Or.inr (Or.inr (Or.inl ⟨by linarith, by linarith⟩)))
        refine Set.disjoint_left.1 hdisj ⟨w₂, hx₂d.symm⟩ ⟨flipUnit w₁, ?_⟩
        rw [diskChord_flipUnit, ← hx₁d, ← hx_eq]
      · have hidx_eq : idx₁ = idx₂ := by
          by_contra hne_idx
          have h1_l : (1 : ℝ) ≤ (idx₁ : ℝ) := by exact_mod_cast (show 1 ≤ idx₁ by omega)
          have h1_r : (idx₁ : ℝ) + 1 ≤ (4 * g : ℕ) := by
            exact_mod_cast (show idx₁ + 1 ≤ 4 * g by omega)
          have h2_l : (1 : ℝ) ≤ (idx₂ : ℝ) := by exact_mod_cast (show 1 ≤ idx₂ by omega)
          have h2_r : (idx₂ : ℝ) + 1 ≤ (4 * g : ℕ) := by
            exact_mod_cast (show idx₂ + 1 ≤ 4 * g by omega)
          have hdisj : Disjoint (Set.range (diskChord (4 * g) ((idx₁ : ℝ) - ε) ((idx₁ : ℝ) + ε)))
              (Set.range (diskChord (4 * g) ((idx₂ : ℝ) - ε) ((idx₂ : ℝ) + ε))) := by
            rcases lt_or_gt_of_ne hne_idx with hlt | hgt
            · have hlt' : (idx₁ : ℝ) + 1 ≤ (idx₂ : ℝ) := by exact_mod_cast hlt
              exact disjoint_diskChord_of_nonInterleaving (by omega) (by linarith) (by linarith)
                (by linarith) (by linarith) (by linarith) (by linarith) (Or.inl (by linarith))
            · have hgt' : (idx₂ : ℝ) + 1 ≤ (idx₁ : ℝ) := by exact_mod_cast hgt
              exact disjoint_diskChord_of_nonInterleaving (by omega) (by linarith) (by linarith)
                (by linarith) (by linarith) (by linarith) (by linarith)
                (Or.inr (Or.inl (by linarith)))
          refine (Set.disjoint_left.1 hdisj) (a := x₁) ⟨flipUnit w₁, ?_⟩ ⟨flipUnit w₂, ?_⟩
          · rw [diskChord_flipUnit, ← hx₁d]
          · rw [diskChord_flipUnit, ← hx₂d, hx_eq]
        have hw_eq : w₁ = w₂ := diskChord_injective (hcorn_ne idx₁ h1a h1b)
          (hx₁d.symm.trans (hx_eq.symm.trans (hx₂d.trans (by rw [← hidx_eq]))))
        obtain ⟨hu_eq, hγd⟩ := blockCornerDecode_unique hg a b hab hb
          ⟨2 * (s₁ : ℝ) - 1, by linarith, by linarith⟩ (by dsimp; linarith)
          ⟨2 * (s₂ : ℝ) - 1, by linarith, by linarith⟩ (by dsimp; linarith)
          (hi₁.symm.trans (hidx_eq.trans hi₂)) (hw₁e.symm.trans (hw_eq.trans hw₂e))
        have huv := congrArg Subtype.val hu_eq; dsimp at huv
        exact ⟨Subtype.ext (by linarith), hγ₁e.trans (hγd.trans hγ₂e.symm)⟩
    rcases hidx_w with ⟨hs_eq, hγs⟩
    rw [hγs] at hγ_eq
    have hpow : (blockNeck hg a b hb : PSL(2, ℝ)) ^ (n₁ - n₂) = 1 := by
      have h1 : blockNeck hg a b hb ^ n₁ = blockNeck hg a b hb ^ n₂ := mul_right_cancel hγ_eq
      have h2 : blockNeck hg a b hb ^ (n₁ - n₂) = 1 := by rw [zpow_sub, h1, mul_inv_cancel]
      simpa only [Subgroup.coe_zpow, OneMemClass.coe_one] using congrArg Subtype.val h2
    have hn_eq : n₁ = n₂ := sub_eq_zero.1 <|
      (zpow_eq_one_iff_of_isHyperbolic (isHyperbolic_of_ne_one_hyperbolicSurfaceGroup hg hne)
        (n₁ - n₂)).1 hpow
    rw [ht₁, ht₂, hn_eq, hs_eq]
  · exfalso
    have hu_eq : (u : ℝ) = ε := hbdry_param idx₁ w₁ x₁ hw₁1
      (by rcases hc₁ with ⟨h0, -, -, -, hx⟩ | ⟨-, h1, h2, -, -, -, hx⟩
          · exact Or.inl ⟨h0, hx⟩
          · exact Or.inr ⟨h1, h2, hx⟩) k u hu0 hu1 hx₁_arc
    have hx₂_arc : x₂ = polygonArc (4 * g) (commutatorPair g k) (flipUnit u) := by
      rw [hx₂_pair, hx₁_arc, diskBoundaryPair_polygonArc hg k hu0 hu1]
    have hfu_eq : (flipUnit u : ℝ) = ε := hbdry_param idx₂ w₂ x₂ hw₂1
      (by rcases hc₂ with ⟨h0, -, -, -, hx⟩ | ⟨-, h1, h2, -, -, -, hx⟩
          · exact Or.inl ⟨h0, hx⟩
          · exact Or.inr ⟨h1, h2, hx⟩) (commutatorPair g k) (flipUnit u)
      (by rw [flipUnit_val]; linarith) (by rw [flipUnit_val]; linarith) hx₂_arc
    rw [flipUnit_val] at hfu_eq
    linarith

end TauCeti.UpperHalfPlane
