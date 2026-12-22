module

public import PaperLib.Geometry.Convex.MixedVolume.AleksandrovFenchelBase
public import PaperLib.Geometry.Convex.MixedVolume.MinkowskiPolynomial
public import PaperLib.Geometry.Convex.MixedVolume.Properties
public import Mathlib.LinearAlgebra.BilinearForm.Properties
public import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real
public import Mathlib.MeasureTheory.Measure.Regular

import Mathlib.Analysis.Normed.Operator.Extend
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Topology.ContinuousMap.StoneWeierstrass

/-!
# Mixed Area Measures, Function Mixed Volumes, and Smooth Bilinear Extensions

This module bridges `ConvexBody.mixedVolume` with `Convex.mixedVolume`, defines
`ConvexBody.mixedAreaMeasure` ($S(C, \cdot)$) and `ConvexBody.areaMeasure` ($S_k(K, \cdot)$),
develops `ConvexBody.funMixedVolume`, and constructs `ConvexBody.homogC2Submodule` together with
the symmetric bilinear extension `ConvexBody.mixedC2BilinForm`.

## Main declarations

- `ConvexBody.mixedVolume_eq_convex_mixedVolume`: compatibility bridge to `Convex.mixedVolume`.
- `ConvexBody.consBody`, `ConvexBody.consTail`: leading-slot tuple builders on `Fin n`/`Fin (n-1)`.
- `ConvexBody.homogC2Submodule`, `ConvexBody.homogC2RestrictSphere`,
  `ConvexBody.dense_range_homogC2RestrictSphere`,
  `ConvexBody.exists_isC2Plus_innerSupportFun_eq_add_smul`: positively $1$-homogeneous $C^2$
  functions on $\mathbb{R}^n \setminus \{0\}$ and uniform density on $S^{n-1}$.
- `ConvexBody.mixedAreaMeasure`, `ConvexBody.mixedVolume_eq_inv_mul_integral_mixedAreaMeasure`,
  `ConvexBody.mixedAreaMeasure_unique`, `ConvexBody.mixedAreaMeasure_comp_perm`,
  `ConvexBody.mixedAreaMeasure_vadd`, `ConvexBody.mixedAreaMeasure_map_linearIsometryEquiv`,
  `ConvexBody.mixedAreaMeasure_update_add`, `ConvexBody.mixedAreaMeasure_update_smul`,
  `ConvexBody.mixedAreaMeasure_real_univ`, `ConvexBody.integral_coe_mixedAreaMeasure_eq_zero`,
  `ConvexBody.continuous_integral_mixedAreaMeasure`,
  `ConvexBody.mixedAreaMeasure_eq_withDensity_of_isC2Plus`,
  `ConvexBody.integral_mixedAreaMeasure_eq_integral_of_isC2Plus`: mixed area measure $S(C, \cdot)$.
- `ConvexBody.areaMeasure`, `ConvexBody.mixedQuermassintegral_eq_inv_mul_integral_areaMeasure`,
  `ConvexBody.areaMeasure_real_univ`, `ConvexBody.areaMeasure_real_univ_pos_of_nonempty_interior`:
  $k$-th area measure $S_k(K, \cdot)$.
- `ConvexBody.funMixedVolume`, `ConvexBody.funMixedVolume_innerSupportFun`,
  `ConvexBody.mixedC2BilinForm`, `ConvexBody.mixedC2BilinForm_isSymm`: function mixed volume and
  symmetric bilinear extension (`2 ≤ n`).
- `ConvexBody.unitBallVol_three`, `ConvexBody.areaMeasure_two_unitBall_three_real_univ`,
  `ConvexBody.mixedC2BilinForm_unitBall_three`: concrete witnesses in $\mathbb{R}^3$.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Module Set Topology
open scoped BigOperators CompactlySupported ContDiff ENNReal Gradient Matrix Pointwise
  RealInnerProductSpace

namespace ConvexBody

/-! ### Section 1: Bridge to `Convex.mixedVolume` and tuple helpers -/

section BridgeAndTuples

/-- Compatibility bridge equating `ConvexBody.mixedVolume` with `Convex.mixedVolume`. -/
theorem mixedVolume_eq_convex_mixedVolume {n : ℕ}
    (K : Fin n → ConvexBody (EuclideanSpace ℝ (Fin n))) :
    mixedVolume K = Convex.mixedVolume (fun i ↦ (K i : Set (EuclideanSpace ℝ (Fin n)))) := by
  rw [mixedVolume_def, Convex.mixedVolume_def, one_div]
  exact congrArg _ (Finset.sum_congr rfl fun I _ ↦ by rw [Convex.coe_finset_sum_convexBody])

/-- Tuple constructor placing `K` in slot `0` and `C` in slots `1, ..., n - 1` of `Fin n`. -/
def consBody {n : ℕ} (K : ConvexBody (EuclideanSpace ℝ (Fin n)))
    (C : Fin (n - 1) → ConvexBody (EuclideanSpace ℝ (Fin n))) :
    Fin n → ConvexBody (EuclideanSpace ℝ (Fin n)) :=
  fun r ↦ if hr : r.val = 0 then K else C ⟨r.val - 1, by omega⟩

theorem consBody_def {n : ℕ} (K : ConvexBody (EuclideanSpace ℝ (Fin n)))
    (C : Fin (n - 1) → ConvexBody (EuclideanSpace ℝ (Fin n))) :
    consBody K C = fun r ↦ if hr : r.val = 0 then K else C ⟨r.val - 1, by omega⟩ := (rfl)

@[simp, grind =]
theorem consBody_zero {n : ℕ} (hn : 1 ≤ n) (K : ConvexBody (EuclideanSpace ℝ (Fin n)))
    (C : Fin (n - 1) → ConvexBody (EuclideanSpace ℝ (Fin n))) :
    consBody K C ⟨0, hn⟩ = K := by simp [consBody_def]

@[simp, grind =]
theorem consBody_add_one {n : ℕ} (K : ConvexBody (EuclideanSpace ℝ (Fin n)))
    (C : Fin (n - 1) → ConvexBody (EuclideanSpace ℝ (Fin n))) (i : Fin (n - 1)) :
    consBody K C ⟨i.val + 1, by omega⟩ = C i := by simp [consBody_def]

@[simp, grind =]
theorem consBody_tailIdx {n : ℕ} (hn : 1 ≤ n) (K : ConvexBody (EuclideanSpace ℝ (Fin n)))
    (C : Fin (n - 1) → ConvexBody (EuclideanSpace ℝ (Fin n)))
    (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1)
    (j : Fin (Module.finrank ℝ (ℝ ∙ (u : EuclideanSpace ℝ (Fin n)))ᗮ)) :
    consBody K C (tailIdx hn u j) = C (finCongr (finrank_orth_span_sphere hn u) j) := by
  rw [tailIdx_def, consBody_add_one]

/-- For `1 ≤ n`, `consBody K C` agrees with `Fin.cons K C ∘ finCongr (by omega)`. -/
theorem consBody_eq_finCons_comp {n : ℕ} (hn : 1 ≤ n) (K : ConvexBody (EuclideanSpace ℝ (Fin n)))
    (C : Fin (n - 1) → ConvexBody (EuclideanSpace ℝ (Fin n))) :
    consBody K C = Fin.cons K C ∘ finCongr (show n = n - 1 + 1 by omega) := by
  funext r; rw [Function.comp_apply]; by_cases hr : r.val = 0
  · rw [show finCongr (show n = n - 1 + 1 by omega) r = 0 from Fin.ext hr, Fin.cons_zero]
    simp [consBody_def, hr]
  · let j : Fin (n - 1) := ⟨r.val - 1, by omega⟩
    rw [show finCongr (show n = n - 1 + 1 by omega) r = j.succ from Fin.ext (by dsimp [j]; omega),
      Fin.cons_succ]
    simp [consBody_def, hr, j]

/-- For `n = m + 1`, `consBody K C` coincides directly with `Fin.cons K C`. -/
theorem consBody_eq_finCons {m : ℕ} (K : ConvexBody (EuclideanSpace ℝ (Fin (m + 1))))
    (C : Fin m → ConvexBody (EuclideanSpace ℝ (Fin (m + 1)))) :
    consBody K C = Fin.cons K C := by
  simpa using consBody_eq_finCons_comp (Nat.le_add_left 1 m) K C

/-- Tuple constructor placing `L` in slot `0` and `A` in slots `1, ..., n - 2` of `Fin (n - 1)`. -/
def consTail {n : ℕ} (L : ConvexBody (EuclideanSpace ℝ (Fin n)))
    (A : Fin (n - 2) → ConvexBody (EuclideanSpace ℝ (Fin n))) :
    Fin (n - 1) → ConvexBody (EuclideanSpace ℝ (Fin n)) :=
  fun i ↦ if hi : i.val = 0 then L else A ⟨i.val - 1, by omega⟩

theorem consTail_def {n : ℕ} (L : ConvexBody (EuclideanSpace ℝ (Fin n)))
    (A : Fin (n - 2) → ConvexBody (EuclideanSpace ℝ (Fin n))) :
    consTail L A = fun i ↦ if hi : i.val = 0 then L else A ⟨i.val - 1, by omega⟩ := (rfl)

@[simp, grind =]
theorem consTail_zero {n : ℕ} (hn : 2 ≤ n) (L : ConvexBody (EuclideanSpace ℝ (Fin n)))
    (A : Fin (n - 2) → ConvexBody (EuclideanSpace ℝ (Fin n))) :
    consTail L A ⟨0, by omega⟩ = L := by simp [consTail_def]

@[simp, grind =]
theorem consTail_add_one {n : ℕ} (L : ConvexBody (EuclideanSpace ℝ (Fin n)))
    (A : Fin (n - 2) → ConvexBody (EuclideanSpace ℝ (Fin n))) (j : Fin (n - 2)) :
    consTail L A ⟨j.val + 1, by omega⟩ = A j := by simp [consTail_def]

@[simp, grind =]
theorem consBody_consTail {n : ℕ} (K L : ConvexBody (EuclideanSpace ℝ (Fin n)))
    (A : Fin (n - 2) → ConvexBody (EuclideanSpace ℝ (Fin n))) :
    consBody K (consTail L A) = afTuple K L A := by
  funext r; rcases r with ⟨_ | _ | m, hm⟩ <;> simp [consBody_def, consTail_def, afTuple_def]

private lemma consBody_eq_update_zero {n : ℕ} (hn : 1 ≤ n)
    (A X : ConvexBody (EuclideanSpace ℝ (Fin n)))
    (C : Fin (n - 1) → ConvexBody (EuclideanSpace ℝ (Fin n))) :
    consBody X C = Function.update (consBody A C) ⟨0, hn⟩ X := by
  funext r; rcases r with ⟨_ | m, hm⟩ <;> simp [consBody_def]

private lemma consBody_update_tail {n : ℕ} (K X : ConvexBody (EuclideanSpace ℝ (Fin n)))
    (C : Fin (n - 1) → ConvexBody (EuclideanSpace ℝ (Fin n))) (i : Fin (n - 1)) :
    consBody K (Function.update C i X) =
      Function.update (consBody K C) ⟨i.val + 1, by omega⟩ X := by
  funext r; by_cases hr : r = ⟨i.val + 1, by omega⟩
  · subst hr; simp
  · rw [Function.update_of_ne hr]; rcases r with ⟨_ | m, hm⟩
    · simp
    · have hne : (⟨m, by omega⟩ : Fin (n - 1)) ≠ i := fun h ↦
        hr (Fin.ext (by simp [Fin.ext_iff] at h; simp [h]))
      simp [consBody_def, Function.update_of_ne hne]

end BridgeAndTuples

/-! ### Section 2: Positively 1-homogeneous `C²` functions and uniform density on the sphere -/

section HomogC2Submodule

private lemma sphere_val_ne_zero {E : Type*} [NormedAddCommGroup E] (u : Metric.sphere (0 : E) 1) :
    (u : E) ≠ 0 := fun h0 ↦ by simpa [h0] using norm_eq_of_mem_sphere u

/-- Continuous restriction of a convex body's inner support function to the unit sphere. -/
def innerSupportFunOnSphere {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (K : ConvexBody E) : C(Metric.sphere (0 : E) 1, ℝ) where
  toFun u := K.innerSupportFun u.val
  continuous_toFun := (K.continuous_supportFun_closedBall.comp
    (Continuous.subtype_mk ((InnerProductSpace.toDual ℝ E).continuous.comp continuous_subtypeVal)
      fun u ↦ by simp [norm_eq_of_mem_sphere u])).congr fun u ↦
    (K.innerSupportFun_eq_supportFun_toDual u.val).symm

theorem innerSupportFunOnSphere_def {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (K : ConvexBody E) :
    (innerSupportFunOnSphere K : Metric.sphere (0 : E) 1 → ℝ) = fun u ↦ K.innerSupportFun u.val :=
  (rfl)

@[simp, grind =]
theorem innerSupportFunOnSphere_apply {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (K : ConvexBody E) (u : Metric.sphere (0 : E) 1) :
    (innerSupportFunOnSphere K : Metric.sphere (0 : E) 1 → ℝ) u = K.innerSupportFun u.val := (rfl)

theorem le_iff_forall_innerSupportFun_sphere_le {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {K L : ConvexBody E} :
    K ≤ L ↔ ∀ u : Metric.sphere (0 : E) 1, K.innerSupportFun u.val ≤ L.innerSupportFun u.val := by
  refine ⟨fun hKL u ↦ ?_, fun hle ↦ le_iff_forall_supportFun_le.mpr fun φ ↦ ?_⟩
  · simp_rw [innerSupportFun_eq_supportFun_toDual]; exact le_iff_forall_supportFun_le.mp hKL _
  · set v : E := (InnerProductSpace.toDual ℝ E).symm φ
    rw [show φ = InnerProductSpace.toDual ℝ E v by simp [v],
      ← innerSupportFun_eq_supportFun_toDual, ← innerSupportFun_eq_supportFun_toDual]
    by_cases hv : v = 0
    · simp [hv, innerSupportFun_zero]
    · have hpos : 0 < ‖v‖ := norm_pos_iff.mpr hv
      let u : Metric.sphere (0 : E) 1 := ⟨‖v‖⁻¹ • v, by simp [norm_smul, inv_mul_cancel₀ hpos.ne']⟩
      rw [show v = ‖v‖ • u.val by simp [u, smul_smul, mul_inv_cancel₀ hpos.ne'],
        K.innerSupportFun_smul_of_nonneg u.val hpos.le, L.innerSupportFun_smul_of_nonneg u.val
            hpos.le]
      exact mul_le_mul_of_nonneg_left (hle u) hpos.le

theorem eq_iff_forall_innerSupportFun_sphere_eq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {K L : ConvexBody E} :
    K = L ↔ ∀ u : Metric.sphere (0 : E) 1, K.innerSupportFun u.val = L.innerSupportFun u.val :=
  ⟨fun h _ ↦ h ▸ rfl, fun h ↦ le_antisymm
    (le_iff_forall_innerSupportFun_sphere_le.mpr fun u ↦ (h u).le)
    (le_iff_forall_innerSupportFun_sphere_le.mpr fun u ↦ (h u).ge)⟩

theorem abs_innerSupportFun_sphere_sub_le_dist {n : ℕ}
    (K L : ConvexBody (EuclideanSpace ℝ (Fin n)))
    (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
    |K.innerSupportFun u.val - L.innerSupportFun u.val| ≤ dist K L := by
  let E := EuclideanSpace ℝ (Fin n)
  rw [dist_eq_sSup_closedBall_abs_supportFun_sub, innerSupportFun_eq_supportFun_toDual,
    innerSupportFun_eq_supportFun_toDual]
  have hlip (M : ConvexBody E) : Continuous M.supportFun :=
    (LipschitzWith.of_dist_le_mul (K := ⟨_, M.sSup_norm_image_nonneg⟩) fun g₁ g₂ ↦ by
      rw [Real.dist_eq, dist_eq_norm]; exact M.abs_supportFun_sub_le g₁ g₂).continuous
  exact le_csSup ((isCompact_closedBall (0 : StrongDual ℝ E) 1).image
    ((hlip K).sub (hlip L)).abs).bddAbove ⟨InnerProductSpace.toDual ℝ E u.val,
    by simp [norm_eq_of_mem_sphere u], rfl⟩

/-- Positively `1`-homogeneous functions `EuclideanSpace ℝ (Fin n) → ℝ` that are `C²` on `{0}ᶜ`. -/
def homogC2Submodule (n : ℕ) : Submodule ℝ (EuclideanSpace ℝ (Fin n) → ℝ) where
  carrier := {f | ContDiffOn ℝ 2 f ({0}ᶜ : Set (EuclideanSpace ℝ (Fin n))) ∧
    ∀ (x : EuclideanSpace ℝ (Fin n)) (c : ℝ), 0 ≤ c → f (c • x) = c * f x}
  add_mem' {f g} hf hg := ⟨hf.1.add hg.1, fun x c hc ↦ by simp [hf.2 x c hc, hg.2 x c hc]; ring⟩
  zero_mem' := ⟨contDiffOn_const, fun _ _ _ ↦ by simp⟩
  smul_mem' a {f} hf := ⟨contDiffOn_const.mul hf.1, fun x c hc ↦ by simp [hf.2 x c hc]; ring⟩

theorem mem_homogC2Submodule_iff {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ} :
    f ∈ homogC2Submodule n ↔
      ContDiffOn ℝ 2 f ({0}ᶜ : Set (EuclideanSpace ℝ (Fin n))) ∧
        ∀ (x : EuclideanSpace ℝ (Fin n)) (c : ℝ), 0 ≤ c → f (c • x) = c * f x := Iff.rfl

theorem apply_zero_of_mem_homogC2Submodule {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : f ∈ homogC2Submodule n) : f 0 = 0 := by simpa using hf.2 0 0 le_rfl

theorem IsC2Plus.innerSupportFun_mem_homogC2Submodule {n : ℕ}
    {K : ConvexBody (EuclideanSpace ℝ (Fin n))} (hK : K.IsC2Plus) :
    K.innerSupportFun ∈ homogC2Submodule n :=
  ⟨(isC2Plus_iff.mp hK).1, fun x _ hc ↦ K.innerSupportFun_smul_of_nonneg x hc⟩

theorem unitBall_innerSupportFun_mem_homogC2Submodule (n : ℕ) :
    (closedUnitBall (EuclideanSpace ℝ (Fin n))).innerSupportFun ∈ homogC2Submodule n :=
  (isC2Plus_closedUnitBall n).innerSupportFun_mem_homogC2Submodule

theorem inner_left_mem_homogC2Submodule {n : ℕ} (v : EuclideanSpace ℝ (Fin n)) :
    (fun x ↦ ⟪v, x⟫) ∈ homogC2Submodule n :=
  ⟨(InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n)) v).contDiff.contDiffOn,
    fun x c _ ↦ real_inner_smul_right v x c⟩

theorem homogC2Submodule_ext_sphere {n : ℕ} {f g : homogC2Submodule n}
    (h : ∀ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1, f.val u.val = g.val u.val) : f =
        g := by
  ext x; by_cases hx : x = 0
  · subst hx; rw [apply_zero_of_mem_homogC2Submodule f.property,
      apply_zero_of_mem_homogC2Submodule g.property]
  · have hpos : 0 < ‖x‖ := norm_pos_iff.mpr hx
    let u : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 :=
      ⟨‖x‖⁻¹ • x, by simp [norm_smul, inv_mul_cancel₀ hpos.ne']⟩
    rw [show x = ‖x‖ • u.val by simp [u, smul_smul, mul_inv_cancel₀ hpos.ne'],
      f.property.2 u.val ‖x‖ hpos.le, g.property.2 u.val ‖x‖ hpos.le, h u]

theorem nontrivial_homogC2Submodule {n : ℕ} (hn : 1 ≤ n) : Nontrivial (homogC2Submodule n) := by
  refine ⟨⟨(closedUnitBall (EuclideanSpace ℝ (Fin n))).innerSupportFun,
    unitBall_innerSupportFun_mem_homogC2Submodule n⟩, 0, ?_⟩
  intro h; have hv := congrFun (congrArg Subtype.val h) (EuclideanSpace.single ⟨0, hn⟩ 1)
  simp at hv

theorem exists_isC2Plus_innerSupportFun_eq_add_smul {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : f ∈ homogC2Submodule n) :
    ∃ δ > 0, ∀ t : ℝ, |t| < δ →
      ∃ K : ConvexBody (EuclideanSpace ℝ (Fin n)),
        K.IsC2Plus ∧ K.innerSupportFun = (closedUnitBall _).innerSupportFun + t • f :=
  let ⟨δ, hδ, hpert⟩ := exists_pos_isC2Plus_norm_add_smul hf.1 hf.2
  ⟨δ, hδ, fun t ht ↦ let ⟨K, hK, hK_eq⟩ := hpert t ht
    ⟨K, hK, by ext x; simp [hK_eq, innerSupportFun_closedUnitBall]⟩⟩

theorem exists_isC2Plus_sub_of_mem_homogC2Submodule {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : f ∈ homogC2Submodule n) :
    ∃ K L : ConvexBody (EuclideanSpace ℝ (Fin n)),
      K.IsC2Plus ∧ L.IsC2Plus ∧ f = K.innerSupportFun - L.innerSupportFun :=
  let ⟨K, L, hK, hL, hKL⟩ := exists_isC2Plus_sub_eq hf.1 hf.2; ⟨K, L, hK, hL, funext hKL⟩

/-- Linear restriction map from `homogC2Submodule n` to `C(S^{n-1}, ℝ)`. -/
def homogC2RestrictSphere (n : ℕ) :
    homogC2Submodule n →ₗ[ℝ] C(Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1, ℝ) where
  toFun f := { toFun := fun u ↦ f.val u.val, continuous_toFun :=
    f.property.1.continuousOn.comp_continuous continuous_subtypeVal sphere_val_ne_zero }
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp, grind =]
theorem homogC2RestrictSphere_apply {n : ℕ} (f : homogC2Submodule n)
    (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
    homogC2RestrictSphere n f u = f.val u.val := (rfl)

theorem homogC2RestrictSphere_injective (n : ℕ) :
    Function.Injective (homogC2RestrictSphere n) := fun _ _ h ↦
  homogC2Submodule_ext_sphere fun u ↦ congrArg (fun φ : C(_, ℝ) ↦ φ u) h

private def sphereSupportDiffSubmodule (n : ℕ) :
    Submodule ℝ C(Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1, ℝ) where
  carrier := {φ | ∃ K L : ConvexBody (EuclideanSpace ℝ (Fin n)),
    φ = innerSupportFunOnSphere K - innerSupportFunOnSphere L}
  add_mem' := by
    rintro _ _ ⟨K₁, L₁, rfl⟩ ⟨K₂, L₂, rfl⟩
    exact ⟨K₁ + K₂, L₁ + L₂, by ext u; simp [innerSupportFun_add]; ring⟩
  zero_mem' := ⟨0, 0, by ext u; simp⟩
  smul_mem' := by
    rintro c _ ⟨K, L, rfl⟩; rcases le_total 0 c with hc | hc
    · exact ⟨c • K, c • L, by ext u; simp [innerSupportFun_smul hc]; ring⟩
    · have hmc : 0 ≤ -c := neg_nonneg.mpr hc
      exact ⟨(-c) • L, (-c) • K, by ext u; simp [innerSupportFun_smul hmc]; ring⟩

private lemma sup_mem_sphereSupportDiffSubmodule {n : ℕ}
    {φ ψ : C(Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1, ℝ)}
    (hφ : φ ∈ sphereSupportDiffSubmodule n) (hψ : ψ ∈ sphereSupportDiffSubmodule n) :
    φ ⊔ ψ ∈ sphereSupportDiffSubmodule n := by
  rcases hφ with ⟨K₁, L₁, rfl⟩; rcases hψ with ⟨K₂, L₂, rfl⟩
  let A := K₁ + L₂; let B := K₂ + L₁
  let h := fun x : EuclideanSpace ℝ (Fin n) ↦ max (A.innerSupportFun x) (B.innerSupportFun x)
  refine ⟨ofInnerSupportFun h (fun x c hc ↦ by
      simp only [h, A.innerSupportFun_smul_of_nonneg x hc, B.innerSupportFun_smul_of_nonneg x hc,
        mul_max_of_nonneg _ _ hc]) (fun x y ↦ max_le
      ((A.innerSupportFun_add_le x y).trans (add_le_add (le_max_left _ _) (le_max_left _ _)))
      ((B.innerSupportFun_add_le x y).trans (add_le_add (le_max_right _ _) (le_max_right _ _)))),
    L₁ + L₂, ?_⟩
  ext u; simp only [ContinuousMap.sup_apply, FunLike.coe_sub, Pi.sub_apply,
    innerSupportFunOnSphere_apply, innerSupportFun_ofInnerSupportFun, h, A, B, innerSupportFun_add]
  have hmax : max (K₁.innerSupportFun u.val + L₂.innerSupportFun u.val)
        (K₂.innerSupportFun u.val + L₁.innerSupportFun u.val) =
      max (K₁.innerSupportFun u.val - L₁.innerSupportFun u.val)
        (K₂.innerSupportFun u.val - L₂.innerSupportFun u.val) +
      (L₁.innerSupportFun u.val + L₂.innerSupportFun u.val) := by rw [sup_add]; congr 1 <;> ring
  linarith

private lemma one_eq_sphereSupportDiff (n : ℕ) :
    (1 : C(Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1, ℝ)) =
      innerSupportFunOnSphere (closedUnitBall _) - innerSupportFunOnSphere 0 := by
  ext u; change 1 = (closedUnitBall (EuclideanSpace ℝ (Fin n))).innerSupportFun u.val -
    (0 : ConvexBody (EuclideanSpace ℝ (Fin n))).innerSupportFun u.val
  rw [innerSupportFun_closedUnitBall, norm_eq_of_mem_sphere u,
    innerSupportFun_eq_supportFun_toDual, supportFun_zero, sub_zero]

private lemma one_mem_sphereSupportDiffSubmodule (n : ℕ) :
    (1 : C(Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1, ℝ)) ∈
      sphereSupportDiffSubmodule n := ⟨closedUnitBall _, 0, one_eq_sphereSupportDiff n⟩

/-- Uniform density of `homogC2RestrictSphere n` in `C(S^{n-1}, ℝ)`. -/
theorem dense_range_homogC2RestrictSphere (n : ℕ) :
    Dense (Set.range (homogC2RestrictSphere n)) := by
  let E := EuclideanSpace ℝ (Fin n); let S := Metric.sphere (0 : E) 1
  have : CompactSpace S := isCompact_iff_compactSpace.mp (isCompact_sphere 0 1)
  let D : Set C(S, ℝ) := sphereSupportDiffSubmodule n
  have hinf_D : ∀ φ ∈ D, ∀ ψ ∈ D, φ ⊓ ψ ∈ D := fun φ hφ ψ hψ ↦ by
    have h := (sphereSupportDiffSubmodule n).neg_mem (sup_mem_sphereSupportDiffSubmodule
      ((sphereSupportDiffSubmodule n).neg_mem hφ) ((sphereSupportDiffSubmodule n).neg_mem hψ))
    rwa [show -((-φ) ⊔ (-ψ)) = φ ⊓ ψ from by
      ext u; simp only [neg_apply, ContinuousMap.sup_apply, ContinuousMap.inf_apply]
      rcases le_total (φ u) (ψ u) with hle | hle <;> simp [hle]] at h
  have hD_dense : closure D = ⊤ := by
    refine ContinuousMap.sublattice_closure_eq_top D ⟨1, one_mem_sphereSupportDiffSubmodule n⟩
      hinf_D (fun _ h₁ _ h₂ ↦ sup_mem_sphereSupportDiffSubmodule h₁ h₂) fun v x y ↦ ?_
    by_cases hxy : x = y
    · subst hxy; exact ⟨v x • 1, (sphereSupportDiffSubmodule n).smul_mem (v x)
        (one_mem_sphereSupportDiffSubmodule n), by simp, by simp⟩
    · have hne : ⟪x.val - y.val, x.val⟫ ≠ ⟪x.val - y.val, y.val⟫ :=
        fun heq ↦ hxy (Subtype.ext (sub_eq_zero.mp
        ((@inner_self_eq_zero ℝ E _ _ _ (x.val -
            y.val)).mp (by rw [inner_sub_right, heq, sub_self]))))
      let w : E := x.val - y.val; let c : ℝ := (v x - v y) / (⟪w, x.val⟫ - ⟪w, y.val⟫)
      let d : ℝ := v y - c * ⟪w, y.val⟫
      let F : homogC2Submodule n := ⟨fun z ↦ c * ⟪w, z⟫ + d * ‖z‖,
        (homogC2Submodule n).add_mem
          ((homogC2Submodule n).smul_mem c (inner_left_mem_homogC2Submodule w))
          ((homogC2Submodule n).smul_mem d (by
            simpa [funext innerSupportFun_closedUnitBall] using
              unitBall_innerSupportFun_mem_homogC2Submodule n))⟩
      obtain ⟨K, L, _, _, hKL⟩ := exists_isC2Plus_sub_of_mem_homogC2Submodule F.property
      have hKL_pt (z : E) : K.innerSupportFun z - L.innerSupportFun z = c * ⟪w, z⟫ + d * ‖z‖ :=
        (congrFun hKL z).symm
      refine ⟨innerSupportFunOnSphere K - innerSupportFunOnSphere L, ⟨K, L, rfl⟩, ?_, ?_⟩
      · change K.innerSupportFun x.val - L.innerSupportFun x.val = v x
        rw [hKL_pt x.val, norm_eq_of_mem_sphere x, mul_one]; dsimp only [c, d]
        linarith [div_mul_cancel₀ (v x - v y) (sub_ne_zero.mpr hne)]
      · change K.innerSupportFun y.val - L.innerSupportFun y.val = v y
        rw [hKL_pt y.val, norm_eq_of_mem_sphere y, mul_one]; dsimp only [d]; ring
  rw [Metric.dense_iff]; intro f ε hε
  obtain ⟨φ, ⟨K, L, rfl⟩, hφ_dist⟩ :=
    Metric.mem_closure_iff.mp (by rw [hD_dense]; trivial : f ∈ closure D) (ε / 2) (half_pos hε)
  obtain ⟨K', hK'_c2, hK'_dist⟩ := exists_isC2Plus_dist_lt K (ε := ε / 4) (by positivity)
  obtain ⟨L', hL'_c2, hL'_dist⟩ := exists_isC2Plus_dist_lt L (ε := ε / 4) (by positivity)
  let g_sub : homogC2Submodule n := ⟨K'.innerSupportFun - L'.innerSupportFun,
    (homogC2Submodule n).sub_mem hK'_c2.innerSupportFun_mem_homogC2Submodule
      hL'_c2.innerSupportFun_mem_homogC2Submodule⟩
  refine ⟨homogC2RestrictSphere n g_sub, Metric.mem_ball.mpr ?_, ⟨g_sub, rfl⟩⟩
  refine (dist_triangle _ (innerSupportFunOnSphere K - innerSupportFunOnSphere L) f).trans_lt ?_
  rw [← add_halves ε]
  refine add_lt_add ((ContinuousMap.dist_lt_iff (half_pos hε)).mpr fun u ↦ ?_) (by rwa [dist_comm])
  rw [Real.dist_eq]
  have hb (X Y : ConvexBody E) (hXY : dist X Y < ε / 4) :
      |X.innerSupportFun u.val - Y.innerSupportFun u.val| < ε / 4 :=
    (abs_innerSupportFun_sphere_sub_le_dist X Y u).trans_lt hXY
  change |(K'.innerSupportFun u.val - L'.innerSupportFun u.val) -
    (K.innerSupportFun u.val - L.innerSupportFun u.val)| < ε / 2
  calc |(K'.innerSupportFun u.val - L'.innerSupportFun u.val) -
          (K.innerSupportFun u.val - L.innerSupportFun u.val)|
      = |(K'.innerSupportFun u.val - K.innerSupportFun u.val) -
          (L'.innerSupportFun u.val - L.innerSupportFun u.val)| := by ring_nf
    _ ≤ |K'.innerSupportFun u.val - K.innerSupportFun u.val| +
          |L'.innerSupportFun u.val - L.innerSupportFun u.val| := abs_sub _ _
    _ < ε / 4 + ε / 4 := add_lt_add (hb K' K hK'_dist) (hb L' L hL'_dist)
    _ = ε / 2 := by ring

private lemma dense_sphereSupportDiffSubmodule (n : ℕ) :
    Dense (sphereSupportDiffSubmodule n :
      Set C(Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1, ℝ)) := by
  refine (dense_range_homogC2RestrictSphere n).mono ?_; rintro _ ⟨f, rfl⟩
  obtain ⟨K, L, _, _, hKL⟩ := exists_isC2Plus_sub_of_mem_homogC2Submodule f.property
  exact ⟨K, L, by ext u; exact congrFun hKL u.val⟩

end HomogC2Submodule

/-! ### Section 3: Mixed area measure `mixedAreaMeasure` and $k$-th area measure `areaMeasure` -/

section MixedAreaMeasure

private lemma continuous_integrable_sphere {n : ℕ}
    (μ : Measure (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1)) [IsFiniteMeasure μ]
    {f : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ} (hf : Continuous f) :
    Integrable f μ :=
  let _ : CompactSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :=
    isCompact_iff_compactSpace.mp (isCompact_sphere 0 1)
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

private lemma innerSupportFun_integrable_sphere {n : ℕ}
    (μ : Measure (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1)) [IsFiniteMeasure μ]
    (K : ConvexBody (EuclideanSpace ℝ (Fin n))) :
    Integrable (fun u : Metric.sphere (0 : EuclideanSpace ℝ
        (Fin n)) 1 ↦ K.innerSupportFun u.val) μ :=
  continuous_integrable_sphere μ (innerSupportFunOnSphere K).continuous

private lemma dist_integral_continuousMap_sphere_le {n : ℕ}
    (ρ : Measure (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1)) [IsFiniteMeasure ρ]
    (f g : C(Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1, ℝ)) :
    dist (∫ u, f u ∂ρ) (∫ u, g u ∂ρ) ≤ dist f g * ρ.real Set.univ := by
  rw [Real.dist_eq, ← Real.norm_eq_abs, ← integral_sub
    (continuous_integrable_sphere ρ f.continuous) (continuous_integrable_sphere ρ g.continuous)]
  exact (norm_integral_le_of_norm_le_const (Eventually.of_forall fun u ↦ by
    rw [Real.norm_eq_abs, ← Real.dist_eq]; exact ContinuousMap.dist_apply_le_dist u)).trans
    (by rw [mul_comm])

private lemma mixedVolume_consBody_add {n : ℕ} (hn : 1 ≤ n)
    (A B : ConvexBody (EuclideanSpace ℝ (Fin n)))
    (C : Fin (n - 1) → ConvexBody (EuclideanSpace ℝ (Fin n))) :
    mixedVolume (consBody (A + B) C) =
      mixedVolume (consBody A C) + mixedVolume (consBody B C) := by
  rw [consBody_eq_update_zero hn A (A + B) C, mixedVolume_update_add,
    ← consBody_eq_update_zero hn A A C, ← consBody_eq_update_zero hn A B C]

private lemma mixedVolume_consBody_smul {n : ℕ} (hn : 1 ≤ n) {c : ℝ} (hc : 0 ≤ c)
    (A : ConvexBody (EuclideanSpace ℝ (Fin n)))
    (C : Fin (n - 1) → ConvexBody (EuclideanSpace ℝ (Fin n))) :
    mixedVolume (consBody (c • A) C) = c * mixedVolume (consBody A C) := by
  rw [consBody_eq_update_zero hn A (c • A) C, mixedVolume_update_smul _ _ hc,
    ← consBody_eq_update_zero hn A A C]

private lemma mixedVolume_consBody_zero {n : ℕ} (hn : 1 ≤ n)
    (C : Fin (n - 1) → ConvexBody (EuclideanSpace ℝ (Fin n))) :
    mixedVolume (consBody 0 C) = 0 := by
  rw [consBody_eq_update_zero hn 0 0 C]; exact mixedVolume_update_zero _ ⟨0, hn⟩

private lemma mixedVolume_consBody_mono {n : ℕ}
    {A B : ConvexBody (EuclideanSpace ℝ (Fin n))} (hAB : A ≤ B)
    (C : Fin (n - 1) → ConvexBody (EuclideanSpace ℝ (Fin n))) :
    mixedVolume (consBody A C) ≤ mixedVolume (consBody B C) :=
  mixedVolume_mono fun r ↦ by rcases r with ⟨_ | m, hm⟩ <;> simp [consBody_def, hAB]

private lemma mixedVolume_consBody_sub_eq_of_sphere_sub_eq {n : ℕ} (hn : 1 ≤ n)
    (C : Fin (n - 1) → ConvexBody (EuclideanSpace ℝ (Fin n)))
    {A₁ B₁ A₂ B₂ : ConvexBody (EuclideanSpace ℝ (Fin n))}
    (h : ∀ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
      A₁.innerSupportFun u.val - B₁.innerSupportFun u.val =
        A₂.innerSupportFun u.val - B₂.innerSupportFun u.val) :
    mixedVolume (consBody A₁ C) - mixedVolume (consBody B₁ C) =
      mixedVolume (consBody A₂ C) - mixedVolume (consBody B₂ C) := by
  have hbody : A₁ + B₂ = A₂ + B₁ := eq_iff_forall_innerSupportFun_sphere_eq.mpr fun u ↦ by
    rw [innerSupportFun_add, innerSupportFun_add]; linarith [h u]
  have hmv := congrArg (fun M ↦ mixedVolume (consBody M C)) hbody
  rw [mixedVolume_consBody_add hn, mixedVolume_consBody_add hn] at hmv; linarith

private def mixedAreaSubmoduleLinearMap {n : ℕ} (hn : 1 ≤ n)
    (C : Fin (n - 1) → ConvexBody (EuclideanSpace ℝ (Fin n))) :
    sphereSupportDiffSubmodule n →ₗ[ℝ] ℝ := by
  let E := EuclideanSpace ℝ (Fin n); let S := Metric.sphere (0 : E) 1
  let toFun : sphereSupportDiffSubmodule n → ℝ := fun f ↦
    (n : ℝ) * (mixedVolume (consBody f.property.choose C) -
      mixedVolume (consBody f.property.choose_spec.choose C))
  have htoFun (f : sphereSupportDiffSubmodule n) (A B : ConvexBody E)
      (h : (f : C(S, ℝ)) = innerSupportFunOnSphere A - innerSupportFunOnSphere B) :
      toFun f = (n : ℝ) * (mixedVolume (consBody A C) - mixedVolume (consBody B C)) :=
    congrArg ((n : ℝ) * ·) (mixedVolume_consBody_sub_eq_of_sphere_sub_eq hn C fun u ↦
      congrArg (fun φ : C(S, ℝ) ↦ φ u) (f.property.choose_spec.choose_spec.symm.trans h))
  exact
    { toFun := toFun
      map_add' := fun f g ↦ by
        rcases f.property with ⟨A₁, B₁, hf⟩; rcases g.property with ⟨A₂, B₂, hg⟩
        rw [htoFun _ (A₁ + A₂) (B₁ + B₂) (by
            ext u; simp [congrArg (· u) hf, congrArg (· u) hg, innerSupportFun_add]; ring),
          htoFun _ _ _ hf, htoFun _ _ _ hg,
          mixedVolume_consBody_add hn, mixedVolume_consBody_add hn]; ring
      map_smul' := fun c f ↦ by
        rcases f.property with ⟨A, B, hf⟩; rw [RingHom.id_apply, smul_eq_mul, htoFun f A B hf]
        rcases le_total 0 c with hc | hc
        · rw [htoFun _ (c • A) (c • B) (by
              ext u; simp [congrArg (· u) hf, innerSupportFun_smul hc]; ring),
            mixedVolume_consBody_smul hn hc, mixedVolume_consBody_smul hn hc]; ring
        · have hmc : 0 ≤ -c := neg_nonneg.mpr hc
          rw [htoFun _ ((-c) • B) ((-c) • A) (by
              ext u; simp [congrArg (· u) hf, innerSupportFun_smul hmc]; ring),
            mixedVolume_consBody_smul hn hmc, mixedVolume_consBody_smul hn hmc]; ring }

private lemma mixedAreaSubmoduleLinearMap_apply {n : ℕ} (hn : 1 ≤ n)
    (C : Fin (n - 1) → ConvexBody (EuclideanSpace ℝ (Fin n)))
    (f : sphereSupportDiffSubmodule n) (A B : ConvexBody (EuclideanSpace ℝ (Fin n)))
    (hf : (f : C(Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1, ℝ)) =
      innerSupportFunOnSphere A - innerSupportFunOnSphere B) :
    mixedAreaSubmoduleLinearMap hn C f =
      (n : ℝ) * (mixedVolume (consBody A C) - mixedVolume (consBody B C)) :=
  congrArg ((n : ℝ) * ·) (mixedVolume_consBody_sub_eq_of_sphere_sub_eq hn C fun u ↦
    congrArg (fun φ : C(_, ℝ) ↦ φ u) (f.property.choose_spec.choose_spec.symm.trans hf))

private lemma mixedAreaSubmoduleLinearMap_nonneg {n : ℕ} (hn : 1 ≤ n)
    (C : Fin (n - 1) → ConvexBody (EuclideanSpace ℝ (Fin n))) (f : sphereSupportDiffSubmodule n)
    (hf : 0 ≤ (f : C(Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1, ℝ))) :
    0 ≤ mixedAreaSubmoduleLinearMap hn C f := by
  rcases f.property with ⟨A, B, hAB⟩; rw [mixedAreaSubmoduleLinearMap_apply hn C f A B hAB]
  refine mul_nonneg (by positivity) (sub_nonneg.mpr (mixedVolume_consBody_mono
    (le_iff_forall_innerSupportFun_sphere_le.mpr fun u ↦ ?_) C))
  have hu : 0 ≤ (f : C(_, ℝ)) u := hf u; rw [hAB] at hu; exact sub_nonneg.mp hu

private lemma norm_mixedAreaSubmoduleLinearMap_le {n : ℕ} (hn : 1 ≤ n)
    (C : Fin (n - 1) → ConvexBody (EuclideanSpace ℝ (Fin n))) (f : sphereSupportDiffSubmodule n) :
    ‖mixedAreaSubmoduleLinearMap hn C f‖ ≤
      ((n : ℝ) * mixedVolume (consBody (closedUnitBall (EuclideanSpace ℝ (Fin n))) C)) *
        ‖(f : C(Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1, ℝ))‖ := by
  let S := Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1
  let oneSub : sphereSupportDiffSubmodule n := ⟨1, one_mem_sphereSupportDiffSubmodule n⟩
  have hone : mixedAreaSubmoduleLinearMap hn C oneSub =
      (n : ℝ) * mixedVolume (consBody (closedUnitBall (EuclideanSpace ℝ (Fin n))) C) := by
    rw [mixedAreaSubmoduleLinearMap_apply hn C oneSub (closedUnitBall _) 0
        (one_eq_sphereSupportDiff n), mixedVolume_consBody_zero hn, sub_zero]
  set r : ℝ := ‖(f : C(S, ℝ))‖
  have hbound (u : S) : |(f : C(S, ℝ)) u| ≤ r := by
    simpa [Real.norm_eq_abs] using ContinuousMap.norm_coe_le_norm (f : C(S, ℝ)) u
  have h1 := mixedAreaSubmoduleLinearMap_nonneg hn C (r • oneSub - f) fun u ↦ by
    change (0 : ℝ) ≤ r * 1 - (f : C(S, ℝ)) u; linarith [(abs_le.mp (hbound u)).2]
  have h2 := mixedAreaSubmoduleLinearMap_nonneg hn C (r • oneSub + f) fun u ↦ by
    change (0 : ℝ) ≤ r * 1 + (f : C(S, ℝ)) u; linarith [(abs_le.mp (hbound u)).1]
  rw [map_sub, map_smul, smul_eq_mul, hone] at h1
  rw [map_add, map_smul, smul_eq_mul, hone] at h2
  rw [Real.norm_eq_abs, abs_le]; constructor <;> nlinarith

private def mixedAreaCLM {n : ℕ} (hn : 1 ≤ n)
    (C : Fin (n - 1) → ConvexBody (EuclideanSpace ℝ (Fin n))) :
    C(Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1, ℝ) →L[ℝ] ℝ :=
  (mixedAreaSubmoduleLinearMap hn C).extendOfNorm (sphereSupportDiffSubmodule n).subtype

private lemma mixedAreaCLM_eq_submodule {n : ℕ} (hn : 1 ≤ n)
    (C : Fin (n - 1) → ConvexBody (EuclideanSpace ℝ (Fin n)))
    (g : sphereSupportDiffSubmodule n) :
    mixedAreaCLM hn C (g : C(Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1, ℝ)) =
      mixedAreaSubmoduleLinearMap hn C g :=
  LinearMap.extendOfNorm_eq (by
      change Dense (Set.range (sphereSupportDiffSubmodule n).subtype)
      simpa [Submodule.coe_subtype, Subtype.range_coe] using dense_sphereSupportDiffSubmodule n)
    ⟨_, norm_mixedAreaSubmoduleLinearMap_le hn C⟩ g

private lemma mixedAreaCLM_innerSupportFunOnSphere {n : ℕ} (hn : 1 ≤ n)
    (C : Fin (n - 1) → ConvexBody (EuclideanSpace ℝ (Fin n)))
    (L : ConvexBody (EuclideanSpace ℝ (Fin n))) :
    mixedAreaCLM hn C (innerSupportFunOnSphere L) = (n : ℝ) * mixedVolume (consBody L C) := by
  have h0 : innerSupportFunOnSphere (0 : ConvexBody (EuclideanSpace ℝ (Fin n))) = 0 := by
    ext u; simp [innerSupportFun_eq_supportFun_toDual]
  let f : sphereSupportDiffSubmodule n := ⟨innerSupportFunOnSphere L, ⟨L, 0, by simp [h0]⟩⟩
  rw [show innerSupportFunOnSphere L = (f : C(_, ℝ)) from rfl, mixedAreaCLM_eq_submodule hn C f,
    mixedAreaSubmoduleLinearMap_apply hn C f L 0 (by simp [f, h0]),
    mixedVolume_consBody_zero hn, sub_zero]

private lemma mixedAreaCLM_nonneg {n : ℕ} (hn : 1 ≤ n)
    (C : Fin (n - 1) → ConvexBody (EuclideanSpace ℝ (Fin n)))
    {f : C(Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1, ℝ)} (hf : 0 ≤ f) :
    0 ≤ mixedAreaCLM hn C f := by
  let S := Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1
  have hpos_approx (ε : ℝ) (hε : 0 < ε) : ∃ g : sphereSupportDiffSubmodule n,
      0 ≤ (g : C(S, ℝ)) ∧ dist (g : C(S, ℝ)) f < ε := by
    obtain ⟨g₀, hg₀_mem, hg₀_dist⟩ :=
      Metric.mem_closure_iff.mp (dense_sphereSupportDiffSubmodule n f) ε hε
    refine ⟨⟨g₀ ⊔ 0, sup_mem_sphereSupportDiffSubmodule hg₀_mem (Submodule.zero_mem _)⟩,
      le_sup_right, ?_⟩
    rw [dist_comm, ContinuousMap.dist_lt_iff hε] at hg₀_dist
    refine (ContinuousMap.dist_lt_iff hε).mpr fun u ↦ ?_
    have hgu := hg₀_dist u; rw [Real.dist_eq] at hgu ⊢
    simp only [ContinuousMap.sup_apply, zero_apply]
    rcases le_total (g₀ u) 0 with h | h
    · have hfu : 0 ≤ f u := hf u
      rw [max_eq_right h, zero_sub, abs_neg, abs_of_nonneg hfu]; linarith [(abs_lt.mp hgu).1]
    · rwa [max_eq_left h]
  choose g hg_nonneg hg_dist using fun k : ℕ ↦ hpos_approx (((k : ℝ) + 1)⁻¹) (by positivity)
  have hlim : Tendsto (fun k ↦ (g k : C(S, ℝ))) atTop (𝓝 f) :=
    Convex.tendsto_of_dist_le_inv_nat (fun k ↦ (g k : C(S, ℝ))) f fun k ↦ (hg_dist k).le
  exact ge_of_tendsto ((mixedAreaCLM hn C).continuous.continuousAt.tendsto.comp hlim)
    (Eventually.of_forall fun k ↦ by
      dsimp only [Function.comp_apply]; rw [mixedAreaCLM_eq_submodule]
      exact mixedAreaSubmoduleLinearMap_nonneg hn C (g k) (hg_nonneg k))

/-- Positive linear functional on `C_c(S^{n-1}, ℝ)` representing `n * V(·, C)` (`1 ≤ n`). -/
def mixedAreaPositiveLinearMap {n : ℕ} (hn : 1 ≤ n)
    (C : Fin (n - 1) → ConvexBody (EuclideanSpace ℝ (Fin n))) :
    C_c(Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1, ℝ) →ₚ[ℝ] ℝ where
  toFun f := mixedAreaCLM hn C f.toContinuousMap
  map_add' f g := (mixedAreaCLM hn C).map_add f.toContinuousMap g.toContinuousMap
  map_smul' c f := (mixedAreaCLM hn C).map_smul c f.toContinuousMap
  monotone' f g hfg := by
    have h0 := mixedAreaCLM_nonneg hn C (f := g.toContinuousMap - f.toContinuousMap)
      fun u ↦ sub_nonneg.mpr (hfg u)
    rw [map_sub] at h0; linarith

/-- The **mixed area measure** $S(C_1, \dots, C_{n-1}; \cdot)$ of an `(n - 1)`-tuple of convex
bodies in `EuclideanSpace ℝ (Fin n)`. -/
def mixedAreaMeasure {n : ℕ}
    (C : Fin (n - 1) → ConvexBody (EuclideanSpace ℝ (Fin n))) :
    Measure (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :=
  if hn : 1 ≤ n then RealRMK.rieszMeasure (mixedAreaPositiveLinearMap hn C) else 0

theorem mixedAreaMeasure_def {n : ℕ} (C : Fin (n - 1) → ConvexBody (EuclideanSpace ℝ (Fin n))) :
    mixedAreaMeasure C =
      if hn : 1 ≤ n then RealRMK.rieszMeasure (mixedAreaPositiveLinearMap hn C) else 0 := (rfl)

@[simp] theorem mixedAreaMeasure_fin_zero (C : Fin 0 → ConvexBody (EuclideanSpace ℝ (Fin 0))) :
    mixedAreaMeasure (n := 0) C = 0 := by simp [mixedAreaMeasure_def]

instance instIsFiniteMeasureMixedAreaMeasure {n : ℕ}
    (C : Fin (n - 1) → ConvexBody (EuclideanSpace ℝ (Fin n))) :
    IsFiniteMeasure (mixedAreaMeasure C) := by
  rw [mixedAreaMeasure_def]; split_ifs <;> exact inferInstance

instance instRegularMixedAreaMeasure {n : ℕ}
    (C : Fin (n - 1) → ConvexBody (EuclideanSpace ℝ (Fin n))) :
    (mixedAreaMeasure C).Regular := by
  rw [mixedAreaMeasure_def]; split_ifs <;> exact inferInstance

private lemma integral_continuousMap_mixedAreaMeasure {n : ℕ} (hn : 1 ≤ n)
    (C : Fin (n - 1) → ConvexBody (EuclideanSpace ℝ (Fin n)))
    (f : C(Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1, ℝ)) :
    ∫ u, f u ∂mixedAreaMeasure C = mixedAreaCLM hn C f := by
  rw [show mixedAreaMeasure C = RealRMK.rieszMeasure (mixedAreaPositiveLinearMap hn C) from
    dite_eq_left_of_eq_true (eq_true hn)]
  exact RealRMK.integral_rieszMeasure (mixedAreaPositiveLinearMap hn C)
    ⟨f, HasCompactSupport.of_compactSpace _⟩

/-- **Integral representation of mixed volumes**:
$$V(K, C_1, \dots, C_{n-1}) = \frac{1}{n} \int_{S^{n-1}} h_K(u)\, dS(C_1, \dots, C_{n-1}; u).$$ -/
theorem mixedVolume_eq_inv_mul_integral_mixedAreaMeasure {n : ℕ} (hn : 1 ≤ n)
    (K : ConvexBody (EuclideanSpace ℝ (Fin n)))
    (C : Fin (n - 1) → ConvexBody (EuclideanSpace ℝ (Fin n))) :
    mixedVolume (consBody K C) = (n : ℝ)⁻¹ *
      ∫ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        K.innerSupportFun u.val ∂mixedAreaMeasure C := by
  have hint := integral_continuousMap_mixedAreaMeasure hn C (innerSupportFunOnSphere K)
  rw [mixedAreaCLM_innerSupportFunOnSphere hn C K] at hint
  change _ = (n : ℝ)⁻¹ * ∫ u, innerSupportFunOnSphere K u ∂mixedAreaMeasure C
  rw [hint, inv_mul_cancel_left₀ (Nat.cast_ne_zero.mpr (by omega))]

theorem mixedVolume_finCons_eq_inv_mul_integral_mixedAreaMeasure {n : ℕ} (hn : 1 ≤ n)
    (K : ConvexBody (EuclideanSpace ℝ (Fin n)))
    (C : Fin (n - 1) → ConvexBody (EuclideanSpace ℝ (Fin n))) :
    mixedVolume (Fin.cons K C ∘ finCongr (show n = n - 1 + 1 by omega)) = (n : ℝ)⁻¹ *
      ∫ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        K.innerSupportFun u.val ∂mixedAreaMeasure C := by
  rw [← consBody_eq_finCons_comp hn K C, mixedVolume_eq_inv_mul_integral_mixedAreaMeasure hn]

theorem integral_innerSupportFun_mixedAreaMeasure {n : ℕ} (hn : 1 ≤ n)
    (K : ConvexBody (EuclideanSpace ℝ (Fin n)))
    (C : Fin (n - 1) → ConvexBody (EuclideanSpace ℝ (Fin n))) :
    ∫ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        K.innerSupportFun u.val ∂mixedAreaMeasure C = (n : ℝ) * mixedVolume (consBody K C) := by
  rw [mixedVolume_eq_inv_mul_integral_mixedAreaMeasure hn K C,
    mul_inv_cancel_left₀ (Nat.cast_ne_zero.mpr (by omega))]

private lemma continuous_integral_continuousMap_sphere {n : ℕ}
    (ρ : Measure (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1)) [IsFiniteMeasure ρ] :
    Continuous (fun g : C(Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1, ℝ) ↦ ∫ u, g u ∂ρ) := by
  rw [Metric.continuous_iff]; intro g ε hε
  let M : ℝ := ρ.real Set.univ + 1; have hM_pos : 0 < M := by positivity
  refine ⟨ε / M, div_pos hε hM_pos, fun g' hg' ↦
    (dist_integral_continuousMap_sphere_le ρ g' g).trans_lt ?_⟩
  calc dist g' g * ρ.real Set.univ ≤ dist g' g * M :=
        mul_le_mul_of_nonneg_left (by linarith [measureReal_nonneg (μ := ρ) (s := Set.univ)])
          dist_nonneg
    _ < (ε / M) * M := mul_lt_mul_of_pos_right hg' hM_pos
    _ = ε := div_mul_cancel₀ ε hM_pos.ne'

/-- **Extensionality of finite Borel measures on `S^{n-1}` via support functions**. -/
theorem measure_eq_of_integral_innerSupportFun_eq {n : ℕ}
    {μ ν : Measure (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1)}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : ∀ L : ConvexBody (EuclideanSpace ℝ (Fin n)),
      ∫ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1, L.innerSupportFun u.val ∂μ =
        ∫ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1, L.innerSupportFun u.val ∂ν) :
    μ = ν := by
  have _ : μ.Regular := inferInstance; have _ : ν.Regular := inferInstance
  refine Measure.ext_of_integral_eq_on_compactlySupported fun fc ↦ ?_
  change ∫ u, fc.toContinuousMap u ∂μ = ∫ u, fc.toContinuousMap u ∂ν
  exact Dense.induction (dense_sphereSupportDiffSubmodule n) (fun g hg ↦ by
    rcases hg with ⟨A, B, rfl⟩
    change ∫ u, (A.innerSupportFun u.val - B.innerSupportFun u.val) ∂μ =
      ∫ u, (A.innerSupportFun u.val - B.innerSupportFun u.val) ∂ν
    rw [integral_sub (innerSupportFun_integrable_sphere μ A)
        (innerSupportFun_integrable_sphere μ B),
      integral_sub (innerSupportFun_integrable_sphere ν A)
        (innerSupportFun_integrable_sphere ν B), h A, h B])
    (isClosed_eq (continuous_integral_continuousMap_sphere μ)
      (continuous_integral_continuousMap_sphere ν)) fc.toContinuousMap

/-- **Uniqueness of the mixed area measure** (`1 ≤ n`). -/
theorem mixedAreaMeasure_unique {n : ℕ} (hn : 1 ≤ n)
    (C : Fin (n - 1) → ConvexBody (EuclideanSpace ℝ (Fin n)))
    (μ : Measure (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1)) [IsFiniteMeasure μ]
    (hμ : ∀ L : ConvexBody (EuclideanSpace ℝ (Fin n)),
      mixedVolume (consBody L C) = (n : ℝ)⁻¹ *
        ∫ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1, L.innerSupportFun u.val ∂μ) :
    μ = mixedAreaMeasure C :=
  measure_eq_of_integral_innerSupportFun_eq fun L ↦ mul_left_cancel₀
    (inv_ne_zero (Nat.cast_ne_zero.mpr (by omega)))
    ((hμ L).symm.trans (mixedVolume_eq_inv_mul_integral_mixedAreaMeasure hn L C))

theorem mixedAreaMeasure_comp_perm {n : ℕ}
    (C : Fin (n - 1) → ConvexBody (EuclideanSpace ℝ (Fin n))) (σ : Equiv.Perm (Fin (n - 1))) :
    mixedAreaMeasure (C ∘ σ) = mixedAreaMeasure C := by
  rcases Nat.eq_zero_or_pos n with rfl | hn; · simp
  refine mixedAreaMeasure_unique hn C (mixedAreaMeasure (C ∘ σ)) fun L ↦ ?_
  rw [← mixedVolume_eq_inv_mul_integral_mixedAreaMeasure hn L (C ∘ σ)]
  let τ : Equiv.Perm (Fin n) :=
    { toFun := fun r ↦ if hr : r.val =
        0 then ⟨0, hn⟩ else ⟨(σ ⟨r.val - 1, by omega⟩).val + 1, by omega⟩
      invFun := fun r ↦
        if hr : r.val = 0 then ⟨0, hn⟩ else ⟨(σ.symm ⟨r.val - 1, by omega⟩).val + 1, by omega⟩
      left_inv := fun r ↦ by rcases r with ⟨_ | m, hm⟩ <;> simp
      right_inv := fun r ↦ by rcases r with ⟨_ | m, hm⟩ <;> simp }
  rw [← mixedVolume_comp_perm (consBody L C) τ]
  congr 1; funext r; rcases r with ⟨_ | m, hm⟩ <;> simp [τ, consBody_def]

@[simp] theorem mixedAreaMeasure_vadd {n : ℕ} (x : Fin (n - 1) → EuclideanSpace ℝ (Fin n))
    (C : Fin (n - 1) → ConvexBody (EuclideanSpace ℝ (Fin n))) :
    mixedAreaMeasure (fun i ↦ x i +ᵥ C i) = mixedAreaMeasure C := by
  rcases Nat.eq_zero_or_pos n with rfl | hn; · simp
  refine mixedAreaMeasure_unique hn C _ fun L ↦ ?_
  rw [← mixedVolume_eq_inv_mul_integral_mixedAreaMeasure hn L]
  have hv : consBody L (fun i ↦ x i +ᵥ C i) =
      fun r ↦ (if hr : r.val = 0 then 0 else x ⟨r.val - 1, by omega⟩) +ᵥ consBody L C r := by
    funext r; rcases r with ⟨_ | m, hm⟩ <;> simp [consBody_def]
  rw [hv, mixedVolume_vadd]

@[simp] theorem mixedAreaMeasure_update_vadd {n : ℕ}
    (C : Fin (n - 1) → ConvexBody (EuclideanSpace ℝ (Fin n)))
    (i : Fin (n - 1)) (w : EuclideanSpace ℝ (Fin n)) :
    mixedAreaMeasure (Function.update C i (w +ᵥ C i)) = mixedAreaMeasure C := by
  rw [show Function.update C i (w +ᵥ C i) = fun j ↦ (if j = i then w else 0) +ᵥ C j from
    funext fun j ↦ by by_cases hj : j = i <;> simp [hj], mixedAreaMeasure_vadd]

theorem mixedAreaMeasure_map_linearIsometryEquiv {n : ℕ}
    (U : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))
    (C : Fin (n - 1) → ConvexBody (EuclideanSpace ℝ (Fin n))) :
    Measure.map (fun u : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
        (⟨U u.val, by rw [mem_sphere_zero_iff_norm, U.norm_map, mem_sphere_zero_iff_norm.mp
            u.property]⟩ :
          Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1)) (mixedAreaMeasure C) =
      mixedAreaMeasure (fun i ↦ (C i).map U.toLinearIsometry.toContinuousLinearMap) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn; · simp
  let E := EuclideanSpace ℝ (Fin n); let S := Metric.sphere (0 : E) 1
  let fU : S → S := fun u ↦ ⟨U u.val, by
    rw [mem_sphere_zero_iff_norm, U.norm_map, mem_sphere_zero_iff_norm.mp u.property]⟩
  have hfU_cont : Continuous fU :=
    Continuous.subtype_mk (U.continuous.comp continuous_subtypeVal) _
  have : IsFiniteMeasure (Measure.map fU (mixedAreaMeasure C)) :=
    Measure.isFiniteMeasure_map (mixedAreaMeasure C) fU
  refine mixedAreaMeasure_unique hn _ (Measure.map fU (mixedAreaMeasure C)) fun L ↦ ?_
  have hint_map : ∫ u : S, L.innerSupportFun u.val ∂(Measure.map fU (mixedAreaMeasure C)) =
      ∫ u : S, (L.map U.symm.toLinearIsometry.toContinuousLinearMap).innerSupportFun u.val
        ∂mixedAreaMeasure C := by
    change ∫ u : S, innerSupportFunOnSphere L u ∂(Measure.map fU (mixedAreaMeasure C)) = _
    rw [integral_map hfU_cont.aemeasurable
      (innerSupportFunOnSphere L).continuous.aestronglyMeasurable]
    refine integral_congr_ae (Eventually.of_forall fun u ↦ ?_)
    change L.innerSupportFun (U u.val) =
      (L.map U.symm.toLinearIsometry.toContinuousLinearMap).innerSupportFun u.val
    rw [innerSupportFun_def, innerSupportFun_def, coe_map]; congr 1; ext r
    simp only [Set.mem_image]
    exact ⟨fun ⟨x, hx, hr⟩ ↦ ⟨U.symm x, ⟨x, hx, rfl⟩, by
        simpa [LinearIsometryEquiv.apply_symm_apply, ← hr] using
          (U.inner_map_map (U.symm x) u.val).symm⟩,
      fun ⟨_, ⟨x, hx, rfl⟩, hr⟩ ↦ ⟨x, hx, by
        simpa [LinearIsometryEquiv.apply_symm_apply, ← hr] using U.inner_map_map (U.symm x) u.val⟩⟩
  rw [hint_map, ← mixedVolume_eq_inv_mul_integral_mixedAreaMeasure hn _ C,
    ← mixedVolume_linearIsometryEquiv U
      (consBody (L.map U.symm.toLinearIsometry.toContinuousLinearMap) C)]
  congr 1; funext r; rcases r with ⟨_ | m, hm⟩
  · apply SetLike.coe_injective; simp [coe_map, ← Set.image_comp]
  · simp [consBody_def]

theorem mixedAreaMeasure_update_add {n : ℕ}
    (C : Fin (n - 1) → ConvexBody (EuclideanSpace ℝ (Fin n))) (i : Fin (n - 1))
    (A B : ConvexBody (EuclideanSpace ℝ (Fin n))) :
    mixedAreaMeasure (Function.update C i (A + B)) =
      mixedAreaMeasure (Function.update C i A) + mixedAreaMeasure (Function.update C i B) := by
  have hn : 1 ≤ n := by have := i.isLt; omega
  refine (mixedAreaMeasure_unique hn (Function.update C i (A + B)) _ fun L ↦ ?_).symm
  rw [integral_add_measure (innerSupportFun_integrable_sphere _ L)
      (innerSupportFun_integrable_sphere _ L), mul_add,
    ← mixedVolume_eq_inv_mul_integral_mixedAreaMeasure hn L (Function.update C i A),
    ← mixedVolume_eq_inv_mul_integral_mixedAreaMeasure hn L (Function.update C i B),
    consBody_update_tail L (A + B) C i, consBody_update_tail L A C i, consBody_update_tail L B C i,
    mixedVolume_update_add]

theorem mixedAreaMeasure_update_smul {n : ℕ}
    (C : Fin (n - 1) → ConvexBody (EuclideanSpace ℝ (Fin n))) (i : Fin (n - 1))
    {c : ℝ} (hc : 0 ≤ c) (A : ConvexBody (EuclideanSpace ℝ (Fin n))) :
    mixedAreaMeasure (Function.update C i (c • A)) =
      ENNReal.ofReal c • mixedAreaMeasure (Function.update C i A) := by
  have hn : 1 ≤ n := by have := i.isLt; omega
  have : IsFiniteMeasure (ENNReal.ofReal c • mixedAreaMeasure (Function.update C i A)) :=
    Measure.smul_finite _ ENNReal.ofReal_ne_top
  refine (mixedAreaMeasure_unique hn (Function.update C i (c • A)) _ fun L ↦ ?_).symm
  rw [integral_smul_measure, ENNReal.toReal_ofReal hc, smul_eq_mul, ← mul_assoc,
    mul_comm (n : ℝ)⁻¹ c, mul_assoc,
    ← mixedVolume_eq_inv_mul_integral_mixedAreaMeasure hn L (Function.update C i A),
    consBody_update_tail L (c • A) C i, consBody_update_tail L A C i,
    mixedVolume_update_smul _ _ hc]

theorem mixedAreaMeasure_real_univ {n : ℕ}
    (C : Fin (n - 1) → ConvexBody (EuclideanSpace ℝ (Fin n))) :
    (mixedAreaMeasure C).real Set.univ = (n : ℝ) * mixedVolume (consBody (closedUnitBall _) C) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn; · simp
  have h1 (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
      (closedUnitBall (EuclideanSpace ℝ (Fin n))).innerSupportFun u.val = 1 := by
    simp [innerSupportFun_closedUnitBall]
  simpa only [h1, integral_const, smul_eq_mul, mul_one] using
    integral_innerSupportFun_mixedAreaMeasure hn (closedUnitBall (EuclideanSpace ℝ (Fin n))) C

theorem mixedAreaMeasure_real_univ_pos_of_nonempty_interior {n : ℕ} (hn : 1 ≤ n)
    {C : Fin (n - 1) → ConvexBody (EuclideanSpace ℝ (Fin n))}
    (hC : ∀ i, (interior (C i : Set (EuclideanSpace ℝ (Fin n)))).Nonempty) :
    0 < (mixedAreaMeasure C).real Set.univ := by
  rw [mixedAreaMeasure_real_univ]
  refine mul_pos (Nat.cast_pos.mpr hn) (mixedVolume_pos_of_nonempty_interior fun r ↦ ?_)
  rcases r with ⟨_ | m, hm⟩
  · simpa [consBody_def] using interior_closedUnitBall_nonempty (E := EuclideanSpace ℝ (Fin n))
  · simp [consBody_def, hC]

theorem integral_inner_mixedAreaMeasure_eq_zero {n : ℕ}
    (C : Fin (n - 1) → ConvexBody (EuclideanSpace ℝ (Fin n))) (v : EuclideanSpace ℝ (Fin n)) :
    ∫ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1, ⟪v, u.val⟫ ∂mixedAreaMeasure C = 0 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn; · simp
  let E := EuclideanSpace ℝ (Fin n)
  have h0 := integral_innerSupportFun_mixedAreaMeasure hn (v +ᵥ (0 : ConvexBody E)) C
  have hvadd : mixedVolume (consBody (v +ᵥ (0 : ConvexBody E)) C) = 0 := by
    rw [consBody_eq_update_zero hn (0 : ConvexBody E) (v +ᵥ (0 : ConvexBody E)) C]
    exact (mixedVolume_update_vadd (consBody (0 : ConvexBody E) C) ⟨0, hn⟩ v).trans
      (mixedVolume_consBody_zero hn C)
  have hsupp (u : Metric.sphere (0 : E) 1) :
      (v +ᵥ (0 : ConvexBody E)).innerSupportFun u.val = ⟪v, u.val⟫ := by
    rw [innerSupportFun_vadd, innerSupportFun_eq_supportFun_toDual, supportFun_zero, add_zero]
  simpa [hvadd, hsupp] using h0

/-- **Origin centroid identity**: every mixed area measure on `S^{n-1}` has centroid at `0`. -/
theorem integral_coe_mixedAreaMeasure_eq_zero {n : ℕ}
    (C : Fin (n - 1) → ConvexBody (EuclideanSpace ℝ (Fin n))) :
    ∫ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        (u : EuclideanSpace ℝ (Fin n)) ∂mixedAreaMeasure C = 0 := by
  refine ext_inner_left ℝ fun v ↦ ?_; rw [inner_zero_right]
  let _ : CompactSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :=
    isCompact_iff_compactSpace.mp (isCompact_sphere 0 1)
  have hint : Integrable (fun u : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
      (u : EuclideanSpace ℝ (Fin n))) (mixedAreaMeasure C) :=
    continuous_subtypeVal.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  simpa [innerSL_apply_apply] using
    ((innerSL ℝ v).integral_comp_comm hint).symm.trans (integral_inner_mixedAreaMeasure_eq_zero C v)

/-- **Weak continuity of `mixedAreaMeasure`** against any `f : C(S^{n-1}, ℝ)`. -/
theorem continuous_integral_mixedAreaMeasure {n : ℕ}
    (f : C(Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1, ℝ)) :
    Continuous (fun C : Fin (n - 1) → ConvexBody (EuclideanSpace ℝ (Fin n)) ↦
      ∫ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1, f u ∂mixedAreaMeasure C) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn; · simpa using continuous_const
  let E := EuclideanSpace ℝ (Fin n); let S := Metric.sphere (0 : E) 1
  have hcb (K : ConvexBody E) : Continuous (fun C : Fin (n - 1) → ConvexBody E ↦ consBody K C) :=
    continuous_pi fun r ↦ by
      rcases r with ⟨_ | m, hm⟩
      · simpa [consBody_def] using continuous_const
      · simpa [consBody_def] using continuous_apply _
  rw [continuous_iff_continuousAt]; intro C₀; rw [Metric.continuousAt_iff]; intro ε hε
  have hmass_cont : Continuous (fun C : Fin (n - 1) → ConvexBody E ↦
      (mixedAreaMeasure C).real Set.univ) := by
    simp_rw [mixedAreaMeasure_real_univ]
    exact continuous_const.mul (continuous_mixedVolume.comp (hcb (closedUnitBall E)))
  obtain ⟨δ₁, hδ₁, hM_near⟩ := Metric.continuousAt_iff.mp hmass_cont.continuousAt 1 zero_lt_one
  set M : ℝ := (mixedAreaMeasure C₀).real Set.univ + 2
  have hM_pos : 0 < M := by linarith [measureReal_nonneg (μ := mixedAreaMeasure C₀) (s := Set.univ)]
  obtain ⟨g, ⟨A, B, rfl⟩, hg_dist⟩ :=
    Metric.mem_closure_iff.mp (dense_sphereSupportDiffSubmodule n f) (ε / (3 * M))
      (div_pos hε (by positivity))
  have hg_cont : Continuous (fun C : Fin (n - 1) → ConvexBody E ↦
      ∫ u : S, (innerSupportFunOnSphere A - innerSupportFunOnSphere B) u ∂mixedAreaMeasure C) := by
    have hsub (C : Fin (n - 1) → ConvexBody E) :
        (∫ u : S, (innerSupportFunOnSphere A - innerSupportFunOnSphere B) u ∂mixedAreaMeasure C) =
          (n : ℝ) * mixedVolume (consBody A C) - (n : ℝ) * mixedVolume (consBody B C) := by
      change ∫ u : S, (A.innerSupportFun u.val - B.innerSupportFun u.val) ∂mixedAreaMeasure C = _
      rw [integral_sub (innerSupportFun_integrable_sphere _ A)
          (innerSupportFun_integrable_sphere _ B),
        integral_innerSupportFun_mixedAreaMeasure hn A C,
        integral_innerSupportFun_mixedAreaMeasure hn B C]
    simp_rw [hsub]
    exact (continuous_const.mul (continuous_mixedVolume.comp (hcb A))).sub
      (continuous_const.mul (continuous_mixedVolume.comp (hcb B)))
  obtain ⟨δ₂, hδ₂, hg_near⟩ :=
    Metric.continuousAt_iff.mp hg_cont.continuousAt (ε / 3) (by positivity)
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun C hC ↦ ?_⟩
  have hmass_le (D : Fin (n - 1) → ConvexBody E)
      (hD : (mixedAreaMeasure D).real Set.univ < (mixedAreaMeasure C₀).real Set.univ + 1) :
      dist (∫ u : S, f u ∂mixedAreaMeasure D)
        (∫ u : S, (innerSupportFunOnSphere A - innerSupportFunOnSphere B) u
          ∂mixedAreaMeasure D) < ε / 3 := by
    calc dist _ _ ≤ dist f (innerSupportFunOnSphere A - innerSupportFunOnSphere B) *
          (mixedAreaMeasure D).real Set.univ := dist_integral_continuousMap_sphere_le _ _ _
      _ ≤ dist f (innerSupportFunOnSphere A - innerSupportFunOnSphere B) * M :=
          mul_le_mul_of_nonneg_left (by dsimp [M]; linarith) dist_nonneg
      _ < (ε / (3 * M)) * M := mul_lt_mul_of_pos_right hg_dist hM_pos
      _ = ε / 3 := by field_simp [hM_pos.ne']
  have hMC : (mixedAreaMeasure C).real Set.univ < (mixedAreaMeasure C₀).real Set.univ + 1 := by
    have h := hM_near (lt_of_lt_of_le hC (min_le_left _ _))
    rw [Real.dist_eq, abs_lt] at h; linarith
  have h1 := hmass_le C hMC; have h2 := hg_near (lt_of_lt_of_le hC (min_le_right _ _))
  have h3 := hmass_le C₀ (lt_add_one _); rw [dist_comm] at h3
  exact (dist_triangle4 _ _ _ _).trans_lt (by linarith)

private lemma isC2Plus_density_cont_nonneg {n : ℕ} (hn : 1 ≤ n)
    {C : Fin (n - 1) → ConvexBody (EuclideanSpace ℝ (Fin n))} (hC : ∀ i, (C i).IsC2Plus) :
    Continuous (fun u : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
        LinearMap.mixedDiscriminant (fun j ↦ tangentialHessian
          (C (finCongr (finrank_orth_span_sphere hn u) j)).innerSupportFun u.val)) ∧
      ∀ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        0 ≤ LinearMap.mixedDiscriminant (fun j ↦ tangentialHessian
          (C (finCongr (finrank_orth_span_sphere hn u) j)).innerSupportFun u.val) := by
  refine ⟨continuous_mixedDiscriminant_tangentialHessian hn
    (F := fun i ↦ (C i).innerSupportFun) (fun i ↦ (isC2Plus_iff.mp (hC i)).1)
    (fun i x c hc ↦ (C i).innerSupportFun_smul_of_nonneg x hc), fun u ↦ ?_⟩
  refine LinearMap.mixedDiscriminant_nonneg_of_isPositive fun j ↦ ?_
  let hc2 := hC (finCongr (finrank_orth_span_sphere hn u) j)
  refine ⟨tangentialHessian_isSymmetric (isC2Plus_iff.mp hc2).1 (sphere_val_ne_zero u), fun v ↦ ?_⟩
  by_cases hv : v = 0; · subst hv; simp
  · exact (hc2.tangentialHessian_pos u hv).le

/-- **Smooth `C²_+` density of `mixedAreaMeasure`** with respect to spherical surface measure. -/
theorem mixedAreaMeasure_eq_withDensity_of_isC2Plus {n : ℕ} (hn : 1 ≤ n)
    {C : Fin (n - 1) → ConvexBody (EuclideanSpace ℝ (Fin n))} (hC : ∀ i, (C i).IsC2Plus) :
    mixedAreaMeasure C =
      (volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere.withDensity
        (fun u ↦ ENNReal.ofReal (LinearMap.mixedDiscriminant (fun j ↦ tangentialHessian
          (C (finCongr (finrank_orth_span_sphere hn u) j)).innerSupportFun u.val))) := by
  let S := Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1
  let σ : Measure S := (volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere
  obtain ⟨hD_cont, hD_nn⟩ := isC2Plus_density_cont_nonneg hn hC
  let D_fn : S → ℝ := fun u ↦ LinearMap.mixedDiscriminant
    (fun j ↦ tangentialHessian (C (finCongr
        (finrank_orth_span_sphere hn u) j)).innerSupportFun u.val)
  have : IsFiniteMeasure (σ.withDensity (fun u ↦ ENNReal.ofReal (D_fn u))) :=
    isFiniteMeasure_withDensity_ofReal (continuous_integrable_sphere σ hD_cont).2
  symm; refine mixedAreaMeasure_unique hn C _ fun L ↦ ?_
  rw [mixedVolume_eq_integral_of_isC2Plus hn (K := consBody L C) (fun r hr ↦ by
      simp only [consBody_def, hr, ↓reduceDIte]; exact hC _), one_div]
  congr 1
  have hw := integral_withDensity_eq_integral_toReal_smul (μ := σ)
    (f := fun u ↦ ENNReal.ofReal (D_fn u)) (ENNReal.measurable_ofReal.comp hD_cont.measurable)
    (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top) (fun u : S ↦ L.innerSupportFun u.val)
  rw [hw]; exact integral_congr_ae (ae_of_all _ fun u ↦ by
    simp only [consBody_zero hn, consBody_tailIdx hn, ENNReal.toReal_ofReal (hD_nn u),
      smul_eq_mul, mul_comm (D_fn u), D_fn])

/-- **Smooth spherical integral formula for `mixedAreaMeasure`** when every `C i` is `C²_+`. -/
theorem integral_mixedAreaMeasure_eq_integral_of_isC2Plus {n : ℕ} (hn : 1 ≤ n)
    {C : Fin (n - 1) → ConvexBody (EuclideanSpace ℝ (Fin n))} (hC : ∀ i, (C i).IsC2Plus)
    (f : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ) :
    ∫ u, f u ∂mixedAreaMeasure C =
      ∫ u, f u * LinearMap.mixedDiscriminant (fun j ↦ tangentialHessian
          (C (finCongr (finrank_orth_span_sphere hn u) j)).innerSupportFun u.val)
        ∂(volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere := by
  let S := Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1
  let σ : Measure S := (volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere
  obtain ⟨hD_cont, hD_nn⟩ := isC2Plus_density_cont_nonneg hn hC
  let D_fn : S → ℝ := fun u ↦ LinearMap.mixedDiscriminant
    (fun j ↦ tangentialHessian (C (finCongr
        (finrank_orth_span_sphere hn u) j)).innerSupportFun u.val)
  rw [mixedAreaMeasure_eq_withDensity_of_isC2Plus hn hC]
  have hw := integral_withDensity_eq_integral_toReal_smul (μ := σ)
    (f := fun u ↦ ENNReal.ofReal (D_fn u)) (ENNReal.measurable_ofReal.comp hD_cont.measurable)
    (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top) f
  rw [show (fun u : S ↦ ENNReal.ofReal (LinearMap.mixedDiscriminant (fun j ↦ tangentialHessian
      (C (finCongr (finrank_orth_span_sphere hn u) j)).innerSupportFun u.val))) =
    (fun u ↦ ENNReal.ofReal (D_fn u)) from rfl, hw]
  exact integral_congr_ae (ae_of_all _ fun u ↦ by
    dsimp only; rw [smul_eq_mul, ENNReal.toReal_ofReal (hD_nn u), mul_comm])

@[simp] theorem mixedAreaMeasure_unitBall {n : ℕ} (hn : 1 ≤ n) :
    mixedAreaMeasure (fun _ : Fin (n - 1) ↦ closedUnitBall _) =
      (volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere := by
  rw [mixedAreaMeasure_eq_withDensity_of_isC2Plus hn (fun _ ↦ isC2Plus_closedUnitBall n)]
  simp only [tangentialHessian_closedUnitBall, LinearMap.mixedDiscriminant_id, ENNReal.ofReal_one]
  exact withDensity_one

/-- The $k$-th **area measure** $S_k(K, \cdot) = S(K[k], B[n - 1 - k], \cdot)$ of `K`. -/
def areaMeasure {n : ℕ} (k : ℕ) (K : ConvexBody (EuclideanSpace ℝ (Fin n))) :
    Measure (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :=
  mixedAreaMeasure (fun i : Fin (n - 1) ↦
    if i.val < k then K else closedUnitBall (EuclideanSpace ℝ (Fin n)))

theorem areaMeasure_def {n : ℕ} (k : ℕ) (K : ConvexBody (EuclideanSpace ℝ (Fin n))) :
    areaMeasure k K =
      mixedAreaMeasure (fun i : Fin (n - 1) ↦
        if i.val < k then K else closedUnitBall (EuclideanSpace ℝ (Fin n))) := (rfl)

instance instIsFiniteMeasureAreaMeasure {n : ℕ} (k : ℕ)
    (K : ConvexBody (EuclideanSpace ℝ (Fin n))) : IsFiniteMeasure (areaMeasure k K) := by
  rw [areaMeasure_def]; infer_instance

instance instRegularAreaMeasure {n : ℕ} (k : ℕ)
    (K : ConvexBody (EuclideanSpace ℝ (Fin n))) : (areaMeasure k K).Regular := by
  rw [areaMeasure_def]; infer_instance

@[simp] theorem areaMeasure_zero {n : ℕ} (hn : 1 ≤ n) (K : ConvexBody (EuclideanSpace ℝ (Fin n))) :
    areaMeasure 0 K = (volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere := by
  simp [areaMeasure_def, mixedAreaMeasure_unitBall hn]

@[simp, grind =] theorem areaMeasure_vadd {n : ℕ} (k : ℕ)
    (x : EuclideanSpace ℝ (Fin n)) (K : ConvexBody (EuclideanSpace ℝ (Fin n))) :
    areaMeasure k (x +ᵥ K) = areaMeasure k K := by
  let B := closedUnitBall (EuclideanSpace ℝ (Fin n))
  rw [areaMeasure_def, areaMeasure_def,
    show (fun i : Fin (n - 1) ↦ if i.val < k then x +ᵥ K else B) =
      fun i : Fin (n - 1) ↦ (if i.val < k then x else 0) +ᵥ (if i.val < k then K else B) from
      funext fun i ↦ by by_cases hi : i.val < k <;> simp [hi], mixedAreaMeasure_vadd]

@[simp] theorem areaMeasure_unitBall {n : ℕ} (hn : 1 ≤ n) (k : ℕ) :
    areaMeasure k (closedUnitBall _) = (volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere := by
  simp [areaMeasure_def, mixedAreaMeasure_unitBall hn]

private lemma mixedQuermassintegral_eq_consBody_areaTuple {n i : ℕ} (hi1 : 1 ≤ i) (hin : i ≤ n)
    (K L : ConvexBody (EuclideanSpace ℝ (Fin n))) :
    mixedQuermassintegral (n - i) K L =
      mixedVolume (consBody L (fun j : Fin (n - 1) ↦
        if j.val < i - 1 then K else closedUnitBall (EuclideanSpace ℝ (Fin n)))) := by
  have hn : 1 ≤ n := le_trans hi1 hin
  let B := closedUnitBall (EuclideanSpace ℝ (Fin n))
  let idxL : Fin n := ⟨i - 1, by omega⟩
  rw [mixedQuermassintegral_def, ← mixedVolume_comp_perm _ (Equiv.swap ⟨0, hn⟩ idxL)]
  congr 1; funext r; rw [Function.comp_apply]
  by_cases h0 : r = ⟨0, hn⟩
  · subst h0; rw [Equiv.swap_apply_left, consBody_zero hn,
      show idxL.val + (n - i) + 1 = n by dsimp [idxL]; omega]; simp
  · have hr0 : r.val ≠ 0 := fun h ↦ h0 (Fin.ext h)
    rw [show consBody L (fun j : Fin (n - 1) ↦ if j.val < i - 1 then K else B) r =
        if r.val - 1 < i - 1 then K else B by simp [consBody_def, hr0]]
    by_cases hrL : r = idxL
    · subst hrL
      have hi2 : 2 ≤ i := by by_contra hnot; exact hr0 (by dsimp [idxL]; omega)
      rw [Equiv.swap_apply_right]; simp only [show (0 : ℕ) + (n - i) + 1 < n by omega,
        show idxL.val - 1 < i - 1 by dsimp [idxL]; omega, ↓reduceIte]
    · rw [Equiv.swap_apply_of_ne_of_ne h0 hrL]
      have hne : r.val + (n - i) + 1 ≠ n := fun h ↦ hrL (Fin.ext (by dsimp [idxL]; omega))
      by_cases hlt : r.val < i - 1
      · simp only [show r.val + (n - i) + 1 < n by omega,
          show r.val - 1 < i - 1 by omega, ↓reduceIte]
      · simp only [show ¬(r.val + (n - i) + 1 < n) by omega, hne,
          show ¬(r.val - 1 < i - 1) by omega, ↓reduceIte]
        rfl

/-- **Integral representation of mixed quermassintegrals via `areaMeasure`** (`1 ≤ i ≤ n`):
$$W_{n - i}(K, L) = \frac{1}{n} \int_{S^{n-1}} h_L(u)\, dS_{i - 1}(K, u).$$ -/
theorem mixedQuermassintegral_eq_inv_mul_integral_areaMeasure {n i : ℕ}
    (hi1 : 1 ≤ i) (hin : i ≤ n) (K L : ConvexBody (EuclideanSpace ℝ (Fin n))) :
    mixedQuermassintegral (n - i) K L = (n : ℝ)⁻¹ *
      ∫ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        L.innerSupportFun u.val ∂areaMeasure (i - 1) K := by
  rw [mixedQuermassintegral_eq_consBody_areaTuple hi1 hin K L,
    mixedVolume_eq_inv_mul_integral_mixedAreaMeasure (le_trans hi1 hin) L, areaMeasure_def]

theorem areaMeasure_real_univ {n k : ℕ} (hn : 1 ≤ n) (hk : k ≤ n - 1)
    (K : ConvexBody (EuclideanSpace ℝ (Fin n))) :
    (areaMeasure k K).real Set.univ = (n : ℝ) * quermassintegralMixed (n - k) K := by
  let B := closedUnitBall (EuclideanSpace ℝ (Fin n))
  have h1 (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) : B.innerSupportFun u.val = 1 := by
    simp [B, innerSupportFun_closedUnitBall]
  have hmq := mixedQuermassintegral_eq_inv_mul_integral_areaMeasure (n := n) (i := k + 1)
    (by omega) (by omega) K B
  simp only [Nat.add_sub_cancel, h1, integral_const, smul_eq_mul, mul_one] at hmq
  rw [show (areaMeasure k K).real Set.univ = (n : ℝ) * mixedQuermassintegral (n - (k + 1)) K B by
    rw [hmq, mul_inv_cancel_left₀ (Nat.cast_ne_zero.mpr (by omega))]]
  congr 1; rw [mixedQuermassintegral_def, quermassintegralMixed_def]; congr 1; funext r
  by_cases hlt : r.val + (n - (k + 1)) + 1 < n
  · simp [hlt, show r.val + (n - k) < n by omega]
  · simp [hlt, show ¬(r.val + (n - k) < n) by omega, B]

theorem areaMeasure_real_univ_pos_of_nonempty_interior {n i : ℕ}
    (hi1 : 1 ≤ i) (hin : i ≤ n) {K : ConvexBody (EuclideanSpace ℝ (Fin n))}
    (hK : (interior (K : Set (EuclideanSpace ℝ (Fin n)))).Nonempty) :
    0 < (areaMeasure (i - 1) K).real Set.univ := by
  have hn : 1 ≤ n := le_trans hi1 hin; rw [areaMeasure_real_univ hn (by omega)]
  exact mul_pos (Nat.cast_pos.mpr hn) (quermassintegralMixed_pos_of_nonempty_interior _ hK)

end MixedAreaMeasure

/-! ### Section 4: Function mixed volume `funMixedVolume`, `mixedC2BilinForm`, and `ℝ³` witnesses -/

section FunMixedVolumeAndBilinForm

/-- The **mixed volume of a spherical function** `f : S^{n-1} → ℝ` against `C`:
$$V(f, C_1, \dots, C_{n-1}) = \frac{1}{n} \int_{S^{n-1}} f(u)\, dS(C_1, \dots, C_{n-1}; u).$$ -/
def funMixedVolume {n : ℕ} (f : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ)
    (C : Fin (n - 1) → ConvexBody (EuclideanSpace ℝ (Fin n))) : ℝ :=
  (n : ℝ)⁻¹ * ∫ u, f u ∂mixedAreaMeasure C

theorem funMixedVolume_def {n : ℕ} (f : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ)
    (C : Fin (n - 1) → ConvexBody (EuclideanSpace ℝ (Fin n))) :
    funMixedVolume f C = (n : ℝ)⁻¹ * ∫ u, f u ∂mixedAreaMeasure C := (rfl)

@[simp] theorem funMixedVolume_fin_zero (f : Metric.sphere (0 : EuclideanSpace ℝ (Fin 0)) 1 → ℝ)
    (C : Fin 0 → ConvexBody (EuclideanSpace ℝ (Fin 0))) :
    funMixedVolume (n := 0) f C = 0 := by simp [funMixedVolume_def]

@[simp] theorem funMixedVolume_innerSupportFun {n : ℕ} (hn : 1 ≤ n)
    (K : ConvexBody (EuclideanSpace ℝ (Fin n)))
    (C : Fin (n - 1) → ConvexBody (EuclideanSpace ℝ (Fin n))) :
    funMixedVolume (fun u ↦ K.innerSupportFun u.val) C = mixedVolume (consBody K C) :=
  (mixedVolume_eq_inv_mul_integral_mixedAreaMeasure hn K C).symm

@[simp] theorem funMixedVolume_zero {n : ℕ}
    (C : Fin (n - 1) → ConvexBody (EuclideanSpace ℝ (Fin n))) :
    funMixedVolume (fun _ ↦ 0) C = 0 := by simp [funMixedVolume_def]

theorem funMixedVolume_const {n : ℕ} (hn : 1 ≤ n) (c : ℝ)
    (C : Fin (n - 1) → ConvexBody (EuclideanSpace ℝ (Fin n))) :
    funMixedVolume (fun _ ↦ c) C = c * mixedVolume (consBody (closedUnitBall _) C) := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [funMixedVolume_def, integral_const, smul_eq_mul, mixedAreaMeasure_real_univ]; field_simp [hn0]

theorem funMixedVolume_add {n : ℕ} {f g : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ}
    {C : Fin (n - 1) → ConvexBody (EuclideanSpace ℝ (Fin n))}
    (hf : Integrable f (mixedAreaMeasure C)) (hg : Integrable g (mixedAreaMeasure C)) :
    funMixedVolume (f + g) C = funMixedVolume f C + funMixedVolume g C := by
  rw [funMixedVolume_def, funMixedVolume_def, funMixedVolume_def,
    show (f + g) = fun u ↦ f u + g u from rfl, integral_add hf hg, mul_add]

theorem funMixedVolume_smul {n : ℕ} (c : ℝ)
    (f : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ)
    (C : Fin (n - 1) → ConvexBody (EuclideanSpace ℝ (Fin n))) :
    funMixedVolume (c • f) C = c * funMixedVolume f C := by
  rw [funMixedVolume_def, funMixedVolume_def, show (c • f) = fun u ↦ c * f u from rfl,
    integral_const_mul, ← mul_assoc, mul_comm (n : ℝ)⁻¹ c, mul_assoc]

theorem funMixedVolume_sub {n : ℕ} {f g : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ}
    {C : Fin (n - 1) → ConvexBody (EuclideanSpace ℝ (Fin n))}
    (hf : Integrable f (mixedAreaMeasure C)) (hg : Integrable g (mixedAreaMeasure C)) :
    funMixedVolume (f - g) C = funMixedVolume f C - funMixedVolume g C := by
  rw [funMixedVolume_def, funMixedVolume_def, funMixedVolume_def,
    show (f - g) = fun u ↦ f u - g u from rfl, integral_sub hf hg, mul_sub]

theorem funMixedVolume_mono {n : ℕ} {f g : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ}
    {C : Fin (n - 1) → ConvexBody (EuclideanSpace ℝ (Fin n))}
    (hf : Integrable f (mixedAreaMeasure C)) (hg : Integrable g (mixedAreaMeasure C))
    (hfg : ∀ u, f u ≤ g u) : funMixedVolume f C ≤ funMixedVolume g C :=
  mul_le_mul_of_nonneg_left (integral_mono hf hg hfg) (by positivity)

theorem funMixedVolume_nonneg {n : ℕ} {f : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ}
    (C : Fin (n - 1) → ConvexBody (EuclideanSpace ℝ (Fin n))) (hf : ∀ u, 0 ≤ f u) :
    0 ≤ funMixedVolume f C :=
  mul_nonneg (by positivity) (integral_nonneg hf)

theorem abs_funMixedVolume_sub_le {n : ℕ} {f g : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ}
    {C : Fin (n - 1) → ConvexBody (EuclideanSpace ℝ (Fin n))}
    (hf : Integrable f (mixedAreaMeasure C)) (hg : Integrable g (mixedAreaMeasure C))
    {M : ℝ} (hM : ∀ u, |f u - g u| ≤ M) :
    |funMixedVolume f C - funMixedVolume g C| ≤
      (n : ℝ)⁻¹ * (M * (mixedAreaMeasure C).real Set.univ) := by
  rw [← funMixedVolume_sub hf hg, funMixedVolume_def, abs_mul,
    abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n)), ← Real.norm_eq_abs]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  exact (norm_integral_le_of_norm_le_const (Eventually.of_forall fun u ↦ by
    simpa [Real.norm_eq_abs] using hM u)).trans (by rw [mul_comm])

/-- Continuity of `funMixedVolume` under uniform convergence of continuous functions. -/
theorem tendsto_funMixedVolume_of_tendstoUniformly {n : ℕ} {ι : Type*} {l : Filter ι}
    {F : ι → Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ}
    {f : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ}
    (C : Fin (n - 1) → ConvexBody (EuclideanSpace ℝ (Fin n)))
    (hF : ∀ i, Continuous (F i)) (hf : Continuous f) (hunif : TendstoUniformly F f l) :
    Tendsto (fun i ↦ funMixedVolume (F i) C) l (𝓝 (funMixedVolume f C)) := by
  rw [Metric.tendsto_nhds]; intro ε hε
  let M : ℝ := (mixedAreaMeasure C).real Set.univ + 1; have hM_pos : 0 < M := by positivity
  filter_upwards [Metric.tendstoUniformly_iff.mp hunif (ε / M) (div_pos hε hM_pos)] with i hi
  rw [Real.dist_eq]
  have hle := abs_funMixedVolume_sub_le (C := C) (continuous_integrable_sphere _ (hF i))
    (continuous_integrable_sphere _ hf) (M := ε / M) fun u ↦ by
    rw [abs_sub_comm, ← Real.dist_eq]; exact (hi u).le
  rcases Nat.eq_zero_or_pos n with rfl | hn; · simp [hε]
  have hn1 : (n : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast hn)
  calc |funMixedVolume (F i) C - funMixedVolume f C|
      ≤ 1 * ((ε / M) * (mixedAreaMeasure C).real Set.univ) :=
        hle.trans (mul_le_mul_of_nonneg_right hn1 (by positivity))
    _ < (ε / M) * M := by
        rw [one_mul]; exact mul_lt_mul_of_pos_left (by dsimp [M]; linarith) (div_pos hε hM_pos)
    _ = ε := div_mul_cancel₀ ε hM_pos.ne'

/-- Continuity of `C ↦ funMixedVolume f C` for any continuous `f : S^{n-1} → ℝ`. -/
theorem continuous_funMixedVolume_of_continuous {n : ℕ}
    {f : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ} (hf : Continuous f) :
    Continuous (fun C : Fin (n - 1) → ConvexBody (EuclideanSpace ℝ (Fin n)) ↦
      funMixedVolume f C) :=
  continuous_const.mul (continuous_integral_mixedAreaMeasure ⟨f, hf⟩)

theorem funMixedVolume_comp_perm {n : ℕ}
    (f : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ)
    (C : Fin (n - 1) → ConvexBody (EuclideanSpace ℝ (Fin n))) (σ : Equiv.Perm (Fin (n - 1))) :
    funMixedVolume f (C ∘ σ) = funMixedVolume f C := by
  rw [funMixedVolume_def, funMixedVolume_def, mixedAreaMeasure_comp_perm]

@[simp] theorem funMixedVolume_vadd {n : ℕ}
    (f : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ)
    (x : Fin (n - 1) → EuclideanSpace ℝ (Fin n))
    (C : Fin (n - 1) → ConvexBody (EuclideanSpace ℝ (Fin n))) :
    funMixedVolume f (fun i ↦ x i +ᵥ C i) = funMixedVolume f C := by
  rw [funMixedVolume_def, funMixedVolume_def, mixedAreaMeasure_vadd]

theorem funMixedVolume_update_add {n : ℕ}
    {f : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ} (hf : Continuous f)
    (C : Fin (n - 1) → ConvexBody (EuclideanSpace ℝ (Fin n))) (i : Fin (n - 1))
    (A B : ConvexBody (EuclideanSpace ℝ (Fin n))) :
    funMixedVolume f (Function.update C i (A + B)) =
      funMixedVolume f (Function.update C i A) + funMixedVolume f (Function.update C i B) := by
  rw [funMixedVolume_def, mixedAreaMeasure_update_add,
    integral_add_measure (continuous_integrable_sphere _ hf) (continuous_integrable_sphere _ hf),
    mul_add, ← funMixedVolume_def, ← funMixedVolume_def]

theorem funMixedVolume_update_smul {n : ℕ}
    (f : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ)
    (C : Fin (n - 1) → ConvexBody (EuclideanSpace ℝ (Fin n))) (i : Fin (n - 1))
    {c : ℝ} (hc : 0 ≤ c) (A : ConvexBody (EuclideanSpace ℝ (Fin n))) :
    funMixedVolume f (Function.update C i (c • A)) =
      c * funMixedVolume f (Function.update C i A) := by
  rw [funMixedVolume_def, mixedAreaMeasure_update_smul C i hc A, integral_smul_measure,
    ENNReal.toReal_ofReal hc, smul_eq_mul, ← mul_assoc, mul_comm (n : ℝ)⁻¹ c, mul_assoc,
    ← funMixedVolume_def]

theorem funMixedVolume_pos_of_pos_of_mass_pos {n : ℕ} (hn : 1 ≤ n)
    {f : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ} (hf_cont : Continuous f)
    (hf_pos : ∀ u, 0 < f u) {C : Fin (n - 1) → ConvexBody (EuclideanSpace ℝ (Fin n))}
    (hmass : 0 < (mixedAreaMeasure C).real Set.univ) : 0 < funMixedVolume f C := by
  have : Nonempty (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :=
    ⟨⟨EuclideanSpace.single ⟨0, hn⟩ 1, by
      rw [mem_sphere_zero_iff_norm, PiLp.norm_single, norm_one]⟩⟩
  obtain ⟨u₀, _, hu₀_min⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty hf_cont.continuousOn
  have hmono : funMixedVolume (fun _ ↦ f u₀) C ≤ funMixedVolume f C :=
    funMixedVolume_mono (continuous_integrable_sphere _ continuous_const)
      (continuous_integrable_sphere _ hf_cont) fun u ↦ hu₀_min (Set.mem_univ u)
  refine lt_of_lt_of_le ?_ hmono; rw [funMixedVolume_def, integral_const, smul_eq_mul]
  exact mul_pos (inv_pos.mpr (Nat.cast_pos.mpr hn)) (mul_pos hmass (hf_pos u₀))

theorem funMixedVolume_pos_of_pos_of_nonempty_interior {n : ℕ} (hn : 1 ≤ n)
    {f : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ} (hf_cont : Continuous f)
    (hf_pos : ∀ u, 0 < f u) {C : Fin (n - 1) → ConvexBody (EuclideanSpace ℝ (Fin n))}
    (hC : ∀ i, (interior (C i : Set (EuclideanSpace ℝ (Fin n)))).Nonempty) :
    0 < funMixedVolume f C :=
  funMixedVolume_pos_of_pos_of_mass_pos hn hf_cont hf_pos
    (mixedAreaMeasure_real_univ_pos_of_nonempty_interior hn hC)

private lemma consTail_eq_update_zero {n : ℕ} (hn : 2 ≤ n)
    (A X : ConvexBody (EuclideanSpace ℝ (Fin n)))
    (B : Fin (n - 2) → ConvexBody (EuclideanSpace ℝ (Fin n))) :
    consTail X B = Function.update (consTail A B) ⟨0, by omega⟩ X := by
  funext i; rcases i with ⟨_ | m, hm⟩
  · simp [consTail_def]
  · simp [consTail_def,
      Function.update_of_ne (Fin.ne_of_val_ne (Nat.succ_ne_zero m) : _ ≠ ⟨0, by omega⟩)]

private lemma funMixedVolume_consTail_add {n : ℕ} (hn : 2 ≤ n)
    {f : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ} (hf : Continuous f)
    (L₁ L₂ : ConvexBody (EuclideanSpace ℝ (Fin n)))
    (A : Fin (n - 2) → ConvexBody (EuclideanSpace ℝ (Fin n))) :
    funMixedVolume f (consTail (L₁ + L₂) A) =
      funMixedVolume f (consTail L₁ A) + funMixedVolume f (consTail L₂ A) := by
  rw [consTail_eq_update_zero hn L₁ (L₁ + L₂) A, funMixedVolume_update_add hf,
    ← consTail_eq_update_zero hn L₁ L₁ A, ← consTail_eq_update_zero hn L₁ L₂ A]

private lemma funMixedVolume_consTail_smul {n : ℕ} (hn : 2 ≤ n)
    (f : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ) {c : ℝ} (hc : 0 ≤ c)
    (L : ConvexBody (EuclideanSpace ℝ (Fin n)))
    (A : Fin (n - 2) → ConvexBody (EuclideanSpace ℝ (Fin n))) :
    funMixedVolume f (consTail (c • L) A) = c * funMixedVolume f (consTail L A) := by
  rw [consTail_eq_update_zero hn L (c • L) A, funMixedVolume_update_smul _ _ _ hc,
    ← consTail_eq_update_zero hn L L A]

private lemma funMixedVolume_consTail_sub_eq {n : ℕ} (hn : 2 ≤ n)
    {f : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ} (hf : Continuous f)
    (A : Fin (n - 2) → ConvexBody (EuclideanSpace ℝ (Fin n)))
    {L₁ M₁ L₂ M₂ : ConvexBody (EuclideanSpace ℝ (Fin n))}
    (h : L₁.innerSupportFun - M₁.innerSupportFun = L₂.innerSupportFun - M₂.innerSupportFun) :
    funMixedVolume f (consTail L₁ A) - funMixedVolume f (consTail M₁ A) =
      funMixedVolume f (consTail L₂ A) - funMixedVolume f (consTail M₂ A) := by
  have hbody : L₁ + M₂ = L₂ + M₁ := eq_iff_forall_innerSupportFun_sphere_eq.mpr fun u ↦ by
    have hu := congrFun h u.val; simp only [Pi.sub_apply] at hu
    rw [innerSupportFun_add, innerSupportFun_add]; linarith
  have hmv := congrArg (fun X ↦ funMixedVolume f (consTail X A)) hbody
  rw [funMixedVolume_consTail_add hn hf, funMixedVolume_consTail_add hn hf] at hmv; linarith

private lemma mixedVolume_afTuple_swap {n : ℕ} (hn : 2 ≤ n)
    (K L : ConvexBody (EuclideanSpace ℝ (Fin n)))
    (A : Fin (n - 2) → ConvexBody (EuclideanSpace ℝ (Fin n))) :
    mixedVolume (afTuple K L A) = mixedVolume (afTuple L K A) := by
  let σ : Equiv.Perm (Fin n) := Equiv.swap ⟨0, by omega⟩ ⟨1, by omega⟩
  rw [← mixedVolume_comp_perm (afTuple L K A) σ]
  congr 1; funext r; rcases r with ⟨_ | _ | m, hm⟩ <;>
    simp [σ, Equiv.swap_apply_of_ne_of_ne, Fin.ext_iff, afTuple_def]

/-- **Symmetric bilinear extension of mixed volume** to `homogC2Submodule n` (`2 ≤ n`), fixing an
`(n - 2)`-tuple `A` of convex bodies in `EuclideanSpace ℝ (Fin n)`. -/
def mixedC2BilinForm {n : ℕ} (hn : 2 ≤ n)
    (A : Fin (n - 2) → ConvexBody (EuclideanSpace ℝ (Fin n))) :
    LinearMap.BilinForm ℝ (homogC2Submodule n) := by
  let E := EuclideanSpace ℝ (Fin n)
  let evalRight (f g : homogC2Submodule n) : ℝ :=
    let hdecomp := exists_isC2Plus_sub_of_mem_homogC2Submodule g.property
    funMixedVolume (homogC2RestrictSphere n f) (consTail hdecomp.choose A) -
      funMixedVolume (homogC2RestrictSphere n f) (consTail hdecomp.choose_spec.choose A)
  have heval (f g : homogC2Submodule n) (L₁ L₂ : ConvexBody E)
      (hg : g.val = L₁.innerSupportFun - L₂.innerSupportFun) :
      evalRight f g = funMixedVolume (homogC2RestrictSphere n f) (consTail L₁ A) -
        funMixedVolume (homogC2RestrictSphere n f) (consTail L₂ A) :=
    funMixedVolume_consTail_sub_eq hn (homogC2RestrictSphere n f).continuous A
      ((exists_isC2Plus_sub_of_mem_homogC2Submodule
          g.property).choose_spec.choose_spec.2.2.symm.trans hg)
  exact LinearMap.mk₂ ℝ evalRight
    (fun f₁ f₂ g ↦ by
      obtain ⟨L₁, L₂, _, _, hg⟩ := exists_isC2Plus_sub_of_mem_homogC2Submodule g.property
      have hInt (f : homogC2Submodule n) (L : ConvexBody E) :=
        continuous_integrable_sphere (mixedAreaMeasure (consTail L A))
          (homogC2RestrictSphere n f).continuous
      rw [heval (f₁ + f₂) g L₁ L₂ hg, heval f₁ g L₁ L₂ hg, heval f₂ g L₁ L₂ hg, map_add,
        FunLike.coe_add, funMixedVolume_add (hInt f₁ L₁) (hInt f₂ L₁),
        funMixedVolume_add (hInt f₁ L₂) (hInt f₂ L₂)]; ring)
    (fun c f g ↦ by
      obtain ⟨L₁, L₂, _, _, hg⟩ := exists_isC2Plus_sub_of_mem_homogC2Submodule g.property
      rw [heval (c • f) g L₁ L₂ hg, heval f g L₁ L₂ hg, map_smul, FunLike.coe_smul,
        funMixedVolume_smul, funMixedVolume_smul]; ring)
    (fun f g₁ g₂ ↦ by
      obtain ⟨L₁, M₁, _, _, hg₁⟩ := exists_isC2Plus_sub_of_mem_homogC2Submodule g₁.property
      obtain ⟨L₂, M₂, _, _, hg₂⟩ := exists_isC2Plus_sub_of_mem_homogC2Submodule g₂.property
      rw [heval f (g₁ + g₂) (L₁ + L₂) (M₁ + M₂) (by
          ext x; simp [hg₁, hg₂, innerSupportFun_add]; ring),
        heval f g₁ L₁ M₁ hg₁, heval f g₂ L₂ M₂ hg₂,
        funMixedVolume_consTail_add hn (homogC2RestrictSphere n f).continuous,
        funMixedVolume_consTail_add hn (homogC2RestrictSphere n f).continuous]; ring)
    (fun c f g ↦ by
      obtain ⟨L, M, _, _, hg⟩ := exists_isC2Plus_sub_of_mem_homogC2Submodule g.property
      rw [heval f g L M hg]
      rcases le_total 0 c with hc | hc
      · rw [heval f (c • g) (c • L) (c • M) (by
            ext x; simp [hg, innerSupportFun_smul hc]; ring),
          funMixedVolume_consTail_smul hn _ hc, funMixedVolume_consTail_smul hn _ hc]; ring
      · have hmc : 0 ≤ -c := neg_nonneg.mpr hc
        rw [heval f (c • g) ((-c) • M) ((-c) • L) (by
            ext x; simp [hg, innerSupportFun_smul hmc]; ring),
          funMixedVolume_consTail_smul hn _ hmc, funMixedVolume_consTail_smul hn _ hmc]; ring)

theorem mixedC2BilinForm_apply_right_sub {n : ℕ} (hn : 2 ≤ n)
    (A : Fin (n - 2) → ConvexBody (EuclideanSpace ℝ (Fin n)))
    (f g : homogC2Submodule n) (L₁ L₂ : ConvexBody (EuclideanSpace ℝ (Fin n)))
    (hg : g.val = L₁.innerSupportFun - L₂.innerSupportFun) :
    mixedC2BilinForm hn A f g = funMixedVolume (fun u ↦ f.val u.val) (consTail L₁ A) -
      funMixedVolume (fun u ↦ f.val u.val) (consTail L₂ A) :=
  funMixedVolume_consTail_sub_eq hn (homogC2RestrictSphere n f).continuous A
    ((exists_isC2Plus_sub_of_mem_homogC2Submodule
        g.property).choose_spec.choose_spec.2.2.symm.trans hg)

theorem mixedC2BilinForm_apply_sub_sub {n : ℕ} (hn : 2 ≤ n)
    (A : Fin (n - 2) → ConvexBody (EuclideanSpace ℝ (Fin n)))
    (f g : homogC2Submodule n) (K₁ K₂ L₁ L₂ : ConvexBody (EuclideanSpace ℝ (Fin n)))
    (hf : f.val = K₁.innerSupportFun - K₂.innerSupportFun)
    (hg : g.val = L₁.innerSupportFun - L₂.innerSupportFun) :
    mixedC2BilinForm hn A f g = mixedVolume (afTuple K₁ L₁ A) - mixedVolume (afTuple K₂ L₁ A) -
      (mixedVolume (afTuple K₁ L₂ A) - mixedVolume (afTuple K₂ L₂ A)) := by
  have hn1 : 1 ≤ n := by omega
  rw [mixedC2BilinForm_apply_right_sub hn A f g L₁ L₂ hg,
    show (fun u : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦ f.val u.val) =
      (fun u ↦ K₁.innerSupportFun u.val) - (fun u ↦ K₂.innerSupportFun u.val) from
      funext fun u ↦ congrFun hf u.val,
    funMixedVolume_sub (innerSupportFun_integrable_sphere _ K₁)
      (innerSupportFun_integrable_sphere _ K₂),
    funMixedVolume_sub (innerSupportFun_integrable_sphere _ K₁)
      (innerSupportFun_integrable_sphere _ K₂),
    funMixedVolume_innerSupportFun hn1, funMixedVolume_innerSupportFun hn1,
    funMixedVolume_innerSupportFun hn1, funMixedVolume_innerSupportFun hn1,
    consBody_consTail, consBody_consTail, consBody_consTail, consBody_consTail]

theorem mixedC2BilinForm_isSymm {n : ℕ} (hn : 2 ≤ n)
    (A : Fin (n - 2) → ConvexBody (EuclideanSpace ℝ (Fin n))) :
    (mixedC2BilinForm hn A).IsSymm := by
  refine ⟨fun f g ↦ ?_⟩
  obtain ⟨K₁, K₂, _, _, hf⟩ := exists_isC2Plus_sub_of_mem_homogC2Submodule f.property
  obtain ⟨L₁, L₂, _, _, hg⟩ := exists_isC2Plus_sub_of_mem_homogC2Submodule g.property
  rw [mixedC2BilinForm_apply_sub_sub hn A f g K₁ K₂ L₁ L₂ hf hg,
    mixedC2BilinForm_apply_sub_sub hn A g f L₁ L₂ K₁ K₂ hg hf,
    mixedVolume_afTuple_swap hn K₁ L₁ A, mixedVolume_afTuple_swap hn K₂ L₁ A,
    mixedVolume_afTuple_swap hn K₁ L₂ A, mixedVolume_afTuple_swap hn K₂ L₂ A]; ring

theorem mixedC2BilinForm_apply_right_innerSupportFun {n : ℕ} (hn : 2 ≤ n)
    (A : Fin (n - 2) → ConvexBody (EuclideanSpace ℝ (Fin n)))
    (f : homogC2Submodule n) {L : ConvexBody (EuclideanSpace ℝ (Fin n))} (hL : L.IsC2Plus) :
    mixedC2BilinForm hn A f ⟨L.innerSupportFun, hL.innerSupportFun_mem_homogC2Submodule⟩ =
      funMixedVolume (fun u ↦ f.val u.val) (consTail L A) := by
  have h0 : (0 : ConvexBody (EuclideanSpace ℝ (Fin n))).innerSupportFun = 0 := by
    ext x; simp [innerSupportFun_eq_supportFun_toDual]
  have hzero_fmv : funMixedVolume (fun u ↦ f.val u.val) (consTail 0 A) = 0 := by
    have hz := funMixedVolume_consTail_smul hn (fun u ↦ f.val u.val) le_rfl
      (0 : ConvexBody (EuclideanSpace ℝ (Fin n))) A
    rwa [show (0 : ℝ) • (0 : ConvexBody (EuclideanSpace ℝ (Fin n))) = 0 from
      SetLike.coe_injective (by simp), zero_mul] at hz
  rw [mixedC2BilinForm_apply_right_sub hn A f _ L 0 (by simp [h0]), hzero_fmv, sub_zero]

theorem mixedC2BilinForm_apply_left_innerSupportFun {n : ℕ} (hn : 2 ≤ n)
    (A : Fin (n - 2) → ConvexBody (EuclideanSpace ℝ (Fin n)))
    {K : ConvexBody (EuclideanSpace ℝ (Fin n))} (hK : K.IsC2Plus) (g : homogC2Submodule n) :
    mixedC2BilinForm hn A ⟨K.innerSupportFun, hK.innerSupportFun_mem_homogC2Submodule⟩ g =
      funMixedVolume (fun u ↦ g.val u.val) (consTail K A) := by
  rw [(mixedC2BilinForm_isSymm hn A).eq, mixedC2BilinForm_apply_right_innerSupportFun hn A g hK]

theorem mixedC2BilinForm_apply_innerSupportFun {n : ℕ} (hn : 2 ≤ n)
    (A : Fin (n - 2) → ConvexBody (EuclideanSpace ℝ (Fin n)))
    {K L : ConvexBody (EuclideanSpace ℝ (Fin n))} (hK : K.IsC2Plus) (hL : L.IsC2Plus) :
    mixedC2BilinForm hn A ⟨K.innerSupportFun, hK.innerSupportFun_mem_homogC2Submodule⟩
        ⟨L.innerSupportFun, hL.innerSupportFun_mem_homogC2Submodule⟩ =
      mixedVolume (afTuple K L A) := by
  rw [mixedC2BilinForm_apply_right_innerSupportFun hn A _ hL,
    funMixedVolume_innerSupportFun (by omega : 1 ≤ n), consBody_consTail]

theorem continuous_mixedC2BilinForm_apply {n : ℕ} (hn : 2 ≤ n) (f g : homogC2Submodule n) :
    Continuous (fun A : Fin (n - 2) → ConvexBody (EuclideanSpace ℝ (Fin n)) ↦
      mixedC2BilinForm hn A f g) := by
  obtain ⟨L₁, L₂, _, _, hg⟩ := exists_isC2Plus_sub_of_mem_homogC2Submodule g.property
  have hct (L : ConvexBody (EuclideanSpace ℝ (Fin n))) :
      Continuous (fun A : Fin (n - 2) → ConvexBody (EuclideanSpace ℝ (Fin n)) ↦ consTail L A) :=
    continuous_pi fun i ↦ by
      rcases i with ⟨_ | m, hm⟩ <;>
        [simpa [consTail_def] using continuous_const; simpa [consTail_def] using continuous_apply _]
  simp_rw [mixedC2BilinForm_apply_right_sub hn _ f g L₁ L₂ hg]
  exact ((continuous_funMixedVolume_of_continuous (homogC2RestrictSphere n f).continuous).comp
    (hct L₁)).sub ((continuous_funMixedVolume_of_continuous
      (homogC2RestrictSphere n f).continuous).comp (hct L₂))

/-! ### Concrete evaluation witnesses in `ℝ³` -/

@[simp, grind =] theorem unitBallVol_three : unitBallVol 3 = 4 / 3 * Real.pi := by
  rw [unitBallVol_eq_closedBall, Measure.real, EuclideanSpace.volume_closedBall_fin_three,
    ENNReal.ofReal_one, one_pow, one_mul, ENNReal.toReal_ofReal (by positivity)]; ring

theorem areaMeasure_two_unitBall_three_real_univ :
    (areaMeasure 2 (closedUnitBall (EuclideanSpace ℝ (Fin 3)))).real Set.univ = 4 * Real.pi := by
  rw [areaMeasure_real_univ (by decide : 1 ≤ 3) (by decide : 2 ≤ 3 - 1),
    quermassintegralMixed_unitBall, unitBallVol_three]; ring

theorem mixedC2BilinForm_unitBall_three :
    mixedC2BilinForm (by decide : 2 ≤ 3) (fun _ ↦ closedUnitBall _)
        ⟨(closedUnitBall _).innerSupportFun, unitBall_innerSupportFun_mem_homogC2Submodule 3⟩
        ⟨(closedUnitBall _).innerSupportFun, unitBall_innerSupportFun_mem_homogC2Submodule 3⟩ =
      4 / 3 * Real.pi := by
  let B := closedUnitBall (EuclideanSpace ℝ (Fin 3))
  rw [mixedC2BilinForm_apply_innerSupportFun (by decide : 2 ≤ 3) _
    (isC2Plus_closedUnitBall 3) (isC2Plus_closedUnitBall 3),
    show afTuple B B (fun _ : Fin (3 - 2) ↦ B) = fun _ : Fin 3 ↦ B from funext fun r ↦ by
      rcases r with ⟨_ | _ | m, hm⟩ <;> simp [afTuple_def],
    mixedVolume_const (by decide : 1 ≤ 3), volume_real_closedUnitBall_eq, unitBallVol_three]

end FunMixedVolumeAndBilinForm

end ConvexBody
