module

public import PaperLib.Topology.SurfaceMappingClass.CommPolygon
public import PaperLib.Topology.SurfaceMappingClass.DiskPolygon
public import PaperLib.Topology.SurfaceMappingClass.RegularPolygonEquiv
public import Mathlib.Analysis.Complex.Circle
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Topology.Maps.Basic

/-!
# Low-Genus Disk Polygon Quotients (`S²` and `T²`)

Identifies the genus-0 and genus-1 polygon quotient base cases with the standard sphere and torus:
- `TopologicalSpace.diskPolyQuotientTwoEquivSphere`:
  `DiskPolyQuotient 2 p ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1` for any fixed-point-free
  side-pairing `p : Equiv.Perm (Fin 2)`.
- `TopologicalSpace.commPolygonOneEquivTorus`:
  `CommPolygonQuotient 1 ≃ₜ Circle × Circle`.
- `TopologicalSpace.diskPolyQuotientFourEquivTorus`:
  `DiskPolyQuotient 4 (commPair 1) ≃ₜ Circle × Circle`.
-/

public section

noncomputable section

open Complex Real Set unitInterval

namespace TopologicalSpace

private lemma regularPolyVertex_eq (n : ℕ) (k : Fin n) :
    regularPolyVertex n k = Complex.exp (2 * Real.pi * Complex.I * (k.val : ℝ) / n) := rfl

private lemma regularPolygon_eq (n : ℕ) :
    regularPolygon n = convexHull ℝ (Set.range (regularPolyVertex n)) := rfl

private lemma regularPolyParam_eq (n : ℕ) [NeZero n] (i : Fin n) (t : I) :
    regularPolyParam n i t =
      (1 - (t : ℝ)) • regularPolyVertex n i + (t : ℝ) • regularPolyVertex n (i + 1) := rfl

private lemma commPolygonRel_iff (g : ℕ) [NeZero g] (x y : regularPolygon (4 * g)) :
    commPolygonRel g x y ↔
      ∃ (i : Fin (4 * g)) (t : I),
        x.val = regularPolyParam (4 * g) i t ∧
        y.val = regularPolyParam (4 * g) (commPair g i) (unitInterval.symm t) := Iff.rfl

private lemma commPolygonSetoid_r_iff (g : ℕ) [NeZero g] (x y : regularPolygon (4 * g)) :
    (commPolygonSetoid g).r x y ↔ Relation.EqvGen (commPolygonRel g) x y := Iff.rfl

/-! ### Section 2: Genus 0 — `DiskPolyQuotient 2 p ≃ₜ S²` -/

section GenusZeroSphere

private def sphereCoordY (z : Metric.closedBall (0 : ℂ) 1) : ℝ :=
  if 1 - z.val.re ^ 2 = 0 then 0
  else (2 * z.val.im ^ 2 - (1 - z.val.re ^ 2)) / Real.sqrt (1 - z.val.re ^ 2)

private def sphereCoordZ (z : Metric.closedBall (0 : ℂ) 1) : ℝ :=
  if 1 - z.val.re ^ 2 = 0 then 0
  else (2 * z.val.im * Real.sqrt (1 - z.val.re ^ 2 - z.val.im ^ 2)) / Real.sqrt (1 - z.val.re ^ 2)

private lemma sphereCoord_sq_sum (z : Metric.closedBall (0 : ℂ) 1) :
    sphereCoordY z ^ 2 + sphereCoordZ z ^ 2 = 1 - z.val.re ^ 2 := by
  have hz : z.val.re ^ 2 + z.val.im ^ 2 ≤ 1 := by
    have hnorm : ‖z.val‖ ≤ 1 := by
        simpa only [Metric.mem_closedBall, dist_zero_right] using z.property
    have hnsq := Complex.normSq_eq_norm_sq z.val
    rw [Complex.normSq_apply] at hnsq
    nlinarith [norm_nonneg z.val]
  unfold sphereCoordY sphereCoordZ
  by_cases h0 : 1 - z.val.re ^ 2 = 0
  · rw [ite_eq_left h0, ite_eq_left h0, h0]; norm_num
  · rw [ite_eq_right h0, ite_eq_right h0]
    have hs : 0 < 1 - z.val.re ^ 2 := by
      have : z.val.re ^ 2 ≤ 1 := by nlinarith
      rcases lt_or_eq_of_le (sub_nonneg.mpr this) with hlt | heq
      · exact hlt
      · exact absurd heq.symm h0
    have hrem : 0 ≤ 1 - z.val.re ^ 2 - z.val.im ^ 2 := by linarith
    rw [div_pow, div_pow, Real.sq_sqrt hs.le, ← add_div, mul_pow, Real.sq_sqrt hrem]
    field_simp [hs.ne']; ring

private lemma continuous_sphereCoordY : Continuous sphereCoordY := by
  rw [continuous_iff_continuousAt]
  intro z₀
  by_cases h0 : 1 - z₀.val.re ^ 2 = 0
  · rw [Metric.continuousAt_iff]
    intro ε hε
    have hcont_r : Continuous (fun w : Metric.closedBall (0 : ℂ) 1 ↦
        Real.sqrt (1 - w.val.re ^ 2)) :=
      Real.continuous_sqrt.comp
        (continuous_const.sub ((Complex.continuous_re.comp continuous_subtypeVal).pow 2))
    obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.mp hcont_r.continuousAt ε hε
    refine ⟨δ, hδ, fun w hw ↦ ?_⟩
    have hbound := hball hw
    rw [Real.dist_eq, h0, Real.sqrt_zero, sub_zero, abs_of_nonneg (Real.sqrt_nonneg _)] at hbound
    have hy0 : sphereCoordY z₀ = 0 := by unfold sphereCoordY; exact ite_eq_left h0
    rw [Real.dist_eq, hy0, sub_zero]
    have hsq : sphereCoordY w ^ 2 ≤ 1 - w.val.re ^ 2 := by
      have hsum := sphereCoord_sq_sum w; nlinarith [sq_nonneg (sphereCoordZ w)]
    have habs : |sphereCoordY w| ≤ Real.sqrt (1 - w.val.re ^ 2) := by
      rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt hsq
    linarith
  · have hopen : IsOpen {w : Metric.closedBall (0 : ℂ) 1 | 1 - w.val.re ^ 2 ≠ 0} :=
      isOpen_ne.preimage
        (continuous_const.sub ((Complex.continuous_re.comp continuous_subtypeVal).pow 2))
    have hmem : {w : Metric.closedBall (0 : ℂ) 1 | 1 - w.val.re ^ 2 ≠ 0} ∈ nhds z₀ :=
      hopen.mem_nhds h0
    have heq : sphereCoordY =ᶠ[nhds z₀] fun w : Metric.closedBall (0 : ℂ) 1 ↦
        (2 * w.val.im ^ 2 - (1 - w.val.re ^ 2)) / Real.sqrt (1 - w.val.re ^ 2) :=
      Filter.eventually_of_mem hmem fun w hw ↦ by unfold sphereCoordY; exact ite_eq_right hw
    refine ContinuousAt.congr ?_ heq.symm
    have hs : 0 < 1 - z₀.val.re ^ 2 := by
      have ⟨hx, _⟩ := abs_re_le_one_of_mem_closedBall z₀.property
      rcases lt_or_eq_of_le (sub_nonneg.mpr hx) with hlt | heq'
      · exact hlt
      · exact absurd heq'.symm h0
    have hden : Real.sqrt (1 - z₀.val.re ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hs).ne'
    have hre : Continuous (fun w : Metric.closedBall (0 : ℂ) 1 ↦ w.val.re) :=
      Complex.continuous_re.comp continuous_subtypeVal
    have him : Continuous (fun w : Metric.closedBall (0 : ℂ) 1 ↦ w.val.im) :=
      Complex.continuous_im.comp continuous_subtypeVal
    have hnum : Continuous (fun w : Metric.closedBall (0 : ℂ) 1 ↦
        2 * w.val.im ^ 2 - (1 - w.val.re ^ 2)) :=
      (continuous_const.mul (him.pow 2)).sub (continuous_const.sub (hre.pow 2))
    exact hnum.continuousAt.div
      (Real.continuous_sqrt.comp (continuous_const.sub (hre.pow 2))).continuousAt hden

private lemma continuous_sphereCoordZ : Continuous sphereCoordZ := by
  rw [continuous_iff_continuousAt]
  intro z₀
  by_cases h0 : 1 - z₀.val.re ^ 2 = 0
  · rw [Metric.continuousAt_iff]
    intro ε hε
    have hcont_r : Continuous (fun w : Metric.closedBall (0 : ℂ) 1 ↦
        Real.sqrt (1 - w.val.re ^ 2)) :=
      Real.continuous_sqrt.comp
        (continuous_const.sub ((Complex.continuous_re.comp continuous_subtypeVal).pow 2))
    obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.mp hcont_r.continuousAt ε hε
    refine ⟨δ, hδ, fun w hw ↦ ?_⟩
    have hbound := hball hw
    rw [Real.dist_eq, h0, Real.sqrt_zero, sub_zero, abs_of_nonneg (Real.sqrt_nonneg _)] at hbound
    have hz0 : sphereCoordZ z₀ = 0 := by unfold sphereCoordZ; exact ite_eq_left h0
    rw [Real.dist_eq, hz0, sub_zero]
    have hsq : sphereCoordZ w ^ 2 ≤ 1 - w.val.re ^ 2 := by
      have hsum := sphereCoord_sq_sum w; nlinarith [sq_nonneg (sphereCoordY w)]
    have habs : |sphereCoordZ w| ≤ Real.sqrt (1 - w.val.re ^ 2) := by
      rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt hsq
    linarith
  · have hopen : IsOpen {w : Metric.closedBall (0 : ℂ) 1 | 1 - w.val.re ^ 2 ≠ 0} :=
      isOpen_ne.preimage
        (continuous_const.sub ((Complex.continuous_re.comp continuous_subtypeVal).pow 2))
    have hmem : {w : Metric.closedBall (0 : ℂ) 1 | 1 - w.val.re ^ 2 ≠ 0} ∈ nhds z₀ :=
      hopen.mem_nhds h0
    have heq : sphereCoordZ =ᶠ[nhds z₀] fun w : Metric.closedBall (0 : ℂ) 1 ↦
        (2 * w.val.im * Real.sqrt (1 - w.val.re ^ 2 - w.val.im ^ 2)) / Real.sqrt (1 -
            w.val.re ^ 2) :=
      Filter.eventually_of_mem hmem fun w hw ↦ by unfold sphereCoordZ; exact ite_eq_right hw
    refine ContinuousAt.congr ?_ heq.symm
    have hs : 0 < 1 - z₀.val.re ^ 2 := by
      have ⟨hx, _⟩ := abs_re_le_one_of_mem_closedBall z₀.property
      rcases lt_or_eq_of_le (sub_nonneg.mpr hx) with hlt | heq'
      · exact hlt
      · exact absurd heq'.symm h0
    have hden : Real.sqrt (1 - z₀.val.re ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hs).ne'
    have hre : Continuous (fun w : Metric.closedBall (0 : ℂ) 1 ↦ w.val.re) :=
      Complex.continuous_re.comp continuous_subtypeVal
    have him : Continuous (fun w : Metric.closedBall (0 : ℂ) 1 ↦ w.val.im) :=
      Complex.continuous_im.comp continuous_subtypeVal
    have hnum : Continuous (fun w : Metric.closedBall (0 : ℂ) 1 ↦
        2 * w.val.im * Real.sqrt (1 - w.val.re ^ 2 - w.val.im ^ 2)) :=
      (continuous_const.mul him).mul
        (Real.continuous_sqrt.comp ((continuous_const.sub (hre.pow 2)).sub (him.pow 2)))
    exact hnum.continuousAt.div
      (Real.continuous_sqrt.comp (continuous_const.sub (hre.pow 2))).continuousAt hden

private def diskToSphereMap (z : Metric.closedBall (0 : ℂ) 1) :
    Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
  ⟨(WithLp.equiv 2 (Fin 3 → ℝ)).symm ![z.val.re, sphereCoordY z, sphereCoordZ z], by
    rw [Metric.mem_sphere, dist_zero_right, EuclideanSpace.norm_eq]
    simp only [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs,
      WithLp.equiv_symm_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.tail_cons, Matrix.head_cons]
    have hsum := sphereCoord_sq_sum z
    have h1 : z.val.re ^ 2 + sphereCoordY z ^ 2 + sphereCoordZ z ^ 2 = 1 := by linarith
    rw [h1, Real.sqrt_one]⟩

private lemma diskToSphereMap_continuous : Continuous diskToSphereMap := by
  refine Continuous.subtype_mk ?_ _
  have hpi : Continuous (fun z : Metric.closedBall (0 : ℂ) 1 ↦
      ![z.val.re, sphereCoordY z, sphereCoordZ z]) := by
    rw [continuous_pi_iff]
    intro i
    fin_cases i
    · exact Complex.continuous_re.comp continuous_subtypeVal
    · exact continuous_sphereCoordY
    · exact continuous_sphereCoordZ
  exact (EuclideanSpace.equiv (Fin 3) ℝ).symm.continuous.comp hpi

private lemma diskToSphereMap_surjective : Function.Surjective diskToSphereMap := fun v ↦ by
  have hv_norm : ‖v.val‖ = 1 := by simpa only [Metric.mem_sphere, dist_zero_right] using v.property
  have hv_sq : v.val 0 ^ 2 + v.val 1 ^ 2 + v.val 2 ^ 2 = 1 := by
    have h := congrArg (· ^ 2) hv_norm
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
      Fin.sum_univ_three] at h
    simpa only [Real.norm_eq_abs, sq_abs, one_pow] using h
  set x := v.val 0
  set y := v.val 1
  set z := v.val 2
  by_cases h0 : 1 - x ^ 2 = 0
  · have hyz : y = 0 ∧ z = 0 := by
      constructor <;> nlinarith [sq_nonneg y, sq_nonneg z]
    let w : Metric.closedBall (0 : ℂ) 1 := ⟨⟨x, 0⟩, by
      rw [Metric.mem_closedBall, dist_zero_right]
      have hnsq : ‖(⟨x, 0⟩ : ℂ)‖ ^ 2 = 1 := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; dsimp; nlinarith
      nlinarith [norm_nonneg (⟨x, 0⟩ : ℂ)]⟩
    refine ⟨w, Subtype.ext (PiLp.ext fun i ↦ ?_)⟩
    change (![w.val.re, sphereCoordY w, sphereCoordZ w] : Fin 3 → ℝ) i = v.val i
    have hY : sphereCoordY w = 0 := by unfold sphereCoordY; exact ite_eq_left h0
    have hZ : sphereCoordZ w = 0 := by unfold sphereCoordZ; exact ite_eq_left h0
    fin_cases i
    · rfl
    · exact hY.trans hyz.1.symm
    · exact hZ.trans hyz.2.symm
  · have hs : 0 < 1 - x ^ 2 := by
      have : 0 ≤ 1 - x ^ 2 := by nlinarith [sq_nonneg y, sq_nonneg z]
      exact lt_of_le_of_ne this (Ne.symm h0)
    set sq := Real.sqrt (1 - x ^ 2)
    have hsq_pos : 0 < sq := Real.sqrt_pos.mpr hs
    have hy_sq : y ^ 2 ≤ 1 - x ^ 2 := by nlinarith [sq_nonneg z]
    have hy_abs : |y| ≤ sq := by rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt hy_sq
    have hplus : 0 ≤ (1 - x ^ 2 + y * sq) / 2 := by
      have h1 : -(sq * sq) ≤ y * sq := by
        have := (abs_le.mp hy_abs).1; nlinarith
      have hsq2 : sq * sq = 1 - x ^ 2 := Real.mul_self_sqrt hs.le
      linarith
    have hminus : 0 ≤ (1 - x ^ 2 - y * sq) / 2 := by
      have h1 : y * sq ≤ sq * sq := by
        have := (abs_le.mp hy_abs).2; nlinarith
      have hsq2 : sq * sq = 1 - x ^ 2 := Real.mul_self_sqrt hs.le
      linarith
    let u₀ : ℝ := Real.sqrt ((1 - x ^ 2 + y * sq) / 2)
    let u : ℝ := if 0 ≤ z then u₀ else -u₀
    have hu_sq : u ^ 2 = (1 - x ^ 2 + y * sq) / 2 := by
      dsimp only [u]; split_ifs
      · exact Real.sq_sqrt hplus
      · rw [neg_sq]; exact Real.sq_sqrt hplus
    have hmem : (⟨x, u⟩ : ℂ) ∈ Metric.closedBall (0 : ℂ) 1 := by
      rw [Metric.mem_closedBall, dist_zero_right]
      have hnsq : ‖(⟨x, u⟩ : ℂ)‖ ^ 2 ≤ 1 := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; dsimp; nlinarith
      nlinarith [norm_nonneg (⟨x, u⟩ : ℂ)]
    let w : Metric.closedBall (0 : ℂ) 1 := ⟨⟨x, u⟩, hmem⟩
    refine ⟨w, Subtype.ext (PiLp.ext fun i ↦ ?_)⟩
    change (![w.val.re, sphereCoordY w, sphereCoordZ w] : Fin 3 → ℝ) i = v.val i
    have hY : sphereCoordY w = y := by
      unfold sphereCoordY; rw [ite_eq_right h0]
      change (2 * u ^ 2 - (1 - x ^ 2)) / sq = y
      rw [hu_sq]; field_simp [hsq_pos.ne']; ring
    have hZ : sphereCoordZ w = z := by
      unfold sphereCoordZ; rw [ite_eq_right h0]
      change (2 * u * Real.sqrt (1 - x ^ 2 - u ^ 2)) / sq = z
      have hrem : 1 - x ^ 2 - u ^ 2 = (1 - x ^ 2 - y * sq) / 2 := by linarith
      have hprod : (2 * u₀ * Real.sqrt (1 - x ^ 2 - u ^ 2)) ^ 2 = (sq * z) ^ 2 := by
        rw [mul_pow, mul_pow, Real.sq_sqrt hplus, hrem, Real.sq_sqrt hminus]
        have hsq2 : sq ^ 2 = 1 - x ^ 2 := Real.sq_sqrt hs.le
        have hz2 : z ^ 2 = 1 - x ^ 2 - y ^ 2 := by linarith
        nlinarith
      have hnn_lhs : 0 ≤ 2 * u₀ * Real.sqrt (1 - x ^ 2 - u ^ 2) := by positivity
      by_cases hz : 0 ≤ z
      · have hu1 : u = u₀ := by dsimp only [u]; exact ite_eq_left hz
        have hnn_rhs : 0 ≤ sq * z := mul_nonneg hsq_pos.le hz
        have hEq : 2 * u₀ * Real.sqrt (1 - x ^ 2 - u ^ 2) = sq * z := by nlinarith
        rw [show 2 * u * Real.sqrt (1 - x ^ 2 - u ^ 2) = 2 * u₀ * Real.sqrt (1 - x ^ 2 - u ^ 2)
          by rw [hu1], hEq, mul_div_cancel_left₀ _ hsq_pos.ne']
      · push Not at hz
        have hu1 : u = -u₀ := by dsimp only [u]; exact ite_eq_right (not_le.mpr hz)
        have hnn_rhs : 0 ≤ -(sq * z) := by nlinarith
        have hEq : 2 * u₀ * Real.sqrt (1 - x ^ 2 - u ^ 2) = -(sq * z) := by nlinarith
        have hEq' : 2 * (-u₀) * Real.sqrt (1 - x ^ 2 - u ^ 2) = sq * z := by linarith
        rw [show 2 * u * Real.sqrt (1 - x ^ 2 - u ^ 2) =
          2 * (-u₀) * Real.sqrt (1 - x ^ 2 - u ^ 2) by rw [hu1], hEq',
          mul_div_cancel_left₀ _ hsq_pos.ne']
    fin_cases i
    · rfl
    · exact hY
    · exact hZ

/-- Genus-0 classification base case: the 2-gon disk quotient with any fixed-point-free pairing is
homeomorphic to the unit 2-sphere `Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1`. -/
def diskPolyQuotientTwoEquivSphere (p : Equiv.Perm (Fin 2)) (hne : ∀ i, p i ≠ i) :
    DiskPolyQuotient 2 p ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 := by
  have hp0 : p 0 = 1 := by
    have hlt := (p 0).isLt
    have hne0 : (p 0).val ≠ 0 := fun h ↦ hne 0 (Fin.ext h)
    exact Fin.ext (by omega)
  have hp1 : p 1 = 0 := by
    have hlt := (p 1).isLt
    have hne1 : (p 1).val ≠ 1 := fun h ↦ hne 1 (Fin.ext (by simpa using h))
    exact Fin.ext (by omega)
  have _ : CompactSpace (Metric.closedBall (0 : ℂ) 1) :=
    isCompact_iff_compactSpace.mp (isCompact_closedBall 0 1)
  have hq : Topology.IsQuotientMap diskToSphereMap :=
    Topology.IsQuotientMap.of_surjective_continuous
      diskToSphereMap_surjective diskToSphereMap_continuous
  have hconj : ∀ t : I, diskArc 2 1 (unitInterval.symm t) =
      starRingEnd ℂ (diskArc 2 0 t) := fun t ↦ by
    rw [diskArc_def, diskArc_def, unitInterval.coe_symm_eq]
    have h0 : 2 * ↑Real.pi * Complex.I * ((((0 : Fin 2).val : ℝ) : ℂ) + (t : ℝ)) / (2 : ℕ) =
        ((Real.pi * (t : ℝ) : ℝ) : ℂ) * Complex.I := by
      rw [Fin.val_zero]; push_cast; ring
    have h1 : 2 * ↑Real.pi * Complex.I *
        ((((1 : Fin 2).val : ℝ) : ℂ) + ((1 - (t : ℝ) : ℝ) : ℂ)) / (2 : ℕ) =
        ((2 * Real.pi - Real.pi * (t : ℝ) : ℝ) : ℂ) * Complex.I := by
      have hv1 : (1 : Fin 2).val = 1 := rfl
      rw [hv1]; push_cast; ring
    rw [h0, h1]
    apply Complex.ext
    · rw [Complex.conj_re, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_re,
        Real.cos_two_pi_sub]
    · rw [Complex.conj_im, Complex.exp_ofReal_mul_I_im, Complex.exp_ofReal_mul_I_im,
        Real.sin_two_pi_sub]
  refine homeomorphOfIsQuotientMap
    (isQuotientMap_quotient_mk' (s := diskPolySetoid 2 p)) hq fun z₁ z₂ ↦ ?_
  let _ := diskPolySetoid 2 p
  change Quotient.mk' z₁ = Quotient.mk' z₂ ↔ _
  rw [Quotient.eq', diskPolySetoid_r]
  constructor
  · intro heqv
    induction heqv with
    | refl _ => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂
    | rel a b hrel =>
      obtain ⟨i, t, ha, hb⟩ := (diskPolyRel_iff 2 p a b).mp hrel
      have hconj_ab : b.val = starRingEnd ℂ a.val ∧ a.val.re ^ 2 + a.val.im ^ 2 = 1 := by
        have hnorm1 : ∀ (k : Fin 2) (s : I),
            (diskArc 2 k s).re ^ 2 + (diskArc 2 k s).im ^ 2 = 1 := fun k s ↦ by
          have hn := norm_diskArc 2 k s
          have hnsq := Complex.normSq_eq_norm_sq (diskArc 2 k s)
          rw [Complex.normSq_apply, hn, one_pow] at hnsq; linarith
        fin_cases i
        · change a.val = diskArc 2 0 t at ha
          change b.val = diskArc 2 (p 0) (unitInterval.symm t) at hb
          rw [hp0] at hb
          exact ⟨hb.trans ((hconj t).trans (congrArg _ ha.symm)), ha ▸ hnorm1 0 t⟩
        · change a.val = diskArc 2 1 t at ha
          change b.val = diskArc 2 (p 1) (unitInterval.symm t) at hb
          rw [hp1] at hb
          have hc := congrArg (starRingEnd ℂ) (hconj (unitInterval.symm t))
          simp only [unitInterval.symm_symm, RingHomCompTriple.comp_apply,
            RingHom.id_apply] at hc
          exact ⟨hb.trans (hc.symm.trans (congrArg _ ha.symm)), ha ▸ hnorm1 1 t⟩
      apply Subtype.ext; apply PiLp.ext; intro idx
      change (![a.val.re, sphereCoordY a, sphereCoordZ a] : Fin 3 → ℝ) idx =
        (![b.val.re, sphereCoordY b, sphereCoordZ b] : Fin 3 → ℝ) idx
      have hre : b.val.re = a.val.re := by rw [hconj_ab.1, Complex.conj_re]
      have him : b.val.im = -a.val.im := by rw [hconj_ab.1, Complex.conj_im]
      fin_cases idx
      · exact hre.symm
      · change sphereCoordY a = sphereCoordY b
        unfold sphereCoordY; simp only [hre, him, neg_sq]
      · change sphereCoordZ a = sphereCoordZ b
        unfold sphereCoordZ
        have hza : 1 - a.val.re ^ 2 - a.val.im ^ 2 = 0 := by linarith [hconj_ab.2]
        have hzb : 1 - b.val.re ^ 2 - b.val.im ^ 2 = 0 := by rw [hre, him, neg_sq]; exact hza
        simp only [hza, hzb, Real.sqrt_zero, mul_zero, zero_div, ite_self]
  · intro heq
    have hvec : ∀ i : Fin 3, (diskToSphereMap z₁).val i = (diskToSphereMap z₂).val i := fun i ↦
      congrArg (fun v : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦ v.val i) heq
    have hre : z₁.val.re = z₂.val.re := hvec 0
    have hY : sphereCoordY z₁ = sphereCoordY z₂ := hvec 1
    have hZ : sphereCoordZ z₁ = sphereCoordZ z₂ := hvec 2
    have hnorm_le : ∀ z : Metric.closedBall (0 : ℂ) 1, z.val.re ^ 2 + z.val.im ^ 2 ≤ 1 := fun z ↦ by
      have hn : ‖z.val‖ ≤ 1 := by
          simpa only [Metric.mem_closedBall, dist_zero_right] using z.property
      have hnsq := Complex.normSq_eq_norm_sq z.val
      rw [Complex.normSq_apply] at hnsq; nlinarith [norm_nonneg z.val]
    by_cases h0 : 1 - z₁.val.re ^ 2 = 0
    · have him1 : z₁.val.im = 0 := by nlinarith [hnorm_le z₁]
      have him2 : z₂.val.im = 0 := by have := hnorm_le z₂; rw [← hre] at this; nlinarith
      rw [show z₁ = z₂ from Subtype.ext (Complex.ext hre (him1.trans him2.symm))]
      exact Relation.EqvGen.refl _
    · have hs : 0 < 1 - z₁.val.re ^ 2 := by
        have : 0 ≤ 1 - z₁.val.re ^ 2 := by nlinarith [hnorm_le z₁]
        exact lt_of_le_of_ne this (Ne.symm h0)
      have hsq_pos : 0 < Real.sqrt (1 - z₁.val.re ^ 2) := Real.sqrt_pos.mpr hs
      unfold sphereCoordY at hY; rw [ite_eq_right h0, ← hre, ite_eq_right h0] at hY
      have hy_sq : z₁.val.im ^ 2 = z₂.val.im ^ 2 := by
        have := (div_left_inj₀ hsq_pos.ne').mp hY; linarith
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp hy_sq with him | him_neg
      · rw [show z₁ = z₂ from Subtype.ext (Complex.ext hre him)]
        exact Relation.EqvGen.refl _
      · unfold sphereCoordZ at hZ; rw [ite_eq_right h0, ← hre, ite_eq_right h0] at hZ
        have hZ' := (div_left_inj₀ hsq_pos.ne').mp hZ
        have him2_neg : z₂.val.im = -z₁.val.im := by linarith
        rw [him2_neg, neg_sq] at hZ'
        have hprod0 : z₁.val.im * Real.sqrt (1 - z₁.val.re ^ 2 - z₁.val.im ^ 2) = 0 := by linarith
        rcases mul_eq_zero.mp hprod0 with him0 | hrad0
        · have him2 : z₂.val.im = 0 := by linarith
          rw [show z₁ = z₂ from Subtype.ext (Complex.ext hre (him0.trans him2.symm))]
          exact Relation.EqvGen.refl _
        · have hrem0 : 1 - z₁.val.re ^ 2 - z₁.val.im ^ 2 = 0 := by
            have hrem_nn : 0 ≤ 1 - z₁.val.re ^ 2 - z₁.val.im ^ 2 := by linarith [hnorm_le z₁]
            have := congrArg (· ^ 2) hrad0
            rw [Real.sq_sqrt hrem_nn, zero_pow two_ne_zero] at this
            exact this
          have hx_abs : z₁.val.re ∈ Set.Icc (-1 : ℝ) 1 :=
            abs_le.mp (by rw [← sq_le_one_iff_abs_le_one]; linarith [sq_nonneg z₁.val.im])
          let t : I := ⟨Real.arccos z₁.val.re / Real.pi,
            div_nonneg (Real.arccos_nonneg _) Real.pi_pos.le,
            (div_le_one Real.pi_pos).mpr (Real.arccos_le_pi _)⟩
          have harc0 : diskArc 2 0 t = ⟨z₁.val.re, Real.sqrt (1 - z₁.val.re ^ 2)⟩ := by
            rw [diskArc_def]
            have harg : 2 * ↑Real.pi * Complex.I *
                ((((0 : Fin 2).val : ℝ) : ℂ) + (t : ℝ)) / (2 : ℕ) =
                (Real.arccos z₁.val.re : ℂ) * Complex.I := by
              dsimp only [t]; rw [Fin.val_zero]; push_cast
              have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
              field_simp [hpi]; ring
            rw [harg]; apply Complex.ext
            · rw [Complex.exp_ofReal_mul_I_re]; exact Real.cos_arccos hx_abs.1 hx_abs.2
            · rw [Complex.exp_ofReal_mul_I_im, Real.sin_arccos]
          have harc1 : diskArc 2 1 (unitInterval.symm t) =
              ⟨z₁.val.re, -Real.sqrt (1 - z₁.val.re ^ 2)⟩ := by
            rw [hconj t, harc0]; apply Complex.ext <;> simp
          have him_eq : |z₁.val.im| = Real.sqrt (1 - z₁.val.re ^ 2) := by
            rw [← Real.sqrt_sq_eq_abs]; congr 1; linarith
          by_cases hy1 : 0 ≤ z₁.val.im
          · have h1 : z₁.val = diskArc 2 0 t := by
              rw [harc0]; apply Complex.ext; · rfl
              · rw [← abs_of_nonneg hy1]; exact him_eq
            have h2 : z₂.val = diskArc 2 1 (unitInterval.symm t) := by
              rw [harc1]; apply Complex.ext; · exact hre.symm
              · change z₂.val.im = -Real.sqrt (1 - z₁.val.re ^ 2)
                rw [him2_neg, ← abs_of_nonneg hy1, him_eq]
            exact Relation.EqvGen.rel _ _ ((diskPolyRel_iff 2 p z₁ z₂).mpr ⟨0, t, h1, hp0 ▸ h2⟩)
          · push Not at hy1
            have h1 : z₁.val = diskArc 2 1 (unitInterval.symm t) := by
              rw [harc1]; apply Complex.ext; · rfl
              · have := abs_of_neg hy1; linarith
            have h2 : z₂.val = diskArc 2 0 t := by
              rw [harc0]; apply Complex.ext; · exact hre.symm
              · have := abs_of_neg hy1; linarith
            exact (Relation.EqvGen.rel _ _
              ((diskPolyRel_iff 2 p z₂ z₁).mpr ⟨0, t, h2, hp0 ▸ h1⟩)).symm

end GenusZeroSphere

/-! ### Section 3: Genus 1 — `CommPolygonQuotient 1 ≃ₜ Circle × Circle` -/

section GenusOneTorus

private lemma regularPolyVertex_four_zero : regularPolyVertex 4 0 = 1 := by
  rw [regularPolyVertex_eq]; simp

private lemma regularPolyVertex_four_one : regularPolyVertex 4 1 = Complex.I := by
  rw [regularPolyVertex_eq]
  have hv1 : (1 : Fin 4).val = 1 := rfl
  have harg : 2 * ↑Real.pi * Complex.I * (((1 : Fin 4).val : ℝ) : ℂ) / (4 : ℕ) =
      ((Real.pi / 2 : ℝ) : ℂ) * Complex.I := by rw [hv1]; push_cast; ring
  rw [harg, Complex.exp_ofReal_mul_I]
  simp [Real.cos_pi_div_two, Real.sin_pi_div_two]

private lemma regularPolyVertex_four_two : regularPolyVertex 4 2 = -1 := by
  rw [regularPolyVertex_eq]
  have hv2 : (2 : Fin 4).val = 2 := rfl
  have harg : 2 * ↑Real.pi * Complex.I * (((2 : Fin 4).val : ℝ) : ℂ) / (4 : ℕ) =
      (Real.pi : ℂ) * Complex.I := by rw [hv2]; push_cast; ring
  rw [harg, Complex.exp_pi_mul_I]

private lemma regularPolyVertex_four_three : regularPolyVertex 4 3 = -Complex.I := by
  rw [regularPolyVertex_eq]
  have hv3 : (3 : Fin 4).val = 3 := rfl
  have harg : 2 * ↑Real.pi * Complex.I * (((3 : Fin 4).val : ℝ) : ℂ) / (4 : ℕ) =
      ((3 * Real.pi / 2 : ℝ) : ℂ) * Complex.I := by rw [hv3]; push_cast; ring
  rw [harg, Complex.exp_ofReal_mul_I]
  have hcos : Real.cos (3 * Real.pi / 2) = 0 := by
    rw [show 3 * Real.pi / 2 = Real.pi / 2 + Real.pi by ring, Real.cos_add_pi,
      Real.cos_pi_div_two, neg_zero]
  have hsin : Real.sin (3 * Real.pi / 2) = -1 := by
    rw [show 3 * Real.pi / 2 = Real.pi / 2 + Real.pi by ring, Real.sin_add_pi,
      Real.sin_pi_div_two]
  simp [hcos, hsin]

private lemma mem_regularPolygon_four_bounds {z : ℂ} (hz : z ∈ regularPolygon 4) :
    -1 ≤ z.re + z.im ∧ z.re + z.im ≤ 1 ∧ -1 ≤ z.re - z.im ∧ z.re - z.im ≤ 1 := by
  let S : Set ℂ := {w : ℂ | -1 ≤ w.re + w.im ∧ w.re + w.im ≤ 1 ∧
    -1 ≤ w.re - w.im ∧ w.re - w.im ≤ 1}
  have hconv : Convex ℝ S := fun w₁ hw₁ w₂ hw₂ a b ha hb hab ↦ by
    rcases hw₁ with ⟨h1a, h1b, h1c, h1d⟩; rcases hw₂ with ⟨h2a, h2b, h2c, h2d⟩
    refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [Complex.add_re, Complex.add_im, Complex.real_smul,
      Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
      add_zero] <;> nlinarith
  have hsub : Set.range (regularPolyVertex 4) ⊆ S := by
    rintro _ ⟨k, rfl⟩
    fin_cases k
    · change regularPolyVertex 4 0 ∈ S
      rw [regularPolyVertex_four_zero]; refine ⟨?_, ?_, ?_, ?_⟩ <;> norm_num
    · change regularPolyVertex 4 1 ∈ S
      rw [regularPolyVertex_four_one]; refine ⟨?_, ?_, ?_, ?_⟩ <;> norm_num
    · change regularPolyVertex 4 2 ∈ S
      rw [regularPolyVertex_four_two]; refine ⟨?_, ?_, ?_, ?_⟩ <;> norm_num
    · change regularPolyVertex 4 3 ∈ S
      rw [regularPolyVertex_four_three]; refine ⟨?_, ?_, ?_, ?_⟩ <;> norm_num
  rw [regularPolygon_eq] at hz
  exact convexHull_min hsub hconv hz

private def diamondHomeoSquare : regularPolygon 4 ≃ₜ I × I where
  toFun z :=
    let h := mem_regularPolygon_four_bounds z.property
    (⟨(1 - z.val.re + z.val.im) / 2, by linarith, by linarith⟩,
     ⟨(1 - z.val.re - z.val.im) / 2, by linarith, by linarith⟩)
  invFun uv :=
    ⟨⟨1 - (uv.1 : ℝ) - (uv.2 : ℝ), (uv.1 : ℝ) - (uv.2 : ℝ)⟩, by
      have hconv : Convex ℝ (regularPolygon 4) := by
        rw [regularPolygon_eq]; exact convex_convexHull ℝ _
      have hv0 : (1 : ℂ) ∈ regularPolygon 4 :=
        regularPolyVertex_four_zero ▸ regularPolyVertex_mem_regularPolygon 4 0
      have hv1 : Complex.I ∈ regularPolygon 4 :=
        regularPolyVertex_four_one ▸ regularPolyVertex_mem_regularPolygon 4 1
      have hv2 : (-1 : ℂ) ∈ regularPolygon 4 :=
        regularPolyVertex_four_two ▸ regularPolyVertex_mem_regularPolygon 4 2
      have hv3 : (-Complex.I : ℂ) ∈ regularPolygon 4 :=
        regularPolyVertex_four_three ▸ regularPolyVertex_mem_regularPolygon 4 3
      have hz0 : (1 - (uv.1 : ℝ)) • (1 : ℂ) + (uv.1 : ℝ) • Complex.I ∈ regularPolygon 4 :=
        hconv hv0 hv1 (sub_nonneg.mpr uv.1.property.2) uv.1.property.1 (sub_add_cancel _ _)
      have hz1 : (1 - (uv.1 : ℝ)) • (-Complex.I) + (uv.1 : ℝ) • (-1 : ℂ) ∈ regularPolygon 4 :=
        hconv hv3 hv2 (sub_nonneg.mpr uv.1.property.2) uv.1.property.1 (sub_add_cancel _ _)
      have hcomb := hconv hz0 hz1 (sub_nonneg.mpr uv.2.property.2) uv.2.property.1
          (sub_add_cancel _ _)
      convert hcomb using 1
      apply Complex.ext <;> simp [Complex.real_smul] <;> ring⟩
  left_inv z := Subtype.ext (Complex.ext (by dsimp; ring) (by dsimp; ring))
  right_inv uv := Prod.ext (Subtype.ext (by dsimp; ring)) (Subtype.ext (by dsimp; ring))
  continuous_toFun := by
    have hre : Continuous (fun z : regularPolygon 4 ↦ z.val.re) :=
      Complex.continuous_re.comp continuous_subtypeVal
    have him : Continuous (fun z : regularPolygon 4 ↦ z.val.im) :=
      Complex.continuous_im.comp continuous_subtypeVal
    exact Continuous.prodMk
      (Continuous.subtype_mk (((continuous_const.sub hre).add him).div_const 2) _)
      (Continuous.subtype_mk (((continuous_const.sub hre).sub him).div_const 2) _)
  continuous_invFun := by
    refine Continuous.subtype_mk ?_ _
    have hu : Continuous (fun uv : I × I ↦ (uv.1 : ℝ)) := continuous_subtypeVal.comp continuous_fst
    have hv : Continuous (fun uv : I × I ↦ (uv.2 : ℝ)) := continuous_subtypeVal.comp continuous_snd
    have hc : Continuous (fun uv : I × I ↦
        ((1 - (uv.1 : ℝ) - (uv.2 : ℝ) : ℝ) : ℂ) +
        (((uv.1 : ℝ) - (uv.2 : ℝ) : ℝ) : ℂ) * Complex.I) :=
      (Complex.continuous_ofReal.comp ((continuous_const.sub hu).sub hv)).add
        ((Complex.continuous_ofReal.comp (hu.sub hv)).mul continuous_const)
    have hfun : (fun uv : I × I ↦
        (⟨1 - (uv.1 : ℝ) - (uv.2 : ℝ), (uv.1 : ℝ) - (uv.2 : ℝ)⟩ : ℂ)) =
        fun uv : I × I ↦ ((1 - (uv.1 : ℝ) - (uv.2 : ℝ) : ℝ) : ℂ) +
          (((uv.1 : ℝ) - (uv.2 : ℝ) : ℝ) : ℂ) * Complex.I := by
      funext uv; apply Complex.ext <;> simp
    rw [hfun]; exact hc

private lemma diamondHomeoSquare_symm_side0 (t : I) :
    (diamondHomeoSquare.symm (t, 0)).val = regularPolyParam 4 0 t := by
  rw [regularPolyParam_eq]
  have h01 : (0 : Fin 4) + 1 = 1 := rfl
  rw [h01, regularPolyVertex_four_zero, regularPolyVertex_four_one]
  apply Complex.ext <;> simp [diamondHomeoSquare, Complex.real_smul]

private lemma diamondHomeoSquare_symm_side1 (t : I) :
    (diamondHomeoSquare.symm (1, t)).val = regularPolyParam 4 1 t := by
  rw [regularPolyParam_eq]
  have h12 : (1 : Fin 4) + 1 = 2 := rfl
  rw [h12, regularPolyVertex_four_one, regularPolyVertex_four_two]
  apply Complex.ext <;> simp [diamondHomeoSquare, Complex.real_smul]

private lemma diamondHomeoSquare_symm_side2 (t : I) :
    (diamondHomeoSquare.symm (unitInterval.symm t, 1)).val = regularPolyParam 4 2 t := by
  rw [regularPolyParam_eq]
  have h23 : (2 : Fin 4) + 1 = 3 := rfl
  rw [h23, regularPolyVertex_four_two, regularPolyVertex_four_three]
  apply Complex.ext <;>
    simp [diamondHomeoSquare, Complex.real_smul, unitInterval.coe_symm_eq]

private lemma diamondHomeoSquare_symm_side3 (t : I) :
    (diamondHomeoSquare.symm (0, unitInterval.symm t)).val = regularPolyParam 4 3 t := by
  rw [regularPolyParam_eq]
  have h30 : (3 : Fin 4) + 1 = 0 := rfl
  rw [h30, regularPolyVertex_four_three, regularPolyVertex_four_zero]
  apply Complex.ext <;>
    simp [diamondHomeoSquare, Complex.real_smul, unitInterval.coe_symm_eq]

/-- Genus-1 equivalence: the regular 4-gon commutator quotient `CommPolygonQuotient 1` is
homeomorphic to the standard 2-torus `Circle × Circle`. -/
def commPolygonOneEquivTorus : CommPolygonQuotient 1 ≃ₜ Circle × Circle := by
  let q : regularPolygon 4 → Circle × Circle := fun z ↦
    (Circle.exp (2 * Real.pi * (diamondHomeoSquare z).1),
     Circle.exp (2 * Real.pi * (diamondHomeoSquare z).2))
  have hq_cont : Continuous q := by
    have h1 : Continuous (fun z : regularPolygon 4 ↦ ((diamondHomeoSquare z).1 : ℝ)) :=
      continuous_subtypeVal.comp (continuous_fst.comp diamondHomeoSquare.continuous)
    have h2 : Continuous (fun z : regularPolygon 4 ↦ ((diamondHomeoSquare z).2 : ℝ)) :=
      continuous_subtypeVal.comp (continuous_snd.comp diamondHomeoSquare.continuous)
    exact Continuous.prodMk
      (Circle.exp.continuous.comp (continuous_const.mul h1))
      (Circle.exp.continuous.comp (continuous_const.mul h2))
  have hcircle_surj : ∀ c : Circle, ∃ u : I, Circle.exp (2 * Real.pi * (u : ℝ)) = c := fun c ↦ by
    obtain ⟨θ, hθ⟩ := Circle.exp_surjective c
    let x : ℝ := θ / (2 * Real.pi)
    let u : I := ⟨Int.fract x, Int.fract_nonneg x, (Int.fract_lt_one x).le⟩
    refine ⟨u, ?_⟩
    rw [← hθ, Circle.exp_eq_exp]
    refine ⟨-⌊x⌋, ?_⟩
    have hfract : (u : ℝ) = x - (⌊x⌋ : ℝ) := rfl
    rw [hfract]; dsimp only [x]
    have h2pi : 2 * Real.pi ≠ 0 := by positivity [Real.pi_pos]
    field_simp [h2pi]; push_cast; ring
  have hq_surj : Function.Surjective q := fun ⟨c₁, c₂⟩ ↦ by
    obtain ⟨u, hu⟩ := hcircle_surj c₁
    obtain ⟨v, hv⟩ := hcircle_surj c₂
    refine ⟨diamondHomeoSquare.symm (u, v), ?_⟩
    simp only [q, Homeomorph.apply_symm_apply, hu, hv]
  have _ : CompactSpace (regularPolygon 4) :=
    isCompact_iff_compactSpace.mp (isCompact_regularPolygon 4)
  have hq : Topology.IsQuotientMap q :=
    Topology.IsQuotientMap.of_surjective_continuous hq_surj hq_cont
  have hI_eq : ∀ u₁ u₂ : I, Circle.exp (2 * Real.pi * (u₁ : ℝ)) =
      Circle.exp (2 * Real.pi * (u₂ : ℝ)) ↔
      u₁ = u₂ ∨ (u₁ = 0 ∧ u₂ = 1) ∨ (u₁ = 1 ∧ u₂ = 0) := fun u₁ u₂ ↦ by
    constructor
    · intro h
      obtain ⟨k, hk⟩ := Circle.exp_eq_exp.mp h
      have hdiff : (u₁ : ℝ) = (u₂ : ℝ) + (k : ℝ) := by
        have h2pi : 2 * Real.pi ≠ 0 := by positivity [Real.pi_pos]
        have : 2 * Real.pi * ((u₁ : ℝ) - (u₂ : ℝ) - (k : ℝ)) = 0 := by linarith
        rcases mul_eq_zero.mp this with h0 | h0
        · exact absurd h0 h2pi
        · linarith
      have hk_ge : (-1 : ℤ) ≤ k := by
        have : (-2 : ℤ) < k := by
            exact_mod_cast (by linarith [u₁.property.1, u₂.property.2] : (-2 : ℝ) < (k : ℝ))
        omega
      have hk_le : k ≤ 1 := by
        have : k < (2 : ℤ) := by
            exact_mod_cast (by linarith [u₁.property.2, u₂.property.1] : (k : ℝ) < 2)
        omega
      have hk_cases : k = -1 ∨ k = 0 ∨ k = 1 := by omega
      rcases hk_cases with rfl | rfl | rfl
      · push_cast at hdiff
        right; left; constructor <;> apply Subtype.ext
        · rw [Set.Icc.coe_zero]; linarith [u₁.property.1, u₂.property.2]
        · rw [Set.Icc.coe_one]; linarith [u₁.property.1, u₂.property.2]
      · left; exact Subtype.ext (by push_cast at hdiff; linarith)
      · push_cast at hdiff
        right; right; constructor <;> apply Subtype.ext
        · rw [Set.Icc.coe_one]; linarith [u₁.property.2, u₂.property.1]
        · rw [Set.Icc.coe_zero]; linarith [u₁.property.2, u₂.property.1]
    · rintro (rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · rfl
      · rw [Circle.exp_eq_exp]; exact ⟨-1, by simp⟩
      · rw [Circle.exp_eq_exp]; exact ⟨1, by simp⟩
  have hstep_v : ∀ u : I, Relation.EqvGen (commPolygonRel 1)
      (diamondHomeoSquare.symm (u, 0)) (diamondHomeoSquare.symm (u, 1)) := fun u ↦ by
    refine Relation.EqvGen.rel _ _ ((commPolygonRel_iff 1 _ _).mpr ⟨0, u, ?_, ?_⟩)
    · exact diamondHomeoSquare_symm_side0 u
    · have hc0 : commPair 1 0 = 2 := Fin.ext (by rw [commPair_val]; decide)
      rw [hc0, ← diamondHomeoSquare_symm_side2 (unitInterval.symm u), unitInterval.symm_symm]
  have hstep_u : ∀ v : I, Relation.EqvGen (commPolygonRel 1)
      (diamondHomeoSquare.symm (1, v)) (diamondHomeoSquare.symm (0, v)) := fun v ↦ by
    refine Relation.EqvGen.rel _ _ ((commPolygonRel_iff 1 _ _).mpr ⟨1, v, ?_, ?_⟩)
    · exact diamondHomeoSquare_symm_side1 v
    · have hc1 : commPair 1 1 = 3 := Fin.ext (by rw [commPair_val]; decide)
      rw [hc1, ← diamondHomeoSquare_symm_side3 (unitInterval.symm v), unitInterval.symm_symm]
  refine homeomorphOfIsQuotientMap
    (isQuotientMap_quotient_mk' (s := commPolygonSetoid 1)) hq fun z₁ z₂ ↦ ?_
  let _ := commPolygonSetoid 1
  change Quotient.mk' z₁ = Quotient.mk' z₂ ↔ _
  rw [Quotient.eq', commPolygonSetoid_r_iff]
  constructor
  · intro heqv
    induction heqv with
    | refl _ => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂
    | rel a b hrel =>
      obtain ⟨i, t, ha, hb⟩ := (commPolygonRel_iff 1 a b).mp hrel
      have h_uv : ∀ (p : regularPolygon 4) (uv : I × I),
          p.val = (diamondHomeoSquare.symm uv).val → diamondHomeoSquare p = uv := fun p uv h ↦ by
        have hp : p = diamondHomeoSquare.symm uv := Subtype.ext h
        rw [hp, Homeomorph.apply_symm_apply]
      dsimp only [q]
      fin_cases i
      · change a.val = regularPolyParam 4 0 t at ha
        change b.val = regularPolyParam 4 (commPair 1 0) (unitInterval.symm t) at hb
        have hc0 : commPair 1 0 = 2 := Fin.ext (by rw [commPair_val]; decide)
        rw [hc0] at hb
        have hda := h_uv a (t, 0) (ha.trans (diamondHomeoSquare_symm_side0 t).symm)
        have hdb := h_uv b (t, 1) (by
          rw [hb, ← diamondHomeoSquare_symm_side2 (unitInterval.symm t), unitInterval.symm_symm])
        rw [hda, hdb]; apply Prod.ext; · rfl
        · exact (hI_eq 0 1).mpr (Or.inr (Or.inl ⟨rfl, rfl⟩))
      · change a.val = regularPolyParam 4 1 t at ha
        change b.val = regularPolyParam 4 (commPair 1 1) (unitInterval.symm t) at hb
        have hc1 : commPair 1 1 = 3 := Fin.ext (by rw [commPair_val]; decide)
        rw [hc1] at hb
        have hda := h_uv a (1, t) (ha.trans (diamondHomeoSquare_symm_side1 t).symm)
        have hdb := h_uv b (0, t) (by
          rw [hb, ← diamondHomeoSquare_symm_side3 (unitInterval.symm t), unitInterval.symm_symm])
        rw [hda, hdb]; apply Prod.ext
        · exact (hI_eq 1 0).mpr (Or.inr (Or.inr ⟨rfl, rfl⟩))
        · rfl
      · change a.val = regularPolyParam 4 2 t at ha
        change b.val = regularPolyParam 4 (commPair 1 2) (unitInterval.symm t) at hb
        have hc2 : commPair 1 2 = 0 := Fin.ext (by rw [commPair_val]; decide)
        rw [hc2] at hb
        have hda := h_uv a (unitInterval.symm t, 1)
          (ha.trans (diamondHomeoSquare_symm_side2 t).symm)
        have hdb := h_uv b (unitInterval.symm t, 0)
          (hb.trans (diamondHomeoSquare_symm_side0 (unitInterval.symm t)).symm)
        rw [hda, hdb]; apply Prod.ext; · rfl
        · exact (hI_eq 1 0).mpr (Or.inr (Or.inr ⟨rfl, rfl⟩))
      · change a.val = regularPolyParam 4 3 t at ha
        change b.val = regularPolyParam 4 (commPair 1 3) (unitInterval.symm t) at hb
        have hc3 : commPair 1 3 = 1 := Fin.ext (by rw [commPair_val]; decide)
        rw [hc3] at hb
        have hda := h_uv a (0, unitInterval.symm t)
          (ha.trans (diamondHomeoSquare_symm_side3 t).symm)
        have hdb := h_uv b (1, unitInterval.symm t)
          (hb.trans (diamondHomeoSquare_symm_side1 (unitInterval.symm t)).symm)
        rw [hda, hdb]; apply Prod.ext
        · exact (hI_eq 0 1).mpr (Or.inr (Or.inl ⟨rfl, rfl⟩))
        · rfl
  · intro heq
    have h1 := (hI_eq (diamondHomeoSquare z₁).1 (diamondHomeoSquare z₂).1).mp
      (congrArg Prod.fst heq)
    have h2 := (hI_eq (diamondHomeoSquare z₁).2 (diamondHomeoSquare z₂).2).mp
      (congrArg Prod.snd heq)
    set u₁ := (diamondHomeoSquare z₁).1
    set v₁ := (diamondHomeoSquare z₁).2
    set u₂ := (diamondHomeoSquare z₂).1
    set v₂ := (diamondHomeoSquare z₂).2
    have hz1 : z₁ = diamondHomeoSquare.symm (u₁, v₁) :=
      (Homeomorph.symm_apply_apply diamondHomeoSquare z₁).symm
    have hz2 : z₂ = diamondHomeoSquare.symm (u₂, v₂) :=
      (Homeomorph.symm_apply_apply diamondHomeoSquare z₂).symm
    rw [hz1, hz2]
    have hU : Relation.EqvGen (commPolygonRel 1)
        (diamondHomeoSquare.symm (u₁, v₁)) (diamondHomeoSquare.symm (u₂, v₁)) := by
      rcases h1 with hu | ⟨hu1, hu2⟩ | ⟨hu1, hu2⟩
      · rw [hu]; exact Relation.EqvGen.refl _
      · rw [hu1, hu2]; exact (hstep_u v₁).symm
      · rw [hu1, hu2]; exact hstep_u v₁
    have hV : Relation.EqvGen (commPolygonRel 1)
        (diamondHomeoSquare.symm (u₂, v₁)) (diamondHomeoSquare.symm (u₂, v₂)) := by
      rcases h2 with hv | ⟨hv1, hv2⟩ | ⟨hv1, hv2⟩
      · rw [hv]; exact Relation.EqvGen.refl _
      · rw [hv1, hv2]; exact hstep_v u₂
      · rw [hv1, hv2]; exact (hstep_v u₂).symm
    exact hU.trans _ _ _ hV

/-- Genus-1 classification base case: the commutator 4-gon disk quotient is homeomorphic to
`Circle × Circle`. -/
def diskPolyQuotientFourEquivTorus :
    DiskPolyQuotient 4 (commPair 1) ≃ₜ Circle × Circle :=
  (diskPolyQuotientCommEquiv 1).trans commPolygonOneEquivTorus

@[simp]
theorem diskPolyQuotientFourEquivTorus_apply (x : DiskPolyQuotient 4 (commPair 1)) :
    diskPolyQuotientFourEquivTorus x =
      commPolygonOneEquivTorus (diskPolyQuotientCommEquiv 1 x) := by
  unfold diskPolyQuotientFourEquivTorus; rfl

end GenusOneTorus

end TopologicalSpace
