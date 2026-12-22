/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.Manifold.PoincareHopf.VectorFieldIndex
public import PaperLib.Topology.Circle.MapDegree
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional

import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.LinearAlgebra.Complex.Determinant
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Topology.Maps.Proper.CompactlyGenerated
import TauCeti.AlgebraicTopology.Singular.LocalHomology.RegularValue
import TauCeti.Geometry.Manifold.VectorBundle.Tangent.Basic
import TauCeti.Topology.VectorBundle.Orientation.SectionIndex.Degree

/-!
# Planar Vector Field Index, Circle Mapping Degree, and Disk Extensions

Relates the intrinsic local indices (`PaperLib.PoincareHopf.vectorFieldIndex`) of a continuous
planar field `g : ℂ → ℂ` with finitely many zeros inside the open unit disk `Metric.ball 0 1` to
the circle mapping degree (`ContinuousMap.circleDegree`) of its normalized boundary map on
`Circle`, and constructs a continuous nowhere-vanishing extension over the closed unit disk
whenever the boundary degree vanishes.

## Main declarations

- `PaperLib.PoincareHopf.circleDegree_eq_sum_vectorFieldIndex`: the circle mapping degree on `S¹`
  of a continuous planar field equals the sum of its local indices at its zeros inside the unit
  disk.
- `PaperLib.PoincareHopf.exists_continuousOn_ne_zero_extension_closedBall`: a continuous planar
  field nonzero on `S¹` with boundary circle degree `0` extends continuously without zeros over the
  closed unit disk.
-/

public section

noncomputable section

open Bundle CategoryTheory Filter Function Metric Module Real Set TauCeti TauCeti.Manifold
  Topology
open scoped Manifold Topology

namespace PaperLib.PoincareHopf

/-! ### Section 1: Proper radial cones and degree of power maps on `ℂ` -/

section RadialCones

/-- A continuous map `f : ℂ → ℂ` with linear radial growth outside the unit ball is proper. -/
private theorem isProperMap_of_linear_growth {f : ℂ → ℂ} (hf : Continuous f) {c : ℝ} (hc : 0 < c)
    (hgrow : ∀ z : ℂ, 1 ≤ ‖z‖ → c * ‖z‖ ≤ ‖f z‖) : IsProperMap f := by
  rw [isProperMap_iff_isCompact_preimage]
  refine ⟨hf, fun K hK ↦ ?_⟩
  obtain ⟨R, hKR⟩ := hK.isBounded.subset_closedBall 0
  refine (isCompact_closedBall (0 : ℂ) (max 1 (R / c))).of_isClosed_subset
    (hK.isClosed.preimage hf) fun z hz ↦ ?_
  rw [mem_closedBall_zero_iff]
  by_cases h1 : 1 ≤ ‖z‖
  · have hfz : ‖f z‖ ≤ R := by simpa [mem_closedBall_zero_iff] using hKR hz
    exact le_trans ((le_div_iff₀' hc).2 ((hgrow z h1).trans hfz)) (le_max_right _ _)
  · exact le_trans (le_of_not_ge h1) (le_max_left _ _)

/-- A continuous homotopy `H : [0, 1] × ℂ → ℂ` with uniform linear radial growth is proper. -/
private theorem isProperMap_prod_of_linear_growth {H : unitInterval × ℂ → ℂ} (hH : Continuous H)
    {c : ℝ} (hc : 0 < c) (hgrow : ∀ p : unitInterval × ℂ, 1 ≤ ‖p.2‖ → c * ‖p.2‖ ≤ ‖H p‖) :
    IsProperMap H := by
  rw [isProperMap_iff_isCompact_preimage]
  refine ⟨hH, fun K hK ↦ ?_⟩
  obtain ⟨R, hKR⟩ := hK.isBounded.subset_closedBall 0
  refine (isCompact_univ.prod (isCompact_closedBall (0 : ℂ) (max 1 (R / c)))).of_isClosed_subset
    (hK.isClosed.preimage hH) fun p hp ↦ ⟨mem_univ _, ?_⟩
  rw [mem_closedBall_zero_iff]
  by_cases h1 : 1 ≤ ‖p.2‖
  · have hHp : ‖H p‖ ≤ R := by simpa [mem_closedBall_zero_iff] using hKR hp
    exact le_trans ((le_div_iff₀' hc).2 ((hgrow p h1).trans hHp)) (le_max_right _ _)
  · exact le_trans (le_of_not_ge h1) (le_max_left _ _)

/-- Normalization of a nonzero complex number to the unit circle `Circle`. -/
private def unitize (z : ℂ) (hz : z ≠ 0) : Circle :=
  ⟨(‖z‖⁻¹ : ℝ) • z, mem_sphere_zero_iff_norm.2 (by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 (norm_nonneg z)),
      inv_mul_cancel₀ (norm_ne_zero_iff.2 hz)])⟩

private theorem coe_unitize (z : ℂ) (hz : z ≠ 0) : (unitize z hz : ℂ) = (‖z‖⁻¹ : ℝ) • z := rfl

/-- The homogeneous degree-`1` radial cone extension `ℂ → ℂ` of a circle self-map. -/
private def radialConeFun (u : Circle → Circle) (z : ℂ) : ℂ :=
  if hz : z = 0 then 0 else (‖z‖ : ℂ) * (u (unitize z hz) : ℂ)

private theorem norm_radialConeFun (u : Circle → Circle) (z : ℂ) :
    ‖radialConeFun u z‖ = ‖z‖ := by
  unfold radialConeFun
  split_ifs with hz
  · simp [hz]
  · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg z), Circle.norm_coe, mul_one]

private theorem continuousOn_unitize :
    ContinuousOn (fun z : ℂ ↦ if h : z = 0 then (1 : Circle) else unitize z h) {z : ℂ | z ≠ 0} := by
  rw [continuousOn_iff_continuous_domRestrict]
  refine Continuous.subtype_mk ?_ _
  have hsub : Continuous (fun z : {z : ℂ | z ≠ 0} ↦ (‖z.val‖⁻¹ : ℝ) • z.val) :=
    ((continuous_norm.comp continuous_subtypeVal).inv₀ fun z ↦
      norm_ne_zero_iff.2 z.property).smul continuous_subtypeVal
  refine hsub.congr fun z ↦ ?_
  have hne : (if h : z.val = 0 then (1 : Circle) else unitize z.val h) = unitize z.val z.property :=
    dite_eq_right z.property
  exact (congrArg (Subtype.val : Circle → ℂ) hne).symm

private theorem continuous_radialConeFun_prod {Y : Type*} [TopologicalSpace Y]
    {F : Y × Circle → Circle} (hF : Continuous F) :
    Continuous fun p : Y × ℂ ↦ radialConeFun (fun w ↦ F (p.1, w)) p.2 := by
  rw [continuous_iff_continuousAt]
  rintro ⟨y, z⟩
  by_cases hz : z = 0
  · subst hz
    rw [ContinuousAt, radialConeFun, dite_eq_left rfl, Metric.tendsto_nhds]
    intro ε hε
    filter_upwards [(continuous_snd.continuousAt.preimage_mem_nhds
      (Metric.ball_mem_nhds (0 : ℂ) hε))] with p hp
    rw [dist_eq_norm, sub_zero, norm_radialConeFun]
    exact mem_ball_zero_iff.1 hp
  · have hopen : IsOpen {p : Y × ℂ | p.2 ≠ 0} := isOpen_ne.preimage continuous_snd
    have hcont_on : ContinuousOn (fun p : Y × ℂ ↦
        (‖p.2‖ : ℂ) * (F (p.1, if h : p.2 = 0 then (1 : Circle) else unitize p.2 h) : ℂ))
        {p : Y × ℂ | p.2 ≠ 0} :=
      (Complex.continuous_ofReal.comp (continuous_norm.comp continuous_snd)).continuousOn.mul
        ((continuous_subtypeVal.comp hF).comp_continuousOn
          (continuous_fst.continuousOn.prodMk (continuousOn_unitize.comp continuous_snd.continuousOn
            fun _ hp ↦ hp)))
    refine (hcont_on.continuousAt (hopen.mem_nhds hz)).congr ?_
    filter_upwards [hopen.mem_nhds hz] with p hp
    simp only [radialConeFun, dite_eq_right hp]

/-- The continuous radial cone `ℂ → ℂ` of a circle self-map `u : C(Circle, Circle)`. -/
private def radialCone (u : C(Circle, Circle)) : C(ℂ, ℂ) :=
  ⟨radialConeFun u, (continuous_radialConeFun_prod (Y := Unit) (F := fun p ↦ u p.2)
    (u.continuous.comp continuous_snd)).comp
    ((continuous_const (y := ()) : Continuous fun _ : ℂ ↦ ()).prodMk continuous_id)⟩

private theorem isProperMap_radialCone (u : C(Circle, Circle)) : IsProperMap (radialCone u) :=
  isProperMap_of_linear_growth (radialCone u).continuous zero_lt_one fun z _ ↦ by
    rw [one_mul]; exact (norm_radialConeFun u z).ge

/-- Standard homological orientation of `ℂ`. -/
private def complexManifoldOrientation : Manifold.Orientation 𝓘(ℝ, ℂ) ℂ (Fin 2) :=
  Manifold.Orientation.model (I := 𝓘(ℝ, ℂ))
    (Module.finBasisOfFinrankEq ℝ ℂ Complex.finrank_real_complex).orientation
    (by rw [Fintype.card_fin, Complex.finrank_real_complex])

private def complexHomologicalOrientation : HomologicalOrientation ℂ ℂ 2 :=
  complexManifoldOrientation.toHomologicalOrientation Complex.finrank_real_complex

/-- On `ℂ`, `PaperLib.PoincareHopf.vectorFieldIndex` coincides with
`HomologicalOrientation.localIndex`
at every isolated zero. -/
private theorem vectorFieldIndex_complex_eq_localIndex (g : C(ℂ, ℂ)) {z : ℂ} (hgz : g z = 0)
    {U : Set ℂ} (hU : IsOpen U) (hz : z ∈ U) (hUz : ∀ w ∈ U, g w = 0 → w = z) :
    vectorFieldIndex (E := ℂ) (n := 1) Complex.finrank_real_complex
        (v := fun x : ℂ ↦ (g x : TangentSpace 𝓘(ℝ, ℂ) x))
        (continuous_totalSpaceMk_model g.continuous) z =
      complexHomologicalOrientation.localIndex complexHomologicalOrientation g z := by
  let hC : finrank ℝ ℂ = 1 + 1 := Complex.finrank_real_complex
  let ori := (Module.finBasisOfFinrankEq ℝ ℂ hC).orientation
  let oM := complexManifoldOrientation
  let oH := complexHomologicalOrientation
  let e := trivializationAt ℂ (TangentSpace 𝓘(ℝ, ℂ)) (0 : ℂ)
  have he_base : e.baseSet = univ := rfl
  have he_snd : ∀ (x : ℂ) (w : TangentSpace 𝓘(ℝ, ℂ) x), (e (TotalSpace.mk' ℂ x w)).2 = w := by
    intro x w
    rw [TangentBundle.trivializationAt_snd_eq_tangentCoordChange, tangentCoordChange_def,
      ModelWithCorners.range_eq_univ, fderivWithin_univ]
    have hcomp : (extChartAt 𝓘(ℝ, ℂ) (0 : ℂ) ∘ (extChartAt 𝓘(ℝ, ℂ) x).symm) = id := rfl
    rw [hcomp, fderiv_id]; rfl
  have ho_eq : ∀ (x : ℂ) (hx : x ∈ e.baseSet),
      e.mapOrientation (Fin 2) hx (oM.toVectorBundleOrientation x) = ori := fun x hx ↦ by
    erw [Manifold.Orientation.toVectorBundleOrientation_apply,
      Manifold.Orientation.orientationAt_model, Trivialization.mapOrientation_apply]
    have hlid : e.linearEquivAt ℝ x hx = LinearEquiv.refl ℝ ℂ := by ext w; exact he_snd x w
    erw [hlid, _root_.Orientation.map_refl]; rfl
  have hgen : ∀ (f : C(ℂ, ℂ)) {x₀ : ℂ} (hfx₀ : f x₀ = 0) {W : Set ℂ} (hW : IsOpen W)
      (hx₀ : x₀ ∈ W) (hWx₀ : ∀ w ∈ W, f w = 0 → w = x₀),
      vectorFieldIndex hC (v := fun x : ℂ ↦ (f x : TangentSpace 𝓘(ℝ, ℂ) x))
          (continuous_totalSpaceMk_model f.continuous) x₀ • (ori.localOrientation hC).val =
        oH.localIndex oH f x₀ • (oH 0).val := by
    intro f x₀ hfx₀ W hW hx₀ hWx₀
    have hsec := oM.toVectorBundleOrientation.localHomologyMap_eq_sectionIndex_smul hC oH
      (continuous_totalSpaceMk_model f.continuous) e hW hx₀ hWx₀ (by simp [he_base])
      (fun x hx ↦ ho_eq x (by simp [he_base])) (f.restrict W) (fun x ↦ (he_snd x.val
          (f x.val)).symm)
      (fun x hx ↦ Subtype.ext (hWx₀ x.val x.property (by simpa using hx)))
    have hloc := oH.localHomologyMap_restrict_localOrientationEquiv_symm oH f hfx₀ hW hx₀ hWx₀
    rw [vectorFieldIndex_eq_sectionIndex hC oM (continuous_totalSpaceMk_model f.continuous) x₀]
    exact hsec.symm.trans hloc
  have hori_eq : (ori.localOrientation hC).val = (oH 0).val := by
    have hid := hgen (ContinuousMap.id ℂ) rfl isOpen_univ (mem_univ 0) (fun _ _ h ↦ h)
    have hvf : vectorFieldIndex hC (v := fun x : ℂ ↦ (x : TangentSpace 𝓘(ℝ, ℂ) x))
        (continuous_totalSpaceMk_model continuous_id) (0 : ℂ) = 1 := by
      simpa using vectorFieldIndex_model_sub_self (E := ℂ) (n := 1) hC 0
    change vectorFieldIndex hC (v := fun x : ℂ ↦ (x : TangentSpace 𝓘(ℝ, ℂ) x))
        (continuous_totalSpaceMk_model continuous_id) (0 : ℂ) • (ori.localOrientation hC).val =
      oH.localIndex oH (ContinuousMap.id ℂ) 0 • (oH 0).val at hid
    rw [hvf, oH.localIndex_id hC 0, one_zsmul, one_zsmul] at hid
    exact hid
  have hmain := hgen g hgz hU hz hUz
  rw [hori_eq] at hmain
  exact oH.zsmul_left_injective hC 0 hmain

/-- The real Jacobian determinant of multiplication by `c : ℂ` is `‖c‖ ^ 2`. -/
private theorem det_mulLeft_complex (c : ℂ) : (LinearMap.mulLeft ℝ c).det = ‖c‖ ^ 2 := by
  rw [← LinearMap.det_toMatrix Complex.basisOneI, Matrix.det_fin_two]
  simp only [LinearMap.toMatrix_apply, LinearMap.mulLeft_apply, Complex.coe_basisOneI,
    Complex.coe_basisOneI_repr, Matrix.cons_val_zero, Matrix.cons_val_one, mul_one,
    Complex.mul_I_re, Complex.mul_I_im]
  rw [Complex.sq_norm, Complex.normSq_apply]
  ring

/-- The real Jacobian determinant of complex conjugation is `-1`. -/
private theorem det_conj_complex :
    Complex.conjCLE.toContinuousLinearMap.toLinearMap.det = -1 := by
  simp [Complex.det_conjAe]

/-- The degree of the radial cone of `Circle.zpowContinuousMap d` is `d`. -/
private theorem degree_radialCone_zpow (d : ℤ) :
    complexHomologicalOrientation.degree complexHomologicalOrientation
      Complex.finrank_real_complex (radialCone (Circle.zpowContinuousMap d)) = d := by
  let oH := complexHomologicalOrientation
  have hC : finrank ℝ ℂ = 2 := Complex.finrank_real_complex
  have hpos : ∀ k : ℕ,
      oH.degree oH hC (radialCone (Circle.zpowContinuousMap ((k + 1 : ℕ) : ℤ))) = k + 1 := by
    intro k
    let p : C(ℂ, ℂ) := ⟨fun z ↦ z ^ (k + 1), continuous_pow (k + 1)⟩
    have hp_proper : IsProperMap p :=
      isProperMap_of_linear_growth p.continuous zero_lt_one fun z hz ↦ by
        rw [one_mul, ContinuousMap.coe_mk, norm_pow]
        exact le_self_pow₀ hz (Nat.succ_ne_zero k)
    let H : (radialCone (Circle.zpowContinuousMap ((k + 1 : ℕ) : ℤ))).Homotopy p :=
      { toFun := fun q ↦ (1 - (q.1 : ℝ)) • radialCone (Circle.zpowContinuousMap ((k + 1 : ℕ) : ℤ))
            q.2 + (q.1 : ℝ) • p q.2
        continuous_toFun := by fun_prop
        map_zero_left := fun z ↦ by simp
        map_one_left := fun z ↦ by simp }
    have hH_proper : IsProperMap H :=
      isProperMap_prod_of_linear_growth H.continuous zero_lt_one fun ⟨t, z⟩ hz ↦ by
        rw [one_mul]
        have hz0 : z ≠ 0 := norm_ne_zero_iff.1 (by linarith)
        have ht0 : 0 ≤ (t : ℝ) := t.property.1
        have ht1 : 0 ≤ 1 - (t : ℝ) := sub_nonneg.2 t.property.2
        have hrc : radialCone (Circle.zpowContinuousMap ((k + 1 : ℕ) : ℤ)) z =
            (‖z‖ : ℂ) * ((unitize z hz0 : ℂ) ^ (k + 1)) := by
          simp only [radialCone, ContinuousMap.coe_mk, radialConeFun, dite_eq_right hz0,
            Circle.zpowContinuousMap_apply, zpow_natCast, Circle.coe_pow]
        have hpow : z ^ (k + 1) = ((‖z‖ ^ (k + 1) : ℝ) : ℂ) * ((unitize z hz0 : ℂ) ^ (k + 1)) := by
          rw [coe_unitize, Complex.real_smul, mul_pow, ← mul_assoc, ← Complex.ofReal_pow,
            ← Complex.ofReal_mul, ← mul_pow, mul_inv_cancel₀ (norm_ne_zero_iff.2 hz0), one_pow,
            Complex.ofReal_one, one_mul]
        have hcomb : H (t, z) =
            (((1 - (t : ℝ)) * ‖z‖ + (t : ℝ) * ‖z‖ ^ (k + 1) : ℝ) : ℂ) *
              ((unitize z hz0 : ℂ) ^ (k + 1)) := by
          change (1 - (t : ℝ)) • radialCone (Circle.zpowContinuousMap ((k + 1 : ℕ) : ℤ)) z +
              (t : ℝ) • z ^ (k + 1) = _
          rw [hrc, hpow, Complex.real_smul, Complex.real_smul]; push_cast; ring
        rw [hcomb, norm_mul, Complex.norm_real, norm_pow, Circle.norm_coe, one_pow, mul_one,
          Real.norm_of_nonneg (by positivity)]
        have hpow_ge : ‖z‖ ≤ ‖z‖ ^ (k + 1) := le_self_pow₀ hz (Nat.succ_ne_zero k)
        nlinarith
    rw [oH.degree_eq_of_homotopy oH hC hC H hH_proper]
    let roots : Finset ℂ :=
      Finset.univ.image fun j : Fin (k + 1) ↦ (Circle.exp ((j.val : ℝ) * (2 * π) / (k + 1)) : ℂ)
    have hroots_eq : p ⁻¹' {1} = (roots : Set ℂ) := by
      ext z
      simp only [mem_preimage, mem_singleton_iff, Finset.mem_coe, Finset.mem_image,
        Finset.mem_univ, true_and, p, ContinuousMap.coe_mk, roots]
      constructor
      · intro hzk
        have hznorm : ‖z‖ = 1 := by
          have h1 : ‖z‖ ^ (k + 1) = 1 := by rw [← norm_pow, hzk, norm_one]
          by_contra hne
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · exact absurd h1 (ne_of_lt (pow_lt_one₀ (norm_nonneg z) hlt (Nat.succ_ne_zero k)))
          · exact absurd h1 (ne_of_gt (one_lt_pow₀ hgt (Nat.succ_ne_zero k)))
        let zC : Circle := ⟨z, mem_sphere_zero_iff_norm.2 hznorm⟩
        obtain ⟨t, ht⟩ := Circle.exp_surjective zC
        have hexp_pow : Circle.exp ((k + 1 : ℕ) * t) = Circle.exp 0 := by
          rw [Circle.exp_natCast_mul, ht, Circle.exp_zero]
          apply Subtype.ext
          rw [Circle.coe_pow, Circle.coe_one]
          exact hzk
        obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 hexp_pow
        rw [zero_add] at hm
        have hkpos : (0 : ℝ) < (k + 1 : ℕ) := by positivity
        let r : ℕ := (m % ((k + 1 : ℕ) : ℤ)).toNat
        have hr_lt : r < k + 1 := by
          have h1 : 0 ≤ m % ((k + 1 : ℕ) : ℤ) := Int.emod_nonneg m (by positivity)
          have h2 : m % ((k + 1 : ℕ) : ℤ) < ((k + 1 : ℕ) : ℤ) :=
            Int.emod_lt_of_pos m (by positivity)
          omega
        refine ⟨⟨r, hr_lt⟩, ?_⟩
        have hrem : (m : ℝ) = (k + 1 : ℕ) * (m / ((k + 1 : ℕ) : ℤ) : ℤ) + (r : ℝ) := by
          have hnn : (r : ℤ) = m % ((k + 1 : ℕ) : ℤ) :=
            Int.toNat_of_nonneg (Int.emod_nonneg m (by positivity))
          have hdiv := Int.mul_ediv_add_emod m ((k + 1 : ℕ) : ℤ)
          have hcast : m = ((k + 1 : ℕ) : ℤ) * (m / ((k + 1 : ℕ) : ℤ)) + r := by omega
          exact_mod_cast hcast
        have ht_eq :
            t = (r : ℝ) * (2 * π) / (k + 1) + (m / ((k + 1 : ℕ) : ℤ) : ℤ) * (2 * π) := by
          refine mul_left_cancel₀ (ne_of_gt hkpos) ?_
          rw [hm, hrem]; field_simp [ne_of_gt hkpos]; push_cast; ring
        have hce : Circle.exp ((r : ℝ) * (2 * π) / (k + 1)) = Circle.exp t := by
          rw [ht_eq, Circle.exp_add, Circle.exp_int_mul_two_pi, mul_one]
        exact congrArg Subtype.val (hce.trans ht)
      · rintro ⟨j, rfl⟩
        rw [← Circle.coe_pow, ← Circle.exp_natCast_mul]
        have hk0 : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
        have hmul : ((k + 1 : ℕ) : ℝ) * ((j.val : ℝ) * (2 * π) / (k + 1)) =
            (j.val : ℤ) * (2 * π) := by push_cast; field_simp [hk0]
        rw [hmul, Circle.exp_int_mul_two_pi, Circle.coe_one]
    have hcard : roots.card = k + 1 := by
      rw [Finset.card_image_of_injective]
      · simp
      · intro i j hij
        obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 (Subtype.ext hij)
        have hk0 : (k + 1 : ℝ) ≠ 0 := by positivity
        have hpi : (2 * π : ℝ) ≠ 0 := by positivity
        have h1 : ((i.val : ℝ) - (j.val : ℝ)) / (k + 1) * (2 * π) = (m : ℝ) * (2 * π) := by
          linarith [show ((i.val : ℝ) - (j.val : ℝ)) / (k + 1) * (2 * π) =
            (i.val : ℝ) * (2 * π) / (k + 1) - (j.val : ℝ) * (2 * π) / (k + 1) by ring]
        have h2 : (i.val : ℝ) - (j.val : ℝ) = (m : ℝ) * (k + 1 : ℝ) :=
          (div_eq_iff hk0).1 (mul_right_cancel₀ hpi h1)
        have hdiffZ : (i.val : ℤ) - (j.val : ℤ) = m * (k + 1 : ℤ) := by exact_mod_cast h2
        have hi : (i.val : ℤ) < k + 1 := by exact_mod_cast i.isLt
        have hj : (j.val : ℤ) < k + 1 := by exact_mod_cast j.isLt
        have hm0 : m = 0 := by
          by_contra hmne
          rcases lt_or_gt_of_ne hmne with hmlt | hmgt
          · have : m * (k + 1 : ℤ) ≤ -(k + 1 : ℤ) := by nlinarith
            linarith
          · have : (k + 1 : ℤ) ≤ m * (k + 1 : ℤ) := by nlinarith
            linarith
        rw [hm0, zero_mul] at hdiffZ
        ext; omega
    have hfin : (p ⁻¹' {1}).Finite := hroots_eq ▸ roots.finite_toSet
    have htoFinset : hfin.toFinset = roots := by ext z; simp [hroots_eq]
    let f' : ℂ → ℂ →L[ℝ] ℂ := fun z ↦
      (ContinuousLinearMap.toSpanSingleton ℂ (((k + 1 : ℕ) : ℂ) * z ^ k)).restrictScalars ℝ
    have hf'_eq : ∀ z, (f' z).toLinearMap = LinearMap.mulLeft ℝ (((k + 1 : ℕ) : ℂ) * z ^ k) := by
      intro z; ext w
      change w * (((k + 1 : ℕ) : ℂ) * z ^ k) = (((k + 1 : ℕ) : ℂ) * z ^ k) * w
      ring
    have hderiv : ∀ z ∈ p ⁻¹' {1}, HasFDerivAt p (f' z) z := fun z _ ↦
      (hasDerivAt_pow (k + 1) z).hasFDerivAt.restrictScalars ℝ
    have hdet_pos : ∀ z ∈ p ⁻¹' {1}, 0 < (f' z).det := fun z hz ↦ by
      rw [ContinuousLinearMap.det, hf'_eq z, det_mulLeft_complex]
      have hz0 : z ≠ 0 := fun h0 ↦ by
        have h1 : z ^ (k + 1) = 1 := hz
        rw [h0, zero_pow (Nat.succ_ne_zero k)] at h1; exact zero_ne_one h1
      have hne : (((k + 1 : ℕ) : ℂ) * z ^ k) ≠ 0 :=
        mul_ne_zero (by exact_mod_cast Nat.succ_ne_zero k) (pow_ne_zero k hz0)
      exact sq_pos_of_pos (norm_pos_iff.2 hne)
    rw [oH.degree_eq_sum_sign_det hC hp_proper hfin hderiv (fun z hz ↦ ne_of_gt (hdet_pos z hz)),
      htoFinset]
    have hsum : ∑ x ∈ roots, (SignType.sign (f' x).det : ℤ) = ∑ _x ∈ roots, (1 : ℤ) :=
      Finset.sum_congr rfl fun x hx ↦ by
        rw [sign_pos (hdet_pos x (hroots_eq ▸ hx))]; rfl
    rw [hsum, Finset.sum_const, hcard]; simp
  rcases d with (_ | k) | k
  · rw [← oH.localDegree_eq_degree oH hC hC (isProperMap_radialCone _) (-1)]
    refine oH.localDegree_eq_zero_of_notMem_range oH hC hC _ fun ⟨z, hz⟩ ↦ ?_
    have hre := congrArg Complex.re hz
    change (radialConeFun (Circle.zpowContinuousMap 0) z).re = (-1 : ℂ).re at hre
    simp only [radialConeFun, Circle.zpowContinuousMap_apply, zpow_zero, Circle.coe_one, mul_one,
      Complex.neg_re, Complex.one_re] at hre
    split_ifs at hre with h0
    · norm_num at hre
    · rw [Complex.ofReal_re] at hre; linarith [norm_nonneg z]
  · exact_mod_cast hpos k
  · let conjMap : C(ℂ, ℂ) := ⟨Complex.conjCLE, Complex.conjCLE.continuous⟩
    have hconj_proper : IsProperMap conjMap :=
      isProperMap_of_linear_growth conjMap.continuous zero_lt_one fun z _ ↦ by simp [conjMap]
    have hconj_deg : oH.degree oH hC conjMap = -1 := by
      have heq : conjMap ⁻¹' {0} = {0} := by ext z; simp [conjMap]
      have hfin : (conjMap ⁻¹' {0}).Finite := by rw [heq]; exact finite_singleton 0
      have hto : hfin.toFinset = {0} := by ext z; simp [conjMap]
      rw [oH.degree_eq_sum_sign_det hC hconj_proper hfin
        (f' := fun _ ↦ Complex.conjCLE.toContinuousLinearMap)
        (fun z _ ↦ Complex.conjCLE.hasFDerivAt)
        (fun _ _ ↦ by rw [ContinuousLinearMap.det, det_conj_complex]; norm_num),
        hto, Finset.sum_singleton, ContinuousLinearMap.det, det_conj_complex,
        sign_neg (by norm_num : (-1 : ℝ) < 0)]
      rfl
    have hcomp : radialCone (Circle.zpowContinuousMap (Int.negSucc k)) =
        conjMap.comp (radialCone (Circle.zpowContinuousMap ((k + 1 : ℕ) : ℤ))) := by
      ext z
      simp only [radialCone, ContinuousMap.coe_mk, ContinuousMap.comp_apply, radialConeFun,
        conjMap, Circle.zpowContinuousMap_apply, Int.negSucc_eq]
      split_ifs with hz
      · simp
      · simp only [zpow_neg, zpow_natCast, Circle.coe_inv_eq_conj, Circle.coe_pow]
        change (‖z‖ : ℂ) * (starRingEnd ℂ) ((unitize z hz : ℂ) ^ (k + 1)) =
          (starRingEnd ℂ) ((‖z‖ : ℂ) * (unitize z hz : ℂ) ^ (k + 1))
        rw [map_mul, Complex.conj_ofReal]
    rw [hcomp, oH.degree_comp oH oH hC hC hC hconj_proper (isProperMap_radialCone _), hconj_deg,
      hpos k, Int.negSucc_eq]
    ring

end RadialCones

/-! ### Section 2: Circle mapping degree equals the sum of local indices on `ℂ` -/

section CircleDegreeLocalIndex

/-- **Circle mapping degree equals the sum of local indices inside the unit disk.** Let `g : ℂ → ℂ`
be continuous with finite zero set `Z` contained in the open unit disk `Metric.ball 0 1`, and let
`u : C(Circle, Circle)` be its normalized boundary map `u(w) = g(w) / ‖g(w)‖`. Then `u.circleDegree`
equals the sum of the intrinsic vector field indices of `g` at its zeros in `Z`. -/
theorem circleDegree_eq_sum_vectorFieldIndex {g : ℂ → ℂ} (hg : Continuous g) {Z : Finset ℂ}
    (hZ : ∀ z, z ∈ Z ↔ g z = 0) (hZball : ∀ z ∈ Z, ‖z‖ < 1)
    (u : C(Circle, Circle)) (hu : ∀ w : Circle, (u w : ℂ) = (‖g w‖⁻¹ : ℝ) • g w) :
    u.circleDegree =
      ∑ z ∈ Z, vectorFieldIndex (E := ℂ) (n := 1) Complex.finrank_real_complex
        (v := fun x : ℂ ↦ (g x : TangentSpace 𝓘(ℝ, ℂ) x))
        (continuous_totalSpaceMk_model hg) z := by
  let oH := complexHomologicalOrientation
  have hC : finrank ℝ ℂ = 2 := Complex.finrank_real_complex
  have hg_ne_sphere : ∀ w : Circle, g w ≠ 0 := fun w h0 ↦ by
    linarith [hZball w ((hZ w).2 h0), Circle.norm_coe w]
  have hcomp_circle : IsCompact (univ : Set Circle) := isCompact_univ
  obtain ⟨w₀, -, hw₀⟩ := hcomp_circle.exists_isMinOn (Set.univ_nonempty (α := Circle))
    (continuous_norm.comp (hg.comp continuous_subtypeVal)).continuousOn
  set m : ℝ := ‖g w₀‖
  have hm : 0 < m := norm_pos_iff.2 (hg_ne_sphere w₀)
  have hm_le : ∀ w : Circle, m ≤ ‖g w‖ := fun w ↦ hw₀ (mem_univ w)
  have hgExt_cont : Continuous (fun z : ℂ ↦ if h : ‖z‖ ≤ 1 then g z
      else (‖z‖ : ℂ) * g (unitize z (norm_ne_zero_iff.1 (by linarith)))) := by
    have hcl1 : IsClosed {z : ℂ | ‖z‖ ≤ 1} := isClosed_le continuous_norm continuous_const
    have hcl2 : IsClosed {z : ℂ | 1 ≤ ‖z‖} := isClosed_le continuous_const continuous_norm
    have hcont2 : ContinuousOn (fun z : ℂ ↦
        (‖z‖ : ℂ) * g ((‖z‖⁻¹ : ℝ) • z)) {z : ℂ | 1 ≤ ‖z‖} :=
      (Complex.continuous_ofReal.comp continuous_norm).continuousOn.mul
        (hg.comp_continuousOn <|
          ((continuous_norm.continuousOn.inv₀ fun z hz ↦ by
            have h1 : 1 ≤ ‖z‖ := hz; linarith)).smul continuousOn_id)
    rw [← continuousOn_univ, ← show {z : ℂ | ‖z‖ ≤ 1} ∪ {z : ℂ | 1 ≤ ‖z‖} = univ
      by ext z; simp [le_total]]
    refine ContinuousOn.union_of_isClosed
      (hg.continuousOn.congr fun z hz ↦ by
        have hz' : ‖z‖ ≤ 1 := hz
        simp only [dite_eq_left hz'])
      (hcont2.congr fun z hz ↦ by
        have h1 : 1 ≤ ‖z‖ := hz
        by_cases hle : ‖z‖ ≤ 1
        · have heq : ‖z‖ = 1 := le_antisymm hle h1
          rw [dite_eq_left hle]; simp [heq]
        · rw [dite_eq_right hle, coe_unitize]) hcl1 hcl2
  let gExt : C(ℂ, ℂ) := ⟨_, hgExt_cont⟩
  have hgExt_proper : IsProperMap gExt :=
    isProperMap_of_linear_growth gExt.continuous hm fun z hz ↦ by
      by_cases hle : ‖z‖ ≤ 1
      · have heq : ‖z‖ = 1 := le_antisymm hle hz
        change m * ‖z‖ ≤ ‖if h : ‖z‖ ≤ 1 then g z
          else (‖z‖ : ℂ) * g (unitize z (norm_ne_zero_iff.1 (by linarith)))‖
        rw [dite_eq_left hle, heq, mul_one]
        exact hm_le ⟨z, mem_sphere_zero_iff_norm.2 heq⟩
      · simp only [gExt, ContinuousMap.coe_mk, dite_eq_right hle, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg (norm_nonneg z)]
        exact (mul_le_mul_of_nonneg_right (hm_le _) (norm_nonneg z)).trans (by rw [mul_comm])
  have hfib : gExt ⁻¹' {0} = (Z : Set ℂ) := by
    ext z
    simp only [mem_preimage, mem_singleton_iff, Finset.mem_coe, hZ, gExt, ContinuousMap.coe_mk]
    by_cases hle : ‖z‖ ≤ 1
    · simp [hle]
    · simp only [dite_eq_right hle, mul_eq_zero, Complex.ofReal_eq_zero, norm_eq_zero]
      have hz0 : z ≠ 0 := norm_ne_zero_iff.1 (by linarith)
      have hne1 : g (unitize z hz0) ≠ 0 := hg_ne_sphere _
      have hne2 : g z ≠ 0 := fun h0 ↦ by linarith [hZball z ((hZ z).2 h0)]
      simp [hz0, hne1, hne2]
  have hfin : (gExt ⁻¹' {0}).Finite := hfib ▸ Z.finite_toSet
  have hdeg_gExt : oH.degree oH hC gExt =
      ∑ z ∈ Z, vectorFieldIndex (E := ℂ) (n := 1) Complex.finrank_real_complex
        (v := fun x : ℂ ↦ (g x : TangentSpace 𝓘(ℝ, ℂ) x))
        (continuous_totalSpaceMk_model hg) z := by
    rw [oH.degree_eq_sum_localIndex oH hC hC hgExt_proper hfin]
    have hto : hfin.toFinset = Z := by ext z; simp [hfib]
    rw [hto]
    refine Finset.sum_congr rfl fun z hz ↦ ?_
    let gC : C(ℂ, ℂ) := ⟨g, hg⟩
    have hEq_nhds : gExt =ᶠ[𝓝 z] gC := by
      filter_upwards [isOpen_ball.mem_nhds (mem_ball_zero_iff.2 (hZball z hz))] with w hw
      have hle : ‖w‖ ≤ 1 := le_of_lt (mem_ball_zero_iff.1 hw)
      simp [gExt, gC, hle]
    rw [oH.localIndex_congr oH hC hEq_nhds]
    exact (vectorFieldIndex_complex_eq_localIndex gC ((hZ z).1 hz)
      (Z.erase z).finite_toSet.isClosed.isOpen_compl
      (fun h ↦ (Finset.mem_erase.1 h).1 rfl)
      (fun w hw hgw ↦ by_contra fun hne ↦ hw (Finset.mem_erase.2 ⟨hne, (hZ w).2 hgw⟩))).symm
  let H₁ : gExt.Homotopy (radialCone u) :=
    { toFun := fun q ↦ (1 - (q.1 : ℝ)) • gExt q.2 + (q.1 : ℝ) • radialCone u q.2
      continuous_toFun := by fun_prop
      map_zero_left := fun z ↦ by simp
      map_one_left := fun z ↦ by simp }
  have hH₁_proper : IsProperMap H₁ :=
    isProperMap_prod_of_linear_growth H₁.continuous (lt_min hm zero_lt_one) fun ⟨t, z⟩ hz ↦ by
      have hz0 : z ≠ 0 := norm_ne_zero_iff.1 (by linarith)
      let w : Circle := unitize z hz0
      have hgExt_z : gExt z = (‖z‖ : ℂ) * g w := by
        by_cases hle : ‖z‖ ≤ 1
        · have heq : ‖z‖ = 1 := le_antisymm hle hz
          have hw : (w : ℂ) = z := by simp [w, coe_unitize, heq]
          change (if h : ‖z‖ ≤ 1 then g z else _) = _
          rw [dite_eq_left hle, heq, hw]; simp
        · simp [gExt, hle, w]
      have hrc_z : radialCone u z = (‖z‖ : ℂ) * ((‖g w‖⁻¹ : ℝ) • g w) := by
        simp only [radialCone, ContinuousMap.coe_mk, radialConeFun, dite_eq_right hz0]
        rw [hu w]
      have hcomb : H₁ (t, z) =
          ((((1 - (t : ℝ)) + (t : ℝ) * ‖g w‖⁻¹) * ‖z‖ : ℝ) : ℂ) * g w := by
        change (1 - (t : ℝ)) • gExt z + (t : ℝ) • radialCone u z = _
        rw [hgExt_z, hrc_z, Complex.real_smul, Complex.real_smul, Complex.real_smul]
        push_cast; ring
      have hcoeff_nn : 0 ≤ (1 - (t : ℝ)) + (t : ℝ) * ‖g w‖⁻¹ := by
        have ht0 : 0 ≤ (t : ℝ) := t.property.1
        have ht1 : 0 ≤ 1 - (t : ℝ) := sub_nonneg.2 t.property.2
        positivity
      change min m 1 * ‖z‖ ≤ ‖H₁ (t, z)‖
      rw [hcomb, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (mul_nonneg hcoeff_nn (norm_nonneg z))]
      have hgw_pos : 0 < ‖g w‖ := norm_pos_iff.2 (hg_ne_sphere w)
      have hsimp : ((1 - (t : ℝ)) + (t : ℝ) * ‖g w‖⁻¹) * ‖z‖ * ‖g w‖ =
          ((1 - (t : ℝ)) * ‖g w‖ + (t : ℝ)) * ‖z‖ := by field_simp [ne_of_gt hgw_pos]
      rw [hsimp]
      have hlb : min m 1 ≤ (1 - (t : ℝ)) * ‖g w‖ + (t : ℝ) := by
        have ht0 : 0 ≤ (t : ℝ) := t.property.1
        have ht1 : 0 ≤ 1 - (t : ℝ) := sub_nonneg.2 t.property.2
        have hm1 : min m 1 ≤ ‖g w‖ := le_trans (min_le_left _ _) (hm_le w)
        have h11 : min m 1 ≤ 1 := min_le_right _ _
        nlinarith
      exact mul_le_mul_of_nonneg_right hlb (norm_nonneg z)
  obtain ⟨Hu⟩ := u.homotopic_zpowContinuousMap_circleDegree
  let H₂ : (radialCone u).Homotopy (radialCone (Circle.zpowContinuousMap u.circleDegree)) :=
    { toFun := fun q ↦ radialConeFun (fun w ↦ Hu (q.1, w)) q.2
      continuous_toFun := continuous_radialConeFun_prod Hu.continuous
      map_zero_left := fun z ↦ by
        simp only [radialCone, ContinuousMap.coe_mk, radialConeFun]
        split_ifs with hz <;> simp
      map_one_left := fun z ↦ by
        simp only [radialCone, ContinuousMap.coe_mk, radialConeFun]
        split_ifs with hz <;> simp }
  have hH₂_proper : IsProperMap H₂ :=
    isProperMap_prod_of_linear_growth H₂.continuous zero_lt_one fun ⟨t, z⟩ _ ↦ by
      change 1 * ‖z‖ ≤ ‖radialConeFun (fun w ↦ Hu (t, w)) z‖
      rw [one_mul, norm_radialConeFun]
  calc
    u.circleDegree =
        oH.degree oH hC (radialCone (Circle.zpowContinuousMap u.circleDegree)) :=
      (degree_radialCone_zpow u.circleDegree).symm
    _ = oH.degree oH hC (radialCone u) :=
      (oH.degree_eq_of_homotopy oH hC hC H₂ hH₂_proper).symm
    _ = oH.degree oH hC gExt :=
      (oH.degree_eq_of_homotopy oH hC hC H₁ hH₁_proper).symm
    _ = ∑ z ∈ Z, vectorFieldIndex (E := ℂ) (n := 1) Complex.finrank_real_complex
          (v := fun x : ℂ ↦ (g x : TangentSpace 𝓘(ℝ, ℂ) x))
          (continuous_totalSpaceMk_model hg) z := hdeg_gExt

end CircleDegreeLocalIndex

/-! ### Section 3: Nowhere-vanishing disk extension for degree-zero boundary maps -/

section DiskExtension

/-- A continuous circle self-map of mapping degree `0` admits a continuous real phase lift
`θ : C(Circle, ℝ)` with `Circle.exp (θ w) = u w`. -/
private theorem exists_continuous_angle_of_circleDegree_eq_zero (u : C(Circle, Circle))
    (hdeg : u.circleDegree = 0) :
    ∃ θ : C(Circle, ℝ), ∀ w : Circle, Circle.exp (θ w) = u w := by
  obtain ⟨F, hF⟩ := u.exists_isCircleLift
  have hper : Periodic F (2 * π) := by simpa [hdeg] using hF.periodic_sub_mul
  have hq : Topology.IsQuotientMap Circle.exp :=
    Circle.isCoveringMap_exp.isQuotientMap Circle.exp_surjective
  let Fc : C(ℝ, ℝ) := ⟨F, hF.continuous⟩
  have hfac : FactorsThrough Fc Circle.exp := fun s t hst ↦ by
    obtain ⟨m, rfl⟩ := Circle.exp_eq_exp.1 hst
    exact (hper.int_mul m) t
  refine ⟨hq.lift Fc hfac, fun w ↦ ?_⟩
  obtain ⟨t, rfl⟩ := Circle.exp_surjective w
  have hlift : hq.lift Fc hfac (Circle.exp t) = F t :=
    DFunLike.congr_fun (hq.lift_comp Fc hfac) t
  rw [hlift, hF.exp_eq]

/-- **Nowhere-vanishing disk extension for degree-zero boundary maps.** If `g : ℂ → ℂ` is
continuous and nowhere vanishing on `Metric.sphere 0 1`, and its normalized boundary map `u` has
circle mapping degree `0`, then there exists a map `gTilde : ℂ → ℂ` that is continuous and nowhere
zero on `Metric.closedBall 0 1` and agrees with `g` on `Metric.sphere 0 1`. -/
theorem exists_continuousOn_ne_zero_extension_closedBall {g : ℂ → ℂ} (hg : Continuous g)
    (hgsphere : ∀ z ∈ sphere (0 : ℂ) 1, g z ≠ 0)
    (u : C(Circle, Circle)) (hu : ∀ w : Circle, (u w : ℂ) = (‖g w‖⁻¹ : ℝ) • g w)
    (hdeg : u.circleDegree = 0) :
    ∃ gTilde : ℂ → ℂ, ContinuousOn gTilde (closedBall 0 1) ∧
      (∀ z ∈ closedBall (0 : ℂ) 1, gTilde z ≠ 0) ∧
      EqOn gTilde g (sphere (0 : ℂ) 1) := by
  obtain ⟨θ, hθ⟩ := exists_continuous_angle_of_circleDegree_eq_zero u hdeg
  let gTilde : ℂ → ℂ := fun z ↦
    if hz : z = 0 then 1
    else ((((1 - ‖z‖) + ‖z‖ * ‖g (unitize z hz)‖ : ℝ) : ℂ) *
      (Circle.exp (‖z‖ * θ (unitize z hz)) : ℂ))
  have hcomp_circle : IsCompact (univ : Set Circle) := isCompact_univ
  obtain ⟨M₁, hM₁⟩ := (hcomp_circle.image (continuous_norm.comp
    (hg.comp continuous_subtypeVal))).isBounded.subset_closedBall 0
  obtain ⟨M₂, hM₂⟩ := (hcomp_circle.image θ.continuous).isBounded.subset_closedBall 0
  have hM₁_le : ∀ w : Circle, ‖g w‖ ≤ M₁ := fun w ↦ by
    have h := hM₁ (mem_image_of_mem _ (mem_univ w))
    rw [mem_closedBall_zero_iff] at h
    change ‖‖g w‖‖ ≤ M₁ at h
    rwa [Real.norm_of_nonneg (norm_nonneg _)] at h
  have hM₂_le : ∀ w : Circle, |θ w| ≤ M₂ := fun w ↦ by
    simpa [mem_closedBall_zero_iff, Real.norm_eq_abs] using hM₂ (mem_image_of_mem _ (mem_univ w))
  have hgTilde_cont : Continuous gTilde := by
    rw [continuous_iff_continuousAt]
    intro z
    by_cases hz : z = 0
    · subst hz
      have hamp : Tendsto (fun w : ℂ ↦ if h : w = 0 then (1 : ℝ)
          else (1 - ‖w‖) + ‖w‖ * ‖g (unitize w h)‖) (𝓝 0) (𝓝 1) := by
        rw [Metric.tendsto_nhds]
        intro ε hε
        have hM₁_pos : 0 < max M₁ 0 + 1 := by positivity
        filter_upwards [Metric.ball_mem_nhds (0 : ℂ)
          (show 0 < ε / (max M₁ 0 + 1) by positivity)] with w hw
        rw [mem_ball_zero_iff] at hw
        by_cases h0 : w = 0
        · simp [h0, hε]
        · simp only [dite_eq_right h0, Real.dist_eq]
          have h1 : |(1 - ‖w‖) + ‖w‖ * ‖g (unitize w h0)‖ - 1| =
              ‖w‖ * |‖g (unitize w h0)‖ - 1| := by
            rw [show (1 - ‖w‖) + ‖w‖ * ‖g (unitize w h0)‖ - 1 =
              ‖w‖ * (‖g (unitize w h0)‖ - 1) by ring, abs_mul, abs_of_nonneg (norm_nonneg w)]
          have h2 : |‖g (unitize w h0)‖ - 1| ≤ max M₁ 0 + 1 := abs_le.2
            ⟨by linarith [norm_nonneg (g (unitize w h0)), le_max_right M₁ 0],
             by linarith [hM₁_le (unitize w h0), le_max_left M₁ 0]⟩
          rw [h1]
          calc
            ‖w‖ * |‖g (unitize w h0)‖ - 1| ≤ ‖w‖ * (max M₁ 0 + 1) :=
              mul_le_mul_of_nonneg_left h2 (norm_nonneg w)
            _ < (ε / (max M₁ 0 + 1)) * (max M₁ 0 + 1) := mul_lt_mul_of_pos_right hw hM₁_pos
            _ = ε := div_mul_cancel₀ ε (ne_of_gt hM₁_pos)
      have hang : Tendsto (fun w : ℂ ↦ if h : w = 0 then (0 : ℝ)
          else ‖w‖ * θ (unitize w h)) (𝓝 0) (𝓝 0) := by
        rw [Metric.tendsto_nhds]
        intro ε hε
        have hM₂_pos : 0 < max M₂ 0 + 1 := by positivity
        filter_upwards [Metric.ball_mem_nhds (0 : ℂ)
          (show 0 < ε / (max M₂ 0 + 1) by positivity)] with w hw
        rw [mem_ball_zero_iff] at hw
        by_cases h0 : w = 0
        · simp [h0, hε]
        · simp only [dite_eq_right h0, Real.dist_eq, sub_zero, abs_mul,
            abs_of_nonneg (norm_nonneg w)]
          calc
            ‖w‖ * |θ (unitize w h0)| ≤ ‖w‖ * (max M₂ 0 + 1) :=
              mul_le_mul_of_nonneg_left
                (le_trans (hM₂_le _) (le_trans (le_max_left _ _) (by linarith))) (norm_nonneg w)
            _ < (ε / (max M₂ 0 + 1)) * (max M₂ 0 + 1) := mul_lt_mul_of_pos_right hw hM₂_pos
            _ = ε := div_mul_cancel₀ ε (ne_of_gt hM₂_pos)
      have hprod := (Complex.continuous_ofReal.continuousAt.tendsto.comp hamp).mul
        ((continuous_subtypeVal.comp Circle.exp.continuous).continuousAt.tendsto.comp hang)
      have hlim : (1 : ℂ) * (Circle.exp 0 : ℂ) = gTilde 0 := by simp [gTilde]
      rw [ContinuousAt, ← hlim]
      refine hprod.congr fun w ↦ ?_
      change (((if h : w = 0 then (1 : ℝ) else (1 - ‖w‖) + ‖w‖ * ‖g (unitize w h)‖) : ℝ) : ℂ) *
        (Circle.exp (if h : w = 0 then (0 : ℝ) else ‖w‖ * θ (unitize w h)) : ℂ) = gTilde w
      by_cases h0 : w = 0
      · simp only [gTilde, dite_eq_left h0, Complex.ofReal_one, Circle.exp_zero, Circle.coe_one,
          mul_one]
      · simp only [gTilde, dite_eq_right h0]
    · let ufun : ℂ → Circle := fun w ↦ if h : w = 0 then (1 : Circle) else unitize w h
      have hcont_amp : ContinuousOn (fun w : ℂ ↦
          (((1 - ‖w‖) + ‖w‖ * ‖g (ufun w)‖ : ℝ) : ℂ)) {w : ℂ | w ≠ 0} :=
        Complex.continuous_ofReal.comp_continuousOn <|
          (continuousOn_const.sub continuous_norm.continuousOn).add
            (continuous_norm.continuousOn.mul
              ((continuous_norm.comp (hg.comp continuous_subtypeVal)).comp_continuousOn
                continuousOn_unitize))
      have hcont_ang : ContinuousOn (fun w : ℂ ↦ (Circle.exp (‖w‖ * θ (ufun w)) : ℂ))
          {w : ℂ | w ≠ 0} :=
        (continuous_subtypeVal.comp Circle.exp.continuous).comp_continuousOn <|
          continuous_norm.continuousOn.mul (θ.continuous.comp_continuousOn continuousOn_unitize)
      refine ((hcont_amp.mul hcont_ang).continuousAt (isOpen_ne.mem_nhds hz)).congr ?_
      filter_upwards [isOpen_ne.mem_nhds hz] with w hw
      simp only [Pi.mul_apply, gTilde, ufun, dite_eq_right hw]
  refine ⟨gTilde, hgTilde_cont.continuousOn, fun z hz ↦ ?_, fun z hz ↦ ?_⟩
  · rw [mem_closedBall_zero_iff] at hz
    by_cases hz0 : z = 0
    · simp [gTilde, hz0]
    · simp only [gTilde, dite_eq_right hz0, ne_eq, mul_eq_zero, Complex.ofReal_eq_zero, not_or]
      refine ⟨ne_of_gt ?_, Circle.coe_ne_zero _⟩
      have h1 : 0 ≤ 1 - ‖z‖ := sub_nonneg.2 hz
      have h2 : 0 < ‖z‖ * ‖g (unitize z hz0)‖ :=
        mul_pos (norm_pos_iff.2 hz0) (norm_pos_iff.2 (hgsphere _ (unitize z hz0).property))
      linarith
  · rw [mem_sphere_zero_iff_norm] at hz
    have hz0 : z ≠ 0 := norm_ne_zero_iff.1 (by linarith)
    simp only [gTilde, dite_eq_right hz0, hz, sub_self, zero_add, one_mul]
    rw [hθ (unitize z hz0), hu (unitize z hz0)]
    have hunit : (unitize z hz0 : ℂ) = z := by simp [coe_unitize, hz]
    rw [hunit, Complex.real_smul, ← mul_assoc, ← Complex.ofReal_mul,
      mul_inv_cancel₀ (norm_ne_zero_iff.2 (hgsphere z (mem_sphere_zero_iff_norm.2 hz))),
      Complex.ofReal_one, one_mul]

end DiskExtension

end PaperLib.PoincareHopf
