module

public import PaperLib.Geometry.EuclideanConeSurface.EquilateralCharts

import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import TauCeti.Analysis.Analytic.Inverse
import TauCeti.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Face-Center Disk Embeddings for Equilateral Surfaces

Constructs the open Euclidean disk embeddings `TauCeti.equilateralFaceEmbed` around the centers of
faces of `TauCeti.EquilateralSurface M hconn`, gluing the `k = M.faceDegree f` isosceles wedges
around `faceCenter f` via Euclidean rotations of angle `2π / k` and proving continuity and
injectivity.

## Main declarations

- `TauCeti.faceCycleDart`, `TauCeti.faceSectorToWedge`, `TauCeti.wedgeToFaceSector`,
  `TauCeti.faceCenterBall`, `TauCeti.equilateralFaceEmbed`,
  `TauCeti.equilateralFaceEmbed_zero`, `TauCeti.continuous_equilateralFaceEmbed`,
  `TauCeti.equilateralFaceEmbed_injective`.
-/

public section
open PaperLib
noncomputable section

open Complex Metric Real Set TopologicalSpace Topology unitInterval
open scoped Manifold

namespace TauCeti

section FaceStarEmbed

variable {M : RibbonGraph.{0}} (hconn : M.IsConnected)
  (hface : ∀ f : M.Face, 3 ≤ M.faceDegree f)

/-- Canonical base dart on the boundary of face `f : M.Face`. -/
def faceBaseDart (M : RibbonGraph.{0}) (f : M.Face) : M.D :=
  (M.faceOf_surjective f).choose

@[simp]
theorem faceOf_faceBaseDart (M : RibbonGraph.{0}) (f : M.Face) :
    M.faceOf (faceBaseDart M f) = f :=
  (M.faceOf_surjective f).choose_spec

private theorem faceOf_facePerm_pow (M : RibbonGraph.{0}) (j : ℕ) (d : M.D) :
    M.faceOf ((M.facePerm ^ j) d) = M.faceOf d := by
  induction j with
  | zero => rfl
  | succ n ih => rw [pow_succ', Equiv.Perm.mul_apply, M.faceOf_facePerm, ih]

/-- The `j`-th dart around face `f : M.Face` in cyclic `M.facePerm` order. -/
def faceCycleDart (M : RibbonGraph.{0}) (f : M.Face) (j : Fin (M.faceDegree f)) : M.D :=
  (M.facePerm ^ j.val) (faceBaseDart M f)

@[simp]
theorem faceOf_faceCycleDart (M : RibbonGraph.{0}) (f : M.Face) (j : Fin (M.faceDegree f)) :
    M.faceOf (faceCycleDart M f j) = f := by
  rw [faceCycleDart, faceOf_facePerm_pow, faceOf_faceBaseDart]

theorem faceCycleDart_injective (M : RibbonGraph.{0}) (f : M.Face) :
    Function.Injective (faceCycleDart M f) := by
  intro j₁ j₂ h
  have hper : Function.minimalPeriod M.facePerm (faceBaseDart M f) = M.faceDegree f := by
    rw [← M.faceDegree_faceOf_eq_minimalPeriod, faceOf_faceBaseDart]
  have hiter : M.facePerm^[j₁.val] (faceBaseDart M f) = M.facePerm^[j₂.val] (faceBaseDart M f) := by
    simpa only [faceCycleDart, Equiv.Perm.coe_pow] using h
  exact Fin.ext ((Function.iterate_eq_iterate_iff_of_lt_minimalPeriod
    (hper.symm ▸ j₁.isLt) (hper.symm ▸ j₂.isLt)).mp hiter)

private theorem exists_lt_minimalPeriod_of_sameCycle {α : Type*} {g : Equiv.Perm α} {x y : α}
    (hp : 0 < Function.minimalPeriod g x) (hsc : g.SameCycle x y) :
    ∃ m < Function.minimalPeriod g x, (g ^ m) x = y := by
  obtain ⟨i, hi_eq⟩ := hsc
  set p := Function.minimalPeriod g x
  have hpZ : (0 : ℤ) < (p : ℤ) := Int.natCast_pos.mpr hp
  set r : ℤ := i % (p : ℤ)
  have hr0 : 0 ≤ r := Int.emod_nonneg i hpZ.ne'
  have hr_lt : r < (p : ℤ) := Int.emod_lt_of_pos i hpZ
  have h1 : (g ^ (p : ℤ)) x = x := by rw [zpow_natCast]; exact Function.iterate_minimalPeriod
  have hinv : (g ^ (-(p : ℤ))) x = x := by rw [zpow_neg, Equiv.Perm.inv_eq_iff_eq]; exact h1.symm
  have hper_zpow : ∀ q : ℤ, (g ^ ((p : ℤ) * q)) x = x := fun q ↦ by
    induction q using Int.induction_on with
    | zero => simp
    | succ n ih => rw [mul_add, mul_one, zpow_add, Equiv.Perm.mul_apply, h1, ih]
    | pred n ih => rw [mul_sub, mul_one, sub_eq_add_neg, zpow_add, Equiv.Perm.mul_apply, hinv, ih]
  refine ⟨r.toNat, by omega, ?_⟩
  rw [← hi_eq]
  have hdiv : i = r + (p : ℤ) * (i / (p : ℤ)) := by linarith [Int.mul_ediv_add_emod i (p : ℤ)]
  conv_rhs => rw [hdiv, zpow_add, Equiv.Perm.mul_apply, hper_zpow]
  rw [← zpow_natCast, Int.toNat_of_nonneg hr0]

theorem existsUnique_faceCycleDart (M : RibbonGraph.{0}) (d : M.D) :
    ∃! j : Fin (M.faceDegree (M.faceOf d)), faceCycleDart M (M.faceOf d) j = d := by
  have hsc : M.facePerm.SameCycle (faceBaseDart M (M.faceOf d)) d := by
    rw [← M.faceOf_eq_faceOf_iff, faceOf_faceBaseDart]
  have hper : Function.minimalPeriod M.facePerm (faceBaseDart M (M.faceOf d)) =
      M.faceDegree (M.faceOf d) := by
    rw [← M.faceDegree_faceOf_eq_minimalPeriod, faceOf_faceBaseDart]
  obtain ⟨m, hm_lt, hm_eq⟩ := exists_lt_minimalPeriod_of_sameCycle
    (hper.symm ▸ M.faceDegree_pos (M.faceOf d)) hsc
  exact ⟨⟨m, hper ▸ hm_lt⟩, hm_eq, fun j hj ↦
    faceCycleDart_injective M (M.faceOf d) (hj.trans hm_eq.symm)⟩

private theorem finRotate_val_eq {k : ℕ} (hk : 0 < k) (j : Fin k) :
    (finRotate k j).val = if j.val + 1 < k then j.val + 1 else 0 := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  split_ifs with h
  · have hlt : j.val < n := by omega
    have hj : j = ⟨j.val, Nat.lt_succ_of_lt hlt⟩ := rfl
    rw [hj, finRotate_of_lt hlt]
  · have hj : j = Fin.last n := Fin.ext (by simp [Fin.val_last]; omega)
    rw [hj, finRotate_last]; rfl

theorem facePerm_faceCycleDart (M : RibbonGraph.{0}) (f : M.Face) (j : Fin (M.faceDegree f)) :
    M.facePerm (faceCycleDart M f j) = faceCycleDart M f (finRotate (M.faceDegree f) j) := by
  have hper : Function.minimalPeriod M.facePerm (faceBaseDart M f) = M.faceDegree f := by
    rw [← M.faceDegree_faceOf_eq_minimalPeriod, faceOf_faceBaseDart]
  rw [faceCycleDart, faceCycleDart, ← Equiv.Perm.mul_apply, ← pow_succ',
    finRotate_val_eq (M.faceDegree_pos f)]
  split_ifs with hlt
  · rfl
  · have hj_last : j.val + 1 = M.faceDegree f := by omega
    rw [pow_zero, Equiv.Perm.one_apply, hj_last, ← hper]
    exact Function.iterate_minimalPeriod

/-- Euclidean motion sending the `j`-th wedge of a centered regular `k`-gon to `T_k`. -/
@[expose]
def faceSectorToWedge (k : ℕ) (j : Fin k) (u : ℂ) : ℂ :=
  wedgeApex k + Complex.exp (((-(2 * Real.pi * (j : ℝ) / (k : ℝ)) : ℝ) : ℂ) * Complex.I) * u

/-- Inverse Euclidean motion sending `T_k` to the `j`-th wedge of the centered regular `k`-gon. -/
@[expose]
def wedgeToFaceSector (k : ℕ) (j : Fin k) (w : ℂ) : ℂ :=
  Complex.exp (((2 * Real.pi * (j : ℝ) / (k : ℝ) : ℝ) : ℂ) * Complex.I) * (w - wedgeApex k)

theorem faceSectorToWedge_wedgeToFaceSector (k : ℕ) (j : Fin k) (w : ℂ) :
    faceSectorToWedge k j (wedgeToFaceSector k j w) = w := by
  simp only [faceSectorToWedge, wedgeToFaceSector, ← mul_assoc, ← Complex.exp_add]
  have h0 : ((-(2 * Real.pi * (j : ℝ) / (k : ℝ)) : ℝ) : ℂ) * Complex.I +
      ((2 * Real.pi * (j : ℝ) / (k : ℝ) : ℝ) : ℂ) * Complex.I = 0 := by push_cast; ring
  rw [h0, Complex.exp_zero, one_mul]; ring

theorem wedgeToFaceSector_faceSectorToWedge (k : ℕ) (j : Fin k) (u : ℂ) :
    wedgeToFaceSector k j (faceSectorToWedge k j u) = u := by
  simp only [faceSectorToWedge, wedgeToFaceSector, add_sub_cancel_left, ← mul_assoc,
    ← Complex.exp_add]
  have h0 : ((2 * Real.pi * (j : ℝ) / (k : ℝ) : ℝ) : ℂ) * Complex.I +
      ((-(2 * Real.pi * (j : ℝ) / (k : ℝ)) : ℝ) : ℂ) * Complex.I = 0 := by push_cast; ring
  rw [h0, Complex.exp_zero, one_mul]

theorem continuous_faceSectorToWedge (k : ℕ) (j : Fin k) : Continuous (faceSectorToWedge k j) := by
  unfold faceSectorToWedge; fun_prop

theorem continuous_wedgeToFaceSector (k : ℕ) (j : Fin k) : Continuous (wedgeToFaceSector k j) := by
  unfold wedgeToFaceSector; fun_prop

theorem faceSectorToWedge_def (k : ℕ) (j : Fin k) (u : ℂ) :
    faceSectorToWedge k j u =
      wedgeApex k +
        Complex.exp (((-(2 * Real.pi * (j : ℝ) / (k : ℝ)) : ℝ) : ℂ) * Complex.I) * u := rfl

theorem wedgeToFaceSector_def (k : ℕ) (j : Fin k) (w : ℂ) :
    wedgeToFaceSector k j w =
      Complex.exp (((2 * Real.pi * (j : ℝ) / (k : ℝ) : ℝ) : ℂ) * Complex.I) *
        (w - wedgeApex k) := rfl

theorem faceSectorToWedge_finRotate {k : ℕ} (hk : 3 ≤ k) (j : Fin k) (u : ℂ) :
    faceSectorToWedge k (finRotate k j) u = spokeRotToNext k (faceSectorToWedge k j u) := by
  have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  simp only [faceSectorToWedge, spokeRotToNext_def, add_sub_cancel_left, ← mul_assoc,
    ← Complex.exp_add]
  congr 2
  rw [finRotate_val_eq (by omega)]
  split_ifs with hlt
  · push_cast; congr 1; field_simp [hk0]; ring
  · have hj_last : (j.val : ℝ) + 1 = (k : ℝ) := by exact_mod_cast (by omega : j.val + 1 = k)
    have hreal : (-(2 * Real.pi * ((0 : ℕ) : ℝ) / (k : ℝ)) : ℝ) =
        (-(2 * Real.pi / (k : ℝ))) + (-(2 * Real.pi * (j : ℝ) / (k : ℝ))) + 2 * Real.pi := by
      push_cast; field_simp [hk0]; rw [← hj_last]; ring
    have hdiff : ((-(2 * Real.pi * ((0 : ℕ) : ℝ) / (k : ℝ)) : ℝ) : ℂ) * Complex.I =
        (((-(2 * Real.pi / (k : ℝ))) + (-(2 * Real.pi * (j : ℝ) / (k : ℝ))) : ℝ) : ℂ) *
          Complex.I + 2 * Real.pi * Complex.I := by
      rw [hreal]; push_cast; ring
    rw [hdiff, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
    congr 1; push_cast; ring

/-- Open Euclidean disk `B(0, h_k / 2)` inside the centered regular `k`-gon. -/
@[expose]
def faceCenterBall (k : ℕ) : Set ℂ := Metric.ball (0 : ℂ) (equilateralApothem k / 2)

theorem zero_mem_faceCenterBall {k : ℕ} (hk : 3 ≤ k) : (0 : ℂ) ∈ faceCenterBall k :=
  Metric.mem_ball_self (half_pos (equilateralApothem_pos hk))

theorem faceSectorToWedge_im_pos_of_ball {k : ℕ} (hk : 3 ≤ k) (j : Fin k) {u : ℂ}
    (hu : u ∈ faceCenterBall k) : 0 < (faceSectorToWedge k j u).im := by
  have hh : 0 < equilateralApothem k := equilateralApothem_pos hk
  have hnorm : ‖Complex.exp (((-(2 * Real.pi * (j : ℝ) / (k : ℝ)) : ℝ) : ℂ) * Complex.I) * u‖ <
      equilateralApothem k / 2 := by
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
    exact mem_ball_zero_iff.mp hu
  have him_ge : -(equilateralApothem k / 2) <
      (Complex.exp (((-(2 * Real.pi * (j : ℝ) / (k : ℝ)) : ℝ) : ℂ) * Complex.I) * u).im :=
    neg_lt_of_abs_lt (lt_of_le_of_lt (Complex.abs_im_le_norm _) hnorm)
  rw [faceSectorToWedge, Complex.add_im, wedgeApex_im]
  linarith

/-- Closed `j`-th angular sector of `ℂ` around `0` of opening `2π / k`. -/
def faceClosedSector (k : ℕ) (j : Fin k) : Set ℂ :=
  {u : ℂ |
    (faceSectorToWedge k j u).im ≤ 2 * equilateralApothem k * (faceSectorToWedge k j u).re ∧
    (faceSectorToWedge k j u).im ≤ 2 * equilateralApothem k * (1 - (faceSectorToWedge k j u).re)}

theorem mem_faceClosedSector_iff (k : ℕ) (j : Fin k) (u : ℂ) :
    u ∈ faceClosedSector k j ↔
      (faceSectorToWedge k j u).im ≤ 2 * equilateralApothem k * (faceSectorToWedge k j u).re ∧
      (faceSectorToWedge k j u).im ≤
        2 * equilateralApothem k * (1 - (faceSectorToWedge k j u).re) :=
  Iff.rfl

theorem isClosed_faceClosedSector (k : ℕ) (j : Fin k) : IsClosed (faceClosedSector k j) :=
  (isClosed_le (Complex.continuous_im.comp (by unfold faceSectorToWedge; fun_prop))
    (continuous_const.mul (Complex.continuous_re.comp (by unfold faceSectorToWedge; fun_prop))))
  |>.inter
  (isClosed_le (Complex.continuous_im.comp (by unfold faceSectorToWedge; fun_prop))
    (continuous_const.mul (continuous_const.sub
      (Complex.continuous_re.comp (by unfold faceSectorToWedge; fun_prop)))))

private theorem faceClosedSector_iff_im_rot (k : ℕ) (j : Fin k) (u : ℂ) :
    u ∈ faceClosedSector k j ↔
      (Complex.exp (((-(2 * Real.pi * (j : ℝ) / (k : ℝ)) : ℝ) : ℂ) * Complex.I) * u).im ≤
        2 * equilateralApothem k *
          (Complex.exp (((-(2 * Real.pi * (j : ℝ) / (k : ℝ)) : ℝ) : ℂ) * Complex.I) * u).re ∧
      (Complex.exp (((-(2 * Real.pi * (j : ℝ) / (k : ℝ)) : ℝ) : ℂ) * Complex.I) * u).im ≤
        -2 * equilateralApothem k *
          (Complex.exp (((-(2 * Real.pi * (j : ℝ) / (k : ℝ)) : ℝ) : ℂ) * Complex.I) * u).re := by
  simp only [faceClosedSector, Set.mem_ofPred_eq, faceSectorToWedge, Complex.add_re,
    Complex.add_im, wedgeApex_re, wedgeApex_im]
  constructor <;> (rintro ⟨h1, h2⟩; exact ⟨by linarith, by linarith⟩)

theorem exists_mem_faceClosedSector {k : ℕ} (hk : 3 ≤ k) (u : ℂ) :
    ∃ j : Fin k, u ∈ faceClosedSector k j := by
  have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  by_cases hu0 : u = 0
  · refine ⟨⟨0, by omega⟩, ?_⟩; rw [hu0, faceClosedSector_iff_im_rot]; simp
  · set z := Complex.I * u
    let α : ℝ := z.arg + Real.pi / (k : ℝ)
    let θ : ℝ := α - 2 * Real.pi * (Int.floor (α / (2 * Real.pi)) : ℝ)
    have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
    have hθ0 : 0 ≤ θ := by
      dsimp only [θ]; linarith [(le_div_iff₀ h2pi).mp (Int.floor_le (α / (2 * Real.pi)))]
    have hθ_lt : θ < 2 * Real.pi := by
      dsimp only [θ]; linarith [(div_lt_iff₀ h2pi).mp (Int.lt_floor_add_one (α / (2 * Real.pi)))]
    let qθ : ℝ := (k : ℝ) * θ / (2 * Real.pi)
    have hq0 : 0 ≤ qθ := by positivity
    have hq_lt : qθ < (k : ℝ) := by rw [div_lt_iff₀ h2pi]; nlinarith [Real.pi_pos]
    let j : Fin k := ⟨Nat.floor qθ, (Nat.floor_lt hq0).mpr hq_lt⟩
    refine ⟨j, ?_⟩
    rw [faceClosedSector_iff_im_rot]
    have hj_le : 2 * Real.pi * (j : ℝ) / (k : ℝ) ≤ θ := by
      rw [div_le_iff₀ hkpos]; dsimp only [j]; linarith [(le_div_iff₀ h2pi).mp (Nat.floor_le hq0)]
    have hj_lt : θ < 2 * Real.pi * ((j : ℝ) + 1) / (k : ℝ) := by
      rw [lt_div_iff₀ hkpos]; dsimp only [j]
      linarith [(div_lt_iff₀ h2pi).mp (Nat.lt_floor_add_one qθ)]
    set φ : ℝ := z.arg - 2 * Real.pi * (j : ℝ) / (k : ℝ) -
      2 * Real.pi * (Int.floor (α / (2 * Real.pi)) : ℝ)
    have hφ_ge : -(Real.pi / (k : ℝ)) ≤ φ := by
      have : φ = θ - 2 * Real.pi * (j : ℝ) / (k : ℝ) - Real.pi / (k : ℝ) := by
        dsimp only [φ, θ, α]; ring
      linarith
    have hφ_le : φ ≤ Real.pi / (k : ℝ) := by
      have h1 : 2 * Real.pi * ((j : ℝ) + 1) / (k : ℝ) - 2 * Real.pi * (j : ℝ) / (k : ℝ) =
          Real.pi / (k : ℝ) + Real.pi / (k : ℝ) := by ring
      have h2 : φ = θ - 2 * Real.pi * (j : ℝ) / (k : ℝ) - Real.pi / (k : ℝ) := by
        dsimp only [φ, θ, α]; ring
      linarith
    set v := Complex.exp (((-(2 * Real.pi * (j : ℝ) / (k : ℝ)) : ℝ) : ℂ) * Complex.I) * u
    have hiv : Complex.I * v = (‖z‖ : ℂ) * Complex.exp ((φ : ℂ) * Complex.I) := by
      have hz_pol : z = (‖z‖ : ℂ) * Complex.exp ((z.arg : ℂ) * Complex.I) :=
        (Complex.norm_mul_exp_arg_mul_I z).symm
      calc Complex.I * v
          = Complex.exp (((-(2 * Real.pi * (j : ℝ) / (k : ℝ)) : ℝ) : ℂ) * Complex.I) * z := by
              dsimp only [v, z]; ring
        _ = Complex.exp (((-(2 * Real.pi * (j : ℝ) / (k : ℝ)) : ℝ) : ℂ) * Complex.I) *
              ((‖z‖ : ℂ) * Complex.exp ((z.arg : ℂ) * Complex.I)) := by rw [← hz_pol]
        _ = (‖z‖ : ℂ) * (Complex.exp (((-(2 * Real.pi * (j : ℝ) / (k : ℝ)) : ℝ) : ℂ) * Complex.I) *
              Complex.exp ((z.arg : ℂ) * Complex.I)) := by ring
        _ = (‖z‖ : ℂ) * Complex.exp ((φ : ℂ) * Complex.I) := by
              congr 1; rw [← Complex.exp_add]
              have hdiff : ((-(2 * Real.pi * (j : ℝ) / (k : ℝ)) : ℝ) : ℂ) * Complex.I +
                  (z.arg : ℂ) * Complex.I =
                  (φ : ℂ) * Complex.I +
                    (Int.floor (α / (2 * Real.pi)) : ℤ) * (2 * Real.pi * Complex.I) := by
                dsimp only [φ]; push_cast; ring
              rw [hdiff, Complex.exp_add, Complex.exp_intCast_mul, Complex.exp_two_pi_mul_I,
                  one_zpow,
                mul_one]
    have hre_iv : (Complex.I * v).re = -v.im := by simp
    have him_iv : (Complex.I * v).im = v.re := by simp
    rw [hiv, Complex.exp_ofReal_mul_I] at hre_iv him_iv
    simp only [Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, sub_zero, mul_one, add_zero,
      zero_add] at hre_iv him_iv
    have hvim : v.im = -‖z‖ * Real.cos φ := by linarith
    have hvre : v.re = ‖z‖ * Real.sin φ := by linarith
    have hsin_pos : 0 < Real.sin (Real.pi / (k : ℝ)) :=
      sin_pi_div_pos (by exact_mod_cast (by omega : 1 < k))
    have hcos_pos : 0 < Real.cos (Real.pi / (k : ℝ)) :=
      cos_pi_div_pos (by exact_mod_cast (by omega : 2 < k))
    have hle_pi2 : Real.pi / (k : ℝ) ≤ Real.pi / 2 :=
      (div_le_div_iff₀ hkpos two_pos).mpr (by
        have : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 2 ≤ k)
        nlinarith [Real.pi_pos])
    have hcos_le : Real.cos (Real.pi / (k : ℝ)) ≤ Real.cos φ := by
      rw [← Real.cos_abs φ]
      exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg φ) (by linarith [Real.pi_pos])
        (abs_le.mpr ⟨hφ_ge, hφ_le⟩)
    have hsin_abs : |Real.sin φ| ≤ Real.sin (Real.pi / (k : ℝ)) := by
      have habs_sin : |Real.sin φ| = Real.sin |φ| := by
        rcases le_total 0 φ with h0 | h0
        · rw [abs_of_nonneg h0, abs_of_nonneg (Real.sin_nonneg_of_mem_Icc
            ⟨h0, by linarith [Real.pi_pos]⟩)]
        · have hneg : |φ| = -φ := abs_of_nonpos h0
          have hsin_nn : 0 ≤ Real.sin |φ| := Real.sin_nonneg_of_mem_Icc ⟨abs_nonneg φ,
            le_trans (abs_le.mpr ⟨hφ_ge, hφ_le⟩) (by linarith [Real.pi_pos])⟩
          have h1 : Real.sin φ = -Real.sin |φ| := by rw [hneg, Real.sin_neg, neg_neg]
          rw [h1, abs_neg, abs_of_nonneg hsin_nn]
      rw [habs_sin]
      exact Real.sin_le_sin_of_le_of_le_pi_div_two
        (le_trans (by linarith [Real.pi_pos] : -(Real.pi / 2) ≤ 0) (abs_nonneg φ)) hle_pi2
        (abs_le.mpr ⟨hφ_ge, hφ_le⟩)
    have hnorm_nn : 0 ≤ ‖z‖ := norm_nonneg z
    change v.im ≤ 2 * equilateralApothem k * v.re ∧ v.im ≤ -2 * equilateralApothem k * v.re
    rw [hvim, hvre, equilateralApothem_def]
    have hbound1 : Real.cos (Real.pi / (k : ℝ)) * Real.sin φ ≤
        Real.sin (Real.pi / (k : ℝ)) * Real.cos φ :=
      le_trans (mul_le_mul_of_nonneg_left (le_abs_self _) hcos_pos.le)
        (le_trans (mul_le_mul_of_nonneg_left hsin_abs hcos_pos.le)
          (by rw [mul_comm]; exact mul_le_mul_of_nonneg_left hcos_le hsin_pos.le))
    have hbound2 : Real.cos (Real.pi / (k : ℝ)) * (-Real.sin φ) ≤
        Real.sin (Real.pi / (k : ℝ)) * Real.cos φ :=
      le_trans (mul_le_mul_of_nonneg_left (neg_le_abs _) hcos_pos.le)
        (le_trans (mul_le_mul_of_nonneg_left hsin_abs hcos_pos.le)
          (by rw [mul_comm]; exact mul_le_mul_of_nonneg_left hcos_le hsin_pos.le))
    constructor
    · have : 2 * (Real.cos (Real.pi / (k : ℝ)) / (2 * Real.sin (Real.pi / (k : ℝ)))) *
          (‖z‖ * Real.sin φ) =
          ‖z‖ * (Real.cos (Real.pi / (k : ℝ)) * Real.sin φ) / Real.sin (Real.pi / (k : ℝ)) := by
        field_simp [hsin_pos.ne']
      rw [this, le_div_iff₀ hsin_pos]; nlinarith
    · have : -2 * (Real.cos (Real.pi / (k : ℝ)) / (2 * Real.sin (Real.pi / (k : ℝ)))) *
          (‖z‖ * Real.sin φ) =
          ‖z‖ * (Real.cos (Real.pi / (k : ℝ)) * (-Real.sin φ)) / Real.sin (Real.pi / (k : ℝ)) := by
        field_simp [hsin_pos.ne']
      rw [this, le_div_iff₀ hsin_pos]; nlinarith

theorem wedgeToStd_faceCenterBall_mem {k : ℕ} (hk : 3 ≤ k) {j : Fin k} {u : ℂ}
    (hu_ball : u ∈ faceCenterBall k) (hu_sec : u ∈ faceClosedSector k j) :
    wedgeToStd k (faceSectorToWedge k j u) ∈ stdTriangle := by
  rw [wedgeToStd_mem_stdTriangle_iff hk]
  exact ⟨(faceSectorToWedge_im_pos_of_ball hk j hu_ball).le, hu_sec.1, hu_sec.2⟩

/-- Sector evaluation of the face-center disk embedding. -/
def equilateralFaceSectorFn (hconn : M.IsConnected) (hface : ∀ f : M.Face, 3 ≤ M.faceDegree f)
    (f : M.Face) (j : Fin (M.faceDegree f)) (u : faceCenterBall (M.faceDegree f))
    (hu : u.val ∈ faceClosedSector (M.faceDegree f) j) : EquilateralSurface M hconn :=
  equilateralQuotMk (hconn := hconn) (faceCycleDart M f j)
    ⟨wedgeToStd (M.faceDegree f) (faceSectorToWedge (M.faceDegree f) j u.val),
      wedgeToStd_faceCenterBall_mem (hface f) u.property hu⟩

private theorem arg_iv_le_pi_div {k : ℕ} (hk : 3 ≤ k) {v : ℂ} (hv_ne : v ≠ 0)
    (hsec : v.im ≤ 2 * equilateralApothem k * v.re ∧ v.im ≤ -2 * equilateralApothem k * v.re) :
    |(Complex.I * v).arg| ≤ Real.pi / (k : ℝ) := by
  have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hiv_ne : Complex.I * v ≠ 0 := mul_ne_zero Complex.I_ne_zero hv_ne
  have hre_pos : 0 < (Complex.I * v).re := by
    have hre_eq : (Complex.I * v).re = -v.im := by simp
    rw [hre_eq]
    rcases lt_trichotomy v.re 0 with hneg | hzero | hpos
    · nlinarith [hsec.1, equilateralApothem_pos hk]
    · rw [hzero, mul_zero] at hsec
      have him_lt : v.im < 0 := lt_of_le_of_ne hsec.1 fun him0 ↦ hv_ne (Complex.ext hzero him0)
      linarith
    · nlinarith [hsec.2, equilateralApothem_pos hk]
  have habs_arg_lt : |(Complex.I * v).arg| < Real.pi / 2 :=
    abs_lt.mpr ⟨Complex.neg_pi_div_two_lt_arg_iff.mpr (Or.inl hre_pos),
      Complex.arg_lt_pi_div_two_iff.mpr (Or.inl hre_pos)⟩
  have hcos_pos : 0 < Real.cos (Real.pi / (k : ℝ)) :=
    cos_pi_div_pos (by exact_mod_cast (by omega : 2 < k))
  have hsin_pos : 0 < Real.sin (Real.pi / (k : ℝ)) :=
    sin_pi_div_pos (by exact_mod_cast (by omega : 1 < k))
  have him_le : |(Complex.I * v).im| * Real.cos (Real.pi / (k : ℝ)) ≤
      (Complex.I * v).re * Real.sin (Real.pi / (k : ℝ)) := by
    have hre_eq : (Complex.I * v).re = -v.im := by simp
    have him_eq : (Complex.I * v).im = v.re := by simp
    rw [hre_eq, him_eq]
    have h2h : 2 * equilateralApothem k * Real.sin (Real.pi / (k : ℝ)) =
        Real.cos (Real.pi / (k : ℝ)) := by
      rw [equilateralApothem_def]; field_simp [hsin_pos.ne']
    rcases le_total 0 v.re with h0 | h0
    · rw [abs_of_nonneg h0]; nlinarith [mul_le_mul_of_nonneg_right hsec.2 hsin_pos.le]
    · rw [abs_of_nonpos h0]; nlinarith [mul_le_mul_of_nonneg_right hsec.1 hsin_pos.le]
  have hcos_arg : (Complex.I * v).re = ‖Complex.I * v‖ * Real.cos |(Complex.I * v).arg| := by
    rw [Real.cos_abs, Complex.cos_arg hiv_ne, mul_div_cancel₀ _ (norm_ne_zero_iff.mpr hiv_ne)]
  have hsin_arg : |(Complex.I * v).im| = ‖Complex.I * v‖ * Real.sin |(Complex.I * v).arg| := by
    have habs_im : |(Complex.I * v).im| = ‖Complex.I * v‖ * |Real.sin (Complex.I * v).arg| := by
      have hs := Complex.sin_arg (Complex.I * v)
      have : (Complex.I * v).im = ‖Complex.I * v‖ * Real.sin (Complex.I * v).arg := by
        rw [hs, mul_div_cancel₀ _ (norm_ne_zero_iff.mpr hiv_ne)]
      rw [this, abs_mul, abs_norm]
    have hsin_abs_eq : |Real.sin (Complex.I * v).arg| = Real.sin |(Complex.I * v).arg| := by
      rcases le_total 0 (Complex.I * v).arg with h0 | h0
      · rw [abs_of_nonneg h0, abs_of_nonneg (Real.sin_nonneg_of_mem_Icc
          ⟨h0, le_trans (le_abs_self _) (by linarith [habs_arg_lt, Real.pi_pos])⟩)]
      · have hneg : |(Complex.I * v).arg| = -(Complex.I * v).arg := abs_of_nonpos h0
        have hsin_nn : 0 ≤ Real.sin |(Complex.I * v).arg| :=
          Real.sin_nonneg_of_mem_Icc ⟨abs_nonneg _, by linarith [habs_arg_lt, Real.pi_pos]⟩
        have h1 : Real.sin (Complex.I * v).arg = -Real.sin |(Complex.I * v).arg| := by
          rw [hneg, Real.sin_neg, neg_neg]
        rw [h1, abs_neg, abs_of_nonneg hsin_nn]
    rw [habs_im, hsin_abs_eq]
  rw [hcos_arg, hsin_arg] at him_le
  have hnorm_pos : 0 < ‖Complex.I * v‖ := norm_pos_iff.mpr hiv_ne
  have htan_le : Real.sin |(Complex.I * v).arg| * Real.cos (Real.pi / (k : ℝ)) ≤
      Real.cos |(Complex.I * v).arg| * Real.sin (Real.pi / (k : ℝ)) := by nlinarith
  by_contra hgt; push Not at hgt
  have hpos_diff : 0 < |(Complex.I * v).arg| - Real.pi / (k : ℝ) := by linarith
  have hlt_pi : |(Complex.I * v).arg| - Real.pi / (k : ℝ) < Real.pi := by
    linarith [habs_arg_lt, div_pos Real.pi_pos hkpos, Real.pi_pos]
  have hsin_diff := Real.sin_pos_of_pos_of_lt_pi hpos_diff hlt_pi
  rw [Real.sin_sub] at hsin_diff
  linarith

private theorem spokeRotToNext_im_of_bary0_eq_zero {k : ℕ} (hk : 3 ≤ k) {w : ℂ}
    (ha0 : stdTriBary 0 (wedgeToStd k w) = 0) :
    (spokeRotToNext k w).im = w.im := by
  have hh : 0 < equilateralApothem k := equilateralApothem_pos hk
  set c := w.im / equilateralApothem k
  have hba : 1 - w.re - w.im / (2 * equilateralApothem k) = 0 := by
    rw [← (stdTriBary_wedgeToStd k w).1]; exact ha0
  have hw_ray : w = wedgeApex k + ((1 - c : ℝ) : ℂ) * (1 - wedgeApex k) := by
    apply Complex.ext
    · simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.sub_re,
        Complex.one_re, Complex.ofReal_im, Complex.sub_im, Complex.one_im, wedgeApex_re,
        wedgeApex_im, zero_mul, sub_zero]
      have hc2 : w.im / (2 * equilateralApothem k) = c / 2 := by dsimp only [c]; ring
      linarith
    · simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
        Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im, wedgeApex_re,
        wedgeApex_im, zero_mul, add_zero]
      have hc_im : c * equilateralApothem k = w.im := div_mul_cancel₀ w.im hh.ne'
      linarith
  have hrot : spokeRotToNext k w =
      wedgeApex k + ((1 - c : ℝ) : ℂ) * (0 - wedgeApex k) := by
    conv_lhs => rw [spokeRotToNext_def, hw_ray]
    rw [add_sub_cancel_left, ← mul_assoc, mul_comm (Complex.exp _) ((1 - c : ℝ) : ℂ), mul_assoc,
      exp_neg_two_pi_div_mul_sub_wedgeApex hk]
  rw [hrot]
  simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
    Complex.sub_re, Complex.zero_re, Complex.sub_im, Complex.zero_im, wedgeApex_re,
    wedgeApex_im, zero_mul, add_zero]
  have hc_im : c * equilateralApothem k = w.im := div_mul_cancel₀ w.im hh.ne'
  linarith

private theorem equilateralFaceSectorFn_eq_finRotate_of_arg (f : M.Face)
    (ja : Fin (M.faceDegree f)) (u : faceCenterBall (M.faceDegree f)) (hu0 : u.val ≠ 0)
    (ha_sec : u.val ∈ faceClosedSector (M.faceDegree f) ja)
    (hrot_sec : u.val ∈ faceClosedSector (M.faceDegree f) (finRotate (M.faceDegree f) ja))
    (harg_eq : (Complex.I *
      (Complex.exp (((-(2 * Real.pi * (ja : ℝ) / (M.faceDegree f : ℝ)) : ℝ) : ℂ) *
        Complex.I) * u.val)).arg = Real.pi / (M.faceDegree f : ℝ)) :
    equilateralFaceSectorFn hconn hface f ja u ha_sec =
      equilateralFaceSectorFn hconn hface f (finRotate (M.faceDegree f) ja) u hrot_sec := by
  have hk : 3 ≤ M.faceDegree f := hface f
  have hh : 0 < equilateralApothem (M.faceDegree f) := equilateralApothem_pos hk
  set va := Complex.exp (((-(2 * Real.pi * (ja : ℝ) / (M.faceDegree f : ℝ)) : ℝ) : ℂ) *
    Complex.I) * u.val
  have hiva_ne : Complex.I * va ≠ 0 :=
    mul_ne_zero Complex.I_ne_zero (mul_ne_zero (Complex.exp_ne_zero _) hu0)
  have hcos := Complex.cos_arg hiva_ne
  have hsin := Complex.sin_arg (Complex.I * va)
  rw [harg_eq] at hcos hsin
  have hre_iva : (Complex.I * va).re = -va.im := by simp
  have him_iva : (Complex.I * va).im = va.re := by simp
  rw [hre_iva] at hcos; rw [him_iva] at hsin
  have hnorm_ne : ‖Complex.I * va‖ ≠ 0 := norm_ne_zero_iff.mpr hiva_ne
  have hva_im : -va.im = ‖Complex.I * va‖ * Real.cos (Real.pi / (M.faceDegree f : ℝ)) := by
    field_simp [hnorm_ne] at hcos; linarith
  have hva_re : va.re = ‖Complex.I * va‖ * Real.sin (Real.pi / (M.faceDegree f : ℝ)) := by
    field_simp [hnorm_ne] at hsin; linarith
  have hva_rel : va.im = -2 * equilateralApothem (M.faceDegree f) * va.re := by
    rw [equilateralApothem_def, hva_re]
    have hs : Real.sin (Real.pi / (M.faceDegree f : ℝ)) ≠ 0 :=
      (sin_pi_div_pos (by exact_mod_cast (by omega : 1 < M.faceDegree f))).ne'
    have : -2 * (Real.cos (Real.pi / (M.faceDegree f : ℝ)) /
        (2 * Real.sin (Real.pi / (M.faceDegree f : ℝ)))) *
        (‖Complex.I * va‖ * Real.sin (Real.pi / (M.faceDegree f : ℝ))) =
        -(‖Complex.I * va‖ * Real.cos (Real.pi / (M.faceDegree f : ℝ))) := by field_simp [hs]
    linarith
  set wa := faceSectorToWedge (M.faceDegree f) ja u.val
  have hwa_re : wa.re = 1 / 2 + va.re := by
    change (wedgeApex (M.faceDegree f) + va).re = 1 / 2 + va.re
    rw [Complex.add_re, wedgeApex_re]
  have hwa_im : wa.im = equilateralApothem (M.faceDegree f) + va.im := by
    change (wedgeApex (M.faceDegree f) + va).im = equilateralApothem (M.faceDegree f) + va.im
    rw [Complex.add_im, wedgeApex_im]
  have hwa_line : wa.im = 2 * equilateralApothem (M.faceDegree f) * (1 - wa.re) := by
    rw [hwa_re, hwa_im, hva_rel]; ring
  have hva_re_pos : 0 < va.re := by
    rw [hva_re]
    exact mul_pos (norm_pos_iff.mpr hiva_ne)
      (sin_pi_div_pos (by exact_mod_cast (by omega : 1 < M.faceDegree f)))
  have ha0_wa : stdTriBary 0 (wedgeToStd (M.faceDegree f) wa) = 0 := by
    rw [(stdTriBary_wedgeToStd _ wa).1, hwa_line]; field_simp [hh.ne']; ring
  have hwa_spoke : wa ∈ spokeDiamond (M.faceDegree (M.faceOf (faceCycleDart M f ja))) := by
    rw [faceOf_faceCycleDart, mem_spokeDiamond_iff]
    refine ⟨⟨faceSectorToWedge_im_pos_of_ball hk ja u.property, ?_⟩,
      ⟨by rw [← faceSectorToWedge_finRotate hk]
          exact faceSectorToWedge_im_pos_of_ball hk _ u.property, ?_⟩⟩
    · rw [hwa_re, hwa_im, hva_rel]
      have : 0 < 4 * equilateralApothem (M.faceDegree f) * va.re := by positivity
      linarith
    · have hb1_0 : stdTriBary 1 (wedgeToStd (M.faceDegree f)
          (spokeRotToNext (M.faceDegree f) wa)) = 0 := by
        rw [spokeRotToNext_bary1_eq_neg_bary0 hk, ha0_wa, neg_zero]
      have hb_rot := (stdTriBary_wedgeToStd (M.faceDegree f)
        (spokeRotToNext (M.faceDegree f) wa)).2.1
      have hw'_re : (spokeRotToNext (M.faceDegree f) wa).re =
          (spokeRotToNext (M.faceDegree f) wa).im / (2 * equilateralApothem (M.faceDegree f)) := by
        linarith
      have hw'_im : (spokeRotToNext (M.faceDegree f) wa).im = wa.im :=
        spokeRotToNext_im_of_bary0_eq_zero hk ha0_wa
      have hwa_im_lt : wa.im < equilateralApothem (M.faceDegree f) := by
        rw [hwa_im, hva_rel]
        have : 0 < 2 * equilateralApothem (M.faceDegree f) * va.re := by positivity
        linarith
      rw [hw'_re, hw'_im]
      have : 2 * equilateralApothem (M.faceDegree f) *
          (1 - wa.im / (2 * equilateralApothem (M.faceDegree f))) =
          2 * equilateralApothem (M.faceDegree f) - wa.im := by
        field_simp [hh.ne']
      linarith
  have hline := equilateralSpokeEmbed_on_line hconn hface (faceCycleDart M f ja)
    ⟨wa, hwa_spoke⟩ (by simpa only [faceOf_faceCycleDart] using hwa_line)
  dsimp only [equilateralFaceSectorFn]
  have hd_next : M.facePerm (faceCycleDart M f ja) =
      faceCycleDart M f (finRotate (M.faceDegree f) ja) :=
    facePerm_faceCycleDart M f ja
  have hz_left : (⟨wedgeToStd (M.faceDegree (M.faceOf (faceCycleDart M f ja))) wa,
      wedgeToStd_mem_of_spokeDiamond_left (hface _) hwa_spoke
        (by simpa only [faceOf_faceCycleDart] using hwa_line.le)⟩ : stdTriangle) =
      ⟨wedgeToStd (M.faceDegree f) wa, wedgeToStd_faceCenterBall_mem hk u.property ha_sec⟩ := by
    apply Subtype.ext; dsimp only; rw [faceOf_faceCycleDart]
  have hz_right : (⟨wedgeToStd (M.faceDegree (M.faceOf (faceCycleDart M f ja)))
        (spokeRotToNext (M.faceDegree (M.faceOf (faceCycleDart M f ja))) wa),
      wedgeToStd_spokeRotToNext_mem_of_spokeDiamond_right (hface _) hwa_spoke
        (by simpa only [faceOf_faceCycleDart] using hwa_line.ge)⟩ : stdTriangle) =
      ⟨wedgeToStd (M.faceDegree f)
        (faceSectorToWedge (M.faceDegree f) (finRotate (M.faceDegree f) ja) u.val),
        wedgeToStd_faceCenterBall_mem hk u.property hrot_sec⟩ := by
    apply Subtype.ext; dsimp only
    rw [faceOf_faceCycleDart, ← faceSectorToWedge_finRotate hk]
  rw [hz_left, hz_right, hd_next] at hline
  exact hline

theorem equilateralFaceSectorFn_eq_iff (f : M.Face)
    (j₁ j₂ : Fin (M.faceDegree f)) (u₁ u₂ : faceCenterBall (M.faceDegree f))
    (h₁ : u₁.val ∈ faceClosedSector (M.faceDegree f) j₁)
    (h₂ : u₂.val ∈ faceClosedSector (M.faceDegree f) j₂) :
    equilateralFaceSectorFn hconn hface f j₁ u₁ h₁ =
      equilateralFaceSectorFn hconn hface f j₂ u₂ h₂ ↔ u₁ = u₂ := by
  have hk : 3 ≤ M.faceDegree f := hface f
  have hkpos : (0 : ℝ) < (M.faceDegree f : ℝ) := by exact_mod_cast (by omega : 0 < M.faceDegree f)
  have hh : 0 < equilateralApothem (M.faceDegree f) := equilateralApothem_pos hk
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · dsimp only [equilateralFaceSectorFn] at h
    rw [equilateralQuotMk_eq_iff] at h
    have hb1 := stdTriBary_wedgeToStd (M.faceDegree f) (faceSectorToWedge
        (M.faceDegree f) j₁ u₁.val)
    have hb2 := stdTriBary_wedgeToStd (M.faceDegree f) (faceSectorToWedge
        (M.faceDegree f) j₂ u₂.val)
    have him1_pos : 0 < (faceSectorToWedge (M.faceDegree f) j₁ u₁.val).im :=
      faceSectorToWedge_im_pos_of_ball hk j₁ u₁.property
    have hc1_pos : 0 < stdTriBary 2
        (wedgeToStd (M.faceDegree f) (faceSectorToWedge (M.faceDegree f) j₁ u₁.val)) := by
      rw [hb1.2.2]; exact div_pos him1_pos hh
    rcases h with ⟨hc1, hc2, _⟩ | ⟨hc1, _⟩ | ⟨hc1, _⟩ | ⟨_, _, hc_eq, hs⟩ | ⟨_, _, _, heq⟩
    · change stdTriBary 2 (wedgeToStd (M.faceDegree f)
          (faceSectorToWedge (M.faceDegree f) j₁ u₁.val)) = 1 at hc1
      change stdTriBary 2 (wedgeToStd (M.faceDegree f)
          (faceSectorToWedge (M.faceDegree f) j₂ u₂.val)) = 1 at hc2
      rw [hb1.2.2, div_eq_one_iff_eq hh.ne'] at hc1
      rw [hb2.2.2, div_eq_one_iff_eq hh.ne'] at hc2
      have hw1 : faceSectorToWedge (M.faceDegree f) j₁ u₁.val = wedgeApex (M.faceDegree f) := by
        apply Complex.ext
        · have h11 := h₁.1; have h12 := h₁.2
          rw [hc1] at h11 h12; rw [wedgeApex_re]; nlinarith
        · rw [wedgeApex_im]; exact hc1
      have hw2 : faceSectorToWedge (M.faceDegree f) j₂ u₂.val = wedgeApex (M.faceDegree f) := by
        apply Complex.ext
        · have h21 := h₂.1; have h22 := h₂.2
          rw [hc2] at h21 h22; rw [wedgeApex_re]; nlinarith
        · rw [wedgeApex_im]; exact hc2
      have hu1_0 : u₁.val = 0 := by
        have := congrArg (wedgeToFaceSector (M.faceDegree f) j₁) hw1
        rwa [wedgeToFaceSector_faceSectorToWedge, wedgeToFaceSector, sub_self, mul_zero] at this
      have hu2_0 : u₂.val = 0 := by
        have := congrArg (wedgeToFaceSector (M.faceDegree f) j₂) hw2
        rwa [wedgeToFaceSector_faceSectorToWedge, wedgeToFaceSector, sub_self, mul_zero] at this
      exact Subtype.ext (hu1_0.trans hu2_0.symm)
    · change stdTriBary 2 (wedgeToStd (M.faceDegree f)
          (faceSectorToWedge (M.faceDegree f) j₁ u₁.val)) = 0 at hc1
      linarith
    · change stdTriBary 2 (wedgeToStd (M.faceDegree f)
          (faceSectorToWedge (M.faceDegree f) j₁ u₁.val)) = 0 at hc1
      linarith
    · change stdTriBary 2 (wedgeToStd (M.faceDegree f)
            (faceSectorToWedge (M.faceDegree f) j₂ u₂.val)) =
          stdTriBary 2 (wedgeToStd (M.faceDegree f)
            (faceSectorToWedge (M.faceDegree f) j₁ u₁.val)) at hc_eq
      have him_eq : (faceSectorToWedge (M.faceDegree f) j₂ u₂.val).im =
          (faceSectorToWedge (M.faceDegree f) j₁ u₁.val).im := by
        rw [hb2.2.2, hb1.2.2, div_left_inj₀ hh.ne'] at hc_eq; exact hc_eq
      rcases hs with ⟨ha1, ha2, hd_eq⟩ | ⟨hb1_0, hb2_0, hd_eq⟩ | ⟨ha1, hb2_0, hd_eq⟩ |
          ⟨hb1_0, ha2, hd_eq⟩
      · change faceCycleDart M f j₁ = faceCycleDart M f j₂ at hd_eq
        change stdTriBary 0 (wedgeToStd (M.faceDegree f)
            (faceSectorToWedge (M.faceDegree f) j₁ u₁.val)) = 0 at ha1
        change stdTriBary 0 (wedgeToStd (M.faceDegree f)
            (faceSectorToWedge (M.faceDegree f) j₂ u₂.val)) = 0 at ha2
        have hj_eq : j₁ = j₂ := faceCycleDart_injective M f hd_eq
        subst hj_eq
        have hre1 : 1 - (faceSectorToWedge (M.faceDegree f) j₁ u₁.val).re -
            (faceSectorToWedge (M.faceDegree f) j₁ u₁.val).im /
              (2 * equilateralApothem (M.faceDegree f)) = 0 := hb1.1 ▸ ha1
        have hre2 : 1 - (faceSectorToWedge (M.faceDegree f) j₁ u₂.val).re -
            (faceSectorToWedge (M.faceDegree f) j₁ u₁.val).im /
              (2 * equilateralApothem (M.faceDegree f)) = 0 := by
          rw [← him_eq, ← hb2.1]; exact ha2
        have hw_eq : faceSectorToWedge (M.faceDegree f) j₁ u₁.val =
            faceSectorToWedge (M.faceDegree f) j₁ u₂.val :=
          Complex.ext (by linarith) him_eq.symm
        exact Subtype.ext ((wedgeToFaceSector_faceSectorToWedge _ j₁ u₁.val).symm.trans
          ((congrArg (wedgeToFaceSector _ j₁) hw_eq).trans
            (wedgeToFaceSector_faceSectorToWedge _ j₁ u₂.val)))
      · change faceCycleDart M f j₁ = faceCycleDart M f j₂ at hd_eq
        change stdTriBary 1 (wedgeToStd (M.faceDegree f)
            (faceSectorToWedge (M.faceDegree f) j₁ u₁.val)) = 0 at hb1_0
        change stdTriBary 1 (wedgeToStd (M.faceDegree f)
            (faceSectorToWedge (M.faceDegree f) j₂ u₂.val)) = 0 at hb2_0
        have hj_eq : j₁ = j₂ := faceCycleDart_injective M f hd_eq
        subst hj_eq
        have hre1 : (faceSectorToWedge (M.faceDegree f) j₁ u₁.val).re -
            (faceSectorToWedge (M.faceDegree f) j₁ u₁.val).im /
              (2 * equilateralApothem (M.faceDegree f)) = 0 := hb1.2.1 ▸ hb1_0
        have hre2 : (faceSectorToWedge (M.faceDegree f) j₁ u₂.val).re -
            (faceSectorToWedge (M.faceDegree f) j₁ u₁.val).im /
              (2 * equilateralApothem (M.faceDegree f)) = 0 := by
          rw [← him_eq, ← hb2.2.1]; exact hb2_0
        have hw_eq : faceSectorToWedge (M.faceDegree f) j₁ u₁.val =
            faceSectorToWedge (M.faceDegree f) j₁ u₂.val :=
          Complex.ext (by linarith) him_eq.symm
        exact Subtype.ext ((wedgeToFaceSector_faceSectorToWedge _ j₁ u₁.val).symm.trans
          ((congrArg (wedgeToFaceSector _ j₁) hw_eq).trans
            (wedgeToFaceSector_faceSectorToWedge _ j₁ u₂.val)))
      · change faceCycleDart M f j₂ = M.facePerm (faceCycleDart M f j₁) at hd_eq
        change stdTriBary 0 (wedgeToStd (M.faceDegree f)
            (faceSectorToWedge (M.faceDegree f) j₁ u₁.val)) = 0 at ha1
        change stdTriBary 1 (wedgeToStd (M.faceDegree f)
            (faceSectorToWedge (M.faceDegree f) j₂ u₂.val)) = 0 at hb2_0
        rw [facePerm_faceCycleDart] at hd_eq
        have hj2 : j₂ = finRotate (M.faceDegree f) j₁ := faceCycleDart_injective M f hd_eq
        subst hj2
        have hrot_b1 : stdTriBary 1 (wedgeToStd (M.faceDegree f)
            (faceSectorToWedge (M.faceDegree f) (finRotate (M.faceDegree f) j₁) u₁.val)) = 0 := by
          rw [faceSectorToWedge_finRotate hk, spokeRotToNext_bary1_eq_neg_bary0 hk, ha1, neg_zero]
        have hrot_im :
            (faceSectorToWedge (M.faceDegree f) (finRotate (M.faceDegree f) j₁) u₁.val).im =
              (faceSectorToWedge (M.faceDegree f) j₁ u₁.val).im := by
          rw [faceSectorToWedge_finRotate hk]; exact spokeRotToNext_im_of_bary0_eq_zero hk ha1
        have hb1_rot := (stdTriBary_wedgeToStd (M.faceDegree f)
          (faceSectorToWedge (M.faceDegree f) (finRotate (M.faceDegree f) j₁) u₁.val)).2.1
        have hre1 : (faceSectorToWedge (M.faceDegree f) (finRotate (M.faceDegree f) j₁) u₁.val).re -
            (faceSectorToWedge (M.faceDegree f) j₁ u₁.val).im /
              (2 * equilateralApothem (M.faceDegree f)) = 0 := by
          rw [← hrot_im, ← hb1_rot]; exact hrot_b1
        have hre2 : (faceSectorToWedge (M.faceDegree f) (finRotate (M.faceDegree f) j₁) u₂.val).re -
            (faceSectorToWedge (M.faceDegree f) j₁ u₁.val).im /
              (2 * equilateralApothem (M.faceDegree f)) = 0 := by
          rw [← him_eq, ← hb2.2.1]; exact hb2_0
        have hw_eq : faceSectorToWedge (M.faceDegree f) (finRotate (M.faceDegree f) j₁) u₁.val =
            faceSectorToWedge (M.faceDegree f) (finRotate (M.faceDegree f) j₁) u₂.val :=
          Complex.ext (by linarith) (hrot_im.trans him_eq.symm)
        exact Subtype.ext ((wedgeToFaceSector_faceSectorToWedge _ _ u₁.val).symm.trans
          ((congrArg (wedgeToFaceSector _ _) hw_eq).trans
            (wedgeToFaceSector_faceSectorToWedge _ _ u₂.val)))
      · change faceCycleDart M f j₁ = M.facePerm (faceCycleDart M f j₂) at hd_eq
        change stdTriBary 1 (wedgeToStd (M.faceDegree f)
            (faceSectorToWedge (M.faceDegree f) j₁ u₁.val)) = 0 at hb1_0
        change stdTriBary 0 (wedgeToStd (M.faceDegree f)
            (faceSectorToWedge (M.faceDegree f) j₂ u₂.val)) = 0 at ha2
        rw [facePerm_faceCycleDart] at hd_eq
        have hj1 : j₁ = finRotate (M.faceDegree f) j₂ := faceCycleDart_injective M f hd_eq
        subst hj1
        have hrot_b1 : stdTriBary 1 (wedgeToStd (M.faceDegree f)
            (faceSectorToWedge (M.faceDegree f) (finRotate (M.faceDegree f) j₂) u₂.val)) = 0 := by
          rw [faceSectorToWedge_finRotate hk, spokeRotToNext_bary1_eq_neg_bary0 hk, ha2, neg_zero]
        have hrot_im :
            (faceSectorToWedge (M.faceDegree f) (finRotate (M.faceDegree f) j₂) u₂.val).im =
              (faceSectorToWedge (M.faceDegree f) j₂ u₂.val).im := by
          rw [faceSectorToWedge_finRotate hk]; exact spokeRotToNext_im_of_bary0_eq_zero hk ha2
        have hb2_rot := (stdTriBary_wedgeToStd (M.faceDegree f)
          (faceSectorToWedge (M.faceDegree f) (finRotate (M.faceDegree f) j₂) u₂.val)).2.1
        have hre1 : (faceSectorToWedge (M.faceDegree f) (finRotate (M.faceDegree f) j₂) u₁.val).re -
            (faceSectorToWedge (M.faceDegree f) (finRotate (M.faceDegree f) j₂) u₁.val).im /
              (2 * equilateralApothem (M.faceDegree f)) = 0 := hb1.2.1 ▸ hb1_0
        have hre2 : (faceSectorToWedge (M.faceDegree f) (finRotate (M.faceDegree f) j₂) u₂.val).re -
            (faceSectorToWedge (M.faceDegree f) (finRotate (M.faceDegree f) j₂) u₁.val).im /
              (2 * equilateralApothem (M.faceDegree f)) = 0 := by
          rw [← him_eq, ← hrot_im, ← hb2_rot]; exact hrot_b1
        have hw_eq : faceSectorToWedge (M.faceDegree f) (finRotate (M.faceDegree f) j₂) u₁.val =
            faceSectorToWedge (M.faceDegree f) (finRotate (M.faceDegree f) j₂) u₂.val :=
          Complex.ext (by linarith) (him_eq.symm.trans hrot_im.symm)
        exact Subtype.ext ((wedgeToFaceSector_faceSectorToWedge _ _ u₁.val).symm.trans
          ((congrArg (wedgeToFaceSector _ _) hw_eq).trans
            (wedgeToFaceSector_faceSectorToWedge _ _ u₂.val)))
    · have hj_eq : j₁ = j₂ := faceCycleDart_injective M f (congrArg Prod.fst heq)
      subst hj_eq
      have hval := congrArg (fun p : M.D × stdTriangle ↦ p.2.val) heq
      have hw_eq : faceSectorToWedge (M.faceDegree f) j₁ u₁.val =
          faceSectorToWedge (M.faceDegree f) j₁ u₂.val :=
        (stdToWedge_wedgeToStd hk _).symm.trans
          ((congrArg (stdToWedge _) hval).trans (stdToWedge_wedgeToStd hk _))
      exact Subtype.ext ((wedgeToFaceSector_faceSectorToWedge _ j₁ u₁.val).symm.trans
        ((congrArg (wedgeToFaceSector _ j₁) hw_eq).trans
          (wedgeToFaceSector_faceSectorToWedge _ j₁ u₂.val)))
  · subst h
    by_cases hj : j₁ = j₂
    · subst hj; rfl
    · by_cases hu0 : u₁.val = 0
      · dsimp only [equilateralFaceSectorFn]
        rw [equilateralQuotMk_eq_iff]
        have hc_one (j : Fin (M.faceDegree f)) :
            stdTriBary 2 (wedgeToStd (M.faceDegree f)
              (faceSectorToWedge (M.faceDegree f) j u₁.val)) = 1 := by
          rw [(stdTriBary_wedgeToStd _ _).2.2, hu0]
          simp only [faceSectorToWedge, mul_zero, add_zero, wedgeApex_im, div_self hh.ne']
        exact Or.inl ⟨hc_one j₁, hc_one j₂, by rw [faceOf_faceCycleDart, faceOf_faceCycleDart]⟩
      · have hsec1 := (faceClosedSector_iff_im_rot (M.faceDegree f) j₁ u₁.val).mp h₁
        have hsec2 := (faceClosedSector_iff_im_rot (M.faceDegree f) j₂ u₁.val).mp h₂
        set v₁ := Complex.exp
          (((-(2 * Real.pi * (j₁ : ℝ) / (M.faceDegree f : ℝ)) : ℝ) : ℂ) * Complex.I) * u₁.val
        set v₂ := Complex.exp
          (((-(2 * Real.pi * (j₂ : ℝ) / (M.faceDegree f : ℝ)) : ℝ) : ℂ) * Complex.I) * u₁.val
        have hv1_ne : v₁ ≠ 0 := mul_ne_zero (Complex.exp_ne_zero _) hu0
        have hv2_ne : v₂ ≠ 0 := mul_ne_zero (Complex.exp_ne_zero _) hu0
        have ha1_le := arg_iv_le_pi_div hk hv1_ne hsec1
        have ha2_le := arg_iv_le_pi_div hk hv2_ne hsec2
        have hexp_diff :
            Complex.exp ((((Complex.I * v₁).arg - (Complex.I * v₂).arg -
              2 * Real.pi * ((j₂ : ℝ) - (j₁ : ℝ)) / (M.faceDegree f : ℝ) : ℝ) : ℂ) *
                Complex.I) = 1 := by
          have hiv1 : Complex.I * v₁ =
              (‖Complex.I * v₁‖ : ℂ) * Complex.exp (((Complex.I * v₁).arg : ℂ) * Complex.I) :=
            (Complex.norm_mul_exp_arg_mul_I _).symm
          have hiv2 : Complex.I * v₂ =
              (‖Complex.I * v₂‖ : ℂ) * Complex.exp (((Complex.I * v₂).arg : ℂ) * Complex.I) :=
            (Complex.norm_mul_exp_arg_mul_I _).symm
          have hnorm_eq : ‖Complex.I * v₁‖ = ‖Complex.I * v₂‖ := by
            dsimp only [v₁, v₂]
            rw [norm_mul, norm_mul (Complex.I), Complex.norm_I, one_mul, one_mul,
              norm_mul, norm_mul, Complex.norm_exp_ofReal_mul_I, Complex.norm_exp_ofReal_mul_I]
          have hrel : Complex.I * v₁ =
              Complex.exp (((2 * Real.pi * ((j₂ : ℝ) - (j₁ : ℝ)) /
                  (M.faceDegree f : ℝ) : ℝ) : ℂ) * Complex.I) * (Complex.I * v₂) := by
            dsimp only [v₁, v₂]
            calc Complex.I * (Complex.exp
                    (((-(2 * Real.pi * (j₁ : ℝ) / (M.faceDegree f : ℝ)) : ℝ) : ℂ) * Complex.I) *
                    u₁.val)
                = (Complex.exp (((2 * Real.pi * ((j₂ : ℝ) - (j₁ : ℝ)) /
                      (M.faceDegree f : ℝ) : ℝ) : ℂ) * Complex.I) *
                    Complex.exp (((-(2 * Real.pi * (j₂ : ℝ) /
                      (M.faceDegree f : ℝ)) : ℝ) : ℂ) * Complex.I)) *
                    (Complex.I * u₁.val) := by
                  rw [← Complex.exp_add]
                  have he : ((2 * Real.pi * ((j₂ : ℝ) - (j₁ : ℝ)) /
                      (M.faceDegree f : ℝ) : ℝ) : ℂ) * Complex.I +
                      ((-(2 * Real.pi * (j₂ : ℝ) / (M.faceDegree f : ℝ)) : ℝ) : ℂ) * Complex.I =
                      ((-(2 * Real.pi * (j₁ : ℝ) / (M.faceDegree f : ℝ)) : ℝ) : ℂ) * Complex.I := by
                    push_cast; field_simp [hkpos.ne']; ring
                  rw [he]; ring
              _ = _ := by ring
          have hiv2_norm_ne : (‖Complex.I * v₂‖ : ℂ) ≠ 0 :=
            Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (mul_ne_zero Complex.I_ne_zero hv2_ne))
          conv_lhs at hrel => rw [hiv1, hnorm_eq]
          conv_rhs at hrel => rw [hiv2]
          have hexp_eq : Complex.exp (((Complex.I * v₁).arg : ℂ) * Complex.I) =
              Complex.exp (((2 * Real.pi * ((j₂ : ℝ) - (j₁ : ℝ)) / (M.faceDegree f : ℝ) +
                (Complex.I * v₂).arg : ℝ) : ℂ) * Complex.I) := by
            apply mul_left_cancel₀ hiv2_norm_ne
            calc (‖Complex.I * v₂‖ : ℂ) * Complex.exp (((Complex.I * v₁).arg : ℂ) * Complex.I)
                = Complex.exp (((2 * Real.pi * ((j₂ : ℝ) - (j₁ : ℝ)) /
                    (M.faceDegree f : ℝ) : ℝ) : ℂ) * Complex.I) *
                    ((‖Complex.I * v₂‖ : ℂ) *
                      Complex.exp (((Complex.I * v₂).arg : ℂ) * Complex.I)) := hrel
              _ = (‖Complex.I * v₂‖ : ℂ) *
                    (Complex.exp (((2 * Real.pi * ((j₂ : ℝ) - (j₁ : ℝ)) /
                      (M.faceDegree f : ℝ) : ℝ) : ℂ) * Complex.I) *
                      Complex.exp (((Complex.I * v₂).arg : ℂ) * Complex.I)) := by ring
              _ = _ := by rw [← Complex.exp_add]; congr 2; push_cast; ring
          rw [show (((Complex.I * v₁).arg - (Complex.I * v₂).arg -
              2 * Real.pi * ((j₂ : ℝ) - (j₁ : ℝ)) / (M.faceDegree f : ℝ) : ℝ) : ℂ) * Complex.I =
              ((Complex.I * v₁).arg : ℂ) * Complex.I -
              (((2 * Real.pi * ((j₂ : ℝ) - (j₁ : ℝ)) / (M.faceDegree f : ℝ) +
                (Complex.I * v₂).arg : ℝ) : ℂ) * Complex.I) by push_cast; ring,
            Complex.exp_sub, hexp_eq, div_self (Complex.exp_ne_zero _)]
        obtain ⟨m, hm⟩ := Complex.exp_eq_one_iff.mp hexp_diff
        have hm_real : (Complex.I * v₁).arg - (Complex.I * v₂).arg -
            2 * Real.pi * ((j₂ : ℝ) - (j₁ : ℝ)) / (M.faceDegree f : ℝ) =
              (m : ℝ) * (2 * Real.pi) := by
          have hm' : (((Complex.I * v₁).arg - (Complex.I * v₂).arg -
              2 * Real.pi * ((j₂ : ℝ) - (j₁ : ℝ)) / (M.faceDegree f : ℝ) : ℝ) : ℂ) * Complex.I =
              (((m : ℝ) * (2 * Real.pi) : ℝ) : ℂ) * Complex.I := by
            calc _ = ↑m * (2 * ↑Real.pi * Complex.I) := hm
              _ = _ := by push_cast; ring
          exact Complex.ofReal_injective (mul_right_cancel₀ Complex.I_ne_zero hm')
        have htwo_div : 2 * Real.pi / (M.faceDegree f : ℝ) =
            Real.pi / (M.faceDegree f : ℝ) + Real.pi / (M.faceDegree f : ℝ) := by ring
        have hdiff_arg : |(Complex.I * v₁).arg - (Complex.I * v₂).arg| ≤
            2 * Real.pi / (M.faceDegree f : ℝ) := by
          have h1 := abs_le.mp ha1_le; have h2 := abs_le.mp ha2_le
          exact abs_le.mpr ⟨by linarith, by linarith⟩
        have h_eq_arg : (Complex.I * v₁).arg - (Complex.I * v₂).arg =
            2 * Real.pi * ((j₂ : ℝ) - (j₁ : ℝ) + (m : ℝ) * (M.faceDegree f : ℝ)) /
              (M.faceDegree f : ℝ) := by
          have : 2 * Real.pi * ((j₂ : ℝ) - (j₁ : ℝ) + (m : ℝ) * (M.faceDegree f : ℝ)) /
              (M.faceDegree f : ℝ) =
              2 * Real.pi * ((j₂ : ℝ) - (j₁ : ℝ)) / (M.faceDegree f : ℝ) +
                (m : ℝ) * (2 * Real.pi) := by
            field_simp [hkpos.ne']
          linarith
        set N : ℤ := (j₂.val : ℤ) - (j₁.val : ℤ) + m * (M.faceDegree f : ℤ)
        have hN_cast : (N : ℝ) = (j₂ : ℝ) - (j₁ : ℝ) + (m : ℝ) * (M.faceDegree f : ℝ) := by
          dsimp only [N]; push_cast; ring
        have hN_le : |(N : ℝ)| ≤ 1 := by
          rw [h_eq_arg, ← hN_cast, abs_div, abs_mul,
            abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi), abs_of_pos hkpos] at hdiff_arg
          have := (div_le_div_iff_of_pos_right hkpos).mp hdiff_arg
          nlinarith [Real.pi_pos]
        have hN_int : |N| ≤ 1 := by exact_mod_cast hN_le
        have hN_ne0 : N ≠ 0 := fun hN0 ↦ hj <| Fin.ext <| by
          have hj1_lt : (j₁.val : ℤ) < (M.faceDegree f : ℤ) := Int.ofNat_lt.mpr j₁.isLt
          have hj2_lt : (j₂.val : ℤ) < (M.faceDegree f : ℤ) := Int.ofNat_lt.mpr j₂.isLt
          have hj1_nn : (0 : ℤ) ≤ (j₁.val : ℤ) := Int.natCast_nonneg _
          have hj2_nn : (0 : ℤ) ≤ (j₂.val : ℤ) := Int.natCast_nonneg _
          dsimp only [N] at hN0
          rcases lt_trichotomy m 0 with hm_neg | rfl | hm_pos
          · have : m * (M.faceDegree f : ℤ) ≤ -(M.faceDegree f : ℤ) := by nlinarith
            omega
          · omega
          · have : (M.faceDegree f : ℤ) ≤ m * (M.faceDegree f : ℤ) := by nlinarith
            omega
        have hN_cases : N = 1 ∨ N = -1 := by have := abs_le.mp hN_int; omega
        have hstep := equilateralFaceSectorFn_eq_finRotate_of_arg hconn hface f (u := u₁)
          (hu0 := hu0)
        rcases hN_cases with hN1 | hN_neg1
        · have hj2_eq : j₂ = finRotate (M.faceDegree f) j₁ := by
            apply Fin.ext; rw [finRotate_val_eq (by omega)]
            have hj1_lt : (j₁.val : ℤ) < (M.faceDegree f : ℤ) := Int.ofNat_lt.mpr j₁.isLt
            have hj2_lt : (j₂.val : ℤ) < (M.faceDegree f : ℤ) := Int.ofNat_lt.mpr j₂.isLt
            have hj1_nn : (0 : ℤ) ≤ (j₁.val : ℤ) := Int.natCast_nonneg _
            have hj2_nn : (0 : ℤ) ≤ (j₂.val : ℤ) := Int.natCast_nonneg _
            dsimp only [N] at hN1
            split_ifs with hlt
            · rcases lt_trichotomy m 0 with hm_neg | rfl | hm_pos
              · have : m * (M.faceDegree f : ℤ) ≤ -(M.faceDegree f : ℤ) := by nlinarith
                omega
              · omega
              · have : (M.faceDegree f : ℤ) ≤ m * (M.faceDegree f : ℤ) := by nlinarith
                omega
            · have hj1_last : (j₁.val : ℤ) + 1 = (M.faceDegree f : ℤ) := by omega
              have : m * (M.faceDegree f : ℤ) = (M.faceDegree f : ℤ) - (j₂.val : ℤ) := by omega
              have hm1 : m = 1 := by
                rcases lt_trichotomy m 1 with hm_lt | rfl | hm_gt
                · have : m * (M.faceDegree f : ℤ) ≤ 0 := by nlinarith
                  omega
                · rfl
                · have : 2 * (M.faceDegree f : ℤ) ≤ m * (M.faceDegree f : ℤ) := by nlinarith
                  omega
              subst hm1; omega
          subst hj2_eq
          have harg1 : (Complex.I * v₁).arg = Real.pi / (M.faceDegree f : ℝ) := by
            have := abs_le.mp ha1_le; have := abs_le.mp ha2_le
            have hd : (Complex.I * v₁).arg - (Complex.I * v₂).arg =
                2 * Real.pi / (M.faceDegree f : ℝ) := by
              rw [h_eq_arg, ← hN_cast, hN1, Int.cast_one, mul_one]
            linarith
          exact hstep j₁ h₁ h₂ harg1
        · have hj1_eq : j₁ = finRotate (M.faceDegree f) j₂ := by
            apply Fin.ext; rw [finRotate_val_eq (by omega)]
            have hj1_lt : (j₁.val : ℤ) < (M.faceDegree f : ℤ) := Int.ofNat_lt.mpr j₁.isLt
            have hj2_lt : (j₂.val : ℤ) < (M.faceDegree f : ℤ) := Int.ofNat_lt.mpr j₂.isLt
            have hj1_nn : (0 : ℤ) ≤ (j₁.val : ℤ) := Int.natCast_nonneg _
            have hj2_nn : (0 : ℤ) ≤ (j₂.val : ℤ) := Int.natCast_nonneg _
            dsimp only [N] at hN_neg1
            split_ifs with hlt
            · rcases lt_trichotomy m 0 with hm_neg | rfl | hm_pos
              · have : m * (M.faceDegree f : ℤ) ≤ -(M.faceDegree f : ℤ) := by nlinarith
                omega
              · omega
              · have : (M.faceDegree f : ℤ) ≤ m * (M.faceDegree f : ℤ) := by nlinarith
                omega
            · have hj2_last : (j₂.val : ℤ) + 1 = (M.faceDegree f : ℤ) := by omega
              have : (-m) * (M.faceDegree f : ℤ) = (M.faceDegree f : ℤ) - (j₁.val : ℤ) := by
                  linarith
              have hm_neg1 : m = -1 := by
                rcases lt_trichotomy m (-1) with hm_lt | rfl | hm_gt
                · have : 2 * (M.faceDegree f : ℤ) ≤ (-m) * (M.faceDegree f : ℤ) := by nlinarith
                  omega
                · rfl
                · have : (-m) * (M.faceDegree f : ℤ) ≤ 0 := by nlinarith
                  omega
              subst hm_neg1; omega
          subst hj1_eq
          have harg2 : (Complex.I * v₂).arg = Real.pi / (M.faceDegree f : ℝ) := by
            have := abs_le.mp ha1_le; have := abs_le.mp ha2_le
            have hd : (Complex.I * v₁).arg - (Complex.I * v₂).arg =
                -(2 * Real.pi / (M.faceDegree f : ℝ)) := by
              rw [h_eq_arg, ← hN_cast, hN_neg1, Int.cast_neg, Int.cast_one]; ring
            linarith
          exact (hstep j₂ h₂ h₁ harg2).symm

/-- Open Euclidean disk embedding `faceCenterBall (M.faceDegree f) → EquilateralSurface M hconn`
centered at `0 ↦ faceCenter f`. -/
@[expose]
def equilateralFaceEmbed (hconn : M.IsConnected) (hface : ∀ f : M.Face, 3 ≤ M.faceDegree f)
    (f : M.Face) (u : faceCenterBall (M.faceDegree f)) : EquilateralSurface M hconn :=
  let hex := exists_mem_faceClosedSector (hface f) u.val
  equilateralFaceSectorFn hconn hface f hex.choose u hex.choose_spec

theorem equilateralFaceEmbed_eq_sector (f : M.Face) (j : Fin (M.faceDegree f))
    (u : faceCenterBall (M.faceDegree f))
    (hu : u.val ∈ faceClosedSector (M.faceDegree f) j) :
    equilateralFaceEmbed hconn hface f u = equilateralFaceSectorFn hconn hface f j u hu := by
  let hex := exists_mem_faceClosedSector (hface f) u.val
  exact (equilateralFaceSectorFn_eq_iff hconn hface f hex.choose j u u hex.choose_spec hu).mpr rfl

theorem equilateralFaceEmbed_eq_quot (f : M.Face) (j : Fin (M.faceDegree f))
    (u : faceCenterBall (M.faceDegree f))
    (hu : u.val ∈ faceClosedSector (M.faceDegree f) j) :
    equilateralFaceEmbed hconn hface f u =
      equilateralQuotMk (hconn := hconn) (faceCycleDart M f j)
        ⟨wedgeToStd (M.faceDegree f) (faceSectorToWedge (M.faceDegree f) j u.val),
          wedgeToStd_faceCenterBall_mem (hface f) u.property hu⟩ :=
  equilateralFaceEmbed_eq_sector hconn hface f j u hu

theorem equilateralFaceEmbed_zero (f : M.Face) :
    equilateralFaceEmbed hconn hface f ⟨0, zero_mem_faceCenterBall (hface f)⟩ =
      faceCenter (hconn := hconn) f := by
  let j0 : Fin (M.faceDegree f) := ⟨0, M.faceDegree_pos f⟩
  have h0_sec : (0 : ℂ) ∈ faceClosedSector (M.faceDegree f) j0 := by
    rw [faceClosedSector_iff_im_rot]; simp
  rw [equilateralFaceEmbed_eq_sector hconn hface f j0 _ h0_sec]
  dsimp only [equilateralFaceSectorFn]
  have hf_eq : f = M.faceOf (faceCycleDart M f j0) := (faceOf_faceCycleDart M f j0).symm
  conv_rhs => rw [hf_eq, faceCenter_faceOf]
  congr 1
  have hh : equilateralApothem (M.faceDegree f) ≠ 0 := (equilateralApothem_pos (hface f)).ne'
  have hb := stdTriBary_wedgeToStd (M.faceDegree f) (wedgeApex (M.faceDegree f))
  have hw0 : faceSectorToWedge (M.faceDegree f) j0 0 = wedgeApex (M.faceDegree f) := by
    simp [faceSectorToWedge]
  apply stdTriangle_ext_bary
  · change stdTriBary 0 (wedgeToStd (M.faceDegree f) (faceSectorToWedge (M.faceDegree f) j0 0)) =
      stdTriBary 0 stdTriV2.val
    rw [hw0, hb.1, stdTriBary_v2.1, wedgeApex_re, wedgeApex_im]; field_simp [hh]; ring
  · change stdTriBary 1 (wedgeToStd (M.faceDegree f) (faceSectorToWedge (M.faceDegree f) j0 0)) =
      stdTriBary 1 stdTriV2.val
    rw [hw0, hb.2.1, stdTriBary_v2.2.1, wedgeApex_re, wedgeApex_im]; field_simp [hh]; ring
  · change stdTriBary 2 (wedgeToStd (M.faceDegree f) (faceSectorToWedge (M.faceDegree f) j0 0)) =
      stdTriBary 2 stdTriV2.val
    rw [hw0, hb.2.2, stdTriBary_v2.2.2, wedgeApex_im, div_self hh]

theorem equilateralFaceEmbed_injective (f : M.Face) :
    Function.Injective (equilateralFaceEmbed hconn hface f) := by
  intro u₁ u₂ h
  obtain ⟨j₁, h₁⟩ := exists_mem_faceClosedSector (hface f) u₁.val
  obtain ⟨j₂, h₂⟩ := exists_mem_faceClosedSector (hface f) u₂.val
  rw [equilateralFaceEmbed_eq_sector hconn hface f j₁ u₁ h₁,
    equilateralFaceEmbed_eq_sector hconn hface f j₂ u₂ h₂] at h
  exact (equilateralFaceSectorFn_eq_iff hconn hface f j₁ j₂ u₁ u₂ h₁ h₂).mp h

private theorem continuousOn_fin_iUnion_of_isClosed {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] {n : ℕ} {S : Fin n → Set X} (hS : ∀ j, IsClosed (S j)) {g : X → Y}
    (hg : ∀ j, ContinuousOn g (S j)) : ContinuousOn g (⋃ j : Fin n, S j) := by
  induction n with
  | zero => simp [continuousOn_empty]
  | succ m ih =>
    have h_eq : (⋃ j : Fin (m + 1), S j) = S 0 ∪ ⋃ j : Fin m, S j.succ := by
      ext x; simp only [mem_iUnion, mem_union]
      exact ⟨fun ⟨j, hj⟩ ↦ Fin.cases Or.inl (fun i hi ↦ Or.inr ⟨i, hi⟩) j hj,
        fun h ↦ h.elim (fun h0 ↦ ⟨0, h0⟩) fun ⟨i, hi⟩ ↦ ⟨i.succ, hi⟩⟩
    rw [h_eq]
    exact ContinuousOn.union_of_isClosed (hg 0)
      (ih (fun j ↦ hS j.succ) (fun j ↦ hg j.succ)) (hS 0)
      (isClosed_iUnion_of_finite fun j ↦ hS j.succ)

theorem continuous_equilateralFaceEmbed (f : M.Face) :
    Continuous (equilateralFaceEmbed hconn hface f) := by
  let S : Fin (M.faceDegree f) → Set (faceCenterBall (M.faceDegree f)) :=
    fun j ↦ Subtype.val ⁻¹' faceClosedSector (M.faceDegree f) j
  have hS_closed : ∀ j, IsClosed (S j) :=
    fun j ↦ (isClosed_faceClosedSector (M.faceDegree f) j).preimage continuous_subtypeVal
  have hS_cov : (⋃ j, S j) = univ :=
    eq_univ_of_forall fun u ↦ mem_iUnion.mpr (exists_mem_faceClosedSector (hface f) u.val)
  rw [← continuousOn_univ, ← hS_cov]
  refine continuousOn_fin_iUnion_of_isClosed hS_closed fun j ↦ ?_
  rw [continuousOn_iff_continuous_domRestrict]
  let fj : S j → EquilateralSurface M hconn := fun u ↦
    equilateralFaceSectorFn hconn hface f j u.val u.property
  have hfj_cont : Continuous fj :=
    (continuous_equilateralQuotMk (faceCycleDart M f j)).comp
      (Continuous.subtype_mk
        ((continuous_wedgeToStd _).comp
          ((by unfold faceSectorToWedge; fun_prop :
              Continuous (faceSectorToWedge (M.faceDegree f) j)).comp
            (continuous_subtypeVal.comp continuous_subtypeVal))) _)
  exact hfj_cont.congr fun ⟨u, hu⟩ ↦
    (equilateralFaceEmbed_eq_sector hconn hface f j u hu).symm

end FaceStarEmbed

end TauCeti
