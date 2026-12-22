module

public import PaperLib.Geometry.MeanCurvatureBernstein.GraphCutoff
public import PaperLib.Geometry.MeanCurvatureBernstein.HopfUmlaufsatz
public import PaperLib.Analysis.PDE.Green.FluxDivergence

import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.Convex.Topology
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.MeasureTheory.Integral.Indicator
import TauCeti.Analysis.Calculus.BumpFunction.FiniteDimension
import TauCeti.Analysis.Calculus.Sard.OutermostStratum
import TauCeti.Analysis.Contour.Winding.AbsolutelyContinuous.Continuity
import TauCeti.Analysis.Contour.Winding.AbsolutelyContinuous.Jordan.Basic
import TauCeti.Analysis.Contour.Winding.AbsolutelyContinuous.Jordan.Stability
import TauCeti.Analysis.Contour.Winding.AbsolutelyContinuous.LocallyConstant
import TauCeti.Analysis.Contour.Winding.AbsolutelyContinuous.TangentJump
import TauCeti.Analysis.Contour.Winding.AbsolutelyContinuous.UnboundedComponent
import TauCeti.Analysis.Green.FiniteSum
import TauCeti.Analysis.ODE.GlobalSolution
import TauCeti.Analysis.ODE.InitialCondition

/-!
# Regular Level-Set Boundaries of Extrinsic Graph Balls and Green's Theorems

For a smooth function `v : ℂ → ℝ` with `v 0 = 0`, almost every radius `r > 0` is a regular value
of the extrinsic distance `cDist v` (Morse–Sard). At every regular radius `r > 0`, the frontier of
the origin connected component `Ω₀(v, r) = cOriginComp v r` is a finite disjoint union of smooth
periodic regular simple closed integral curves of the Hamiltonian field `I * ∇(cSqDist v)`, with
total winding number `1` on `Ω₀(v, r)`, `0` outside `closure Ω₀(v, r)`, and total Jordan sign
`≤ 1`. This directly yields Green's curl and flux-divergence identities on `Ω₀(v, r)`.
-/

public section

noncomputable section

open MeasureTheory Set Filter Metric Function Complex TauCeti
open scoped Topology ContDiff NNReal

namespace TauCeti

/-! ### Part 1: Complex gradient, Hamiltonian field, and Sard regularity of radii -/

/-- Real gradient of `cSqDist v` represented as a complex number `∂_x F + i ∂_y F`. -/
def cGradF (v : ℂ → ℝ) (z : ℂ) : ℂ :=
  ⟨cDerivX (cSqDist v) z, cDerivY (cSqDist v) z⟩

/-- Positively oriented Hamiltonian tangent field `I * ∇(cSqDist v)` along level sets of
`cSqDist v`. Its left normal `I * cHamField v = -cGradF v` points into `{cSqDist v < r²}`. -/
def cHamField (v : ℂ → ℝ) (z : ℂ) : ℂ :=
  Complex.I * cGradF v z

@[simp] theorem cGradF_re (v : ℂ → ℝ) (z : ℂ) : (cGradF v z).re = cDerivX (cSqDist v) z := by rfl

@[simp] theorem cGradF_im (v : ℂ → ℝ) (z : ℂ) : (cGradF v z).im = cDerivY (cSqDist v) z := by rfl

theorem cHamField_apply (v : ℂ → ℝ) (z : ℂ) : cHamField v z = Complex.I * cGradF v z := by rfl

@[simp] theorem cHamField_re (v : ℂ → ℝ) (z : ℂ) :
    (cHamField v z).re = -cDerivY (cSqDist v) z := by
  simp [cHamField]

@[simp] theorem cHamField_im (v : ℂ → ℝ) (z : ℂ) :
    (cHamField v z).im = cDerivX (cSqDist v) z := by
  simp [cHamField]

@[simp] theorem norm_cHamField (v : ℂ → ℝ) (z : ℂ) : ‖cHamField v z‖ = ‖cGradF v z‖ := by
  rw [cHamField, norm_mul, Complex.norm_I, one_mul]

theorem fderiv_cSqDist_eq_grad_dot {v : ℂ → ℝ} {z : ℂ} (_hv : DifferentiableAt ℝ v z) (w : ℂ) :
    fderiv ℝ (cSqDist v) z w = (cGradF v z).re * w.re + (cGradF v z).im * w.im := by
  have hw : w = w.re • (1 : ℂ) + w.im • Complex.I := by
    apply Complex.ext <;> simp [Complex.real_smul]
  conv_lhs => rw [hw]
  rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  rw [cGradF_re, cGradF_im, cDerivX_apply, cDerivY_apply]
  ring

theorem fderiv_cSqDist_cHamField {v : ℂ → ℝ} {z : ℂ} (hv : DifferentiableAt ℝ v z) :
    fderiv ℝ (cSqDist v) z (cHamField v z) = 0 := by
  rw [fderiv_cSqDist_eq_grad_dot hv, cGradF_re, cGradF_im, cHamField_re, cHamField_im]
  ring

theorem fderiv_cSqDist_cGradF {v : ℂ → ℝ} {z : ℂ} (hv : DifferentiableAt ℝ v z) :
    fderiv ℝ (cSqDist v) z (cGradF v z) = ‖cGradF v z‖ ^ 2 := by
  rw [fderiv_cSqDist_eq_grad_dot hv, Complex.sq_norm, Complex.normSq_apply]

theorem cGradF_ne_zero_of_fderiv_ne_zero {v : ℂ → ℝ} {z : ℂ} (hv : DifferentiableAt ℝ v z)
    (hfd : fderiv ℝ (cSqDist v) z ≠ 0) : cGradF v z ≠ 0 := by
  intro h0
  apply hfd
  ext w
  rw [fderiv_cSqDist_eq_grad_dot hv, h0]
  simp

theorem contDiff_cGradF {v : ℂ → ℝ} (hv : ContDiff ℝ (⊤ : ℕ∞) v) :
    ContDiff ℝ (⊤ : ℕ∞) (cGradF v) := by
  have hF : ContDiff ℝ ((⊤ : ℕ∞) + 1) (cSqDist v) := by
    have htop : ((⊤ : ℕ∞) : WithTop ℕ∞) + 1 = ((⊤ : ℕ∞) : WithTop ℕ∞) := by simp
    rw [htop]
    exact contDiff_cSqDist hv
  have hx : ContDiff ℝ (⊤ : ℕ∞) (cDerivX (cSqDist v)) := contDiff_cDerivX hF
  have hy : ContDiff ℝ (⊤ : ℕ∞) (cDerivY (cSqDist v)) := contDiff_cDerivY hF
  have heq : cGradF v = fun z ↦
      Complex.ofRealCLM (cDerivX (cSqDist v) z) +
        Complex.I * Complex.ofRealCLM (cDerivY (cSqDist v) z) := by
    funext z
    apply Complex.ext <;> simp [cGradF]
  rw [heq]
  exact (Complex.ofRealCLM.contDiff.comp hx).add
    (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp hy))

theorem contDiff_cHamField {v : ℂ → ℝ} (hv : ContDiff ℝ (⊤ : ℕ∞) v) :
    ContDiff ℝ (⊤ : ℕ∞) (cHamField v) :=
  contDiff_const.mul (contDiff_cGradF hv)

/-- **Morse–Sard regularity of radii**: for smooth `v : ℂ → ℝ`, almost every radius `r > 0`
is a regular value of `cSqDist v`. -/
theorem ae_regular_cSqDist_radius {v : ℂ → ℝ} (hv : ContDiff ℝ (⊤ : ℕ∞) v) :
    ∀ᵐ r : ℝ ∂volume, 0 < r → ∀ z : ℂ, cSqDist v z = r ^ 2 → fderiv ℝ (cSqDist v) z ≠ 0 := by
  let U : Set ℂ := {z : ℂ | 0 < cSqDist v z}
  have hcDist : cDist v = fun w ↦ √(cSqDist v w) := funext (cDist_apply v)
  have hF : ContDiff ℝ (2 : ℕ∞ω) (cSqDist v) :=
    (contDiff_cSqDist hv).of_le (by simp)
  have hcd : ∀ z ∈ U, ContDiffAt ℝ (2 : ℕ∞ω) (cDist v) z := fun z hz ↦ by
    rw [hcDist]
    have hne : cSqDist v z ≠ 0 := ne_of_gt hz
    exact hF.contDiffAt.sqrt hne
  have hk : ((Module.finrank ℝ ℂ - Module.finrank ℝ ℝ + 1 : ℕ) : ℕ∞ω) ≤ (2 : ℕ∞ω) := by
    rw [Complex.finrank_real_complex, Module.finrank_self]
    norm_num
  have hnull : volume (cDist v '' (U ∩ {z : ℂ | ¬ Surjective (fderiv ℝ (cDist v) z)})) = 0 :=
    TauCeti.addHaar_image_criticalPoints_eq_zero volume hcd hk
  filter_upwards [compl_mem_ae_iff.mpr hnull] with r hr hr_pos z hz hfd
  apply hr
  refine ⟨z, ⟨?_, ?_⟩, ?_⟩
  · change 0 < cSqDist v z
    rw [hz]; exact sq_pos_of_pos hr_pos
  · intro hsurj
    have hpos : 0 < cSqDist v z := by rw [hz]; exact sq_pos_of_pos hr_pos
    have hdiffF : DifferentiableAt ℝ (cSqDist v) z :=
      (contDiff_cSqDist hv).differentiable (by simp) z
    have hsqrt_d := Real.hasDerivAt_sqrt hpos.ne'
    have hcomp := hsqrt_d.comp_hasFDerivAt z hdiffF.hasFDerivAt
    have hcomp' : HasFDerivAt (cDist v)
        ((1 / (2 * √(cSqDist v z))) • fderiv ℝ (cSqDist v) z) z := by
      rw [hcDist]; exact hcomp
    have hzero : fderiv ℝ (cDist v) z = 0 := by
      rw [hcomp'.fderiv, hfd, smul_zero]
    obtain ⟨w, hw⟩ := hsurj 1
    rw [hzero] at hw
    norm_num at hw
  · rw [cDist_apply, hz, Real.sqrt_sq hr_pos.le]

/-! ### Part 2: Regular level-set boundary structure and auxiliary helpers -/

/-- Boundary decomposition of the origin component `cOriginComp v r` at a regular radius `r > 0`:
finitely many smooth, periodic, regular, simple closed integral curves of `cHamField v` with
pairwise disjoint traces whose union is `frontier (cOriginComp v r)`, total winding number `1` on
`cOriginComp v r` and `0` outside `closure (cOriginComp v r)`, and total Jordan sign `≤ 1`. -/
structure RegularLevelBoundary (v : ℂ → ℝ) (r : ℝ) where
  /-- Number of smooth closed boundary components of `frontier (cOriginComp v r)`. -/
  count : ℕ
  /-- Smooth periodic integral curves parametrizing the boundary components. -/
  curve : Fin count → ℝ → ℂ
  /-- Positive minimal period of each boundary curve. -/
  period : Fin count → ℝ
  period_pos : ∀ j, 0 < period j
  contDiff : ∀ j, ContDiff ℝ (⊤ : ℕ∞) (curve j)
  periodic : ∀ j, Function.Periodic (curve j) (period j)
  injOn : ∀ j, InjOn (curve j) (Ico 0 (period j))
  deriv_eq : ∀ j t, deriv (curve j) t = cHamField v (curve j t)
  deriv_ne : ∀ j t, deriv (curve j) t ≠ 0
  sqDist_eq : ∀ j t, cSqDist v (curve j t) = r ^ 2
  disjoint_traces : ∀ i j, i ≠ j →
    Disjoint (curve i '' uIcc 0 (period i)) (curve j '' uIcc 0 (period j))
  iUnion_traces_eq_frontier :
    (⋃ j, curve j '' uIcc 0 (period j)) = frontier (cOriginComp v r)
  sum_jordanSign_le_one : (∑ j : Fin count, Contour.jordanSign (curve j) 0 (period j)) ≤ 1
  sum_windingNumber_eq_one : ∀ z ∈ cOriginComp v r,
    (∑ j : Fin count, Contour.windingNumber (curve j) 0 (period j) z) = 1
  sum_windingNumber_eq_zero : ∀ z ∉ closure (cOriginComp v r),
    (∑ j : Fin count, Contour.windingNumber (curve j) 0 (period j) z) = 0

private theorem contDiff_one_ac_aux {γ : ℝ → ℂ} {a b : ℝ} (hγ : ContDiff ℝ 1 γ) :
    AbsolutelyContinuousOnInterval γ a b := by
  have hd_cont : Continuous (deriv γ) := hγ.continuous_deriv le_rfl
  obtain ⟨C, hC⟩ := isCompact_uIcc.exists_bound_of_continuousOn hd_cont.continuousOn
  set K : ℝ≥0 := ⟨max C 0, le_max_right _ _⟩
  have hlip : LipschitzOnWith K γ (uIcc a b) :=
    Convex.lipschitzOnWith_of_nnNorm_deriv_le
      (fun x _ ↦ hγ.differentiable one_ne_zero x)
      (fun x hx ↦ by
        rw [← NNReal.coe_le_coe, coe_nnNorm]
        exact (hC x hx).trans (le_max_left _ _))
      (convex_uIcc a b)
  exact hlip.absolutelyContinuousOnInterval

private theorem exists_distinct_orbit_reps {N : ℕ} {P : Fin N → Set ℂ}
    (hdisj : ∀ i j, P i = P j ∨ Disjoint (P i) (P j)) :
    ∃ (m : ℕ) (idx : Fin m → Fin N),
      (∀ i j, i ≠ j → Disjoint (P (idx i)) (P (idx j))) ∧
      (⋃ j : Fin m, P (idx j)) = ⋃ i : Fin N, P i := by
  induction N with
  | zero =>
    refine ⟨0, Fin.elim0, fun i ↦ Fin.elim0 i, ?_⟩
    simp
  | succ N ih =>
    obtain ⟨m, idx, hpair, hunion⟩ :=
      ih (P := fun i : Fin N ↦ P i.castSucc) (fun i j ↦ hdisj i.castSucc j.castSucc)
    by_cases hmem : ∃ j : Fin m, P (idx j).castSucc = P (Fin.last N)
    · obtain ⟨j₀, hj₀⟩ := hmem
      refine ⟨m, fun j ↦ (idx j).castSucc, hpair, ?_⟩
      ext z
      simp only [mem_iUnion]
      constructor
      · rintro ⟨j, hj⟩
        exact ⟨(idx j).castSucc, hj⟩
      · rintro ⟨i, hi⟩
        refine Fin.lastCases ?_ ?_ i hi
        · intro hlast
          exact ⟨j₀, by rwa [hj₀]⟩
        · intro k hk
          have hz : z ∈ ⋃ j : Fin m, P (idx j).castSucc := by
            rw [hunion]; exact mem_iUnion.mpr ⟨k, hk⟩
          exact mem_iUnion.mp hz
    · push Not at hmem
      refine ⟨m + 1, Fin.snoc (fun j ↦ (idx j).castSucc) (Fin.last N), ?_, ?_⟩
      · intro i j
        refine Fin.lastCases ?_ ?_ i
        · refine Fin.lastCases (fun h ↦ absurd rfl h) (fun b _ ↦ ?_) j
          simp only [Fin.snoc_last, Fin.snoc_castSucc]
          exact ((hdisj _ _).resolve_left (hmem b)).symm
        · intro a
          refine Fin.lastCases (fun _ ↦ ?_) (fun b hab ↦ ?_) j
          · simp only [Fin.snoc_castSucc, Fin.snoc_last]
            exact (hdisj _ _).resolve_left (hmem a)
          · simp only [Fin.snoc_castSucc]
            exact hpair a b (fun h ↦ hab (congrArg Fin.castSucc h))
      · ext z
        simp only [mem_iUnion]
        constructor
        · rintro ⟨j, hj⟩
          exact ⟨_, hj⟩
        · rintro ⟨i, hi⟩
          refine Fin.lastCases ?_ ?_ i hi
          · intro hlast
            exact ⟨Fin.last m, by simpa only [Fin.snoc_last] using hlast⟩
          · intro k hk
            have hz : z ∈ ⋃ j : Fin m, P (idx j).castSucc := by
              rw [hunion]; exact mem_iUnion.mpr ⟨k, hk⟩
            obtain ⟨j, hj⟩ := mem_iUnion.mp hz
            exact ⟨j.castSucc, by simpa only [Fin.snoc_castSucc] using hj⟩

private theorem continuousLinearEquiv_of_nonzero (g₀ : ℂ) (hg₀ : g₀ ≠ 0) :
    ∃ e : (ℝ × ℝ) ≃L[ℝ] ℂ, ∀ p : ℝ × ℝ, e p = p.1 • (Complex.I * g₀) + p.2 • g₀ := by
  let fwd : (ℝ × ℝ) →ₗ[ℝ] ℂ :=
    { toFun := fun p ↦ p.1 • (Complex.I * g₀) + p.2 • g₀
      map_add' := fun p q ↦ by simp [add_smul]; abel
      map_smul' := fun c p ↦ by simp [smul_add, mul_smul] }
  let inv : ℂ →ₗ[ℝ] (ℝ × ℝ) :=
    { toFun := fun w ↦ ((w / g₀).im, (w / g₀).re)
      map_add' := fun w₁ w₂ ↦ by simp [add_div]
      map_smul' := fun c w ↦ by
        ext <;> simp [Complex.real_smul, mul_div_assoc] }
  have hli : LeftInverse inv fwd := fun p ↦ by
    have hdiv : (p.1 • (Complex.I * g₀) + p.2 • g₀) / g₀ =
        (p.2 : ℂ) + (p.1 : ℂ) * Complex.I := by
      rw [Complex.real_smul, Complex.real_smul]
      field_simp [hg₀]
      ring
    ext
    · change ((p.1 • (Complex.I * g₀) + p.2 • g₀) / g₀).im = p.1
      rw [hdiv]; simp
    · change ((p.1 • (Complex.I * g₀) + p.2 • g₀) / g₀).re = p.2
      rw [hdiv]; simp
  have hri : RightInverse inv fwd := fun w ↦ by
    simp only [fwd, inv, LinearMap.coe_mk, AddHom.coe_mk, Complex.real_smul]
    have hreim : ((w / g₀).re : ℂ) + ((w / g₀).im : ℂ) * Complex.I = w / g₀ :=
      Complex.re_add_im (w / g₀)
    calc ((w / g₀).im : ℂ) * (Complex.I * g₀) + ((w / g₀).re : ℂ) * g₀
        = (((w / g₀).re : ℂ) + ((w / g₀).im : ℂ) * Complex.I) * g₀ := by ring
      _ = (w / g₀) * g₀ := by rw [hreim]
      _ = w := div_mul_cancel₀ w hg₀
  let leq : (ℝ × ℝ) ≃ₗ[ℝ] ℂ :=
    LinearEquiv.ofLinearMap fwd inv (LinearMap.ext hri) (LinearMap.ext hli)
  refine ⟨leq.toContinuousLinearEquiv, fun p ↦ rfl⟩

private theorem injOn_comp_add_aux {γ : ℝ → ℂ} {T : ℝ} (hT : 0 < T)
    (hper : Function.Periodic γ T) (hinj : InjOn γ (Ico 0 T)) (s : ℝ) :
    InjOn (fun t ↦ γ (t + s)) (Ico 0 T) := by
  intro x hx y hy hxy
  have hper_z : ∀ (t : ℝ) (k : ℤ), γ (t - (k : ℝ) * T) = γ t := fun t k ↦ by
    have h := hper.int_mul (-k) t
    simpa [sub_eq_add_neg, neg_mul] using h
  have hfl : ∀ t : ℝ, t - (⌊t / T⌋ : ℝ) * T ∈ Ico 0 T := fun t ↦ by
    have h1 : (⌊t / T⌋ : ℝ) ≤ t / T := Int.floor_le (t / T)
    have h2 : t / T < (⌊t / T⌋ : ℝ) + 1 := Int.lt_floor_add_one (t / T)
    rw [le_div_iff₀ hT] at h1
    rw [div_lt_iff₀ hT] at h2
    exact ⟨by linarith, by linarith⟩
  set kx : ℤ := ⌊(x + s) / T⌋
  set ky : ℤ := ⌊(y + s) / T⌋
  have heq : (x + s) - (kx : ℝ) * T = (y + s) - (ky : ℝ) * T :=
    hinj (hfl (x + s)) (hfl (y + s)) (by rw [hper_z, hper_z]; exact hxy)
  have hdiff : x - y = ((kx - ky : ℤ) : ℝ) * T := by push_cast; linarith
  have habs : |((kx - ky : ℤ) : ℝ)| * T < T := by
    have hlt : |x - y| < T := abs_lt.mpr ⟨by linarith [hx.1, hy.2], by linarith [hx.2, hy.1]⟩
    rwa [hdiff, abs_mul, abs_of_pos hT] at hlt
  have hlt1 : (|kx - ky| : ℝ) < 1 := by
    have hcast : (|kx - ky| : ℝ) = |((kx - ky : ℤ) : ℝ)| := by exact_mod_cast Int.cast_abs.symm
    rw [hcast]
    nlinarith
  have hk0 : kx - ky = 0 := by
    have hlt_int : |kx - ky| < 1 := by exact_mod_cast hlt1
    exact Int.abs_lt_one_iff.mp hlt_int
  rw [hk0, Int.cast_zero, zero_mul] at hdiff
  linarith

/-! ### Part 3: Existence of the regular level-set boundary decomposition -/

/-- **Regular level-set boundary decomposition**: for smooth `v : ℂ → ℝ` with `v 0 = 0` and
regular radius `r > 0`, `frontier (cOriginComp v r)` decomposes into a `RegularLevelBoundary`. -/
theorem exists_regularLevelBoundary {v : ℂ → ℝ} {r : ℝ} (hv : ContDiff ℝ (⊤ : ℕ∞) v)
    (hv0 : v 0 = 0) (hr : 0 < r)
    (hreg : ∀ z : ℂ, cSqDist v z = r ^ 2 → fderiv ℝ (cSqDist v) z ≠ 0) :
    Nonempty (RegularLevelBoundary v r) := by
  have hv_cont : Continuous v := hv.continuous
  have hv_diff : Differentiable ℝ v := hv.differentiable (by simp)
  have hF_cd : ContDiff ℝ (⊤ : ℕ∞) (cSqDist v) := contDiff_cSqDist hv
  have hF_diff : Differentiable ℝ (cSqDist v) := hF_cd.differentiable (by simp)
  have hH_cd : ContDiff ℝ (⊤ : ℕ∞) (cHamField v) := contDiff_cHamField hv
  set Ω₀ : Set ℂ := cOriginComp v r
  set K : Set ℂ := frontier Ω₀
  have hΩ₀_open : IsOpen Ω₀ := isOpen_cOriginComp hv_cont r
  have h0_mem : (0 : ℂ) ∈ Ω₀ := zero_mem_cOriginComp hv0 hr
  have hΩ₀_sub_ball : Ω₀ ⊆ ball 0 r := cOriginComp_subset_ball hr
  have hcl_sub : closure Ω₀ ⊆ closedBall 0 r :=
    isClosed_closedBall.closure_subset_iff.mpr (hΩ₀_sub_ball.trans ball_subset_closedBall)
  have hK_sub_cl : K ⊆ closedBall 0 r := frontier_subset_closure.trans hcl_sub
  have hK_cpt : IsCompact K :=
    (isCompact_closedBall (0 : ℂ) r).of_isClosed_subset isClosed_frontier hK_sub_cl
  have hK_sqDist : ∀ z ∈ K, cSqDist v z = r ^ 2 := fun z hz ↦
    cSqDist_eq_of_mem_frontier_cOriginComp hv_cont hr hz
  -- Step 1: Compactly supported smooth cutoff of `cHamField v` on `closedBall 0 (r + 1)`
  -- and its globally defined smooth ODE flow `Φ`.
  obtain ⟨w, hw_cd, hw_supp, -, -, hw_eq⟩ :=
    hH_cd.contDiffOn.exists_contDiff_eventuallyEq_on_isCompact
      (isCompact_closedBall (0 : ℂ) (r + 1)) (isOpen_ball (x := (0 : ℂ)) (ε := r + 2))
      (closedBall_subset_ball (by linarith))
  obtain ⟨L, hL⟩ := hw_cd.lipschitzWith_of_hasCompactSupport hw_supp (by simp)
  have hw_on : ∀ z ∈ closedBall (0 : ℂ) (r + 1), w z = cHamField v z := fun z hz ↦
    (hw_eq z hz).self_of_nhds
  let Φ : ℂ → ℝ → ℂ := ODE.globalSolution w hL
  have hΦ_cd : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℂ × ℝ ↦ Φ p.1 p.2) := by
    have htop : ((⊤ : ℕ∞) : WithTop ℕ∞) + 1 = ((⊤ : ℕ∞) : WithTop ℕ∞) := by simp
    have hw_cd' : ContDiff ℝ ((⊤ : ℕ∞) + 1) w := by rwa [htop]
    have h := ODE.contDiff_globalSolution (n := ⊤) w hL hw_cd'
    rwa [htop] at h
  have hΦ_zero : ∀ z, Φ z 0 = z := ODE.globalSolution_zero w hL
  have hΦ_add : ∀ z t s, Φ z (t + s) = Φ (Φ z t) s := ODE.globalSolution_add w hL
  have hΦ_deriv : ∀ z t, HasDerivAt (Φ z) (w (Φ z t)) t := ODE.hasDerivAt_globalSolution w hL
  -- Helper: if `Φ z` stays in `ball 0 (r + 1)` on an interval `Ioo a b`, `cSqDist v (Φ z ·)` is
  -- constant there.
  have hF_const_on : ∀ (z : ℂ) {a b : ℝ}, (∀ t ∈ Ioo a b, Φ z t ∈ ball (0 : ℂ) (r + 1)) →
      ∀ t₁ ∈ Ioo a b, ∀ t₂ ∈ Ioo a b, cSqDist v (Φ z t₁) = cSqDist v (Φ z t₂) := by
    intro z a b hball t₁ ht₁ t₂ ht₂
    have hd : ∀ t ∈ Ioo a b, HasDerivAt (fun s ↦ cSqDist v (Φ z s)) 0 t := fun t ht ↦ by
      have hcomp := (hF_diff (Φ z t)).hasFDerivAt.comp_hasDerivAt t (hΦ_deriv z t)
      have hweq : w (Φ z t) = cHamField v (Φ z t) := hw_on _ (ball_subset_closedBall (hball t ht))
      rw [hweq, fderiv_cSqDist_cHamField (hv_diff (Φ z t))] at hcomp
      exact hcomp
    have hle_eq : ∀ s₁ ∈ Ioo a b, ∀ s₂ ∈ Ioo a b, s₁ < s₂ →
        cSqDist v (Φ z s₁) = cSqDist v (Φ z s₂) := fun s₁ hs₁ s₂ hs₂ hlt ↦ by
      have hsub : Icc s₁ s₂ ⊆ Ioo a b := fun t ht ↦
        ⟨lt_of_lt_of_le hs₁.1 ht.1, lt_of_le_of_lt ht.2 hs₂.2⟩
      obtain ⟨c, _, hslope⟩ := exists_hasDerivAt_eq_slope (fun s ↦ cSqDist v (Φ z s))
        (fun _ ↦ 0) hlt
        (fun t ht ↦ (hd t (hsub ht)).continuousAt.continuousWithinAt)
        (fun t ht ↦ hd t (hsub (Ioo_subset_Icc_self ht)))
      rw [eq_comm, div_eq_zero_iff] at hslope
      linarith [hslope.resolve_right (sub_ne_zero.mpr hlt.ne')]
    rcases lt_trichotomy t₁ t₂ with hlt | rfl | hgt
    · exact hle_eq t₁ ht₁ t₂ ht₂ hlt
    · rfl
    · exact (hle_eq t₂ ht₂ t₁ ht₁ hgt).symm
  -- Level-set invariance: if `cSqDist v z = r^2`, then `cSqDist v (Φ z t) = r^2` for all `t`.
  have hΦ_sqDist : ∀ z, cSqDist v z = r ^ 2 → ∀ t : ℝ, cSqDist v (Φ z t) = r ^ 2 := by
    intro z hz
    set A : Set ℝ := {t : ℝ | cSqDist v (Φ z t) = r ^ 2}
    have hA_cl : IsClosed A :=
      isClosed_eq (hF_cd.continuous.comp (ODE.continuous_globalSolution_apply w hL z))
        continuous_const
    have hA_op : IsOpen A := by
      rw [Metric.isOpen_iff]
      intro t₀ ht₀
      have hnorm : ‖Φ z t₀‖ < r + 1 := by
        have hle : ‖Φ z t₀‖ ^ 2 ≤ r ^ 2 := by
          have ht₀' : cSqDist v (Φ z t₀) = r ^ 2 := ht₀
          rw [cSqDist_apply] at ht₀'
          linarith [sq_nonneg (v (Φ z t₀))]
        have hnr : ‖Φ z t₀‖ ≤ r := (sq_le_sq₀ (norm_nonneg _) hr.le).mp hle
        linarith
      have hcont := ODE.continuous_globalSolution_apply w hL z
      obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.mp hcont.continuousAt
        (r + 1 - ‖Φ z t₀‖) (by linarith)
      refine ⟨δ, hδ, fun t ht ↦ ?_⟩
      have hin : ∀ s ∈ Ioo (t₀ - δ) (t₀ + δ), Φ z s ∈ ball (0 : ℂ) (r + 1) := fun s hs ↦ by
        have hds : dist s t₀ < δ := by
          rw [Real.dist_eq, abs_lt]; exact ⟨by linarith [hs.1], by linarith [hs.2]⟩
        have hdw := hball hds
        rw [mem_ball_zero_iff]
        have htri : ‖Φ z s‖ ≤ ‖Φ z t₀‖ + dist (Φ z s) (Φ z t₀) := by
          rw [dist_eq_norm]; exact norm_le_insert' _ _
        linarith
      have ht_ioo : t ∈ Ioo (t₀ - δ) (t₀ + δ) := by
        rw [mem_ball, Real.dist_eq, abs_lt] at ht
        exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
      have h0_ioo : t₀ ∈ Ioo (t₀ - δ) (t₀ + δ) := ⟨by linarith, by linarith⟩
      change cSqDist v (Φ z t) = r ^ 2
      rw [hF_const_on z hin t ht_ioo t₀ h0_ioo]
      exact ht₀
    have hA_eq : A = univ := (isClopen_iff.mp ⟨hA_cl, hA_op⟩).resolve_left
      (Set.Nonempty.ne_empty ⟨0, by simp [A, hΦ_zero, hz]⟩)
    intro t
    exact eq_univ_iff_forall.mp hA_eq t
  have hΦ_deriv_ham : ∀ z, cSqDist v z = r ^ 2 →
      ∀ t : ℝ, HasDerivAt (Φ z) (cHamField v (Φ z t)) t := by
    intro z hz t
    have hsq := hΦ_sqDist z hz t
    have hmem : Φ z t ∈ closedBall (0 : ℂ) (r + 1) := by
      rw [mem_closedBall_zero_iff]
      have hle : ‖Φ z t‖ ^ 2 ≤ r ^ 2 := by
        rw [cSqDist_apply] at hsq
        linarith [sq_nonneg (v (Φ z t))]
      exact ((sq_le_sq₀ (norm_nonneg _) hr.le).mp hle).trans (by linarith)
    have hd := hΦ_deriv z t
    rwa [hw_on _ hmem] at hd
  -- Step 2: Flow-box chart around every `z₀ ∈ K`.
  have hflow_box : ∀ z₀ ∈ K, ∃ (ε : ℝ) (U : Set ℂ), 0 < ε ∧ IsOpen U ∧ z₀ ∈ U ∧
      (∀ t ∈ Ioo (-ε) ε, Φ z₀ t ∈ U ∩ K) ∧
      U ∩ K = Φ z₀ '' Ioo (-ε) ε ∧
      (∀ t ∈ Ioo (-ε) ε, Φ z₀ t = z₀ → t = 0) ∧
      (∀ h ∈ Ioo 0 ε, z₀ + h • (Complex.I * cHamField v z₀) ∈ Ω₀) ∧
      (∀ h ∈ Ioo 0 ε, z₀ - h • (Complex.I * cHamField v z₀) ∉ closure Ω₀) ∧
      IsPreconnected (U \ closure Ω₀) ∧
      (∀ h ∈ Ioo 0 ε, z₀ - h • (Complex.I * cHamField v z₀) ∈ U \ closure Ω₀) := by
    intro z₀ hz₀
    have hsq0 : cSqDist v z₀ = r ^ 2 := hK_sqDist z₀ hz₀
    have hg₀ : cGradF v z₀ ≠ 0 := cGradF_ne_zero_of_fderiv_ne_zero (hv_diff z₀) (hreg z₀ hsq0)
    set g₀ : ℂ := cGradF v z₀
    have hz₀_ball : z₀ ∈ ball (0 : ℂ) (r + 1) := by
      have hle : ‖z₀‖ ≤ r := mem_closedBall_zero_iff.mp (hK_sub_cl hz₀)
      rw [mem_ball_zero_iff]; linarith
    let Ψ : ℝ × ℝ → ℂ := fun p ↦ Φ (z₀ + p.2 • g₀) p.1
    have hΨ_cd : ContDiff ℝ (⊤ : ℕ∞) Ψ := by
      refine hΦ_cd.comp ((contDiff_const.add (contDiff_snd.smul contDiff_const)).prodMk
        contDiff_fst)
    obtain ⟨e, he⟩ := continuousLinearEquiv_of_nonzero g₀ hg₀
    have hΨ_fd : HasFDerivAt Ψ (e : (ℝ × ℝ) →L[ℝ] ℂ) (0, 0) := by
      have hdiff : DifferentiableAt ℝ Ψ (0, 0) := hΨ_cd.differentiable (by simp) (0, 0)
      suffices hEq : fderiv ℝ Ψ (0, 0) = (e : (ℝ × ℝ) →L[ℝ] ℂ) by
        rw [← hEq]; exact hdiff.hasFDerivAt
      have h1 : fderiv ℝ Ψ (0, 0) (1, 0) = Complex.I * g₀ := by
        have hlin : HasDerivAt (fun t : ℝ ↦ (t, (0 : ℝ))) (1, (0 : ℝ)) 0 :=
          (hasDerivAt_id' 0).prodMk (hasDerivAt_const 0 0)
        have hcomp := HasFDerivAt.comp_hasDerivAt (f := fun t : ℝ ↦ (t, (0 : ℝ)))
          (0 : ℝ) hdiff.hasFDerivAt hlin
        have hdirect : HasDerivAt (fun t : ℝ ↦ Ψ (t, 0)) (Complex.I * g₀) 0 := by
          have hfun : (fun t : ℝ ↦ Ψ (t, 0)) = Φ z₀ := by ext t; simp [Ψ]
          rw [hfun]
          simpa [hΦ_zero, cHamField] using hΦ_deriv_ham z₀ hsq0 0
        exact hcomp.unique hdirect
      have h2 : fderiv ℝ Ψ (0, 0) (0, 1) = g₀ := by
        have hlin : HasDerivAt (fun s : ℝ ↦ ((0 : ℝ), s)) ((0 : ℝ), 1) 0 :=
          (hasDerivAt_const 0 0).prodMk (hasDerivAt_id' 0)
        have hcomp := HasFDerivAt.comp_hasDerivAt (f := fun s : ℝ ↦ ((0 : ℝ), s))
          (0 : ℝ) hdiff.hasFDerivAt hlin
        have hdirect : HasDerivAt (fun s : ℝ ↦ Ψ (0, s)) g₀ 0 := by
          have hfun : (fun s : ℝ ↦ Ψ (0, s)) = fun s ↦ z₀ + s • g₀ := by
            ext s; simp [Ψ, hΦ_zero]
          rw [hfun]
          simpa using ((hasDerivAt_id' (0 : ℝ)).smul_const g₀).const_add z₀
        exact hcomp.unique hdirect
      refine ContinuousLinearMap.ext fun p ↦ ?_
      have hp : p = p.1 • (1, (0 : ℝ)) + p.2 • ((0 : ℝ), 1) := by ext <;> simp
      conv_lhs => rw [hp]
      rw [map_add, map_smul, map_smul, h1, h2]
      exact (he p).symm
    have hΨ_sfd : HasStrictFDerivAt Ψ (e : (ℝ × ℝ) →L[ℝ] ℂ) (0, 0) :=
      hΨ_cd.contDiffAt.hasStrictFDerivAt hΨ_fd (by simp)
    let eΨ := hΨ_sfd.toOpenPartialHomeomorph Ψ
    have h0_src : ((0 : ℝ), (0 : ℝ)) ∈ eΨ.source :=
      hΨ_sfd.mem_toOpenPartialHomeomorph_source
    have hΨ_coe : (eΨ : ℝ × ℝ → ℂ) = Ψ := hΨ_sfd.toOpenPartialHomeomorph_coe
    -- Radial slice `f(s) = cSqDist v (z₀ + s • g₀)` has `f'(0) = ‖g₀‖^2 > 0`.
    let f : ℝ → ℝ := fun s ↦ cSqDist v (z₀ + s • g₀)
    have hf_cd : ContDiff ℝ 1 f :=
      (hF_cd.of_le (by simp)).comp (contDiff_const.add (contDiff_id.smul contDiff_const))
    have hf_d0 : deriv f 0 = ‖g₀‖ ^ 2 := by
      have hlin : HasDerivAt (fun s : ℝ ↦ z₀ + s • g₀) g₀ 0 := by
        simpa using ((hasDerivAt_id' (0 : ℝ)).smul_const g₀).const_add z₀
      have hc := (hF_diff (z₀ + (0 : ℝ) • g₀)).hasFDerivAt.comp_hasDerivAt 0 hlin
      simp only [zero_smul, add_zero] at hc
      have hc' : HasDerivAt f (fderiv ℝ (cSqDist v) z₀ g₀) 0 := hc
      rw [hc'.deriv, fderiv_cSqDist_cGradF (hv_diff z₀)]
    have hpos_df : 0 < deriv f 0 := by
      rw [hf_d0]; exact sq_pos_of_pos (norm_pos_iff.mpr hg₀)
    have hcont_df : Continuous (deriv f) := hf_cd.continuous_deriv le_rfl
    have hnbhd : eΨ.source ∩ (Ψ ⁻¹' ball (0 : ℂ) (r + 1) ∩
        (fun p : ℝ × ℝ ↦ deriv f p.2) ⁻¹' Ioi 0) ∈ 𝓝 ((0 : ℝ), (0 : ℝ)) := by
      refine Filter.inter_mem (eΨ.open_source.mem_nhds h0_src)
        (Filter.inter_mem ?_ ?_)
      · exact (hΨ_cd.continuous.continuousAt.preimage_mem_nhds
          (isOpen_ball.mem_nhds (by simpa [Ψ, hΦ_zero] using hz₀_ball)))
      · exact ((hcont_df.comp continuous_snd).continuousAt.preimage_mem_nhds
          (isOpen_Ioi.mem_nhds hpos_df))
    rw [Metric.mem_nhds_iff] at hnbhd
    obtain ⟨ε, hε, hε_sub⟩ := hnbhd
    set B : Set (ℝ × ℝ) := Ioo (-ε) ε ×ˢ Ioo (-ε) ε
    have hB_sub_ball : B ⊆ ball ((0 : ℝ), (0 : ℝ)) ε := fun p hp ↦ by
      rw [mem_ball, Prod.dist_eq, max_lt_iff]
      exact ⟨by rw [Real.dist_eq, sub_zero, abs_lt]; exact hp.1,
        by rw [Real.dist_eq, sub_zero, abs_lt]; exact hp.2⟩
    have hB_src : B ⊆ eΨ.source := fun p hp ↦ (hε_sub (hB_sub_ball hp)).1
    have hB_ball : ∀ p ∈ B, Ψ p ∈ ball (0 : ℂ) (r + 1) := fun p hp ↦ (hε_sub (hB_sub_ball hp)).2.1
    have hB_df : ∀ s ∈ Ioo (-ε) ε, 0 < deriv f s := fun s hs ↦ by
      have hmem : ((0 : ℝ), s) ∈ B := ⟨⟨by linarith, by linarith⟩, hs⟩
      exact (hε_sub (hB_sub_ball hmem)).2.2
    have hf_strict : StrictMonoOn f (Ioo (-ε) ε) :=
      strictMonoOn_of_deriv_pos (convex_Ioo (-ε) ε) hf_cd.continuous.continuousOn
        (fun s hs ↦ by
          rw [interior_Ioo] at hs
          exact hB_df s hs)
    have hΨ_F : ∀ p ∈ B, cSqDist v (Ψ p) = f p.2 := fun p hp ↦ by
      have hin : ∀ t ∈ Ioo (-ε) ε, Φ (z₀ + p.2 • g₀) t ∈ ball (0 : ℂ) (r + 1) := fun t ht ↦
        hB_ball (t, p.2) ⟨ht, hp.2⟩
      have h0_mem_Ioo : (0 : ℝ) ∈ Ioo (-ε) ε := ⟨by linarith, by linarith⟩
      simpa [Ψ, f, hΦ_zero] using hF_const_on (z₀ + p.2 • g₀) hin p.1 hp.1 0 h0_mem_Ioo
    have hf0 : f 0 = r ^ 2 := by simp [f, hsq0]
    set U : Set ℂ := Ψ '' B
    have hU_open : IsOpen U := by
      have heq : U = eΨ '' B := by rw [hΨ_coe]
      rw [heq]
      exact eΨ.isOpen_image_of_subset_source (isOpen_Ioo.prod isOpen_Ioo) hB_src
    have hz₀_U : z₀ ∈ U :=
      ⟨(0, 0), ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩, by simp [Ψ, hΦ_zero]⟩
    have hΨ_inj : InjOn Ψ B := by
      have hinj := eΨ.injOn.mono hB_src
      rwa [hΨ_coe] at hinj
    -- Lower half `Ψ '' Bneg` equals `U ∩ Ω₀`; upper half `Ψ '' Bpos` equals `U \ closure Ω₀`.
    set Bneg : Set (ℝ × ℝ) := Ioo (-ε) ε ×ˢ Ioo (-ε) 0
    set Bpos : Set (ℝ × ℝ) := Ioo (-ε) ε ×ˢ Ioo 0 ε
    have hBneg_sub : Bneg ⊆ B := prod_mono Subset.rfl (Ioo_subset_Ioo_right hε.le)
    have hBpos_sub : Bpos ⊆ B := prod_mono Subset.rfl (Ioo_subset_Ioo_left (by linarith))
    have hUneg_lt : ∀ p ∈ Bneg, cSqDist v (Ψ p) < r ^ 2 := fun p hp ↦ by
      rw [hΨ_F p (hBneg_sub hp), ← hf0]
      exact hf_strict (hBneg_sub hp).2 ⟨by linarith, by linarith⟩ hp.2.2
    have hUpos_gt : ∀ p ∈ Bpos, r ^ 2 < cSqDist v (Ψ p) := fun p hp ↦ by
      rw [hΨ_F p (hBpos_sub hp), ← hf0]
      exact hf_strict ⟨by linarith, by linarith⟩ (hBpos_sub hp).2 hp.2.1
    have hΩ₀_lt : ∀ z ∈ Ω₀, cSqDist v z < r ^ 2 := fun z hz ↦ by
      rw [show Ω₀ = cOriginComp v r from rfl, cOriginComp_def] at hz
      exact connectedComponentIn_subset _ _ hz
    have hUneg_sub_Ω₀ : Ψ '' Bneg ⊆ Ω₀ := by
      have hmeet : (U ∩ Ω₀).Nonempty := mem_closure_iff.mp hz₀.1 U hU_open hz₀_U
      obtain ⟨w₀, ⟨p₀, hp₀, rfl⟩, hw₀_Ω₀⟩ := hmeet
      have hp₀_neg : p₀.2 < 0 := by
        have hlt : cSqDist v (Ψ p₀) < r ^ 2 := hΩ₀_lt _ hw₀_Ω₀
        rw [hΨ_F p₀ hp₀, ← hf0] at hlt
        exact hf_strict.lt_iff_lt hp₀.2 ⟨by linarith, by linarith⟩ |>.mp hlt
      have hp₀_Bneg : p₀ ∈ Bneg := ⟨hp₀.1, hp₀.2.1, hp₀_neg⟩
      have hconn : IsPreconnected (Ψ '' Bneg) :=
        ((isPreconnected_Ioo.prod isPreconnected_Ioo).image Ψ hΨ_cd.continuous.continuousOn)
      have hsub_lt : Ψ '' Bneg ⊆ {z : ℂ | cSqDist v z < r ^ 2} := by
        rintro _ ⟨p, hp, rfl⟩; exact hUneg_lt p hp
      have hcc := hconn.subset_connectedComponentIn ⟨p₀, hp₀_Bneg, rfl⟩ hsub_lt
      have heq_cc : connectedComponentIn {z : ℂ | cSqDist v z < r ^ 2} (Ψ p₀) = Ω₀ := by
        rw [show Ω₀ = cOriginComp v r from rfl, cOriginComp_def] at hw₀_Ω₀ ⊢
        exact (connectedComponentIn_eq hw₀_Ω₀).symm
      rwa [heq_cc] at hcc
    have hUpos_disj_cl : Disjoint (Ψ '' Bpos) (closure Ω₀) := by
      rw [Set.disjoint_left]
      rintro _ ⟨p, hp, rfl⟩ hcl
      have hle : cSqDist v (Ψ p) ≤ r ^ 2 := by
        have hsub : Ω₀ ⊆ {z : ℂ | cSqDist v z ≤ r ^ 2} := fun z hz ↦
          le_of_lt (hΩ₀_lt z hz)
        exact (isClosed_le hF_cd.continuous continuous_const).closure_subset_iff.mpr hsub hcl
      linarith [hUpos_gt p hp]
    have h0_mem_K : ∀ t ∈ Ioo (-ε) ε, Φ z₀ t ∈ K := fun t ht ↦ by
      have hcl : Φ z₀ t ∈ closure Ω₀ := by
        rw [mem_closure_iff_seq_limit]
        refine ⟨fun n : ℕ ↦ Ψ (t, -ε / (n + 2 : ℝ)), fun n ↦ ?_, ?_⟩
        · refine hUneg_sub_Ω₀ ⟨(t, -ε / (n + 2 : ℝ)), ⟨ht, ?_, ?_⟩, rfl⟩
          · dsimp only
            have h2 : (2 : ℝ) ≤ (n : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
            have hdiv : ε / ((n : ℝ) + 2) < ε := div_lt_self hε (by linarith)
            rw [neg_div]; linarith
          · exact div_neg_of_neg_of_pos (by linarith) (by positivity)
        · have htend : Tendsto (fun n : ℕ ↦ (t, -ε / ((n : ℝ) + 2))) atTop (𝓝 (t, (0 : ℝ))) := by
            refine tendsto_const_nhds.prodMk_nhds ?_
            have hinv : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 2)) atTop (𝓝 0) := by
              have h := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp
                (tendsto_add_atTop_nat 1)
              refine h.congr fun n ↦ ?_
              simp only [Function.comp_def, Nat.cast_add, Nat.cast_one]
              ring
            simpa [div_eq_mul_inv] using hinv.const_mul (-ε)
          have hlim := (hΨ_cd.continuous.tendsto (t, 0)).comp htend
          simpa only [Function.comp_def, Ψ, zero_smul, add_zero] using hlim
      refine ⟨hcl, fun hint ↦ ?_⟩
      rw [hΩ₀_open.interior_eq] at hint
      have hlt : cSqDist v (Φ z₀ t) < r ^ 2 := hΩ₀_lt _ hint
      linarith [hΦ_sqDist z₀ hsq0 t]
    have hU_inter_K : U ∩ K = Φ z₀ '' Ioo (-ε) ε := by
      ext w
      constructor
      · rintro ⟨⟨p, hp, rfl⟩, hwK⟩
        have hsq : cSqDist v (Ψ p) = r ^ 2 := hK_sqDist _ hwK
        rw [hΨ_F p hp, ← hf0] at hsq
        have hp2 : p.2 = 0 := hf_strict.injOn hp.2 ⟨by linarith, by linarith⟩ hsq
        refine ⟨p.1, hp.1, ?_⟩
        simp [Ψ, hp2]
      · rintro ⟨t, ht, rfl⟩
        exact ⟨⟨(t, 0), ⟨ht, ⟨by linarith, by linarith⟩⟩, by simp [Ψ]⟩, h0_mem_K t ht⟩
    have hU_diff_cl : U \ closure Ω₀ = Ψ '' Bpos := by
      ext w
      constructor
      · rintro ⟨⟨p, hp, rfl⟩, hnot⟩
        have hp2 : 0 < p.2 := by
          by_contra hle
          push Not at hle
          rcases hle.lt_or_eq with hlt | heq
          · exact hnot (subset_closure (hUneg_sub_Ω₀ ⟨p, ⟨hp.1, hp.2.1, hlt⟩, rfl⟩))
          · have hmemK : Ψ p ∈ K := by
              have : Ψ p = Φ z₀ p.1 := by simp [Ψ, heq]
              rw [this]; exact h0_mem_K p.1 hp.1
            exact hnot (frontier_subset_closure hmemK)
        exact ⟨p, ⟨hp.1, hp2, hp.2.2⟩, rfl⟩
      · rintro ⟨p, hp, rfl⟩
        exact ⟨⟨p, hBpos_sub hp, rfl⟩, Set.disjoint_left.mp hUpos_disj_cl ⟨p, hp, rfl⟩⟩
    have hI_ham : Complex.I * cHamField v z₀ = -g₀ := by
      rw [cHamField, ← mul_assoc, Complex.I_mul_I, neg_one_mul]
    refine ⟨ε, U, hε, hU_open, hz₀_U,
      fun t ht ↦ ⟨⟨(t, 0), ⟨ht, ⟨by linarith, by linarith⟩⟩, by simp [Ψ]⟩, h0_mem_K t ht⟩,
      hU_inter_K, ?_, ?_, ?_, ?_, ?_⟩
    · intro t ht hret
      have h1 : Ψ (t, 0) = Ψ (0, 0) := by simpa [Ψ, hΦ_zero] using hret
      have hpair := hΨ_inj ⟨ht, ⟨by linarith, by linarith⟩⟩
        ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩ h1
      exact congrArg Prod.fst hpair
    · intro h hh
      have heq : z₀ + h • (Complex.I * cHamField v z₀) = Ψ (0, -h) := by
        simp [Ψ, hΦ_zero, hI_ham, smul_neg]
      rw [heq]
      exact hUneg_sub_Ω₀ ⟨(0, -h),
        ⟨⟨by linarith, by linarith⟩, by linarith [hh.2], by linarith [hh.1]⟩, rfl⟩
    · intro h hh
      have heq : z₀ - h • (Complex.I * cHamField v z₀) = Ψ (0, h) := by
        simp [Ψ, hΦ_zero, hI_ham, smul_neg, sub_neg_eq_add]
      rw [heq]
      exact Set.disjoint_left.mp hUpos_disj_cl
        ⟨(0, h), ⟨⟨by linarith, by linarith⟩, hh.1, hh.2⟩, rfl⟩
    · rw [hU_diff_cl]
      exact (isPreconnected_Ioo.prod isPreconnected_Ioo).image Ψ hΨ_cd.continuous.continuousOn
    · intro h hh
      rw [hU_diff_cl]
      have heq : z₀ - h • (Complex.I * cHamField v z₀) = Ψ (0, h) := by
        simp [Ψ, hΦ_zero, hI_ham, smul_neg, sub_neg_eq_add]
      rw [heq]
      exact ⟨(0, h), ⟨⟨by linarith, by linarith⟩, hh.1, hh.2⟩, rfl⟩
  -- Step 3: Invariance of `K` under `Φ`.
  have hΦ_K : ∀ z ∈ K, ∀ t : ℝ, Φ z t ∈ K := by
    intro z hz
    set A : Set ℝ := {t : ℝ | Φ z t ∈ K}
    have hA_cl : IsClosed A :=
      isClosed_frontier.preimage (ODE.continuous_globalSolution_apply w hL z)
    have hA_op : IsOpen A := by
      rw [Metric.isOpen_iff]
      intro t₀ ht₀
      obtain ⟨ε, _, hε, _, _, hbox_K, _, _, _, _, _, _⟩ := hflow_box (Φ z t₀) ht₀
      refine ⟨ε, hε, fun t ht ↦ ?_⟩
      have hdt : t - t₀ ∈ Ioo (-ε) ε := by
        rw [mem_ball, Real.dist_eq, abs_lt] at ht; exact ht
      have heq : Φ z t = Φ (Φ z t₀) (t - t₀) := by rw [← hΦ_add]; congr 1; ring
      change Φ z t ∈ K
      rw [heq]
      exact (hbox_K (t - t₀) hdt).2
    have hA_eq : A = univ := (isClopen_iff.mp ⟨hA_cl, hA_op⟩).resolve_left
      (Set.Nonempty.ne_empty ⟨0, by simp [A, hΦ_zero, hz]⟩)
    intro t
    exact eq_univ_iff_forall.mp hA_eq t
  -- Step 4: Finite subcover of compact `K` by flow boxes, periodicity, and finite orbit family.
  choose boxEps boxU hboxEps hboxOpen hboxMem hboxSubK hboxInterK hboxDisjRet hboxIn hboxOut
    hboxPreconn hboxOutMem using hflow_box
  have hcover : K ⊆ ⋃ z : K, boxU z.val z.property :=
      fun z hz ↦ mem_iUnion.mpr ⟨⟨z, hz⟩, hboxMem z hz⟩
  obtain ⟨finCov, hfinCov⟩ := hK_cpt.elim_finite_subcover (fun z : K ↦ boxU z.val z.property)
    (fun z ↦ hboxOpen z.val z.property) hcover
  set N : ℕ := finCov.card
  let eCov : Fin N ≃ finCov := finCov.equivFin.symm
  let xCov : Fin N → ℂ := fun i ↦ (eCov i).val.val
  have hxCov_K : ∀ i : Fin N, xCov i ∈ K := fun i ↦ (eCov i).val.property
  let εCov : Fin N → ℝ := fun i ↦ boxEps (xCov i) (hxCov_K i)
  let UCov : Fin N → Set ℂ := fun i ↦ boxU (xCov i) (hxCov_K i)
  have hUCov_cover : K ⊆ ⋃ i : Fin N, UCov i := fun z hz ↦ by
    obtain ⟨a, ha, hza⟩ := mem_iUnion₂.mp (hfinCov hz)
    refine mem_iUnion.mpr ⟨finCov.equivFin ⟨a, ha⟩, ?_⟩
    simpa [UCov, xCov, eCov] using hza
  -- Every point `z ∈ K` is strictly periodic under `Φ`, with minimal positive period `T z > 0`.
  have hexists_per : ∀ z ∈ K, ∃ T : ℝ, 0 < T ∧ Function.Periodic (Φ z) T ∧
      InjOn (Φ z) (Ico 0 T) := by
    intro z hz
    set S : ℝ := 2 * (∑ i : Fin N, εCov i) + 1
    have hε_pos : ∀ i : Fin N, 0 < εCov i := fun i ↦ hboxEps (xCov i) (hxCov_K i)
    have hS_gt : ∀ i : Fin N, 2 * εCov i < S := fun i ↦ by
      have hle : εCov i ≤ ∑ j : Fin N, εCov j :=
        Finset.single_le_sum (fun j _ ↦ (hε_pos j).le) (Finset.mem_univ i)
      linarith
    have hpk_cov : ∀ k : Fin (N + 1), ∃ i : Fin N, Φ z ((k : ℝ) * S) ∈ UCov i := fun k ↦
      mem_iUnion.mp (hUCov_cover (hΦ_K z hz ((k : ℝ) * S)))
    choose f hf using hpk_cov
    obtain ⟨k₁, k₂, hne, hfeq⟩ := Fintype.exists_ne_map_eq_of_card_lt f (by simp)
    obtain ⟨j, k, hjk, hfj, hfk⟩ :
        ∃ j k : Fin (N + 1), j < k ∧ Φ z ((j : ℝ) * S) ∈ UCov (f k₁) ∧
          Φ z ((k : ℝ) * S) ∈ UCov (f k₁) := by
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact ⟨k₁, k₂, hlt, hf k₁, hfeq ▸ hf k₂⟩
      · exact ⟨k₂, k₁, hgt, hfeq ▸ hf k₂, hf k₁⟩
    set i₀ := f k₁
    have hmem_j : Φ z ((j : ℝ) * S) ∈ Φ (xCov i₀) '' Ioo (-εCov i₀) (εCov i₀) := by
      rw [← hboxInterK (xCov i₀) (hxCov_K i₀)]
      exact ⟨hfj, hΦ_K z hz _⟩
    have hmem_k : Φ z ((k : ℝ) * S) ∈ Φ (xCov i₀) '' Ioo (-εCov i₀) (εCov i₀) := by
      rw [← hboxInterK (xCov i₀) (hxCov_K i₀)]
      exact ⟨hfk, hΦ_K z hz _⟩
    obtain ⟨s₁, hs₁, hxj⟩ := hmem_j
    obtain ⟨s₂, hs₂, hxk⟩ := hmem_k
    set t_ret : ℝ := ((k : ℝ) - (j : ℝ)) * S - (s₂ - s₁)
    have ht_ret_pos : 0 < t_ret := by
      have hkj1 : (1 : ℝ) ≤ (k : ℝ) - (j : ℝ) := by
        have hnat : (j : ℕ) + 1 ≤ (k : ℕ) := hjk
        have hreal : ((j : ℕ) : ℝ) + 1 ≤ ((k : ℕ) : ℝ) := by exact_mod_cast hnat
        linarith
      have hS_pos : 0 < S := lt_trans (by linarith [hε_pos i₀]) (hS_gt i₀)
      have hmul : S ≤ ((k : ℝ) - (j : ℝ)) * S := by nlinarith
      linarith [hS_gt i₀, hs₁.1, hs₂.2]
    have hret_eq : Φ z t_ret = z := by
      have h1 : Φ (Φ (xCov i₀) s₁) (s₂ - s₁) = Φ (xCov i₀) s₂ := by
        rw [← hΦ_add]; congr 1; ring
      rw [hxj, hxk, ← hΦ_add] at h1
      have h2 : Φ (Φ z ((j : ℝ) * S + (s₂ - s₁))) (-((j : ℝ) * S + (s₂ - s₁))) =
          Φ (Φ z ((k : ℝ) * S)) (-((j : ℝ) * S + (s₂ - s₁))) := by rw [h1]
      rw [← hΦ_add, ← hΦ_add] at h2
      have harg1 : (j : ℝ) * S + (s₂ - s₁) + -((j : ℝ) * S + (s₂ - s₁)) = 0 := by ring
      have harg2 : (k : ℝ) * S + -((j : ℝ) * S + (s₂ - s₁)) = t_ret := by dsimp [t_ret]; ring
      rw [harg1, harg2, hΦ_zero] at h2
      exact h2.symm
    set Rset : Set ℝ := {t : ℝ | 0 < t ∧ Φ z t = z}
    have hR_ne : Rset.Nonempty := ⟨t_ret, ht_ret_pos, hret_eq⟩
    have hR_bdd : ∀ t ∈ Rset, boxEps z hz ≤ t := fun t ht ↦ by
      by_contra hlt
      push Not at hlt
      have h0 := hboxDisjRet z hz t ⟨by linarith [ht.1, hboxEps z hz], hlt⟩ ht.2
      exact ht.1.ne' h0
    set T : ℝ := sInf Rset
    have hT_ge : boxEps z hz ≤ T := le_csInf hR_ne hR_bdd
    have hT_pos : 0 < T := lt_of_lt_of_le (hboxEps z hz) hT_ge
    have hT_ret : Φ z T = z := by
      have hcl_mem : T ∈ closure Rset := csInf_mem_closure hR_ne ⟨boxEps z hz, hR_bdd⟩
      have hsub : Rset ⊆ {t : ℝ | Φ z t = z} := fun _ ht ↦ ht.2
      have hcl_eq : IsClosed {t : ℝ | Φ z t = z} :=
        isClosed_eq (ODE.continuous_globalSolution_apply w hL z) continuous_const
      exact hcl_eq.closure_subset_iff.mpr hsub hcl_mem
    have hT_per : Function.Periodic (Φ z) T := fun t ↦ by
      rw [add_comm, hΦ_add, hT_ret]
    have hT_inj : InjOn (Φ z) (Ico 0 T) := by
      intro t₁ ht₁ t₂ ht₂ h12
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hdiff : Φ z (t₂ - t₁) = z := by
          have h := congrArg (fun a ↦ Φ a (-t₁)) h12
          rw [← hΦ_add, ← hΦ_add, add_neg_cancel, hΦ_zero] at h
          simpa [sub_eq_add_neg] using h.symm
        have hle : T ≤ t₂ - t₁ := csInf_le ⟨boxEps z hz, hR_bdd⟩ ⟨sub_pos.mpr hlt, hdiff⟩
        linarith [ht₁.1, ht₂.2]
      · have hdiff : Φ z (t₁ - t₂) = z := by
          have h := congrArg (fun a ↦ Φ a (-t₂)) h12
          rw [← hΦ_add, ← hΦ_add, add_neg_cancel, hΦ_zero] at h
          simpa [sub_eq_add_neg] using h
        have hle : T ≤ t₁ - t₂ := csInf_le ⟨boxEps z hz, hR_bdd⟩ ⟨sub_pos.mpr hgt, hdiff⟩
        linarith [ht₂.1, ht₁.2]
    exact ⟨T, hT_pos, hT_per, hT_inj⟩
  -- Deduplicate orbits of `xCov i` into pairwise disjoint smooth closed curves covering `K`.
  have horb_disj : ∀ i j : Fin N,
      Set.range (Φ (xCov i)) = Set.range (Φ (xCov j)) ∨
        Disjoint (Set.range (Φ (xCov i))) (Set.range (Φ (xCov j))) := by
    intro i j
    by_cases hmeet : (Set.range (Φ (xCov i)) ∩ Set.range (Φ (xCov j))).Nonempty
    · left
      obtain ⟨p, ⟨t₁, ht₁⟩, ⟨t₂, ht₂⟩⟩ := hmeet
      have hshift : ∀ t : ℝ, Φ (xCov i) t = Φ (xCov j) (t₂ + (t - t₁)) := fun t ↦ by
        calc Φ (xCov i) t = Φ (Φ (xCov i) t₁) (t - t₁) := by rw [← hΦ_add]; congr 1; ring
          _ = Φ (Φ (xCov j) t₂) (t - t₁) := by rw [ht₁, ht₂]
          _ = Φ (xCov j) (t₂ + (t - t₁)) := (hΦ_add _ _ _).symm
      ext q
      constructor
      · rintro ⟨t, rfl⟩; exact ⟨t₂ + (t - t₁), (hshift t).symm⟩
      · rintro ⟨s, rfl⟩
        refine ⟨s - t₂ + t₁, ?_⟩
        rw [hshift]; congr 1; ring
    · right
      exact Set.disjoint_iff_inter_eq_empty.mpr (Set.not_nonempty_iff_eq_empty.mp hmeet)
  obtain ⟨m, idx, hidx_disj, hidx_union⟩ := exists_distinct_orbit_reps horb_disj
  let γ : Fin m → ℝ → ℂ := fun j ↦ Φ (xCov (idx j))
  have hγ_per_exists : ∀ j : Fin m, ∃ T : ℝ, 0 < T ∧ Function.Periodic (γ j) T ∧
      InjOn (γ j) (Ico 0 T) := fun j ↦ hexists_per (xCov (idx j)) (hxCov_K (idx j))
  choose T hT_pos hT_per hT_inj using hγ_per_exists
  have hγ_cd : ∀ j, ContDiff ℝ (⊤ : ℕ∞) (γ j) := fun j ↦
    hΦ_cd.comp (contDiff_const.prodMk contDiff_id)
  have hγ_cd1 : ∀ j, ContDiff ℝ 1 (γ j) := fun j ↦ (hγ_cd j).of_le (by simp)
  have hγ_ac : ∀ j, AbsolutelyContinuousOnInterval (γ j) 0 (T j) := fun j ↦
    contDiff_one_ac_aux (hγ_cd1 j)
  have hγ_closed : ∀ j, γ j 0 = γ j (T j) := fun j ↦ by simpa using (hT_per j 0).symm
  have hγ_sq : ∀ j t, cSqDist v (γ j t) = r ^ 2 := fun j t ↦
    hΦ_sqDist (xCov (idx j)) (hK_sqDist _ (hxCov_K (idx j))) t
  have hγ_deriv : ∀ j t, deriv (γ j) t = cHamField v (γ j t) := fun j t ↦
    (hΦ_deriv_ham (xCov (idx j)) (hK_sqDist _ (hxCov_K (idx j))) t).deriv
  have hγ_deriv_ne : ∀ j t, deriv (γ j) t ≠ 0 := fun j t ↦ by
    rw [hγ_deriv, cHamField]
    exact mul_ne_zero Complex.I_ne_zero
      (cGradF_ne_zero_of_fderiv_ne_zero (hv_diff _) (hreg _ (hγ_sq j t)))
  have hγ_img_eq_range : ∀ j, γ j '' uIcc 0 (T j) = Set.range (γ j) := fun j ↦ by
    rw [uIcc_of_le (hT_pos j).le]
    refine Subset.antisymm (image_subset_range _ _) ?_
    rintro _ ⟨t, rfl⟩
    have hfl : t - (⌊t / T j⌋ : ℝ) * T j ∈ Ico 0 (T j) := by
      have h1 := Int.floor_le (t / T j)
      have h2 := Int.lt_floor_add_one (t / T j)
      rw [le_div_iff₀ (hT_pos j)] at h1
      rw [div_lt_iff₀ (hT_pos j)] at h2
      exact ⟨by linarith, by linarith⟩
    refine ⟨t - (⌊t / T j⌋ : ℝ) * T j, Ico_subset_Icc_self hfl, ?_⟩
    have h := (hT_per j).int_mul (-⌊t / T j⌋) t
    simpa [sub_eq_add_neg, neg_mul] using h
  have hγ_disj : ∀ i j, i ≠ j → Disjoint (γ i '' uIcc 0 (T i)) (γ j '' uIcc 0 (T j)) := by
    intro i j hij
    rw [hγ_img_eq_range i, hγ_img_eq_range j]
    exact hidx_disj i j hij
  have hγ_union_K : (⋃ j : Fin m, γ j '' uIcc 0 (T j)) = K := by
    simp_rw [hγ_img_eq_range]
    change (⋃ j : Fin m, Set.range (Φ (xCov (idx j)))) = K
    rw [hidx_union]
    refine Subset.antisymm ?_ ?_
    · refine iUnion_subset fun i ↦ ?_
      rintro _ ⟨t, rfl⟩
      exact hΦ_K (xCov i) (hxCov_K i) t
    · intro z hz
      obtain ⟨i, hi⟩ := mem_iUnion.mp (hUCov_cover hz)
      have hmem : z ∈ Φ (xCov i) '' Ioo (-εCov i) (εCov i) := by
        rw [← hboxInterK (xCov i) (hxCov_K i)]
        exact ⟨hi, hz⟩
      obtain ⟨t, _, rfl⟩ := hmem
      exact mem_iUnion.mpr ⟨i, ⟨t, rfl⟩⟩
  -- Step 5: Total winding number `W z = ∑ j, windingNumber (γ j) 0 (T j) z`.
  let W : ℂ → ℂ := fun z ↦ ∑ j : Fin m, Contour.windingNumber (γ j) 0 (T j) z
  have hΩ₀_preconn : IsPreconnected Ω₀ := by
    rw [show Ω₀ = cOriginComp v r from rfl, cOriginComp_def]
    exact isPreconnected_connectedComponentIn
  have hW_cc : ∀ {z w : ℂ}, w ∈ connectedComponentIn Kᶜ z → W w = W z := fun {z w} hw ↦ by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hsub : Kᶜ ⊆ (γ j '' uIcc 0 (T j))ᶜ := by
      rw [← hγ_union_K]
      exact compl_subset_compl.mpr (subset_iUnion (fun i ↦ γ i '' uIcc 0 (T i)) j)
    exact (hγ_ac j).windingNumber_eq_of_mem_connectedComponentIn (hγ_closed j)
      (connectedComponentIn_mono z hsub hw)
  have hW_const_Ω₀ : ∀ z ∈ Ω₀, W z = W 0 := fun z hz ↦ by
    have hsub : Ω₀ ⊆ Kᶜ := fun a ha hK ↦ hK.2 (by rwa [hΩ₀_open.interior_eq])
    have hcc : Ω₀ ⊆ connectedComponentIn Kᶜ 0 :=
      hΩ₀_preconn.subset_connectedComponentIn h0_mem hsub
    exact hW_cc (hcc hz)
  have hW_zero_far : ∀ z : ℂ, r < ‖z‖ → W z = 0 := fun z hz ↦ by
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    apply (hγ_ac j).windingNumber_eq_zero_of_notMem_filledHull (hγ_closed j)
    intro hfill
    have hne : (γ j '' uIcc 0 (T j)).Nonempty := ⟨γ j 0, 0, left_mem_uIcc, rfl⟩
    have hsub : γ j '' uIcc 0 (T j) ⊆ closedBall (0 : ℂ) r :=
      (subset_iUnion (fun i ↦ γ i '' uIcc 0 (T i)) j).trans (hγ_union_K.subset.trans hK_sub_cl)
    have hmem_cb : z ∈ closedBall (0 : ℂ) r :=
      (closedConvexHull_min hsub (convex_closedBall 0 r) isClosed_closedBall)
        (filledHull_subset_closedConvexHull hne hfill)
    rw [mem_closedBall_zero_iff] at hmem_cb
    linarith
  -- Step 6: `+1` jump of `W` across every `w ∈ K` along `± h • (I * cHamField v w)`.
  have hW_jump : ∀ w ∈ K, ∀ᶠ h : ℝ in 𝓝[>] 0,
      W (w + h • (Complex.I * cHamField v w)) =
        W (w - h • (Complex.I * cHamField v w)) + 1 := by
    intro w hw
    have hw_u : w ∈ ⋃ j : Fin m, γ j '' uIcc 0 (T j) := hγ_union_K.symm ▸ hw
    obtain ⟨k, hk⟩ := mem_iUnion.mp hw_u
    obtain ⟨t₀, ht₀_mem, rfl⟩ := hk
    set s : ℝ := t₀ - T k / 2
    let η : ℝ → ℂ := fun t ↦ γ k (t + s)
    have hη_cd1 : ContDiff ℝ 1 η := (hγ_cd1 k).comp (contDiff_id.add contDiff_const)
    have hη_ac : AbsolutelyContinuousOnInterval η 0 (T k) := contDiff_one_ac_aux hη_cd1
    have hη_cl : η 0 = η (T k) := by
      dsimp only [η]
      rw [show T k + s = (0 + s) + T k by ring, hT_per k]
    have hη_inj : InjOn η (Ico 0 (T k)) := injOn_comp_add_aux (hT_pos k) (hT_per k) (hT_inj k) s
    have hmid_pt : T k / 2 + s = t₀ := by dsimp [s]; ring
    have hη_mid : η (T k / 2) = γ k t₀ := by simp [η, hmid_pt]
    have hη_dmid : HasDerivAt η (cHamField v (γ k t₀)) (T k / 2) := by
      have hlin : HasDerivAt (fun t : ℝ ↦ t + s) 1 (T k / 2) :=
        (hasDerivAt_id' (T k / 2)).add_const s
      have hc := (hΦ_deriv_ham (xCov (idx k)) (hK_sqDist _ (hxCov_K (idx k)))
        (T k / 2 + s)).scomp (T k / 2) hlin
      rw [one_smul, hmid_pt] at hc
      exact hc
    have hne_v : cHamField v (γ k t₀) ≠ 0 := by
      rw [← hγ_deriv k t₀]; exact hγ_deriv_ne k t₀
    have hjump_k := hη_ac.eventually_windingNumber_add_I_mul_eq_add_one (hT_pos k) hη_cl hη_inj
      ⟨by linarith [hT_pos k], by linarith [hT_pos k]⟩ hη_dmid hne_v
    rw [hη_mid] at hjump_k
    have himg_k : η '' uIcc 0 (T k) = γ k '' uIcc 0 (T k) := by
      have heq1 : η '' uIcc 0 (T k) = Set.range η := by
        rw [uIcc_of_le (hT_pos k).le]
        refine Subset.antisymm (image_subset_range _ _) ?_
        rintro _ ⟨t, rfl⟩
        have hfl : t - (⌊t / T k⌋ : ℝ) * T k ∈ Ico 0 (T k) := by
          have h1 := Int.floor_le (t / T k)
          have h2 := Int.lt_floor_add_one (t / T k)
          rw [le_div_iff₀ (hT_pos k)] at h1
          rw [div_lt_iff₀ (hT_pos k)] at h2
          exact ⟨by linarith, by linarith⟩
        refine ⟨t - (⌊t / T k⌋ : ℝ) * T k, Ico_subset_Icc_self hfl, ?_⟩
        have hper_η : Function.Periodic η (T k) := fun x ↦ by
          dsimp only [η]; rw [show x + T k + s = (x + s) + T k by ring, hT_per k]
        have h := hper_η.int_mul (-⌊t / T k⌋) t
        simpa [sub_eq_add_neg, neg_mul] using h
      have heq2 : Set.range η = Set.range (γ k) := by
        ext q; constructor
        · rintro ⟨t, rfl⟩; exact ⟨t + s, rfl⟩
        · rintro ⟨t, rfl⟩; exact ⟨t - s, by simp [η]⟩
      rw [heq1, heq2, hγ_img_eq_range k]
    have hev_k : ∀ᶠ h : ℝ in 𝓝[>] 0,
        Contour.windingNumber (γ k) 0 (T k) (γ k t₀ + h • (Complex.I * cHamField v (γ k t₀))) =
          Contour.windingNumber (γ k) 0 (T k) (γ k t₀ - h • (Complex.I * cHamField v (γ k t₀))) +
            1 := by
      filter_upwards [hjump_k] with h ⟨h1, h2, h3⟩
      rw [himg_k] at h1 h2
      rw [← windingNumber_comp_add (hT_pos k) (hγ_cd1 k) (hT_per k) s h1,
        ← windingNumber_comp_add (hT_pos k) (hγ_cd1 k) (hT_per k) s h2]
      exact h3
    have hev_other : ∀ j : Fin m, j ≠ k → ∀ᶠ h : ℝ in 𝓝[>] 0,
        Contour.windingNumber (γ j) 0 (T j) (γ k t₀ + h • (Complex.I * cHamField v (γ k t₀))) =
          Contour.windingNumber (γ j) 0 (T j)
            (γ k t₀ - h • (Complex.I * cHamField v (γ k t₀))) := by
      intro j hjk
      have hnot : γ k t₀ ∉ γ j '' uIcc 0 (T j) :=
        Set.disjoint_left.mp (hγ_disj k j hjk.symm) ⟨t₀, ht₀_mem, rfl⟩
      have hcomp_op : IsOpen (γ j '' uIcc 0 (T j))ᶜ :=
        (isCompact_uIcc.image (hγ_cd1 j).continuous).isClosed.isOpen_compl
      obtain ⟨δ, hδ, hball_disj⟩ := Metric.isOpen_iff.mp hcomp_op (γ k t₀) hnot
      have hloc_const : ∀ z ∈ ball (γ k t₀) δ,
          Contour.windingNumber (γ j) 0 (T j) z = Contour.windingNumber (γ j) 0 (T j) (γ k t₀) := by
        intro z hz
        have hconn : IsPreconnected (ball (γ k t₀) δ) := (convex_ball _ _).isPreconnected
        exact (hγ_ac j).windingNumber_eq_of_mem_connectedComponentIn (hγ_closed j)
          (hconn.subset_connectedComponentIn (mem_ball_self hδ) hball_disj hz)
      have hcont_p : Tendsto (fun h : ℝ ↦ γ k t₀ + h • (Complex.I * cHamField v (γ k t₀)))
          (𝓝[>] 0) (𝓝 (γ k t₀)) := by
        have hc : Continuous (fun h : ℝ ↦ γ k t₀ + h • (Complex.I * cHamField v (γ k t₀))) :=
          continuous_const.add (continuous_id.smul continuous_const)
        simpa only [zero_smul, add_zero] using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
      have hcont_m : Tendsto (fun h : ℝ ↦ γ k t₀ - h • (Complex.I * cHamField v (γ k t₀)))
          (𝓝[>] 0) (𝓝 (γ k t₀)) := by
        have hc : Continuous (fun h : ℝ ↦ γ k t₀ - h • (Complex.I * cHamField v (γ k t₀))) :=
          continuous_const.sub (continuous_id.smul continuous_const)
        simpa only [zero_smul, sub_zero] using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
      filter_upwards [hcont_p (Metric.ball_mem_nhds _ hδ), hcont_m (Metric.ball_mem_nhds _ hδ)] with
        h hp hm
      rw [hloc_const _ hp, hloc_const _ hm]
    have hev_all : ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ j ∈ Finset.univ.erase k,
        Contour.windingNumber (γ j) 0 (T j) (γ k t₀ + h • (Complex.I * cHamField v (γ k t₀))) =
          Contour.windingNumber (γ j) 0 (T j) (γ k t₀ - h • (Complex.I * cHamField v (γ k t₀))) :=
      Filter.eventually_all_finset (Finset.univ.erase k) |>.mpr
        (fun j hj ↦ hev_other j (Finset.ne_of_mem_erase hj))
    filter_upwards [hev_k, hev_all] with h hk_eq hother_eq
    dsimp only [W]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k),
      ← Finset.add_sum_erase _ _ (Finset.mem_univ k), hk_eq,
      Finset.sum_congr rfl fun j hj ↦ hother_eq j hj]
    ring
  -- Step 7: For every `z ∉ closure Ω₀`, `W z = W 0 - 1`.
  have hW_ext : ∀ z ∉ closure Ω₀, W z = W 0 - 1 := by
    intro z hz
    have hz_Kc : z ∈ Kᶜ := fun hK ↦ hz (frontier_subset_closure hK)
    set V : Set ℂ := connectedComponentIn Kᶜ z
    have hKc_open : IsOpen Kᶜ := isClosed_frontier.isOpen_compl
    have hV_open : IsOpen V := hKc_open.connectedComponentIn
    have hV_mem : z ∈ V := mem_connectedComponentIn hz_Kc
    have hV_sub_Kc : V ⊆ Kᶜ := connectedComponentIn_subset Kᶜ z
    have hV_disj_cl : Disjoint V (closure Ω₀) := by
      rw [Set.disjoint_left]
      intro a haV ha_cl
      have ha_Ω₀ : a ∈ Ω₀ := by
        by_contra hnot
        exact hV_sub_Kc haV ⟨ha_cl, by rwa [hΩ₀_open.interior_eq]⟩
      have hcov : V ⊆ Ω₀ ∪ (closure Ω₀)ᶜ := fun b hb ↦ by
        by_cases hbΩ : b ∈ Ω₀
        · exact Or.inl hbΩ
        · refine Or.inr fun hbcl ↦ hV_sub_Kc hb ⟨hbcl, by rwa [hΩ₀_open.interior_eq]⟩
      have hne := isPreconnected_connectedComponentIn Ω₀ (closure Ω₀)ᶜ
        hΩ₀_open isClosed_closure.isOpen_compl hcov ⟨a, haV, ha_Ω₀⟩ ⟨z, hV_mem, hz⟩
      obtain ⟨b, -, hb1, hb2⟩ := hne
      exact hb2 (subset_closure hb1)
    have hfrV_ne : (frontier V).Nonempty := by
      by_contra hempty
      rw [Set.not_nonempty_iff_eq_empty] at hempty
      have hcl_eq : closure V = V := by
        have hsub : closure V ⊆ V := fun a ha ↦ by
          by_contra hnot
          have hfr : a ∈ frontier V := ⟨ha, by rwa [hV_open.interior_eq]⟩
          rw [hempty] at hfr; exact hfr
        exact Subset.antisymm hsub subset_closure
      have hV_clopen : IsClopen V := ⟨by rw [← hcl_eq]; exact isClosed_closure, hV_open⟩
      rcases isClopen_iff.mp hV_clopen with h0 | huniv
      · exact Set.Nonempty.ne_empty ⟨z, hV_mem⟩ h0
      · exact Set.disjoint_left.mp hV_disj_cl (huniv.symm ▸ mem_univ (0 : ℂ))
          (subset_closure h0_mem)
    obtain ⟨w, hw_frV⟩ := hfrV_ne
    have hw_K : w ∈ K := by
      by_contra hw_Kc
      obtain ⟨δ, hδ, hball_Kc⟩ := Metric.isOpen_iff.mp hKc_open w hw_Kc
      obtain ⟨q, hq_V, hq_ball⟩ := Metric.mem_closure_iff.mp hw_frV.1 δ hδ
      have hball_sub : ball w δ ⊆ V := by
        have hcc := (convex_ball w δ).isPreconnected.subset_connectedComponentIn
          (by simpa [dist_comm] using hq_ball) hball_Kc
        rwa [(connectedComponentIn_eq hq_V).symm] at hcc
      exact hw_frV.2 (hV_open.interior_eq.symm ▸ hball_sub (mem_ball_self hδ))
    -- Use the flow box around `w ∈ K`: its outside half `boxU w \ closure Ω₀` meets `V`,
    -- hence is contained in `V`.
    obtain ⟨q, hq_U, hq_V⟩ := mem_closure_iff.mp hw_frV.1 (boxU w hw_K) (hboxOpen w hw_K)
      (hboxMem w hw_K)
    have hq_out : q ∈ boxU w hw_K \ closure Ω₀ :=
      ⟨hq_U, Set.disjoint_left.mp hV_disj_cl hq_V⟩
    have hout_sub_Kc : boxU w hw_K \ closure Ω₀ ⊆ Kᶜ := fun a ha hK ↦
      ha.2 (frontier_subset_closure hK)
    have hout_sub_V : boxU w hw_K \ closure Ω₀ ⊆ V := by
      have hcc := (hboxPreconn w hw_K).subset_connectedComponentIn hq_out hout_sub_Kc
      rwa [(connectedComponentIn_eq hq_V).symm] at hcc
    have hev_ioo : ∀ᶠ h : ℝ in 𝓝[>] 0, h ∈ Ioo 0 (boxEps w hw_K) :=
      Ioo_mem_nhdsGT (hboxEps w hw_K)
    obtain ⟨h, hjump, hh_ioo⟩ := ((hW_jump w hw_K).and hev_ioo).exists
    have hp_in : w + h • (Complex.I * cHamField v w) ∈ Ω₀ := hboxIn w hw_K h hh_ioo
    have hp_out : w - h • (Complex.I * cHamField v w) ∈ V :=
      hout_sub_V (hboxOutMem w hw_K h hh_ioo)
    have hWp : W (w + h • (Complex.I * cHamField v w)) = W 0 := hW_const_Ω₀ _ hp_in
    have hWm : W (w - h • (Complex.I * cHamField v w)) = W z := hW_cc hp_out
    rw [hWp, hWm] at hjump
    linear_combination -hjump
  -- Evaluate at `z_far = (r + 1 : ℂ)` to pin down `W 0 = 1`.
  have hfar_not_cl : ((r + 1 : ℝ) : ℂ) ∉ closure Ω₀ := fun hcl ↦ by
    have hcb := hcl_sub hcl
    rw [mem_closedBall_zero_iff, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (by linarith)] at hcb
    linarith
  have hW_far0 : W ((r + 1 : ℝ) : ℂ) = 0 := hW_zero_far _ (by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]; linarith)
  have hW0_eq_one : W 0 = 1 := by
    have h := hW_ext _ hfar_not_cl
    rw [hW_far0] at h
    linear_combination -h
  have hW_one : ∀ z ∈ Ω₀, W z = 1 := fun z hz ↦ (hW_const_Ω₀ z hz).trans hW0_eq_one
  have hW_zero : ∀ z ∉ closure Ω₀, W z = 0 := fun z hz ↦ by
    rw [hW_ext z hz, hW0_eq_one, sub_self]
  -- Step 8: `∑ j, jordanSign (γ j) 0 (T j) ≤ 1`.
  have hsum_js_le : (∑ j : Fin m, Contour.jordanSign (γ j) 0 (T j)) ≤ 1 := by
    have hterm : ∀ j : Fin m,
        (Contour.jordanSign (γ j) 0 (T j) : ℝ) ≤ (Contour.windingNumber (γ j) 0 (T j) 0).re := by
      intro j
      set w := γ j (T j / 2)
      have hw_K : w ∈ K := by
        rw [← hγ_union_K]
        refine mem_iUnion.mpr ⟨j, ⟨T j / 2, ?_, rfl⟩⟩
        rw [uIcc_of_le (hT_pos j).le]
        exact ⟨by linarith [hT_pos j], by linarith [hT_pos j]⟩
      have hd_mid : HasDerivAt (γ j) (cHamField v w) (T j / 2) :=
        hΦ_deriv_ham (xCov (idx j)) (hK_sqDist _ (hxCov_K (idx j))) (T j / 2)
      have hv_ne : cHamField v w ≠ 0 := by
        rw [← hγ_deriv j (T j / 2)]; exact hγ_deriv_ne j (T j / 2)
      have hev_j := (hγ_ac j).eventually_mem_filledHull_sdiff_and_notMem_of_hasDerivAt
        (hγ_closed j) (hT_inj j)
        ⟨by linarith [hT_pos j], by linarith [hT_pos j]⟩ hd_mid hv_ne
      have hev_ioo : ∀ᶠ h : ℝ in 𝓝[>] 0, h ∈ Ioo 0 (boxEps w hw_K) :=
        Ioo_mem_nhdsGT (hboxEps w hw_K)
      obtain ⟨h, ⟨h_in_j, h_out_j⟩, hh_ioo⟩ := (hev_j.and hev_ioo).exists
      have hΩ₀_sub_Cj : Ω₀ ⊆ (γ j '' uIcc 0 (T j))ᶜ := fun a ha hmem ↦
        (hγ_union_K ▸ mem_iUnion.mpr ⟨j, hmem⟩ : a ∈ K).2 (by rwa [hΩ₀_open.interior_eq])
      have hΩ₀_cc_j : Ω₀ ⊆ connectedComponentIn (γ j '' uIcc 0 (T j))ᶜ 0 :=
        hΩ₀_preconn.subset_connectedComponentIn h0_mem hΩ₀_sub_Cj
      rcases (hγ_ac j).jordanSign_eq_one_or_neg_one (hT_pos j) (hγ_closed j) (hT_inj j) with
        hpos | hneg
      · rw [hpos, Int.cast_one] at h_in_j ⊢
        simp only [one_smul] at h_in_j
        have hp_Ω₀ : w + h • (Complex.I * cHamField v w) ∈ Ω₀ := hboxIn w hw_K h hh_ioo
        have hwind_eq : Contour.windingNumber (γ j) 0 (T j) 0 =
            Contour.windingNumber (γ j) 0 (T j) (w + h • (Complex.I * cHamField v w)) :=
          ((hγ_ac j).windingNumber_eq_of_mem_connectedComponentIn (hγ_closed j)
            (hΩ₀_cc_j hp_Ω₀)).symm
        rw [hwind_eq, (hγ_ac j).windingNumber_eq_jordanSign_of_mem_filledHull_sdiff
          (hT_pos j) (hγ_closed j) (hT_inj j) h_in_j, hpos]
        simp
      · rw [hneg, Int.cast_neg, Int.cast_one] at h_out_j ⊢
        have heq_p : w - h • ((-1 : ℝ) • (Complex.I * cHamField v w)) =
            w + h • (Complex.I * cHamField v w) := by
          simp [neg_smul, smul_neg, sub_neg_eq_add]
        rw [heq_p] at h_out_j
        have hp_Ω₀ : w + h • (Complex.I * cHamField v w) ∈ Ω₀ := hboxIn w hw_K h hh_ioo
        have hwind_eq : Contour.windingNumber (γ j) 0 (T j) 0 =
            Contour.windingNumber (γ j) 0 (T j) (w + h • (Complex.I * cHamField v w)) :=
          ((hγ_ac j).windingNumber_eq_of_mem_connectedComponentIn (hγ_closed j)
            (hΩ₀_cc_j hp_Ω₀)).symm
        rw [hwind_eq, (hγ_ac j).windingNumber_eq_zero_of_notMem_filledHull (hγ_closed j) h_out_j]
        norm_num
    have hsum_real : (∑ j : Fin m, (Contour.jordanSign (γ j) 0 (T j) : ℝ)) ≤ 1 := by
      calc (∑ j : Fin m, (Contour.jordanSign (γ j) 0 (T j) : ℝ))
          ≤ ∑ j : Fin m, (Contour.windingNumber (γ j) 0 (T j) 0).re :=
            Finset.sum_le_sum fun j _ ↦ hterm j
        _ = (W 0).re := by rw [← Complex.re_sum]
        _ = 1 := by rw [hW0_eq_one, Complex.one_re]
    exact_mod_cast hsum_real
  exact ⟨{
    count := m
    curve := γ
    period := T
    period_pos := hT_pos
    contDiff := hγ_cd
    periodic := hT_per
    injOn := hT_inj
    deriv_eq := hγ_deriv
    deriv_ne := hγ_deriv_ne
    sqDist_eq := hγ_sq
    disjoint_traces := hγ_disj
    iUnion_traces_eq_frontier := hγ_union_K
    sum_jordanSign_le_one := hsum_js_le
    sum_windingNumber_eq_one := hW_one
    sum_windingNumber_eq_zero := hW_zero
  }⟩

/-! ### Part 4: Measure-zero frontier and Green's theorems on `cOriginComp v r` -/

theorem volume_frontier_cOriginComp_eq_zero {v : ℂ → ℝ} {r : ℝ}
    (B : RegularLevelBoundary v r) :
    volume (frontier (cOriginComp v r)) = 0 := by
  rw [← B.iUnion_traces_eq_frontier]
  refine measure_iUnion_null fun j ↦ ?_
  have hsub : B.curve j '' uIcc 0 (B.period j) ⊆
      B.curve j '' {t : ℝ | ¬ Surjective (fderiv ℝ (B.curve j) t)} := by
    rintro _ ⟨t, _, rfl⟩
    refine ⟨t, fun hsurj ↦ ?_, rfl⟩
    have hfin := LinearMap.finrank_range_le (fderiv ℝ (B.curve j) t).toLinearMap
    rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Complex.finrank_real_complex,
      Module.finrank_self] at hfin
    omega
  have hk : ((Module.finrank ℝ ℝ - Module.finrank ℝ ℂ + 1 : ℕ) : ℕ∞ω) ≤ (1 : ℕ∞ω) := by
    rw [Complex.finrank_real_complex, Module.finrank_self]
    norm_num
  exact measure_mono_null hsub
    (((B.contDiff j).of_le (by simp)).addHaar_image_criticalPoints_eq_zero volume hk)

private theorem sum_windingWeight_eq_indicator {v : ℂ → ℝ} {r : ℝ}
    (hv : Continuous v) (B : RegularLevelBoundary v r) :
    ∀ᵐ z ∂volume, (∑ j : Fin B.count, Green.windingWeight (B.curve j) 0 (B.period j) z) =
      (cOriginComp v r).indicator (fun _ ↦ (1 : ℝ)) z := by
  filter_upwards [compl_mem_ae_iff.mpr (volume_frontier_cOriginComp_eq_zero B)] with z hz
  have hnot_j : ∀ j : Fin B.count, z ∉ B.curve j '' uIcc 0 (B.period j) := fun j hmem ↦
    hz (B.iUnion_traces_eq_frontier ▸ mem_iUnion.mpr ⟨j, hmem⟩)
  have hre : (∑ j : Fin B.count, Green.windingWeight (B.curve j) 0 (B.period j) z) =
      (∑ j : Fin B.count, Contour.windingNumber (B.curve j) 0 (B.period j) z).re := by
    rw [Complex.re_sum]
    exact Finset.sum_congr rfl fun j _ ↦ Green.windingWeight_eq_of_notMem (hnot_j j)
  rw [hre]
  by_cases hmem : z ∈ cOriginComp v r
  · rw [B.sum_windingNumber_eq_one z hmem, Complex.one_re, Set.indicator_of_mem hmem]
  · have hnot_cl : z ∉ closure (cOriginComp v r) := fun hcl ↦
      hz ⟨hcl, by rwa [(isOpen_cOriginComp hv r).interior_eq]⟩
    rw [B.sum_windingNumber_eq_zero z hnot_cl, Complex.zero_re, Set.indicator_of_notMem hmem]

/-- **Green's curl theorem on `cOriginComp v r`** for any `C¹` fields `P, Q : ℂ → ℝ` on
`ball 0 (r + 1)`. -/
theorem green_curl_cOriginComp {v : ℂ → ℝ} {r : ℝ} (hv : Continuous v) (hr : 0 < r)
    (B : RegularLevelBoundary v r) {P Q : ℂ → ℝ}
    (hP : ContDiffOn ℝ 1 P (ball 0 (r + 1))) (hQ : ContDiffOn ℝ 1 Q (ball 0 (r + 1))) :
    (∑ j : Fin B.count, ∫ t in (0 : ℝ)..B.period j,
        Green.circulationFun P Q (B.curve j) t) =
      ∫ z in cOriginComp v r, Green.curl P Q z := by
  have hΩ_sub : cOriginComp v r ⊆ ball 0 (r + 1) :=
    (cOriginComp_subset_ball hr).trans (ball_subset_ball (by linarith))
  have hcl_sub : closure (cOriginComp v r) ⊆ ball 0 (r + 1) :=
    (isClosed_closedBall.closure_subset_iff.mpr
      ((cOriginComp_subset_ball hr).trans ball_subset_closedBall)).trans
      (closedBall_subset_ball (by linarith))
  have htrace : ∀ j ∈ (Finset.univ : Finset (Fin B.count)),
      B.curve j '' uIcc 0 (B.period j) ⊆ ball 0 (r + 1) := fun j _ ↦
    (subset_iUnion (fun i ↦ B.curve i '' uIcc 0 (B.period i)) j).trans
      (B.iUnion_traces_eq_frontier.subset.trans (frontier_subset_closure.trans hcl_sub))
  have hindex : ∀ z ∉ ball (0 : ℂ) (r + 1),
      (∑ j ∈ (Finset.univ : Finset (Fin B.count)),
        ((1 : ℤ) : ℂ) * Contour.windingNumber (B.curve j) 0 (B.period j) z) = 0 := fun z hz ↦ by
    simp only [Int.cast_one, one_mul]
    exact B.sum_windingNumber_eq_zero z (fun hcl ↦ hz (hcl_sub hcl))
  have hgreen := Green.green_ac_winding_sum
    (s := (Finset.univ : Finset (Fin B.count))) (γ := B.curve) (a := fun _ ↦ 0) (b := B.period)
    (w := fun _ ↦ (1 : ℤ)) (U := ball 0 (r + 1)) (P := P) (Q := Q)
    (fun j _ ↦ B.period_pos j)
    (fun j _ ↦ contDiff_one_ac_aux ((B.contDiff j).of_le (by simp)))
    (fun j _ ↦ by simpa using (B.periodic j 0).symm)
    isOpen_ball htrace hP hQ hindex
  have heq := hgreen.2.2
  simp only [Int.cast_one, one_mul] at heq
  rw [heq]
  have hae : (fun z ↦ (∑ j : Fin B.count, Green.windingWeight (B.curve j) 0 (B.period j) z) *
      Green.curl P Q z) =ᵐ[volume.restrict (ball 0 (r + 1))]
      (cOriginComp v r).indicator (Green.curl P Q) := by
    filter_upwards [ae_restrict_of_ae (sum_windingWeight_eq_indicator hv B)] with z hz
    rw [hz]
    by_cases hmem : z ∈ cOriginComp v r
    · simp [Set.indicator_of_mem hmem]
    · simp [Set.indicator_of_notMem hmem]
  rw [integral_congr_ae hae,
    setIntegral_indicator (isOpen_cOriginComp hv r).measurableSet,
    inter_eq_self_of_subset_right hΩ_sub]

/-- **Green's outward flux-divergence theorem on `cOriginComp v r`** for any `C¹` vector field
`(X, Y)` on `ball 0 (r + 1)`. -/
theorem green_flux_cOriginComp {v : ℂ → ℝ} {r : ℝ} (hv : Continuous v) (hr : 0 < r)
    (B : RegularLevelBoundary v r) {X Y : ℂ → ℝ}
    (hX : ContDiffOn ℝ 1 X (ball 0 (r + 1))) (hY : ContDiffOn ℝ 1 Y (ball 0 (r + 1))) :
    (∑ j : Fin B.count, ∫ t in (0 : ℝ)..B.period j,
        PaperLib.Green.fluxFun X Y (B.curve j) t) =
      ∫ z in cOriginComp v r, PaperLib.Green.planarDiv X Y z := by
  have h := green_curl_cOriginComp hv hr B hY.neg hX
  simp_rw [← PaperLib.Green.fluxFun_eq_circulationFun, ← PaperLib.Green.planarDiv_eq_curl] at h
  exact h

end TauCeti

end

end
