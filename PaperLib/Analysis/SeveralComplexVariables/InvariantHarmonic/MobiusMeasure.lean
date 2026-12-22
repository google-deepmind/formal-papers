module

public import PaperLib.Geometry.BoundedSymmetricDomain.UnitBall
public import TauCeti.Probability.Distributions.Uniform.Sphere.Basic

import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real
import TauCeti.LinearAlgebra.Complex.Determinant

/-!
# Möbius Automorphisms, Jacobians, and the Poisson–Szegő Kernel on the Complex Unit Ball

Closed-ball identities and boundary homeomorphisms for Rudin's involutive Möbius automorphisms
`Complex.unitBallMobius`, Cartan–Möbius factorization of biholomorphic automorphisms of the complex
unit ball, exact complex and real Jacobian determinants of `Complex.unitBallMobius`, the canonical
Poisson–Szegő kernel `PaperLib.Complex.poissonSzegoKernel`, and the boundary surface-measure
transformation theorem on `Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1`.

## Main declarations

* `PaperLib.Complex.one_sub_inner_ne_zero_of_mem_ball_closedBall`,
  `PaperLib.Complex.one_sub_inner_unitBallMobius`,
  `PaperLib.Complex.one_sub_norm_unitBallMobius_sq_closedBall`,
  `PaperLib.Complex.mapsTo_closedBall_unitBallMobius`,
  `PaperLib.Complex.mapsTo_sphere_unitBallMobius`,
  `PaperLib.Complex.contDiffAt_unitBallMobius_closedBall`,
  `PaperLib.Complex.continuousOn_unitBallMobius_closedBall`,
  `PaperLib.Complex.unitBallMobius_unitBallMobius_closedBall`,
  `PaperLib.Complex.unitBallMobiusSphere`: closed-ball and sphere extension of Rudin's Möbius
  involutions.
* `PaperLib.Complex.unitBallAut_factorization`: Cartan–Möbius factorization `γ = U ∘ φ_a` of any
  biholomorphic automorphism of the open unit ball of a complex inner product space.
* `PaperLib.Complex.norm_det_fderiv_complex_unitBallMobius_sq`,
  `PaperLib.Complex.abs_det_fderiv_real_unitBallMobius`: exact complex and real Jacobian
  determinants of `Complex.unitBallMobius` on `EuclideanSpace ℂ (Fin n)`.
* `PaperLib.Complex.poissonSzegoKernel`: canonical Poisson–Szegő kernel with unfolding, positivity,
  Hermitian symmetry, unitary invariance, Möbius transformation, and smoothness lemmas.
* `PaperLib.Complex.map_withDensity_poissonSzegoKernel_toSphere_volume`,
  `PaperLib.Complex.map_withDensity_poissonSzegoKernel_unitBallMobius`,
  `PaperLib.Complex.integral_poissonSzegoKernel`,
  `PaperLib.Complex.integrable_comp_unitBallMobiusSphere_mul_poissonSzegoKernel_iff`,
  `PaperLib.Complex.integral_comp_unitBallMobiusSphere_mul_poissonSzegoKernel`,
  `PaperLib.Complex.integral_comp_unitBallAut_mul_poissonSzegoKernel`: pushforward of spherical
  surface measure and the normalized uniform sphere probability measure under Möbius automorphisms.

## References

* M. Mateljević, N. Mutavdžić, *The Boundary Schwarz lemma for harmonic and pluriharmonic
  mappings and some generalisations*, arXiv:2111.02384 (2021) (source licensed under CC BY 4.0).
-/

public section

open Filter Function MeasureTheory Metric Set
open scoped ComplexConjugate ContDiff ENNReal Topology

namespace PaperLib.Complex

open _root_.Complex

/-! ### Part 1: Closed-ball Möbius identities -/

section ClosedBallMobius

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- For `a ∈ Metric.ball 0 1` and `z ∈ Metric.closedBall 0 1`, `1 - ⟪a, z⟫_ℂ ≠ 0`. -/
theorem one_sub_inner_ne_zero_of_mem_ball_closedBall {a z : E}
    (ha : a ∈ Metric.ball (0 : E) 1) (hz : z ∈ Metric.closedBall (0 : E) 1) :
    1 - inner ℂ a z ≠ 0 := by
  rw [mem_ball_zero_iff] at ha; rw [mem_closedBall_zero_iff] at hz
  have hlt : ‖inner ℂ a z‖ < 1 :=
    (norm_inner_le_norm a z).trans_lt (by nlinarith [norm_nonneg a, norm_nonneg z])
  intro h; rw [(sub_eq_zero.mp h).symm, norm_one] at hlt; exact lt_irrefl 1 hlt

private lemma one_sub_inner_ne_zero_of_mem_closedBall_ball {a w : E}
    (ha : a ∈ Metric.ball (0 : E) 1) (hw : w ∈ Metric.closedBall (0 : E) 1) :
    1 - inner ℂ w a ≠ 0 := by
  rw [show 1 - inner ℂ w a = conj (1 - inner ℂ a w) by rw [map_sub, map_one, inner_conj_symm]]
  exact (map_ne_zero _).mpr (one_sub_inner_ne_zero_of_mem_ball_closedBall ha hw)

/-- Fundamental inner-product identity for Rudin's Möbius involutions on the closed unit ball. -/
theorem one_sub_inner_unitBallMobius {a z w : E}
    (ha : a ∈ Metric.ball (0 : E) 1) (hz : z ∈ Metric.closedBall (0 : E) 1)
    (hw : w ∈ Metric.closedBall (0 : E) 1) :
    1 - inner ℂ (unitBallMobius a w) (unitBallMobius a z) =
      ((1 - ‖a‖ ^ 2 : ℝ) : ℂ) * (1 - inner ℂ w z) /
        ((1 - inner ℂ a z) * (1 - inner ℂ w a)) := by
  by_cases ha0 : a = 0
  · subst ha0; simp
  have hdz : 1 - inner ℂ a z ≠ 0 := one_sub_inner_ne_zero_of_mem_ball_closedBall ha hz
  have hdw : 1 - inner ℂ w a ≠ 0 := one_sub_inner_ne_zero_of_mem_closedBall_ball ha hw
  have hs_nn : 0 ≤ 1 - ‖a‖ ^ 2 := by rw [mem_ball_zero_iff] at ha; nlinarith [norm_nonneg a]
  let a2 : ℂ := ((‖a‖ ^ 2 : ℝ) : ℂ)
  have ha2_ne : a2 ≠ 0 := ofReal_ne_zero.mpr (sq_pos_of_pos (norm_pos_iff.mpr ha0)).ne'
  have haa : inner ℂ a a = a2 := (inner_self_eq_norm_sq_to_K a).trans (ofReal_pow ‖a‖ 2).symm
  let s : ℝ := Real.sqrt (1 - ‖a‖ ^ 2)
  have hs_sq : (s : ℂ) ^ 2 = 1 - a2 := by
    dsimp only [s, a2]; rw [← ofReal_pow, Real.sq_sqrt hs_nn, ofReal_sub, ofReal_one]
  let cz : ℂ := inner ℂ a z; let cw : ℂ := inner ℂ a w
  have hcw_conj : conj cw = inner ℂ w a := inner_conj_symm w a
  let Pz : E := (cz / a2) • a; let Qz : E := z - Pz
  let Pw : E := (cw / a2) • a; let Qw : E := w - Pw
  have horth_z : inner ℂ a Qz = 0 := by
    dsimp only [Qz, Pz, cz]
    rw [inner_sub_right, inner_smul_right, haa, div_mul_cancel₀ _ ha2_ne, sub_self]
  have horth_w' : inner ℂ Qw a = 0 := by
    rw [← inner_conj_symm]; dsimp only [Qw, Pw, cw]
    rw [inner_sub_right, inner_smul_right, haa, div_mul_cancel₀ _ ha2_ne, sub_self, map_zero]
  have h_aPw_Qz : inner ℂ (a - Pw) Qz = 0 := by
    dsimp only [Pw]; rw [inner_sub_left, inner_smul_left, horth_z, mul_zero, sub_self]
  have h_Qw_aPz : inner ℂ Qw (a - Pz) = 0 := by
    dsimp only [Pz]; rw [inner_sub_right, inner_smul_right, horth_w', mul_zero, sub_self]
  have h_aPw_aPz : inner ℂ (a - Pw) (a - Pz) = a2 - conj cw - cz + conj cw * cz / a2 := by
    rw [show a - Pw = (1 - cw / a2) • a by dsimp only [Pw]; rw [sub_smul, one_smul],
      show a - Pz = (1 - cz / a2) • a by dsimp only [Pz]; rw [sub_smul, one_smul],
      inner_smul_left, inner_smul_right, haa, map_sub, map_one, map_div₀,
      show conj a2 = a2 from conj_ofReal _]; field_simp [ha2_ne]; ring
  have h_Qw_Qz : inner ℂ Qw Qz = inner ℂ w z - conj cw * cz / a2 := by
    have h1 : inner ℂ Qw Pz = 0 := by dsimp only [Pz]; rw [inner_smul_right, horth_w', mul_zero]
    have h2 : inner ℂ Pw Qz = 0 := by dsimp only [Pw]; rw [inner_smul_left, horth_z, mul_zero]
    have h3 : inner ℂ Pw Pz = conj cw * cz / a2 := by
      dsimp only [Pw, Pz]; rw [inner_smul_left, inner_smul_right, haa, map_div₀,
        show conj a2 = a2 from conj_ofReal _]; field_simp [ha2_ne]
    have hwPz : inner ℂ w Pz = inner ℂ Pw Pz := by
      have := congrArg (· + inner ℂ Pw Pz) h1
      dsimp only [Qw] at this; rwa [inner_sub_left, zero_add, sub_add_cancel] at this
    have hPwz : inner ℂ Pw z = inner ℂ Pw Pz := by
      have := congrArg (· + inner ℂ Pw Pz) h2
      dsimp only [Qz] at this; rwa [inner_sub_right, zero_add, sub_add_cancel] at this
    dsimp only [Qw, Qz]; rw [inner_sub_left, inner_sub_right, inner_sub_right, hwPz, hPwz, h3]; ring
  have hnum : inner ℂ (a - Pw - (s : ℂ) • Qw) (a - Pz - (s : ℂ) • Qz) =
      a2 - conj cw - cz + conj cw * cz + (1 - a2) * inner ℂ w z := by
    rw [inner_sub_left, inner_sub_right (a - Pw), inner_sub_right ((s : ℂ) • Qw),
      inner_smul_right, inner_smul_left, inner_smul_left, inner_smul_right,
      h_aPw_Qz, h_Qw_aPz, conj_ofReal, h_aPw_aPz, h_Qw_Qz,
      show (s : ℂ) * ((s : ℂ) * (inner ℂ w z - conj cw * cz / a2)) =
        (1 - a2) * (inner ℂ w z - conj cw * cz / a2) by rw [← mul_assoc, ← sq, hs_sq]]
    simp only [mul_zero, sub_zero, zero_sub]; field_simp [ha2_ne]; ring
  rw [unitBallMobius_of_ne_zero ha0 w, unitBallMobius_of_ne_zero ha0 z, (ofReal_pow ‖a‖ 2).symm]
  change 1 - inner ℂ ((1 - cw)⁻¹ • (a - Pw - (s : ℂ) • Qw))
      ((1 - cz)⁻¹ • (a - Pz - (s : ℂ) • Qz)) =
    ((1 - ‖a‖ ^ 2 : ℝ) : ℂ) * (1 - inner ℂ w z) / ((1 - cz) * (1 - inner ℂ w a))
  rw [inner_smul_left, inner_smul_right, hnum]
  simp only [map_inv₀, map_sub, map_one, hcw_conj, ofReal_sub, ofReal_one]
  change 1 - (1 - inner ℂ w a)⁻¹ * ((1 - cz)⁻¹ *
      (a2 - inner ℂ w a - cz + inner ℂ w a * cz + (1 - a2) * inner ℂ w z)) =
    (1 - a2) * (1 - inner ℂ w z) / ((1 - cz) * (1 - inner ℂ w a))
  have hdz' : 1 - cz ≠ 0 := hdz; field_simp [hdz', hdw]; ring

/-- Fundamental norm identity `1 - ‖φ_a(z)‖² = (1 - ‖a‖²)(1 - ‖z‖²) / ‖1 - ⟪a, z⟫_ℂ‖²` on the
closed unit ball `Metric.closedBall (0 : E) 1`. -/
theorem one_sub_norm_unitBallMobius_sq_closedBall {a z : E}
    (ha : a ∈ Metric.ball (0 : E) 1) (hz : z ∈ Metric.closedBall (0 : E) 1) :
    1 - ‖unitBallMobius a z‖ ^ 2 = (1 - ‖a‖ ^ 2) * (1 - ‖z‖ ^ 2) / ‖1 - inner ℂ a z‖ ^ 2 := by
  have h := one_sub_inner_unitBallMobius ha hz hz
  have hden : (1 - inner ℂ a z) * (1 - inner ℂ z a) = ((‖1 - inner ℂ a z‖ ^ 2 : ℝ) : ℂ) := by
    rw [show 1 - inner ℂ z a = conj (1 - inner ℂ a z) by rw [map_sub, map_one, inner_conj_symm],
      mul_conj, normSq_eq_norm_sq]
  have h1 (x : E) : 1 - inner ℂ x x = ((1 - ‖x‖ ^ 2 : ℝ) : ℂ) := by
    rw [inner_self_eq_norm_sq_to_K]; push_cast; rfl
  rw [h1, h1, hden, ← ofReal_mul, ← ofReal_div] at h; exact ofReal_injective h

/-- `unitBallMobius a` maps `Metric.closedBall (0 : E) 1` into itself. -/
theorem mapsTo_closedBall_unitBallMobius {a : E} (ha : a ∈ Metric.ball (0 : E) 1) :
    MapsTo (unitBallMobius a) (Metric.closedBall (0 : E) 1) (Metric.closedBall (0 : E) 1) := by
  intro z hz
  have ha1 : 0 ≤ 1 - ‖a‖ ^ 2 := by rw [mem_ball_zero_iff] at ha; nlinarith [norm_nonneg a]
  have hz1 : 0 ≤ 1 - ‖z‖ ^ 2 := by rw [mem_closedBall_zero_iff] at hz; nlinarith [norm_nonneg z]
  have hnn : 0 ≤ 1 - ‖unitBallMobius a z‖ ^ 2 := by
    rw [one_sub_norm_unitBallMobius_sq_closedBall ha hz]; positivity
  rw [mem_closedBall_zero_iff]; nlinarith [norm_nonneg (unitBallMobius a z)]

/-- `unitBallMobius a` maps `Metric.sphere (0 : E) 1` into itself. -/
theorem mapsTo_sphere_unitBallMobius {a : E} (ha : a ∈ Metric.ball (0 : E) 1) :
    MapsTo (unitBallMobius a) (Metric.sphere (0 : E) 1) (Metric.sphere (0 : E) 1) := by
  intro z hz
  have h0 : 1 - ‖unitBallMobius a z‖ ^ 2 = 0 := by
    rw [one_sub_norm_unitBallMobius_sq_closedBall ha (sphere_subset_closedBall hz),
      mem_sphere_zero_iff_norm.mp hz]; simp
  rw [mem_sphere_zero_iff_norm]; nlinarith [norm_nonneg (unitBallMobius a z)]

/-- For `a ∈ Metric.ball (0 : E) 1` and `z ∈ Metric.closedBall (0 : E) 1`, `unitBallMobius a` is
`C^n` over `ℂ` at `z`. -/
theorem contDiffAt_unitBallMobius_closedBall {a z : E}
    (ha : a ∈ Metric.ball (0 : E) 1) (hz : z ∈ Metric.closedBall (0 : E) 1) {n : WithTop ℕ∞} :
    ContDiffAt ℂ n (unitBallMobius a) z := by
  by_cases ha0 : a = 0
  · subst ha0
    rw [show unitBallMobius (0 : E) = fun w : E ↦ -w from funext unitBallMobius_zero_left]
    exact contDiff_neg.contDiffAt
  rw [show unitBallMobius a = fun w ↦ (1 - innerSL ℂ a w)⁻¹ •
      (a - (innerSL ℂ a w / (‖a‖ ^ 2 : ℂ)) • a -
        (Real.sqrt (1 - ‖a‖ ^ 2) : ℂ) • (w - (innerSL ℂ a w / (‖a‖ ^ 2 : ℂ)) • a)) by
    ext w; simp [unitBallMobius_of_ne_zero ha0]]
  have hL : ContDiffAt ℂ n (innerSL ℂ a) z := (innerSL ℂ a).contDiff.contDiffAt
  have hP := (hL.div_const (‖a‖ ^ 2 : ℂ)).smul (contDiffAt_const (c := a))
  exact ((contDiffAt_const.sub hL).inv (one_sub_inner_ne_zero_of_mem_ball_closedBall ha hz)).smul
    ((contDiffAt_const.sub hP).sub (contDiffAt_const.smul (contDiffAt_id.sub hP)))

/-- `unitBallMobius a` is continuous on `Metric.closedBall (0 : E) 1`. -/
theorem continuousOn_unitBallMobius_closedBall {a : E} (ha : a ∈ Metric.ball (0 : E) 1) :
    ContinuousOn (unitBallMobius a) (Metric.closedBall (0 : E) 1) :=
  fun _ hz ↦ (contDiffAt_unitBallMobius_closedBall ha hz (n := 0)).continuousAt.continuousWithinAt

/-- Involution law `unitBallMobius a (unitBallMobius a z) = z` on `Metric.closedBall (0 : E) 1`. -/
@[simp] theorem unitBallMobius_unitBallMobius_closedBall {a z : E}
    (ha : a ∈ Metric.ball (0 : E) 1) (hz : z ∈ Metric.closedBall (0 : E) 1) :
    unitBallMobius a (unitBallMobius a z) = z := by
  have hcont : ContinuousAt (fun x ↦ unitBallMobius a (unitBallMobius a x)) z :=
    (contDiffAt_unitBallMobius_closedBall ha (mapsTo_closedBall_unitBallMobius ha hz)
      (n := 0)).continuousAt.comp (contDiffAt_unitBallMobius_closedBall ha hz (n := 0)).continuousAt
  let u : ℕ → E := fun k ↦ ((1 - ((k : ℝ) + 2)⁻¹ : ℝ) : ℂ) • z
  have hu_tendsto : Tendsto u atTop (𝓝 z) := by
    have h0 : Tendsto (fun k : ℕ ↦ ((k : ℝ) + 2)⁻¹) atTop (𝓝 (0 : ℝ)) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have h1 : Tendsto (fun k : ℕ ↦ ((1 - ((k : ℝ) + 2)⁻¹ : ℝ) : ℂ)) atTop (𝓝 (1 : ℂ)) :=
      (continuous_ofReal.tendsto 1).comp (by simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub h0)
    simpa only [one_smul] using (h1.smul_const z : Tendsto u atTop (𝓝 ((1 : ℂ) • z)))
  have hu_mem : ∀ k : ℕ, u k ∈ Metric.ball (0 : E) 1 := fun k ↦ by
    have hpos : (0 : ℝ) < (k : ℝ) + 2 := by positivity
    have hlt1 : 1 - ((k : ℝ) + 2)⁻¹ < 1 := sub_lt_self 1 (inv_pos.mpr hpos)
    have hnn : 0 ≤ 1 - ((k : ℝ) + 2)⁻¹ := by
      linarith [inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) k] : (1 : ℝ) ≤ k + 2)]
    rw [mem_ball_zero_iff]; dsimp only [u]; rw [norm_smul, norm_real, Real.norm_of_nonneg hnn]
    nlinarith [mem_closedBall_zero_iff.mp hz, norm_nonneg z]
  have hcomp := hcont.tendsto.comp hu_tendsto
  rw [show (fun x ↦ unitBallMobius a (unitBallMobius a x)) ∘ u = u from
    funext fun k ↦ unitBallMobius_unitBallMobius ha (hu_mem k)] at hcomp
  exact tendsto_nhds_unique hcomp hu_tendsto

/-- Restriction of Rudin's Möbius involution `unitBallMobius a` to `Metric.sphere (0 : E) 1`. -/
noncomputable def unitBallMobiusSphere {a : E} (ha : a ∈ Metric.ball (0 : E) 1)
    (η : Metric.sphere (0 : E) 1) : Metric.sphere (0 : E) 1 :=
  ⟨unitBallMobius a η, mapsTo_sphere_unitBallMobius ha η.property⟩

/-- Unfolding equation for `PaperLib.Complex.unitBallMobiusSphere`. -/
theorem unitBallMobiusSphere_def {a : E} (ha : a ∈ Metric.ball (0 : E) 1)
    (η : Metric.sphere (0 : E) 1) :
    unitBallMobiusSphere ha η =
        ⟨unitBallMobius a η, mapsTo_sphere_unitBallMobius ha η.property⟩ := by rfl

@[simp] theorem coe_unitBallMobiusSphere {a : E} (ha : a ∈ Metric.ball (0 : E) 1)
    (η : Metric.sphere (0 : E) 1) :
    (unitBallMobiusSphere ha η : E) = unitBallMobius a η := by rfl

/-- `unitBallMobiusSphere ha` is an involution on `Metric.sphere (0 : E) 1`. -/
theorem unitBallMobiusSphere_involutive {a : E} (ha : a ∈ Metric.ball (0 : E) 1) :
    Function.Involutive (unitBallMobiusSphere ha) := fun η ↦
  Subtype.ext (unitBallMobius_unitBallMobius_closedBall ha (sphere_subset_closedBall η.property))

@[simp] theorem unitBallMobiusSphere_unitBallMobiusSphere {a : E}
    (ha : a ∈ Metric.ball (0 : E) 1) (η : Metric.sphere (0 : E) 1) :
    unitBallMobiusSphere ha (unitBallMobiusSphere ha η) = η :=
  unitBallMobiusSphere_involutive ha η

/-- `unitBallMobiusSphere ha` is continuous on `Metric.sphere (0 : E) 1`. -/
theorem continuous_unitBallMobiusSphere {a : E} (ha : a ∈ Metric.ball (0 : E) 1) :
    Continuous (unitBallMobiusSphere ha) :=
  ((continuousOn_unitBallMobius_closedBall ha).comp_continuous continuous_subtypeVal
    fun η ↦ sphere_subset_closedBall η.property).subtype_mk _

/-- `unitBallMobiusSphere ha` is Borel-measurable on `Metric.sphere (0 : E) 1`. -/
theorem measurable_unitBallMobiusSphere [MeasurableSpace E] [BorelSpace E]
    {a : E} (ha : a ∈ Metric.ball (0 : E) 1) :
    Measurable (unitBallMobiusSphere ha) :=
  (continuous_unitBallMobiusSphere ha).measurable

end ClosedBallMobius

/-! ### Part 2: Cartan–Möbius automorphism factorization -/

section AutomorphismFactorization

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

private lemma diskSlice_props {F : E → E}
    (hF_diff : DifferentiableOn ℂ F (Metric.ball (0 : E) 1))
    (hF_maps : MapsTo F (Metric.ball (0 : E) 1) (Metric.ball (0 : E) 1))
    (hF0 : F 0 = 0) {u : E} (hu : ‖u‖ = 1) :
    DifferentiableOn ℂ (fun ζ : ℂ ↦ F (ζ • u)) (Metric.ball (0 : ℂ) 1) ∧
      MapsTo (fun ζ : ℂ ↦ F (ζ • u)) (Metric.ball (0 : ℂ) 1)
        (Metric.closedBall (F ((0 : ℂ) • u)) 1) ∧
      HasDerivAt (fun ζ : ℂ ↦ F (ζ • u)) (fderiv ℂ F 0 u) 0 := by
  have hmem : ∀ ζ ∈ Metric.ball (0 : ℂ) 1, ζ • u ∈ Metric.ball (0 : E) 1 := fun ζ hζ ↦ by
    rw [mem_ball_zero_iff] at hζ ⊢; rwa [norm_smul, hu, mul_one]
  refine ⟨fun ζ hζ ↦ ((hF_diff.differentiableAt (isOpen_ball.mem_nhds (hmem ζ hζ))).comp ζ
      (differentiableAt_id.smul_const u)).differentiableWithinAt,
    fun ζ hζ ↦ by rw [zero_smul, hF0]; exact ball_subset_closedBall (hF_maps (hmem ζ hζ)), ?_⟩
  have h2 : HasFDerivAt F (fderiv ℂ F 0) ((0 : ℂ) • u) := by
    rw [zero_smul]; exact (hF_diff.differentiableAt (ball_mem_nhds 0 zero_lt_one)).hasFDerivAt
  exact h2.comp_hasDerivAt 0 (by simpa using (hasDerivAt_id (0 : ℂ)).smul_const u)

private lemma norm_fderiv_le_one_of_mapsTo_unitBall {F : E → E}
    (hF_diff : DifferentiableOn ℂ F (Metric.ball (0 : E) 1))
    (hF_maps : MapsTo F (Metric.ball (0 : E) 1) (Metric.ball (0 : E) 1))
    (hF0 : F 0 = 0) (v : E) : ‖fderiv ℂ F 0 v‖ ≤ ‖v‖ := by
  by_cases hv : v = 0
  · subst hv; simp
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
  let u : E := ((‖v‖ : ℂ)⁻¹) • v
  have hu : ‖u‖ = 1 := by
    dsimp only [u]; rw [norm_smul, norm_inv, norm_real, Real.norm_of_nonneg hv_pos.le,
      inv_mul_cancel₀ hv_pos.ne']
  obtain ⟨hg_diff, hg_maps, hg_deriv⟩ := diskSlice_props hF_diff hF_maps hF0 hu
  have hle : ‖fderiv ℂ F 0 u‖ ≤ 1 := by
    rw [← hg_deriv.deriv]
    exact Complex.norm_deriv_le_one_of_mapsTo_ball hg_diff hg_maps zero_lt_one
  conv_lhs => rw [show v = (‖v‖ : ℂ) • u by
    dsimp only [u]; rw [smul_smul, mul_inv_cancel₀ (ofReal_ne_zero.mpr hv_pos.ne'), one_smul]]
  rw [map_smul, norm_smul, norm_real, Real.norm_of_nonneg hv_pos.le]; nlinarith

/-- **Cartan–Möbius Automorphism Factorization**: every biholomorphic automorphism `γ` of the open
unit ball `Metric.ball (0 : E) 1` of a complex inner product space factors as `γ = U ∘ φ_a` on
`Metric.ball (0 : E) 1`, where `a = γ⁻¹(0) ∈ Metric.ball (0 : E) 1` and `U : E ≃ₗᵢ[ℂ] E` is a
surjective complex-linear isometry. -/
theorem unitBallAut_factorization {γ : E → E}
    (hγ : IsBiholomorphicOn γ (Metric.ball (0 : E) 1) (Metric.ball (0 : E) 1)) :
    ∃ (a : E) (_ : a ∈ Metric.ball (0 : E) 1) (U : E ≃ₗᵢ[ℂ] E),
      γ a = 0 ∧ ∀ z ∈ Metric.ball (0 : E) 1, γ z = U (unitBallMobius a z) := by
  obtain ⟨γinv, hγinv_bih, hleft, hright⟩ := hγ.exists_symm
  obtain ⟨-, hγinv_bij, -⟩ := isBiholomorphicOn_iff.mp hγinv_bih
  have h0_mem : (0 : E) ∈ Metric.ball (0 : E) 1 := mem_ball_self zero_lt_one
  let a : E := γinv 0
  have ha : a ∈ Metric.ball (0 : E) 1 := hγinv_bij.mapsTo h0_mem
  have hγa : γ a = 0 := hright h0_mem
  let F : E → E := γ ∘ unitBallMobius a; let G : E → E := unitBallMobius a ∘ γinv
  obtain ⟨hF_diff, hF_bij, -⟩ :=
    isBiholomorphicOn_iff.mp (hγ.comp (isBiholomorphicOn_unitBallMobius ha))
  obtain ⟨hG_diff, hG_bij, -⟩ :=
    isBiholomorphicOn_iff.mp ((isBiholomorphicOn_unitBallMobius ha).comp hγinv_bih)
  have hF0 : F 0 = 0 := by simp [F, hγa]
  have hG0 : G 0 = 0 := by simp [G, a]
  have hGF : LeftInvOn G F (Metric.ball (0 : E) 1) := fun z hz ↦ by
    simp [G, F, hleft (mapsTo_unitBallMobius ha hz), unitBallMobius_unitBallMobius ha hz]
  have hFG : RightInvOn G F (Metric.ball (0 : E) 1) := fun w hw ↦ by
    simp [G, F, unitBallMobius_unitBallMobius ha (hγinv_bij.mapsTo hw), hright hw]
  let L : E →L[ℂ] E := fderiv ℂ F 0; let M : E →L[ℂ] E := fderiv ℂ G 0
  have hF_d0 : HasFDerivAt F L 0 :=
    (hF_diff.differentiableAt (ball_mem_nhds 0 zero_lt_one)).hasFDerivAt
  have hG_d0 : HasFDerivAt G M 0 :=
    (hG_diff.differentiableAt (ball_mem_nhds 0 zero_lt_one)).hasFDerivAt
  have hML : M.comp L = ContinuousLinearMap.id ℂ E := by
    have hG_dF0 : HasFDerivAt G M (F 0) := by rwa [hF0]
    exact (hG_dF0.comp 0 hF_d0).unique ((hasFDerivAt_id (0 : E)).congr_of_eventuallyEq
      (Filter.eventually_of_mem (ball_mem_nhds 0 zero_lt_one) hGF))
  have hLM : L.comp M = ContinuousLinearMap.id ℂ E := by
    have hF_dG0 : HasFDerivAt F L (G 0) := by rwa [hG0]
    exact (hF_dG0.comp 0 hG_d0).unique ((hasFDerivAt_id (0 : E)).congr_of_eventuallyEq
      (Filter.eventually_of_mem (ball_mem_nhds 0 zero_lt_one) hFG))
  have hL_norm : ∀ v : E, ‖L v‖ = ‖v‖ := fun v ↦ by
    have h2 : ‖M (L v)‖ ≤ ‖L v‖ :=
      norm_fderiv_le_one_of_mapsTo_unitBall hG_diff hG_bij.mapsTo hG0 (L v)
    have hMLv : M (L v) = v := DFunLike.congr_fun hML v
    rw [hMLv] at h2
    exact le_antisymm (norm_fderiv_le_one_of_mapsTo_unitBall hF_diff hF_bij.mapsTo hF0 v) h2
  let U : E ≃ₗᵢ[ℂ] E :=
    { toLinearEquiv :=
        { toLinearMap := L.toLinearMap, invFun := M
          left_inv := DFunLike.congr_fun hML, right_inv := DFunLike.congr_fun hLM }
      norm_map' := hL_norm }
  have hF_eq : ∀ w ∈ Metric.ball (0 : E) 1, F w = U w := by
    let _ : InnerProductSpace ℝ E := InnerProductSpace.complexToReal
    intro w hw; by_cases hw0 : w = 0
    · subst hw0; simp [hF0]
    have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw0
    let u : E := ((‖w‖ : ℂ)⁻¹) • w
    have hu : ‖u‖ = 1 := by
      dsimp only [u]; rw [norm_smul, norm_inv, norm_real, Real.norm_of_nonneg hw_pos.le,
        inv_mul_cancel₀ hw_pos.ne']
    obtain ⟨hg_diff, hg_maps, hg_deriv⟩ := diskSlice_props (F := F) hF_diff hF_bij.mapsTo hF0 hu
    have hdslope : ‖dslope (fun ζ : ℂ ↦ F (ζ • u)) 0 0‖ = 1 / 1 := by
      rw [dslope_same, hg_deriv.deriv, hL_norm u, hu, div_one]
    have hζ_mem : (‖w‖ : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff, norm_real, Real.norm_of_nonneg hw_pos.le]
      exact mem_ball_zero_iff.mp hw
    have hspec := Complex.affine_of_mapsTo_ball_of_norm_dslope_eq_div
      hg_diff hg_maps (mem_ball_self zero_lt_one) hdslope hζ_mem
    have hwu : (‖w‖ : ℂ) • u = w := by
      dsimp only [u]; rw [smul_smul, mul_inv_cancel₀ (ofReal_ne_zero.mpr hw_pos.ne'), one_smul]
    simp only [hwu, zero_smul, hF0, zero_add, sub_zero, dslope_same, hg_deriv.deriv] at hspec
    change F w = L w; rw [hspec, ← map_smul, hwu]
  exact ⟨a, ha, U, hγa, fun z hz ↦ by
    simpa only [F, Function.comp_apply, unitBallMobius_unitBallMobius ha hz] using
      hF_eq (unitBallMobius a z) (mapsTo_unitBallMobius ha hz)⟩

end AutomorphismFactorization

/-! ### Part 3: Complex and real Jacobian determinant of `unitBallMobius` -/

section MobiusJacobian

private lemma hasFDerivAt_unitBallMobius_ne_zero {n : ℕ}
    {a z : EuclideanSpace ℂ (Fin n)} (ha : a ∈ Metric.ball 0 1) (ha0 : a ≠ 0)
    (hz : z ∈ Metric.closedBall 0 1) :
    let a2 : ℂ := ((‖a‖ ^ 2 : ℝ) : ℂ)
    let s : ℝ := Real.sqrt (1 - ‖a‖ ^ 2)
    let d : ℂ := 1 - inner ℂ a z
    let Nz : EuclideanSpace ℂ (Fin n) :=
      a - (inner ℂ a z / a2) • a - (s : ℂ) • (z - (inner ℂ a z / a2) • a)
    let A : EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n) :=
      (-(s : ℂ)) • ContinuousLinearMap.id ℂ _ + (((s : ℂ) - 1) / a2) • (innerSL ℂ a).smulRight a
    HasFDerivAt (unitBallMobius a)
      (d⁻¹ • A + (d⁻¹ ^ 2) • (innerSL ℂ a).smulRight Nz) z := by
  intro a2 s d Nz A
  have hd : d ≠ 0 := one_sub_inner_ne_zero_of_mem_ball_closedBall ha hz
  have hN_eq : ∀ w : EuclideanSpace ℂ (Fin n),
      a - (inner ℂ a w / a2) • a - (s : ℂ) • (w - (inner ℂ a w / a2) • a) = a + A w := fun w ↦ by
    simp only [A, add_apply, smul_apply, ContinuousLinearMap.id_apply,
      ContinuousLinearMap.smulRight_apply, innerSL_apply_apply]
    rw [smul_sub, smul_smul, smul_smul,
      show ((s : ℂ) - 1) / a2 * inner ℂ a w =
        -(inner ℂ a w / a2) + (s : ℂ) * (inner ℂ a w / a2) by ring,
      add_smul, neg_smul, neg_smul]; abel
  have hfun : unitBallMobius a = fun w ↦ (1 - innerSL ℂ a w)⁻¹ • (a + A w) := by
    funext w; rw [unitBallMobius_of_ne_zero ha0, (ofReal_pow ‖a‖ 2).symm, hN_eq w]; rfl
  have hsc : HasFDerivAt (fun w : EuclideanSpace ℂ (Fin n) ↦ (1 - innerSL ℂ a w)⁻¹)
      ((d⁻¹ ^ 2) • innerSL ℂ a) z :=
    (((hasDerivAt_inv hd).comp_hasFDerivAt z ((innerSL ℂ a).hasFDerivAt.const_sub (1 : ℂ)))
      ).congr_fderiv (by ext v; simp [smul_apply, inv_pow])
  rw [hfun]
  refine (hsc.smul (A.hasFDerivAt.const_add a)).congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
  have hNz : a + A z = Nz := (hN_eq z).symm
  simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply,
    hNz, d]; rw [smul_smul, smul_eq_mul, add_comm]

/-- Complex Jacobian determinant squared of `unitBallMobius a` on `EuclideanSpace ℂ (Fin n)`:
`‖det D_ℂ φ_a(z)‖² = ((1 - ‖a‖²) / ‖1 - ⟪a, z⟫_ℂ‖²)^(n + 1)`. -/
theorem norm_det_fderiv_complex_unitBallMobius_sq {n : ℕ}
    {a z : EuclideanSpace ℂ (Fin n)} (ha : a ∈ Metric.ball 0 1)
    (hz : z ∈ Metric.closedBall 0 1) :
    ‖(fderiv ℂ (unitBallMobius a) z).det‖ ^ 2 =
      ((1 - ‖a‖ ^ 2) / ‖1 - inner ℂ a z‖ ^ 2) ^ (n + 1) := by
  by_cases ha0 : a = 0
  · subst ha0
    have hfd : fderiv ℂ (unitBallMobius (0 : EuclideanSpace ℂ (Fin n))) z =
        ((-1 : ℂ) • ContinuousLinearMap.id ℂ (EuclideanSpace ℂ (Fin n))) := by
      rw [show unitBallMobius (0 : EuclideanSpace ℂ (Fin n)) =
          ((-1 : ℂ) • ContinuousLinearMap.id ℂ (EuclideanSpace ℂ (Fin n))) by
        ext w; simp [unitBallMobius_zero_left]]
      exact ((-1 : ℂ) • ContinuousLinearMap.id ℂ (EuclideanSpace ℂ (Fin n))).hasFDerivAt.fderiv
    rw [hfd, ContinuousLinearMap.det]
    change ‖LinearMap.det ((-1 : ℂ) • (LinearMap.id : EuclideanSpace ℂ (Fin n) →ₗ[ℂ] _))‖ ^ 2 = _
    rw [LinearMap.det_smul, LinearMap.det_id, mul_one, norm_pow, norm_neg, norm_one]; simp
  have hs_nn : 0 ≤ 1 - ‖a‖ ^ 2 := by rw [mem_ball_zero_iff] at ha; nlinarith [norm_nonneg a]
  let a2 : ℂ := ((‖a‖ ^ 2 : ℝ) : ℂ)
  have ha2_ne : a2 ≠ 0 := ofReal_ne_zero.mpr (sq_pos_of_pos (norm_pos_iff.mpr ha0)).ne'
  have haa : inner ℂ a a = a2 := (inner_self_eq_norm_sq_to_K a).trans (ofReal_pow ‖a‖ 2).symm
  let s : ℝ := Real.sqrt (1 - ‖a‖ ^ 2)
  have hs_sq : (s : ℂ) ^ 2 = 1 - a2 := by
    dsimp only [s, a2]; rw [← ofReal_pow, Real.sq_sqrt hs_nn, ofReal_sub, ofReal_one]
  let d : ℂ := 1 - inner ℂ a z
  have hd : d ≠ 0 := one_sub_inner_ne_zero_of_mem_ball_closedBall ha hz
  let Nz : EuclideanSpace ℂ (Fin n) :=
    a - (inner ℂ a z / a2) • a - (s : ℂ) • (z - (inner ℂ a z / a2) • a)
  let A : EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n) :=
    (-(s : ℂ)) • ContinuousLinearMap.id ℂ _ + (((s : ℂ) - 1) / a2) • (innerSL ℂ a).smulRight a
  let L : EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n) :=
    d⁻¹ • A + (d⁻¹ ^ 2) • (innerSL ℂ a).smulRight Nz
  have hfd : fderiv ℂ (unitBallMobius a) z = L :=
    (hasFDerivAt_unitBallMobius_ne_zero ha ha0 hz).fderiv
  let K : Submodule ℂ (EuclideanSpace ℂ (Fin n)) := LinearMap.ker (innerSL ℂ a).toLinearMap
  have hK_mem : ∀ v, v ∈ K ↔ inner ℂ a v = 0 := fun _ ↦ Iff.rfl
  let e : (ℂ × K) ≃ₗ[ℂ] EuclideanSpace ℂ (Fin n) :=
    { toFun := fun p ↦ p.1 • a + (p.2 : EuclideanSpace ℂ (Fin n))
      map_add' := fun p q ↦ by simp [add_smul]; abel
      map_smul' := fun c p ↦ by simp [smul_add, smul_smul]
      invFun := fun v ↦
        (inner ℂ a v / a2, ⟨v - (inner ℂ a v / a2) • a, by
          rw [hK_mem, inner_sub_right, inner_smul_right, haa, div_mul_cancel₀ _ ha2_ne, sub_self]⟩)
      left_inv := fun ⟨t, ⟨y, hy⟩⟩ ↦ by
        have hy0 : inner ℂ a y = 0 := (hK_mem y).mp hy
        have hta : inner ℂ a (t • a + y) / a2 = t := by
          rw [inner_add_right, inner_smul_right, haa, hy0, add_zero, mul_div_cancel_right₀ t ha2_ne]
        refine Prod.ext hta (Subtype.ext ?_)
        change t • a + y - (inner ℂ a (t • a + y) / a2) • a = y; rw [hta, add_sub_cancel_left]
      right_inv := fun v ↦ by simp }
  let T : (ℂ × K) →ₗ[ℂ] (ℂ × K) := e.symm.toLinearMap.comp (L.toLinearMap.comp e.toLinearMap)
  have hdet_eq : (fderiv ℂ (unitBallMobius a) z).det = T.det := by
    rw [hfd, ContinuousLinearMap.det]
    simpa [T, LinearMap.comp_assoc] using (LinearMap.det_conj L.toLinearMap e.symm).symm
  have hL_orth : ∀ y : K, L (y : EuclideanSpace ℂ (Fin n)) = (-(s : ℂ) / d) • (y : _) := fun y ↦ by
    have hy0 : inner ℂ a (y : EuclideanSpace ℂ (Fin n)) = 0 := (hK_mem _).mp y.property
    simp only [L, A, add_apply, smul_apply, ContinuousLinearMap.id_apply,
      ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, hy0, zero_smul, smul_zero,
      add_zero, smul_smul]; congr 1; ring
  have hL_a_inner : inner ℂ a (L a) / a2 = -((s : ℂ) ^ 2) / d ^ 2 := by
    have hAa : A a = -a := by
      simp only [A, add_apply, smul_apply, ContinuousLinearMap.id_apply,
        ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, haa, smul_smul]
      rw [div_mul_cancel₀ _ ha2_ne, ← add_smul,
        show -(s : ℂ) + ((s : ℂ) - 1) = -1 by ring, neg_one_smul]
    have hNz_inner : inner ℂ a Nz = a2 - inner ℂ a z := by
      dsimp only [Nz]
      rw [inner_sub_right, inner_sub_right, inner_smul_right, inner_smul_right, inner_sub_right,
        inner_smul_right, haa, div_mul_cancel₀ _ ha2_ne, sub_self, mul_zero, sub_zero]
    simp only [L, add_apply, smul_apply, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply,
      hAa, haa, inner_add_right, inner_smul_right, inner_neg_right, hNz_inner]
    rw [hs_sq]; field_simp [ha2_ne, hd]; dsimp only [d]; ring
  have hT_orth : ∀ y : K, T (0, y) = (0, (-(s : ℂ) / d) • y) := fun y ↦ by
    have hy0 : inner ℂ a (y : EuclideanSpace ℂ (Fin n)) = 0 := (hK_mem _).mp y.property
    refine Prod.ext ?_ (Subtype.ext ?_)
    · change inner ℂ a (L ((0 : ℂ) • a + (y : EuclideanSpace ℂ (Fin n)))) / a2 = 0
      rw [zero_smul, zero_add, hL_orth y, inner_smul_right, hy0, mul_zero, zero_div]
    · change L ((0 : ℂ) • a + (y : EuclideanSpace ℂ (Fin n))) -
          (inner ℂ a (L ((0 : ℂ) • a + (y : EuclideanSpace ℂ (Fin n)))) / a2) • a =
        (-(s : ℂ) / d) • (y : EuclideanSpace ℂ (Fin n))
      rw [zero_smul, zero_add, hL_orth y, inner_smul_right, hy0, mul_zero, zero_div, zero_smul,
        sub_zero]
  have hT_fst_one : (T (1, 0)).1 = -((s : ℂ) ^ 2) / d ^ 2 := by
    change inner ℂ a (L ((1 : ℂ) • a + ((0 : K) : EuclideanSpace ℂ (Fin n)))) / a2 = _
    rw [one_smul, Submodule.coe_zero, add_zero, hL_a_inner]
  let b₁ : Module.Basis Unit ℂ ℂ := Module.Basis.singleton Unit ℂ
  let b₂ : Module.Basis (Fin (Module.finrank ℂ K)) ℂ K := Module.finBasis ℂ K
  let b : Module.Basis (Unit ⊕ Fin (Module.finrank ℂ K)) ℂ (ℂ × K) := b₁.prod b₂
  let M := LinearMap.toMatrix b b T
  have hb_inl : ∀ i : Unit, b (Sum.inl i) = (1, 0) := fun i ↦
    Prod.ext (by simp [b, b₁]) (b₁.prod_apply_inl_snd b₂ i)
  have hb_inr : ∀ j : Fin (Module.finrank ℂ K), b (Sum.inr j) = (0, b₂ j) := fun j ↦
    Prod.ext (b₁.prod_apply_inr_fst b₂ j) (b₁.prod_apply_inr_snd b₂ j)
  have hM12 : M.toBlocks₁₂ = 0 := by
    ext i j; simp only [M, Matrix.toBlocks₁₂, Matrix.of_apply, LinearMap.toMatrix_apply,
      Matrix.zero_apply]; rw [hb_inr j, hT_orth, b₁.prod_repr_inl b₂]; simp [b₁]
  have hM11 : M.toBlocks₁₁ = Matrix.of (fun _ _ : Unit ↦ -((s : ℂ) ^ 2) / d ^ 2) := by
    ext i j; simp only [M, Matrix.toBlocks₁₁, Matrix.of_apply, LinearMap.toMatrix_apply]
    rw [hb_inl j, b₁.prod_repr_inl b₂, hT_fst_one]; simp [b₁]
  have hM22 : M.toBlocks₂₂ = (-(s : ℂ) / d) • (1 : Matrix (Fin (Module.finrank ℂ K)) _ ℂ) := by
    ext i j
    simp only [M, Matrix.toBlocks₂₂, Matrix.of_apply, LinearMap.toMatrix_apply,
      Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    rw [hb_inr j, hT_orth, b₁.prod_repr_inr b₂, map_smul, smul_apply, smul_eq_mul,
      b₂.repr_self, Finsupp.single_apply]
  have hT_det : T.det = (-((s : ℂ) ^ 2) / d ^ 2) * (-(s : ℂ) / d) ^ Module.finrank ℂ K := by
    rw [← LinearMap.det_toMatrix b T]; change M.det = _
    rw [← Matrix.fromBlocks_toBlocks M, hM12, Matrix.det_fromBlocks_zero₁₂, hM11, hM22,
      Matrix.det_unique (Matrix.of fun _ _ : Unit ↦ -((s : ℂ) ^ 2) / d ^ 2), Matrix.of_apply,
      Matrix.det_smul, Matrix.det_one, mul_one, Fintype.card_fin]
  have hrank : 1 + Module.finrank ℂ K = n := by
    have h1 := e.finrank_eq
    rwa [Module.finrank_prod, Module.finrank_self, finrank_euclideanSpace_fin] at h1
  rw [hdet_eq, hT_det]
  have hnorm_det : ‖(-((s : ℂ) ^ 2) / d ^ 2) * (-(s : ℂ) / d) ^ Module.finrank ℂ K‖ =
      (s / ‖d‖) ^ (n + 1) := by
    rw [norm_mul, norm_div, norm_neg, norm_pow, norm_pow, norm_pow, norm_div, norm_neg,
      norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), ← div_pow, ← pow_add]
    congr 1; omega
  rw [hnorm_det, ← pow_mul, mul_comm (n + 1) 2, pow_mul, div_pow, Real.sq_sqrt hs_nn]

/-- Exact real Jacobian determinant of `unitBallMobius a` on `EuclideanSpace ℂ (Fin n)`:
`|det D_ℝ φ_a(z)| = ((1 - ‖a‖²) / ‖1 - ⟪a, z⟫_ℂ‖²)^(n + 1)`. -/
theorem abs_det_fderiv_real_unitBallMobius {n : ℕ}
    {a z : EuclideanSpace ℂ (Fin n)} (ha : a ∈ Metric.ball 0 1)
    (hz : z ∈ Metric.closedBall 0 1) :
    |(fderiv ℝ (unitBallMobius a) z).det| =
      ((1 - ‖a‖ ^ 2) / ‖1 - inner ℂ a z‖ ^ 2) ^ (n + 1) := by
  have hdC : DifferentiableAt ℂ (unitBallMobius a) z :=
    (contDiffAt_unitBallMobius_closedBall ha hz (n := 1)).differentiableAt one_ne_zero
  have hdetR : (fderiv ℝ (unitBallMobius a) z).det =
      ‖(fderiv ℂ (unitBallMobius a) z).det‖ ^ 2 := by
    rw [(hdC.hasFDerivAt.restrictScalars ℝ).fderiv]
    change LinearMap.det (((fderiv ℂ (unitBallMobius a) z).toLinearMap).restrictScalars ℝ) = _
    rw [LinearMap.det_restrictScalars_eq_normSq, Complex.normSq_eq_norm_sq]
  rw [hdetR, abs_of_nonneg (sq_nonneg _), norm_det_fderiv_complex_unitBallMobius_sq ha hz]

end MobiusJacobian

/-! ### Part 4: Canonical Poisson–Szegő kernel -/

section PoissonSzegoKernel

/-- The canonical Poisson–Szegő (invariant Poisson) kernel on `EuclideanSpace ℂ (Fin n)`:
`P(z, w) = ((1 - ‖z‖²) / ‖1 - ⟪w, z⟫_ℂ‖²) ^ n`. -/
noncomputable def poissonSzegoKernel {n : ℕ} (z w : EuclideanSpace ℂ (Fin n)) : ℝ :=
  ((1 - ‖z‖ ^ 2) / ‖1 - inner ℂ w z‖ ^ 2) ^ n

/-- Unfolding equation for `PaperLib.Complex.poissonSzegoKernel`. -/
theorem poissonSzegoKernel_def {n : ℕ} (z w : EuclideanSpace ℂ (Fin n)) :
    poissonSzegoKernel z w = ((1 - ‖z‖ ^ 2) / ‖1 - inner ℂ w z‖ ^ 2) ^ n := by rfl

@[simp] theorem poissonSzegoKernel_zero_left {n : ℕ} (w : EuclideanSpace ℂ (Fin n)) :
    poissonSzegoKernel 0 w = 1 := by simp [poissonSzegoKernel_def]

/-- Positivity of `poissonSzegoKernel z w` for `z ∈ ball 0 1` and `w ∈ closedBall 0 1`. -/
theorem poissonSzegoKernel_pos {n : ℕ} {z w : EuclideanSpace ℂ (Fin n)}
    (hz : z ∈ Metric.ball 0 1) (hw : w ∈ Metric.closedBall 0 1) :
    0 < poissonSzegoKernel z w := by
  have hz1 : 0 < 1 - ‖z‖ ^ 2 := by rw [mem_ball_zero_iff] at hz; nlinarith [norm_nonneg z]
  have hden : 0 < ‖1 - inner ℂ w z‖ ^ 2 :=
    sq_pos_of_pos (norm_pos_iff.mpr (one_sub_inner_ne_zero_of_mem_closedBall_ball hz hw))
  rw [poissonSzegoKernel_def]; positivity

/-- Nonnegativity of `poissonSzegoKernel z w` for `z ∈ closedBall 0 1`. -/
theorem poissonSzegoKernel_nonneg {n : ℕ} {z w : EuclideanSpace ℂ (Fin n)}
    (hz : z ∈ Metric.closedBall 0 1) : 0 ≤ poissonSzegoKernel z w := by
  have hz1 : 0 ≤ 1 - ‖z‖ ^ 2 := by rw [mem_closedBall_zero_iff] at hz; nlinarith [norm_nonneg z]
  rw [poissonSzegoKernel_def]; positivity

/-- Hermitian symmetry in the denominator: `‖1 - ⟪w, z⟫_ℂ‖ = ‖1 - ⟪z, w⟫_ℂ‖`. -/
theorem poissonSzegoKernel_symm_inner {n : ℕ} (z w : EuclideanSpace ℂ (Fin n)) :
    poissonSzegoKernel z w = ((1 - ‖z‖ ^ 2) / ‖1 - inner ℂ z w‖ ^ 2) ^ n := by
  rw [poissonSzegoKernel_def, show 1 - inner ℂ w z = conj (1 - inner ℂ z w) by
    rw [map_sub, map_one, inner_conj_symm], norm_conj]

/-- Unitary invariance of `poissonSzegoKernel`. -/
theorem poissonSzegoKernel_unitary {n : ℕ}
    (U : EuclideanSpace ℂ (Fin n) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin n))
    (z w : EuclideanSpace ℂ (Fin n)) :
    poissonSzegoKernel (U z) (U w) = poissonSzegoKernel z w := by
  simp [poissonSzegoKernel_def, U.norm_map, U.inner_map_map]

/-- Möbius transformation law `P(φ_a(z), φ_a(w)) * P(a, w) = P(z, w)` on `closedBall 0 1`. -/
theorem poissonSzegoKernel_unitBallMobius {n : ℕ}
    {a z w : EuclideanSpace ℂ (Fin n)}
    (ha : a ∈ Metric.ball 0 1) (hz : z ∈ Metric.closedBall 0 1)
    (hw : w ∈ Metric.closedBall 0 1) :
    poissonSzegoKernel (unitBallMobius a z) (unitBallMobius a w) *
      poissonSzegoKernel a w = poissonSzegoKernel z w := by
  have ha1 : 1 - ‖a‖ ^ 2 ≠ 0 := by rw [mem_ball_zero_iff] at ha; nlinarith [norm_nonneg a]
  have hdz : ‖1 - inner ℂ a z‖ ≠ 0 :=
    norm_ne_zero_iff.mpr (one_sub_inner_ne_zero_of_mem_ball_closedBall ha hz)
  have hdw : ‖1 - inner ℂ w a‖ ≠ 0 :=
    norm_ne_zero_iff.mpr (one_sub_inner_ne_zero_of_mem_closedBall_ball ha hw)
  have hinner_norm :
      ‖1 - inner ℂ (unitBallMobius a w) (unitBallMobius a z)‖ ^ 2 =
        (1 - ‖a‖ ^ 2) ^ 2 * ‖1 - inner ℂ w z‖ ^ 2 /
          (‖1 - inner ℂ a z‖ ^ 2 * ‖1 - inner ℂ w a‖ ^ 2) := by
    rw [one_sub_inner_unitBallMobius ha hz hw, norm_div, norm_mul, norm_mul, norm_real,
      Real.norm_of_nonneg (by rw [mem_ball_zero_iff] at ha; nlinarith [norm_nonneg a]),
      div_pow, mul_pow, mul_pow]
  rw [poissonSzegoKernel_def, poissonSzegoKernel_def, poissonSzegoKernel_def, ← mul_pow,
    one_sub_norm_unitBallMobius_sq_closedBall ha hz, hinner_norm]
  congr 1; field_simp [ha1, hdz, hdw]

/-- Smoothness of `z ↦ poissonSzegoKernel z w` at `z ∈ ball 0 1` for `w ∈ closedBall 0 1`. -/
theorem contDiffAt_poissonSzegoKernel_left {n : ℕ}
    {z w : EuclideanSpace ℂ (Fin n)} (hz : z ∈ Metric.ball 0 1)
    (hw : w ∈ Metric.closedBall 0 1) {m : WithTop ℕ∞} :
    ContDiffAt ℝ m (fun x ↦ poissonSzegoKernel x w) z := by
  let _ : InnerProductSpace ℝ (EuclideanSpace ℂ (Fin n)) := InnerProductSpace.complexToReal
  have hnum : ContDiffAt ℝ m (fun x : EuclideanSpace ℂ (Fin n) ↦ 1 - ‖x‖ ^ 2) z :=
    contDiffAt_const.sub (contDiff_norm_sq ℂ).contDiffAt
  have hden : ContDiffAt ℝ m (fun x : EuclideanSpace ℂ (Fin n) ↦ ‖1 - inner ℂ w x‖ ^ 2) z :=
    (contDiffAt_const.sub ((innerSL ℂ w).contDiff.restrict_scalars ℝ).contDiffAt).norm_sq ℂ
  exact (hnum.div hden
    (pow_ne_zero 2 (norm_ne_zero_iff.mpr (one_sub_inner_ne_zero_of_mem_closedBall_ball hz hw)))
    ).pow n

end PoissonSzegoKernel

/-! ### Part 5: Boundary surface-measure transformation theorem -/

section BoundaryMeasureTransformation

private lemma intervalIntegrable_radialWeight {α : ℝ} (hα : 0 < α) {a b : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    IntervalIntegrable (fun r : ℝ ↦ 2 * α * r * (1 - r ^ 2) ^ (α - 1)) volume a b := by
  have hint01 : IntervalIntegrable (fun r : ℝ ↦ 2 * α * r * (1 - r ^ 2) ^ (α - 1)) volume 0 1 := by
    have hrpow : IntervalIntegrable (fun r : ℝ ↦ (1 - r) ^ (α - 1)) volume 0 1 := by
      have h1 : IntervalIntegrable (fun u : ℝ ↦ u ^ (α - 1)) volume (1 - 1) (1 - 0) := by
        simpa using intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := 1) (r := α - 1)
          (by linarith)
      simpa using (h1.comp_sub_left 1).symm
    refine (hrpow.const_mul (2 * α * max 1 (2 ^ (α - 1)))).mono_fun'
      (((measurable_const.mul measurable_id).mul
        ((measurable_const.sub (measurable_id.pow_const 2)).pow_const
          (α - 1))).aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem measurableSet_uIoc] with r hr
    rw [uIoc_of_le zero_le_one] at hr
    have h1r : 0 ≤ 1 - r := sub_nonneg.mpr hr.2
    have h1r2 : 0 ≤ 1 - r ^ 2 := by nlinarith [hr.1, hr.2]
    rw [Real.norm_of_nonneg (mul_nonneg (by nlinarith [hr.1]) (Real.rpow_nonneg h1r2 _)),
      show (1 - r ^ 2) ^ (α - 1) = (1 - r) ^ (α - 1) * (1 + r) ^ (α - 1) by
        rw [← Real.mul_rpow h1r (by linarith [hr.1])]; congr 1; ring]
    have h1pr_le : (1 + r) ^ (α - 1) ≤ max 1 (2 ^ (α - 1)) := by
      by_cases hα1 : 0 ≤ α - 1
      · exact (Real.rpow_le_rpow (by linarith [hr.1]) (by linarith [hr.2]) hα1).trans
          (le_max_right _ _)
      · push Not at hα1
        have hle : (1 + r) ^ (α - 1) ≤ (1 : ℝ) ^ (α - 1) :=
          Real.rpow_le_rpow_of_nonpos zero_lt_one (by linarith [hr.1]) hα1.le
        rw [Real.one_rpow] at hle; exact hle.trans (le_max_left _ _)
    calc 2 * α * r * ((1 - r) ^ (α - 1) * (1 + r) ^ (α - 1))
      _ ≤ 2 * α * ((1 - r) ^ (α - 1) * max 1 (2 ^ (α - 1))) :=
          mul_le_mul (by nlinarith [hr.2])
            (mul_le_mul_of_nonneg_left h1pr_le (Real.rpow_nonneg h1r _))
            (mul_nonneg (Real.rpow_nonneg h1r _) (Real.rpow_nonneg (by linarith [hr.1]) _))
            (by positivity)
      _ = 2 * α * max 1 (2 ^ (α - 1)) * (1 - r) ^ (α - 1) := by ring
  exact hint01.mono_set (uIcc_subset_uIcc (by simp [ha, hab.trans hb]) (by simp [ha.trans hab, hb]))

private lemma integral_Ioo_radialWeight {α : ℝ} (hα : 0 < α) {a b : ℝ}
    (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1) :
    ∫ r in Ioo a b, 2 * α * r * (1 - r ^ 2) ^ (α - 1) = (1 - a ^ 2) ^ α - (1 - b ^ 2) ^ α := by
  rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hab.le]
  let F : ℝ → ℝ := fun r ↦ -((1 - r ^ 2) ^ α)
  have hderiv : ∀ r ∈ Ioo a b, HasDerivAt F (2 * α * r * (1 - r ^ 2) ^ (α - 1)) r := fun r hr ↦ by
    have hpos : 0 < 1 - r ^ 2 := by nlinarith [ha, hb, hr.1, hr.2]
    have h1 : HasDerivAt (fun x : ℝ ↦ 1 - x ^ 2) (-(2 * r)) r := by
      simpa using (hasDerivAt_pow 2 r).const_sub 1
    have h3 := (h1.rpow_const (p := α) (Or.inl hpos.ne')).neg
    rwa [show -(-(2 * r) * α * (1 - r ^ 2) ^ (α - 1)) =
      2 * α * r * (1 - r ^ 2) ^ (α - 1) by ring] at h3
  have hcont : ContinuousOn F (Icc 0 1) :=
    ((continuousOn_const.sub (continuousOn_id.pow 2)).rpow_const fun _ _ ↦ Or.inr hα.le).neg
  have hsub : Ioo a b ⊆ Icc 0 1 := fun x hx ↦ ⟨ha.trans hx.1.le, hx.2.le.trans hb⟩
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto hab hderiv
    (intervalIntegrable_radialWeight hα ha hab.le hb)
    (((hcont a ⟨ha, hab.le.trans hb⟩).tendsto.mono_left (nhdsWithin_mono a hsub)).mono_left
      (nhdsWithin_le_iff.mpr (Ioo_mem_nhdsGT hab)))
    (((hcont b ⟨ha.trans hab.le, hb⟩).tendsto.mono_left (nhdsWithin_mono b hsub)).mono_left
      (nhdsWithin_le_iff.mpr (Ioo_mem_nhdsLT hab)))]; dsimp only [F]; ring

private lemma integrableOn_mul_of_bound {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {s : Set X} (hs : MeasurableSet s) {w g : X → ℝ} (hw : IntegrableOn w s μ)
    (hw_nn : ∀ x ∈ s, 0 ≤ w x) (hg_meas : AEStronglyMeasurable g (μ.restrict s))
    {C : ℝ} (hg_le : ∀ x ∈ s, ‖g x‖ ≤ C) :
    IntegrableOn (fun x ↦ w x * g x) s μ := by
  refine (hw.const_mul C).mono' (hw.aestronglyMeasurable.mul hg_meas) ?_
  filter_upwards [ae_restrict_mem hs] with x hx
  rw [norm_mul, Real.norm_of_nonneg (hw_nn x hx), mul_comm C]
  exact mul_le_mul_of_nonneg_left (hg_le x hx) (hw_nn x hx)

private lemma tendsto_rpow_sub_one_abs {c : ℝ} (hc : 0 < c) :
    Tendsto (fun α : ℝ ↦ |c ^ α - 1|) (𝓝[>] 0) (𝓝 0) := by
  have hc0 : Tendsto (fun α : ℝ ↦ c ^ α) (𝓝[>] 0) (𝓝 1) := by
    simpa [Real.rpow_zero] using
      (Real.continuousAt_const_rpow (b := (0 : ℝ)) hc.ne').tendsto.mono_left nhdsWithin_le_nhds
  simpa using (hc0.sub (tendsto_const_nhds (x := (1 : ℝ)))).abs

private lemma tendsto_integral_Ioo_radialWeight_mul {φ : ℝ → ℝ} (hφ : ContinuousOn φ (Icc 0 1)) :
    Tendsto (fun α : ℝ ↦ ∫ r in Ioo (0 : ℝ) 1, (2 * α * r * (1 - r ^ 2) ^ (α - 1)) * φ r)
      (𝓝[>] 0) (𝓝 (φ 1)) := by
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hφ
  have hM_nn : 0 ≤ M := (norm_nonneg (φ 1)).trans (hM 1 ⟨zero_le_one, le_rfl⟩)
  rw [Metric.tendsto_nhds]; intro ε hε
  obtain ⟨η, hη_pos, hη⟩ := Metric.continuousWithinAt_iff.mp (hφ 1 ⟨zero_le_one, le_rfl⟩)
    (ε / 2) (half_pos hε)
  let δ : ℝ := max (1 / 2) (1 - η / 2)
  have hδ0 : 0 < δ := lt_max_of_lt_left (by norm_num)
  have hδ1 : δ < 1 := max_lt (by norm_num) (by linarith)
  have hφ_close : ∀ r ∈ Icc δ 1, |φ r - φ 1| ≤ ε / 2 := fun r hr ↦ by
    have hdist : dist r 1 < η := by
      rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hr.2)]
      linarith [le_max_right (1 / 2 : ℝ) (1 - η / 2), hr.1]
    exact Real.dist_eq (φ r) (φ 1) ▸ (hη ⟨hδ0.le.trans hr.1, hr.2⟩ hdist).le
  have hbase_pos : 0 < 1 - δ ^ 2 := by nlinarith
  have hev : ∀ᶠ α in 𝓝[>] (0 : ℝ), (2 * M + 1) * |(1 - δ ^ 2) ^ α - 1| < ε / 2 := by
    have hlim : Tendsto (fun α : ℝ ↦ (2 * M + 1) * |(1 - δ ^ 2) ^ α - 1|) (𝓝[>] 0) (𝓝 0) := by
      simpa using (tendsto_rpow_sub_one_abs hbase_pos).const_mul (2 * M + 1)
    exact (Metric.tendsto_nhds.mp hlim (ε / 2) (half_pos hε)).mono fun α hα ↦ by
      rw [Real.dist_eq, sub_zero] at hα; exact (le_abs_self _).trans_lt hα
  filter_upwards [self_mem_nhdsWithin, hev] with α hα hα_small
  have hα_pos : 0 < α := hα
  let w : ℝ → ℝ := fun r ↦ 2 * α * r * (1 - r ^ 2) ^ (α - 1)
  have hw_nn : ∀ r ∈ Ioo (0 : ℝ) 1, 0 ≤ w r := fun r hr ↦
    mul_nonneg (by nlinarith [hr.1]) (Real.rpow_nonneg (by nlinarith [hr.1, hr.2]) _)
  have hw_int : ∀ a b, 0 ≤ a → a ≤ b → b ≤ 1 → IntegrableOn w (Ioo a b) volume :=
    fun a b ha hab hb ↦
      (intervalIntegrable_radialWeight hα_pos ha hab hb).1.mono_set Ioo_subset_Ioc_self
  have hφ_sub_le : ∀ r ∈ Icc (0 : ℝ) 1, ‖φ r - φ 1‖ ≤ 2 * M := fun r hr ↦
    (norm_sub_le _ _).trans (by linarith [hM r hr, hM 1 ⟨zero_le_one, le_rfl⟩])
  have hwφ_int : ∀ a b, 0 ≤ a → a ≤ b → b ≤ 1 →
      IntegrableOn (fun r ↦ w r * (φ r - φ 1)) (Ioo a b) volume := fun a b ha hab hb ↦
    integrableOn_mul_of_bound measurableSet_Ioo (hw_int a b ha hab hb)
      (fun r hr ↦ hw_nn r ⟨ha.trans_lt hr.1, hr.2.trans_le hb⟩)
      (((hφ.mono (Ioo_subset_Icc_self.trans (Icc_subset_Icc ha hb))).aestronglyMeasurable
        measurableSet_Ioo).sub aestronglyMeasurable_const)
      fun r hr ↦ hφ_sub_le r ⟨ha.trans hr.1.le, hr.2.le.trans hb⟩
  have hw_tot : ∫ r in Ioo (0 : ℝ) 1, w r = 1 := by
    simpa [w, Real.one_rpow, Real.zero_rpow hα_pos.ne'] using
      integral_Ioo_radialWeight hα_pos le_rfl zero_lt_one le_rfl
  have hsub : (∫ r in Ioo (0 : ℝ) 1, w r * φ r) - φ 1 =
      ∫ r in Ioo (0 : ℝ) 1, w r * (φ r - φ 1) := by
    have hint1 := integrableOn_mul_of_bound measurableSet_Ioo (hw_int 0 1 le_rfl zero_le_one le_rfl)
      hw_nn ((hφ.mono Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo)
      fun r hr ↦ hM r (Ioo_subset_Icc_self hr)
    rw [show ∫ r in Ioo (0 : ℝ) 1, w r * (φ r - φ 1) =
        (∫ r in Ioo (0 : ℝ) 1, w r * φ r) - ∫ r in Ioo (0 : ℝ) 1, w r * φ 1 by
      rw [← integral_sub hint1 ((hw_int 0 1 le_rfl zero_le_one le_rfl).mul_const (φ 1))]
      congr 1; ext r; ring, integral_mul_const, hw_tot, one_mul]
  have hsplit : ∫ r in Ioo (0 : ℝ) 1, w r * (φ r - φ 1) =
      (∫ r in Ioo (0 : ℝ) δ, w r * (φ r - φ 1)) + ∫ r in Ioo δ 1, w r * (φ r - φ 1) := by
    have h1 : Ioo (0 : ℝ) 1 =ᵐ[volume] Ioo 0 δ ∪ Ioo δ 1 := by
      rw [show Ioo (0 : ℝ) δ ∪ Ioo δ 1 = Ioo 0 1 \ {δ} by
        ext x; simp only [mem_union, mem_Ioo, Set.mem_sdiff, mem_singleton_iff]
        exact ⟨fun h ↦ h.elim (fun ⟨h1, h2⟩ ↦ ⟨⟨h1, h2.trans hδ1⟩, h2.ne⟩)
            (fun ⟨h1, h2⟩ ↦ ⟨⟨hδ0.trans h1, h2⟩, h1.ne'⟩),
          fun ⟨⟨h1, h2⟩, hne⟩ ↦ (lt_or_gt_of_ne hne).imp (⟨h1, ·⟩) (⟨·, h2⟩)⟩]
      exact (MeasureTheory.sdiff_ae_eq_self.mpr
        (measure_mono_null inter_subset_right (measure_singleton δ))).symm
    rw [setIntegral_congr_set h1, setIntegral_union (disjoint_left.mpr fun _ h1 h2 ↦
        (h1.2.trans h2.1).false) measurableSet_Ioo
      (hwφ_int 0 δ le_rfl hδ0.le hδ1.le) (hwφ_int δ 1 hδ0.le hδ1.le le_rfl)]
  have hpow_le : (1 - δ ^ 2) ^ α ≤ 1 := Real.rpow_le_one hbase_pos.le (by nlinarith) hα_pos.le
  have hleft : |∫ r in Ioo (0 : ℝ) δ, w r * (φ r - φ 1)| < ε / 2 := by
    have hw_left : ∫ r in Ioo (0 : ℝ) δ, w r = 1 - (1 - δ ^ 2) ^ α := by
      simpa [w, Real.one_rpow] using integral_Ioo_radialWeight hα_pos le_rfl hδ0 hδ1.le
    refine ((Real.norm_eq_abs _ ▸ norm_integral_le_integral_norm _).trans
      ((setIntegral_mono_on (hwφ_int 0 δ le_rfl hδ0.le hδ1.le).norm
        ((hw_int 0 δ le_rfl hδ0.le hδ1.le).const_mul (2 * M + 1)) measurableSet_Ioo fun r hr ↦ ?_
        ).trans (by rw [integral_const_mul, hw_left]))).trans_lt ?_
    · have hwn := hw_nn r ⟨hr.1, hr.2.trans hδ1⟩
      rw [norm_mul, Real.norm_of_nonneg hwn, mul_comm (2 * M + 1)]
      exact mul_le_mul_of_nonneg_left
        ((hφ_sub_le r ⟨hr.1.le, (hr.2.trans hδ1).le⟩).trans (by linarith)) hwn
    · rwa [abs_of_nonpos (sub_nonpos.mpr hpow_le), neg_sub] at hα_small
  have hright : |∫ r in Ioo δ 1, w r * (φ r - φ 1)| ≤ ε / 2 := by
    have hw_right : ∫ r in Ioo δ 1, w r = (1 - δ ^ 2) ^ α := by
      simpa [w, Real.zero_rpow hα_pos.ne'] using integral_Ioo_radialWeight hα_pos hδ0.le hδ1 le_rfl
    refine (Real.norm_eq_abs _ ▸ norm_integral_le_integral_norm _).trans
      ((setIntegral_mono_on (hwφ_int δ 1 hδ0.le hδ1.le le_rfl).norm
        ((hw_int δ 1 hδ0.le hδ1.le le_rfl).const_mul (ε / 2)) measurableSet_Ioo fun r hr ↦ ?_
        ).trans (by rw [integral_const_mul, hw_right]; nlinarith))
    have hwn := hw_nn r ⟨hδ0.trans hr.1, hr.2⟩
    rw [norm_mul, Real.norm_of_nonneg hwn, Real.norm_eq_abs, mul_comm (ε / 2)]
    exact mul_le_mul_of_nonneg_left (hφ_close r ⟨hr.1.le, hr.2.le⟩) hwn
  rw [Real.dist_eq, hsub, hsplit]; exact (abs_add_le _ _).trans_lt (by linarith)

private lemma finrank_real_euclideanSpace_complex (n : ℕ) :
    Module.finrank ℝ (EuclideanSpace ℂ (Fin n)) = 2 * n := by
  rw [← Module.finrank_mul_finrank ℝ ℂ (EuclideanSpace ℂ (Fin n)), Complex.finrank_real_complex,
    finrank_euclideanSpace_fin]

private lemma nontrivial_euclideanSpace_complex {n : ℕ} [NeZero n] :
    Nontrivial (EuclideanSpace ℂ (Fin n)) :=
  Module.nontrivial_of_finrank_pos (by
    have := NeZero.pos n; rw [finrank_real_euclideanSpace_complex]; omega)

private lemma integrableOn_ball_one_sub_norm_sq_rpow {n : ℕ} [NeZero n] {α : ℝ} (hα : 0 < α) :
    IntegrableOn (fun x : EuclideanSpace ℂ (Fin n) ↦ (1 - ‖x‖ ^ 2) ^ (α - 1))
      (Metric.ball 0 1) volume := by
  have hn : 1 ≤ n := NeZero.pos n
  have := nontrivial_euclideanSpace_complex (n := n)
  rw [MeasureTheory.integrableOn_fun_norm_addHaar volume (f := fun r : ℝ ↦ (1 - r ^ 2) ^ (α - 1)),
    finrank_real_euclideanSpace_complex]
  have hw :=
    (intervalIntegrable_radialWeight hα le_rfl zero_le_one le_rfl).1.mono_set Ioo_subset_Ioc_self
  refine (hw.const_mul (2 * α)⁻¹).mono'
    (((measurable_id.pow_const _).smul
      ((measurable_const.sub (measurable_id.pow_const 2)).pow_const
        (α - 1))).aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
  have h1r2 : 0 ≤ 1 - r ^ 2 := by nlinarith [hr.1, hr.2]
  have hrpow : r ^ (2 * n - 1) ≤ r := by
    simpa using pow_le_pow_of_le_one hr.1.le hr.2.le (by omega : 1 ≤ 2 * n - 1)
  rw [smul_eq_mul,
    Real.norm_of_nonneg (mul_nonneg (pow_nonneg hr.1.le _) (Real.rpow_nonneg h1r2 _))]
  exact (mul_le_mul_of_nonneg_right hrpow (Real.rpow_nonneg h1r2 _)).trans_eq
    (by field_simp [hα.ne'])

private lemma tendsto_ball_radial_limit {n : ℕ} [NeZero n]
    {H : EuclideanSpace ℂ (Fin n) → ℝ} (hH : ContinuousOn H (Metric.closedBall 0 1)) :
    Tendsto (fun α : ℝ ↦ 2 * α *
        ∫ x in Metric.ball (0 : EuclideanSpace ℂ (Fin n)) 1, (1 - ‖x‖ ^ 2) ^ (α - 1) * H x)
      (𝓝[>] 0) (𝓝 (∫ u : Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1,
        H u ∂(volume : Measure (EuclideanSpace ℂ (Fin n))).toSphere)) := by
  have hn : 1 ≤ n := NeZero.pos n
  have := nontrivial_euclideanSpace_complex (n := n)
  let ψ : ℝ → ℝ := fun r ↦ ∫ u : Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1,
    H (r • (u : EuclideanSpace ℂ (Fin n))) ∂(volume : Measure (EuclideanSpace ℂ (Fin n))).toSphere
  let φ : ℝ → ℝ := fun r ↦ r ^ (2 * n - 2) * ψ r
  obtain ⟨M, hM⟩ :=
    (isCompact_closedBall (0 : EuclideanSpace ℂ (Fin n)) 1).exists_bound_of_continuousOn hH
  have hφ_cont : ContinuousOn φ (Icc 0 1) :=
    (continuousOn_id.pow (2 * n - 2)).mul hH.integral_toSphere_smul
  have hlim := tendsto_integral_Ioo_radialWeight_mul hφ_cont
  rw [show φ 1 = ∫ u : Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1,
      H u ∂(volume : Measure (EuclideanSpace ℂ (Fin n))).toSphere by simp [φ, ψ]] at hlim
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with α hα
  have hα_pos : 0 < α := hα
  have hint := integrableOn_mul_of_bound measurableSet_ball
    (integrableOn_ball_one_sub_norm_sq_rpow (n := n) hα_pos)
    (fun x hx ↦ Real.rpow_nonneg (by rw [mem_ball_zero_iff] at hx; nlinarith [norm_nonneg x]) _)
    ((hH.mono ball_subset_closedBall).aestronglyMeasurable measurableSet_ball)
    fun x hx ↦ hM x (ball_subset_closedBall hx)
  rw [TauCeti.setIntegral_ball_zero_eq_integral_Ioo hint, finrank_real_euclideanSpace_complex,
    ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioo fun r hr ↦ ?_
  have hnorm_smul : ∀ u : Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1,
      ‖r • (u : EuclideanSpace ℂ (Fin n))‖ = r := fun u ↦ by
    rw [norm_smul, norm_eq_of_mem_sphere u, mul_one, Real.norm_of_nonneg hr.1.le]
  have hinner : ∫ u : Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1,
      (1 - ‖r • (u : EuclideanSpace ℂ (Fin n))‖ ^ 2) ^ (α - 1) * H (r • (u : _))
      ∂(volume : Measure (EuclideanSpace ℂ (Fin n))).toSphere =
      (1 - r ^ 2) ^ (α - 1) * ψ r := by simp_rw [hnorm_smul, integral_const_mul]; rfl
  rw [smul_eq_mul, hinner, show r ^ (2 * n - 1) = r * r ^ (2 * n - 2) by
    rw [← pow_succ', show 2 * n - 2 + 1 = 2 * n - 1 by omega]]; dsimp only [φ]; ring

private lemma radial_extension_of_sphere {n : ℕ}
    (f : Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1 → ℝ) (hf : Continuous f) :
    ∃ G : EuclideanSpace ℂ (Fin n) → ℝ,
      Continuous G ∧ ∀ u : Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1, G u = f u := by
  classical
  let E := EuclideanSpace ℂ (Fin n)
  have hunit : ∀ {y : E}, y ≠ 0 → ‖y‖⁻¹ • y ∈ Metric.sphere (0 : E) 1 := fun {y} hy ↦ by
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, Real.norm_of_nonneg (norm_nonneg y),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hy)]
  let G : E → ℝ := fun x ↦ if hx : x = 0 then 0 else ‖x‖ * f ⟨‖x‖⁻¹ • x, hunit hx⟩
  refine ⟨G, continuous_iff_continuousAt.mpr fun x ↦ ?_, fun u ↦ by
    simp [G, ne_zero_of_mem_sphere one_ne_zero u, norm_eq_of_mem_sphere u]⟩
  by_cases hx : x = 0
  · subst hx
    rcases isEmpty_or_nonempty (Metric.sphere (0 : E) 1) with hE | hNE
    · rw [show G = 0 from funext fun y ↦ by
        by_cases hy : y = 0; · simp [G, hy]
        · exact False.elim (hE.false ⟨‖y‖⁻¹ • y, hunit hy⟩)]
      exact continuousAt_const
    · obtain ⟨M, hM⟩ := isCompact_univ.exists_bound_of_continuousOn hf.continuousOn
      have hM_nn : 0 ≤ M := (norm_nonneg (f hNE.some)).trans (hM _ (mem_univ _))
      rw [Metric.continuousAt_iff]; intro ε hε
      refine ⟨ε / (M + 1), div_pos hε (by positivity), fun y hy ↦ ?_⟩
      rw [dist_zero_right] at hy; rw [Real.dist_eq]
      by_cases hy0 : y = 0
      · simp [G, hy0, hε]
      · let uy : Metric.sphere (0 : E) 1 := ⟨‖y‖⁻¹ • y, hunit hy0⟩
        have hGy : G y = ‖y‖ * f uy := by simp only [G, hy0, ↓reduceDIte, uy]
        have hG0 : G 0 = 0 := by simp only [G, ↓reduceDIte]
        rw [hGy, hG0, sub_zero, abs_mul, abs_norm]
        have hfy : |f uy| ≤ M := by simpa [Real.norm_eq_abs] using hM uy (mem_univ uy)
        exact (by nlinarith [norm_nonneg y] : ‖y‖ * |f uy| ≤ ‖y‖ * (M + 1)).trans_lt
          ((mul_lt_mul_of_pos_right hy (by positivity)).trans_eq
            (div_mul_cancel₀ ε (by positivity)))
  · let dir : E → Metric.sphere (0 : E) 1 := fun y ↦
      if hy : y = 0 then ⟨‖x‖⁻¹ • x, hunit hx⟩ else ⟨‖y‖⁻¹ • y, hunit hy⟩
    have hdir : ContinuousAt dir x := by
      rw [Topology.IsInducing.subtypeVal.continuousAt_iff]
      refine ((continuous_norm.continuousAt.inv₀ (norm_ne_zero_iff.mpr hx)).smul
        continuousAt_id).congr ?_
      filter_upwards [isOpen_compl_singleton.mem_nhds hx] with y hy
      have hy0 : y ≠ 0 := hy
      change ‖y‖⁻¹ • y = (dir y : E); simp only [dir, hy0, ↓reduceDIte]
    refine (continuous_norm.continuousAt.mul (hf.continuousAt.comp hdir)).congr ?_
    filter_upwards [isOpen_compl_singleton.mem_nhds hx] with y hy
    have hy0 : y ≠ 0 := hy
    change ‖y‖ * f (dir y) = G y; simp only [dir, G, hy0, ↓reduceDIte]

private lemma integral_toSphere_eq_integral_comp_unitBallMobiusSphere {n : ℕ} [NeZero n]
    {a : EuclideanSpace ℂ (Fin n)} (ha : a ∈ Metric.ball 0 1)
    (f : Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1 → ℝ) (hf : Continuous f) :
    ∫ w : Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1,
      f w ∂(volume : Measure (EuclideanSpace ℂ (Fin n))).toSphere =
      ∫ η : Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1,
        poissonSzegoKernel a η * f (unitBallMobiusSphere ha η)
        ∂(volume : Measure (EuclideanSpace ℂ (Fin n))).toSphere := by
  let E := EuclideanSpace ℂ (Fin n)
  let σ := (volume : Measure E).toSphere
  obtain ⟨G, hG_cont, hG_sphere⟩ := radial_extension_of_sphere f hf
  let Q : E → ℝ := fun z ↦ (1 - ‖a‖ ^ 2) / ‖1 - inner ℂ a z‖ ^ 2
  have hQ_pos : ∀ z ∈ Metric.closedBall (0 : E) 1, 0 < Q z := fun z hz ↦ by
    have ha1 : 0 < 1 - ‖a‖ ^ 2 := by rw [mem_ball_zero_iff] at ha; nlinarith [norm_nonneg a]
    have hden : 0 < ‖1 - inner ℂ a z‖ ^ 2 :=
      sq_pos_of_pos (norm_pos_iff.mpr (one_sub_inner_ne_zero_of_mem_ball_closedBall ha hz))
    dsimp only [Q]; positivity
  have hQ_cont : ContinuousOn Q (Metric.closedBall 0 1) :=
    continuousOn_const.div
      ((continuous_const.sub (innerSL ℂ a).continuous).norm.pow 2).continuousOn
      fun z hz ↦ pow_ne_zero 2
        (norm_ne_zero_iff.mpr (one_sub_inner_ne_zero_of_mem_ball_closedBall ha hz))
  have hQ_pow : ∀ z : E, Q z ^ n = poissonSzegoKernel a z := fun z ↦
    (poissonSzegoKernel_symm_inner a z).symm
  let H : E → ℝ := fun z ↦ poissonSzegoKernel a z * G (unitBallMobius a z)
  have hH_cont : ContinuousOn H (Metric.closedBall 0 1) :=
    (ContinuousOn.congr (fun z hz ↦ (hQ_cont z hz).pow n) fun z _ ↦ (hQ_pow z).symm).mul
      (hG_cont.comp_continuousOn (continuousOn_unitBallMobius_closedBall ha))
  have hLHS_lim : Tendsto (fun α : ℝ ↦ 2 * α *
      ∫ w in Metric.ball (0 : E) 1, (1 - ‖w‖ ^ 2) ^ (α - 1) * G w)
      (𝓝[>] 0) (𝓝 (∫ w : Metric.sphere (0 : E) 1, f w ∂σ)) := by
    simpa only [hG_sphere] using tendsto_ball_radial_limit hG_cont.continuousOn
  have hH_lim : Tendsto (fun α : ℝ ↦ 2 * α *
      ∫ z in Metric.ball (0 : E) 1, (1 - ‖z‖ ^ 2) ^ (α - 1) * H z)
      (𝓝[>] 0) (𝓝 (∫ η : Metric.sphere (0 : E) 1,
        poissonSzegoKernel a η * f (unitBallMobiusSphere ha η) ∂σ)) := by
    have hH_sph : ∀ η : Metric.sphere (0 : E) 1,
        H η = poissonSzegoKernel a η * f (unitBallMobiusSphere ha η) := fun η ↦ by
      dsimp only [H]; rw [← coe_unitBallMobiusSphere ha η, hG_sphere]
    simpa only [hH_sph] using tendsto_ball_radial_limit hH_cont
  have hcov : ∀ α : ℝ, 0 < α →
      ∫ w in Metric.ball (0 : E) 1, (1 - ‖w‖ ^ 2) ^ (α - 1) * G w =
        ∫ z in Metric.ball (0 : E) 1, (1 - ‖z‖ ^ 2) ^ (α - 1) * (Q z ^ α * H z) := fun α _ ↦ by
    have himg : unitBallMobius a '' Metric.ball (0 : E) 1 = Metric.ball (0 : E) 1 := by
      ext w; exact ⟨fun ⟨z, hz, hw⟩ ↦ hw ▸ mapsTo_unitBallMobius ha hz,
        fun hw ↦ ⟨unitBallMobius a w, mapsTo_unitBallMobius ha hw,
          unitBallMobius_unitBallMobius ha hw⟩⟩
    have hinj : InjOn (unitBallMobius a) (Metric.ball (0 : E) 1) := fun z₁ hz₁ z₂ hz₂ h ↦ by
      have := congrArg (unitBallMobius a) h
      rwa [unitBallMobius_unitBallMobius ha hz₁, unitBallMobius_unitBallMobius ha hz₂] at this
    have hfd : ∀ z ∈ Metric.ball (0 : E) 1,
        HasFDerivWithinAt (unitBallMobius a) (fderiv ℝ (unitBallMobius a) z)
          (Metric.ball (0 : E) 1) z := fun z hz ↦
      (((contDiffAt_unitBallMobius_closedBall ha (ball_subset_closedBall hz)
        (n := 1)).restrict_scalars ℝ).differentiableAt one_ne_zero).hasFDerivAt.hasFDerivWithinAt
    conv_lhs => rw [← himg]
    rw [MeasureTheory.integral_image_eq_integral_abs_det_fderiv_smul volume measurableSet_ball
      hfd hinj]
    refine setIntegral_congr_fun measurableSet_ball fun z hz ↦ ?_
    have hz_cl := ball_subset_closedBall hz
    have hQz : 0 < Q z := hQ_pos z hz_cl
    have h1z : 0 ≤ 1 - ‖z‖ ^ 2 := by rw [mem_ball_zero_iff] at hz; nlinarith [norm_nonneg z]
    rw [smul_eq_mul, abs_det_fderiv_real_unitBallMobius ha hz_cl,
      one_sub_norm_unitBallMobius_sq ha hz,
      show (1 - ‖a‖ ^ 2) * (1 - ‖z‖ ^ 2) / ‖1 - inner ℂ a z‖ ^ 2 = Q z * (1 - ‖z‖ ^ 2) by
        dsimp only [Q]; ring, Real.mul_rpow hQz.le h1z]
    change Q z ^ (n + 1) * (Q z ^ (α - 1) * (1 - ‖z‖ ^ 2) ^ (α - 1) * G (unitBallMobius a z)) =
      (1 - ‖z‖ ^ 2) ^ (α - 1) * (Q z ^ α * (poissonSzegoKernel a z * G (unitBallMobius a z)))
    rw [← hQ_pow z]
    have hpow_eq : Q z ^ (n + 1) * Q z ^ (α - 1) = Q z ^ α * Q z ^ n := by
      rw [← Real.rpow_natCast (Q z) (n + 1), ← Real.rpow_natCast (Q z) n,
        ← Real.rpow_add hQz, ← Real.rpow_add hQz]; congr 1; push_cast; ring
    rw [show Q z ^ (n + 1) * (Q z ^ (α - 1) * (1 - ‖z‖ ^ 2) ^ (α - 1) * G (unitBallMobius a z)) =
      (Q z ^ (n + 1) * Q z ^ (α - 1)) * (1 - ‖z‖ ^ 2) ^ (α - 1) * G (unitBallMobius a z) by ring,
      hpow_eq]; ring
  have hcomp_B : IsCompact (Metric.closedBall (0 : E) 1) := isCompact_closedBall 0 1
  have hB_ne : (Metric.closedBall (0 : E) 1).Nonempty := ⟨0, mem_closedBall_self zero_le_one⟩
  obtain ⟨z_min, hz_min, hmin⟩ := hcomp_B.exists_isMinOn hB_ne hQ_cont
  obtain ⟨z_max, hz_max, hmax⟩ := hcomp_B.exists_isMaxOn hB_ne hQ_cont
  obtain ⟨MH, hMH⟩ := hcomp_B.exists_bound_of_continuousOn hH_cont
  let mQ : ℝ := Q z_min; let MQ : ℝ := Q z_max
  have hmQ_pos : 0 < mQ := hQ_pos z_min hz_min
  have hMQ_pos : 0 < MQ := hQ_pos z_max hz_max
  let δQ : ℝ → ℝ := fun α ↦ max |mQ ^ α - 1| |MQ ^ α - 1|
  have hδQ_lim : Tendsto δQ (𝓝[>] 0) (𝓝 0) := by
    simpa [δQ] using (tendsto_rpow_sub_one_abs hmQ_pos).max (tendsto_rpow_sub_one_abs hMQ_pos)
  have h1_lim : Tendsto (fun α : ℝ ↦ 2 * α *
      ∫ z in Metric.ball (0 : E) 1, (1 - ‖z‖ ^ 2) ^ (α - 1))
      (𝓝[>] 0) (𝓝 (∫ _ : Metric.sphere (0 : E) 1, (1 : ℝ) ∂σ)) := by
    simpa only [mul_one] using
      tendsto_ball_radial_limit (n := n) (H := fun _ ↦ 1) continuousOn_const
  have hdiff_lim : Tendsto (fun α : ℝ ↦
      (2 * α * ∫ z in Metric.ball (0 : E) 1, (1 - ‖z‖ ^ 2) ^ (α - 1) * (Q z ^ α * H z)) -
        (2 * α * ∫ z in Metric.ball (0 : E) 1, (1 - ‖z‖ ^ 2) ^ (α - 1) * H z))
      (𝓝[>] 0) (𝓝 0) := by
    have hprod_lim : Tendsto (fun α : ℝ ↦ MH * δQ α *
        (2 * α * ∫ z in Metric.ball (0 : E) 1, (1 - ‖z‖ ^ 2) ^ (α - 1))) (𝓝[>] 0) (𝓝 0) := by
      simpa using ((hδQ_lim.const_mul MH).mul h1_lim)
    refine squeeze_zero_norm' ?_ hprod_lim
    filter_upwards [self_mem_nhdsWithin] with α hα
    have hα_pos : 0 < α := hα
    have hQ_unif : ∀ z ∈ Metric.closedBall (0 : E) 1, |Q z ^ α - 1| ≤ δQ α := fun z hz ↦ by
      have hlo : mQ ^ α ≤ Q z ^ α := Real.rpow_le_rpow hmQ_pos.le (hmin hz) hα_pos.le
      have hhi : Q z ^ α ≤ MQ ^ α := Real.rpow_le_rpow (hQ_pos z hz).le (hmax hz) hα_pos.le
      exact abs_le.mpr
        ⟨le_trans (neg_le_neg (le_max_left _ _)) (by linarith [neg_abs_le (mQ ^ α - 1)]),
          le_trans (by linarith [le_abs_self (MQ ^ α - 1)]) (le_max_right _ _)⟩
    have hint_base := integrableOn_ball_one_sub_norm_sq_rpow (n := n) hα_pos
    have hw_ball_nn : ∀ z ∈ Metric.ball (0 : E) 1, 0 ≤ (1 - ‖z‖ ^ 2) ^ (α - 1) := fun z hz ↦
      Real.rpow_nonneg (by rw [mem_ball_zero_iff] at hz; nlinarith [norm_nonneg z]) _
    have hint_H : IntegrableOn (fun z : E ↦ (1 - ‖z‖ ^ 2) ^ (α - 1) * H z)
        (Metric.ball 0 1) volume :=
      integrableOn_mul_of_bound measurableSet_ball hint_base hw_ball_nn
        ((hH_cont.mono ball_subset_closedBall).aestronglyMeasurable measurableSet_ball)
        fun z hz ↦ hMH z (ball_subset_closedBall hz)
    have hint_QH : IntegrableOn (fun z : E ↦ (1 - ‖z‖ ^ 2) ^ (α - 1) * (Q z ^ α * H z))
        (Metric.ball 0 1) volume :=
      integrableOn_mul_of_bound measurableSet_ball hint_base hw_ball_nn
        (g := fun z : E ↦ Q z ^ α * H z)
        ((((hQ_cont.mono ball_subset_closedBall).rpow_const fun _ _ ↦
          Or.inr hα_pos.le).aestronglyMeasurable measurableSet_ball).mul
          ((hH_cont.mono ball_subset_closedBall).aestronglyMeasurable measurableSet_ball))
        (C := MQ ^ α * MH) fun z hz ↦ by
          have hz_cl := ball_subset_closedBall hz
          rw [norm_mul, Real.norm_of_nonneg (Real.rpow_nonneg (hQ_pos z hz_cl).le _)]
          exact mul_le_mul (Real.rpow_le_rpow (hQ_pos z hz_cl).le (hmax hz_cl) hα_pos.le)
            (hMH z hz_cl) (norm_nonneg _) (Real.rpow_nonneg hMQ_pos.le _)
    rw [← mul_sub, ← integral_sub hint_QH hint_H, norm_mul,
      Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ 2 * α)]
    have hbound : ‖∫ z in Metric.ball (0 : E) 1,
        ((1 - ‖z‖ ^ 2) ^ (α - 1) * (Q z ^ α * H z) - (1 - ‖z‖ ^ 2) ^ (α - 1) * H z)‖ ≤
        (MH * δQ α) * ∫ z in Metric.ball (0 : E) 1, (1 - ‖z‖ ^ 2) ^ (α - 1) := by
      refine (norm_integral_le_integral_norm _).trans ((setIntegral_mono_on
        (hint_QH.sub hint_H).norm (hint_base.const_mul (MH * δQ α)) measurableSet_ball
        fun z hz ↦ ?_).trans (integral_const_mul _ _).le)
      have hz_cl := ball_subset_closedBall hz
      rw [Pi.sub_apply, show (1 - ‖z‖ ^ 2) ^ (α - 1) * (Q z ^ α * H z) -
          (1 - ‖z‖ ^ 2) ^ (α - 1) * H z =
          (1 - ‖z‖ ^ 2) ^ (α - 1) * ((Q z ^ α - 1) * H z) by ring,
        norm_mul, norm_mul, Real.norm_of_nonneg (hw_ball_nn z hz), Real.norm_eq_abs]
      exact (mul_le_mul_of_nonneg_left
        (mul_le_mul (hQ_unif z hz_cl) (hMH z hz_cl) (norm_nonneg _)
          (le_trans (abs_nonneg _) (le_max_left _ _))) (hw_ball_nn z hz)).trans_eq (by ring)
    exact (mul_le_mul_of_nonneg_left hbound (by positivity)).trans_eq (by ring)
  have hRHS_lim : Tendsto (fun α : ℝ ↦ 2 * α *
      ∫ z in Metric.ball (0 : E) 1, (1 - ‖z‖ ^ 2) ^ (α - 1) * (Q z ^ α * H z))
      (𝓝[>] 0) (𝓝 (∫ η : Metric.sphere (0 : E) 1,
        poissonSzegoKernel a η * f (unitBallMobiusSphere ha η) ∂σ)) := by
    have hadd := hdiff_lim.add hH_lim; rw [zero_add] at hadd
    exact hadd.congr fun α ↦ sub_add_cancel _ _
  have hLHS_eq : (fun α : ℝ ↦ 2 * α *
      ∫ w in Metric.ball (0 : E) 1, (1 - ‖w‖ ^ 2) ^ (α - 1) * G w) =ᶠ[𝓝[>] 0]
      (fun α : ℝ ↦ 2 * α *
        ∫ z in Metric.ball (0 : E) 1, (1 - ‖z‖ ^ 2) ^ (α - 1) * (Q z ^ α * H z)) := by
    filter_upwards [self_mem_nhdsWithin] with α hα; rw [hcov α hα]
  exact tendsto_nhds_unique hLHS_lim (hRHS_lim.congr' hLHS_eq.symm)

private lemma continuous_poissonSzegoKernel_sphere {n : ℕ}
    {a : EuclideanSpace ℂ (Fin n)} (ha : a ∈ Metric.ball 0 1) :
    Continuous (fun η : Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1 ↦
      poissonSzegoKernel a η) := by
  have h1 : Continuous (fun η : Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1 ↦
      ((1 - ‖a‖ ^ 2) / ‖1 - inner ℂ a (η : EuclideanSpace ℂ (Fin n))‖ ^ 2) ^ n) :=
    (continuous_const.div
      ((continuous_const.sub ((innerSL ℂ a).continuous.comp continuous_subtypeVal)).norm.pow 2)
      fun η ↦ pow_ne_zero 2 (norm_ne_zero_iff.mpr
        (one_sub_inner_ne_zero_of_mem_ball_closedBall ha
            (sphere_subset_closedBall η.property)))).pow n
  simpa only [← poissonSzegoKernel_symm_inner] using h1

private noncomputable def unitBallMobiusSphereMeasurableEquiv {n : ℕ}
    {a : EuclideanSpace ℂ (Fin n)} (ha : a ∈ Metric.ball 0 1) :
    Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1 ≃ᵐ
      Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1 where
  toFun := unitBallMobiusSphere ha
  invFun := unitBallMobiusSphere ha
  left_inv := unitBallMobiusSphere_involutive ha
  right_inv := unitBallMobiusSphere_involutive ha
  measurable_toFun := measurable_unitBallMobiusSphere ha
  measurable_invFun := measurable_unitBallMobiusSphere ha

private lemma coe_unitBallMobiusSphereMeasurableEquiv {n : ℕ}
    {a : EuclideanSpace ℂ (Fin n)} (ha : a ∈ Metric.ball 0 1)
    (η : Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1) :
    unitBallMobiusSphereMeasurableEquiv ha η = unitBallMobiusSphere ha η := rfl

/-- **Boundary Surface-Measure Transformation Theorem (unnormalized surface measure)**: for any
`a ∈ Metric.ball 0 1` in `EuclideanSpace ℂ (Fin n)` (`n ≥ 1`), the pushforward under
`unitBallMobiusSphere ha` of `volume.toSphere` weighted by `poissonSzegoKernel a` equals
`volume.toSphere`. -/
theorem map_withDensity_poissonSzegoKernel_toSphere_volume {n : ℕ} [NeZero n]
    {a : EuclideanSpace ℂ (Fin n)} (ha : a ∈ Metric.ball 0 1) :
    (((volume : Measure (EuclideanSpace ℂ (Fin n))).toSphere).withDensity
      (fun η ↦ ENNReal.ofReal (poissonSzegoKernel a η))).map (unitBallMobiusSphere ha) =
      (volume : Measure (EuclideanSpace ℂ (Fin n))).toSphere := by
  let E := EuclideanSpace ℂ (Fin n)
  let σ : Measure (Metric.sphere (0 : E) 1) := (volume : Measure E).toSphere
  let w : Metric.sphere (0 : E) 1 → ℝ≥0∞ := fun η ↦ ENNReal.ofReal (poissonSzegoKernel a η)
  have hw_meas : Measurable w := (continuous_poissonSzegoKernel_sphere ha).measurable.ennreal_ofReal
  have hw_lt : ∀ᵐ η ∂σ, w η < (⊤ : ℝ≥0∞) := ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn
    (continuous_poissonSzegoKernel_sphere ha).continuousOn
  have hfin_wd : IsFiniteMeasure (σ.withDensity w) := by
    constructor; rw [withDensity_apply _ MeasurableSet.univ]
    refine (setLIntegral_mono' MeasurableSet.univ fun η _ ↦ ENNReal.ofReal_le_ofReal
      ((le_abs_self _).trans (by simpa [Real.norm_eq_abs] using hC η (mem_univ _)))).trans_lt ?_
    simp [ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top σ univ)]
  have hfin_map : IsFiniteMeasure ((σ.withDensity w).map (unitBallMobiusSphere ha)) :=
    Measure.isFiniteMeasure_map (σ.withDensity w) (unitBallMobiusSphere ha)
  refine Measure.ext_of_integral_eq_on_compactlySupported fun f ↦ ?_
  have he : unitBallMobiusSphere ha = ⇑(unitBallMobiusSphereMeasurableEquiv ha) := rfl
  rw [he, (unitBallMobiusSphereMeasurableEquiv ha).measurableEmbedding.integral_map,
    integral_withDensity_eq_integral_toReal_smul hw_meas hw_lt,
    show (fun η : Metric.sphere (0 : E) 1 ↦
        (w η).toReal • f (unitBallMobiusSphereMeasurableEquiv ha η)) =
      fun η : Metric.sphere (0 : E) 1 ↦
        poissonSzegoKernel a (η : E) * f (unitBallMobiusSphere ha η) by
      ext η; simp only [w, smul_eq_mul, coe_unitBallMobiusSphereMeasurableEquiv,
        ENNReal.toReal_ofReal (poissonSzegoKernel_nonneg (ball_subset_closedBall ha))]]
  exact (integral_toSphere_eq_integral_comp_unitBallMobiusSphere ha f f.continuous).symm

/-- **Boundary Surface-Measure Transformation Theorem (uniform sphere probability measure)**: for
`a ∈ Metric.ball 0 1` in `EuclideanSpace ℂ (Fin n)` (`n ≥ 1`), the pushforward under
`unitBallMobiusSphere ha` of `uniformSphereMeasure` weighted by `poissonSzegoKernel a` equals
`uniformSphereMeasure`. -/
theorem map_withDensity_poissonSzegoKernel_unitBallMobius {n : ℕ} [NeZero n]
    {a : EuclideanSpace ℂ (Fin n)} (ha : a ∈ Metric.ball 0 1) :
    ((TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℂ (Fin n))).withDensity
      (fun η ↦ ENNReal.ofReal (poissonSzegoKernel a η))).map (unitBallMobiusSphere ha) =
      TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℂ (Fin n)) := by
  rw [TauCeti.Probability.uniformSphereMeasure_def, withDensity_smul_measure,
    Measure.map_smul _ (measurable_unitBallMobiusSphere ha).aemeasurable,
    map_withDensity_poissonSzegoKernel_toSphere_volume ha]

/-- The Poisson–Szegő kernel integrates to `1` against `uniformSphereMeasure`. -/
theorem integral_poissonSzegoKernel {n : ℕ} [NeZero n]
    {a : EuclideanSpace ℂ (Fin n)} (ha : a ∈ Metric.ball 0 1) :
    ∫ η : Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1, poissonSzegoKernel a η
      ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℂ (Fin n)) = 1 := by
  let E := EuclideanSpace ℂ (Fin n)
  have := nontrivial_euclideanSpace_complex (n := n)
  have h1 := congrArg (fun μ : Measure (Metric.sphere (0 : E) 1) ↦ μ univ)
    (map_withDensity_poissonSzegoKernel_unitBallMobius ha)
  rw [Measure.map_apply (measurable_unitBallMobiusSphere ha) MeasurableSet.univ, preimage_univ,
    withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, measure_univ] at h1
  rw [integral_eq_lintegral_of_nonneg_ae
    (ae_of_all _ fun _ ↦ poissonSzegoKernel_nonneg (ball_subset_closedBall ha))
    (continuous_poissonSzegoKernel_sphere ha).aestronglyMeasurable, h1, ENNReal.toReal_one]

/-- Integrability transfer under `unitBallMobiusSphere` with Poisson–Szegő weight. -/
theorem integrable_comp_unitBallMobiusSphere_mul_poissonSzegoKernel_iff {n : ℕ} [NeZero n]
    {a : EuclideanSpace ℂ (Fin n)} (ha : a ∈ Metric.ball 0 1)
    {f : Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1 → ℝ} :
    Integrable (fun η ↦ f (unitBallMobiusSphere ha η) * poissonSzegoKernel a η)
        (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℂ (Fin n))) ↔
      Integrable f (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℂ (Fin n))) := by
  let w : Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1 → ℝ≥0∞ :=
    fun η ↦ ENNReal.ofReal (poissonSzegoKernel a η)
  have hw_meas : Measurable w := (continuous_poissonSzegoKernel_sphere ha).measurable.ennreal_ofReal
  have hw_lt : ∀ᵐ η ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℂ (Fin n)),
      w η < (⊤ : ℝ≥0∞) := ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top
  conv_rhs => rw [← map_withDensity_poissonSzegoKernel_unitBallMobius ha]
  have he : unitBallMobiusSphere ha = ⇑(unitBallMobiusSphereMeasurableEquiv ha) := rfl
  rw [he, (unitBallMobiusSphereMeasurableEquiv ha).measurableEmbedding.integrable_map_iff,
    integrable_withDensity_iff hw_meas hw_lt,
    show (fun η ↦ (f ∘ unitBallMobiusSphereMeasurableEquiv ha) η * (w η).toReal) =
      fun η ↦ f (unitBallMobiusSphereMeasurableEquiv ha η) * poissonSzegoKernel a η by
      ext η; simp [w,
        ENNReal.toReal_ofReal (poissonSzegoKernel_nonneg (ball_subset_closedBall ha))]]

/-- Change of variables on the unit sphere under `unitBallMobiusSphere`:
`∫ w, f w ∂σu = ∫ η, f (φ_a(η)) * P(a, η) ∂σu`. -/
theorem integral_comp_unitBallMobiusSphere_mul_poissonSzegoKernel {n : ℕ} [NeZero n]
    {a : EuclideanSpace ℂ (Fin n)} (ha : a ∈ Metric.ball 0 1)
    (f : Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1 → ℝ) :
    ∫ w, f w ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℂ (Fin n)) =
      ∫ η, f (unitBallMobiusSphere ha η) * poissonSzegoKernel a η
        ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℂ (Fin n)) := by
  let w : Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1 → ℝ≥0∞ :=
    fun η ↦ ENNReal.ofReal (poissonSzegoKernel a η)
  have hw_meas : Measurable w := (continuous_poissonSzegoKernel_sphere ha).measurable.ennreal_ofReal
  have hw_lt : ∀ᵐ η ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℂ (Fin n)),
      w η < (⊤ : ℝ≥0∞) := ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top
  conv_lhs => rw [← map_withDensity_poissonSzegoKernel_unitBallMobius ha]
  have he : unitBallMobiusSphere ha = ⇑(unitBallMobiusSphereMeasurableEquiv ha) := rfl
  rw [he, (unitBallMobiusSphereMeasurableEquiv ha).measurableEmbedding.integral_map,
    integral_withDensity_eq_integral_toReal_smul hw_meas hw_lt]
  congr 1; ext η
  simp only [w, smul_eq_mul, coe_unitBallMobiusSphereMeasurableEquiv,
    ENNReal.toReal_ofReal (poissonSzegoKernel_nonneg (ball_subset_closedBall ha)), mul_comm]

/-- Change of variables on the unit sphere under a general ball automorphism `γ = U ∘ φ_a`:
`∫ w, f w ∂σu = ∫ η, f (U (φ_a(η))) * P(a, η) ∂σu`. -/
theorem integral_comp_unitBallAut_mul_poissonSzegoKernel {n : ℕ} [NeZero n]
    (U : EuclideanSpace ℂ (Fin n) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin n))
    {a : EuclideanSpace ℂ (Fin n)} (ha : a ∈ Metric.ball 0 1)
    (f : Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1 → ℝ) :
    ∫ w, f w ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℂ (Fin n)) =
      ∫ η, f ⟨U (unitBallMobius a η), by
        rw [mem_sphere_zero_iff_norm, U.norm_map]
        exact mem_sphere_zero_iff_norm.mp (mapsTo_sphere_unitBallMobius ha η.property)⟩ *
        poissonSzegoKernel a η
        ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℂ (Fin n)) := by
  let E := EuclideanSpace ℂ (Fin n)
  let UR : E ≃ₗᵢ[ℝ] E :=
    { toLinearEquiv := U.toLinearEquiv.restrictScalars ℝ, norm_map' := U.norm_map }
  have hUR : ∀ x ∈ Metric.sphere (0 : E) 1, UR x ∈ Metric.sphere (0 : E) 1 :=
    fun x hx ↦ by simpa using hx
  have hUR_symm : ∀ x ∈ Metric.sphere (0 : E) 1, UR.symm x ∈ Metric.sphere (0 : E) 1 :=
    fun x hx ↦ by simpa using hx
  let eU : Metric.sphere (0 : E) 1 ≃ᵐ Metric.sphere (0 : E) 1 :=
    { toFun := Subtype.map UR hUR
      invFun := Subtype.map UR.symm hUR_symm
      left_inv := fun x ↦ Subtype.ext (UR.symm_apply_apply x)
      right_inv := fun x ↦ Subtype.ext (UR.apply_symm_apply x)
      measurable_toFun := UR.continuous.measurable.subtype_map hUR
      measurable_invFun := UR.symm.continuous.measurable.subtype_map hUR_symm }
  have hU_inv : ∫ w, f w ∂TauCeti.Probability.uniformSphereMeasure E =
      ∫ w, f (eU w) ∂TauCeti.Probability.uniformSphereMeasure E := by
    conv_lhs => rw [← UR.map_uniformSphereMeasure]
    exact eU.measurableEmbedding.integral_map f
  rw [hU_inv, integral_comp_unitBallMobiusSphere_mul_poissonSzegoKernel ha (fun w ↦ f (eU w))]
  rfl

end BoundaryMeasureTransformation

end PaperLib.Complex
