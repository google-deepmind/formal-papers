module

public import PaperLib.Dynamics.Teichmuller.MasurVeechVolume.PeriodSpace
public import Mathlib.NumberTheory.Modular

/-!
# Positively Oriented Torus Period Domain, Modular Cone, and Systole Identity

Positively oriented torus period domain `torusPeriodDomain` and unit-cone domain
`torusUnitConeDomain`, their `SL(2, ℝ)`-invariance, lattice holonomy systole
`torusHolonomySystole` and area-normalized systole `torusNormalizedSystole`, modular period
coordinates `torusModularParam` over `ModularGroup.fd`, the unit-cone fundamental region
`torusUnitConeFundDomain`, the Masur–Veech cone and surface volumes `torusMasurVeechConeVolume`
and `torusMasurVeechSurfaceVolume`, and the sharp systole identity and hexagonal upper bound
`(4 / 3) ^ (1 / 4)` on `ModularGroup.fd`.

## Main declarations

* `Dynamics.torusPeriodArea`, `Dynamics.torusPeriodDomain`, `Dynamics.torusUnitConeDomain`,
  `Dynamics.torusRealMatAct_mem_periodDomain`, `Dynamics.torusRealMatAct_mem_unitConeDomain`.
* `Dynamics.torusHolonomySystole`, `Dynamics.torusNormalizedSystole`.
* `Dynamics.torusModularParam`, `Dynamics.torusPeriodArea_torusModularParam`,
  `Dynamics.torusUnitConeParamSet`, `Dynamics.torusUnitConeFundDomain`,
  `Dynamics.torusMasurVeechConeVolume`, `Dynamics.torusMasurVeechSurfaceVolume`.
* `Dynamics.norm_int_add_mul_ge_one_of_mem_fd`, `Dynamics.torusHolonomySystole_torusModularParam`,
  `Dynamics.torusNormalizedSystole_torusModularParam`,
  `Dynamics.torusNormalizedSystole_torusModularParam_le`.
-/

public section

noncomputable section

open Matrix MeasureTheory Measure Set UpperHalfPlane ModularGroup
open scoped ENNReal MatrixGroups

namespace Dynamics

/-! ### Positively oriented torus period domain, modular cone, and systole identity -/

section TorusDomainAndSystole

/-- Oriented Euclidean area `Im(conj z₁ * z₂)` of a marked torus period pair `(z₁, z₂) ∈ ℂ × ℂ`. -/
@[expose]
def torusPeriodArea (z : ℂ × ℂ) : ℝ :=
  (starRingEnd ℂ z.1 * z.2).im

/-- Definitional unfolding of `Dynamics.torusPeriodArea`. -/
theorem torusPeriodArea_def (z : ℂ × ℂ) :
    torusPeriodArea z = (starRingEnd ℂ z.1 * z.2).im :=
  rfl

/-- Real-coordinate determinant formula for `Dynamics.torusPeriodArea`. -/
@[simp, grind =]
theorem torusPeriodArea_mk (z₁ z₂ : ℂ) :
    torusPeriodArea (z₁, z₂) = z₁.re * z₂.im - z₁.im * z₂.re := by
  simp [torusPeriodArea_def, Complex.mul_im]
  ring

/-- Every `g ∈ Mat_{2 × 2}(ℝ)` scales `Dynamics.torusPeriodArea` by `g.det`. -/
@[simp, grind =]
theorem torusPeriodArea_torusRealMatAct (g : Matrix (Fin 2) (Fin 2) ℝ) (z : ℂ × ℂ) :
    torusPeriodArea (torusRealMatAct g z) = g.det * torusPeriodArea z := by
  rcases z with ⟨z₁, z₂⟩
  rw [Matrix.det_fin_two, torusRealMatAct_def]
  simp [torusPeriodArea_mk]
  ring

/-- Positively oriented torus period domain `Ω_tor = {(z₁, z₂) ∈ ℂ² | Im(conj z₁ * z₂) > 0}`. -/
@[expose]
def torusPeriodDomain : Set (ℂ × ℂ) :=
  {z | 0 < torusPeriodArea z}

/-- Definitional unfolding of `Dynamics.torusPeriodDomain`. -/
theorem torusPeriodDomain_def :
    torusPeriodDomain = {z | 0 < torusPeriodArea z} :=
  rfl

/-- Membership characterization of `Dynamics.torusPeriodDomain`. -/
@[simp, grind =]
theorem mem_torusPeriodDomain_iff {z : ℂ × ℂ} :
    z ∈ torusPeriodDomain ↔ 0 < torusPeriodArea z :=
  Iff.rfl

/-- Unit-cone torus period domain `Ω_tor^{≤ 1} = {(z₁, z₂) ∈ Ω_tor | Area(z₁, z₂) ≤ 1}`. -/
@[expose]
def torusUnitConeDomain : Set (ℂ × ℂ) :=
  {z | 0 < torusPeriodArea z ∧ torusPeriodArea z ≤ 1}

/-- Definitional unfolding of `Dynamics.torusUnitConeDomain`. -/
theorem torusUnitConeDomain_def :
    torusUnitConeDomain = {z | 0 < torusPeriodArea z ∧ torusPeriodArea z ≤ 1} :=
  rfl

/-- Membership characterization of `Dynamics.torusUnitConeDomain`. -/
@[simp, grind =]
theorem mem_torusUnitConeDomain_iff {z : ℂ × ℂ} :
    z ∈ torusUnitConeDomain ↔ 0 < torusPeriodArea z ∧ torusPeriodArea z ≤ 1 :=
  Iff.rfl

/-- Inclusion `Dynamics.torusUnitConeDomain ⊆ Dynamics.torusPeriodDomain`. -/
theorem torusUnitConeDomain_subset_torusPeriodDomain :
    torusUnitConeDomain ⊆ torusPeriodDomain :=
  fun _ hz ↦ hz.1

/-- Every `g ∈ SL(2, ℝ)` preserves `torusPeriodDomain`. -/
theorem torusRealMatAct_mem_periodDomain (g : Matrix.SpecialLinearGroup (Fin 2) ℝ) {z : ℂ × ℂ} :
    torusRealMatAct (g : Matrix (Fin 2) (Fin 2) ℝ) z ∈ torusPeriodDomain ↔
      z ∈ torusPeriodDomain := by
  simp [torusPeriodArea_torusRealMatAct, g.property]

/-- Every `g ∈ SL(2, ℝ)` preserves `torusUnitConeDomain`. -/
theorem torusRealMatAct_mem_unitConeDomain (g : Matrix.SpecialLinearGroup (Fin 2) ℝ) {z : ℂ × ℂ} :
    torusRealMatAct (g : Matrix (Fin 2) (Fin 2) ℝ) z ∈ torusUnitConeDomain ↔
      z ∈ torusUnitConeDomain := by
  simp [torusPeriodArea_torusRealMatAct, g.property]

/-- Shortest nonzero lattice holonomy `inf {|m z₁ + n z₂| | (m, n) ∈ ℤ² \ {(0, 0)}}` of the
planar period lattice `ℤ z₁ + ℤ z₂`. -/
@[expose]
def torusHolonomySystole (z : ℂ × ℂ) : ℝ :=
  sInf ((fun p : ℤ × ℤ ↦ ‖(p.1 : ℂ) * z.1 + (p.2 : ℂ) * z.2‖) '' {p : ℤ × ℤ | p ≠ (0, 0)})

/-- Definitional unfolding of `Dynamics.torusHolonomySystole`. -/
theorem torusHolonomySystole_def (z : ℂ × ℂ) :
    torusHolonomySystole z =
      sInf ((fun p : ℤ × ℤ ↦ ‖(p.1 : ℂ) * z.1 + (p.2 : ℂ) * z.2‖) '' {p : ℤ × ℤ | p ≠ (0, 0)}) :=
  rfl

/-- Area-normalized holonomy systole `Area(z₁, z₂)^{-1/2} * ℓ_min(z₁, z₂)` on `ℂ × ℂ`. -/
@[expose]
def torusNormalizedSystole (z : ℂ × ℂ) : ℝ :=
  (Real.sqrt (torusPeriodArea z))⁻¹ * torusHolonomySystole z

/-- Definitional unfolding of `Dynamics.torusNormalizedSystole`. -/
theorem torusNormalizedSystole_def (z : ℂ × ℂ) :
    torusNormalizedSystole z = (Real.sqrt (torusPeriodArea z))⁻¹ * torusHolonomySystole z :=
  rfl

/-- Modular period parametrization `Ψ_tor(r, θ, τ) = (r e^{i θ}, r e^{i θ} τ)` for `r, θ ∈ ℝ` and
`τ ∈ ℍ`. -/
@[expose]
def torusModularParam (r θ : ℝ) (τ : ℍ) : ℂ × ℂ :=
  (r * Complex.exp (θ * Complex.I), r * Complex.exp (θ * Complex.I) * (τ : ℂ))

/-- Definitional unfolding of `Dynamics.torusModularParam`. -/
theorem torusModularParam_def (r θ : ℝ) (τ : ℍ) :
    torusModularParam r θ τ =
      (r * Complex.exp (θ * Complex.I), r * Complex.exp (θ * Complex.I) * (τ : ℂ)) :=
  rfl

/-- First period coordinate `r e^{i θ}` of `Dynamics.torusModularParam`. -/
@[simp, grind =]
theorem torusModularParam_fst (r θ : ℝ) (τ : ℍ) :
    (torusModularParam r θ τ).1 = r * Complex.exp (θ * Complex.I) :=
  rfl

/-- Second period coordinate `r e^{i θ} τ` of `Dynamics.torusModularParam`. -/
@[simp, grind =]
theorem torusModularParam_snd (r θ : ℝ) (τ : ℍ) :
    (torusModularParam r θ τ).2 = r * Complex.exp (θ * Complex.I) * (τ : ℂ) :=
  rfl

/-- In modular period coordinates, `Dynamics.torusPeriodArea` equals `r ^ 2 * τ.im`. -/
@[simp, grind =]
theorem torusPeriodArea_torusModularParam (r θ : ℝ) (τ : ℍ) :
    torusPeriodArea (torusModularParam r θ τ) = r ^ 2 * τ.im := by
  have hexp : starRingEnd ℂ (Complex.exp (θ * Complex.I)) * Complex.exp (θ * Complex.I) = 1 := by
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.norm_exp_ofReal_mul_I,
      one_pow, Complex.ofReal_one]
  calc torusPeriodArea (torusModularParam r θ τ)
      = ((r : ℂ) * (r : ℂ) * (starRingEnd ℂ (Complex.exp (θ * Complex.I)) *
          Complex.exp (θ * Complex.I)) * (τ : ℂ)).im := by
        rw [torusPeriodArea_def, torusModularParam_def]
        simp only [map_mul, Complex.conj_ofReal]
        ring_nf
    _ = (((r ^ 2 : ℝ) : ℂ) * (τ : ℂ)).im := by
        rw [hexp, mul_one, ← Complex.ofReal_mul, sq]
    _ = r ^ 2 * τ.im := by
        rw [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, UpperHalfPlane.coe_im]
        ring

/-- For `r > 0`, `Dynamics.torusModularParam r θ τ` lies in `Dynamics.torusPeriodDomain`. -/
theorem torusModularParam_mem_periodDomain {r : ℝ} (hr : 0 < r) (θ : ℝ) (τ : ℍ) :
    torusModularParam r θ τ ∈ torusPeriodDomain := by
  rw [mem_torusPeriodDomain_iff, torusPeriodArea_torusModularParam]
  exact mul_pos (sq_pos_of_pos hr) τ.im_pos

/-- Modular unit-cone parameter set
`𝒫₁ = {(r, θ, τ) ∈ (0, ∞) × [0, π) × ℱ_mod | r² Im(τ) ≤ 1}`. -/
@[expose]
def torusUnitConeParamSet : Set (ℝ × ℝ × ℍ) :=
  {p | 0 < p.1 ∧ p.2.1 ∈ Ico 0 Real.pi ∧ p.2.2 ∈ fd ∧ p.1 ^ 2 * p.2.2.im ≤ 1}

/-- Definitional unfolding of `Dynamics.torusUnitConeParamSet`. -/
theorem torusUnitConeParamSet_def :
    torusUnitConeParamSet =
      {p | 0 < p.1 ∧ p.2.1 ∈ Ico 0 Real.pi ∧ p.2.2 ∈ fd ∧ p.1 ^ 2 * p.2.2.im ≤ 1} :=
  rfl

/-- Membership characterization of `Dynamics.torusUnitConeParamSet`. -/
@[simp, grind =]
theorem mem_torusUnitConeParamSet_iff {p : ℝ × ℝ × ℍ} :
    p ∈ torusUnitConeParamSet ↔
      0 < p.1 ∧ p.2.1 ∈ Ico 0 Real.pi ∧ p.2.2 ∈ fd ∧ p.1 ^ 2 * p.2.2.im ≤ 1 :=
  Iff.rfl

/-- Torus unit-cone fundamental region `𝒟₁ = Ψ_tor(𝒫₁) ⊆ Ω_tor^{≤ 1}`. -/
@[expose]
def torusUnitConeFundDomain : Set (ℂ × ℂ) :=
  (fun p : ℝ × ℝ × ℍ ↦ torusModularParam p.1 p.2.1 p.2.2) '' torusUnitConeParamSet

/-- Definitional unfolding of `Dynamics.torusUnitConeFundDomain`. -/
theorem torusUnitConeFundDomain_def :
    torusUnitConeFundDomain =
      (fun p : ℝ × ℝ × ℍ ↦ torusModularParam p.1 p.2.1 p.2.2) '' torusUnitConeParamSet :=
  rfl

/-- Inclusion `Dynamics.torusUnitConeFundDomain ⊆ Dynamics.torusUnitConeDomain`. -/
theorem torusUnitConeFundDomain_subset_unitConeDomain :
    torusUnitConeFundDomain ⊆ torusUnitConeDomain := by
  rintro _ ⟨⟨r, θ, τ⟩, ⟨hr, -, -, hle⟩, rfl⟩
  exact ⟨torusModularParam_mem_periodDomain hr θ τ,
    by simpa [torusPeriodArea_torusModularParam] using hle⟩

/-- Masur–Veech unit-cone volume `μ_MV^{(1)}(ℋ_1(0)) = λ_{ℂ²}(𝒟₁)` of the torus stratum. -/
@[expose]
def torusMasurVeechConeVolume : ℝ≥0∞ :=
  volume torusUnitConeFundDomain

/-- Definitional unfolding of `Dynamics.torusMasurVeechConeVolume`. -/
theorem torusMasurVeechConeVolume_def :
    torusMasurVeechConeVolume = volume torusUnitConeFundDomain :=
  rfl

/-- Masur–Veech unit-area surface volume `ν_MV^{(1)}(ℋ_1(0)) = 4 λ_{ℂ²}(𝒟₁)` of the torus
stratum (`2d = 4` for `d = 2`). -/
@[expose]
def torusMasurVeechSurfaceVolume : ℝ≥0∞ :=
  4 * volume torusUnitConeFundDomain

/-- Definitional unfolding of `Dynamics.torusMasurVeechSurfaceVolume`. -/
theorem torusMasurVeechSurfaceVolume_def :
    torusMasurVeechSurfaceVolume = 4 * volume torusUnitConeFundDomain :=
  rfl

/-- For every `τ ∈ ModularGroup.fd` and every `(m, n) ∈ ℤ² \ {(0, 0)}`, `1 ≤ ‖m + n τ‖`, attained
at `(±1, 0)`. -/
theorem norm_int_add_mul_ge_one_of_mem_fd {τ : ℍ} (hτ : τ ∈ fd) {p : ℤ × ℤ} (hp : p ≠ (0, 0)) :
    1 ≤ ‖(p.1 : ℂ) + (p.2 : ℂ) * (τ : ℂ)‖ := by
  rcases p with ⟨m, n⟩
  have h1 : 1 ≤ Complex.normSq (τ : ℂ) := hτ.1
  have h2 : |τ.re| ≤ 1 / 2 := hτ.2
  have hv2 : 3 / 4 ≤ τ.im ^ 2 := by
    have h3 := ModularGroup.three_le_four_mul_im_sq_of_mem_fd hτ
    linarith
  suffices hsq : 1 ≤ Complex.normSq ((m : ℂ) + (n : ℂ) * (τ : ℂ)) by
    rw [Complex.normSq_eq_norm_sq] at hsq
    nlinarith [norm_nonneg ((m : ℂ) + (n : ℂ) * (τ : ℂ))]
  have hexp : Complex.normSq ((m : ℂ) + (n : ℂ) * (τ : ℂ)) =
      ((m : ℝ) + (n : ℝ) * τ.re) ^ 2 + (n : ℝ) ^ 2 * τ.im ^ 2 := by
    rw [Complex.normSq_apply]
    simp [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im]
    ring
  rw [hexp]
  by_cases hn0 : n = 0
  · have hm0 : m ≠ 0 := fun hm ↦ hp (Prod.ext hm hn0)
    have hm1 : (1 : ℝ) ≤ |(m : ℝ)| := by exact_mod_cast Int.one_le_abs hm0
    have hmsq : 1 ≤ (m : ℝ) ^ 2 := by nlinarith [sq_abs (m : ℝ)]
    simp [hn0, hmsq]
  · by_cases hn1 : |n| = 1
    · have hnsq : (n : ℝ) ^ 2 = 1 := by
        have habs : |(n : ℝ)| = 1 := by exact_mod_cast hn1
        nlinarith [sq_abs (n : ℝ)]
      by_cases hm0 : m = 0
      · have hns : τ.re ^ 2 + τ.im ^ 2 = Complex.normSq (τ : ℂ) := by
          rw [Complex.normSq_apply, UpperHalfPlane.coe_re, UpperHalfPlane.coe_im]; ring
        simp only [hm0, Int.cast_zero, zero_add, mul_pow, hnsq, one_mul]
        linarith
      · have hm1 : (1 : ℝ) ≤ |(m : ℝ)| := by exact_mod_cast Int.one_le_abs hm0
        have hn_abs : |(n : ℝ) * τ.re| ≤ 1 / 2 := by
          rw [abs_mul]
          have hna : |(n : ℝ)| = 1 := by exact_mod_cast hn1
          rw [hna, one_mul]
          exact h2
        have hdiff : 1 / 2 ≤ |(m : ℝ) + (n : ℝ) * τ.re| := by
          have htri := abs_sub_abs_le_abs_sub (m : ℝ) (-((n : ℝ) * τ.re))
          rw [abs_neg, sub_neg_eq_add] at htri
          linarith
        have hdiff_sq : 1 / 4 ≤ ((m : ℝ) + (n : ℝ) * τ.re) ^ 2 := by
          have := pow_le_pow_left₀ (by positivity : (0 : ℝ) ≤ 1 / 2) hdiff 2
          rw [sq_abs] at this
          linarith
        nlinarith
    · have hn2 : 2 ≤ |n| := by
        have hpos : 1 ≤ |n| := Int.one_le_abs hn0
        omega
      have hn2_real : (2 : ℝ) ≤ |(n : ℝ)| := by exact_mod_cast hn2
      have hnsq : 4 ≤ (n : ℝ) ^ 2 := by
        have := pow_le_pow_left₀ (by positivity : (0 : ℝ) ≤ 2) hn2_real 2
        rw [sq_abs] at this
        linarith
      nlinarith [sq_nonneg ((m : ℝ) + (n : ℝ) * τ.re)]

/-- In modular period coordinates over `ModularGroup.fd`, the holonomy systole equals `r`. -/
@[simp, grind =]
theorem torusHolonomySystole_torusModularParam {r : ℝ} (hr : 0 < r) (θ : ℝ) {τ : ℍ}
    (hτ : τ ∈ fd) :
    torusHolonomySystole (torusModularParam r θ τ) = r := by
  rw [torusHolonomySystole_def]
  let S : Set ℝ := (fun p : ℤ × ℤ ↦
    ‖(p.1 : ℂ) * (torusModularParam r θ τ).1 + (p.2 : ℂ) * (torusModularParam r θ τ).2‖) ''
      {p : ℤ × ℤ | p ≠ (0, 0)}
  have hnorm_z1 : ‖(torusModularParam r θ τ).1‖ = r := by
    rw [torusModularParam_fst, norm_mul, Complex.norm_of_nonneg hr.le,
      Complex.norm_exp_ofReal_mul_I, mul_one]
  have hmem : r ∈ S := by
    refine ⟨(1, 0), by simp, ?_⟩
    simpa using hnorm_z1
  have hlb : ∀ x ∈ S, r ≤ x := by
    rintro _ ⟨p, hp, rfl⟩
    have hfac : (p.1 : ℂ) * (torusModularParam r θ τ).1 +
        (p.2 : ℂ) * (torusModularParam r θ τ).2 =
        (torusModularParam r θ τ).1 * ((p.1 : ℂ) + (p.2 : ℂ) * (τ : ℂ)) := by
      simp [torusModularParam_fst, torusModularParam_snd]; ring
    dsimp only
    rw [hfac, norm_mul, hnorm_z1]
    exact le_mul_of_one_le_right hr.le (norm_int_add_mul_ge_one_of_mem_fd hτ hp)
  exact le_antisymm (csInf_le ⟨r, hlb⟩ hmem) (le_csInf ⟨r, hmem⟩ hlb)

/-- In modular period coordinates over `ModularGroup.fd`, the area-normalized systole equals
`(Im τ)^{-1/2}`. -/
@[simp, grind =]
theorem torusNormalizedSystole_torusModularParam {r : ℝ} (hr : 0 < r) (θ : ℝ) {τ : ℍ}
    (hτ : τ ∈ fd) :
    torusNormalizedSystole (torusModularParam r θ τ) = (Real.sqrt τ.im)⁻¹ := by
  rw [torusNormalizedSystole_def, torusPeriodArea_torusModularParam,
    torusHolonomySystole_torusModularParam hr θ hτ, Real.sqrt_mul (sq_nonneg r),
    Real.sqrt_sq hr.le, mul_inv, mul_right_comm, inv_mul_cancel₀ hr.ne', one_mul]

/-- Sharp hexagonal-lattice upper bound `(4 / 3)^{1/4}` on the normalized systole in modular
coordinates over `ModularGroup.fd`. -/
theorem torusNormalizedSystole_torusModularParam_le {r : ℝ} (hr : 0 < r) (θ : ℝ) {τ : ℍ}
    (hτ : τ ∈ fd) :
    torusNormalizedSystole (torusModularParam r θ τ) ≤ (4 / 3 : ℝ) ^ (1 / 4 : ℝ) := by
  rw [torusNormalizedSystole_torusModularParam hr θ hτ]
  have hv2 : 3 / 4 ≤ τ.im ^ 2 := by
    have h3 := ModularGroup.three_le_four_mul_im_sq_of_mem_fd hτ
    linarith
  have hsqrt_pos : 0 < Real.sqrt τ.im := Real.sqrt_pos.mpr τ.im_pos
  have h4 : 3 / 4 ≤ (Real.sqrt τ.im) ^ 4 := by
    have hsq : (Real.sqrt τ.im) ^ 2 = τ.im := Real.sq_sqrt τ.im_pos.le
    calc (3 / 4 : ℝ) ≤ τ.im ^ 2 := hv2
      _ = ((Real.sqrt τ.im) ^ 2) ^ 2 := by rw [hsq]
      _ = (Real.sqrt τ.im) ^ 4 := by ring
  have hinv4 : ((Real.sqrt τ.im)⁻¹) ^ 4 ≤ 4 / 3 := by
    rw [inv_pow]
    have hpos4 : 0 < (Real.sqrt τ.im) ^ 4 := pow_pos hsqrt_pos 4
    rw [inv_le_iff_one_le_mul₀ hpos4]
    linarith
  have hrpow : (((Real.sqrt τ.im)⁻¹) ^ 4) ^ (1 / 4 : ℝ) = (Real.sqrt τ.im)⁻¹ := by
    have h4_cast : (((Real.sqrt τ.im)⁻¹) ^ (4 : ℕ)) = ((Real.sqrt τ.im)⁻¹) ^ (4 : ℝ) := by
      rw [← Real.rpow_natCast]; norm_num
    rw [h4_cast, ← Real.rpow_mul (inv_nonneg.mpr hsqrt_pos.le)]
    norm_num
  rw [← hrpow]
  exact Real.rpow_le_rpow (pow_nonneg (inv_nonneg.mpr hsqrt_pos.le) 4) hinv4 (by norm_num)

end TorusDomainAndSystole

end Dynamics
