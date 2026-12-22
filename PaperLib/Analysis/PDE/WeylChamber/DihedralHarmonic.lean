module

public import PaperLib.Analysis.PDE.WeylChamber.StandardSystems
public import Mathlib.Analysis.InnerProductSpace.Harmonic.Basic
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.InnerProductSpace.Harmonic.Constructions
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import TauCeti.RingTheory.Polynomial.Vieta

/-!
# Dihedral Harmonic Profiles, Cotangent Roots, and Linear Factorizations

Constructs the positive harmonic profile `dihedralHarmonicProfile m` on `dihedralChamber m`
(`1 ≤ m`) via `x ↦ (if Even m then ((x 0 + I * x 1) ^ m).im else ((x 0 + I * x 1) ^ m).re)`,
proves its binomial expansions, homogeneity, polar form, smoothness, harmonicity, chamber
positivity, and boundary vanishing, establishes linear factorizations via strictly decreasing
cotangent slopes `dihedralRootSlope m j`, and bundles the `m` factors `dihedralHarmonicFactor m j`.

## Main declarations

* `WeylChamber.dihedralHarmonicProfile`, `WeylChamber.dihedralHarmonicProfile_even_eq_sum`,
  `WeylChamber.dihedralHarmonicProfile_odd_eq_sum`, `WeylChamber.dihedralHarmonicProfile_smul`,
  `WeylChamber.dihedralHarmonicProfile_polar`, `WeylChamber.contDiff_dihedralHarmonicProfile`,
  `WeylChamber.laplacian_dihedralHarmonicProfile`,
  `WeylChamber.harmonicOnNhd_dihedralHarmonicProfile`,
  `WeylChamber.dihedralHarmonicProfile_pos_of_mem_dihedralChamber`,
  `WeylChamber.dihedralHarmonicProfile_eq_zero_of_mem_frontier`.
* `WeylChamber.dihedralRootSlope`, `WeylChamber.strictAntiOn_dihedralRootSlope_even`,
  `WeylChamber.strictAntiOn_dihedralRootSlope_odd`, `WeylChamber.dihedralRootSlope_four_one`,
  `WeylChamber.dihedralRootSlope_three_zero`, `WeylChamber.dihedralHarmonicProfile_even_eq_prod`,
  `WeylChamber.dihedralHarmonicProfile_odd_eq_prod`, `WeylChamber.dihedralHarmonicFactor`,
  `WeylChamber.dihedralHarmonicFactor_pos_of_mem_dihedralChamber`,
  `WeylChamber.dihedralHarmonicProfile_eq_mul_prod_dihedralHarmonicFactor`.

## References

* Krzysztof Stempak, *Genuinely sharp estimates for heat kernels on some planar cones being Weyl
  chambers*, arXiv:2401.03957 (2024) (source licensed under CC0 1.0).
-/

public section
noncomputable section

namespace WeylChamber

open Complex InnerProductSpace Laplacian Module Real Set
open scoped ContDiff RealInnerProductSpace Topology

local notation "E₂" => EuclideanSpace ℝ (Fin 2)

section ProfileDefinition

private def complexLinearIsometryEquiv : E₂ ≃ₗᵢ[ℝ] ℂ where
  toFun x := (x 0 : ℂ) + Complex.I * (x 1 : ℂ)
  invFun z := WithLp.toLp 2 ![z.re, z.im]
  map_add' _ _ := by simp; ring
  map_smul' _ _ := by simp; ring
  left_inv x := by ext i; fin_cases i <;> simp
  right_inv z := by apply Complex.ext <;> simp
  norm_map' x := by
    have hx : ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply, Fin.sum_univ_two]; simp [sq]
    have hz : ‖(x 0 : ℂ) + Complex.I * (x 1 : ℂ)‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp; ring
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (hz.trans hx.symm)

private lemma complexLinearIsometryEquiv_apply (x : E₂) :
    complexLinearIsometryEquiv x = (x 0 : ℂ) + Complex.I * (x 1 : ℂ) := rfl

/-- The canonical homogeneous harmonic profile `h_m` on `ℝ^2` associated with `dihedralChamber m`:
`Im((x₀ + i x₁)^m)` for `m` even and `Re((x₀ + i x₁)^m)` for `m` odd. -/
@[expose] def dihedralHarmonicProfile (m : ℕ) (x : E₂) : ℝ :=
  if Even m then (((x 0 : ℂ) + Complex.I * (x 1 : ℂ)) ^ m).im
  else (((x 0 : ℂ) + Complex.I * (x 1 : ℂ)) ^ m).re

theorem dihedralHarmonicProfile_def (m : ℕ) (x : E₂) :
    dihedralHarmonicProfile m x =
      if Even m then (((x 0 : ℂ) + Complex.I * (x 1 : ℂ)) ^ m).im
      else (((x 0 : ℂ) + Complex.I * (x 1 : ℂ)) ^ m).re := rfl

@[simp] theorem dihedralHarmonicProfile_zero (x : E₂) : dihedralHarmonicProfile 0 x = 0 := by
  simp [dihedralHarmonicProfile_def]

@[simp] theorem dihedralHarmonicProfile_one (x : E₂) : dihedralHarmonicProfile 1 x = x 0 := by
  simp [dihedralHarmonicProfile_def, show ¬ Even 1 by decide]

@[simp] theorem dihedralHarmonicProfile_two (x : E₂) :
    dihedralHarmonicProfile 2 x = 2 * x 0 * x 1 := by
  rw [dihedralHarmonicProfile_def, ite_eq_left (by decide : Even 2), sq]
  simp [Complex.mul_im]; ring

private lemma ofReal_mul_I_im (r : ℝ) : ((r : ℂ) * Complex.I).im = r := by simp

private lemma ofReal_mul_I_re (r : ℝ) : ((r : ℂ) * Complex.I).re = 0 := by simp

/-- Polynomial binomial expansion of `dihedralHarmonicProfile m` for even `m`. -/
theorem dihedralHarmonicProfile_even_eq_sum {m : ℕ} (hm : Even m) (x : E₂) :
    dihedralHarmonicProfile m x =
      ∑ j ∈ Finset.range (m / 2), (-1 : ℝ) ^ j * (m.choose (2 * j + 1) : ℝ) *
        (x 0) ^ (m - 2 * j - 1) * (x 1) ^ (2 * j + 1) := by
  rw [dihedralHarmonicProfile_def, ite_eq_left hm, add_comm (x 0 : ℂ), add_pow]
  simp only [mul_pow, Complex.im_sum]; obtain ⟨r, rfl⟩ := hm
  have hterm : ∀ k ∈ Finset.range (r + r + 1),
      (Complex.I ^ k * (x 1 : ℂ) ^ k * (x 0 : ℂ) ^ (r + r - k) * ((r + r).choose k : ℂ)).im =
        if Odd k then (-1 : ℝ) ^ (k / 2) * ((r + r).choose k : ℝ) *
          (x 0) ^ (r + r - k) * (x 1) ^ k else 0 := fun k _ ↦ by
    rcases Nat.even_or_odd k with ⟨j, rfl⟩ | ⟨j, rfl⟩
    · rw [ite_eq_right (by simp [← two_mul] : ¬ Odd (j + j)), ← two_mul, pow_mul, Complex.I_sq,
        show (-1 : ℂ) ^ j * (x 1 : ℂ) ^ (2 * j) * (x 0 : ℂ) ^ (r + r - 2 * j) *
            ((r + r).choose (2 * j) : ℂ) =
          ((((-1 : ℝ) ^ j * (x 1) ^ (2 * j) * (x 0) ^ (r + r - 2 * j) *
            ((r + r).choose (2 * j) : ℝ) : ℝ)) : ℂ) by push_cast; rfl, Complex.ofReal_im]
    · rw [ite_eq_left ⟨j, rfl⟩, show (2 * j + 1) / 2 = j by omega, pow_succ, pow_mul, Complex.I_sq,
        show (-1 : ℂ) ^ j * Complex.I * (x 1 : ℂ) ^ (2 * j + 1) *
            (x 0 : ℂ) ^ (r + r - (2 * j + 1)) * ((r + r).choose (2 * j + 1) : ℂ) =
          ((((-1 : ℝ) ^ j * ((r + r).choose (2 * j + 1) : ℝ) *
            (x 0) ^ (r + r - (2 * j + 1)) * (x 1) ^ (2 * j + 1) : ℝ)) : ℂ) * Complex.I by
          push_cast; ring, ofReal_mul_I_im]
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter]
  refine (Finset.sum_bij (fun j _ ↦ 2 * j + 1)
    (fun j hj ↦ Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by rw [Finset.mem_range] at hj; omega),
      ⟨j, rfl⟩⟩) (fun _ _ _ _ h ↦ by omega)
    (fun k hk ↦ by
      rw [Finset.mem_filter, Finset.mem_range] at hk; rcases hk.2 with ⟨j, rfl⟩
      exact ⟨j, Finset.mem_range.mpr (by omega), rfl⟩)
    (fun j _ ↦ by rw [show (2 * j + 1) / 2 = j by omega, Nat.sub_sub])).symm

/-- Polynomial binomial expansion of `dihedralHarmonicProfile m` for odd `m`. -/
theorem dihedralHarmonicProfile_odd_eq_sum {m : ℕ} (hm : Odd m) (x : E₂) :
    dihedralHarmonicProfile m x =
      ∑ j ∈ Finset.range ((m + 1) / 2), (-1 : ℝ) ^ j * (m.choose (2 * j) : ℝ) *
        (x 0) ^ (m - 2 * j) * (x 1) ^ (2 * j) := by
  rw [dihedralHarmonicProfile_def, ite_eq_right (Nat.not_even_iff_odd.mpr hm),
    add_comm (x 0 : ℂ), add_pow]; simp only [mul_pow, Complex.re_sum]; obtain ⟨r, rfl⟩ := hm
  have hterm : ∀ k ∈ Finset.range (2 * r + 1 + 1),
      (Complex.I ^ k * (x 1 : ℂ) ^ k * (x 0 : ℂ) ^ (2 * r + 1 - k) *
          ((2 * r + 1).choose k : ℂ)).re =
        if Even k then (-1 : ℝ) ^ (k / 2) * ((2 * r + 1).choose k : ℝ) *
          (x 0) ^ (2 * r + 1 - k) * (x 1) ^ k else 0 := fun k _ ↦ by
    rcases Nat.even_or_odd k with ⟨j, rfl⟩ | ⟨j, rfl⟩
    · rw [ite_eq_left ⟨j, rfl⟩, ← two_mul, show (2 * j) / 2 = j by omega, pow_mul, Complex.I_sq,
        show (-1 : ℂ) ^ j * (x 1 : ℂ) ^ (2 * j) * (x 0 : ℂ) ^ (2 * r + 1 - 2 * j) *
            ((2 * r + 1).choose (2 * j) : ℂ) =
          ((((-1 : ℝ) ^ j * ((2 * r + 1).choose (2 * j) : ℝ) *
            (x 0) ^ (2 * r + 1 - 2 * j) * (x 1) ^ (2 * j) : ℝ)) : ℂ) by
          push_cast; ring, Complex.ofReal_re]
    · rw [ite_eq_right (by simp : ¬ Even (2 * j + 1)), pow_succ, pow_mul, Complex.I_sq,
        show (-1 : ℂ) ^ j * Complex.I * (x 1 : ℂ) ^ (2 * j + 1) *
            (x 0 : ℂ) ^ (2 * r + 1 - (2 * j + 1)) * ((2 * r + 1).choose (2 * j + 1) : ℂ) =
          ((((-1 : ℝ) ^ j * ((2 * r + 1).choose (2 * j + 1) : ℝ) *
            (x 0) ^ (2 * r + 1 - (2 * j + 1)) * (x 1) ^ (2 * j + 1) : ℝ)) : ℂ) * Complex.I by
          push_cast; ring, ofReal_mul_I_re]
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter]
  refine (Finset.sum_bij (fun j _ ↦ 2 * j)
    (fun j hj ↦ Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by rw [Finset.mem_range] at hj; omega),
      ⟨j, by omega⟩⟩) (fun _ _ _ _ h ↦ by omega)
    (fun k hk ↦ by
      rw [Finset.mem_filter, Finset.mem_range] at hk; rcases hk.2 with ⟨j, rfl⟩
      exact ⟨j, Finset.mem_range.mpr (by omega), by omega⟩)
    (fun j _ ↦ by rw [show (2 * j) / 2 = j by omega])).symm

/-- Degree-`m` homogeneity of `dihedralHarmonicProfile m`. -/
theorem dihedralHarmonicProfile_smul (m : ℕ) (c : ℝ) (x : E₂) :
    dihedralHarmonicProfile m (c • x) = c ^ m * dihedralHarmonicProfile m x := by
  have hpow : (((c • x) 0 : ℂ) + Complex.I * ((c • x) 1 : ℂ)) ^ m =
      ((c ^ m : ℝ) : ℂ) * ((x 0 : ℂ) + Complex.I * (x 1 : ℂ)) ^ m := by
    simp only [PiLp.smul_apply, smul_eq_mul, Complex.ofReal_mul, Complex.ofReal_pow]
    rw [show (c : ℂ) * (x 0 : ℂ) + Complex.I * ((c : ℂ) * (x 1 : ℂ)) =
        (c : ℂ) * ((x 0 : ℂ) + Complex.I * (x 1 : ℂ)) by ring, mul_pow]
  rw [dihedralHarmonicProfile_def, dihedralHarmonicProfile_def, hpow]
  split_ifs <;> simp only [Complex.mul_im, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, add_zero, sub_zero]

/-- Polar representation: `h_m(ρ u(θ)) = ρ^m sin(m θ)` (`m` even) and `ρ^m cos(m θ)` (`m` odd). -/
theorem dihedralHarmonicProfile_polar (m : ℕ) (ρ θ : ℝ) :
    dihedralHarmonicProfile m (ρ • planarUnitVec θ) =
      ρ ^ m * (if Even m then Real.sin ((m : ℝ) * θ) else Real.cos ((m : ℝ) * θ)) := by
  rw [dihedralHarmonicProfile_smul, dihedralHarmonicProfile_def]
  have hpow : ((planarUnitVec θ 0 : ℂ) + Complex.I * (planarUnitVec θ 1 : ℂ)) ^ m =
      ((Real.cos ((m : ℝ) * θ) : ℝ) : ℂ) + ((Real.sin ((m : ℝ) * θ) : ℝ) : ℂ) * Complex.I := by
    rw [planarUnitVec_apply_zero, planarUnitVec_apply_one, Complex.ofReal_cos, Complex.ofReal_sin,
      mul_comm Complex.I, Complex.cos_add_sin_mul_I_pow,
      show ((m : ℕ) : ℂ) * (θ : ℂ) = (((m : ℝ) * θ : ℝ) : ℂ) by push_cast; rfl,
      Complex.ofReal_cos, Complex.ofReal_sin]
  rw [hpow]; congr 1
  split_ifs <;> simp only [Complex.add_im, Complex.add_re, Complex.mul_im, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, mul_one,
    add_zero, zero_add, sub_zero]

end ProfileDefinition

section HarmonicAndChamberSign

/-- The harmonic profile `dihedralHarmonicProfile m` is smooth (`C^∞`) on `ℝ^2`. -/
theorem contDiff_dihedralHarmonicProfile (m : ℕ) : ContDiff ℝ ∞ (dihedralHarmonicProfile m) := by
  have hpow : ContDiff ℝ ∞ (fun x : E₂ ↦ (complexLinearIsometryEquiv x) ^ m) :=
    complexLinearIsometryEquiv.contDiff.pow m
  have hfun : dihedralHarmonicProfile m = fun x ↦
      if Even m then Complex.imCLM ((complexLinearIsometryEquiv x) ^ m)
      else Complex.reCLM ((complexLinearIsometryEquiv x) ^ m) := by
    ext x; rw [dihedralHarmonicProfile_def, complexLinearIsometryEquiv_apply]; split_ifs <;> rfl
  rw [hfun]; by_cases hm : Even m
  · simp only [hm, ↓reduceIte]; exact Complex.imCLM.contDiff.comp hpow
  · simp only [hm, ↓reduceIte]; exact Complex.reCLM.contDiff.comp hpow

/-- The profile `dihedralHarmonicProfile m` has identically zero Laplacian on `ℝ^2`. -/
theorem laplacian_dihedralHarmonicProfile (m : ℕ) (x : E₂) :
    Δ (dihedralHarmonicProfile m) x = 0 := by
  let g : ℂ → ℝ := fun z ↦ if Even m then (z ^ m).im else (z ^ m).re
  rw [show dihedralHarmonicProfile m = g ∘ complexLinearIsometryEquiv from funext fun y ↦ by
      simp [g, dihedralHarmonicProfile_def, complexLinearIsometryEquiv_apply],
    TauCeti.laplacian_comp_linearIsometryEquiv_right complexLinearIsometryEquiv g]
  have han : AnalyticAt ℂ (fun z : ℂ ↦ z ^ m) (complexLinearIsometryEquiv x) := analyticAt_id.pow m
  have hharm : HarmonicAt g (complexLinearIsometryEquiv x) := by
    by_cases hm : Even m
    · simpa [g, hm] using han.harmonicAt_im
    · simpa [g, hm] using han.harmonicAt_re
  exact hharm.2.self_of_nhds

/-- For every `m : ℕ` and `s ⊆ ℝ^2`, `dihedralHarmonicProfile m` is harmonic on a nhd of `s`. -/
theorem harmonicOnNhd_dihedralHarmonicProfile (m : ℕ) (s : Set E₂) :
    InnerProductSpace.HarmonicOnNhd (dihedralHarmonicProfile m) s := fun x _ ↦
  ⟨(contDiff_dihedralHarmonicProfile m).contDiffAt.of_le (by simp),
    Filter.Eventually.of_forall (laplacian_dihedralHarmonicProfile m)⟩

private lemma coord_zero_pos_of_mem_dihedralChamber {m : ℕ} (hm : 1 ≤ m) {x : E₂}
    (hx : x ∈ dihedralChamber m) : 0 < x 0 := by
  by_cases hm1 : m = 1; · subst hm1; exact mem_dihedralChamber_one_iff.mp hx
  have hm2 : 2 ≤ m := by omega
  by_cases hev : Even m
  · obtain ⟨hx1, hx_in⟩ := (mem_dihedralChamber_even_iff hm2 hev).mp hx
    have hm2r : (2 : ℝ) ≤ m := mod_cast hm2
    have hsin : 0 < Real.sin (Real.pi / (m : ℝ)) :=
      Real.sin_pos_of_pos_of_lt_pi (by positivity) (div_lt_self Real.pi_pos (by linarith))
    have hcos : 0 ≤ Real.cos (Real.pi / (m : ℝ)) := Real.cos_nonneg_of_mem_Icc
      ⟨by linarith [Real.pi_pos, show (0 : ℝ) < Real.pi / (m : ℝ) by positivity],
        div_le_div_of_nonneg_left Real.pi_pos.le (by norm_num) hm2r⟩
    exact pos_of_mul_pos_left (by nlinarith : 0 < x 0 * Real.sin (Real.pi / (m : ℝ))) hsin.le
  · have hodd : Odd m := Nat.not_even_iff_odd.mp hev
    have hm3 : 3 ≤ m := by obtain ⟨r, rfl⟩ := hodd; omega
    have hm3r : (3 : ℝ) ≤ m := mod_cast hm3
    have hsin : 0 < Real.sin (Real.pi / (2 * (m : ℝ))) :=
      Real.sin_pos_of_pos_of_lt_pi (by positivity) (div_lt_self Real.pi_pos (by linarith))
    have hcos : 0 < Real.cos (Real.pi / (2 * (m : ℝ))) := Real.cos_pos_of_mem_Ioo
      ⟨by linarith [Real.pi_pos, show (0 : ℝ) < Real.pi / (2 * (m : ℝ)) by positivity],
        by rw [div_lt_div_iff_of_pos_left Real.pi_pos (by positivity) (by norm_num)]; linarith⟩
    exact pos_of_mul_pos_left (lt_of_le_of_lt (mul_nonneg (abs_nonneg (x 1)) hcos.le)
      ((mem_dihedralChamber_odd_iff hm3 hodd).mp hx)) hsin.le

private lemma eq_norm_smul_planarUnitVec_arg (x : E₂) :
    x = ‖x‖ • planarUnitVec (complexLinearIsometryEquiv x).arg := by
  have hnorm : ‖complexLinearIsometryEquiv x‖ = ‖x‖ := complexLinearIsometryEquiv.norm_map x
  ext i; fin_cases i
  · change x 0 = ‖x‖ * planarUnitVec (complexLinearIsometryEquiv x).arg 0
    rw [planarUnitVec_apply_zero, ← hnorm, Complex.norm_mul_cos_arg]
    simp [complexLinearIsometryEquiv_apply]
  · change x 1 = ‖x‖ * planarUnitVec (complexLinearIsometryEquiv x).arg 1
    rw [planarUnitVec_apply_one, ← hnorm, Complex.norm_mul_sin_arg]
    simp [complexLinearIsometryEquiv_apply]

/-- For `1 ≤ m`, `dihedralHarmonicProfile m` is strictly positive on `dihedralChamber m`. -/
theorem dihedralHarmonicProfile_pos_of_mem_dihedralChamber {m : ℕ} (hm : 1 ≤ m) {x : E₂}
    (hx : x ∈ dihedralChamber m) : 0 < dihedralHarmonicProfile m x := by
  have hx0 : 0 < x 0 := coord_zero_pos_of_mem_dihedralChamber hm hx
  have hρ : 0 < ‖x‖ := norm_pos_iff.mpr fun h0 ↦ by simp [h0] at hx0
  let θ : ℝ := (complexLinearIsometryEquiv x).arg
  have hθ_mem : θ ∈ Set.Ioc (-Real.pi) Real.pi := Complex.arg_mem_Ioc _
  have hpolar : x = ‖x‖ • planarUnitVec θ := eq_norm_smul_planarUnitVec_arg x
  rw [hpolar] at hx; rw [hpolar, dihedralHarmonicProfile_polar]
  have hm0 : (0 : ℝ) < m := by positivity
  by_cases hev : Even m
  · have hm2 : 2 ≤ m := by obtain ⟨r, rfl⟩ := hev; omega
    obtain ⟨hθ0, hθlt⟩ :=
      (smul_planarUnitVec_mem_dihedralChamber_even_iff hm2 hev hρ hθ_mem).mp hx
    rw [ite_eq_left hev]
    exact mul_pos (pow_pos hρ m) (Real.sin_pos_of_pos_of_lt_pi (mul_pos hm0 hθ0)
      (by rwa [← lt_div_iff₀' hm0]))
  · have hodd : Odd m := Nat.not_even_iff_odd.mp hev
    have hθ_abs := (smul_planarUnitVec_mem_dihedralChamber_odd_iff hm hodd hρ hθ_mem).mp hx
    rw [ite_eq_right hev]
    have hlt : |(m : ℝ) * θ| < Real.pi / 2 := by
      rw [abs_mul, abs_of_pos hm0]; rw [lt_div_iff₀ (by positivity)] at hθ_abs; linarith
    exact mul_pos (pow_pos hρ m) (Real.cos_pos_of_mem_Ioo (abs_lt.mp hlt))

private lemma dihedralHarmonicProfile_odd_ray_zero {m : ℕ} (hm : 2 ≤ m) (hnev : ¬ Even m)
    {x : E₂} {φ : ℝ} (hφ : φ = Real.pi / (2 * (m : ℝ)) ∨ φ = -(Real.pi / (2 * (m : ℝ))))
    (heq : x 0 * Real.sin φ = x 1 * Real.cos φ) : dihedralHarmonicProfile m x = 0 := by
  have hm0 : (m : ℝ) ≠ 0 := by positivity
  have hcos : Real.cos φ ≠ 0 := by
    have hpos : 0 < Real.cos (Real.pi / (2 * (m : ℝ))) := Real.cos_pos_of_mem_Ioo
      ⟨by linarith [Real.pi_pos, show (0 : ℝ) < Real.pi / (2 * (m : ℝ)) by positivity],
        by rw [div_lt_div_iff_of_pos_left Real.pi_pos (by positivity) (by norm_num)]
           have : (2 : ℝ) ≤ m := mod_cast hm; linarith⟩
    rcases hφ with rfl | rfl; exacts [hpos.ne', by rw [Real.cos_neg]; exact hpos.ne']
  have hx_eq : x = (x 0 / Real.cos φ) • planarUnitVec φ := by
    ext i; fin_cases i
    · change x 0 = _ * Real.cos _; field_simp
    · change x 1 = _ * Real.sin _; field_simp; exact heq.symm
  rw [hx_eq, dihedralHarmonicProfile_polar, ite_eq_right hnev]
  rcases hφ with rfl | rfl
  · rw [show (m : ℝ) * (Real.pi / (2 * (m : ℝ))) = Real.pi / 2 by field_simp,
      Real.cos_pi_div_two, mul_zero]
  · rw [mul_neg, show (m : ℝ) * (Real.pi / (2 * (m : ℝ))) = Real.pi / 2 by field_simp,
      Real.cos_neg (Real.pi / 2), Real.cos_pi_div_two, mul_zero]

/-- For `1 ≤ m`, `dihedralHarmonicProfile m` vanishes on `frontier (dihedralChamber m)`. -/
theorem dihedralHarmonicProfile_eq_zero_of_mem_frontier {m : ℕ} (hm : 1 ≤ m) {x : E₂}
    (hx : x ∈ frontier (dihedralChamber m)) : dihedralHarmonicProfile m x = 0 := by
  rw [dihedralChamber_def,
    (isOpen_weylChamber (isFiniteEuclideanRootSystem_dihedralRootSystem hm).finite _).frontier_eq,
    ← dihedralChamber_def] at hx
  rcases hx with ⟨hx_cl, hx_nmem⟩
  have hcont0 : Continuous (fun y : E₂ ↦ y 0) := PiLp.continuous_apply 2 _ 0
  have hcont1 : Continuous (fun y : E₂ ↦ y 1) := PiLp.continuous_apply 2 _ 1
  by_cases hm1 : m = 1
  · subst hm1
    have hge : 0 ≤ x 0 := closure_minimal (fun _ hy ↦ (mem_dihedralChamber_one_iff.mp hy).le)
      (isClosed_le continuous_const hcont0) hx_cl
    have hle : x 0 ≤ 0 := by by_contra! hlt; exact hx_nmem (mem_dihedralChamber_one_iff.mpr hlt)
    simp [le_antisymm hle hge]
  · have hm2 : 2 ≤ m := by omega
    by_cases hev : Even m
    · obtain ⟨h1, h2⟩ := closure_minimal (s := dihedralChamber m)
        (t := {y : E₂ | 0 ≤ y 1 ∧ 0 ≤ y 0 * Real.sin (Real.pi / m) - y 1 * Real.cos (Real.pi / m)})
        (fun _ hy ↦ by
          obtain ⟨a, b⟩ := (mem_dihedralChamber_even_iff hm2 hev).mp hy; exact ⟨a.le, b.le⟩)
        ((isClosed_le continuous_const hcont1).inter (isClosed_le continuous_const
          ((hcont0.mul continuous_const).sub (hcont1.mul continuous_const)))) hx_cl
      have hzero : x 1 = 0 ∨ x 0 * Real.sin (Real.pi / m) = x 1 * Real.cos (Real.pi / m) := by
        rcases h1.eq_or_lt with h | h; · exact Or.inl h.symm
        rcases h2.eq_or_lt with h' | h'; · exact Or.inr (by linarith)
        exact absurd ((mem_dihedralChamber_even_iff hm2 hev).mpr ⟨h, h'⟩) hx_nmem
      rcases hzero with hx1 | heq
      · rw [dihedralHarmonicProfile_def, ite_eq_left hev, hx1]; simp [← Complex.ofReal_pow]
      · have hsin : Real.sin (Real.pi / m) ≠ 0 := (Real.sin_pos_of_pos_of_lt_pi
          (by positivity) (div_lt_self Real.pi_pos (mod_cast (by omega : 1 < m)))).ne'
        have hx_eq : x = (x 1 / Real.sin (Real.pi / m)) • planarUnitVec (Real.pi / m) := by
          ext i; fin_cases i
          · change x 0 = _ * Real.cos _; field_simp; exact heq
          · change x 1 = _ * Real.sin _; field_simp
        rw [hx_eq, dihedralHarmonicProfile_polar, ite_eq_left hev,
          mul_div_cancel₀ _ (by positivity : (m : ℝ) ≠ 0), Real.sin_pi, mul_zero]
    · have hodd : Odd m := Nat.not_even_iff_odd.mp hev
      have hm3 : 3 ≤ m := by obtain ⟨r, rfl⟩ := hodd; omega
      have hle : |x 1| * Real.cos (Real.pi / (2 * (m : ℝ))) ≤
          x 0 * Real.sin (Real.pi / (2 * (m : ℝ))) :=
        closure_minimal (fun _ hy ↦ ((mem_dihedralChamber_odd_iff hm3 hodd).mp hy).le)
          (isClosed_le (hcont1.abs.mul continuous_const) (hcont0.mul continuous_const)) hx_cl
      have heq : |x 1| * Real.cos (Real.pi / (2 * (m : ℝ))) =
          x 0 * Real.sin (Real.pi / (2 * (m : ℝ))) := by
        rcases hle.eq_or_lt with h | h; · exact h
        exact absurd ((mem_dihedralChamber_odd_iff hm3 hodd).mpr h) hx_nmem
      rcases le_total 0 (x 1) with hx1 | hx1
      · refine dihedralHarmonicProfile_odd_ray_zero hm2 hev (Or.inl rfl) ?_
        rw [abs_of_nonneg hx1] at heq; linarith
      · refine dihedralHarmonicProfile_odd_ray_zero hm2 hev (Or.inr rfl) ?_
        rw [abs_of_nonpos hx1] at heq; rw [Real.sin_neg, Real.cos_neg]; linarith

end HarmonicAndChamberSign

section RootSlopesAndFactorization

/-- Cotangent root slope `u_{j,m}`: `cot(π j / m)` for `m` even (`1 ≤ j < m / 2`) and
`cot(π (j + 1/2) / m)` for `m` odd (`0 ≤ j < (m - 1) / 2`). -/
@[expose] def dihedralRootSlope (m j : ℕ) : ℝ :=
  if Even m then (Real.tan (Real.pi * (j : ℝ) / (m : ℝ)))⁻¹
  else (Real.tan (Real.pi * ((j : ℝ) + 1 / 2) / (m : ℝ)))⁻¹

theorem dihedralRootSlope_def (m j : ℕ) :
    dihedralRootSlope m j =
      if Even m then (Real.tan (Real.pi * (j : ℝ) / (m : ℝ)))⁻¹
      else (Real.tan (Real.pi * ((j : ℝ) + 1 / 2) / (m : ℝ)))⁻¹ := rfl

theorem dihedralRootSlope_even {m : ℕ} (hm : Even m) (j : ℕ) :
    dihedralRootSlope m j = (Real.tan (Real.pi * (j : ℝ) / (m : ℝ)))⁻¹ := by
  simp [dihedralRootSlope_def, hm]

theorem dihedralRootSlope_odd {m : ℕ} (hm : Odd m) (j : ℕ) :
    dihedralRootSlope m j = (Real.tan (Real.pi * ((j : ℝ) + 1 / 2) / (m : ℝ)))⁻¹ := by
  simp [dihedralRootSlope_def, Nat.not_even_iff_odd.mpr hm]

theorem dihedralRootSlope_pos_of_even {m j : ℕ} (hm : Even m) (hj1 : 1 ≤ j) (hj2 : j < m / 2) :
    0 < dihedralRootSlope m j := by
  rw [dihedralRootSlope_even hm, inv_pos]; obtain ⟨r, rfl⟩ := hm
  have hr_pos : 0 < r := by omega
  have hjr : (j : ℝ) < r := mod_cast (by omega : j < r)
  have hj_pos : (0 : ℝ) < j := by positivity
  have hm_pos : (0 : ℝ) < (r + r : ℕ) := by positivity
  refine Real.tan_pos_of_pos_of_lt_pi_div_two (by positivity) ?_
  rw [div_lt_div_iff₀ hm_pos (by norm_num : (0 : ℝ) < 2)]; push_cast; nlinarith [Real.pi_pos]

theorem dihedralRootSlope_pos_of_odd {m j : ℕ} (hm : Odd m) (hj : j < (m - 1) / 2) :
    0 < dihedralRootSlope m j := by
  rw [dihedralRootSlope_odd hm, inv_pos]; obtain ⟨r, rfl⟩ := hm
  have hjr : (j : ℝ) < r := mod_cast (by omega : j < r)
  have hm_pos : (0 : ℝ) < (2 * r + 1 : ℕ) := by positivity
  refine Real.tan_pos_of_pos_of_lt_pi_div_two (by positivity) ?_
  rw [div_lt_div_iff₀ hm_pos (by norm_num : (0 : ℝ) < 2)]; push_cast; nlinarith [Real.pi_pos]

private lemma inv_tan_strictAnti_of_Ioo {a b : ℝ} (ha0 : 0 < a) (hab : a < b)
    (hb : b < Real.pi / 2) : (Real.tan b)⁻¹ < (Real.tan a)⁻¹ := by
  have hta : 0 < Real.tan a := Real.tan_pos_of_pos_of_lt_pi_div_two ha0 (hab.trans hb)
  have hlt := Real.strictMonoOn_tan ⟨by linarith, hab.trans hb⟩ ⟨by linarith, hb⟩ hab
  exact inv_strictAntiOn hta (hta.trans hlt) hlt

/-- For even `m`, `j ↦ dihedralRootSlope m j` is strictly decreasing on `1 ≤ j < m / 2`. -/
theorem strictAntiOn_dihedralRootSlope_even {m : ℕ} (hm : Even m) :
    StrictAntiOn (dihedralRootSlope m) (Set.Ico 1 (m / 2)) := by
  intro j₁ hj₁ j₂ hj₂ hlt
  rw [dihedralRootSlope_even hm, dihedralRootSlope_even hm]; obtain ⟨r, rfl⟩ := hm
  have hr_pos : 0 < r := by have := hj₁.1; have := hj₁.2; omega
  have hm_pos : (0 : ℝ) < (r + r : ℕ) := by positivity
  have hj1_pos : (0 : ℝ) < j₁ := by have := hj₁.1; positivity
  have hj2_lt : (j₂ : ℝ) < r := mod_cast (by have := hj₂.2; omega : j₂ < r)
  refine inv_tan_strictAnti_of_Ioo (by positivity)
    (div_lt_div_of_pos_right (mul_lt_mul_of_pos_left (mod_cast hlt) Real.pi_pos) hm_pos) ?_
  rw [div_lt_div_iff₀ hm_pos (by norm_num : (0 : ℝ) < 2)]; push_cast; nlinarith [Real.pi_pos]

/-- For odd `m`, `j ↦ dihedralRootSlope m j` is strictly decreasing on `0 ≤ j < (m - 1) / 2`. -/
theorem strictAntiOn_dihedralRootSlope_odd {m : ℕ} (hm : Odd m) :
    StrictAntiOn (dihedralRootSlope m) (Set.Iio ((m - 1) / 2)) := by
  intro j₁ hj₁ j₂ hj₂ hlt
  rw [dihedralRootSlope_odd hm, dihedralRootSlope_odd hm]; obtain ⟨r, rfl⟩ := hm
  have hm_pos : (0 : ℝ) < (2 * r + 1 : ℕ) := by positivity
  have hj2_lt : (j₂ : ℝ) < r := mod_cast (by have : j₂ < (2 * r + 1 - 1) / 2 := hj₂; omega : j₂ < r)
  refine inv_tan_strictAnti_of_Ioo (by positivity)
    (div_lt_div_of_pos_right
      (mul_lt_mul_of_pos_left (by linarith [(mod_cast hlt : (j₁ : ℝ) < j₂)]) Real.pi_pos) hm_pos) ?_
  rw [div_lt_div_iff₀ hm_pos (by norm_num : (0 : ℝ) < 2)]; push_cast; nlinarith [Real.pi_pos]

@[simp] theorem dihedralRootSlope_four_one : dihedralRootSlope 4 1 = 1 := by
  rw [dihedralRootSlope_even (by decide)]; norm_num [Real.tan_pi_div_four]

@[simp] theorem dihedralRootSlope_three_zero : dihedralRootSlope 3 0 = Real.sqrt 3 := by
  rw [dihedralRootSlope_odd (by decide),
    show Real.pi * ((0 : ℕ) + 1 / 2) / ((3 : ℕ) : ℝ) = Real.pi / 6 by push_cast; ring,
    Real.tan_pi_div_six, one_div, inv_inv]

private lemma dihedral_poly_eval_eq_prod {d : ℕ} {c : ℝ} (hc0 : c ≠ 0) {P : Polynomial ℝ}
    (hP_deg : P.degree = (d : ℕ)) (hP_lead : P.leadingCoeff = c) {ι : Type*} (s : Finset ι)
    (u : ι → ℝ) (hu_pos : ∀ j ∈ s, 0 < u j) (hu_inj : Set.InjOn u s)
    (hd : 1 + 2 * s.card = d) (h0 : P.eval 0 = 0)
    (hroots : ∀ j ∈ s, P.eval (u j) = 0 ∧ P.eval (-u j) = 0) (z : ℝ) :
    P.eval z = c * z * ∏ j ∈ s, (z - u j) * (z + u j) := by
  have hP_natDeg : P.natDegree = d := Polynomial.natDegree_eq_of_degree_eq_some hP_deg
  let Q : Polynomial ℝ := Polynomial.C c⁻¹ * P
  have hQ_monic : Q.Monic := by
    rw [Polynomial.Monic, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C, hP_lead,
      inv_mul_cancel₀ hc0]
  let S : Finset ℝ := insert 0 (s.image u ∪ s.image (fun j ↦ -u j))
  have hdisj : Disjoint (s.image u) (s.image (fun j ↦ -u j)) :=
    Finset.disjoint_left.mpr fun _ h1 h2 ↦ by
      rcases Finset.mem_image.mp h1 with ⟨j₁, hj₁, rfl⟩
      rcases Finset.mem_image.mp h2 with ⟨j₂, hj₂, hneg⟩
      linarith [hu_pos j₁ hj₁, hu_pos j₂ hj₂]
  have h0_nmem : (0 : ℝ) ∉ s.image u ∪ s.image (fun j ↦ -u j) := by
    simp only [Finset.mem_union, Finset.mem_image, not_or, not_exists, not_and]
    exact ⟨fun j hj h ↦ (hu_pos j hj).ne' h, fun j hj h ↦ (hu_pos j hj).ne' (neg_eq_zero.mp h)⟩
  have hS_card : S.card = Q.natDegree := by
    rw [Finset.card_insert_of_notMem h0_nmem, Finset.card_union_of_disjoint hdisj,
      Finset.card_image_of_injOn hu_inj,
      Finset.card_image_of_injOn (fun j₁ hj₁ j₂ hj₂ h ↦ hu_inj hj₁ hj₂ (neg_inj.mp h)),
      Polynomial.natDegree_C_mul (inv_ne_zero hc0), hP_natDeg]; omega
  have hQ_roots : Q.roots = S.val := by
    refine Polynomial.roots_eq_of_degree_eq_card (fun a ha ↦ ?_)
      (by rw [Polynomial.degree_eq_natDegree hQ_monic.ne_zero, hS_card])
    have hPa : P.eval a = 0 := by
      rcases Finset.mem_insert.mp ha with rfl | ha'; · exact h0
      rcases Finset.mem_union.mp ha' with hp | hn
      · rcases Finset.mem_image.mp hp with ⟨j, hj, rfl⟩; exact (hroots j hj).1
      · rcases Finset.mem_image.mp hn with ⟨j, hj, rfl⟩; exact (hroots j hj).2
    simp [Q, hPa]
  have hQ_prod : Q = ∏ a ∈ S, (Polynomial.X - Polynomial.C a) :=
    Polynomial.eq_prod_X_sub_C_of_monic_of_roots_eq hQ_monic hS_card.symm (by simp [hQ_roots])
  have heval := congr_arg (Polynomial.eval z) (show P = Polynomial.C c *
      ∏ a ∈ S, (Polynomial.X - Polynomial.C a) by
    rw [← hQ_prod]; simp [Q, ← mul_assoc, ← Polynomial.C_mul, mul_inv_cancel₀ hc0])
  rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod, Finset.prod_insert h0_nmem,
    Finset.prod_union hdisj, Finset.prod_image hu_inj,
    Finset.prod_image (fun j₁ hj₁ j₂ hj₂ h ↦ hu_inj hj₁ hj₂ (neg_inj.mp h))] at heval
  simpa only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_zero, sub_neg_eq_add,
    ← Finset.prod_mul_distrib, mul_assoc] using heval

private lemma vec_cot_one_eq_smul {θ : ℝ} (hsin : Real.sin θ ≠ 0) :
    (WithLp.toLp 2 ![(Real.tan θ)⁻¹, 1] : E₂) = (Real.sin θ)⁻¹ • planarUnitVec θ ∧
    (WithLp.toLp 2 ![-(Real.tan θ)⁻¹, 1] : E₂) =
      (Real.sin θ)⁻¹ • planarUnitVec (Real.pi - θ) := by
  have hcot : (Real.tan θ)⁻¹ = Real.cos θ / Real.sin θ := by rw [Real.tan_eq_sin_div_cos, inv_div]
  refine ⟨?_, ?_⟩ <;> (ext i; fin_cases i)
  · change (Real.tan θ)⁻¹ = _ * Real.cos _; rw [hcot]; field_simp
  · change (1 : ℝ) = _ * Real.sin _; field_simp
  · change -(Real.tan θ)⁻¹ = _ * Real.cos _; rw [hcot, Real.cos_pi_sub]; field_simp
  · change (1 : ℝ) = _ * Real.sin _; rw [Real.sin_pi_sub]; field_simp

private lemma dihedralHarmonicProfile_slope_roots_even {m : ℕ} (hm : Even m)
    {j : ℕ} (hj1 : 1 ≤ j) (hj2 : j < m / 2) :
    dihedralHarmonicProfile m (WithLp.toLp 2 ![dihedralRootSlope m j, 1]) = 0 ∧
    dihedralHarmonicProfile m (WithLp.toLp 2 ![-dihedralRootSlope m j, 1]) = 0 := by
  obtain ⟨r, rfl⟩ := hm; have hrr : 0 < r + r := by omega
  have hr_ne : (r : ℝ) ≠ 0 := by exact_mod_cast (by omega : r ≠ 0)
  have hm_pos : (0 : ℝ) < (r + r : ℕ) := by positivity
  let θ : ℝ := Real.pi * (j : ℝ) / ((r + r : ℕ) : ℝ)
  have hjr : (j : ℝ) < r := mod_cast (by omega : j < r); have hj_pos : (0 : ℝ) < j := by positivity
  have hθpi : θ < Real.pi / 2 := by
    dsimp [θ]; rw [div_lt_div_iff₀ hm_pos (by norm_num : (0 : ℝ) < 2)]
    push_cast; nlinarith [Real.pi_pos]
  obtain ⟨hp, hm'⟩ := vec_cot_one_eq_smul (θ := θ)
    (Real.sin_pos_of_pos_of_lt_pi (by dsimp [θ]; positivity) (by linarith [Real.pi_pos])).ne'
  have hjle : j ≤ r + r := by omega
  rw [dihedralRootSlope_even ⟨r, rfl⟩]
  exact ⟨by rw [hp, dihedralHarmonicProfile_polar, ite_eq_left ⟨r, rfl⟩,
      show ((r + r : ℕ) : ℝ) * θ = (j : ℝ) * Real.pi by dsimp [θ]; field_simp [hm_pos.ne'],
      Real.sin_nat_mul_pi, mul_zero],
    by rw [hm', dihedralHarmonicProfile_polar, ite_eq_left ⟨r, rfl⟩,
      show ((r + r : ℕ) : ℝ) * (Real.pi - θ) = ((r + r - j : ℕ) : ℝ) * Real.pi by
        dsimp [θ]; push_cast [hjle]; field_simp [hr_ne],
      Real.sin_nat_mul_pi, mul_zero]⟩

private lemma dihedralHarmonicProfile_slope_roots_odd {m : ℕ} (hm : Odd m)
    {j : ℕ} (hj : j < (m - 1) / 2) :
    dihedralHarmonicProfile m (WithLp.toLp 2 ![dihedralRootSlope m j, 1]) = 0 ∧
    dihedralHarmonicProfile m (WithLp.toLp 2 ![-dihedralRootSlope m j, 1]) = 0 := by
  obtain ⟨r, rfl⟩ := hm; have hm_pos : (0 : ℝ) < (2 * r + 1 : ℕ) := by positivity
  let θ : ℝ := Real.pi * ((j : ℝ) + 1 / 2) / ((2 * r + 1 : ℕ) : ℝ)
  have hjr : (j : ℝ) < r := mod_cast (by omega : j < r)
  have hθpi : θ < Real.pi / 2 := by
    dsimp [θ]; rw [div_lt_div_iff₀ hm_pos (by norm_num : (0 : ℝ) < 2)]
    push_cast; nlinarith [Real.pi_pos]
  obtain ⟨hp, hm'⟩ := vec_cot_one_eq_smul (θ := θ)
    (Real.sin_pos_of_pos_of_lt_pi (by dsimp [θ]; positivity) (by linarith [Real.pi_pos])).ne'
  have hjle : j ≤ 2 * r := by omega
  rw [dihedralRootSlope_odd ⟨r, rfl⟩]
  exact ⟨by rw [hp, dihedralHarmonicProfile_polar, ite_eq_right (by simp : ¬ Even (2 * r + 1)),
      show ((2 * r + 1 : ℕ) : ℝ) * θ = (j : ℝ) * Real.pi + Real.pi / 2 by
        dsimp [θ]; field_simp [hm_pos.ne'],
      Real.cos_add_pi_div_two, Real.sin_nat_mul_pi, neg_zero, mul_zero],
    by rw [hm', dihedralHarmonicProfile_polar, ite_eq_right (by simp : ¬ Even (2 * r + 1)),
      show ((2 * r + 1 : ℕ) : ℝ) * (Real.pi - θ) = ((2 * r - j : ℕ) : ℝ) * Real.pi + Real.pi / 2 by
        dsimp [θ]; push_cast [hjle]; field_simp [hm_pos.ne']; ring,
      Real.cos_add_pi_div_two, Real.sin_nat_mul_pi, neg_zero, mul_zero]⟩

private lemma poly_deg_lead_of_split {d : ℕ} {c : ℝ} (hc0 : c ≠ 0) {P R : Polynomial ℝ}
    (hsplit : P = Polynomial.C c * Polynomial.X ^ d + R) (hR : R.degree < (d : WithBot ℕ)) :
    P.degree = (d : WithBot ℕ) ∧ P.leadingCoeff = c := by
  have hlead : (Polynomial.C c * Polynomial.X ^ d).degree = (d : WithBot ℕ) :=
    Polynomial.degree_C_mul_X_pow d hc0
  have hdeg : P.degree = (d : WithBot ℕ) := by
    rw [hsplit, add_comm, Polynomial.degree_add_eq_right_of_degree_lt (hlead ▸ hR), hlead]
  refine ⟨hdeg, ?_⟩
  rw [Polynomial.leadingCoeff, Polynomial.natDegree_eq_of_degree_eq_some hdeg, hsplit,
    Polynomial.coeff_add, Polynomial.coeff_C_mul_X_pow, ite_eq_left rfl,
    Polynomial.coeff_eq_zero_of_degree_lt hR, add_zero]

private lemma homogenize_profile_eq_prod {m k : ℕ} {c : ℝ} {s : Finset ℕ} {x : E₂}
    (hx1 : x 1 ≠ 0) (hm_eq : m = k + 1 + 2 * s.card)
    (hfac : dihedralHarmonicProfile m (WithLp.toLp 2 ![x 0 / x 1, 1]) =
      c * (x 0 / x 1) * ∏ j ∈ s,
        (x 0 / x 1 - dihedralRootSlope m j) * (x 0 / x 1 + dihedralRootSlope m j)) :
    dihedralHarmonicProfile m x = c * x 0 * x 1 ^ k *
      ∏ j ∈ s, (x 0 - dihedralRootSlope m j * x 1) * (x 0 + dihedralRootSlope m j * x 1) := by
  have hx_eq : x = x 1 • (WithLp.toLp 2 ![x 0 / x 1, 1] : E₂) := by
    ext i; fin_cases i <;> simp [mul_div_cancel₀ _ hx1]
  have hprod : x 1 ^ (2 * s.card) *
      ∏ j ∈ s, (x 0 / x 1 - dihedralRootSlope m j) * (x 0 / x 1 + dihedralRootSlope m j) =
      ∏ j ∈ s, (x 0 - dihedralRootSlope m j * x 1) * (x 0 + dihedralRootSlope m j * x 1) := by
    rw [show x 1 ^ (2 * s.card) = ∏ _j ∈ s, x 1 ^ 2 by simp [pow_mul, Finset.prod_const],
      ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun j _ ↦ by field_simp
  conv_lhs => rw [hx_eq, dihedralHarmonicProfile_smul, hfac]
  calc (x 1) ^ m * (c * (x 0 / x 1) * ∏ j ∈ s,
          (x 0 / x 1 - dihedralRootSlope m j) * (x 0 / x 1 + dihedralRootSlope m j))
      = c * (x 1 * (x 0 / x 1)) * x 1 ^ k * ((x 1) ^ (2 * s.card) * ∏ j ∈ s,
          (x 0 / x 1 - dihedralRootSlope m j) * (x 0 / x 1 + dihedralRootSlope m j)) := by
        rw [hm_eq, pow_add, pow_add, pow_one]; ring
    _ = _ := by rw [mul_div_cancel₀ _ hx1, hprod]

/-- Linear factorization of `dihedralHarmonicProfile m` for even `m ≥ 2`. -/
theorem dihedralHarmonicProfile_even_eq_prod {m : ℕ} (hm : 2 ≤ m) (heven : Even m) (x : E₂) :
    dihedralHarmonicProfile m x = (m : ℝ) * x 0 * x 1 *
      ∏ j ∈ Finset.Ico 1 (m / 2),
        (x 0 - dihedralRootSlope m j * x 1) * (x 0 + dihedralRootSlope m j * x 1) := by
  by_cases hx1 : x 1 = 0
  · rw [dihedralHarmonicProfile_def, ite_eq_left heven, hx1]; simp [← Complex.ofReal_pow]
  obtain ⟨r, hr⟩ := heven
  let P : Polynomial ℝ := ∑ j ∈ Finset.range (m / 2),
    Polynomial.C ((-1 : ℝ) ^ j * (m.choose (2 * j + 1) : ℝ)) * Polynomial.X ^ (m - 2 * j - 1)
  let R : Polynomial ℝ := ∑ j ∈ Finset.Ico 1 (m / 2),
    Polynomial.C ((-1 : ℝ) ^ j * (m.choose (2 * j + 1) : ℝ)) * Polynomial.X ^ (m - 2 * j - 1)
  obtain ⟨hP_deg, hP_lead⟩ := poly_deg_lead_of_split (d := m - 1) (c := (m : ℝ)) (P := P) (R := R)
    (by positivity)
    (by dsimp [P, R]; rw [show m / 2 = r by omega, Finset.sum_range_eq_add_Ico _ (by omega)]; simp)
    ((Polynomial.degree_sum_le _ _).trans_lt ((Finset.sup_lt_iff (by simp)).mpr fun j hj ↦
      (Polynomial.degree_C_mul_X_pow_le _ _).trans_lt (by
        rw [Finset.mem_Ico] at hj; exact_mod_cast (by omega : m - 2 * j - 1 < m - 1))))
  have heval_P : ∀ u, P.eval u = dihedralHarmonicProfile m (WithLp.toLp 2 ![u, 1]) := fun u ↦ by
    rw [dihedralHarmonicProfile_even_eq_sum ⟨r, hr⟩]; simp [P, Polynomial.eval_finsetSum]
  have hfac := dihedral_poly_eval_eq_prod (by positivity : (m : ℝ) ≠ 0) hP_deg hP_lead
    (Finset.Ico 1 (m / 2)) (dihedralRootSlope m)
    (fun j hj ↦ dihedralRootSlope_pos_of_even ⟨r, hr⟩ (Finset.mem_Ico.mp hj).1
      (Finset.mem_Ico.mp hj).2)
    (fun a ha b hb h ↦ (strictAntiOn_dihedralRootSlope_even ⟨r, hr⟩).injOn
      (Finset.mem_Ico.mp ha) (Finset.mem_Ico.mp hb) h)
    (by simp only [Nat.card_Ico]; omega)
    (by rw [heval_P, dihedralHarmonicProfile_even_eq_sum ⟨r, hr⟩]
        exact Finset.sum_eq_zero fun j hj ↦ by
          rw [Finset.mem_range] at hj; simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
          rw [show (0 : ℝ) ^ (m - 2 * j - 1) = 0 from zero_pow (by omega)]; ring)
    (fun j hj ↦ by
      rw [Finset.mem_Ico] at hj; rw [heval_P, heval_P]
      exact dihedralHarmonicProfile_slope_roots_even ⟨r, hr⟩ hj.1 hj.2) (x 0 / x 1)
  rw [heval_P] at hfac
  simpa only [pow_one] using homogenize_profile_eq_prod (k := 1) hx1
    (by simp only [Nat.card_Ico]; omega) hfac

/-- Linear factorization of `dihedralHarmonicProfile m` for odd `m ≥ 1`. -/
theorem dihedralHarmonicProfile_odd_eq_prod {m : ℕ} (hm : 1 ≤ m) (hodd : Odd m) (x : E₂) :
    dihedralHarmonicProfile m x = x 0 *
      ∏ j ∈ Finset.range ((m - 1) / 2),
        (x 0 - dihedralRootSlope m j * x 1) * (x 0 + dihedralRootSlope m j * x 1) := by
  by_cases hx1 : x 1 = 0
  · rw [dihedralHarmonicProfile_def, ite_eq_right (Nat.not_even_iff_odd.mpr hodd), hx1]
    simp only [Complex.ofReal_zero, mul_zero, add_zero, ← Complex.ofReal_pow, Complex.ofReal_re,
      sub_zero, Finset.prod_const, Finset.card_range, ← sq, ← pow_mul, ← pow_succ']
    congr 1; obtain ⟨r, rfl⟩ := hodd; omega
  obtain ⟨r, hr⟩ := hodd
  let P : Polynomial ℝ := ∑ j ∈ Finset.range ((m + 1) / 2),
    Polynomial.C ((-1 : ℝ) ^ j * (m.choose (2 * j) : ℝ)) * Polynomial.X ^ (m - 2 * j)
  let R : Polynomial ℝ := ∑ j ∈ Finset.Ico 1 ((m + 1) / 2),
    Polynomial.C ((-1 : ℝ) ^ j * (m.choose (2 * j) : ℝ)) * Polynomial.X ^ (m - 2 * j)
  obtain ⟨hP_deg, hP_lead⟩ := poly_deg_lead_of_split (d := m) (c := (1 : ℝ)) (P := P) (R := R)
    one_ne_zero
    (by dsimp [P, R]; rw [show (m + 1) / 2 = r + 1 by omega,
          Finset.sum_range_eq_add_Ico _ (by omega)]; simp)
    ((Polynomial.degree_sum_le _ _).trans_lt ((Finset.sup_lt_iff (by simp)).mpr fun j hj ↦
      (Polynomial.degree_C_mul_X_pow_le _ _).trans_lt (by
        rw [Finset.mem_Ico] at hj; exact_mod_cast (by omega : m - 2 * j < m))))
  have heval_P : ∀ u, P.eval u = dihedralHarmonicProfile m (WithLp.toLp 2 ![u, 1]) := fun u ↦ by
    rw [dihedralHarmonicProfile_odd_eq_sum ⟨r, hr⟩]; simp [P, Polynomial.eval_finsetSum]
  have hfac := dihedral_poly_eval_eq_prod one_ne_zero hP_deg hP_lead
    (Finset.range ((m - 1) / 2)) (dihedralRootSlope m)
    (fun j hj ↦ dihedralRootSlope_pos_of_odd ⟨r, hr⟩ (Finset.mem_range.mp hj))
    (fun a ha b hb h ↦ (strictAntiOn_dihedralRootSlope_odd ⟨r, hr⟩).injOn
      (Finset.mem_range.mp ha) (Finset.mem_range.mp hb) h)
    (by simp only [Finset.card_range]; omega)
    (by rw [heval_P, dihedralHarmonicProfile_odd_eq_sum ⟨r, hr⟩]
        exact Finset.sum_eq_zero fun j hj ↦ by
          rw [Finset.mem_range] at hj; simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
          rw [show (0 : ℝ) ^ (m - 2 * j) = 0 from zero_pow (by omega)]; ring)
    (fun j hj ↦ by
      rw [Finset.mem_range] at hj; rw [heval_P, heval_P]
      exact dihedralHarmonicProfile_slope_roots_odd ⟨r, hr⟩ hj) (x 0 / x 1)
  rw [heval_P] at hfac
  simpa only [one_mul, pow_zero, mul_one] using homogenize_profile_eq_prod (k := 0) hx1
    (by simp only [Finset.card_range]; omega) hfac

end RootSlopesAndFactorization

section LinearFactors

/-- The `j`-th linear factor (`j : Fin m`) in the linear factorization of
`dihedralHarmonicProfile m`: for `m` even, `0 ↦ x 0`, `1 ↦ x 1`, and `2k, 2k+1 ↦ x 0 ∓ u_{k,m} x 1`
(`1 ≤ k < m/2`); for `m` odd, `0 ↦ x 0` and `2k+1, 2k+2 ↦ x 0 ∓ u_{k,m} x 1` (`0 ≤ k < (m-1)/2`). -/
@[expose] def dihedralHarmonicFactor (m : ℕ) (j : Fin m) (x : E₂) : ℝ :=
  if Even m then
    if j.val = 0 then x 0 else if j.val = 1 then x 1
    else if Even j.val then x 0 - dihedralRootSlope m (j.val / 2) * x 1
    else x 0 + dihedralRootSlope m (j.val / 2) * x 1
  else
    if j.val = 0 then x 0
    else if Odd j.val then x 0 - dihedralRootSlope m ((j.val - 1) / 2) * x 1
    else x 0 + dihedralRootSlope m ((j.val - 1) / 2) * x 1

theorem dihedralHarmonicFactor_def (m : ℕ) (j : Fin m) (x : E₂) :
    dihedralHarmonicFactor m j x =
      if Even m then
        if j.val = 0 then x 0 else if j.val = 1 then x 1
        else if Even j.val then x 0 - dihedralRootSlope m (j.val / 2) * x 1
        else x 0 + dihedralRootSlope m (j.val / 2) * x 1
      else
        if j.val = 0 then x 0
        else if Odd j.val then x 0 - dihedralRootSlope m ((j.val - 1) / 2) * x 1
        else x 0 + dihedralRootSlope m ((j.val - 1) / 2) * x 1 := rfl

@[simp] theorem dihedralHarmonicFactor_zero {m : ℕ} (hm : 1 ≤ m) (x : E₂) :
    dihedralHarmonicFactor m ⟨0, hm⟩ x = x 0 := by
  by_cases he : Even m <;> simp [dihedralHarmonicFactor_def, he]

@[simp] theorem dihedralHarmonicFactor_one_of_even {m : ℕ} (hm : 2 ≤ m) (heven : Even m)
    (x : E₂) : dihedralHarmonicFactor m ⟨1, by omega⟩ x = x 1 := by
  simp [dihedralHarmonicFactor_def, heven]

theorem dihedralHarmonicFactor_two_mul_of_even {m k : ℕ} (heven : Even m) (hk1 : 1 ≤ k)
    (hk2 : 2 * k < m) (x : E₂) :
    dihedralHarmonicFactor m ⟨2 * k, hk2⟩ x = x 0 - dihedralRootSlope m k * x 1 := by
  simp [dihedralHarmonicFactor_def, heven, show 2 * k ≠ 0 by omega, show 2 * k ≠ 1 by omega,
    show (2 * k) / 2 = k by omega]

theorem dihedralHarmonicFactor_two_mul_add_one_of_even {m k : ℕ} (heven : Even m) (hk1 : 1 ≤ k)
    (hk2 : 2 * k + 1 < m) (x : E₂) :
    dihedralHarmonicFactor m ⟨2 * k + 1, hk2⟩ x = x 0 + dihedralRootSlope m k * x 1 := by
  have hne : ¬ Even (2 * k + 1) := by simp
  simp [dihedralHarmonicFactor_def, heven, show k ≠ 0 by omega, hne,
    show (2 * k + 1) / 2 = k by omega]

theorem dihedralHarmonicFactor_two_mul_add_one_of_odd {m k : ℕ} (hodd : Odd m)
    (hk : 2 * k + 1 < m) (x : E₂) :
    dihedralHarmonicFactor m ⟨2 * k + 1, hk⟩ x = x 0 - dihedralRootSlope m k * x 1 := by
  simp [dihedralHarmonicFactor_def, Nat.not_even_iff_odd.mpr hodd]

theorem dihedralHarmonicFactor_two_mul_add_two_of_odd {m k : ℕ} (hodd : Odd m)
    (hk : 2 * k + 2 < m) (x : E₂) :
    dihedralHarmonicFactor m ⟨2 * k + 2, hk⟩ x = x 0 + dihedralRootSlope m k * x 1 := by
  have hno : ¬ Odd (2 * k + 2) := by simp [show 2 * k + 2 = 2 * (k + 1) by omega]
  simp [dihedralHarmonicFactor_def, Nat.not_even_iff_odd.mpr hodd, hno,
    show (2 * k + 1) / 2 = k by omega]

/-- Every factor `dihedralHarmonicFactor m j` (`1 ≤ m`) is strictly positive on
`dihedralChamber m`. -/
theorem dihedralHarmonicFactor_pos_of_mem_dihedralChamber {m : ℕ} (hm : 1 ≤ m) (j : Fin m)
    {x : E₂} (hx : x ∈ dihedralChamber m) : 0 < dihedralHarmonicFactor m j x := by
  have hx0 : 0 < x 0 := coord_zero_pos_of_mem_dihedralChamber hm hx
  rw [dihedralHarmonicFactor_def]
  by_cases hev : Even m
  · have hm2 : 2 ≤ m := by obtain ⟨r, rfl⟩ := hev; omega
    obtain ⟨hx1, hx_ineq⟩ := (mem_dihedralChamber_even_iff hm2 hev).mp hx
    simp only [hev, ↓reduceIte]
    by_cases hj0 : j.val = 0; · simpa [hj0] using hx0
    by_cases hj1 : j.val = 1; · simpa [hj0, hj1] using hx1
    let k := j.val / 2; have hk1 : 1 ≤ k := by omega
    have hk2 : k < m / 2 := by obtain ⟨r, rfl⟩ := hev; omega
    have hslope_le : dihedralRootSlope m k ≤ dihedralRootSlope m 1 := by
      rcases eq_or_lt_of_le hk1 with heq | hlt; · rw [← heq]
      exact (strictAntiOn_dihedralRootSlope_even hev ⟨le_rfl, by omega⟩ ⟨hk1, hk2⟩ hlt).le
    have hsin1 : 0 < Real.sin (Real.pi / (m : ℝ)) := Real.sin_pos_of_pos_of_lt_pi
      (by positivity) (div_lt_self Real.pi_pos (mod_cast (by omega : 1 < m)))
    have hux : dihedralRootSlope m 1 * x 1 < x 0 := by
      rw [dihedralRootSlope_even hev, Nat.cast_one, mul_one, Real.tan_eq_sin_div_cos, inv_div,
        div_mul_eq_mul_div, div_lt_iff₀ hsin1]; linarith
    have hkx : dihedralRootSlope m k * x 1 < x 0 :=
      (mul_le_mul_of_nonneg_right hslope_le hx1.le).trans_lt hux
    split_ifs <;> linarith [mul_pos (dihedralRootSlope_pos_of_even hev hk1 hk2) hx1]
  · have hodd : Odd m := Nat.not_even_iff_odd.mp hev
    simp only [hev, ↓reduceIte]
    by_cases hj0 : j.val = 0; · simpa [hj0] using hx0
    have hm3 : 3 ≤ m := by obtain ⟨r, rfl⟩ := hodd; omega
    have hx_ineq := (mem_dihedralChamber_odd_iff hm3 hodd).mp hx
    let k := (j.val - 1) / 2
    have hk : k < (m - 1) / 2 := by
      obtain ⟨r, rfl⟩ := hodd; have hjlt := j.isLt; dsimp [k]; omega
    have hslope_le : dihedralRootSlope m k ≤ dihedralRootSlope m 0 := by
      rcases Nat.eq_zero_or_pos k with heq | hlt; · rw [heq]
      exact (strictAntiOn_dihedralRootSlope_odd hodd (Nat.lt_of_le_of_lt (Nat.zero_le k) hk)
        hk hlt).le
    have hsin0 : 0 < Real.sin (Real.pi / (2 * (m : ℝ))) := Real.sin_pos_of_pos_of_lt_pi
      (by positivity) (div_lt_self Real.pi_pos (mod_cast (by omega : 1 < 2 * m)))
    have hu0 : dihedralRootSlope m 0 * |x 1| < x 0 := by
      rw [dihedralRootSlope_odd hodd, Nat.cast_zero, zero_add, one_div,
        show Real.pi * 2⁻¹ / (m : ℝ) = Real.pi / (2 * (m : ℝ)) by ring,
        Real.tan_eq_sin_div_cos, inv_div, div_mul_eq_mul_div, div_lt_iff₀ hsin0]; linarith
    have hkx_abs : |dihedralRootSlope m k * x 1| < x 0 := by
      rw [abs_mul, abs_of_pos (dihedralRootSlope_pos_of_odd hodd hk)]
      exact (mul_le_mul_of_nonneg_right hslope_le (abs_nonneg _)).trans_lt hu0
    rcases abs_lt.mp hkx_abs with ⟨_, _⟩; split_ifs <;> linarith

private lemma prod_fin_two_mul (n : ℕ) (g : Fin (2 * n) → ℝ) :
    ∏ i : Fin (2 * n), g i =
      ∏ k : Fin n, g ⟨2 * k.val, by omega⟩ * g ⟨2 * k.val + 1, by omega⟩ := by
  let e : Fin n × Fin 2 ≃ Fin (2 * n) := finProdFinEquiv.trans (finCongr (mul_comm n 2))
  rw [← Fintype.prod_equiv e (fun p ↦ g ⟨2 * p.1.val + p.2.val, by omega⟩) g
    (fun p ↦ by congr 1; ext; simp [e, finProdFinEquiv]; omega), Fintype.prod_prod_type]
  exact Finset.prod_congr rfl fun k _ ↦ by rw [Fin.prod_univ_two]; rfl

/-- Product identity recovering `dihedralHarmonicProfile m` from `dihedralHarmonicFactor m j`. -/
theorem dihedralHarmonicProfile_eq_mul_prod_dihedralHarmonicFactor (m : ℕ) (x : E₂) :
    dihedralHarmonicProfile m x =
      (if Even m then (m : ℝ) else 1) * ∏ j : Fin m, dihedralHarmonicFactor m j x := by
  by_cases hm0 : m = 0; · subst hm0; simp
  have hm1 : 1 ≤ m := by omega
  by_cases hev : Even m
  · have hm2 : 2 ≤ m := by obtain ⟨r, rfl⟩ := hev; omega
    rw [ite_eq_left hev, dihedralHarmonicProfile_even_eq_prod hm2 hev]
    let r : ℕ := m / 2 - 1
    have hm_eq : m = (2 * r + 1) + 1 := by obtain ⟨k, rfl⟩ := hev; dsimp [r]; omega
    let g : Fin ((2 * r + 1) + 1) → ℝ := fun j ↦ dihedralHarmonicFactor m (Fin.cast hm_eq.symm j) x
    have hprod : ∏ j : Fin m, dihedralHarmonicFactor m j x = ∏ j : Fin ((2 * r + 1) + 1), g j :=
      Fintype.prod_equiv (finCongr hm_eq) _ _ fun _ ↦ rfl
    rw [hprod, Fin.prod_univ_succ, Fin.prod_univ_succ, prod_fin_two_mul r,
      show g 0 = x 0 from dihedralHarmonicFactor_zero hm1 x,
      show g (Fin.succ 0) = x 1 from dihedralHarmonicFactor_one_of_even hm2 hev x]
    have hpair : (∏ k : Fin r, g (Fin.succ (Fin.succ ⟨2 * k.val, by omega⟩)) *
          g (Fin.succ (Fin.succ ⟨2 * k.val + 1, by omega⟩))) =
        ∏ j ∈ Finset.Ico 1 (m / 2),
          (x 0 - dihedralRootSlope m j * x 1) * (x 0 + dihedralRootSlope m j * x 1) := by
      refine Finset.prod_bij (fun k _ ↦ k.val +
          1) (fun k _ ↦ Finset.mem_Ico.mpr ⟨by omega, by omega⟩)
        (fun a _ b _ h ↦ Fin.ext (by omega))
        (fun j hj ↦ ⟨⟨j - 1, by rw [Finset.mem_Ico] at hj; omega⟩, Finset.mem_univ _,
          by dsimp; rw [Finset.mem_Ico] at hj; omega⟩) (fun k _ ↦ ?_)
      change dihedralHarmonicFactor m (Fin.cast hm_eq.symm _) x *
        dihedralHarmonicFactor m (Fin.cast hm_eq.symm _) x = _
      rw [show Fin.cast hm_eq.symm (Fin.succ (Fin.succ ⟨2 * k.val, by omega⟩)) =
            ⟨2 * (k.val + 1), by omega⟩ from Fin.ext (by dsimp; omega),
        show Fin.cast hm_eq.symm (Fin.succ (Fin.succ ⟨2 * k.val + 1, by omega⟩)) =
            ⟨2 * (k.val + 1) + 1, by omega⟩ from Fin.ext (by dsimp; omega),
        dihedralHarmonicFactor_two_mul_of_even hev (by omega),
        dihedralHarmonicFactor_two_mul_add_one_of_even hev (by omega)]
    rw [hpair]; ring
  · have hodd : Odd m := Nat.not_even_iff_odd.mp hev
    rw [ite_eq_right hev, dihedralHarmonicProfile_odd_eq_prod hm1 hodd]
    let r : ℕ := (m - 1) / 2
    have hm_eq : m = 2 * r + 1 := by obtain ⟨k, rfl⟩ := hodd; dsimp [r]; omega
    let g : Fin (2 * r + 1) → ℝ := fun j ↦ dihedralHarmonicFactor m (Fin.cast hm_eq.symm j) x
    have hprod : ∏ j : Fin m, dihedralHarmonicFactor m j x = ∏ j : Fin (2 * r + 1), g j :=
      Fintype.prod_equiv (finCongr hm_eq) _ _ fun _ ↦ rfl
    rw [hprod, Fin.prod_univ_succ, prod_fin_two_mul r,
      show g 0 = x 0 from dihedralHarmonicFactor_zero hm1 x]
    have hpair : (∏ k : Fin r, g (Fin.succ ⟨2 * k.val, by omega⟩) *
          g (Fin.succ ⟨2 * k.val + 1, by omega⟩)) =
        ∏ j ∈ Finset.range ((m - 1) / 2),
          (x 0 - dihedralRootSlope m j * x 1) * (x 0 + dihedralRootSlope m j * x 1) := by
      refine Finset.prod_bij (fun k _ ↦ k.val) (fun k _ ↦ Finset.mem_range.mpr k.isLt)
        (fun a _ b _ h ↦ Fin.ext h)
        (fun j hj ↦ ⟨⟨j, Finset.mem_range.mp hj⟩, Finset.mem_univ _, rfl⟩) (fun k _ ↦ ?_)
      change dihedralHarmonicFactor m (Fin.cast hm_eq.symm _) x *
        dihedralHarmonicFactor m (Fin.cast hm_eq.symm _) x = _
      rw [show Fin.cast hm_eq.symm (Fin.succ ⟨2 * k.val, by omega⟩) = ⟨2 * k.val + 1, by omega⟩ from
          Fin.ext rfl,
        show Fin.cast hm_eq.symm (Fin.succ ⟨2 * k.val + 1, by omega⟩) =
            ⟨2 * k.val + 2, by omega⟩ from
          Fin.ext rfl,
        dihedralHarmonicFactor_two_mul_add_one_of_odd hodd,
        dihedralHarmonicFactor_two_mul_add_two_of_odd hodd]
    rw [hpair, one_mul]

end LinearFactors

end WeylChamber
