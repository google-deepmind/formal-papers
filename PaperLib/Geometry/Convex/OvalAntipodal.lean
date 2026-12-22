module

public import Mathlib.Algebra.Ring.Periodic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Set.Card
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.Instances.AddCircle.Defs

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.Topology.Order.IntermediateValue

/-!
# Chord Transversality and the Blaschke–Süss Theorem for Strictly Convex Ovals

This module develops two foundational results for tangent-angle parametrized smooth plane curves
$\gamma \colon \mathbb{R} \to \mathbb{R}^2$ satisfying
$\gamma'(u) = \rho(u)\,(\cos u, \sin u)$:

1. **Chord transversality**: for every angle $u \in \mathbb{R}$, the signed determinant of the
   antipodal chord $\gamma(u) - \gamma(u + \pi)$ against the unit tangent
   $e(u) = (\cos u, \sin u)$ equals $\int_0^\pi \rho(u + t)\sin t\,\mathrm{d}t$. When
   $\rho > 0$ (strictly convex ovals), this determinant is strictly positive and every antipodal
   chord $\gamma(u) - \gamma(u + \pi)$ is nonzero.
2. **Anti-periodic Fourier orthogonality and the Blaschke–Süss theorem**: any continuous
   $\pi$-anti-periodic function $g \colon \mathbb{R} \to \mathbb{R}$ orthogonal to $\cos$ and
   $\sin$ on $[0, 2\pi]$ satisfies $\int_a^{a+\pi} g(u)\sin(u - a)\,\mathrm{d}u = 0$ for every
   $a \in \mathbb{R}$, and consequently has at least three distinct zeros in
   $\mathbb{R} / \pi\mathbb{Z}$ (`AddCircle Real.pi`). Applying this criterion to
   $g(u) = \rho(u) - \rho(u + \pi)$ for a $2\pi$-periodic curve with $\gamma'(u) = \rho(u)e(u)$
   yields the classical Blaschke–Süss theorem (Blaschke 1916; Süss 1926; Laugwitz 1965):
   there are at least three distinct antipodal pairs in $\mathbb{R} / \pi\mathbb{Z}$ where
   $\rho(u) = \rho(u + \pi)$.
3. **Sharpness**: the smooth strictly convex oval with curvature radius
   $\rho(u) = 2 + \cos(3u)$ satisfies all hypotheses with $\rho > 0$ and attains exact equality
   with three antipodal pairs $\{\pi/6, \pi/2, 5\pi/6\} \subset \mathbb{R} / \pi\mathbb{Z}$.

## Main declarations

- `ConvexGeometry.oval_chord_det_eq_integral`, `ConvexGeometry.oval_chord_det_pos`,
  `ConvexGeometry.oval_chord_ne_zero`: exact integral formula, strict positivity, and
  nonvanishing of antipodal chords.
- `ConvexGeometry.oval_radius_periodic`, `ConvexGeometry.integral_oval_radius_mul_cos`,
  `ConvexGeometry.integral_oval_radius_mul_sin`: automatic $2\pi$-periodicity and first-harmonic
  vanishing of the curvature radius of a closed curve.
- `ConvexGeometry.integral_antiperiodic_mul_sin_sub_eq_zero`,
  `ConvexGeometry.three_zeros_of_antiperiodic_orthogonal`,
  `ConvexGeometry.three_le_card_toFinset_of_antiperiodic_orthogonal`,
  `ConvexGeometry.three_le_encard_zeros_of_antiperiodic_orthogonal`: half-period sine
  orthogonality and the three-zero theorem for $\pi$-anti-periodic functions.
- `ConvexGeometry.three_antipodal_pairs_of_oval`,
  `ConvexGeometry.three_le_card_toFinset_antipodal_pairs_of_oval`,
  `ConvexGeometry.three_le_encard_antipodal_pairs_of_oval`: the Blaschke–Süss theorem for
  closed tangent-angle parametrized curves.
- `ConvexGeometry.trefoilOvalRadius`, `ConvexGeometry.trefoilOvalCurve`,
  `ConvexGeometry.trefoilOvalRadius_antipodal_ncard_eq_three`: strictly convex $3$-fold oval
  showing sharpness of the lower bound $3$.

## References

* Michał Zwierzyński, *Singularities of the Wigner Caustic and the Centre Symmetry Set of
  Frontal Curves in the Euclidean Plane*, arXiv:2609.14653 (2026) (source licensed under CC BY
  4.0).
-/

public section

open Set Real

namespace ConvexGeometry

/-! ### 1. Chord Transversality and First-Harmonic Vanishing -/

private lemma hasDerivAt_coord_zero {γ : ℝ → EuclideanSpace ℝ (Fin 2)} {ρ : ℝ → ℝ}
    (hγ_deriv : ∀ u, HasDerivAt γ (ρ u • WithLp.toLp 2 ![Real.cos u, Real.sin u]) u) (u : ℝ) :
    HasDerivAt (fun s ↦ γ s 0) (ρ u * Real.cos u) u := by
  have h := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt.comp_hasDerivAt u (hγ_deriv u)
  simpa [Function.comp_def] using h

private lemma hasDerivAt_coord_one {γ : ℝ → EuclideanSpace ℝ (Fin 2)} {ρ : ℝ → ℝ}
    (hγ_deriv : ∀ u, HasDerivAt γ (ρ u • WithLp.toLp 2 ![Real.cos u, Real.sin u]) u) (u : ℝ) :
    HasDerivAt (fun s ↦ γ s 1) (ρ u * Real.sin u) u := by
  have h := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivAt.comp_hasDerivAt u (hγ_deriv u)
  simpa [Function.comp_def] using h

/-- Integral representation of the signed determinant between the antipodal chord
$\gamma(u) - \gamma(u + \pi)$ and the unit tangent $(\cos u, \sin u)$ for any curve satisfying
$\gamma'(s) = \rho(s)(\cos s, \sin s)$ with continuous $\rho$. -/
theorem oval_chord_det_eq_integral {γ : ℝ → EuclideanSpace ℝ (Fin 2)} {ρ : ℝ → ℝ}
    (hγ_deriv : ∀ u, HasDerivAt γ (ρ u • WithLp.toLp 2 ![Real.cos u, Real.sin u]) u)
    (hρ_cont : Continuous ρ) (u : ℝ) :
    (γ u - γ (u + Real.pi)) 0 * Real.sin u - (γ u - γ (u + Real.pi)) 1 * Real.cos u =
      ∫ t in (0 : ℝ)..Real.pi, ρ (u + t) * Real.sin t := by
  let f : ℝ → ℝ := fun s ↦ γ s 0 * Real.sin u - γ s 1 * Real.cos u
  have hf_deriv : ∀ s, HasDerivAt f (-(ρ s * Real.sin (s - u))) s := by
    intro s
    have h0 := (hasDerivAt_coord_zero hγ_deriv s).mul_const (Real.sin u)
    have h1 := (hasDerivAt_coord_one hγ_deriv s).mul_const (Real.cos u)
    convert h0.sub h1 using 1
    rw [Real.sin_sub]
    ring
  have hf_int : IntervalIntegrable (fun s ↦ -(ρ s * Real.sin (s - u))) MeasureTheory.volume
      u (u + Real.pi) :=
    ((hρ_cont.mul (Real.continuous_sin.comp
      (continuous_id.sub continuous_const))).neg).intervalIntegrable u (u + Real.pi)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hf_deriv s) hf_int
  have hneg : ∫ s in u..(u + Real.pi), ρ s * Real.sin (s - u) = f u - f (u + Real.pi) := by
    rw [intervalIntegral.integral_neg] at hftc
    linarith
  have hsub : ∫ t in (0 : ℝ)..Real.pi, ρ (u + t) * Real.sin t =
      ∫ s in u..(u + Real.pi), ρ s * Real.sin (s - u) := by
    have h := intervalIntegral.integral_comp_add_left (fun s ↦ ρ s * Real.sin (s - u)) u
      (a := (0 : ℝ)) (b := Real.pi)
    simpa [add_sub_cancel_left] using h
  rw [hsub, hneg]
  change (γ u 0 - γ (u + Real.pi) 0) * Real.sin u -
      (γ u 1 - γ (u + Real.pi) 1) * Real.cos u =
    (γ u 0 * Real.sin u - γ u 1 * Real.cos u) -
      (γ (u + Real.pi) 0 * Real.sin u - γ (u + Real.pi) 1 * Real.cos u)
  ring

/-- For a strictly convex curve with $\gamma'(u) = \rho(u)(\cos u, \sin u)$ and continuous
$\rho > 0$, the antipodal chord $\gamma(u) - \gamma(u + \pi)$ is strictly transverse to the
tangent direction $(\cos u, \sin u)$. -/
theorem oval_chord_det_pos {γ : ℝ → EuclideanSpace ℝ (Fin 2)} {ρ : ℝ → ℝ}
    (hγ_deriv : ∀ u, HasDerivAt γ (ρ u • WithLp.toLp 2 ![Real.cos u, Real.sin u]) u)
    (hρ_cont : Continuous ρ) (hρ_pos : ∀ u, 0 < ρ u) (u : ℝ) :
    0 < (γ u - γ (u + Real.pi)) 0 * Real.sin u - (γ u - γ (u + Real.pi)) 1 * Real.cos u := by
  rw [oval_chord_det_eq_integral hγ_deriv hρ_cont u]
  apply intervalIntegral.intervalIntegral_pos_of_pos_on
  · exact ((hρ_cont.comp (continuous_const.add continuous_id)).mul
      Real.continuous_sin).intervalIntegrable 0 Real.pi
  · intro t ht
    exact mul_pos (hρ_pos (u + t)) (Real.sin_pos_of_pos_of_lt_pi ht.1 ht.2)
  · exact Real.pi_pos

/-- For a strictly convex curve with $\gamma'(u) = \rho(u)(\cos u, \sin u)$ and continuous
$\rho > 0$, opposite tangent points $\gamma(u)$ and $\gamma(u + \pi)$ are always distinct. -/
theorem oval_chord_ne_zero {γ : ℝ → EuclideanSpace ℝ (Fin 2)} {ρ : ℝ → ℝ}
    (hγ_deriv : ∀ u, HasDerivAt γ (ρ u • WithLp.toLp 2 ![Real.cos u, Real.sin u]) u)
    (hρ_cont : Continuous ρ) (hρ_pos : ∀ u, 0 < ρ u) (u : ℝ) :
    γ u - γ (u + Real.pi) ≠ 0 := by
  intro hzero
  have hpos := oval_chord_det_pos hγ_deriv hρ_cont hρ_pos u
  rw [hzero] at hpos
  simp at hpos

/-- If $\gamma$ is $2\pi$-periodic and $\gamma'(u) = \rho(u)(\cos u, \sin u)$, then the radius
of curvature $\rho$ is automatically $2\pi$-periodic. -/
theorem oval_radius_periodic {γ : ℝ → EuclideanSpace ℝ (Fin 2)} {ρ : ℝ → ℝ}
    (hγ_per : Function.Periodic γ (2 * Real.pi))
    (hγ_deriv : ∀ u, HasDerivAt γ (ρ u • WithLp.toLp 2 ![Real.cos u, Real.sin u]) u) :
    Function.Periodic ρ (2 * Real.pi) := by
  intro u
  have h0 : HasDerivAt (fun s ↦ γ s 0) (ρ (u + 2 * Real.pi) * Real.cos u) u := by
    have hc := (hasDerivAt_coord_zero hγ_deriv (u + 2 * Real.pi)).comp u
      ((hasDerivAt_id u).add_const (2 * Real.pi))
    have hc' : HasDerivAt (fun s ↦ γ (s + 2 * Real.pi) 0)
        (ρ (u + 2 * Real.pi) * Real.cos u) u := by
      simpa [Function.comp_def, Real.cos_add_two_pi, mul_one] using hc
    have hshift0 : (fun s ↦ γ (s + 2 * Real.pi) 0) = fun s ↦ γ s 0 :=
      funext fun s ↦ by rw [hγ_per s]
    rwa [hshift0] at hc'
  have h1 : HasDerivAt (fun s ↦ γ s 1) (ρ (u + 2 * Real.pi) * Real.sin u) u := by
    have hs := (hasDerivAt_coord_one hγ_deriv (u + 2 * Real.pi)).comp u
      ((hasDerivAt_id u).add_const (2 * Real.pi))
    have hs' : HasDerivAt (fun s ↦ γ (s + 2 * Real.pi) 1)
        (ρ (u + 2 * Real.pi) * Real.sin u) u := by
      simpa [Function.comp_def, Real.sin_add_two_pi, mul_one] using hs
    have hshift1 : (fun s ↦ γ (s + 2 * Real.pi) 1) = fun s ↦ γ s 1 :=
      funext fun s ↦ by rw [hγ_per s]
    rwa [hshift1] at hs'
  have heq0 := h0.unique (hasDerivAt_coord_zero hγ_deriv u)
  have heq1 := h1.unique (hasDerivAt_coord_one hγ_deriv u)
  have hcs := Real.cos_sq_add_sin_sq u
  calc ρ (u + 2 * Real.pi)
      = ρ (u + 2 * Real.pi) * (Real.cos u ^ 2 + Real.sin u ^ 2) := by rw [hcs, mul_one]
    _ = (ρ (u + 2 * Real.pi) * Real.cos u) * Real.cos u +
          (ρ (u + 2 * Real.pi) * Real.sin u) * Real.sin u := by ring
    _ = (ρ u * Real.cos u) * Real.cos u + (ρ u * Real.sin u) * Real.sin u := by rw [heq0, heq1]
    _ = ρ u * (Real.cos u ^ 2 + Real.sin u ^ 2) := by ring
    _ = ρ u := by rw [hcs, mul_one]

/-- Closure of a $2\pi$-periodic curve with $\gamma'(u) = \rho(u)(\cos u, \sin u)$ forces the
cosine first harmonic of $\rho$ to vanish. -/
theorem integral_oval_radius_mul_cos {γ : ℝ → EuclideanSpace ℝ (Fin 2)} {ρ : ℝ → ℝ}
    (hγ_per : Function.Periodic γ (2 * Real.pi))
    (hγ_deriv : ∀ u, HasDerivAt γ (ρ u • WithLp.toLp 2 ![Real.cos u, Real.sin u]) u)
    (hρ_cont : Continuous ρ) :
    ∫ u in (0 : ℝ)..(2 * Real.pi), ρ u * Real.cos u = 0 := by
  have hint : IntervalIntegrable (fun u ↦ ρ u * Real.cos u) MeasureTheory.volume
      0 (2 * Real.pi) :=
    (hρ_cont.mul Real.continuous_cos).intervalIntegrable 0 (2 * Real.pi)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun s _ ↦ hasDerivAt_coord_zero hγ_deriv s) hint]
  have h0 := hγ_per 0
  rw [zero_add] at h0
  simp [h0]

/-- Closure of a $2\pi$-periodic curve with $\gamma'(u) = \rho(u)(\cos u, \sin u)$ forces the
sine first harmonic of $\rho$ to vanish. -/
theorem integral_oval_radius_mul_sin {γ : ℝ → EuclideanSpace ℝ (Fin 2)} {ρ : ℝ → ℝ}
    (hγ_per : Function.Periodic γ (2 * Real.pi))
    (hγ_deriv : ∀ u, HasDerivAt γ (ρ u • WithLp.toLp 2 ![Real.cos u, Real.sin u]) u)
    (hρ_cont : Continuous ρ) :
    ∫ u in (0 : ℝ)..(2 * Real.pi), ρ u * Real.sin u = 0 := by
  have hint : IntervalIntegrable (fun u ↦ ρ u * Real.sin u) MeasureTheory.volume
      0 (2 * Real.pi) :=
    (hρ_cont.mul Real.continuous_sin).intervalIntegrable 0 (2 * Real.pi)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun s _ ↦ hasDerivAt_coord_one hγ_deriv s) hint]
  have h0 := hγ_per 0
  rw [zero_add] at h0
  simp [h0]

/-! ### 2. Anti-Periodic Orthogonality and Three-Zero Theorem -/

/-- If $g \colon \mathbb{R} \to \mathbb{R}$ is continuous, $\pi$-anti-periodic, and orthogonal to
$\cos$ and $\sin$ on $[0, 2\pi]$, then $\int_a^{a+\pi} g(u)\sin(u - a)\,\mathrm{d}u = 0$ for
every $a \in \mathbb{R}$. -/
theorem integral_antiperiodic_mul_sin_sub_eq_zero {g : ℝ → ℝ} (hg_cont : Continuous g)
    (hg_anti : Function.Antiperiodic g Real.pi)
    (hcos : ∫ u in (0 : ℝ)..(2 * Real.pi), g u * Real.cos u = 0)
    (hsin : ∫ u in (0 : ℝ)..(2 * Real.pi), g u * Real.sin u = 0) (a : ℝ) :
    ∫ u in a..(a + Real.pi), g u * Real.sin (u - a) = 0 := by
  have hper : Function.Periodic (fun u ↦ g u * Real.sin (u - a)) Real.pi := by
    intro u
    dsimp only
    rw [hg_anti u, show u + Real.pi - a = (u - a) + Real.pi by ring, Real.sin_add_pi]
    ring
  have hf_cont : Continuous (fun u ↦ g u * Real.sin (u - a)) :=
    hg_cont.mul (Real.continuous_sin.comp (continuous_id.sub continuous_const))
  have hfull : ∫ u in (0 : ℝ)..(2 * Real.pi), g u * Real.sin (u - a) = 0 := by
    have hsplit : (fun u ↦ g u * Real.sin (u - a)) =
        fun u ↦ Real.cos a * (g u * Real.sin u) - Real.sin a * (g u * Real.cos u) := by
      funext u
      rw [Real.sin_sub]
      ring
    have hi1 : IntervalIntegrable (fun u ↦ Real.cos a * (g u * Real.sin u))
        MeasureTheory.volume 0 (2 * Real.pi) :=
      (continuous_const.mul (hg_cont.mul Real.continuous_sin)).intervalIntegrable _ _
    have hi2 : IntervalIntegrable (fun u ↦ Real.sin a * (g u * Real.cos u))
        MeasureTheory.volume 0 (2 * Real.pi) :=
      (continuous_const.mul (hg_cont.mul Real.continuous_cos)).intervalIntegrable _ _
    rw [hsplit, intervalIntegral.integral_sub hi1 hi2,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, hsin, hcos]
    ring
  have hadd1 : IntervalIntegrable (fun u ↦ g u * Real.sin (u - a))
      MeasureTheory.volume 0 Real.pi := hf_cont.intervalIntegrable 0 Real.pi
  have hadd2 : IntervalIntegrable (fun u ↦ g u * Real.sin (u - a))
      MeasureTheory.volume Real.pi (2 * Real.pi) :=
    hf_cont.intervalIntegrable Real.pi (2 * Real.pi)
  have hadd := intervalIntegral.integral_add_adjacent_intervals hadd1 hadd2
  have h2 : ∫ u in Real.pi..(2 * Real.pi), g u * Real.sin (u - a) =
      ∫ u in (0 : ℝ)..Real.pi, g u * Real.sin (u - a) := by
    simpa [two_mul, zero_add] using hper.intervalIntegral_add_eq Real.pi 0
  have ha : ∫ u in a..(a + Real.pi), g u * Real.sin (u - a) =
      ∫ u in (0 : ℝ)..Real.pi, g u * Real.sin (u - a) := by
    simpa [zero_add] using hper.intervalIntegral_add_eq a 0
  linarith

private lemma antiperiodic_zsmul_eq_zero_iff {g : ℝ → ℝ}
    (hg_anti : Function.Antiperiodic g Real.pi) (u : ℝ) (k : ℤ) :
    g (u + k • Real.pi) = 0 ↔ g u = 0 := by
  induction k using Int.induction_on with
  | zero => simp
  | succ n ih =>
    have hstep : u + ((n : ℤ) + 1) • Real.pi = (u + (n : ℤ) • Real.pi) + Real.pi := by
      simp [add_smul, add_assoc]
    rw [hstep, hg_anti, neg_eq_zero, ih]
  | pred n ih =>
    have hstep : u + (-(n : ℤ)) • Real.pi = (u + (-(n : ℤ) - 1) • Real.pi) + Real.pi := by
      simp [sub_smul, add_assoc]
    have hneg : g (u + (-(n : ℤ)) • Real.pi) = -g (u + (-(n : ℤ) - 1) • Real.pi) := by
      rw [hstep, hg_anti]
    rw [← ih, hneg, neg_eq_zero]

private lemma mem_zeroSet_iff {g : ℝ → ℝ} (hg_anti : Function.Antiperiodic g Real.pi) (u : ℝ) :
    (u : AddCircle Real.pi) ∈
      {q : AddCircle Real.pi | ∃ v : ℝ, (v : AddCircle Real.pi) = q ∧ g v = 0} ↔ g u = 0 := by
  constructor
  · rintro ⟨v, hv, hgv⟩
    have hsub : -v + u ∈ AddSubgroup.zmultiples Real.pi :=
      QuotientAddGroup.eq.mp hv
    rcases AddSubgroup.mem_zmultiples_iff.mp hsub with ⟨k, hk⟩
    have hu : u = v + k • Real.pi := by linarith
    rw [hu, antiperiodic_zsmul_eq_zero_iff hg_anti]
    exact hgv
  · intro hu
    exact ⟨u, rfl, hu⟩

private lemma exists_rep_mem_Ico (a : ℝ) (q : AddCircle Real.pi) :
    ∃ x ∈ Ico a (a + Real.pi), (x : AddCircle Real.pi) = q := by
  rcases Quotient.exists_rep q with ⟨v, rfl⟩
  let k : ℤ := ⌊(v - a) / Real.pi⌋
  refine ⟨v - k • Real.pi, ?_, ?_⟩
  · have hpi := Real.pi_pos
    have hle : (k : ℝ) ≤ (v - a) / Real.pi := Int.floor_le _
    have hlt : (v - a) / Real.pi < (k : ℝ) + 1 := Int.lt_floor_add_one _
    rw [le_div_iff₀ hpi] at hle
    rw [div_lt_iff₀ hpi] at hlt
    simp only [mem_Ico, zsmul_eq_mul]
    constructor <;> linarith
  · symm
    refine QuotientAddGroup.eq.mpr ?_
    rw [AddSubgroup.mem_zmultiples_iff]
    refine ⟨-k, ?_⟩
    simp [zsmul_eq_mul]
    ring

private lemma coe_addCircle_ne_of_Ioo {a b : ℝ} (hab : a < b) (hba : b < a + Real.pi) :
    (a : AddCircle Real.pi) ≠ (b : AddCircle Real.pi) := by
  intro heq
  rcases AddSubgroup.mem_zmultiples_iff.mp (QuotientAddGroup.eq.mp heq) with ⟨k, hk⟩
  have hpi := Real.pi_pos
  have hk0 : (0 : ℝ) < (k : ℝ) := by
    have : 0 < (k : ℝ) * Real.pi := by linarith [hk, zsmul_eq_mul Real.pi k]
    nlinarith
  have hk1 : (k : ℝ) < 1 := by
    have : (k : ℝ) * Real.pi < Real.pi := by linarith [hk, zsmul_eq_mul Real.pi k]
    nlinarith
  have hk_ge : (1 : ℤ) ≤ k := Int.cast_pos.mp hk0
  have : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk_ge
  linarith

private lemma exists_sign_on_Ioo {g : ℝ → ℝ} (hg_cont : Continuous g) {c d : ℝ} (hcd : c < d)
    (hne : ∀ u ∈ Ioo c d, g u ≠ 0) :
    ∃ s : ℝ, (s = 1 ∨ s = -1) ∧ ∀ u ∈ Ioo c d, 0 < s * g u := by
  let m : ℝ := (c + d) / 2
  have hm : m ∈ Ioo c d := ⟨by dsimp only [m]; linarith, by dsimp only [m]; linarith⟩
  have hm_ne : g m ≠ 0 := hne m hm
  rcases lt_or_gt_of_ne hm_ne with hneg | hpos
  · refine ⟨-1, Or.inr rfl, fun u hu ↦ ?_⟩
    by_contra hle
    have hgu : 0 < g u := lt_of_le_of_ne (by linarith) (hne u hu).symm
    have h0 : (0 : ℝ) ∈ uIcc (g m) (g u) := by
      rw [uIcc_of_le (le_of_lt (hneg.trans hgu))]
      exact ⟨le_of_lt hneg, le_of_lt hgu⟩
    rcases intermediate_value_uIcc hg_cont.continuousOn h0 with ⟨y, hy, hgy⟩
    have hy_mem : y ∈ Ioo c d := ordConnected_Ioo.uIcc_subset hm hu hy
    exact hne y hy_mem hgy
  · refine ⟨1, Or.inl rfl, fun u hu ↦ ?_⟩
    by_contra hle
    have hgu : g u < 0 := lt_of_le_of_ne (by linarith) (hne u hu)
    have h0 : (0 : ℝ) ∈ uIcc (g u) (g m) := by
      rw [uIcc_of_le (le_of_lt (hgu.trans hpos))]
      exact ⟨le_of_lt hgu, le_of_lt hpos⟩
    rcases intermediate_value_uIcc hg_cont.continuousOn h0 with ⟨y, hy, hgy⟩
    have hy_mem : y ∈ Ioo c d := ordConnected_Ioo.uIcc_subset hu hm hy
    exact hne y hy_mem hgy

private lemma integral_mul_sin_sub_ne_zero_of_nonneg_of_pos {g : ℝ → ℝ} (hg_cont : Continuous g)
    (a s : ℝ) (hnonneg : ∀ u ∈ Icc a (a + Real.pi), 0 ≤ s * g u * Real.sin (u - a))
    {x₀ : ℝ} (hx₀ : x₀ ∈ Icc a (a + Real.pi)) (hpos : 0 < s * g x₀ * Real.sin (x₀ - a)) :
    ∫ u in a..(a + Real.pi), g u * Real.sin (u - a) ≠ 0 := by
  intro hzero
  have hf_cont : Continuous (fun u ↦ s * g u * Real.sin (u - a)) :=
    (continuous_const.mul hg_cont).mul
      (Real.continuous_sin.comp (continuous_id.sub continuous_const))
  have hint_pos : 0 < ∫ u in a..(a + Real.pi), s * g u * Real.sin (u - a) :=
    intervalIntegral.integral_pos (by linarith [Real.pi_pos]) hf_cont.continuousOn
      (fun u hu ↦ hnonneg u (Ioc_subset_Icc_self hu)) ⟨x₀, hx₀, hpos⟩
  have hrew : (fun u ↦ s * g u * Real.sin (u - a)) = fun u ↦ s * (g u * Real.sin (u - a)) := by
    funext u; ring
  rw [hrew, intervalIntegral.integral_const_mul, hzero, mul_zero] at hint_pos
  exact lt_irrefl 0 hint_pos

/-- **Three-zero theorem for $\pi$-anti-periodic functions**: if
$g \colon \mathbb{R} \to \mathbb{R}$ is continuous, $\pi$-anti-periodic, orthogonal to $\cos$ and
$\sin$ on $[0, 2\pi]$, and its zero set in $\mathbb{R} / \pi\mathbb{Z}$ is finite, then it has at
least $3$ distinct zeros modulo $\pi$. -/
theorem three_zeros_of_antiperiodic_orthogonal {g : ℝ → ℝ} (hg_cont : Continuous g)
    (hg_anti : Function.Antiperiodic g Real.pi)
    (hcos : ∫ u in (0 : ℝ)..(2 * Real.pi), g u * Real.cos u = 0)
    (hsin : ∫ u in (0 : ℝ)..(2 * Real.pi), g u * Real.sin u = 0)
    (hS : {q : AddCircle Real.pi | ∃ u : ℝ, (u : AddCircle Real.pi) = q ∧ g u = 0}.Finite) :
    3 ≤ {q : AddCircle Real.pi | ∃ u : ℝ, (u : AddCircle Real.pi) = q ∧ g u = 0}.ncard := by
  set S : Set (AddCircle Real.pi) :=
    {q : AddCircle Real.pi | ∃ u : ℝ, (u : AddCircle Real.pi) = q ∧ g u = 0}
  have horth := integral_antiperiodic_mul_sin_sub_eq_zero hg_cont hg_anti hcos hsin
  by_contra hlt
  have hle2 : S.ncard ≤ 2 := by omega
  rcases (by omega : S.ncard = 0 ∨ S.ncard = 1 ∨ S.ncard = 2) with h0 | h1 | h2
  · have hempty : S = ∅ := (Set.ncard_eq_zero hS).mp h0
    have hne : ∀ u : ℝ, g u ≠ 0 := by
      intro u hu
      have hmem : (u : AddCircle Real.pi) ∈ S := (mem_zeroSet_iff hg_anti u).mpr hu
      rw [hempty] at hmem
      exact hmem
    have hpi_val : g Real.pi = -g 0 := by
      simpa using hg_anti 0
    have h0_mem : (0 : ℝ) ∈ uIcc (g 0) (g Real.pi) := by
      rw [hpi_val]
      rcases lt_or_gt_of_ne (hne 0) with hneg | hpos
      · rw [uIcc_of_le (by linarith)]
        exact ⟨le_of_lt hneg, by linarith⟩
      · rw [uIcc_of_ge (by linarith)]
        exact ⟨by linarith, le_of_lt hpos⟩
    rcases intermediate_value_uIcc hg_cont.continuousOn h0_mem with ⟨u, _, hgu⟩
    exact hne u hgu
  · rcases Set.ncard_eq_one.mp h1 with ⟨q₀, hSq⟩
    rcases Quotient.exists_rep q₀ with ⟨a, rfl⟩
    have hne : ∀ u ∈ Ioo a (a + Real.pi), g u ≠ 0 := by
      intro u hu hgu
      have hmem : (u : AddCircle Real.pi) ∈ S := (mem_zeroSet_iff hg_anti u).mpr hgu
      rw [hSq, mem_singleton_iff] at hmem
      exact coe_addCircle_ne_of_Ioo hu.1 hu.2 hmem.symm
    rcases exists_sign_on_Ioo hg_cont (by linarith [Real.pi_pos]) hne with ⟨s, _, hs⟩
    have hnonneg : ∀ u ∈ Icc a (a + Real.pi), 0 ≤ s * g u * Real.sin (u - a) := by
      intro u hu
      rcases eq_or_lt_of_le hu.1 with rfl | hgt
      · simp
      · rcases eq_or_lt_of_le hu.2 with rfl | hlt'
        · simp [add_sub_cancel_left]
        · exact le_of_lt (mul_pos (hs u ⟨hgt, hlt'⟩)
            (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)))
    have hmid_mem : a + Real.pi / 2 ∈ Ioo a (a + Real.pi) :=
      ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
    have hmid_pos : 0 < s * g (a + Real.pi / 2) * Real.sin (a + Real.pi / 2 - a) :=
      mul_pos (hs _ hmid_mem) (by simp [add_sub_cancel_left])
    exact integral_mul_sin_sub_ne_zero_of_nonneg_of_pos hg_cont a s hnonneg
      (Ioo_subset_Icc_self hmid_mem) hmid_pos (horth a)
  · rcases Set.ncard_eq_two.mp h2 with ⟨q₁, q₂, hqne, hSq⟩
    rcases Quotient.exists_rep q₁ with ⟨a, rfl⟩
    rcases exists_rep_mem_Ico a q₂ with ⟨b, hb_mem, rfl⟩
    have hab : a < b := lt_of_le_of_ne hb_mem.1 (fun h ↦ hqne (by rw [h]))
    have hba : b < a + Real.pi := hb_mem.2
    have hga : g a = 0 :=
      (mem_zeroSet_iff hg_anti a).mp (show (a : AddCircle Real.pi) ∈ S by rw [hSq]; simp)
    have hgb : g b = 0 :=
      (mem_zeroSet_iff hg_anti b).mp (show (b : AddCircle Real.pi) ∈ S by rw [hSq]; simp)
    have hgap : g (a + Real.pi) = 0 := by rw [hg_anti, hga, neg_zero]
    have hne_ab : ∀ u ∈ Ioo a b, g u ≠ 0 := by
      intro u hu hgu
      have hmem : (u : AddCircle Real.pi) ∈ S := (mem_zeroSet_iff hg_anti u).mpr hgu
      rw [hSq, mem_insert_iff, mem_singleton_iff] at hmem
      rcases hmem with hqa | hqb
      · exact coe_addCircle_ne_of_Ioo hu.1 (hu.2.trans hba) hqa.symm
      · exact coe_addCircle_ne_of_Ioo hu.2 (by linarith [hu.1]) hqb
    have hne_ba : ∀ u ∈ Ioo b (a + Real.pi), g u ≠ 0 := by
      intro u hu hgu
      have hmem : (u : AddCircle Real.pi) ∈ S := (mem_zeroSet_iff hg_anti u).mpr hgu
      rw [hSq, mem_insert_iff, mem_singleton_iff] at hmem
      rcases hmem with hqa | hqb
      · exact coe_addCircle_ne_of_Ioo (hab.trans hu.1) hu.2 hqa.symm
      · exact coe_addCircle_ne_of_Ioo hu.1 (by linarith [hu.2]) hqb.symm
    rcases exists_sign_on_Ioo hg_cont hab hne_ab with ⟨s₁, hs₁_val, hs₁⟩
    rcases exists_sign_on_Ioo hg_cont hba hne_ba with ⟨s₂, hs₂_val, hs₂⟩
    by_cases hs_eq : s₁ = s₂
    · have hnonneg : ∀ u ∈ Icc a (a + Real.pi), 0 ≤ s₁ * g u * Real.sin (u - a) := by
        intro u hu
        rcases eq_or_lt_of_le hu.1 with rfl | hgt
        · simp
        · rcases eq_or_lt_of_le hu.2 with rfl | hlt'
          · simp [add_sub_cancel_left]
          · have hsin_pos : 0 < Real.sin (u - a) :=
              Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
            rcases lt_trichotomy u b with hub | rfl | hbu
            · exact le_of_lt (mul_pos (hs₁ u ⟨hgt, hub⟩) hsin_pos)
            · simp [hgb]
            · exact le_of_lt (mul_pos (hs_eq ▸ hs₂ u ⟨hbu, hlt'⟩) hsin_pos)
      let x₀ : ℝ := (a + b) / 2
      have hx₀ : x₀ ∈ Ioo a b := ⟨by dsimp only [x₀]; linarith, by dsimp only [x₀]; linarith⟩
      have hx₀_pos : 0 < s₁ * g x₀ * Real.sin (x₀ - a) :=
        mul_pos (hs₁ x₀ hx₀)
          (Real.sin_pos_of_pos_of_lt_pi (by linarith [hx₀.1]) (by linarith [hx₀.2]))
      exact integral_mul_sin_sub_ne_zero_of_nonneg_of_pos hg_cont a s₁ hnonneg
        ⟨le_of_lt hx₀.1, le_of_lt (hx₀.2.trans hba)⟩ hx₀_pos (horth a)
    · have hs_neg : s₂ = -s₁ := by
        rcases hs₁_val with rfl | rfl <;> rcases hs₂_val with rfl | rfl <;> simp_all
      have hnonneg : ∀ u ∈ Icc b (b + Real.pi), 0 ≤ s₂ * g u * Real.sin (u - b) := by
        intro u hu
        rcases eq_or_lt_of_le hu.1 with rfl | hgt
        · simp
        · rcases eq_or_lt_of_le hu.2 with rfl | hlt'
          · simp [add_sub_cancel_left]
          · have hsin_pos : 0 < Real.sin (u - b) :=
              Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
            rcases lt_trichotomy u (a + Real.pi) with hua | rfl | hau
            · exact le_of_lt (mul_pos (hs₂ u ⟨hgt, hua⟩) hsin_pos)
            · simp [hgap]
            · have hshift : u - Real.pi ∈ Ioo a b := ⟨by linarith, by linarith⟩
              have hgu_eq : g u = -g (u - Real.pi) := by
                have := hg_anti (u - Real.pi)
                rwa [sub_add_cancel] at this
              have hsg : 0 < s₂ * g u := by
                rw [hs_neg, hgu_eq, neg_mul_neg]
                exact hs₁ (u - Real.pi) hshift
              exact le_of_lt (mul_pos hsg hsin_pos)
      let x₀ : ℝ := (b + (a + Real.pi)) / 2
      have hx₀ : x₀ ∈ Ioo b (a + Real.pi) :=
        ⟨by dsimp only [x₀]; linarith, by dsimp only [x₀]; linarith⟩
      have hx₀_pos : 0 < s₂ * g x₀ * Real.sin (x₀ - b) :=
        mul_pos (hs₂ x₀ hx₀)
          (Real.sin_pos_of_pos_of_lt_pi (by linarith [hx₀.1]) (by linarith [hx₀.2]))
      exact integral_mul_sin_sub_ne_zero_of_nonneg_of_pos hg_cont b s₂ hnonneg
        ⟨le_of_lt hx₀.1, le_of_lt (by linarith [hx₀.2, hab])⟩ hx₀_pos (horth b)

/-- `Finset.card` form of `three_zeros_of_antiperiodic_orthogonal`. -/
theorem three_le_card_toFinset_of_antiperiodic_orthogonal {g : ℝ → ℝ} (hg_cont : Continuous g)
    (hg_anti : Function.Antiperiodic g Real.pi)
    (hcos : ∫ u in (0 : ℝ)..(2 * Real.pi), g u * Real.cos u = 0)
    (hsin : ∫ u in (0 : ℝ)..(2 * Real.pi), g u * Real.sin u = 0)
    (hS : {q : AddCircle Real.pi | ∃ u : ℝ, (u : AddCircle Real.pi) = q ∧ g u = 0}.Finite) :
    3 ≤ hS.toFinset.card := by
  rw [← Set.ncard_eq_toFinset_card _ hS]
  exact three_zeros_of_antiperiodic_orthogonal hg_cont hg_anti hcos hsin hS

/-- Unconditional `ENat` cardinality form of `three_zeros_of_antiperiodic_orthogonal`, valid even
when the zero set modulo $\pi$ is infinite. -/
theorem three_le_encard_zeros_of_antiperiodic_orthogonal {g : ℝ → ℝ} (hg_cont : Continuous g)
    (hg_anti : Function.Antiperiodic g Real.pi)
    (hcos : ∫ u in (0 : ℝ)..(2 * Real.pi), g u * Real.cos u = 0)
    (hsin : ∫ u in (0 : ℝ)..(2 * Real.pi), g u * Real.sin u = 0) :
    (3 : ℕ∞) ≤
      {q : AddCircle Real.pi | ∃ u : ℝ, (u : AddCircle Real.pi) = q ∧ g u = 0}.encard := by
  set S : Set (AddCircle Real.pi) :=
    {q : AddCircle Real.pi | ∃ u : ℝ, (u : AddCircle Real.pi) = q ∧ g u = 0}
  by_cases hS : S.Finite
  · rw [← hS.cast_ncard_eq]
    exact_mod_cast three_zeros_of_antiperiodic_orthogonal hg_cont hg_anti hcos hsin hS
  · rw [Set.Infinite.encard_eq hS]
    exact le_top

/-! ### 3. The Blaschke–Süss Theorem for Ovals -/

private lemma oval_antipodal_diff_orthogonal {γ : ℝ → EuclideanSpace ℝ (Fin 2)} {ρ : ℝ → ℝ}
    (hγ_per : Function.Periodic γ (2 * Real.pi))
    (hγ_deriv : ∀ u, HasDerivAt γ (ρ u • WithLp.toLp 2 ![Real.cos u, Real.sin u]) u)
    (hρ_cont : Continuous ρ) :
    Continuous (fun u ↦ ρ u - ρ (u + Real.pi)) ∧
      Function.Antiperiodic (fun u ↦ ρ u - ρ (u + Real.pi)) Real.pi ∧
      (∫ u in (0 : ℝ)..(2 * Real.pi), (ρ u - ρ (u + Real.pi)) * Real.cos u = 0) ∧
      (∫ u in (0 : ℝ)..(2 * Real.pi), (ρ u - ρ (u + Real.pi)) * Real.sin u = 0) := by
  have hρ_per := oval_radius_periodic hγ_per hγ_deriv
  have hcos_ρ := integral_oval_radius_mul_cos hγ_per hγ_deriv hρ_cont
  have hsin_ρ := integral_oval_radius_mul_sin hγ_per hγ_deriv hρ_cont
  have hg_cont : Continuous (fun u ↦ ρ u - ρ (u + Real.pi)) :=
    hρ_cont.sub (hρ_cont.comp (continuous_id.add continuous_const))
  have hg_anti : Function.Antiperiodic (fun u ↦ ρ u - ρ (u + Real.pi)) Real.pi := by
    intro u
    dsimp only
    have h2 : ρ (u + Real.pi + Real.pi) = ρ u := by
      rw [add_assoc, ← two_mul]
      exact hρ_per u
    rw [h2]
    ring
  have hcos_shift : ∫ u in (0 : ℝ)..(2 * Real.pi), ρ (u + Real.pi) * Real.cos u = 0 := by
    have hneg : (fun u ↦ ρ (u + Real.pi) * Real.cos u) =
        fun u ↦ -(ρ (u + Real.pi) * Real.cos (u + Real.pi)) := by
      funext u; rw [Real.cos_add_pi]; ring
    rw [hneg, intervalIntegral.integral_neg,
      intervalIntegral.integral_comp_add_right (fun s ↦ ρ s * Real.cos s) Real.pi]
    have hper : Function.Periodic (fun s ↦ ρ s * Real.cos s) (2 * Real.pi) := fun s ↦ by
      simp [hρ_per s, Real.cos_add_two_pi]
    have hshift := hper.intervalIntegral_add_eq Real.pi 0
    rw [zero_add] at hshift ⊢
    rw [add_comm (2 * Real.pi) Real.pi, hshift, hcos_ρ, neg_zero]
  have hsin_shift : ∫ u in (0 : ℝ)..(2 * Real.pi), ρ (u + Real.pi) * Real.sin u = 0 := by
    have hneg : (fun u ↦ ρ (u + Real.pi) * Real.sin u) =
        fun u ↦ -(ρ (u + Real.pi) * Real.sin (u + Real.pi)) := by
      funext u; rw [Real.sin_add_pi]; ring
    rw [hneg, intervalIntegral.integral_neg,
      intervalIntegral.integral_comp_add_right (fun s ↦ ρ s * Real.sin s) Real.pi]
    have hper : Function.Periodic (fun s ↦ ρ s * Real.sin s) (2 * Real.pi) := fun s ↦ by
      simp [hρ_per s, Real.sin_add_two_pi]
    have hshift := hper.intervalIntegral_add_eq Real.pi 0
    rw [zero_add] at hshift ⊢
    rw [add_comm (2 * Real.pi) Real.pi, hshift, hsin_ρ, neg_zero]
  refine ⟨hg_cont, hg_anti, ?_, ?_⟩
  · have hsub : (fun u ↦ (ρ u - ρ (u + Real.pi)) * Real.cos u) =
        fun u ↦ ρ u * Real.cos u - ρ (u + Real.pi) * Real.cos u := by funext u; ring
    have hi1 : IntervalIntegrable (fun u ↦ ρ u * Real.cos u)
        MeasureTheory.volume 0 (2 * Real.pi) :=
      (hρ_cont.mul Real.continuous_cos).intervalIntegrable _ _
    have hi2 : IntervalIntegrable (fun u ↦ ρ (u + Real.pi) * Real.cos u)
        MeasureTheory.volume 0 (2 * Real.pi) :=
      ((hρ_cont.comp (continuous_id.add continuous_const)).mul
        Real.continuous_cos).intervalIntegrable _ _
    rw [hsub, intervalIntegral.integral_sub hi1 hi2, hcos_ρ, hcos_shift, sub_self]
  · have hsub : (fun u ↦ (ρ u - ρ (u + Real.pi)) * Real.sin u) =
        fun u ↦ ρ u * Real.sin u - ρ (u + Real.pi) * Real.sin u := by funext u; ring
    have hi1 : IntervalIntegrable (fun u ↦ ρ u * Real.sin u)
        MeasureTheory.volume 0 (2 * Real.pi) :=
      (hρ_cont.mul Real.continuous_sin).intervalIntegrable _ _
    have hi2 : IntervalIntegrable (fun u ↦ ρ (u + Real.pi) * Real.sin u)
        MeasureTheory.volume 0 (2 * Real.pi) :=
      ((hρ_cont.comp (continuous_id.add continuous_const)).mul
        Real.continuous_sin).intervalIntegrable _ _
    rw [hsub, intervalIntegral.integral_sub hi1 hi2, hsin_ρ, hsin_shift, sub_self]

/-- **Blaschke–Süss theorem for tangent-angle parametrized closed curves**: if $\gamma$ is
$2\pi$-periodic with $\gamma'(u) = \rho(u)(\cos u, \sin u)$ and continuous $\rho$, and the set of
antipodal pairs in $\mathbb{R} / \pi\mathbb{Z}$ with $\rho(u) = \rho(u + \pi)$ is finite, then
there are at least $3$ such pairs. -/
theorem three_antipodal_pairs_of_oval {γ : ℝ → EuclideanSpace ℝ (Fin 2)} {ρ : ℝ → ℝ}
    (hγ_per : Function.Periodic γ (2 * Real.pi))
    (hγ_deriv : ∀ u, HasDerivAt γ (ρ u • WithLp.toLp 2 ![Real.cos u, Real.sin u]) u)
    (hρ_cont : Continuous ρ)
    (hS : {q : AddCircle Real.pi |
      ∃ u : ℝ, (u : AddCircle Real.pi) = q ∧ ρ u = ρ (u + Real.pi)}.Finite) :
    3 ≤ {q : AddCircle Real.pi |
      ∃ u : ℝ, (u : AddCircle Real.pi) = q ∧ ρ u = ρ (u + Real.pi)}.ncard := by
  rcases oval_antipodal_diff_orthogonal hγ_per hγ_deriv hρ_cont with ⟨hc, ha, hcos, hsin⟩
  have hset : {q : AddCircle Real.pi |
      ∃ u : ℝ, (u : AddCircle Real.pi) = q ∧ ρ u - ρ (u + Real.pi) = 0} =
      {q : AddCircle Real.pi |
        ∃ u : ℝ, (u : AddCircle Real.pi) = q ∧ ρ u = ρ (u + Real.pi)} := by
    ext q
    simp [sub_eq_zero]
  rw [← hset] at hS ⊢
  exact three_zeros_of_antiperiodic_orthogonal hc ha hcos hsin hS

/-- `Finset.card` form of `three_antipodal_pairs_of_oval`. -/
theorem three_le_card_toFinset_antipodal_pairs_of_oval {γ : ℝ → EuclideanSpace ℝ (Fin 2)}
    {ρ : ℝ → ℝ} (hγ_per : Function.Periodic γ (2 * Real.pi))
    (hγ_deriv : ∀ u, HasDerivAt γ (ρ u • WithLp.toLp 2 ![Real.cos u, Real.sin u]) u)
    (hρ_cont : Continuous ρ)
    (hS : {q : AddCircle Real.pi |
      ∃ u : ℝ, (u : AddCircle Real.pi) = q ∧ ρ u = ρ (u + Real.pi)}.Finite) :
    3 ≤ hS.toFinset.card := by
  rw [← Set.ncard_eq_toFinset_card _ hS]
  exact three_antipodal_pairs_of_oval hγ_per hγ_deriv hρ_cont hS

/-- Unconditional `ENat` cardinality form of `three_antipodal_pairs_of_oval`, holding even when
the antipodal equality set modulo $\pi$ is infinite (for instance on a circle). -/
theorem three_le_encard_antipodal_pairs_of_oval {γ : ℝ → EuclideanSpace ℝ (Fin 2)} {ρ : ℝ → ℝ}
    (hγ_per : Function.Periodic γ (2 * Real.pi))
    (hγ_deriv : ∀ u, HasDerivAt γ (ρ u • WithLp.toLp 2 ![Real.cos u, Real.sin u]) u)
    (hρ_cont : Continuous ρ) :
    (3 : ℕ∞) ≤ {q : AddCircle Real.pi |
      ∃ u : ℝ, (u : AddCircle Real.pi) = q ∧ ρ u = ρ (u + Real.pi)}.encard := by
  rcases oval_antipodal_diff_orthogonal hγ_per hγ_deriv hρ_cont with ⟨hc, ha, hcos, hsin⟩
  have hset : {q : AddCircle Real.pi |
      ∃ u : ℝ, (u : AddCircle Real.pi) = q ∧ ρ u - ρ (u + Real.pi) = 0} =
      {q : AddCircle Real.pi |
        ∃ u : ℝ, (u : AddCircle Real.pi) = q ∧ ρ u = ρ (u + Real.pi)} := by
    ext q
    simp [sub_eq_zero]
  rw [← hset]
  exact three_le_encard_zeros_of_antiperiodic_orthogonal hc ha hcos hsin

/-! ### 4. Strictly Convex 3-Fold Oval Example -/

/-- The smooth positive curvature radius $\rho(u) = 2 + \cos(3u)$ of a $3$-fold symmetric strictly
convex oval attaining the Blaschke–Süss lower bound of $3$ antipodal pairs. -/
noncomputable def trefoilOvalRadius (u : ℝ) : ℝ :=
  2 + Real.cos (3 * u)

/-- Unfolding identity for `trefoilOvalRadius`. -/
theorem trefoilOvalRadius_def (u : ℝ) :
    trefoilOvalRadius u = 2 + Real.cos (3 * u) := by rfl

/-- The explicit $2\pi$-periodic strictly convex oval with curvature radius
`trefoilOvalRadius`. -/
noncomputable def trefoilOvalCurve (u : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![2 * Real.sin u + Real.sin (4 * u) / 8 + Real.sin (2 * u) / 4,
    -(2 * Real.cos u) - Real.cos (4 * u) / 8 + Real.cos (2 * u) / 4]

/-- Unfolding identity for `trefoilOvalCurve`. -/
theorem trefoilOvalCurve_def (u : ℝ) :
    trefoilOvalCurve u =
      WithLp.toLp 2 ![2 * Real.sin u + Real.sin (4 * u) / 8 + Real.sin (2 * u) / 4,
        -(2 * Real.cos u) - Real.cos (4 * u) / 8 + Real.cos (2 * u) / 4] := by rfl

/-- First coordinate of `trefoilOvalCurve`. -/
@[simp]
theorem trefoilOvalCurve_zero (u : ℝ) :
    trefoilOvalCurve u 0 =
      2 * Real.sin u + Real.sin (4 * u) / 8 + Real.sin (2 * u) / 4 := by rfl

/-- Second coordinate of `trefoilOvalCurve`. -/
@[simp]
theorem trefoilOvalCurve_one (u : ℝ) :
    trefoilOvalCurve u 1 =
      -(2 * Real.cos u) - Real.cos (4 * u) / 8 + Real.cos (2 * u) / 4 := by rfl

/-- Continuity of `trefoilOvalRadius`. -/
theorem continuous_trefoilOvalRadius : Continuous trefoilOvalRadius :=
  continuous_const.add (Real.continuous_cos.comp (continuous_const.mul continuous_id))

/-- Strict positivity of `trefoilOvalRadius`. -/
theorem trefoilOvalRadius_pos (u : ℝ) : 0 < trefoilOvalRadius u := by
  have h := Real.neg_one_le_cos (3 * u)
  rw [trefoilOvalRadius_def]
  linarith

/-- $2\pi$-periodicity of `trefoilOvalCurve`. -/
theorem trefoilOvalCurve_periodic : Function.Periodic trefoilOvalCurve (2 * Real.pi) := by
  intro u
  ext i
  fin_cases i
  · simp only [Fin.zero_eta, Fin.isValue, trefoilOvalCurve_zero]
    have h1 : Real.sin (u + 2 * Real.pi) = Real.sin u := Real.sin_add_two_pi u
    have h4 : Real.sin (4 * (u + 2 * Real.pi)) = Real.sin (4 * u) := by
      have : 4 * (u + 2 * Real.pi) = 4 * u + (4 : ℕ) * (2 * Real.pi) := by push_cast; ring
      rw [this, Real.sin_add_nat_mul_two_pi]
    have h2 : Real.sin (2 * (u + 2 * Real.pi)) = Real.sin (2 * u) := by
      have : 2 * (u + 2 * Real.pi) = 2 * u + (2 : ℕ) * (2 * Real.pi) := by push_cast; ring
      rw [this, Real.sin_add_nat_mul_two_pi]
    rw [h1, h4, h2]
  · simp only [Fin.mk_one, Fin.isValue, trefoilOvalCurve_one]
    have h1 : Real.cos (u + 2 * Real.pi) = Real.cos u := Real.cos_add_two_pi u
    have h4 : Real.cos (4 * (u + 2 * Real.pi)) = Real.cos (4 * u) := by
      have : 4 * (u + 2 * Real.pi) = 4 * u + (4 : ℕ) * (2 * Real.pi) := by push_cast; ring
      rw [this, Real.cos_add_nat_mul_two_pi]
    have h2 : Real.cos (2 * (u + 2 * Real.pi)) = Real.cos (2 * u) := by
      have : 2 * (u + 2 * Real.pi) = 2 * u + (2 : ℕ) * (2 * Real.pi) := by push_cast; ring
      rw [this, Real.cos_add_nat_mul_two_pi]
    rw [h1, h4, h2]

/-- The curve `trefoilOvalCurve` satisfies the tangent-angle ODE
$\gamma'(u) = (2 + \cos(3u))(\cos u, \sin u)$ everywhere. -/
theorem hasDerivAt_trefoilOvalCurve (u : ℝ) :
    HasDerivAt trefoilOvalCurve
      (trefoilOvalRadius u • WithLp.toLp 2 ![Real.cos u, Real.sin u]) u := by
  have hd0 : HasDerivAt (fun s ↦ trefoilOvalCurve s 0)
      (trefoilOvalRadius u * Real.cos u) u := by
    have h1 : HasDerivAt (fun s ↦ 2 * Real.sin s) (2 * Real.cos u) u :=
      (Real.hasDerivAt_sin u).const_mul 2
    have h4 : HasDerivAt (fun s ↦ Real.sin (4 * s) / 8) (Real.cos (4 * u) * 4 / 8) u := by
      simpa [Function.comp_def, mul_one] using
        (((Real.hasDerivAt_sin (4 * u)).comp u ((hasDerivAt_id u).const_mul 4)).div_const 8)
    have h2 : HasDerivAt (fun s ↦ Real.sin (2 * s) / 4) (Real.cos (2 * u) * 2 / 4) u := by
      simpa [Function.comp_def, mul_one] using
        (((Real.hasDerivAt_sin (2 * u)).comp u ((hasDerivAt_id u).const_mul 2)).div_const 4)
    convert (h1.add h4).add h2 using 1
    · ext s; simp
    · rw [trefoilOvalRadius_def]
      have h4c : Real.cos (4 * u) =
          Real.cos (3 * u) * Real.cos u - Real.sin (3 * u) * Real.sin u := by
        rw [show 4 * u = 3 * u + u by ring, Real.cos_add]
      have h2c : Real.cos (2 * u) =
          Real.cos (3 * u) * Real.cos u + Real.sin (3 * u) * Real.sin u := by
        rw [show 2 * u = 3 * u - u by ring, Real.cos_sub]
      rw [h4c, h2c]
      ring
  have hd1 : HasDerivAt (fun s ↦ trefoilOvalCurve s 1)
      (trefoilOvalRadius u * Real.sin u) u := by
    have h1 : HasDerivAt (fun s ↦ -(2 * Real.cos s)) (-(2 * -Real.sin u)) u :=
      ((Real.hasDerivAt_cos u).const_mul 2).neg
    have h4 : HasDerivAt (fun s ↦ Real.cos (4 * s) / 8) (-Real.sin (4 * u) * 4 / 8) u := by
      simpa [Function.comp_def, mul_one] using
        (((Real.hasDerivAt_cos (4 * u)).comp u ((hasDerivAt_id u).const_mul 4)).div_const 8)
    have h2 : HasDerivAt (fun s ↦ Real.cos (2 * s) / 4) (-Real.sin (2 * u) * 2 / 4) u := by
      simpa [Function.comp_def, mul_one] using
        (((Real.hasDerivAt_cos (2 * u)).comp u ((hasDerivAt_id u).const_mul 2)).div_const 4)
    convert (h1.sub h4).add h2 using 1
    · ext s; simp
    · rw [trefoilOvalRadius_def]
      have h4s : Real.sin (4 * u) =
          Real.sin (3 * u) * Real.cos u + Real.cos (3 * u) * Real.sin u := by
        rw [show 4 * u = 3 * u + u by ring, Real.sin_add]
      have h2s : Real.sin (2 * u) =
          Real.sin (3 * u) * Real.cos u - Real.cos (3 * u) * Real.sin u := by
        rw [show 2 * u = 3 * u - u by ring, Real.sin_sub]
      rw [h4s, h2s]
      ring
  let e₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  let e₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1]
  convert (hd0.smul_const e₀).add (hd1.smul_const e₁) using 1
  · ext s i
    fin_cases i <;> simp [e₀, e₁]
  · ext i
    fin_cases i <;> simp [e₀, e₁]

/-- Exact determination of the antipodal equality set modulo $\pi$ for `trefoilOvalRadius`: it
consists of the three classes $\pi/6$, $\pi/2$, and $5\pi/6$ in $\mathbb{R} / \pi\mathbb{Z}$. -/
theorem trefoilOvalRadius_antipodal_set_eq :
    {q : AddCircle Real.pi | ∃ u : ℝ, (u : AddCircle Real.pi) = q ∧
      trefoilOvalRadius u = trefoilOvalRadius (u + Real.pi)} =
    {((Real.pi / 6 : ℝ) : AddCircle Real.pi),
      ((Real.pi / 2 : ℝ) : AddCircle Real.pi),
      ((5 * Real.pi / 6 : ℝ) : AddCircle Real.pi)} := by
  have heq_iff : ∀ u : ℝ,
      trefoilOvalRadius u = trefoilOvalRadius (u + Real.pi) ↔ Real.cos (3 * u) = 0 := by
    intro u
    rw [trefoilOvalRadius_def, trefoilOvalRadius_def,
      show 3 * (u + Real.pi) = (3 * u + Real.pi) + 2 * Real.pi by ring,
      Real.cos_add_two_pi, Real.cos_add_pi]
    constructor <;> intro h <;> linarith
  ext q
  simp only [mem_ofPred_eq, mem_insert_iff, mem_singleton_iff, heq_iff]
  constructor
  · rintro ⟨u, rfl, hcos⟩
    rcases Real.cos_eq_zero_iff.mp hcos with ⟨k, hk⟩
    have hrem : k % 3 = 0 ∨ k % 3 = 1 ∨ k % 3 = 2 := by omega
    have hdiv : 3 * (k / 3) + k % 3 = k := Int.mul_ediv_add_emod k 3
    have hmk : ∀ c : ℝ, u = c + (k / 3 : ℤ) • Real.pi →
        (u : AddCircle Real.pi) = (c : AddCircle Real.pi) := by
      intro c hc
      refine QuotientAddGroup.eq.mpr ?_
      rw [AddSubgroup.mem_zmultiples_iff]
      refine ⟨-(k / 3), ?_⟩
      simp [hc, zsmul_eq_mul]
    rcases hrem with hr0 | hr1 | hr2
    · left
      exact hmk (Real.pi / 6) (by
        have hk0 : (k : ℝ) = 3 * ((k / 3 : ℤ) : ℝ) := by
          exact_mod_cast (by omega : k = 3 * (k / 3))
        have h3 : 3 * u = 3 * (Real.pi / 6 + ((k / 3 : ℤ) : ℝ) * Real.pi) := by
          rw [hk, hk0]; ring
        rw [zsmul_eq_mul]; linarith)
    · right; left
      exact hmk (Real.pi / 2) (by
        have hk1 : (k : ℝ) = 3 * ((k / 3 : ℤ) : ℝ) + 1 := by
          exact_mod_cast (by omega : k = 3 * (k / 3) + 1)
        have h3 : 3 * u = 3 * (Real.pi / 2 + ((k / 3 : ℤ) : ℝ) * Real.pi) := by
          rw [hk, hk1]; ring
        rw [zsmul_eq_mul]; linarith)
    · right; right
      exact hmk (5 * Real.pi / 6) (by
        have hk2 : (k : ℝ) = 3 * ((k / 3 : ℤ) : ℝ) + 2 := by
          exact_mod_cast (by omega : k = 3 * (k / 3) + 2)
        have h3 : 3 * u = 3 * (5 * Real.pi / 6 + ((k / 3 : ℤ) : ℝ) * Real.pi) := by
          rw [hk, hk2]; ring
        rw [zsmul_eq_mul]; linarith)
  · rintro (rfl | rfl | rfl)
    · refine ⟨Real.pi / 6, rfl, ?_⟩
      rw [show 3 * (Real.pi / 6) = Real.pi / 2 by ring, Real.cos_pi_div_two]
    · refine ⟨Real.pi / 2, rfl, ?_⟩
      rw [show 3 * (Real.pi / 2) = Real.pi / 2 + Real.pi by ring,
        Real.cos_add_pi, Real.cos_pi_div_two, neg_zero]
    · refine ⟨5 * Real.pi / 6, rfl, ?_⟩
      rw [show 3 * (5 * Real.pi / 6) = Real.pi / 2 + 2 * Real.pi by ring,
        Real.cos_add_two_pi, Real.cos_pi_div_two]

/-- Finiteness of the antipodal equality set modulo $\pi$ for `trefoilOvalRadius`. -/
theorem trefoilOvalRadius_antipodal_set_finite :
    {q : AddCircle Real.pi | ∃ u : ℝ, (u : AddCircle Real.pi) = q ∧
      trefoilOvalRadius u = trefoilOvalRadius (u + Real.pi)}.Finite := by
  rw [trefoilOvalRadius_antipodal_set_eq]
  exact (Set.finite_singleton _).insert _ |>.insert _

/-- Exact sharpness of the Blaschke–Süss bound: `trefoilOvalCurve` is a strictly convex smooth
oval having exactly $3$ antipodal pairs modulo $\pi$ with equal curvature radius. -/
theorem trefoilOvalRadius_antipodal_ncard_eq_three :
    {q : AddCircle Real.pi | ∃ u : ℝ, (u : AddCircle Real.pi) = q ∧
      trefoilOvalRadius u = trefoilOvalRadius (u + Real.pi)}.ncard = 3 := by
  rw [trefoilOvalRadius_antipodal_set_eq]
  have h12 : ((Real.pi / 6 : ℝ) : AddCircle Real.pi) ≠ ((Real.pi / 2 : ℝ) : AddCircle Real.pi) :=
    coe_addCircle_ne_of_Ioo (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
  have h13 : ((Real.pi / 6 : ℝ) : AddCircle Real.pi) ≠
      ((5 * Real.pi / 6 : ℝ) : AddCircle Real.pi) :=
    coe_addCircle_ne_of_Ioo (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
  have h23 : ((Real.pi / 2 : ℝ) : AddCircle Real.pi) ≠
      ((5 * Real.pi / 6 : ℝ) : AddCircle Real.pi) :=
    coe_addCircle_ne_of_Ioo (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
  rw [Set.ncard_insert_of_notMem (by simp [h12, h13]) ((Set.finite_singleton _).insert _),
    Set.ncard_insert_of_notMem (by simp [h23]) (Set.finite_singleton _),
    Set.ncard_singleton]

end ConvexGeometry
