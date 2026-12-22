module

public import PaperLib.Dynamics.Kepler.Transfers

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Topology.Order.Compact

/-!
# Three-Dimensional Coaxial Circular Transfers and Inclination-Splitting Regimes

Analytical three-dimensional coaxial circular-to-circular Keplerian transfer cost theory extending
`PaperLib.Dynamics.Kepler.Transfers`: nodal two-impulse transfers with arbitrary inclination
split $(\theta_1, i - \theta_1)$, nodal three-impulse bi-elliptic transfers with arbitrary split
$(\theta_1, \theta_2, \theta_3)$, optimal two-impulse split-inclination existence and strict
interior-split advantage over pure-apsis plane changes, boundary reductions to Hohmann, direct
inclination change, and bi-elliptic transfers, and the exact equal-radius Point-E threshold
$i = \pi / 3$ ($60^\circ$) separating finite-apoapsis symmetric bi-elliptic superiority from
bi-parabolic dominance.

## Main declarations

- `Dynamics.nodalTwoImpulseSplitDeltaV`, `Dynamics.nodalTwoImpulseOptDeltaV`:
  two-impulse nodal coaxial circular transfer cost with split inclination $(\theta_1, i - \theta_1)$
  and its optimal infimum over $\theta_1 \in [0, i]$, together with scaling homogeneity, Hohmann
  reduction at $i = 0$, direct plane-change reduction at $r_f = r_0$, minimizer attainment, and
  strict interior-split optimality for $0 < r_0 < r_f$ and $i \in (0, \pi)$.
- `Dynamics.nodalThreeImpulseSplitDeltaV`:
  three-impulse nodal bi-elliptic transfer cost through apoapsis $r_b$ with inclination split
  $(\theta_1, \theta_2, \theta_3)$, with reductions to coplanar bi-elliptic transfers, symmetric
  equal-radius bi-elliptic plane changes, and two-impulse nodal transfers at $r_b = r_f$.
- `Dynamics.symmetricBiEllipticInclinationDeltaV_sub_biParabolicDeltaV`,
  `Dynamics.biParabolicDeltaV_lt_symmetricBiEllipticInclinationDeltaV_of_pi_div_three_le`,
  `Dynamics.exists_gt_forall_symmetricBiEllipticInclinationDeltaV_lt_biParabolicDeltaV`:
  exact algebraic difference formula and sharp $i = \pi / 3$ ($60^\circ$) Point-E threshold between
  finite-apoapsis symmetric bi-elliptic transfers and the equal-radius bi-parabolic limit.

## References

* Keziban Saloglu, Ehsan Taheri, *Classification and Feasibility Assessment of Infinitely Many
  Iso-Impulse Three-Dimensional Trajectories*, arXiv:2501.01583 (2025) (source licensed under CC
  BY 4.0).
-/

public section

namespace Dynamics

/-! ### Nodal two-impulse split-inclination transfer cost -/

/-- Two-impulse nodal coaxial circular transfer total $\Delta v$ between radii `r₀` and `r_f`
with total inclination change `inc`, applying plane change `θ₁` at departure and `inc - θ₁` at
arrival. -/
noncomputable def nodalTwoImpulseSplitDeltaV (mu r₀ r_f inc θ₁ : ℝ) : ℝ :=
  let vc₀ := Real.sqrt (mu / r₀)
  let vcf := Real.sqrt (mu / r_f)
  let v₁ := Real.sqrt (2 * r_f / (r₀ + r_f)) * vc₀
  let v₂ := Real.sqrt (2 * r₀ / (r₀ + r_f)) * vcf
  Real.sqrt (vc₀ ^ 2 + v₁ ^ 2 - 2 * vc₀ * v₁ * Real.cos θ₁) +
    Real.sqrt (vcf ^ 2 + v₂ ^ 2 - 2 * vcf * v₂ * Real.cos (inc - θ₁))

lemma nodalTwoImpulseSplitDeltaV_def (mu r₀ r_f inc θ₁ : ℝ) :
    nodalTwoImpulseSplitDeltaV mu r₀ r_f inc θ₁ =
      let vc₀ := Real.sqrt (mu / r₀)
      let vcf := Real.sqrt (mu / r_f)
      let v₁ := Real.sqrt (2 * r_f / (r₀ + r_f)) * vc₀
      let v₂ := Real.sqrt (2 * r₀ / (r₀ + r_f)) * vcf
      Real.sqrt (vc₀ ^ 2 + v₁ ^ 2 - 2 * vc₀ * v₁ * Real.cos θ₁) +
        Real.sqrt (vcf ^ 2 + v₂ ^ 2 - 2 * vcf * v₂ * Real.cos (inc - θ₁)) := by rfl

@[simp, grind =]
lemma nodalTwoImpulseSplitDeltaV_zero_left (r₀ r_f inc θ₁ : ℝ) :
    nodalTwoImpulseSplitDeltaV 0 r₀ r_f inc θ₁ = 0 := by
  simp [nodalTwoImpulseSplitDeltaV_def]

/-- Optimal nodal two-impulse coaxial circular transfer cost over all splits `θ₁ ∈ [0, inc]`. -/
noncomputable def nodalTwoImpulseOptDeltaV (mu r₀ r_f inc : ℝ) : ℝ :=
  sInf (nodalTwoImpulseSplitDeltaV mu r₀ r_f inc '' Set.Icc 0 inc)

lemma nodalTwoImpulseOptDeltaV_def (mu r₀ r_f inc : ℝ) :
    nodalTwoImpulseOptDeltaV mu r₀ r_f inc =
      sInf (nodalTwoImpulseSplitDeltaV mu r₀ r_f inc '' Set.Icc 0 inc) := by rfl

/-- Normalization and scaling homogeneity of `nodalTwoImpulseSplitDeltaV`. -/
theorem nodalTwoImpulseSplitDeltaV_eq_mul_unit {mu r₀ r_f : ℝ} (hmu : 0 ≤ mu) (hr₀ : 0 < r₀)
    (hr_f : 0 < r_f) (inc θ₁ : ℝ) :
    nodalTwoImpulseSplitDeltaV mu r₀ r_f inc θ₁ =
      circularOrbitalSpeed mu r₀ * nodalTwoImpulseSplitDeltaV 1 1 (r_f / r₀) inc θ₁ := by
  have hsum : 0 < r₀ + r_f := add_pos hr₀ hr_f
  set c := Real.sqrt (mu / r₀)
  have hc_nn : 0 ≤ c := Real.sqrt_nonneg _
  have h1σ : 1 + r_f / r₀ = (r₀ + r_f) / r₀ := by field_simp [hr₀.ne']
  have hrat₁ : 2 * (r_f / r₀) / (1 + r_f / r₀) = 2 * r_f / (r₀ + r_f) := by
    rw [h1σ]; field_simp [hr₀.ne', hsum.ne']
  have hrat₂ : 2 * 1 / (1 + r_f / r₀) = 2 * r₀ / (r₀ + r_f) := by
    rw [h1σ]; field_simp [hr₀.ne', hsum.ne']
  have hvcf : Real.sqrt (mu / r_f) = c * Real.sqrt (1 / (r_f / r₀)) := by
    rw [← Real.sqrt_mul (div_nonneg hmu hr₀.le)]
    congr 1; field_simp [hr₀.ne', hr_f.ne']
  rw [nodalTwoImpulseSplitDeltaV_def, nodalTwoImpulseSplitDeltaV_def, circularOrbitalSpeed_def]
  dsimp
  rw [hrat₁, hrat₂]
  simp only [div_one, Real.sqrt_one]
  have hterm1 : Real.sqrt (c ^ 2 + (Real.sqrt (2 * r_f / (r₀ + r_f)) * c) ^ 2 -
        2 * c * (Real.sqrt (2 * r_f / (r₀ + r_f)) * c) * Real.cos θ₁) =
      c * Real.sqrt (1 ^ 2 + (Real.sqrt (2 * r_f / (r₀ + r_f)) * 1) ^ 2 -
        2 * 1 * (Real.sqrt (2 * r_f / (r₀ + r_f)) * 1) * Real.cos θ₁) := by
    rw [show c ^ 2 + (Real.sqrt (2 * r_f / (r₀ + r_f)) * c) ^ 2 -
          2 * c * (Real.sqrt (2 * r_f / (r₀ + r_f)) * c) * Real.cos θ₁ =
        c ^ 2 * (1 ^ 2 + (Real.sqrt (2 * r_f / (r₀ + r_f)) * 1) ^ 2 -
          2 * 1 * (Real.sqrt (2 * r_f / (r₀ + r_f)) * 1) * Real.cos θ₁) by ring,
      Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc_nn]
  have hterm2 : Real.sqrt (Real.sqrt (mu / r_f) ^ 2 +
        (Real.sqrt (2 * r₀ / (r₀ + r_f)) * Real.sqrt (mu / r_f)) ^ 2 -
        2 * Real.sqrt (mu / r_f) * (Real.sqrt (2 * r₀ / (r₀ + r_f)) * Real.sqrt (mu / r_f)) *
          Real.cos (inc - θ₁)) =
      c * Real.sqrt (Real.sqrt (1 / (r_f / r₀)) ^ 2 +
        (Real.sqrt (2 * r₀ / (r₀ + r_f)) * Real.sqrt (1 / (r_f / r₀))) ^ 2 -
        2 * Real.sqrt (1 / (r_f / r₀)) *
          (Real.sqrt (2 * r₀ / (r₀ + r_f)) * Real.sqrt (1 / (r_f / r₀))) *
          Real.cos (inc - θ₁)) := by
    rw [hvcf, show (c * Real.sqrt (1 / (r_f / r₀))) ^ 2 +
          (Real.sqrt (2 * r₀ / (r₀ + r_f)) * (c * Real.sqrt (1 / (r_f / r₀)))) ^ 2 -
          2 * (c * Real.sqrt (1 / (r_f / r₀))) *
            (Real.sqrt (2 * r₀ / (r₀ + r_f)) * (c * Real.sqrt (1 / (r_f / r₀)))) *
            Real.cos (inc - θ₁) =
        c ^ 2 * (Real.sqrt (1 / (r_f / r₀)) ^ 2 +
          (Real.sqrt (2 * r₀ / (r₀ + r_f)) * Real.sqrt (1 / (r_f / r₀))) ^ 2 -
          2 * Real.sqrt (1 / (r_f / r₀)) *
            (Real.sqrt (2 * r₀ / (r₀ + r_f)) * Real.sqrt (1 / (r_f / r₀))) *
            Real.cos (inc - θ₁)) by ring,
      Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc_nn]
  rw [hterm1, hterm2, ← mul_add]

private lemma continuous_nodalTwoImpulseSplitDeltaV (mu r₀ r_f inc : ℝ) :
    Continuous (nodalTwoImpulseSplitDeltaV mu r₀ r_f inc) := by
  unfold nodalTwoImpulseSplitDeltaV
  dsimp
  refine Continuous.add ?_ ?_ <;> refine Continuous.sqrt ?_
  · exact continuous_const.sub (continuous_const.mul Real.continuous_cos)
  · exact continuous_const.sub
      (continuous_const.mul (Real.continuous_cos.comp (continuous_const.sub continuous_id)))

/-- Minimizer attainment for `nodalTwoImpulseOptDeltaV` on `[0, inc]` (`0 ≤ inc`). -/
theorem exists_mem_Icc_nodalTwoImpulseOptDeltaV_eq (mu r₀ r_f : ℝ) {inc : ℝ} (hinc : 0 ≤ inc) :
    ∃ θ₁ ∈ Set.Icc 0 inc,
      nodalTwoImpulseSplitDeltaV mu r₀ r_f inc θ₁ = nodalTwoImpulseOptDeltaV mu r₀ r_f inc := by
  have hne : (Set.Icc 0 inc).Nonempty := ⟨0, le_rfl, hinc⟩
  obtain ⟨θ₁, hθ₁, hmin⟩ := isCompact_Icc.exists_isMinOn hne
    (continuous_nodalTwoImpulseSplitDeltaV mu r₀ r_f inc).continuousOn
  refine ⟨θ₁, hθ₁, le_antisymm ?_ ?_⟩
  · exact le_csInf (hne.image _) (fun _ ⟨θ, hθ, hEq⟩ ↦ hEq ▸ hmin hθ)
  · exact csInf_le
      (isCompact_Icc.image (continuous_nodalTwoImpulseSplitDeltaV mu r₀ r_f inc)).bddBelow
      ⟨θ₁, hθ₁, rfl⟩

/-- Every split `θ₁ ∈ [0, inc]` satisfies `nodalTwoImpulseOptDeltaV ≤ nodalTwoImpulseSplitDeltaV`.
-/
theorem nodalTwoImpulseOptDeltaV_le (mu r₀ r_f inc θ₁ : ℝ) (hθ₁ : θ₁ ∈ Set.Icc 0 inc) :
    nodalTwoImpulseOptDeltaV mu r₀ r_f inc ≤ nodalTwoImpulseSplitDeltaV mu r₀ r_f inc θ₁ :=
  csInf_le (isCompact_Icc.image (continuous_nodalTwoImpulseSplitDeltaV mu r₀ r_f inc)).bddBelow
    ⟨θ₁, hθ₁, rfl⟩

/-- At zero inclination change (`inc = 0`), `nodalTwoImpulseOptDeltaV` reduces to the coplanar
Hohmann transfer cost (`0 < r₀ ≤ r_f`). -/
theorem nodalTwoImpulseOptDeltaV_zero_inc (mu : ℝ) {r₀ r_f : ℝ} (hr₀ : 0 < r₀)
    (hrf : r₀ ≤ r_f) :
    nodalTwoImpulseOptDeltaV mu r₀ r_f 0 = hohmannDeltaV mu r₀ r_f := by
  have hr_f : 0 < r_f := hr₀.trans_le hrf
  have hsum : 0 < r₀ + r_f := add_pos hr₀ hr_f
  have hge1 : 1 ≤ Real.sqrt (2 * r_f / (r₀ + r_f)) :=
    Real.sqrt_one ▸ Real.sqrt_le_sqrt ((one_le_div hsum).mpr (by linarith))
  have hle1 : Real.sqrt (2 * r₀ / (r₀ + r_f)) ≤ 1 :=
    Real.sqrt_one ▸ Real.sqrt_le_sqrt ((div_le_one hsum).mpr (by linarith))
  rw [nodalTwoImpulseOptDeltaV_def, Set.Icc_self, Set.image_singleton, csInf_singleton,
    nodalTwoImpulseSplitDeltaV_def, hohmannDeltaV_def]
  dsimp
  rw [sub_zero, Real.cos_zero, mul_one, mul_one]
  have hs1 : Real.sqrt (mu / r₀) ^ 2 +
        (Real.sqrt (2 * r_f / (r₀ + r_f)) * Real.sqrt (mu / r₀)) ^ 2 -
        2 * Real.sqrt (mu / r₀) * (Real.sqrt (2 * r_f / (r₀ + r_f)) * Real.sqrt (mu / r₀)) =
      ((Real.sqrt (2 * r_f / (r₀ + r_f)) - 1) * Real.sqrt (mu / r₀)) ^ 2 := by ring
  have hs2 : Real.sqrt (mu / r_f) ^ 2 +
        (Real.sqrt (2 * r₀ / (r₀ + r_f)) * Real.sqrt (mu / r_f)) ^ 2 -
        2 * Real.sqrt (mu / r_f) * (Real.sqrt (2 * r₀ / (r₀ + r_f)) * Real.sqrt (mu / r_f)) =
      ((1 - Real.sqrt (2 * r₀ / (r₀ + r_f))) * Real.sqrt (mu / r_f)) ^ 2 := by ring
  rw [hs1, hs2, Real.sqrt_sq (mul_nonneg (by linarith) (Real.sqrt_nonneg _)),
    Real.sqrt_sq (mul_nonneg (by linarith) (Real.sqrt_nonneg _))]

/-- Equal-radius evaluation of `nodalTwoImpulseSplitDeltaV` (`r_f = r₀`, `inc ∈ [0, π]`,
`θ₁ ∈ [0, inc]`). -/
theorem nodalTwoImpulseSplitDeltaV_eq_radius {mu r₀ inc θ₁ : ℝ}
    (hinc : inc ∈ Set.Icc 0 Real.pi) (hθ₁ : θ₁ ∈ Set.Icc 0 inc) :
    nodalTwoImpulseSplitDeltaV mu r₀ r₀ inc θ₁ =
      2 * circularOrbitalSpeed mu r₀ * (Real.sin (θ₁ / 2) + Real.sin ((inc - θ₁) / 2)) := by
  have hr_eq : 2 * r₀ / (r₀ + r₀) = 1 ∨ r₀ = 0 := by
    by_cases hr0 : r₀ = 0
    · exact Or.inr hr0
    · exact Or.inl (by field_simp [hr0]; ring)
  rcases hr_eq with hr1 | rfl
  · have hsin1 : 0 ≤ Real.sin (θ₁ / 2) :=
      Real.sin_nonneg_of_nonneg_of_le_pi (div_nonneg hθ₁.1 zero_le_two)
        (by linarith [hθ₁.2, hinc.2, Real.pi_pos])
    have hsin2 : 0 ≤ Real.sin ((inc - θ₁) / 2) :=
      Real.sin_nonneg_of_nonneg_of_le_pi (div_nonneg (sub_nonneg.mpr hθ₁.2) zero_le_two)
        (by linarith [hθ₁.1, hinc.2, Real.pi_pos])
    have hcos_half (x : ℝ) : 1 - Real.cos x = 2 * Real.sin (x / 2) ^ 2 := by
      have h := Real.cos_two_mul (x / 2)
      have hsq := Real.cos_sq_add_sin_sq (x / 2)
      rw [show 2 * (x / 2) = x by ring] at h; linarith
    rw [nodalTwoImpulseSplitDeltaV_def, circularOrbitalSpeed_def]
    dsimp; rw [hr1, Real.sqrt_one, one_mul]
    have e1 : Real.sqrt (mu / r₀) ^ 2 + Real.sqrt (mu / r₀) ^ 2 -
        2 * Real.sqrt (mu / r₀) * Real.sqrt (mu / r₀) * Real.cos θ₁ =
        (2 * Real.sqrt (mu / r₀) * Real.sin (θ₁ / 2)) ^ 2 := by
      calc _ = 2 * Real.sqrt (mu / r₀) ^ 2 * (1 - Real.cos θ₁) := by ring
        _ = 2 * Real.sqrt (mu / r₀) ^ 2 * (2 * Real.sin (θ₁ / 2) ^ 2) := by rw [hcos_half]
        _ = _ := by ring
    have e2 : Real.sqrt (mu / r₀) ^ 2 + Real.sqrt (mu / r₀) ^ 2 -
        2 * Real.sqrt (mu / r₀) * Real.sqrt (mu / r₀) * Real.cos (inc - θ₁) =
        (2 * Real.sqrt (mu / r₀) * Real.sin ((inc - θ₁) / 2)) ^ 2 := by
      calc _ = 2 * Real.sqrt (mu / r₀) ^ 2 * (1 - Real.cos (inc - θ₁)) := by ring
        _ = 2 * Real.sqrt (mu / r₀) ^ 2 * (2 * Real.sin ((inc - θ₁) / 2) ^ 2) := by rw [hcos_half]
        _ = _ := by ring
    rw [e1, e2, Real.sqrt_sq (mul_nonneg (mul_nonneg zero_le_two (Real.sqrt_nonneg _)) hsin1),
      Real.sqrt_sq (mul_nonneg (mul_nonneg zero_le_two (Real.sqrt_nonneg _)) hsin2)]
    ring
  · simp [nodalTwoImpulseSplitDeltaV_def, circularOrbitalSpeed_def]

/-- For equal radii (`r_f = r₀`) and `inc ∈ [0, π]`, optimal two-impulse nodal plane change is
never helped by splitting: `nodalTwoImpulseOptDeltaV mu r₀ r₀ inc = inclinationDeltaV ... inc`. -/
theorem nodalTwoImpulseOptDeltaV_eq_radius (mu r₀ : ℝ) {inc : ℝ}
    (hinc : inc ∈ Set.Icc 0 Real.pi) :
    nodalTwoImpulseOptDeltaV mu r₀ r₀ inc =
      inclinationDeltaV (circularOrbitalSpeed mu r₀) inc := by
  have hbound : ∀ θ₁ ∈ Set.Icc 0 inc,
      inclinationDeltaV (circularOrbitalSpeed mu r₀) inc ≤
        nodalTwoImpulseSplitDeltaV mu r₀ r₀ inc θ₁ := by
    intro θ₁ hθ₁
    rw [nodalTwoImpulseSplitDeltaV_eq_radius hinc hθ₁, inclinationDeltaV_def]
    have hsum_sin : Real.sin (θ₁ / 2) + Real.sin ((inc - θ₁) / 2) =
        2 * Real.sin (inc / 4) * Real.cos ((2 * θ₁ - inc) / 4) := by
      have h1 := Real.sin_add (inc / 4) ((2 * θ₁ - inc) / 4)
      have h2 := Real.sin_sub (inc / 4) ((2 * θ₁ - inc) / 4)
      have ha : inc / 4 + (2 * θ₁ - inc) / 4 = θ₁ / 2 := by ring
      have hb : inc / 4 - (2 * θ₁ - inc) / 4 = (inc - θ₁) / 2 := by ring
      rw [ha] at h1
      rw [hb] at h2
      linarith
    have hsin_prod : Real.sin (inc / 2) = 2 * Real.sin (inc / 4) * Real.cos (inc / 4) := by
      simpa only [show 2 * (inc / 4) = inc / 2 by ring] using Real.sin_two_mul (inc / 4)
    have hcos_le : Real.cos (inc / 4) ≤ Real.cos ((2 * θ₁ - inc) / 4) := by
      rw [← Real.cos_abs ((2 * θ₁ - inc) / 4)]
      exact Real.strictAntiOn_cos.antitoneOn
        ⟨abs_nonneg _, by rw [abs_le]; constructor <;> linarith [hθ₁.1, hθ₁.2, hinc.2]⟩
        ⟨by linarith [hinc.1], by linarith [hinc.2, Real.pi_pos]⟩
        (by rw [abs_le]; constructor <;> linarith [hθ₁.1, hθ₁.2])
    have hsin4_nn : 0 ≤ Real.sin (inc / 4) :=
      Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [hinc.1]) (by linarith [hinc.2, Real.pi_pos])
    have hineq : Real.sin (inc / 2) ≤ Real.sin (θ₁ / 2) + Real.sin ((inc - θ₁) / 2) := by
      rw [hsum_sin, hsin_prod]
      exact mul_le_mul_of_nonneg_left hcos_le (mul_nonneg zero_le_two hsin4_nn)
    nlinarith [circularOrbitalSpeed_nonneg mu r₀]
  refine le_antisymm ?_ (le_csInf ⟨_, ⟨0, ⟨le_rfl, hinc.1⟩, rfl⟩⟩ fun _ ⟨θ₁, hθ₁, hEq⟩ ↦
    hEq ▸ hbound θ₁ hθ₁)
  calc nodalTwoImpulseOptDeltaV mu r₀ r₀ inc
      ≤ nodalTwoImpulseSplitDeltaV mu r₀ r₀ inc 0 :=
        nodalTwoImpulseOptDeltaV_le mu r₀ r₀ inc 0 ⟨le_rfl, hinc.1⟩
    _ = inclinationDeltaV (circularOrbitalSpeed mu r₀) inc := by
        rw [nodalTwoImpulseSplitDeltaV_eq_radius hinc ⟨le_rfl, hinc.1⟩, inclinationDeltaV_def]
        simp [mul_assoc]

/-- **Strict interior inclination-splitting advantage**: whenever `0 < mu`, `0 < r₀ < r_f`, and
`inc ∈ (0, π)`, the minimum two-impulse nodal transfer cost is achieved strictly in `(0, inc)`,
strictly outperforming both pure-apoapsis (`θ₁ = 0`) and pure-periapsis (`θ₁ = inc`) plane
changes. -/
theorem exists_nodalTwoImpulseSplitDeltaV_lt_endpoints {mu r₀ r_f inc : ℝ}
    (hmu : 0 < mu) (hr₀ : 0 < r₀) (hrf : r₀ < r_f) (hinc : inc ∈ Set.Ioo 0 Real.pi) :
    ∃ θ₁ ∈ Set.Ioo 0 inc,
      nodalTwoImpulseSplitDeltaV mu r₀ r_f inc θ₁ = nodalTwoImpulseOptDeltaV mu r₀ r_f inc ∧
        nodalTwoImpulseSplitDeltaV mu r₀ r_f inc θ₁ <
          nodalTwoImpulseSplitDeltaV mu r₀ r_f inc 0 ∧
        nodalTwoImpulseSplitDeltaV mu r₀ r_f inc θ₁ <
          nodalTwoImpulseSplitDeltaV mu r₀ r_f inc inc := by
  have hr_f : 0 < r_f := hr₀.trans hrf
  have hsum : 0 < r₀ + r_f := add_pos hr₀ hr_f
  set vc₀ := Real.sqrt (mu / r₀)
  set vcf := Real.sqrt (mu / r_f)
  set v₁ := Real.sqrt (2 * r_f / (r₀ + r_f)) * vc₀
  set v₂ := Real.sqrt (2 * r₀ / (r₀ + r_f)) * vcf
  have hvc₀ : 0 < vc₀ := Real.sqrt_pos.mpr (div_pos hmu hr₀)
  have hvcf : 0 < vcf := Real.sqrt_pos.mpr (div_pos hmu hr_f)
  have hv₁ : vc₀ < v₁ := by
    have hlt : 1 < Real.sqrt (2 * r_f / (r₀ + r_f)) :=
      Real.sqrt_one ▸ Real.sqrt_lt_sqrt zero_le_one ((one_lt_div hsum).mpr (by linarith))
    dsimp [v₁]; nlinarith
  have hv₂ : v₂ < vcf := by
    have hlt : Real.sqrt (2 * r₀ / (r₀ + r_f)) < 1 :=
      Real.sqrt_one ▸ Real.sqrt_lt_sqrt (div_nonneg (mul_nonneg zero_le_two hr₀.le) hsum.le)
        ((div_lt_one hsum).mpr (by linarith))
    dsimp [v₂]; nlinarith
  have hv₂_pos : 0 < v₂ :=
    mul_pos (Real.sqrt_pos.mpr (div_pos (mul_pos two_pos hr₀) hsum)) hvcf
  let q₁ : ℝ → ℝ := fun θ ↦ vc₀ ^ 2 + v₁ ^ 2 - 2 * vc₀ * v₁ * Real.cos θ
  let q₂ : ℝ → ℝ := fun θ ↦ vcf ^ 2 + v₂ ^ 2 - 2 * vcf * v₂ * Real.cos (inc - θ)
  have hq₁_pos : ∀ θ, 0 < q₁ θ := fun θ ↦ by
    have hcos : Real.cos θ ≤ 1 := Real.cos_le_one θ
    have hprod : 0 < vc₀ * v₁ := mul_pos hvc₀ (hvc₀.trans hv₁)
    dsimp [q₁]; nlinarith [sq_pos_of_pos (sub_pos.mpr hv₁)]
  have hq₂_pos : ∀ θ, 0 < q₂ θ := fun θ ↦ by
    have hcos : Real.cos (inc - θ) ≤ 1 := Real.cos_le_one (inc - θ)
    have hprod : 0 < vcf * v₂ := mul_pos hvcf hv₂_pos
    dsimp [q₂]; nlinarith [sq_pos_of_pos (sub_pos.mpr hv₂)]
  have hderiv (θ : ℝ) :
      HasDerivAt (nodalTwoImpulseSplitDeltaV mu r₀ r_f inc)
        (vc₀ * v₁ * Real.sin θ / Real.sqrt (q₁ θ) -
          vcf * v₂ * Real.sin (inc - θ) / Real.sqrt (q₂ θ)) θ := by
    have hd1 : HasDerivAt (fun t ↦ Real.sqrt (q₁ t))
        ((2 * vc₀ * v₁ * Real.sin θ) / (2 * Real.sqrt (q₁ θ))) θ := by
      have hcos : HasDerivAt (fun t : ℝ ↦ (2 * vc₀ * v₁) * Real.cos t)
          ((2 * vc₀ * v₁) * (-Real.sin θ)) θ := (Real.hasDerivAt_cos θ).const_mul (2 * vc₀ * v₁)
      have hq : HasDerivAt q₁ (0 - (2 * vc₀ * v₁) * (-Real.sin θ)) θ :=
        (hasDerivAt_const θ (vc₀ ^ 2 + v₁ ^ 2)).sub hcos
      exact ((Real.hasDerivAt_sqrt (hq₁_pos θ).ne').comp θ hq).congr_deriv (by ring)
    have hd2 : HasDerivAt (fun t ↦ Real.sqrt (q₂ t))
        (-(2 * vcf * v₂ * Real.sin (inc - θ)) / (2 * Real.sqrt (q₂ θ))) θ := by
      have hsub : HasDerivAt (fun t : ℝ ↦ inc - t) (-1) θ := (hasDerivAt_id θ).const_sub inc
      have hcos : HasDerivAt (fun t : ℝ ↦ (2 * vcf * v₂) * Real.cos (inc - t))
          ((2 * vcf * v₂) * (-Real.sin (inc - θ) * (-1))) θ :=
        ((Real.hasDerivAt_cos (inc - θ)).comp θ hsub).const_mul (2 * vcf * v₂)
      have hq : HasDerivAt q₂ (0 - (2 * vcf * v₂) * (-Real.sin (inc - θ) * (-1))) θ :=
        (hasDerivAt_const θ (vcf ^ 2 + v₂ ^ 2)).sub hcos
      exact ((Real.hasDerivAt_sqrt (hq₂_pos θ).ne').comp θ hq).congr_deriv (by ring)
    have hadd := hd1.add hd2
    convert hadd using 1
    · funext t; rfl
    · ring
  have hsin_inc : 0 < Real.sin inc := Real.sin_pos_of_pos_of_lt_pi hinc.1 hinc.2
  let d0 : ℝ := vc₀ * v₁ * Real.sin 0 / Real.sqrt (q₁ 0) -
    vcf * v₂ * Real.sin (inc - 0) / Real.sqrt (q₂ 0)
  let dinc : ℝ := vc₀ * v₁ * Real.sin inc / Real.sqrt (q₁ inc) -
    vcf * v₂ * Real.sin (inc - inc) / Real.sqrt (q₂ inc)
  have hd0_neg : d0 < 0 := by
    dsimp [d0]; rw [Real.sin_zero, mul_zero, zero_div, zero_sub, sub_zero, neg_lt_zero]
    exact div_pos (mul_pos (mul_pos hvcf hv₂_pos) hsin_inc) (Real.sqrt_pos.mpr (hq₂_pos 0))
  have hdinc_pos : 0 < dinc := by
    dsimp [dinc]; rw [sub_self, Real.sin_zero, mul_zero, zero_div, sub_zero]
    exact div_pos (mul_pos (mul_pos hvc₀ (hvc₀.trans hv₁)) hsin_inc)
      (Real.sqrt_pos.mpr (hq₁_pos inc))
  have h_near_zero : ∃ δ ∈ Set.Ioo 0 inc,
      nodalTwoImpulseSplitDeltaV mu r₀ r_f inc δ <
        nodalTwoImpulseSplitDeltaV mu r₀ r_f inc 0 := by
    obtain ⟨ε, hε, hball⟩ :=
      Metric.tendsto_nhdsWithin_nhds.mp ((hderiv 0).tendsto_slope_zero_right) (-d0)
        (neg_pos.mpr hd0_neg)
    let δ := min (ε / 2) (inc / 2)
    have hδ0 : 0 < δ := lt_min (half_pos hε) (half_pos hinc.1)
    have hδ_lt_inc : δ < inc := (min_le_right _ _).trans_lt (half_lt_self hinc.1)
    have hdist := hball (Set.mem_Ioi.mpr hδ0) (by
      rw [Real.dist_eq, sub_zero, abs_of_pos hδ0]
      exact (min_le_left _ _).trans_lt (half_lt_self hε))
    rw [Real.dist_eq, abs_lt, smul_eq_mul, zero_add] at hdist
    have hq : δ⁻¹ * (nodalTwoImpulseSplitDeltaV mu r₀ r_f inc δ -
        nodalTwoImpulseSplitDeltaV mu r₀ r_f inc 0) < 0 := by
      linarith [hdist.2]
    have hlt : nodalTwoImpulseSplitDeltaV mu r₀ r_f inc δ -
        nodalTwoImpulseSplitDeltaV mu r₀ r_f inc 0 < 0 := by
      have hpos := mul_neg_of_pos_of_neg hδ0 hq
      rwa [← mul_assoc, mul_inv_cancel₀ hδ0.ne', one_mul] at hpos
    exact ⟨δ, ⟨hδ0, hδ_lt_inc⟩, sub_lt_zero.mp hlt⟩
  have h_near_inc : ∃ δ ∈ Set.Ioo 0 inc,
      nodalTwoImpulseSplitDeltaV mu r₀ r_f inc δ <
        nodalTwoImpulseSplitDeltaV mu r₀ r_f inc inc := by
    obtain ⟨ε, hε, hball⟩ :=
      Metric.tendsto_nhdsWithin_nhds.mp ((hderiv inc).tendsto_slope_zero_left) dinc hdinc_pos
    let η := min (ε / 2) (inc / 2)
    have hη0 : 0 < η := lt_min (half_pos hε) (half_pos hinc.1)
    have hη_lt_inc : η < inc := (min_le_right _ _).trans_lt (half_lt_self hinc.1)
    have hdist := hball (Set.mem_Iio.mpr (neg_lt_zero.mpr hη0)) (by
      rw [Real.dist_eq, sub_zero, abs_neg, abs_of_pos hη0]
      exact (min_le_left _ _).trans_lt (half_lt_self hε))
    rw [Real.dist_eq, abs_lt, smul_eq_mul] at hdist
    simp only [← sub_eq_add_neg] at hdist
    have hq : 0 < (-η)⁻¹ * (nodalTwoImpulseSplitDeltaV mu r₀ r_f inc (inc - η) -
        nodalTwoImpulseSplitDeltaV mu r₀ r_f inc inc) := by
      linarith [hdist.1]
    have hmul : nodalTwoImpulseSplitDeltaV mu r₀ r_f inc (inc - η) -
        nodalTwoImpulseSplitDeltaV mu r₀ r_f inc inc < 0 := by
      have hneg := mul_neg_of_neg_of_pos (neg_lt_zero.mpr hη0) hq
      rwa [← mul_assoc, mul_inv_cancel₀ (neg_ne_zero.mpr hη0.ne'), one_mul] at hneg
    exact ⟨inc - η, ⟨sub_pos.mpr hη_lt_inc, sub_lt_self inc hη0⟩, sub_lt_zero.mp hmul⟩
  obtain ⟨θ₁, hθ₁_mem, hθ₁_eq⟩ := exists_mem_Icc_nodalTwoImpulseOptDeltaV_eq mu r₀ r_f hinc.1.le
  obtain ⟨δ₀, hδ₀_mem, hδ₀_lt⟩ := h_near_zero
  obtain ⟨δ₁, hδ₁_mem, hδ₁_lt⟩ := h_near_inc
  have hlt0 : nodalTwoImpulseSplitDeltaV mu r₀ r_f inc θ₁ <
      nodalTwoImpulseSplitDeltaV mu r₀ r_f inc 0 := by
    calc nodalTwoImpulseSplitDeltaV mu r₀ r_f inc θ₁
        = nodalTwoImpulseOptDeltaV mu r₀ r_f inc := hθ₁_eq
      _ ≤ nodalTwoImpulseSplitDeltaV mu r₀ r_f inc δ₀ :=
        nodalTwoImpulseOptDeltaV_le mu r₀ r_f inc δ₀ (Set.Ioo_subset_Icc_self hδ₀_mem)
      _ < nodalTwoImpulseSplitDeltaV mu r₀ r_f inc 0 := hδ₀_lt
  have hlt1 : nodalTwoImpulseSplitDeltaV mu r₀ r_f inc θ₁ <
      nodalTwoImpulseSplitDeltaV mu r₀ r_f inc inc := by
    calc nodalTwoImpulseSplitDeltaV mu r₀ r_f inc θ₁
        = nodalTwoImpulseOptDeltaV mu r₀ r_f inc := hθ₁_eq
      _ ≤ nodalTwoImpulseSplitDeltaV mu r₀ r_f inc δ₁ :=
        nodalTwoImpulseOptDeltaV_le mu r₀ r_f inc δ₁ (Set.Ioo_subset_Icc_self hδ₁_mem)
      _ < nodalTwoImpulseSplitDeltaV mu r₀ r_f inc inc := hδ₁_lt
  refine ⟨θ₁, ⟨lt_of_le_of_ne hθ₁_mem.1 (fun h ↦ by subst h; exact hlt0.false),
    lt_of_le_of_ne hθ₁_mem.2 (fun h ↦ by subst h; exact hlt1.false)⟩, hθ₁_eq, hlt0, hlt1⟩

/-- Every minimizer `θ₁ ∈ [0, inc]` of `nodalTwoImpulseSplitDeltaV` lies strictly in `(0, inc)`
whenever `0 < mu`, `0 < r₀ < r_f`, and `inc ∈ (0, π)`. -/
theorem mem_Ioo_of_nodalTwoImpulseSplitDeltaV_eq_opt {mu r₀ r_f inc θ₁ : ℝ}
    (hmu : 0 < mu) (hr₀ : 0 < r₀) (hrf : r₀ < r_f) (hinc : inc ∈ Set.Ioo 0 Real.pi)
    (hθ₁_mem : θ₁ ∈ Set.Icc 0 inc)
    (hθ₁_eq : nodalTwoImpulseSplitDeltaV mu r₀ r_f inc θ₁ =
      nodalTwoImpulseOptDeltaV mu r₀ r_f inc) :
    θ₁ ∈ Set.Ioo 0 inc := by
  obtain ⟨θ₀, _, hopt, hlt0, hlt1⟩ :=
    exists_nodalTwoImpulseSplitDeltaV_lt_endpoints hmu hr₀ hrf hinc
  rw [hopt, ← hθ₁_eq] at hlt0 hlt1
  exact ⟨lt_of_le_of_ne hθ₁_mem.1 (fun h ↦ by rw [← h] at hlt0; exact hlt0.false),
    lt_of_le_of_ne hθ₁_mem.2 (fun h ↦ by rw [h] at hlt1; exact hlt1.false)⟩

/-! ### Nodal three-impulse split-inclination transfer cost and exact Point-E threshold -/

/-- Three-impulse nodal bi-elliptic coaxial circular transfer cost through intermediate apoapsis
`r_b` with inclination-change splits `(θ₁, θ₂, θ₃)`. -/
noncomputable def nodalThreeImpulseSplitDeltaV (mu r₀ r_f r_b θ₁ θ₂ θ₃ : ℝ) : ℝ :=
  let vc₀ := Real.sqrt (mu / r₀)
  let vcf := Real.sqrt (mu / r_f)
  let vp₁ := Real.sqrt (2 * r_b / (r₀ + r_b)) * vc₀
  let va₁ := Real.sqrt (2 * r₀ / (r₀ + r_b)) * Real.sqrt (mu / r_b)
  let va₃ := Real.sqrt (2 * r_f / (r_f + r_b)) * Real.sqrt (mu / r_b)
  let vp₃ := Real.sqrt (2 * r_b / (r_f + r_b)) * vcf
  Real.sqrt (vc₀ ^ 2 + vp₁ ^ 2 - 2 * vc₀ * vp₁ * Real.cos θ₁) +
    Real.sqrt (va₁ ^ 2 + va₃ ^ 2 - 2 * va₁ * va₃ * Real.cos θ₂) +
    Real.sqrt (vcf ^ 2 + vp₃ ^ 2 - 2 * vcf * vp₃ * Real.cos θ₃)

lemma nodalThreeImpulseSplitDeltaV_def (mu r₀ r_f r_b θ₁ θ₂ θ₃ : ℝ) :
    nodalThreeImpulseSplitDeltaV mu r₀ r_f r_b θ₁ θ₂ θ₃ =
      let vc₀ := Real.sqrt (mu / r₀)
      let vcf := Real.sqrt (mu / r_f)
      let vp₁ := Real.sqrt (2 * r_b / (r₀ + r_b)) * vc₀
      let va₁ := Real.sqrt (2 * r₀ / (r₀ + r_b)) * Real.sqrt (mu / r_b)
      let va₃ := Real.sqrt (2 * r_f / (r_f + r_b)) * Real.sqrt (mu / r_b)
      let vp₃ := Real.sqrt (2 * r_b / (r_f + r_b)) * vcf
      Real.sqrt (vc₀ ^ 2 + vp₁ ^ 2 - 2 * vc₀ * vp₁ * Real.cos θ₁) +
        Real.sqrt (va₁ ^ 2 + va₃ ^ 2 - 2 * va₁ * va₃ * Real.cos θ₂) +
        Real.sqrt (vcf ^ 2 + vp₃ ^ 2 - 2 * vcf * vp₃ * Real.cos θ₃) := by rfl

/-- Coplanar reduction (`θ₁ = θ₂ = θ₃ = 0`): `nodalThreeImpulseSplitDeltaV` equals
`biEllipticDeltaV mu r₀ r_f r_b` (`0 < r₀ ≤ r_f ≤ r_b`). -/
theorem nodalThreeImpulseSplitDeltaV_zeros (mu : ℝ) {r₀ r_f r_b : ℝ} (hr₀ : 0 < r₀)
    (hrf : r₀ ≤ r_f) (hrb : r_f ≤ r_b) :
    nodalThreeImpulseSplitDeltaV mu r₀ r_f r_b 0 0 0 = biEllipticDeltaV mu r₀ r_f r_b := by
  have hr_f : 0 < r_f := hr₀.trans_le hrf
  have hr_b : 0 < r_b := hr_f.trans_le hrb
  have hge1 : 1 ≤ Real.sqrt (2 * r_b / (r₀ + r_b)) :=
    Real.sqrt_one ▸ Real.sqrt_le_sqrt ((one_le_div (add_pos hr₀ hr_b)).mpr (by linarith))
  have hge3 : 1 ≤ Real.sqrt (2 * r_b / (r_f + r_b)) :=
    Real.sqrt_one ▸ Real.sqrt_le_sqrt ((one_le_div (add_pos hr_f hr_b)).mpr (by linarith))
  have hle2 : Real.sqrt (2 * r₀ / (r₀ + r_b)) ≤ Real.sqrt (2 * r_f / (r_f + r_b)) := by
    refine Real.sqrt_le_sqrt ?_
    rw [div_le_div_iff₀ (add_pos hr₀ hr_b) (add_pos hr_f hr_b)]
    nlinarith
  rw [nodalThreeImpulseSplitDeltaV_def, biEllipticDeltaV_def]
  dsimp; rw [Real.cos_zero, mul_one, mul_one, mul_one]
  have s1 : Real.sqrt (mu / r₀) ^ 2 +
        (Real.sqrt (2 * r_b / (r₀ + r_b)) * Real.sqrt (mu / r₀)) ^ 2 -
        2 * Real.sqrt (mu / r₀) * (Real.sqrt (2 * r_b / (r₀ + r_b)) * Real.sqrt (mu / r₀)) =
      ((Real.sqrt (2 * r_b / (r₀ + r_b)) - 1) * Real.sqrt (mu / r₀)) ^ 2 := by ring
  have s2 : (Real.sqrt (2 * r₀ / (r₀ + r_b)) * Real.sqrt (mu / r_b)) ^ 2 +
        (Real.sqrt (2 * r_f / (r_f + r_b)) * Real.sqrt (mu / r_b)) ^ 2 -
        2 * (Real.sqrt (2 * r₀ / (r₀ + r_b)) * Real.sqrt (mu / r_b)) *
          (Real.sqrt (2 * r_f / (r_f + r_b)) * Real.sqrt (mu / r_b)) =
      ((Real.sqrt (2 * r_f / (r_f + r_b)) - Real.sqrt (2 * r₀ / (r₀ + r_b))) *
        Real.sqrt (mu / r_b)) ^ 2 := by ring
  have s3 : Real.sqrt (mu / r_f) ^ 2 +
        (Real.sqrt (2 * r_b / (r_f + r_b)) * Real.sqrt (mu / r_f)) ^ 2 -
        2 * Real.sqrt (mu / r_f) * (Real.sqrt (2 * r_b / (r_f + r_b)) * Real.sqrt (mu / r_f)) =
      ((Real.sqrt (2 * r_b / (r_f + r_b)) - 1) * Real.sqrt (mu / r_f)) ^ 2 := by ring
  rw [s1, s2, s3, Real.sqrt_sq (mul_nonneg (by linarith) (Real.sqrt_nonneg _)),
    Real.sqrt_sq (mul_nonneg (by linarith) (Real.sqrt_nonneg _)),
    Real.sqrt_sq (mul_nonneg (by linarith) (Real.sqrt_nonneg _))]

/-- Equal-radius symmetric plane-change reduction (`r_f = r₀`, `(θ₁, θ₂, θ₃) = (0, inc, 0)`):
`nodalThreeImpulseSplitDeltaV` equals `symmetricBiEllipticInclinationDeltaV mu r₀ r_b inc`. -/
theorem nodalThreeImpulseSplitDeltaV_eq_radius (mu : ℝ) {r₀ r_b inc : ℝ} (hr₀ : 0 < r₀)
    (hrb : r₀ ≤ r_b) (hinc : inc ∈ Set.Icc 0 Real.pi) :
    nodalThreeImpulseSplitDeltaV mu r₀ r₀ r_b 0 inc 0 =
      symmetricBiEllipticInclinationDeltaV mu r₀ r_b inc := by
  have hr_b : 0 < r_b := hr₀.trans_le hrb
  have hsum : 0 < r₀ + r_b := add_pos hr₀ hr_b
  have hge1 : 1 ≤ Real.sqrt (2 * r_b / (r₀ + r_b)) :=
    Real.sqrt_one ▸ Real.sqrt_le_sqrt ((one_le_div hsum).mpr (by linarith))
  have hsin : 0 ≤ Real.sin (inc / 2) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (div_nonneg hinc.1 zero_le_two)
      (by linarith [hinc.2, Real.pi_pos])
  have hcos_half : 1 - Real.cos inc = 2 * Real.sin (inc / 2) ^ 2 := by
    have h := Real.cos_two_mul (inc / 2)
    have hsq := Real.cos_sq_add_sin_sq (inc / 2)
    rw [show 2 * (inc / 2) = inc by ring] at h; linarith
  have hspd : Real.sqrt (2 * r₀ / (r₀ + r_b)) * Real.sqrt (mu / r_b) =
      Real.sqrt (2 * r₀ ^ 2 / (r_b * (r₀ + r_b))) * Real.sqrt (mu / r₀) := by
    by_cases hmu : 0 ≤ mu
    · rw [← Real.sqrt_mul (div_nonneg (mul_nonneg zero_le_two hr₀.le) hsum.le),
        ← Real.sqrt_mul (div_nonneg (mul_nonneg zero_le_two (sq_nonneg r₀)) (mul_pos hr_b hsum).le)]
      congr 1; field_simp [hr₀.ne', hr_b.ne', hsum.ne']
    · have hmu_le : mu ≤ 0 := le_of_not_ge hmu
      rw [Real.sqrt_eq_zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg hmu_le hr_b.le),
        Real.sqrt_eq_zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg hmu_le hr₀.le),
        mul_zero, mul_zero]
  rw [nodalThreeImpulseSplitDeltaV_def, symmetricBiEllipticInclinationDeltaV_def,
    circularOrbitalSpeed_def]
  dsimp; simp only [Real.cos_zero, mul_one]
  have s1 : Real.sqrt (mu / r₀) ^ 2 +
        (Real.sqrt (2 * r_b / (r₀ + r_b)) * Real.sqrt (mu / r₀)) ^ 2 -
        2 * Real.sqrt (mu / r₀) * (Real.sqrt (2 * r_b / (r₀ + r_b)) * Real.sqrt (mu / r₀)) =
      ((Real.sqrt (2 * r_b / (r₀ + r_b)) - 1) * Real.sqrt (mu / r₀)) ^ 2 := by ring
  have s2 : (Real.sqrt (2 * r₀ / (r₀ + r_b)) * Real.sqrt (mu / r_b)) ^ 2 +
        (Real.sqrt (2 * r₀ / (r₀ + r_b)) * Real.sqrt (mu / r_b)) ^ 2 -
        2 * (Real.sqrt (2 * r₀ / (r₀ + r_b)) * Real.sqrt (mu / r_b)) *
          (Real.sqrt (2 * r₀ / (r₀ + r_b)) * Real.sqrt (mu / r_b)) * Real.cos inc =
      (2 * Real.sin (inc / 2) *
        (Real.sqrt (2 * r₀ / (r₀ + r_b)) * Real.sqrt (mu / r_b))) ^ 2 := by
    calc _ = 2 * (Real.sqrt (2 * r₀ / (r₀ + r_b)) * Real.sqrt (mu / r_b)) ^ 2 *
          (1 - Real.cos inc) := by ring
      _ = 2 * (Real.sqrt (2 * r₀ / (r₀ + r_b)) * Real.sqrt (mu / r_b)) ^ 2 *
          (2 * Real.sin (inc / 2) ^ 2) := by rw [hcos_half]
      _ = _ := by ring
  rw [s1, s2, Real.sqrt_sq (mul_nonneg (by linarith) (Real.sqrt_nonneg _)),
    Real.sqrt_sq (mul_nonneg (mul_nonneg zero_le_two hsin)
      (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))), hspd]
  ring

/-- Boundary collapse `r_b = r_f` (`θ₂ = inc - θ₁`, `θ₃ = 0`): the third impulse vanishes and
`nodalThreeImpulseSplitDeltaV` recovers `nodalTwoImpulseSplitDeltaV` (`0 < r_f`). -/
theorem nodalThreeImpulseSplitDeltaV_eq_rf {mu r₀ r_f : ℝ} (hrf : 0 < r_f) (inc θ₁ : ℝ) :
    nodalThreeImpulseSplitDeltaV mu r₀ r_f r_f θ₁ (inc - θ₁) 0 =
      nodalTwoImpulseSplitDeltaV mu r₀ r_f inc θ₁ := by
  have hr2 : 2 * r_f / (r_f + r_f) = 1 := by field_simp [hrf.ne']; ring
  rw [nodalThreeImpulseSplitDeltaV_def, nodalTwoImpulseSplitDeltaV_def]
  dsimp; rw [hr2, Real.sqrt_one, one_mul, Real.cos_zero, mul_one]
  have hz : Real.sqrt (mu / r_f) ^ 2 + Real.sqrt (mu / r_f) ^ 2 -
      2 * Real.sqrt (mu / r_f) * Real.sqrt (mu / r_f) = 0 := by ring
  rw [hz, Real.sqrt_zero, add_zero]
  congr 1; congr 1; ring

/-! ### Exact equal-radius Point-E threshold ($i = \pi / 3 = 60^\circ$) -/

/-- Exact factored comparison between symmetric equal-radius three-impulse bi-elliptic cost and
the equal-radius bi-parabolic escape-return limit (`0 ≤ mu`, `0 < r₀ < r_b`). -/
theorem symmetricBiEllipticInclinationDeltaV_sub_biParabolicDeltaV {mu r₀ r_b : ℝ} (_hmu : 0 ≤ mu)
    (hr₀ : 0 < r₀) (hrb : r₀ < r_b) (inc : ℝ) :
    let γ := r_b / r₀
    symmetricBiEllipticInclinationDeltaV mu r₀ r_b inc - biParabolicDeltaV mu r₀ r₀ =
      2 * Real.sqrt 2 * circularOrbitalSpeed mu r₀ / Real.sqrt (γ * (1 + γ)) *
        (Real.sin (inc / 2) - Real.sqrt γ / (Real.sqrt γ + Real.sqrt (1 + γ))) := by
  intro γ
  have hγ : 1 < γ := (one_lt_div hr₀).mpr hrb
  have hγ0 : 0 < γ := zero_lt_one.trans hγ
  have h1γ : 0 < 1 + γ := by positivity
  have hsum : 0 < r₀ + r_b := add_pos hr₀ (hr₀.trans hrb)
  have h1γ_eq : 1 + γ = (r₀ + r_b) / r₀ := by dsimp [γ]; field_simp [hr₀.ne']
  have hrat : 2 * r_b / (r₀ + r_b) = 2 * γ / (1 + γ) := by
    rw [h1γ_eq]; dsimp [γ]; field_simp [hr₀.ne', hsum.ne']
  have hrat₂ : 2 * r₀ ^ 2 / (r_b * (r₀ + r_b)) = 2 / (γ * (1 + γ)) := by
    rw [h1γ_eq]; dsimp [γ]; field_simp [hr₀.ne', (hr₀.trans hrb).ne', hsum.ne']
  have hspd : Real.sqrt (2 * r₀ ^ 2 / (r_b * (r₀ + r_b))) =
      Real.sqrt 2 / Real.sqrt (γ * (1 + γ)) := by
    rw [hrat₂, Real.sqrt_div zero_le_two]
  have hconj : Real.sqrt (2 * γ / (1 + γ)) - Real.sqrt 2 =
      -(Real.sqrt 2 / (Real.sqrt (1 + γ) * (Real.sqrt γ + Real.sqrt (1 + γ)))) := by
    have hpos_sum : 0 < Real.sqrt γ + Real.sqrt (1 + γ) := by positivity
    have h1 : Real.sqrt (2 * γ / (1 + γ)) = Real.sqrt 2 * Real.sqrt γ / Real.sqrt (1 + γ) := by
      rw [← Real.sqrt_mul zero_le_two γ, ← Real.sqrt_div (mul_nonneg zero_le_two hγ0.le)]
    rw [h1]; field_simp [hpos_sum.ne', (Real.sqrt_pos.mpr h1γ).ne']
    calc (Real.sqrt γ - Real.sqrt (1 + γ)) * (Real.sqrt γ + Real.sqrt (1 + γ))
        = Real.sqrt γ ^ 2 - Real.sqrt (1 + γ) ^ 2 := by ring
      _ = γ - (1 + γ) := by rw [Real.sq_sqrt hγ0.le, Real.sq_sqrt h1γ.le]
      _ = -1 := by ring
  have hbp : biParabolicDeltaV mu r₀ r₀ = 2 * (Real.sqrt 2 - 1) * circularOrbitalSpeed mu r₀ := by
    rw [biParabolicDeltaV_def, circularOrbitalSpeed_def]; ring
  have hdiff_grp :
      (2 * (Real.sqrt (2 * γ / (1 + γ)) - 1) * circularOrbitalSpeed mu r₀ +
        2 * Real.sin (inc / 2) * (Real.sqrt 2 / Real.sqrt (γ * (1 + γ))) *
          circularOrbitalSpeed mu r₀) -
        2 * (Real.sqrt 2 - 1) * circularOrbitalSpeed mu r₀ =
      2 * (Real.sqrt (2 * γ / (1 + γ)) - Real.sqrt 2) * circularOrbitalSpeed mu r₀ +
        2 * Real.sin (inc / 2) * (Real.sqrt 2 / Real.sqrt (γ * (1 + γ))) *
          circularOrbitalSpeed mu r₀ := by ring
  have hsplit : Real.sqrt (γ * (1 + γ)) = Real.sqrt γ * Real.sqrt (1 + γ) :=
    Real.sqrt_mul hγ0.le (1 + γ)
  rw [symmetricBiEllipticInclinationDeltaV_def, hbp, hrat, hspd, hdiff_grp, hconj, hsplit]
  have hne1 : Real.sqrt γ ≠ 0 := (Real.sqrt_pos.mpr hγ0).ne'
  have hne2 : Real.sqrt (1 + γ) ≠ 0 := (Real.sqrt_pos.mpr h1γ).ne'
  have hne3 : Real.sqrt γ + Real.sqrt (1 + γ) ≠ 0 := by positivity
  field_simp [hne1, hne2, hne3]
  ring

/-- **Point-E Bi-Parabolic Dominance ($i \ge \pi / 3 = 60^\circ$)**: at equal circular radii
(`r_f = r₀ > 0`), whenever `inc ∈ [π / 3, π]`, every finite-apoapsis symmetric three-impulse
bi-elliptic excursion (`r_b > r₀`) has strictly higher $\Delta v$ than the bi-parabolic limit. -/
theorem biParabolicDeltaV_lt_symmetricBiEllipticInclinationDeltaV_of_pi_div_three_le
    {mu r₀ r_b inc : ℝ} (hmu : 0 < mu) (hr₀ : 0 < r₀) (hrb : r₀ < r_b)
    (hinc : inc ∈ Set.Icc (Real.pi / 3) Real.pi) :
    biParabolicDeltaV mu r₀ r₀ < symmetricBiEllipticInclinationDeltaV mu r₀ r_b inc := by
  set γ := r_b / r₀
  have hγ : 1 < γ := (one_lt_div hr₀).mpr hrb
  have hγ0 : 0 < γ := zero_lt_one.trans hγ
  have hsqrt_lt : Real.sqrt γ < Real.sqrt (1 + γ) := Real.sqrt_lt_sqrt hγ0.le (by linarith)
  have hfrac_lt : Real.sqrt γ / (Real.sqrt γ + Real.sqrt (1 + γ)) < 1 / 2 := by
    rw [div_lt_div_iff₀ (by positivity) zero_lt_two]; linarith
  have hsin_ge : 1 / 2 ≤ Real.sin (inc / 2) := by
    rw [← Real.sin_pi_div_six]
    exact Real.strictMonoOn_sin.monotoneOn
      ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
      ⟨by linarith [hinc.1, Real.pi_pos], by linarith [hinc.2]⟩
      (by linarith [hinc.1])
  have hdiff_pos : 0 < Real.sin (inc / 2) - Real.sqrt γ / (Real.sqrt γ + Real.sqrt (1 + γ)) := by
    linarith
  have hsub := symmetricBiEllipticInclinationDeltaV_sub_biParabolicDeltaV hmu.le hr₀ hrb inc
  have hpref_pos :
      0 < 2 * Real.sqrt 2 * circularOrbitalSpeed mu r₀ / Real.sqrt (γ * (1 + γ)) :=
    div_pos (mul_pos (mul_pos two_pos (Real.sqrt_pos.mpr zero_lt_two))
      (circularOrbitalSpeed_pos hmu hr₀)) (Real.sqrt_pos.mpr (by positivity))
  linarith [mul_pos hpref_pos hdiff_pos]

/-- **Point-E Finite-Apoapsis Bi-Elliptic Regime ($0 \le i < \pi / 3 = 60^\circ$)**: at equal
circular radii (`r_f = r₀ > 0`), whenever `inc ∈ [0, π / 3)`, all sufficiently large finite
apoapses `r_b > R` strictly outperform the bi-parabolic limit. -/
theorem exists_gt_forall_symmetricBiEllipticInclinationDeltaV_lt_biParabolicDeltaV
    {mu r₀ inc : ℝ} (hmu : 0 < mu) (hr₀ : 0 < r₀)
    (hinc : inc ∈ Set.Ico 0 (Real.pi / 3)) :
    ∃ R > r₀, ∀ r_b > R,
      symmetricBiEllipticInclinationDeltaV mu r₀ r_b inc < biParabolicDeltaV mu r₀ r₀ := by
  have hsin_lt : Real.sin (inc / 2) < 1 / 2 := by
    rw [← Real.sin_pi_div_six]
    exact Real.strictMonoOn_sin
      ⟨by linarith [hinc.1, Real.pi_pos], by linarith [hinc.2, Real.pi_pos]⟩
      ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
      (by linarith [hinc.2])
  have hlim : Filter.Tendsto
      (fun γ : ℝ ↦ Real.sqrt γ / (Real.sqrt γ + Real.sqrt (1 + γ)))
      Filter.atTop (nhds (1 / 2)) := by
    have hinv : Filter.Tendsto (fun γ : ℝ ↦ 1 / γ) Filter.atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop Filter.tendsto_id
    have hrad : Filter.Tendsto (fun γ : ℝ ↦ 1 + Real.sqrt (1 + 1 / γ)) Filter.atTop
        (nhds (1 + Real.sqrt (1 + 0))) :=
      tendsto_const_nhds.add ((tendsto_const_nhds.add hinv).sqrt)
    rw [add_zero, Real.sqrt_one, one_add_one_eq_two] at hrad
    have hinv2 : Filter.Tendsto (fun γ : ℝ ↦ 1 / (1 + Real.sqrt (1 + 1 / γ))) Filter.atTop
        (nhds (1 / 2)) :=
      (tendsto_const_nhds (x := (1 : ℝ))).div hrad two_ne_zero
    refine hinv2.congr' (Filter.eventually_atTop.mpr ⟨1, fun γ hγ ↦ ?_⟩)
    dsimp only
    have hγ0 : 0 < γ := zero_lt_one.trans_le hγ
    have h1γ : Real.sqrt (1 + γ) = Real.sqrt γ * Real.sqrt (1 + 1 / γ) := by
      rw [← Real.sqrt_mul hγ0.le (1 + 1 / γ)]
      congr 1; field_simp [hγ0.ne']; ring
    rw [h1γ, ← mul_one_add, div_mul_eq_div_div, div_self (Real.sqrt_pos.mpr hγ0).ne']
  have hev := hlim.eventually (lt_mem_nhds hsin_lt)
  rw [Filter.eventually_atTop] at hev
  obtain ⟨Γ₀, hΓ₀⟩ := hev
  refine ⟨max 2 (Γ₀ + 1) * r₀, by nlinarith [le_max_left (2 : ℝ) (Γ₀ + 1)], fun r_b hrb ↦ ?_⟩
  have hrb_gt : r₀ < r_b := by nlinarith [le_max_left (2 : ℝ) (Γ₀ + 1)]
  have hrb_pos : 0 < r_b := hr₀.trans hrb_gt
  have hγ_gt : Γ₀ < r_b / r₀ := (lt_div_iff₀ hr₀).mpr (lt_of_le_of_lt
    (mul_le_mul_of_nonneg_right (by linarith [le_max_right (2 : ℝ) (Γ₀ + 1)]) hr₀.le) hrb)
  have hdiff_neg : Real.sin (inc / 2) -
      Real.sqrt (r_b / r₀) / (Real.sqrt (r_b / r₀) + Real.sqrt (1 + r_b / r₀)) < 0 :=
    sub_neg.mpr (hΓ₀ (r_b / r₀) hγ_gt.le)
  have hsub := symmetricBiEllipticInclinationDeltaV_sub_biParabolicDeltaV hmu.le hr₀ hrb_gt inc
  have hpref_pos :
      0 < 2 * Real.sqrt 2 * circularOrbitalSpeed mu r₀ /
        Real.sqrt (r_b / r₀ * (1 + r_b / r₀)) :=
    div_pos (mul_pos (mul_pos two_pos (Real.sqrt_pos.mpr zero_lt_two))
      (circularOrbitalSpeed_pos hmu hr₀))
      (Real.sqrt_pos.mpr (mul_pos (div_pos hrb_pos hr₀) (by positivity)))
  linarith [mul_neg_of_pos_of_neg hpref_pos hdiff_neg]

end Dynamics
end
