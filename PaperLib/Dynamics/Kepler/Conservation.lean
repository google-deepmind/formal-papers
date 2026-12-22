module

public import PaperLib.Dynamics.Kepler.GaussVariational

import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Unperturbed Kepler Conservation Laws and Orbital Witnesses

Specific mechanical energy `Dynamics.specificEnergy`, the energy–eccentricity identity, energy
balance along perturbed planar two-body trajectories, unperturbed Kepler conservation laws (`h`,
`e_LRL`, `e`, `p`, `E`, constant periapsis angle `ω`, and true-anomaly rate `θ̇ = h / ‖r‖^2`),
and concrete circular, rational elliptic-apsis, and rectilinear zero-angular-momentum witnesses.

## Main declarations

- `Dynamics.specificEnergy`, `Dynamics.specificEnergy_def`, `Dynamics.specificEnergy_zero_pos`,
  `Dynamics.specificEnergy_zero_vel`, `Dynamics.eccentricity_sq_eq_one_add_specificEnergy`,
  `Dynamics.hasDerivAt_specificEnergy_of_perturbed`:
  specific mechanical energy, energy–eccentricity relation (valid for all angular momenta), and
  perturbed energy balance.
- `Dynamics.unperturbed_conservation`, `Dynamics.periapsisAngle_eq_of_unperturbed`,
  `Dynamics.hasDerivAt_trueAnomaly_of_unperturbed`,
  `Dynamics.hasDerivAt_trueAnomaly_of_unperturbed_on`:
  unperturbed Kepler first integrals, constancy of periapsis direction, and true-anomaly angular
  rate on order-connected intervals.
- `Dynamics.circularOrbit_witness`, `Dynamics.ellipticApsis_witness`,
  `Dynamics.rectilinearOrbit_witness`, `Dynamics.rectilinearOrbit_witness_special`:
  concrete circular, rational elliptic-apsis, and rectilinear zero-angular-momentum witnesses.

## References

* Andrea Carlo Morelli, Carmine Giordano, Riccardo Bonalli, Francesco Topputo, *Characterization
  of Singular Arcs in Spacecraft Trajectory Optimization*, arXiv:2311.04123 (2023) (source
  licensed under CC BY 4.0).
-/

@[expose] public section

namespace Dynamics

open scoped InnerProductSpace Topology

/-! ### Specific mechanical energy and unperturbed Kepler conservation laws -/

section UnperturbedConservation

private lemma eq_of_hasDerivWithinAt_zero_on_cons {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {f : ℝ → F} {J : Set ℝ} (hJ : J.OrdConnected)
    (hf : ∀ τ ∈ J, HasDerivWithinAt f 0 J τ) {s t : ℝ} (hs : s ∈ J) (ht : t ∈ J) :
    f t = f s := by
  have hle_eq : ∀ {a b : ℝ}, a ∈ J → b ∈ J → a ≤ b → f b = f a := by
    intro a b ha hb hab
    have hsub : Set.Icc a b ⊆ J := hJ.out ha hb
    have hbound := (convex_Icc a b).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun τ hτ ↦ (hf τ (hsub hτ)).mono hsub) (fun _ _ ↦ by rw [norm_zero])
      (Set.left_mem_Icc.mpr hab) (Set.right_mem_Icc.mpr hab)
    rw [zero_mul] at hbound
    exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm hbound (norm_nonneg _)))
  rcases le_total s t with hst | hts
  · exact hle_eq hs ht hst
  · exact (hle_eq ht hs hts).symm

/-- Specific mechanical energy $\mathcal{E} = \frac{1}{2} \|v\|^2 - \frac{\mu}{\|r\|}$ of a
planar Kepler state. -/
noncomputable def specificEnergy (μ : ℝ) (r v : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  ‖v‖ ^ 2 / 2 - μ / ‖r‖

/-- Definitional formula for `Dynamics.specificEnergy`. -/
lemma specificEnergy_def (μ : ℝ) (r v : EuclideanSpace ℝ (Fin 2)) :
    specificEnergy μ r v = ‖v‖ ^ 2 / 2 - μ / ‖r‖ := by rfl

@[simp, grind =]
lemma specificEnergy_zero_pos (μ : ℝ) (v : EuclideanSpace ℝ (Fin 2)) :
    specificEnergy μ 0 v = ‖v‖ ^ 2 / 2 := by simp [specificEnergy_def]

@[simp, grind =]
lemma specificEnergy_zero_vel (μ : ℝ) (r : EuclideanSpace ℝ (Fin 2)) :
    specificEnergy μ r 0 = -μ / ‖r‖ := by simp [specificEnergy_def, neg_div]

/-- Energy–eccentricity relation `e^2 = 1 + (2 h^2 / μ^2) * specificEnergy μ r v` for every
`μ ≠ 0` and `r ≠ 0` (including `h = 0`). -/
theorem eccentricity_sq_eq_one_add_specificEnergy {μ : ℝ} {r v : EuclideanSpace ℝ (Fin 2)}
    (hμ : μ ≠ 0) (hr : r ≠ 0) :
    eccentricity μ r v ^ 2 =
      1 + (2 * specificAngMom r v ^ 2 / μ ^ 2) * specificEnergy μ r v := by
  by_cases hh : specificAngMom r v = 0
  · rw [eccentricity_eq_one_of_specificAngMom_eq_zero μ hr hh, hh]; ring
  · have hrn : ‖r‖ ≠ 0 := norm_ne_zero_iff.mpr hr
    have h1c : 1 + eccentricityCos μ r v ≠ 0 := by
      rw [one_add_eccentricityCos_eq hμ hr]
      exact div_ne_zero (pow_ne_zero 2 hh) (mul_ne_zero hμ hrn)
    have hpyth := eccentricityCos_sq_add_eccentricitySin_sq (μ := μ) (v := v) hr
    have h1c_eq := one_add_eccentricityCos_eq (v := v) hμ hr
    rw [specificEnergy_def, norm_sq_velocity_eq_orbital hμ hr hh]
    have he_eq : (1 + eccentricityCos μ r v) ^ 2 + eccentricitySin μ r v ^ 2 =
        1 + 2 * eccentricityCos μ r v + eccentricity μ r v ^ 2 := by linarith [hpyth]
    rw [he_eq]
    have hmul : 2 * specificAngMom r v ^ 2 / μ ^ 2 *
        (μ / ‖r‖ * ((1 + 2 * eccentricityCos μ r v + eccentricity μ r v ^ 2) /
          (1 + eccentricityCos μ r v)) / 2 - μ / ‖r‖) =
        (specificAngMom r v ^ 2 / (μ * ‖r‖)) *
          ((1 + 2 * eccentricityCos μ r v + eccentricity μ r v ^ 2) /
            (1 + eccentricityCos μ r v) - 2) := by field_simp [hμ, hrn, h1c]
    rw [hmul, ← h1c_eq]
    field_simp [h1c]; ring

/-- Time derivative of specific mechanical energy along any perturbed two-body trajectory:
`d/dt specificEnergy = ⟪v t, aT t⟫_ℝ`. -/
theorem hasDerivAt_specificEnergy_of_perturbed {μ : ℝ} {r v aT : ℝ → EuclideanSpace ℝ (Fin 2)}
    {I : Set ℝ} (hsol : IsPerturbedKeplerSol μ r v aT I) {t : ℝ} (ht : t ∈ I) :
    HasDerivAt (fun s ↦ specificEnergy μ (r s) (v s)) ⟪v t, aT t⟫_ℝ t := by
  have hr := hsol.ne_zero ht
  have hrn : ‖r t‖ ≠ 0 := norm_ne_zero_iff.mpr hr
  have hv_sq : HasDerivAt (fun s ↦ ‖v s‖ ^ 2 / 2) ⟪v t, -(μ / ‖r t‖ ^ 3) • r t + aT t⟫_ℝ t := by
    refine ((hsol.hasDerivAt_vel ht).norm_sq.div_const 2).congr_deriv ?_; ring
  have hr_inv : HasDerivAt (fun s ↦ μ / ‖r s‖) (-(μ * ⟪r t, v t⟫_ℝ) / ‖r t‖ ^ 3) t := by
    have hnr := ((hasDerivAt_norm_of_ne_zero (hsol.hasDerivAt_pos ht) hr).inv hrn).const_mul μ
    refine (hnr.congr_of_eventuallyEq
      (.of_forall fun s ↦ (div_eq_mul_inv μ ‖r s‖).symm)).congr_deriv ?_
    field_simp [hrn]
  have he : HasDerivAt (fun s ↦ specificEnergy μ (r s) (v s))
      (⟪v t, -(μ / ‖r t‖ ^ 3) • r t + aT t⟫_ℝ - -(μ * ⟪r t, v t⟫_ℝ) / ‖r t‖ ^ 3) t :=
    (hv_sq.sub hr_inv).congr_of_eventuallyEq
      (.of_forall fun s ↦ (specificEnergy_def μ (r s) (v s)).symm)
  refine he.congr_deriv ?_
  rw [inner_add_right, real_inner_smul_right, real_inner_comm (v t) (r t)]
  field_simp [hrn]; ring

/-- **Unperturbed Kepler conservation laws**: along an unperturbed Kepler trajectory (`aT ≡ 0`) on
an order-connected interval `I` with `μ ≠ 0`, `specificAngMom`, `eccentricityVec`, `eccentricity`,
`orbitalParameter`, and `specificEnergy` are all constant on `I`. -/
theorem unperturbed_conservation {μ : ℝ} (hμ : μ ≠ 0)
    {r v : ℝ → EuclideanSpace ℝ (Fin 2)} {I : Set ℝ} (hI : I.OrdConnected)
    (hsol : IsPerturbedKeplerSol μ r v (fun _ ↦ 0) I) {t t₀ : ℝ} (ht : t ∈ I) (ht₀ : t₀ ∈ I) :
    specificAngMom (r t) (v t) = specificAngMom (r t₀) (v t₀) ∧
      eccentricityVec μ (r t) (v t) = eccentricityVec μ (r t₀) (v t₀) ∧
      eccentricity μ (r t) (v t) = eccentricity μ (r t₀) (v t₀) ∧
      orbitalParameter μ (r t) (v t) = orbitalParameter μ (r t₀) (v t₀) ∧
      specificEnergy μ (r t) (v t) = specificEnergy μ (r t₀) (v t₀) := by
  have hh : specificAngMom (r t) (v t) = specificAngMom (r t₀) (v t₀) := by
    refine eq_of_hasDerivWithinAt_zero_on_cons (f := fun s ↦ specificAngMom (r s) (v s))
      hI (fun τ hτ ↦ ?_) ht₀ ht
    have hd : HasDerivWithinAt (fun s ↦ specificAngMom (r s) (v s))
        (‖r τ‖ * transversePerturb (r τ) 0) I τ :=
      (hasDerivAt_specificAngMom_of_perturbed hsol hτ).hasDerivWithinAt
    rwa [transversePerturb_zero_right, mul_zero] at hd
  have hevec : eccentricityVec μ (r t) (v t) = eccentricityVec μ (r t₀) (v t₀) := by
    refine eq_of_hasDerivWithinAt_zero_on_cons (f := fun s ↦ eccentricityVec μ (r s) (v s))
      hI (fun τ hτ ↦ ?_) ht₀ ht
    have hd : HasDerivWithinAt (fun s ↦ eccentricityVec μ (r s) (v s)) _ I τ :=
      (hasDerivAt_eccentricityVec_of_perturbed hμ hsol hτ).hasDerivWithinAt
    simpa [radialPerturb_zero_right, transversePerturb_zero_right] using hd
  have he : eccentricity μ (r t) (v t) = eccentricity μ (r t₀) (v t₀) := by
    rw [eccentricity_def, eccentricity_def, hevec]
  have hp : orbitalParameter μ (r t) (v t) = orbitalParameter μ (r t₀) (v t₀) := by
    rw [orbitalParameter_def, orbitalParameter_def, hh]
  have hE : specificEnergy μ (r t) (v t) = specificEnergy μ (r t₀) (v t₀) := by
    refine eq_of_hasDerivWithinAt_zero_on_cons (f := fun s ↦ specificEnergy μ (r s) (v s))
      hI (fun τ hτ ↦ ?_) ht₀ ht
    have hd : HasDerivWithinAt (fun s ↦ specificEnergy μ (r s) (v s)) ⟪v τ, 0⟫_ℝ I τ :=
      (hasDerivAt_specificEnergy_of_perturbed hsol hτ).hasDerivWithinAt
    rwa [inner_zero_right] at hd
  exact ⟨hh, hevec, he, hp, hE⟩

private lemma deriv_eq_zero_of_const_cos_sin {θ : ℝ → ℝ} {θ' τ : ℝ} {I : Set ℝ}
    (hI_uniq : UniqueDiffOn ℝ I) (hτ : τ ∈ I) (hθ : HasDerivAt θ θ' τ)
    (hconst : ∀ s ∈ I, !₂[Real.cos (θ s), Real.sin (θ s)] = !₂[Real.cos (θ τ), Real.sin (θ τ)]) :
    θ' = 0 := by
  let e₀ : EuclideanSpace ℝ (Fin 2) := !₂[1, 0]
  let e₁ : EuclideanSpace ℝ (Fin 2) := !₂[0, 1]
  have hconst_vec : HasDerivWithinAt (fun s ↦ !₂[Real.cos (θ s), Real.sin (θ s)]) 0 I τ :=
    (hasDerivWithinAt_const τ I !₂[Real.cos (θ τ), Real.sin (θ τ)]).congr
      (fun s hs ↦ hconst s hs) rfl
  have htrig : HasDerivAt (fun s ↦ !₂[Real.cos (θ s), Real.sin (θ s)])
      ((-Real.sin (θ τ) * θ') • e₀ + (Real.cos (θ τ) * θ') • e₁) τ := by
    have heq : (fun s ↦ !₂[Real.cos (θ s), Real.sin (θ s)]) =
        fun s ↦ Real.cos (θ s) • e₀ + Real.sin (θ s) • e₁ := by
      funext s; ext i; fin_cases i <;> simp [e₀, e₁]
    rw [heq]
    exact (((Real.hasDerivAt_cos (θ τ)).comp τ hθ).smul_const e₀).add
      (((Real.hasDerivAt_sin (θ τ)).comp τ hθ).smul_const e₁)
  have hvec_zero : (-Real.sin (θ τ) * θ') • e₀ + (Real.cos (θ τ) * θ') • e₁ = 0 :=
    (hI_uniq τ hτ).eq_deriv I htrig.hasDerivWithinAt hconst_vec
  have h0 : -Real.sin (θ τ) * θ' = 0 := by
    simpa [e₀, e₁] using congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) hvec_zero
  have h1 : Real.cos (θ τ) * θ' = 0 := by
    simpa [e₀, e₁] using congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1) hvec_zero
  calc θ' = (Real.cos (θ τ) ^ 2 + Real.sin (θ τ) ^ 2) * θ' := by
        rw [Real.cos_sq_add_sin_sq, one_mul]
    _ = Real.cos (θ τ) * (Real.cos (θ τ) * θ') - Real.sin (θ τ) * (-Real.sin (θ τ) * θ') := by
        ring
    _ = 0 := by rw [h0, h1, mul_zero, mul_zero, sub_self]

/-- Along an unperturbed Kepler trajectory (`aT ≡ 0`) on an order-connected interval `I` with
`μ ≠ 0` and `eccentricityVec ≠ 0`, any polar angle `ω` of `eccentricityVec` differentiable on `I`
is constant on `I`. -/
theorem periapsisAngle_eq_of_unperturbed {μ : ℝ} (hμ : μ ≠ 0)
    {r v : ℝ → EuclideanSpace ℝ (Fin 2)} {I : Set ℝ} (hI : I.OrdConnected)
    (hsol : IsPerturbedKeplerSol μ r v (fun _ ↦ 0) I) {ω : ℝ → ℝ}
    (hω : ∀ τ ∈ I, ∃ ω', HasDerivAt ω ω' τ)
    (hdir : ∀ τ ∈ I,
      ‖eccentricityVec μ (r τ) (v τ)‖⁻¹ • eccentricityVec μ (r τ) (v τ) =
        !₂[Real.cos (ω τ), Real.sin (ω τ)])
    {t t₀ : ℝ} (ht : t ∈ I) (ht₀ : t₀ ∈ I) :
    ω t = ω t₀ := by
  rcases eq_or_ne t t₀ with rfl | hne
  · rfl
  have hI_conv : Convex ℝ I := hI.convex
  have hI_uniq : UniqueDiffOn ℝ I :=
    uniqueDiffOn_convex hI_conv (hI_conv.nontrivial_iff_nonempty_interior.mp ⟨t, ht, t₀, ht₀, hne⟩)
  refine eq_of_hasDerivWithinAt_zero_on_cons (f := ω) hI (fun τ hτ ↦ ?_) ht₀ ht
  obtain ⟨ω', hω'⟩ := hω τ hτ
  have hω'_zero : ω' = 0 := deriv_eq_zero_of_const_cos_sin hI_uniq hτ hω' fun s hs ↦ by
    have hevec := (unperturbed_conservation hμ hI hsol hs hτ).2.1
    rw [← hdir s hs, ← hdir τ hτ, hevec]
  exact hω'_zero ▸ hω'.hasDerivWithinAt

/-- Along an unperturbed Kepler trajectory (`aT ≡ 0`) with `0 < μ`, `0 < e`, and `h ≠ 0`, any
local differentiable true anomaly `θ` satisfies `θ̇(t) = h / ‖r t‖^2`. -/
theorem hasDerivAt_trueAnomaly_of_unperturbed {μ : ℝ} (hμ : 0 < μ)
    {r v : ℝ → EuclideanSpace ℝ (Fin 2)} {I : Set ℝ}
    (hsol : IsPerturbedKeplerSol μ r v (fun _ ↦ 0) I) {θ : ℝ → ℝ} {θ' t : ℝ} (ht : t ∈ I)
    (he_pos : 0 < eccentricity μ (r t) (v t)) (hh : specificAngMom (r t) (v t) ≠ 0)
    (hθ : HasDerivAt θ θ' t)
    (hcos : ∀ᶠ s in 𝓝 t,
      Real.cos (θ s) = eccentricityCos μ (r s) (v s) / eccentricity μ (r s) (v s))
    (hsin : ∀ᶠ s in 𝓝 t,
      Real.sin (θ s) = eccentricitySin μ (r s) (v s) / eccentricity μ (r s) (v s)) :
    θ' = specificAngMom (r t) (v t) / ‖r t‖ ^ 2 := by
  have h := hasDerivAt_trueAnomaly_of_perturbed hμ hsol ht he_pos hh hθ hcos hsin
  simpa [radialPerturb_zero_right, transversePerturb_zero_right] using h

/-- Global-interval true-anomaly rate along an unperturbed Kepler trajectory (`aT ≡ 0`) on a
nondegenerate order-connected interval `I` (`0 < μ`, `0 < e`), valid for ALL angular momenta
including `h = 0` at interior points `I ∈ 𝓝 t` (or whenever `h = 0` on all of `I`). -/
theorem hasDerivAt_trueAnomaly_of_unperturbed_on {μ : ℝ} (hμ : 0 < μ)
    {r v : ℝ → EuclideanSpace ℝ (Fin 2)} {I : Set ℝ}
    (hI : I.OrdConnected) (hI_nontriv : I.Nontrivial)
    (hsol : IsPerturbedKeplerSol μ r v (fun _ ↦ 0) I) {θ : ℝ → ℝ} {θ' t : ℝ} (ht : t ∈ I)
    (ht_nhds : I ∈ 𝓝 t ∨ specificAngMom (r t) (v t) = 0)
    (he_pos : 0 < eccentricity μ (r t) (v t)) (hθ : HasDerivAt θ θ' t)
    (hcos : ∀ s ∈ I,
      Real.cos (θ s) = eccentricityCos μ (r s) (v s) / eccentricity μ (r s) (v s))
    (hsin : ∀ s ∈ I,
      Real.sin (θ s) = eccentricitySin μ (r s) (v s) / eccentricity μ (r s) (v s)) :
    θ' = specificAngMom (r t) (v t) / ‖r t‖ ^ 2 := by
  by_cases hh : specificAngMom (r t) (v t) = 0
  · rw [hh, zero_div]
    have hI_conv : Convex ℝ I := hI.convex
    have hI_uniq : UniqueDiffOn ℝ I :=
      uniqueDiffOn_convex hI_conv (hI_conv.nontrivial_iff_nonempty_interior.mp hI_nontriv)
    refine deriv_eq_zero_of_const_cos_sin hI_uniq ht hθ fun s hs ↦ ?_
    have hhs : specificAngMom (r s) (v s) = 0 :=
      (unperturbed_conservation hμ.ne' hI hsol hs ht).1.trans hh
    have hrs := hsol.ne_zero hs
    have hrt := hsol.ne_zero ht
    have hcs : eccentricityCos μ (r s) (v s) = -1 := by
      have h1 := one_add_eccentricityCos_eq (v := v s) hμ.ne' hrs
      rw [hhs, zero_pow two_ne_zero, zero_div] at h1; linarith
    have hct : eccentricityCos μ (r t) (v t) = -1 := by
      have h1 := one_add_eccentricityCos_eq (v := v t) hμ.ne' hrt
      rw [hh, zero_pow two_ne_zero, zero_div] at h1; linarith
    ext i; fin_cases i
    · simp [hcos s hs, hcos t ht, hcs, hct,
        eccentricity_eq_one_of_specificAngMom_eq_zero μ hrs hhs,
        eccentricity_eq_one_of_specificAngMom_eq_zero μ hrt hh]
    · simp [hsin s hs, hsin t ht, eccentricitySin_eq hμ.ne' hrs, eccentricitySin_eq hμ.ne' hrt,
        hhs, hh]
  · have hnhds : I ∈ 𝓝 t := ht_nhds.resolve_right hh
    exact hasDerivAt_trueAnomaly_of_unperturbed hμ hsol ht he_pos hh hθ
      (Filter.Eventually.mono hnhds hcos) (Filter.Eventually.mono hnhds hsin)

end UnperturbedConservation

/-! ### Concrete circular, rational elliptic-apsis, and rectilinear witnesses -/

section Witnesses

private lemma norm_lp2_xAxis {a : ℝ} (ha : 0 ≤ a) : ‖!₂[a, 0]‖ = a := by
  rw [← sq_eq_sq₀ (norm_nonneg _) ha, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]; simp

/-- **Circular unperturbed witness** (`e ≡ 0`, `aT ≡ 0`): for any `μ > 0` and `R > 0` with
`Ω = √(μ / R ^ 3)`, `r(t) = (R cos(Ω t), R sin(Ω t))` and
`v(t) = (-R Ω sin(Ω t), R Ω cos(Ω t))` form a global unperturbed Kepler trajectory on `ℝ` with
constant radius `R`, angular momentum `√(μ R)`, vanishing eccentricity, orbital parameter `R`,
zero radial velocity, and transverse velocity `√(μ / R)`. -/
theorem circularOrbit_witness {μ R : ℝ} (hμ : 0 < μ) (hR : 0 < R) :
    let Ω : ℝ := Real.sqrt (μ / R ^ 3)
    let r : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦ !₂[R * Real.cos (Ω * t), R * Real.sin (Ω * t)]
    let v : ℝ → EuclideanSpace ℝ (Fin 2) :=
      fun t ↦ !₂[-R * Ω * Real.sin (Ω * t), R * Ω * Real.cos (Ω * t)]
    IsPerturbedKeplerSol μ r v (fun _ ↦ 0) Set.univ ∧
      ∀ t : ℝ, ‖r t‖ = R ∧ specificAngMom (r t) (v t) = Real.sqrt (μ * R) ∧
        eccentricityVec μ (r t) (v t) = 0 ∧ eccentricity μ (r t) (v t) = 0 ∧
        orbitalParameter μ (r t) (v t) = R ∧ radialVelocity (r t) (v t) = 0 ∧
        transverseVelocity (r t) (v t) = Real.sqrt (μ / R) ∧
        1 + eccentricityCos μ (r t) (v t) = 1 := by
  intro Ω r v
  have hΩ2 : Ω ^ 2 = μ / R ^ 3 := Real.sq_sqrt (div_pos hμ (pow_pos hR 3)).le
  have hnorm : ∀ t : ℝ, ‖r t‖ = R := by
    intro t
    rw [← sq_eq_sq₀ (norm_nonneg _) hR.le, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    simp only [r, Matrix.cons_val_zero, Matrix.cons_val_one]
    calc (R * Real.cos (Ω * t)) ^ 2 + (R * Real.sin (Ω * t)) ^ 2
        = R ^ 2 * (Real.cos (Ω * t) ^ 2 + Real.sin (Ω * t) ^ 2) := by ring
      _ = R ^ 2 := by rw [Real.cos_sq_add_sin_sq, mul_one]
  let e₀ : EuclideanSpace ℝ (Fin 2) := !₂[1, 0]
  let e₁ : EuclideanSpace ℝ (Fin 2) := !₂[0, 1]
  have hr_eq : r = fun t ↦ (R * Real.cos (Ω * t)) • e₀ + (R * Real.sin (Ω * t)) • e₁ := by
    funext t; ext i; fin_cases i <;> simp [r, e₀, e₁]
  have hv_eq : v = fun t ↦ (-R * Ω * Real.sin (Ω * t)) • e₀ +
      (R * Ω * Real.cos (Ω * t)) • e₁ := by
    funext t; ext i; fin_cases i <;> simp [v, e₀, e₁]
  have hsol : IsPerturbedKeplerSol μ r v (fun _ ↦ 0) Set.univ := by
    intro t _
    have hr_ne : r t ≠ 0 := norm_ne_zero_iff.mp (by rw [hnorm t]; exact hR.ne')
    have hlin : HasDerivAt (fun s ↦ Ω * s) Ω t := by simpa using (hasDerivAt_id t).const_mul Ω
    have hr_der : HasDerivAt r (v t) t := by
      rw [hr_eq]
      have h0 := ((Real.hasDerivAt_cos (Ω * t)).comp t hlin).const_mul R
      have h1 := ((Real.hasDerivAt_sin (Ω * t)).comp t hlin).const_mul R
      refine ((h0.smul_const e₀).add (h1.smul_const e₁)).congr_deriv ?_
      ext i; fin_cases i <;> simp [v, e₀, e₁] <;> ring
    have hv_der : HasDerivAt v (-(μ / ‖r t‖ ^ 3) • r t + 0) t := by
      rw [hv_eq]
      have h0 := ((Real.hasDerivAt_sin (Ω * t)).comp t hlin).const_mul (-R * Ω)
      have h1 := ((Real.hasDerivAt_cos (Ω * t)).comp t hlin).const_mul (R * Ω)
      refine ((h0.smul_const e₀).add (h1.smul_const e₁)).congr_deriv ?_
      rw [hnorm t, add_zero]
      ext i; fin_cases i
      · simp only [Fin.zero_eta, Fin.isValue, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
          r, e₀, e₁, Matrix.cons_val_zero, mul_one, mul_zero, add_zero, neg_mul]
        calc -(R * Ω * (Real.cos (Ω * t) * Ω)) = -(Ω ^ 2) * (R * Real.cos (Ω * t)) := by ring
          _ = -(μ / R ^ 3 * (R * Real.cos (Ω * t))) := by rw [hΩ2]; ring
      · simp only [Fin.mk_one, Fin.isValue, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
          r, e₀, e₁, Matrix.cons_val_one, Matrix.cons_val_zero, mul_zero, mul_one, zero_add,
          neg_mul]
        calc R * Ω * -(Real.sin (Ω * t) * Ω) = -(Ω ^ 2) * (R * Real.sin (Ω * t)) := by ring
          _ = -(μ / R ^ 3 * (R * Real.sin (Ω * t))) := by rw [hΩ2]; ring
    exact ⟨hr_ne, hr_der, hv_der⟩
  refine ⟨hsol, fun t ↦ ?_⟩
  have hsqrt_eq : Ω * R ^ 2 = Real.sqrt (μ * R) := by
    rw [← sq_eq_sq₀ (mul_nonneg (Real.sqrt_nonneg _) (sq_nonneg R)) (Real.sqrt_nonneg _),
      mul_pow, hΩ2, Real.sq_sqrt (mul_pos hμ hR).le]
    field_simp [hR.ne']
  have hang : specificAngMom (r t) (v t) = Real.sqrt (μ * R) := by
    rw [specificAngMom_apply, ← hsqrt_eq]
    simp only [r, v, Matrix.cons_val_zero, Matrix.cons_val_one]
    calc (R * Real.cos (Ω * t)) * (R * Ω * Real.cos (Ω * t)) -
          (R * Real.sin (Ω * t)) * (-R * Ω * Real.sin (Ω * t))
        = Ω * R ^ 2 * (Real.cos (Ω * t) ^ 2 + Real.sin (Ω * t) ^ 2) := by ring
      _ = Ω * R ^ 2 := by rw [Real.cos_sq_add_sin_sq, mul_one]
  have hv_rot : v t = Ω • rot90 (r t) := by
    ext i; fin_cases i <;> simp [v, r, rot90_apply_zero, rot90_apply_one] <;> ring
  have hevec : eccentricityVec μ (r t) (v t) = 0 := by
    rw [eccentricityVec_def, hang, hnorm t]
    simp only [hv_rot, map_smul, rot90_rot90, smul_neg, neg_neg, smul_smul]
    have hcoeff : Real.sqrt (μ * R) / μ * Ω = R⁻¹ := by
      rw [← sq_eq_sq₀ (by positivity) (inv_pos.mpr hR).le, mul_pow, div_pow,
        Real.sq_sqrt (mul_pos hμ hR).le, hΩ2]
      field_simp [hμ.ne', hR.ne']
    rw [hcoeff, sub_self]
  have he : eccentricity μ (r t) (v t) = 0 := by rw [eccentricity_def, hevec, norm_zero]
  have hp : orbitalParameter μ (r t) (v t) = R := by
    rw [orbitalParameter_def, hang, Real.sq_sqrt (mul_pos hμ hR).le, mul_div_cancel_left₀ _ hμ.ne']
  have hvr : radialVelocity (r t) (v t) = 0 := by
    rw [radialVelocity_def, hv_rot, real_inner_smul_right, inner_self_rot90, mul_zero, zero_div]
  have hvt : transverseVelocity (r t) (v t) = Real.sqrt (μ / R) := by
    rw [transverseVelocity_def, hang, hnorm t, ← sq_eq_sq₀ (by positivity) (Real.sqrt_nonneg _),
      div_pow, Real.sq_sqrt (mul_pos hμ hR).le, Real.sq_sqrt (div_pos hμ hR).le]
    field_simp [hR.ne']
  have h1c : 1 + eccentricityCos μ (r t) (v t) = 1 := by
    rw [eccentricityCos_def, hevec, inner_zero_left, zero_div, add_zero]
  exact ⟨hnorm t, hang, hevec, he, hp, hvr, hvt, h1c⟩

/-- **Rational elliptic and isolated-apsis witness** (`0 < e < 1`): at `μ = 1`, the polynomial
trajectory `r(t) = (1 - t^2 / 2, 6 / 5 * t)`, `v(t) = (-t, 6 / 5)` satisfies `‖r t‖ ≥ 1 > 0`
globally on `ℝ`, solves the perturbed two-body system with `aT t = (-1, 0) + ‖r t‖⁻³ • r t`,
has `aT 0 = 0` (`a_r 0 = a_s 0 = 0`), `h 0 = 6 / 5 > 0`, `e_LRL 0 = (11 / 25, 0)`,
`e 0 = 11 / 25 ∈ (0, 1)`, and realizes a rational elliptic apsis at `t₀ = 0` with
`θ'(0) = 6 / 5 = √(1 + 11 / 25) > 0` and isolated apsis neighborhood. -/
theorem ellipticApsis_witness :
    let r : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦ !₂[1 - t ^ 2 / 2, (6 / 5 : ℝ) * t]
    let v : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦ !₂[-t, (6 / 5 : ℝ)]
    let aT : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦ !₂[(-1 : ℝ), 0] + (1 / ‖r t‖ ^ 3) • r t
    IsPerturbedKeplerSol 1 r v aT Set.univ ∧
      (∀ t : ℝ, 1 ≤ ‖r t‖ ^ 2) ∧
      aT 0 = 0 ∧ radialPerturb (r 0) (aT 0) = 0 ∧ transversePerturb (r 0) (aT 0) = 0 ∧
      specificAngMom (r 0) (v 0) = 6 / 5 ∧
      eccentricityVec 1 (r 0) (v 0) = !₂[11 / 25, 0] ∧
      eccentricity 1 (r 0) (v 0) = 11 / 25 ∧
      ∃ θ : ℝ → ℝ, ∃ θ' : ℝ, HasDerivAt θ θ' 0 ∧
        (∀ᶠ s in 𝓝 0,
          Real.cos (θ s) = eccentricityCos 1 (r s) (v s) / eccentricity 1 (r s) (v s) ∧
          Real.sin (θ s) = eccentricitySin 1 (r s) (v s) / eccentricity 1 (r s) (v s)) ∧
        Real.sin (θ 0) = 0 ∧ θ' = 6 / 5 ∧ θ' = Real.sqrt (1 + 11 / 25) ∧
        0 < θ' ∧ ∃ δ > 0, ∀ t, 0 < |t| → |t| < δ → Real.sin (θ t) ≠ 0 := by
  intro r v aT
  have hnorm_ge : ∀ t : ℝ, 1 ≤ ‖r t‖ ^ 2 := by
    intro t
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    simp only [r, Matrix.cons_val_zero, Matrix.cons_val_one]
    have hrem : 0 ≤ 11 / 25 * t ^ 2 + t ^ 4 / 4 := by positivity
    linarith
  let e₀ : EuclideanSpace ℝ (Fin 2) := !₂[1, 0]
  let e₁ : EuclideanSpace ℝ (Fin 2) := !₂[0, 1]
  have hr_eq : r = fun t ↦ (1 - t ^ 2 / 2) • e₀ + ((6 / 5 : ℝ) * t) • e₁ := by
    funext t; ext i; fin_cases i <;> simp [r, e₀, e₁]
  have hv_eq : v = fun t ↦ (-t) • e₀ + (6 / 5 : ℝ) • e₁ := by
    funext t; ext i; fin_cases i <;> simp [v, e₀, e₁]
  have hsol : IsPerturbedKeplerSol 1 r v aT Set.univ := by
    intro t _
    have hr_ne : r t ≠ 0 := by
      intro h0; have h1 := hnorm_ge t; rw [h0, norm_zero, zero_pow two_ne_zero] at h1; linarith
    have hr_der : HasDerivAt r (v t) t := by
      rw [hr_eq]
      have h0 : HasDerivAt (fun s : ℝ ↦ 1 - s ^ 2 / 2) (-t) t := by
        simpa using (((hasDerivAt_pow 2 t).div_const 2).const_sub (1 : ℝ))
      have h1 : HasDerivAt (fun s : ℝ ↦ (6 / 5 : ℝ) * s) (6 / 5 : ℝ) t := by
        simpa using (hasDerivAt_id t).const_mul (6 / 5 : ℝ)
      refine ((h0.smul_const e₀).add (h1.smul_const e₁)).congr_deriv ?_
      ext i; fin_cases i <;> simp [v, e₀, e₁]
    have hv_der : HasDerivAt v (-(1 / ‖r t‖ ^ 3) • r t + aT t) t := by
      rw [hv_eq]
      refine (((hasDerivAt_id t).neg.smul_const e₀).add
        ((hasDerivAt_const t (6 / 5 : ℝ)).smul_const e₁)).congr_deriv ?_
      ext i; fin_cases i <;> simp [aT, e₀, e₁]
    exact ⟨hr_ne, hr_der, hv_der⟩
  have hr0 : r 0 = !₂[1, 0] := by ext i; fin_cases i <;> simp [r]
  have hnorm0 : ‖r 0‖ = 1 := by rw [hr0, norm_lp2_xAxis zero_le_one]
  have haT0 : aT 0 = 0 := by
    dsimp only [aT]; rw [hnorm0, one_pow, div_one, one_smul, hr0]; ext i; fin_cases i <;> simp
  have har0 : radialPerturb (r 0) (aT 0) = 0 := by rw [haT0, radialPerturb_zero_right]
  have has0 : transversePerturb (r 0) (aT 0) = 0 := by rw [haT0, transversePerturb_zero_right]
  have hh0 : specificAngMom (r 0) (v 0) = 6 / 5 := by
    rw [specificAngMom_apply]; norm_num [r, v, PiLp.toLp_apply]
  have hevec0 : eccentricityVec 1 (r 0) (v 0) = !₂[11 / 25, 0] := by
    rw [eccentricityVec_def, hh0, div_one, hnorm0, inv_one, one_smul, hr0]
    ext i; fin_cases i <;> simp [v, rot90_apply_zero, rot90_apply_one]; norm_num
  have he0 : eccentricity 1 (r 0) (v 0) = 11 / 25 := by
    rw [eccentricity_def, hevec0, norm_lp2_xAxis (by norm_num)]
  obtain ⟨θ, θ', hθ, hev⟩ := exists_hasDerivAt_trueAnomaly_near one_ne_zero hsol (Set.mem_univ 0)
    (by rw [he0]; norm_num)
  have hcos_ev := hev.mono fun _ h ↦ h.2.1
  have hsin_ev := hev.mono fun _ h ↦ h.2.2
  have hsin0 : Real.sin (θ 0) = 0 := by
    rw [hsin_ev.self_of_nhds, eccentricitySin_def, hevec0, hr0, planarCross_apply]
    norm_num
  have hcos0 : Real.cos (θ 0) = 1 := by
    rw [hcos_ev.self_of_nhds, eccentricityCos_def, he0, hnorm0, div_one, hevec0, hr0,
      PiLp.inner_apply, Fin.sum_univ_two]
    simp only [RCLike.inner_apply, conj_trivial, Matrix.cons_val_zero, Matrix.cons_val_one]
    norm_num
  obtain ⟨hθ'_sqrt, hθ'_h, hθ'_pos, δ, hδ_pos, hδ⟩ := isolated_apsis_of_perturbed zero_lt_one hsol
    (Set.mem_univ 0) har0 (by rw [hh0]; norm_num) (by rw [he0]; norm_num) hθ hcos_ev hsin_ev hsin0
  refine ⟨hsol, hnorm_ge, haT0, har0, has0, hh0, hevec0, he0, θ, θ', hθ,
    hev.mono fun _ h ↦ h.2, hsin0, by rw [hθ'_h, hh0, hnorm0, one_pow, div_one],
    by rw [hθ'_sqrt, hnorm0, one_pow, div_one, one_mul, he0, hcos0, mul_one],
    hθ'_pos, δ, hδ_pos, fun t ht_pos ht_lt ↦ hδ t (by simpa using ht_pos) (by simpa using ht_lt)⟩

/-- **Rectilinear zero-angular-momentum witness** (`h ≡ 0`, `e ≡ 1`): for any `μ > 0` with
`c = (9 μ / 2) ^ (1 / 3)`, `r(t) = (c t^(2/3), 0)` and `v(t) = (2/3 c t^(-1/3), 0)` solve the
unperturbed Kepler ODE on `Set.Ioi 0`, with `‖r t‖ = c t^(2/3) > 0`, `h(t) = 0`,
`eccentricityVec = (-1, 0)`, `eccentricity = 1`, `orbitalParameter = 0`,
`1 + eccentricityCos = 0`, `eccentricitySin = 0`, and `0 < radialVelocity`. -/
theorem rectilinearOrbit_witness {μ : ℝ} (hμ : 0 < μ) :
    let c : ℝ := (9 * μ / 2) ^ (1 / 3 : ℝ)
    let r : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦ !₂[c * t ^ (2 / 3 : ℝ), 0]
    let v : ℝ → EuclideanSpace ℝ (Fin 2) :=
      fun t ↦ !₂[(2 / 3 : ℝ) * c * t ^ (-1 / 3 : ℝ), 0]
    IsPerturbedKeplerSol μ r v (fun _ ↦ 0) (Set.Ioi 0) ∧
      ∀ t ∈ Set.Ioi (0 : ℝ), ‖r t‖ = c * t ^ (2 / 3 : ℝ) ∧ specificAngMom (r t) (v t) = 0 ∧
        eccentricityVec μ (r t) (v t) = !₂[-1, 0] ∧ eccentricity μ (r t) (v t) = 1 ∧
        orbitalParameter μ (r t) (v t) = 0 ∧ 1 + eccentricityCos μ (r t) (v t) = 0 ∧
        eccentricitySin μ (r t) (v t) = 0 ∧ 0 < radialVelocity (r t) (v t) := by
  intro c r v
  have hc_pos : 0 < c := Real.rpow_pos_of_pos (by positivity) _
  have hc3 : c ^ 3 = 9 * μ / 2 := by
    dsimp only [c]; rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
  have hnorm : ∀ t ∈ Set.Ioi (0 : ℝ), ‖r t‖ = c * t ^ (2 / 3 : ℝ) := fun t ht ↦
    norm_lp2_xAxis (mul_pos hc_pos (Real.rpow_pos_of_pos ht _)).le
  let e₀ : EuclideanSpace ℝ (Fin 2) := !₂[1, 0]
  have hr_eq : r = fun t ↦ (c * t ^ (2 / 3 : ℝ)) • e₀ := by
    funext t; ext i; fin_cases i <;> simp [r, e₀]
  have hv_eq : v = fun t ↦ ((2 / 3 : ℝ) * c * t ^ (-1 / 3 : ℝ)) • e₀ := by
    funext t; ext i; fin_cases i <;> simp [v, e₀]
  have hsol : IsPerturbedKeplerSol μ r v (fun _ ↦ 0) (Set.Ioi 0) := by
    intro t ht
    have hr_pos : 0 < c * t ^ (2 / 3 : ℝ) := mul_pos hc_pos (Real.rpow_pos_of_pos ht _)
    have hr_ne : r t ≠ 0 := norm_ne_zero_iff.mp (by rw [hnorm t ht]; exact hr_pos.ne')
    have hr_der : HasDerivAt r (v t) t := by
      rw [hr_eq, hv_eq]
      have hd :=
        (Real.hasDerivAt_rpow_const (x := t) (p := (2 / 3 : ℝ)) (Or.inl ht.ne')).const_mul c
      refine (hd.smul_const e₀).congr_deriv ?_; congr 1; norm_num; ring
    have hv_der : HasDerivAt v (-(μ / ‖r t‖ ^ 3) • r t + 0) t := by
      rw [hv_eq]
      have hd :=
        (Real.hasDerivAt_rpow_const (x := t) (p := (-1 / 3 : ℝ)) (Or.inl ht.ne')).const_mul
          ((2 / 3 : ℝ) * c)
      refine (hd.smul_const e₀).congr_deriv ?_
      rw [hnorm t ht, hr_eq, add_zero, smul_smul]; congr 1
      set b : ℝ := t ^ (1 / 3 : ℝ)
      have hb_pos : 0 < b := Real.rpow_pos_of_pos ht _
      have ht23 : t ^ (2 / 3 : ℝ) = b ^ 2 := by
        dsimp only [b]; rw [← Real.rpow_natCast, ← Real.rpow_mul ht.le]; norm_num
      have ht43 : t ^ ((-1 / 3 : ℝ) - 1) = (b ^ 4)⁻¹ := by
        dsimp only [b]
        rw [← Real.rpow_natCast, ← Real.rpow_mul ht.le, ← Real.rpow_neg ht.le]; norm_num
      rw [ht23, ht43, show μ = 2 / 9 * c ^ 3 by linarith]
      field_simp [hc_pos.ne', hb_pos.ne']; ring
    exact ⟨hr_ne, hr_der, hv_der⟩
  refine ⟨hsol, fun t ht ↦ ?_⟩
  have hr_pos : 0 < c * t ^ (2 / 3 : ℝ) := mul_pos hc_pos (Real.rpow_pos_of_pos ht _)
  have hr_ne : r t ≠ 0 := norm_ne_zero_iff.mp (by rw [hnorm t ht]; exact hr_pos.ne')
  have hh : specificAngMom (r t) (v t) = 0 := by
    rw [specificAngMom_apply]
    simp only [r, v, Matrix.cons_val_zero, Matrix.cons_val_one, mul_zero, zero_mul, sub_self]
  have hevec : eccentricityVec μ (r t) (v t) = !₂[-1, 0] := by
    rw [eccentricityVec_def, hh, zero_div, zero_smul, zero_sub, hnorm t ht]
    ext i; fin_cases i
    · change -((c * t ^ (2 / 3 : ℝ))⁻¹ * (c * t ^ (2 / 3 : ℝ))) = -1
      rw [inv_mul_cancel₀ hr_pos.ne']
    · change -((c * t ^ (2 / 3 : ℝ))⁻¹ * 0) = 0
      ring
  have he : eccentricity μ (r t) (v t) = 1 :=
    eccentricity_eq_one_of_specificAngMom_eq_zero μ hr_ne hh
  have hp : orbitalParameter μ (r t) (v t) = 0 := by
    rw [orbitalParameter_def, hh, zero_pow two_ne_zero, zero_div]
  have h1c : 1 + eccentricityCos μ (r t) (v t) = 0 := by
    rw [one_add_eccentricityCos_eq (v := v t) hμ.ne' hr_ne, hh, zero_pow two_ne_zero, zero_div]
  have hsin : eccentricitySin μ (r t) (v t) = 0 := by
    rw [eccentricitySin_eq hμ.ne' hr_ne, hh, zero_mul, zero_div]
  have hvr : 0 < radialVelocity (r t) (v t) := by
    rw [radialVelocity_def, hnorm t ht, PiLp.inner_apply, Fin.sum_univ_two]
    simp only [r, v, RCLike.inner_apply, conj_trivial, Matrix.cons_val_zero,
      Matrix.cons_val_one, mul_zero, add_zero]
    exact div_pos (mul_pos (mul_pos (mul_pos (by norm_num) hc_pos) (Real.rpow_pos_of_pos ht _))
      hr_pos) hr_pos
  exact ⟨hnorm t ht, hh, hevec, he, hp, h1c, hsin, hvr⟩

/-- Rational specialization of the rectilinear witness at `μ = 2 / 9`, `t = 1`. -/
theorem rectilinearOrbit_witness_special :
    let r : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦ !₂[t ^ (2 / 3 : ℝ), 0]
    let v : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦ !₂[(2 / 3 : ℝ) * t ^ (-1 / 3 : ℝ), 0]
    IsPerturbedKeplerSol (2 / 9) r v (fun _ ↦ 0) (Set.Ioi 0) ∧
      r 1 = !₂[1, 0] ∧ v 1 = !₂[2 / 3, 0] ∧
      specificAngMom (r 1) (v 1) = 0 ∧ eccentricity (2 / 9) (r 1) (v 1) = 1 := by
  have hw := rectilinearOrbit_witness (μ := (2 / 9 : ℝ)) (by norm_num)
  have hc1 : (9 * (2 / 9 : ℝ) / 2) ^ (1 / 3 : ℝ) = 1 := by norm_num
  have hr_eq : (fun t : ℝ ↦ !₂[(9 * (2 / 9 : ℝ) / 2) ^ (1 / 3 : ℝ) * t ^ (2 / 3 : ℝ), 0]) =
      fun t : ℝ ↦ !₂[t ^ (2 / 3 : ℝ), 0] := funext fun t ↦ by rw [hc1, one_mul]
  have hv_eq : (fun t : ℝ ↦ !₂[(2 / 3 : ℝ) * (9 * (2 / 9 : ℝ) / 2) ^ (1 / 3 : ℝ) *
      t ^ (-1 / 3 : ℝ), 0]) = fun t : ℝ ↦ !₂[(2 / 3 : ℝ) * t ^ (-1 / 3 : ℝ), 0] :=
    funext fun t ↦ by rw [hc1, mul_one]
  dsimp only at hw
  have hsol : IsPerturbedKeplerSol (2 / 9) (fun t : ℝ ↦ !₂[t ^ (2 / 3 : ℝ), 0])
      (fun t : ℝ ↦ !₂[(2 / 3 : ℝ) * t ^ (-1 / 3 : ℝ), 0]) (fun _ ↦ 0) (Set.Ioi 0) := by
    rw [← hr_eq, ← hv_eq]; exact hw.1
  have h1 := hw.2 1 (by norm_num)
  have h1r := congrFun hr_eq 1
  have h1v := congrFun hv_eq 1
  refine ⟨hsol, ?_, ?_, ?_, ?_⟩
  · ext i; fin_cases i <;> simp
  · ext i; fin_cases i <;> simp
  · simpa only [← h1r, ← h1v] using h1.2.1
  · simpa only [← h1r, ← h1v] using h1.2.2.2.1

end Witnesses

end Dynamics
