module

public import Mathlib.Analysis.SpecialFunctions.PolarCoord
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Cylindrical Integration and Pappus's Centroid Volume Theorem in Euclidean 3-Space

Curated Euclidean geometry infrastructure on `EuclideanSpace ℝ (Fin 3)` and `ℝ × ℝ`:

* **Planar radial shells (`EuclideanGeometry.planarRadialShell`)**: regions
  $\{(r, z) \in [0, \infty) \times [a, b] \mid r_{\mathrm{in}}(z) \le r \le r_{\mathrm{out}}(z)\}$,
  exact planar Lebesgue area $\int_a^b (r_{\mathrm{out}}(z) - r_{\mathrm{in}}(z))\,dz$, and radial
  first moment $\int_S r\,d\mathcal{L}^2 = \frac{1}{2}\int_a^b (r_{\mathrm{out}}(z)^2 -
  r_{\mathrm{in}}(z)^2)\,dz$.
* **Cylindrical coordinates and solids/sectors of revolution
  (`EuclideanGeometry.cylindricalSector`, `EuclideanGeometry.solidOfRevolution`)**:
  measure-preserving coordinate decomposition `EuclideanSpace ℝ (Fin 3) ≃ᵐ (ℝ × ℝ) × ℝ`, cylindrical
  change of variables on angular sectors $\theta \in [\theta_1, \theta_2] \subseteq [-\pi, \pi]$,
  full solids of revolution around the $e_2$-axis, and half-solids of revolution.
* **Pappus's centroid volume theorem (`EuclideanGeometry.measureReal_solidOfRevolution`,
  `EuclideanGeometry.measureReal_solidOfRevolution_eq_two_pi_mul_centroid`)**: the 3D Lebesgue
  volume of the solid swept out by revolving a planar region $D \subseteq [0, \infty) \times
  \mathbb{R}$ around the vertical axis equals $2\pi \int_D r\,d\mathcal{L}^2(r, z) = 2\pi \bar{r}
  \mathcal{L}^2(D)$, and for an angular sector $[\theta_1, \theta_2] \subseteq [-\pi, \pi]$ equals
  $(\theta_2 - \theta_1) \int_D r\,d\mathcal{L}^2(r, z)$.
* **Concrete positive and negative witnesses**: hollow cylindrical shell and degenerate zero-span
  angular sector witnesses.

## Main declarations

* `EuclideanGeometry.planarRadialShell`, `EuclideanGeometry.solidOfRevolution`,
  `EuclideanGeometry.cylindricalSector`, `EuclideanGeometry.radialCentroidCoord`.
* `EuclideanGeometry.measureReal_planarRadialShell`,
  `EuclideanGeometry.integral_fst_planarRadialShell`,
  `EuclideanGeometry.measureReal_cylindricalSector`,
  `EuclideanGeometry.measureReal_solidOfRevolution`,
  `EuclideanGeometry.measureReal_solidOfRevolution_eq_two_pi_mul_centroid`,
  `EuclideanGeometry.measureReal_solidOfRevolution_planarRadialShell`,
  `EuclideanGeometry.measureReal_halfSolidOfRevolution_planarRadialShell`.
* `EuclideanGeometry.measureReal_solidOfRevolution_cylinderShell`,
  `EuclideanGeometry.measureReal_cylindricalSector_zero_span`.

## References

* Matthew Bolan, *A genus-zero surface with bounded curvature enclosing less volume than the
  unit sphere*, arXiv:2512.19659 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

open MeasureTheory Real Set
open scoped ENNReal Topology

namespace EuclideanGeometry

noncomputable section

local notation "E3" => EuclideanSpace ℝ (Fin 3)

/-! ### 1. Definitions: Planar Radial Shells, Solids of Revolution, and Cylindrical Sectors -/

/-- A planar radial-vertical shell
$\{(r, z) \in \mathbb{R} \times \mathbb{R} \mid z \in [a, b] \text{ and }
r_{\mathrm{in}}(z) \le r \le r_{\mathrm{out}}(z)\}$. -/
def planarRadialShell (a b : ℝ) (rIn rOut : ℝ → ℝ) : Set (ℝ × ℝ) :=
  {p : ℝ × ℝ | p.2 ∈ Icc a b ∧ rIn p.2 ≤ p.1 ∧ p.1 ≤ rOut p.2}

theorem planarRadialShell_def (a b : ℝ) (rIn rOut : ℝ → ℝ) :
    planarRadialShell a b rIn rOut =
      {p : ℝ × ℝ | p.2 ∈ Icc a b ∧ rIn p.2 ≤ p.1 ∧ p.1 ≤ rOut p.2} := rfl

@[simp, grind =]
theorem mem_planarRadialShell_iff {a b : ℝ} {rIn rOut : ℝ → ℝ} {p : ℝ × ℝ} :
    p ∈ planarRadialShell a b rIn rOut ↔
      p.2 ∈ Icc a b ∧ rIn p.2 ≤ p.1 ∧ p.1 ≤ rOut p.2 := Iff.rfl

/-- The full solid of revolution in `EuclideanSpace ℝ (Fin 3)` swept out around the $e_2$-axis by a
planar profile $D \subseteq \mathbb{R} \times \mathbb{R}$ in cylindrical coordinates
$(\sqrt{x_0^2 + x_1^2}, x_2) \in D$. -/
def solidOfRevolution (D : Set (ℝ × ℝ)) : Set E3 :=
  {x : E3 | (√(x 0 ^ 2 + x 1 ^ 2), x 2) ∈ D}

theorem solidOfRevolution_def (D : Set (ℝ × ℝ)) :
    solidOfRevolution D = {x : E3 | (√(x 0 ^ 2 + x 1 ^ 2), x 2) ∈ D} := rfl

@[simp, grind =]
theorem mem_solidOfRevolution_iff {D : Set (ℝ × ℝ)} {x : E3} :
    x ∈ solidOfRevolution D ↔ (√(x 0 ^ 2 + x 1 ^ 2), x 2) ∈ D := Iff.rfl

/-- The cylindrical sector in `EuclideanSpace ℝ (Fin 3)` swept out over polar angles
$\theta \in [\theta_1, \theta_2]$ around the $e_2$-axis by a planar profile
$D \subseteq \mathbb{R} \times \mathbb{R}$:
$\{(r \cos\theta, r \sin\theta, z) \mid
  (r, z) \in D,\, r \ge 0,\, \theta \in [\theta_1, \theta_2]\}$. -/
def cylindricalSector (θ₁ θ₂ : ℝ) (D : Set (ℝ × ℝ)) : Set E3 :=
  {x : E3 | ∃ r θ : ℝ, 0 ≤ r ∧ θ ∈ Icc θ₁ θ₂ ∧ (r, x 2) ∈ D ∧
    x 0 = r * cos θ ∧ x 1 = r * sin θ}

theorem cylindricalSector_def (θ₁ θ₂ : ℝ) (D : Set (ℝ × ℝ)) :
    cylindricalSector θ₁ θ₂ D =
      {x : E3 | ∃ r θ : ℝ, 0 ≤ r ∧ θ ∈ Icc θ₁ θ₂ ∧ (r, x 2) ∈ D ∧
        x 0 = r * cos θ ∧ x 1 = r * sin θ} := rfl

@[simp, grind =]
theorem mem_cylindricalSector_iff {θ₁ θ₂ : ℝ} {D : Set (ℝ × ℝ)} {x : E3} :
    x ∈ cylindricalSector θ₁ θ₂ D ↔
      ∃ r θ : ℝ, 0 ≤ r ∧ θ ∈ Icc θ₁ θ₂ ∧ (r, x 2) ∈ D ∧
        x 0 = r * cos θ ∧ x 1 = r * sin θ := Iff.rfl

/-- The radial centroid coordinate $\bar{r}(D) = (\mathcal{L}^2(D))^{-1} \int_D r\,d\mathcal{L}^2$
of a planar region $D \subseteq \mathbb{R} \times \mathbb{R}$. -/
def radialCentroidCoord (D : Set (ℝ × ℝ)) : ℝ :=
  (∫ p in D, p.1) / volume.real D

theorem radialCentroidCoord_def (D : Set (ℝ × ℝ)) :
    radialCentroidCoord D = (∫ p in D, p.1) / volume.real D := rfl

/-! ### 2. Planar Radial Shells: Compactness, Area, and Radial Moment -/

/-- A planar radial shell over $[a, b]$ bounded by continuous functions is closed. -/
theorem isClosed_planarRadialShell {a b : ℝ} {rIn rOut : ℝ → ℝ}
    (hIn : Continuous rIn) (hOut : Continuous rOut) :
    IsClosed (planarRadialShell a b rIn rOut) := by
  have h1 : IsClosed {p : ℝ × ℝ | p.2 ∈ Icc a b} :=
    isClosed_Icc.preimage continuous_snd
  have h2 : IsClosed {p : ℝ × ℝ | rIn p.2 ≤ p.1} :=
    isClosed_le (hIn.comp continuous_snd) continuous_fst
  have h3 : IsClosed {p : ℝ × ℝ | p.1 ≤ rOut p.2} :=
    isClosed_le continuous_fst (hOut.comp continuous_snd)
  exact h1.inter (h2.inter h3)

/-- A planar radial shell over $[a, b]$ bounded by continuous functions is compact. -/
theorem isCompact_planarRadialShell {a b : ℝ} {rIn rOut : ℝ → ℝ}
    (hIn : Continuous rIn) (hOut : Continuous rOut) :
    IsCompact (planarRadialShell a b rIn rOut) := by
  by_cases hab : a ≤ b
  · have hne : (Icc a b).Nonempty := nonempty_Icc.mpr hab
    obtain ⟨z₁, _, hz₁⟩ := isCompact_Icc.exists_isMinOn hne hIn.continuousOn
    obtain ⟨z₂, _, hz₂⟩ := isCompact_Icc.exists_isMaxOn hne hOut.continuousOn
    have hbox : IsCompact (Icc (rIn z₁) (rOut z₂) ×ˢ Icc a b) :=
      isCompact_Icc.prod isCompact_Icc
    refine hbox.of_isClosed_subset (isClosed_planarRadialShell hIn hOut) fun p hp ↦ ?_
    exact ⟨⟨(hz₁ hp.1).trans hp.2.1, hp.2.2.trans (hz₂ hp.1)⟩, hp.1⟩
  · have hemp : planarRadialShell a b rIn rOut = ∅ := by
      ext p; simp [planarRadialShell_def, Icc_eq_empty hab]
    rw [hemp]; exact isCompact_empty

/-- A planar radial shell over $[a, b]$ bounded by continuous functions is Borel measurable. -/
theorem measurableSet_planarRadialShell {a b : ℝ} {rIn rOut : ℝ → ℝ}
    (hIn : Continuous rIn) (hOut : Continuous rOut) :
    MeasurableSet (planarRadialShell a b rIn rOut) :=
  (isClosed_planarRadialShell hIn hOut).measurableSet

/-- Exact planar Lebesgue area of `planarRadialShell a b rIn rOut`:
$\mathcal{L}^2(S) = \int_a^b (r_{\mathrm{out}}(z) - r_{\mathrm{in}}(z))\,dz$ whenever
$r_{\mathrm{in}}(z) \le r_{\mathrm{out}}(z)$ on $[a, b]$. -/
theorem measureReal_planarRadialShell {a b : ℝ} (hab : a ≤ b) {rIn rOut : ℝ → ℝ}
    (hIn : Continuous rIn) (hOut : Continuous rOut)
    (hle : ∀ z ∈ Icc a b, rIn z ≤ rOut z) :
    volume.real (planarRadialShell a b rIn rOut) = ∫ z in a..b, (rOut z - rIn z) := by
  let S := planarRadialShell a b rIn rOut
  have hS_cpt : IsCompact S := isCompact_planarRadialShell hIn hOut
  have hS_meas : MeasurableSet S := measurableSet_planarRadialShell hIn hOut
  have hint : Integrable (S.indicator fun _ : ℝ × ℝ ↦ (1 : ℝ)) volume :=
    integrable_indicator_iff hS_meas |>.mpr (continuousOn_const.integrableOn_compact hS_cpt)
  have hvol : volume.real S = ∫ p : ℝ × ℝ, S.indicator (fun _ ↦ (1 : ℝ)) p := by
    rw [integral_indicator hS_meas, setIntegral_one_eq_measureReal]
  rw [hvol, Measure.volume_eq_prod, integral_prod_symm _ hint]
  have hslice : ∀ z : ℝ, (∫ r : ℝ, S.indicator (fun _ ↦ (1 : ℝ)) (r, z)) =
      (Icc a b).indicator (fun z ↦ rOut z - rIn z) z := fun z ↦ by
    by_cases hz : z ∈ Icc a b
    · have hfn : (fun r : ℝ ↦ S.indicator (fun _ ↦ (1 : ℝ)) (r, z)) =
          (Icc (rIn z) (rOut z)).indicator (fun _ ↦ (1 : ℝ)) := by
        ext r; by_cases hr : r ∈ Icc (rIn z) (rOut z)
        · have hmem : (r, z) ∈ S := ⟨hz, hr.1, hr.2⟩
          simp [indicator_of_mem hmem, indicator_of_mem hr]
        · have hnot : (r, z) ∉ S := fun h ↦ hr ⟨h.2.1, h.2.2⟩
          simp [indicator_of_notMem hnot, indicator_of_notMem hr]
      rw [hfn, integral_indicator measurableSet_Icc, setIntegral_one_eq_measureReal,
        Real.volume_real_Icc_of_le (hle z hz), indicator_of_mem hz]
    · have hfn : (fun r : ℝ ↦ S.indicator (fun _ ↦ (1 : ℝ)) (r, z)) = fun _ ↦ 0 := by
        ext r; have hnot : (r, z) ∉ S := fun h ↦ hz h.1
        simp [indicator_of_notMem hnot]
      rw [hfn, integral_zero, indicator_of_notMem hz]
  simp_rw [hslice]
  rw [integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le hab]

/-- Exact radial first moment over `planarRadialShell a b rIn rOut`:
$\int_S r\,d\mathcal{L}^2(r, z) = \frac{1}{2} \int_a^b (r_{\mathrm{out}}(z)^2 -
r_{\mathrm{in}}(z)^2)\,dz$. -/
theorem integral_fst_planarRadialShell {a b : ℝ} (hab : a ≤ b) {rIn rOut : ℝ → ℝ}
    (hIn : Continuous rIn) (hOut : Continuous rOut)
    (hle : ∀ z ∈ Icc a b, rIn z ≤ rOut z) :
    (∫ p in planarRadialShell a b rIn rOut, p.1) =
      (1 / 2 : ℝ) * ∫ z in a..b, (rOut z ^ 2 - rIn z ^ 2) := by
  let S := planarRadialShell a b rIn rOut
  have hS_cpt : IsCompact S := isCompact_planarRadialShell hIn hOut
  have hS_meas : MeasurableSet S := measurableSet_planarRadialShell hIn hOut
  have hint : Integrable (S.indicator fun p : ℝ × ℝ ↦ p.1) volume :=
    integrable_indicator_iff hS_meas |>.mpr
      (continuous_fst.continuousOn.integrableOn_compact hS_cpt)
  rw [← integral_indicator hS_meas, Measure.volume_eq_prod, integral_prod_symm _ hint]
  have hslice : ∀ z : ℝ, (∫ r : ℝ, S.indicator (fun p : ℝ × ℝ ↦ p.1) (r, z)) =
      (Icc a b).indicator (fun z ↦ (rOut z ^ 2 - rIn z ^ 2) / 2) z := fun z ↦ by
    by_cases hz : z ∈ Icc a b
    · have hfn : (fun r : ℝ ↦ S.indicator (fun p : ℝ × ℝ ↦ p.1) (r, z)) =
          (Icc (rIn z) (rOut z)).indicator id := by
        ext r; by_cases hr : r ∈ Icc (rIn z) (rOut z)
        · have hmem : (r, z) ∈ S := ⟨hz, hr.1, hr.2⟩
          simp [indicator_of_mem hmem, indicator_of_mem hr]
        · have hnot : (r, z) ∉ S := fun h ↦ hr ⟨h.2.1, h.2.2⟩
          simp [indicator_of_notMem hnot, indicator_of_notMem hr]
      have hid_int : (∫ r in rIn z..rOut z, (id : ℝ → ℝ) r) = (rOut z ^ 2 - rIn z ^ 2) / 2 := by
        have hderiv : ∀ x ∈ uIcc (rIn z) (rOut z),
            HasDerivAt (fun t : ℝ ↦ t ^ 2 / 2) (id x) x := fun x _ ↦ by
          have hsq : HasDerivAt (fun t : ℝ ↦ t ^ 2) (1 * x + x * 1) x := by
            simpa only [sq] using (hasDerivAt_id' x).fun_mul (hasDerivAt_id' x)
          convert hsq.div_const 2 using 1
          dsimp; ring
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
          (continuous_id.intervalIntegrable (rIn z) (rOut z)), sub_div]
      rw [hfn, integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc,
        ← intervalIntegral.integral_of_le (hle z hz), hid_int, indicator_of_mem hz]
    · have hfn : (fun r : ℝ ↦ S.indicator (fun p : ℝ × ℝ ↦ p.1) (r, z)) = fun _ ↦ 0 := by
        ext r; have hnot : (r, z) ∉ S := fun h ↦ hz h.1
        simp [indicator_of_notMem hnot]
      rw [hfn, integral_zero, indicator_of_notMem hz]
  simp_rw [hslice]
  rw [integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le hab]
  have hdiv : (fun z : ℝ ↦ (rOut z ^ 2 - rIn z ^ 2) / 2) =
      fun z : ℝ ↦ (1 / 2 : ℝ) * (rOut z ^ 2 - rIn z ^ 2) := by ext z; ring
  rw [hdiv, intervalIntegral.integral_const_mul]

/-! ### 3. Measure-Preserving Coordinate Splitting of `EuclideanSpace ℝ (Fin 3)` -/

/-- Homeomorphism splitting `EuclideanSpace ℝ (Fin 3)` into horizontal coordinates
`(x 0, x 1) : ℝ × ℝ` and vertical coordinate `x 2 : ℝ`. -/
private def fin3ToPlaneProdHomeomorph : E3 ≃ₜ (ℝ × ℝ) × ℝ where
  toFun x := ((x 0, x 1), x 2)
  invFun p := WithLp.toLp 2 ![p.1.1, p.1.2, p.2]
  left_inv x := by ext i; fin_cases i <;> rfl
  right_inv p := by rcases p with ⟨⟨x₀, x₁⟩, x₂⟩; rfl
  continuous_toFun :=
    ((PiLp.continuous_apply 2 _ 0).prodMk (PiLp.continuous_apply 2 _ 1)).prodMk
      (PiLp.continuous_apply 2 _ 2)
  continuous_invFun := by
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ ?_)
    fin_cases i <;> dsimp <;> fun_prop

private def fin3ToPlaneProdMeasurableEquiv : E3 ≃ᵐ (ℝ × ℝ) × ℝ :=
  fin3ToPlaneProdHomeomorph.toMeasurableEquiv

private theorem measurePreserving_fin3ToPlaneProd :
    MeasurePreserving fin3ToPlaneProdMeasurableEquiv volume volume := by
  let e₁ : E3 ≃ᵐ (Fin 3 → ℝ) := (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm
  let e₂ : (Fin 3 → ℝ) ≃ᵐ ℝ × (Fin 2 → ℝ) :=
    MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 ↦ ℝ) 2
  let e₃ : (Fin 2 → ℝ) ≃ᵐ ℝ × ℝ := MeasurableEquiv.finTwoArrow
  let e₄ : ℝ × (ℝ × ℝ) ≃ᵐ (ℝ × ℝ) × ℝ := MeasurableEquiv.prodComm
  have hcomp : fin3ToPlaneProdMeasurableEquiv =
      e₁.trans (e₂.trans ((MeasurableEquiv.prodCongr (MeasurableEquiv.refl ℝ) e₃).trans e₄)) := by
    ext x <;> rfl
  rw [hcomp]
  refine (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 3)).trans ?_
  refine (volume_preserving_piFinSuccAbove (fun _ : Fin 3 ↦ ℝ) 2).trans ?_
  refine (MeasurePreserving.prod (MeasurePreserving.id volume)
    (volume_preserving_finTwoArrow ℝ)).trans ?_
  exact Measure.measurePreserving_swap

/-! ### 4. Cylindrical Change of Variables and Pappus's Centroid Volume Theorem -/

/-- Cylindrical volume of an angular sector `cylindricalSector θ₁ θ₂ D` for a compact profile
$D \subseteq [0, \infty) \times \mathbb{R}$ and $-\pi \le \theta_1 \le \theta_2 \le \pi$:
$\mathcal{L}^3(\mathrm{cylindricalSector}(\theta_1, \theta_2, D)) = (\theta_2 - \theta_1) \int_D r\,
d\mathcal{L}^2(r, z)$. -/
theorem measureReal_cylindricalSector {θ₁ θ₂ : ℝ} (h₁ : -π ≤ θ₁) (h₁₂ : θ₁ ≤ θ₂) (h₂ : θ₂ ≤ π)
    {D : Set (ℝ × ℝ)} (hD_cpt : IsCompact D) (hD_nonneg : ∀ p ∈ D, 0 ≤ p.1) :
    volume.real (cylindricalSector θ₁ θ₂ D) = (θ₂ - θ₁) * ∫ p in D, p.1 := by
  have hD_meas : MeasurableSet D := hD_cpt.isClosed.measurableSet
  have hsec_cpt : IsCompact (cylindricalSector θ₁ θ₂ D) := by
    let φ : (ℝ × ℝ) × ℝ → E3 := fun q ↦
      WithLp.toLp 2 ![q.1.1 * cos q.2, q.1.1 * sin q.2, q.1.2]
    have hφ_cont : Continuous φ := by
      refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ ?_)
      fin_cases i <;> dsimp <;> fun_prop
    have himg : cylindricalSector θ₁ θ₂ D = φ '' ((D ∩ {p | 0 ≤ p.1}) ×ˢ Icc θ₁ θ₂) := by
      ext x; constructor
      · rintro ⟨r, θ, hr, hθ, hrD, hx0, hx1⟩
        refine ⟨((r, x 2), θ), ⟨⟨hrD, hr⟩, hθ⟩, ?_⟩
        ext i; fin_cases i <;> simp [φ, hx0, hx1]
      · rintro ⟨⟨⟨r, z⟩, θ⟩, ⟨⟨hrD, hr⟩, hθ⟩, rfl⟩
        exact ⟨r, θ, hr, hθ, hrD, rfl, rfl⟩
    rw [himg]
    exact ((hD_cpt.inter_right (isClosed_le continuous_const continuous_fst)).prod
      isCompact_Icc).image hφ_cont
  have hsec_meas : MeasurableSet (cylindricalSector θ₁ θ₂ D) := hsec_cpt.isClosed.measurableSet
  let P : Set ((ℝ × ℝ) × ℝ) := fin3ToPlaneProdMeasurableEquiv '' cylindricalSector θ₁ θ₂ D
  have hP_meas : MeasurableSet P :=
    fin3ToPlaneProdMeasurableEquiv.measurableEmbedding.measurableSet_image.mpr hsec_meas
  have hvol_eq : volume (cylindricalSector θ₁ θ₂ D) = volume P := by
    rw [← measurePreserving_fin3ToPlaneProd.measure_preimage hP_meas.nullMeasurableSet,
      preimage_image_eq _ fin3ToPlaneProdMeasurableEquiv.injective]
  have hP_cpt : IsCompact P := hsec_cpt.image fin3ToPlaneProdHomeomorph.continuous
  have hintP : Integrable (P.indicator fun _ : (ℝ × ℝ) × ℝ ↦ (1 : ℝ)) volume :=
    integrable_indicator_iff hP_meas |>.mpr (continuousOn_const.integrableOn_compact hP_cpt)
  have hvol_real : volume.real (cylindricalSector θ₁ θ₂ D) =
      ∫ q : (ℝ × ℝ) × ℝ, P.indicator (fun _ ↦ (1 : ℝ)) q := by
    rw [measureReal_def, hvol_eq, ← measureReal_def, ← setIntegral_one_eq_measureReal,
      integral_indicator hP_meas]
  rw [hvol_real, Measure.volume_eq_prod, integral_prod_symm _ hintP]
  have hslice : ∀ z : ℝ, (∫ xy : ℝ × ℝ, P.indicator (fun _ ↦ (1 : ℝ)) (xy, z)) =
      (θ₂ - θ₁) * ∫ r : ℝ, D.indicator (fun p : ℝ × ℝ ↦ p.1) (r, z) := fun z ↦ by
    rw [← integral_comp_polarCoord_symm]
    let g : ℝ × ℝ → ℝ := fun p ↦
      (Ioi (0 : ℝ) ∩ {r | (r, z) ∈ D}).indicator id p.1 *
        (Ioo θ₁ θ₂).indicator (fun _ ↦ (1 : ℝ)) p.2
    have hθ_null : volume ({θ₁, θ₂} : Set ℝ) = 0 :=
      (Set.Finite.insert θ₁ (Set.finite_singleton θ₂)).measure_zero volume
    have hprod_null : volume ((univ : Set ℝ) ×ˢ ({θ₁, θ₂} : Set ℝ)) = 0 := by
      rw [Measure.volume_eq_prod, Measure.prod_prod, hθ_null, mul_zero]
    have hae : ∀ᵐ p : ℝ × ℝ ∂volume, p ∈ polarCoord.target →
        p.1 • P.indicator (fun _ ↦ (1 : ℝ)) (polarCoord.symm p, z) = g p := by
      filter_upwards [compl_mem_ae_iff.mpr hprod_null] with ⟨r, θ⟩ hnot_end hpt
      have hr : 0 < r := hpt.1
      have hθ : θ ∈ Ioo (-π) π := hpt.2
      have hθ_ne : θ ≠ θ₁ ∧ θ ≠ θ₂ := by
        simpa [mem_prod, mem_insert_iff, mem_singleton_iff, not_or] using hnot_end
      dsimp only [g, smul_eq_mul]
      by_cases hmem : (polarCoord.symm (r, θ), z) ∈ P
      · rcases hmem with ⟨x, hxsec, hxeq⟩
        rcases hxsec with ⟨r', θ', hr', hθ', hr'D, hx0, hx1⟩
        have hxy : (x 0, x 1) = (r * cos θ, r * sin θ) :=
          (Prod.mk.inj hxeq).1
        have hz_eq : x 2 = z := (Prod.mk.inj hxeq).2
        have h0 : r' * cos θ' = r * cos θ := hx0.symm.trans (Prod.mk.inj hxy).1
        have h1 : r' * sin θ' = r * sin θ := hx1.symm.trans (Prod.mk.inj hxy).2
        have hnorm : r' ^ 2 = r ^ 2 := by
          have hc := congrArg (· ^ 2) h0
          have hs := congrArg (· ^ 2) h1
          nlinarith [sin_sq_add_cos_sq θ, sin_sq_add_cos_sq θ']
        have hr_eq : r' = r := by nlinarith [hr.le, hr']
        have hcos : cos θ' = cos θ := mul_left_cancel₀ hr.ne' (hr_eq ▸ h0)
        have hsin : sin θ' = sin θ := mul_left_cancel₀ hr.ne' (hr_eq ▸ h1)
        have hθ'_lt_pi : θ' < π := by
          rcases lt_or_eq_of_le (hθ'.2.trans h₂) with hlt | h_pi
          · exact hlt
          · exfalso
            rw [h_pi, sin_pi] at hsin
            have hθ0 : θ = 0 := (sin_eq_zero_iff_of_lt_of_lt hθ.1 hθ.2).mp hsin.symm
            rw [h_pi, hθ0, cos_pi, cos_zero] at hcos
            norm_num at hcos
        have hθ'_gt_neg_pi : -π < θ' := by
          rcases lt_or_eq_of_le (h₁.trans hθ'.1) with hlt | h_npi
          · exact hlt
          · exfalso
            rw [← h_npi, sin_neg, sin_pi, neg_zero] at hsin
            have hθ0 : θ = 0 := (sin_eq_zero_iff_of_lt_of_lt hθ.1 hθ.2).mp hsin.symm
            rw [← h_npi, hθ0, cos_neg, cos_pi, cos_zero] at hcos
            norm_num at hcos
        have hθ'_eq : θ' = θ := by
          have hc_eq : Complex.cos θ' + Complex.sin θ' * Complex.I =
              Complex.cos θ + Complex.sin θ * Complex.I := by
            norm_cast; rw [hcos, hsin]
          have ha1 : (Complex.cos θ' + Complex.sin θ' * Complex.I).arg = θ' :=
            Complex.arg_cos_add_sin_mul_I ⟨hθ'_gt_neg_pi, hθ'_lt_pi.le⟩
          have ha2 : (Complex.cos θ + Complex.sin θ * Complex.I).arg = θ :=
            Complex.arg_cos_add_sin_mul_I ⟨hθ.1, hθ.2.le⟩
          rw [← ha1, hc_eq, ha2]
        have hθ_oo : θ ∈ Ioo θ₁ θ₂ :=
          ⟨lt_of_le_of_ne (hθ'_eq ▸ hθ'.1) hθ_ne.1.symm,
            lt_of_le_of_ne (hθ'_eq ▸ hθ'.2) hθ_ne.2⟩
        have hrD : (r, z) ∈ D := hr_eq ▸ hz_eq ▸ hr'D
        have hmemP : (polarCoord.symm (r, θ), z) ∈ P :=
          ⟨x, ⟨r', θ', hr', hθ', hr'D, hx0, hx1⟩, hxeq⟩
        have hmemR : r ∈ Ioi (0 : ℝ) ∩ {r | (r, z) ∈ D} := ⟨hr, hrD⟩
        rw [indicator_of_mem hmemP, mul_one, indicator_of_mem hmemR,
          indicator_of_mem hθ_oo, id_eq, mul_one]
      · rw [indicator_of_notMem hmem, mul_zero]
        symm
        by_contra hnez
        have h1_mem : r ∈ Ioi (0 : ℝ) ∩ {r | (r, z) ∈ D} := by
          by_contra hnot; simp [indicator_of_notMem hnot] at hnez
        have h2_mem : θ ∈ Ioo θ₁ θ₂ := by
          by_contra hnot; simp [indicator_of_notMem hnot] at hnez
        apply hmem
        refine ⟨WithLp.toLp 2 ![r * cos θ, r * sin θ, z],
          ⟨r, θ, hr.le, Ioo_subset_Icc_self h2_mem, h1_mem.2, rfl, rfl⟩, ?_⟩
        ext <;> rfl
    rw [setIntegral_congr_ae polarCoord.open_target.measurableSet hae]
    have hsupp : ∀ p : ℝ × ℝ, p ∉ polarCoord.target → g p = 0 := fun ⟨r, θ⟩ hp ↦ by
      dsimp only [g]
      by_cases hr : r ∈ Ioi (0 : ℝ) ∩ {r | (r, z) ∈ D}
      · have hθ_not : θ ∉ Ioo θ₁ θ₂ := fun hθ_in ↦ hp ⟨hr.1,
          ⟨lt_of_le_of_lt h₁ hθ_in.1, lt_of_lt_of_le hθ_in.2 h₂⟩⟩
        simp [indicator_of_notMem hθ_not]
      · simp [indicator_of_notMem hr]
    have hrest : (∫ p in polarCoord.target, g p) = ∫ p : ℝ × ℝ, g p := by
      rw [← integral_indicator polarCoord.open_target.measurableSet]
      refine integral_congr_ae (Filter.Eventually.of_forall fun p ↦ ?_)
      by_cases hp : p ∈ polarCoord.target
      · exact indicator_of_mem hp g
      · rw [indicator_of_notMem hp, hsupp p hp]
    rw [hrest, Measure.volume_eq_prod, integral_prod_mul]
    have hθ_int : (∫ θ : ℝ, (Ioo θ₁ θ₂).indicator (fun _ ↦ (1 : ℝ)) θ) = θ₂ - θ₁ := by
      rw [integral_indicator measurableSet_Ioo, setIntegral_one_eq_measureReal,
        Real.volume_real_Ioo_of_le h₁₂]
    have hr_int : (∫ r : ℝ, (Ioi (0 : ℝ) ∩ {r | (r, z) ∈ D}).indicator id r) =
        ∫ r : ℝ, D.indicator (fun p : ℝ × ℝ ↦ p.1) (r, z) := by
      refine integral_congr_ae ?_
      filter_upwards [compl_mem_ae_iff.mpr (Real.volume_singleton (a := 0))] with r hr0
      have hr_ne : r ≠ 0 := by simpa using hr0
      by_cases hrD : (r, z) ∈ D
      · have hr_pos : 0 < r := lt_of_le_of_ne (hD_nonneg (r, z) hrD) hr_ne.symm
        have hmem1 : r ∈ Ioi (0 : ℝ) ∩ {r | (r, z) ∈ D} := ⟨hr_pos, hrD⟩
        rw [indicator_of_mem hmem1, indicator_of_mem hrD, id_eq]
      · have hnot1 : r ∉ Ioi (0 : ℝ) ∩ {r | (r, z) ∈ D} := fun h ↦ hrD h.2
        rw [indicator_of_notMem hnot1, indicator_of_notMem hrD]
    rw [hθ_int, hr_int, mul_comm]
  simp_rw [hslice]
  have hintD : Integrable (D.indicator fun p : ℝ × ℝ ↦ p.1) volume :=
    integrable_indicator_iff hD_meas |>.mpr
      (continuous_fst.continuousOn.integrableOn_compact hD_cpt)
  rw [integral_const_mul, ← integral_prod_symm _ hintD, ← Measure.volume_eq_prod,
    integral_indicator hD_meas]

/-- `solidOfRevolution D` coincides with the full angular sector `cylindricalSector (-π) π D`
for every profile $D \subseteq [0, \infty) \times \mathbb{R}$. -/
theorem solidOfRevolution_eq_cylindricalSector {D : Set (ℝ × ℝ)}
    (hD_nonneg : ∀ p ∈ D, 0 ≤ p.1) :
    solidOfRevolution D = cylindricalSector (-π) π D := by
  ext x; constructor
  · intro hx
    have _ := hD_nonneg (√(x 0 ^ 2 + x 1 ^ 2), x 2) hx
    set r := √(x 0 ^ 2 + x 1 ^ 2)
    have hr : 0 ≤ r := sqrt_nonneg _
    by_cases hr0 : r = 0
    · have hsq : x 0 ^ 2 + x 1 ^ 2 = 0 := by
        have := congrArg (· ^ 2) hr0
        rwa [sq_sqrt (by positivity), zero_pow two_ne_zero] at this
      have hx0 : x 0 = 0 := by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]
      have hx1 : x 1 = 0 := by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]
      exact ⟨0, 0, le_rfl, ⟨by linarith [pi_pos], pi_pos.le⟩, hr0 ▸ hx, by simp [hx0],
        by simp [hx1]⟩
    · let z : ℂ := ⟨x 0, x 1⟩
      have hzn : ‖z‖ = r := by
        rw [Complex.norm_def, Complex.normSq_apply]
        change √(x 0 * x 0 + x 1 * x 1) = √(x 0 ^ 2 + x 1 ^ 2)
        ring_nf
      have hzne : z ≠ 0 := fun hz ↦ hr0 (by rw [← hzn, hz, norm_zero])
      exact ⟨r, z.arg, hr, ⟨(Complex.neg_pi_lt_arg z).le, Complex.arg_le_pi z⟩, hx,
        by rw [Complex.cos_arg hzne, hzn, mul_div_cancel₀ _ hr0],
        by rw [Complex.sin_arg, hzn, mul_div_cancel₀ _ hr0]⟩
  · rintro ⟨r, θ, hr, _, hrD, hx0, hx1⟩
    change (√(x 0 ^ 2 + x 1 ^ 2), x 2) ∈ D
    have hsq : √(x 0 ^ 2 + x 1 ^ 2) = r := by
      rw [hx0, hx1,
        show (r * cos θ) ^ 2 + (r * sin θ) ^ 2 = r ^ 2 * (sin θ ^ 2 + cos θ ^ 2) by ring,
        sin_sq_add_cos_sq, mul_one, sqrt_sq hr]
    rwa [hsq]

/-- **Pappus's Volume Formula (Integral Form).** For any compact planar region
$D \subseteq [0, \infty) \times \mathbb{R}$, the 3D Lebesgue volume of `solidOfRevolution D` is
$2\pi \int_D r\,d\mathcal{L}^2(r, z)$. -/
theorem measureReal_solidOfRevolution {D : Set (ℝ × ℝ)}
    (hD_cpt : IsCompact D) (hD_nonneg : ∀ p ∈ D, 0 ≤ p.1) :
    volume.real (solidOfRevolution D) = 2 * π * ∫ p in D, p.1 := by
  rw [solidOfRevolution_eq_cylindricalSector hD_nonneg,
    measureReal_cylindricalSector le_rfl (by linarith [pi_pos]) le_rfl hD_cpt hD_nonneg]
  ring

/-- **Pappus's Centroid Volume Theorem.** For any compact planar region
$D \subseteq [0, \infty) \times \mathbb{R}$, the 3D Lebesgue volume of `solidOfRevolution D` equals
$2\pi \bar{r}(D)\,\mathcal{L}^2(D)$, where $\bar{r}(D) = \mathrm{radialCentroidCoord}(D)$ is the
radial coordinate of the planar centroid of $D$. -/
theorem measureReal_solidOfRevolution_eq_two_pi_mul_centroid {D : Set (ℝ × ℝ)}
    (hD_cpt : IsCompact D) (hD_nonneg : ∀ p ∈ D, 0 ≤ p.1) :
    volume.real (solidOfRevolution D) = 2 * π * radialCentroidCoord D * volume.real D := by
  rw [measureReal_solidOfRevolution hD_cpt hD_nonneg, radialCentroidCoord_def]
  by_cases hvol : volume.real D = 0
  · have hfin : volume D ≠ ⊤ := hD_cpt.measure_lt_top.ne
    have hnull : volume D = 0 := (measureReal_eq_zero_iff hfin).mp hvol
    have hint0 : (∫ p in D, p.1) = 0 := setIntegral_measure_zero _ hnull
    rw [hvol, hint0]; ring
  · field_simp [hvol]

/-- Closed-form 3D volume of revolving a `planarRadialShell a b rIn rOut` around the $e_2$-axis:
$\mathcal{L}^3(\mathrm{solidOfRevolution}(S)) = \pi \int_a^b (r_{\mathrm{out}}(z)^2 -
r_{\mathrm{in}}(z)^2)\,dz$. -/
theorem measureReal_solidOfRevolution_planarRadialShell {a b : ℝ} (hab : a ≤ b)
    {rIn rOut : ℝ → ℝ} (hIn : Continuous rIn) (hOut : Continuous rOut)
    (hnonneg : ∀ z ∈ Icc a b, 0 ≤ rIn z) (hle : ∀ z ∈ Icc a b, rIn z ≤ rOut z) :
    volume.real (solidOfRevolution (planarRadialShell a b rIn rOut)) =
      π * ∫ z in a..b, (rOut z ^ 2 - rIn z ^ 2) := by
  rw [measureReal_solidOfRevolution (isCompact_planarRadialShell hIn hOut)
      (fun p hp ↦ (hnonneg p.2 hp.1).trans hp.2.1),
    integral_fst_planarRadialShell hab hIn hOut hle]
  ring

/-- Closed-form 3D volume of revolving a `planarRadialShell a b rIn rOut` over a half-turn
$\theta \in [0, \pi]$:
$\mathcal{L}^3(\mathrm{cylindricalSector}(0, \pi, S)) = \frac{\pi}{2} \int_a^b
(r_{\mathrm{out}}(z)^2 - r_{\mathrm{in}}(z)^2)\,dz$. -/
theorem measureReal_halfSolidOfRevolution_planarRadialShell {a b : ℝ} (hab : a ≤ b)
    {rIn rOut : ℝ → ℝ} (hIn : Continuous rIn) (hOut : Continuous rOut)
    (hnonneg : ∀ z ∈ Icc a b, 0 ≤ rIn z) (hle : ∀ z ∈ Icc a b, rIn z ≤ rOut z) :
    volume.real (cylindricalSector 0 π (planarRadialShell a b rIn rOut)) =
      (π / 2) * ∫ z in a..b, (rOut z ^ 2 - rIn z ^ 2) := by
  rw [measureReal_cylindricalSector (by linarith [pi_pos]) pi_pos.le le_rfl
      (isCompact_planarRadialShell hIn hOut) (fun p hp ↦ (hnonneg p.2 hp.1).trans hp.2.1),
    integral_fst_planarRadialShell hab hIn hOut hle]
  ring

/-! ### 5. Positive and Degenerate Witnesses -/

/-- Positive benchmark witness: revolving the rectangular shell $[r_1, r_2] \times [0, h]$
($0 \le r_1 \le r_2$, $0 \le h$) around the $e_2$-axis yields a hollow cylinder of volume
$\pi (r_2^2 - r_1^2) h$. -/
theorem measureReal_solidOfRevolution_cylinderShell {r₁ r₂ h : ℝ}
    (hr₁ : 0 ≤ r₁) (hr : r₁ ≤ r₂) (hh : 0 ≤ h) :
    volume.real (solidOfRevolution (planarRadialShell 0 h (fun _ ↦ r₁) (fun _ ↦ r₂))) =
      π * (r₂ ^ 2 - r₁ ^ 2) * h := by
  rw [measureReal_solidOfRevolution_planarRadialShell hh continuous_const continuous_const
    (fun _ _ ↦ hr₁) (fun _ _ ↦ hr), intervalIntegral.integral_const, sub_zero, smul_eq_mul]
  ring

/-- Degenerate boundary witness: a cylindrical sector with zero angular span ($\theta_1 = \theta_2
\in [-\pi, \pi]$) has 3D Lebesgue volume $0$. -/
theorem measureReal_cylindricalSector_zero_span {θ : ℝ} (h₁ : -π ≤ θ) (h₂ : θ ≤ π)
    {D : Set (ℝ × ℝ)} (hD_cpt : IsCompact D) (hD_nonneg : ∀ p ∈ D, 0 ≤ p.1) :
    volume.real (cylindricalSector θ θ D) = 0 := by
  rw [measureReal_cylindricalSector h₁ le_rfl h₂ hD_cpt hD_nonneg, sub_self, zero_mul]

end
end EuclideanGeometry
