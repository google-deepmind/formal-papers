module

public import PaperLib.Analysis.CoronaCauchyBeltrami.BeltramiPullback
public import PaperLib.Analysis.CoronaCauchyBeltrami.RiemannUniformization
public import TauCeti.Geometry.Manifold.Instances.OnePoint.RoundSphere

/-!
# Global Beltrami Coefficients, Planar Restrictions, and Spherical Beltrami Solutions

This module develops the (under standard Lean axioms) foundational objects and invariance properties
for:

1. **Global `k`-Beltrami coefficients and antipodal chart pushforwards**
   (`Complex.IsGlobalBeltramiCoeff`, `Complex.antipodalBeltramiPushforward`): Lebesgue strongly
   measurable dilatation coefficients bounded a.e. by `0 ≤ k < 1`, embedding of compactly supported
   Beltrami coefficients, constant and negative witnesses, and modulus preservation under `ζ ↦ ζ⁻¹`.
2. **Riemann sphere chordal metric, planar restrictions, and Beltrami solutions**
   (`Complex.planarRestriction`, `Complex.onePointHomeomorph`, `Complex.planarHomeomorphOfFixInfty`,
   `Complex.sphericalChordalDist`, `Complex.IsSphericalBeltramiSolution`,
   `Complex.IsNormalizedSphericalBeltramiSolution`, `Complex.IsPlanarBeltramiSolution`,
   `Complex.IsNormalizedPlanarBeltramiSolution`): planar restrictions, one-point extensions,
   spherical chordal metric via `OnePoint.homeomorphSphere`, post-composition invariance by Möbius
   homeomorphisms, and normalized affine Beltrami witnesses.

The Ahlfors–Bers–Morrey measurable Riemann mapping and `L^∞` continuity megatheorems, their
base cases under standard Lean axioms and sharpness counterexamples, and their
`@[megatheorem_corollary]`
consequences live in `PaperLib.Analysis.CoronaCauchyBeltrami.MeasurableRiemann`.

## Main declarations

- `Complex.IsGlobalBeltramiCoeff`, `Complex.antipodalBeltramiPushforward`,
  `Complex.norm_antipodalBeltramiPushforward`,
  `Complex.IsCompactBeltramiCoeff.isGlobalBeltramiCoeff`.
- `Complex.planarRestriction`, `Complex.onePointHomeomorph`, `Complex.planarHomeomorphOfFixInfty`,
  `Complex.sphericalChordalDist`, `Complex.IsSphericalBeltramiSolution`,
  `Complex.IsNormalizedSphericalBeltramiSolution`, `Complex.IsPlanarBeltramiSolution`,
  `Complex.IsNormalizedPlanarBeltramiSolution`,
  `Complex.IsSphericalBeltramiSolution.trans_mobiusHomeomorph_of_map_infty`.
-/

@[expose] public section

namespace Complex

open Set Metric Filter MeasureTheory OnePoint
open scoped ComplexConjugate Topology

section GlobalBeltramiCoeff

/-- A function `μ : ℂ → ℂ` is a *global `k`-Beltrami coefficient* if `0 ≤ k < 1`, `μ` is Lebesgue
strongly measurable on `ℂ`, and `‖μ z‖ ≤ k` almost everywhere on `ℂ`. -/
def IsGlobalBeltramiCoeff (k : ℝ) (μ : ℂ → ℂ) : Prop :=
  IsBeltramiCoeff k ∧ AEStronglyMeasurable μ volume ∧ ∀ᵐ z : ℂ ∂volume, ‖μ z‖ ≤ k

/-- Definitional unfolding of `IsGlobalBeltramiCoeff`. -/
lemma isGlobalBeltramiCoeff_def (k : ℝ) (μ : ℂ → ℂ) :
    IsGlobalBeltramiCoeff k μ =
      (IsBeltramiCoeff k ∧ AEStronglyMeasurable μ volume ∧ ∀ᵐ z : ℂ ∂volume, ‖μ z‖ ≤ k) := rfl

/-- Characterization of `IsGlobalBeltramiCoeff` in terms of `0 ≤ k < 1`, measurability, and the
a.e. norm bound `‖μ z‖ ≤ k`. -/
@[simp, grind =]
lemma isGlobalBeltramiCoeff_iff {k : ℝ} {μ : ℂ → ℂ} :
    IsGlobalBeltramiCoeff k μ ↔
      IsBeltramiCoeff k ∧ AEStronglyMeasurable μ volume ∧ ∀ᵐ z : ℂ ∂volume, ‖μ z‖ ≤ k := Iff.rfl

/-- Extract the dilatation bound `0 ≤ k < 1` from `IsGlobalBeltramiCoeff k μ`. -/
lemma IsGlobalBeltramiCoeff.isBeltramiCoeff {k : ℝ} {μ : ℂ → ℂ}
    (hμ : IsGlobalBeltramiCoeff k μ) : IsBeltramiCoeff k := hμ.1

/-- Extract Lebesgue a.e. strong measurability from `IsGlobalBeltramiCoeff k μ`. -/
lemma IsGlobalBeltramiCoeff.aestronglyMeasurable {k : ℝ} {μ : ℂ → ℂ}
    (hμ : IsGlobalBeltramiCoeff k μ) : AEStronglyMeasurable μ volume := hμ.2.1

/-- Extract the a.e. essential supremum bound `‖μ z‖ ≤ k` from `IsGlobalBeltramiCoeff k μ`. -/
lemma IsGlobalBeltramiCoeff.ae_norm_le {k : ℝ} {μ : ℂ → ℂ}
    (hμ : IsGlobalBeltramiCoeff k μ) : ∀ᵐ z : ℂ ∂volume, ‖μ z‖ ≤ k := hμ.2.2

/-- Every global `k`-Beltrami coefficient belongs to `L^∞(ℂ)`. -/
theorem IsGlobalBeltramiCoeff.memLp_top {k : ℝ} {μ : ℂ → ℂ}
    (hμ : IsGlobalBeltramiCoeff k μ) : MemLp μ ⊤ volume :=
  memLp_top_of_bound hμ.aestronglyMeasurable k hμ.ae_norm_le

/-- Almost-everywhere congruence preserves `IsGlobalBeltramiCoeff`. -/
theorem IsGlobalBeltramiCoeff.congr {k : ℝ} {μ₁ μ₂ : ℂ → ℂ}
    (hμ₁ : IsGlobalBeltramiCoeff k μ₁) (h : μ₁ =ᵐ[volume] μ₂) :
    IsGlobalBeltramiCoeff k μ₂ := by
  refine ⟨hμ₁.isBeltramiCoeff, hμ₁.aestronglyMeasurable.congr h, ?_⟩
  filter_upwards [hμ₁.ae_norm_le, h] with z hz heq using heq ▸ hz

/-- Monotonicity of `IsGlobalBeltramiCoeff` in `k < 1`. -/
theorem IsGlobalBeltramiCoeff.mono {k₁ k₂ : ℝ} {μ : ℂ → ℂ}
    (hμ : IsGlobalBeltramiCoeff k₁ μ) (hle : k₁ ≤ k₂) (hk₂ : k₂ < 1) :
    IsGlobalBeltramiCoeff k₂ μ := by
  refine ⟨⟨hμ.isBeltramiCoeff.nonneg.trans hle, hk₂⟩, hμ.aestronglyMeasurable, ?_⟩
  filter_upwards [hμ.ae_norm_le] with z hz using hz.trans hle

/-- Real scalar contraction by `|t| ≤ 1` preserves `IsGlobalBeltramiCoeff`. -/
theorem IsGlobalBeltramiCoeff.smul_real {k t : ℝ} {μ : ℂ → ℂ}
    (hμ : IsGlobalBeltramiCoeff k μ) (ht : |t| ≤ 1) :
    IsGlobalBeltramiCoeff k (t • μ) := by
  refine ⟨hμ.isBeltramiCoeff, hμ.aestronglyMeasurable.const_smul t, ?_⟩
  filter_upwards [hμ.ae_norm_le] with z hz
  rw [Pi.smul_apply, norm_smul, Real.norm_eq_abs]
  exact (mul_le_mul ht hz (norm_nonneg _) zero_le_one).trans_eq (one_mul k)

/-- Every compactly supported `k`-Beltrami coefficient is a global `k`-Beltrami coefficient. -/
theorem IsCompactBeltramiCoeff.isGlobalBeltramiCoeff {k : ℝ} {μ : ℂ → ℂ}
    (hμ : IsCompactBeltramiCoeff k μ) : IsGlobalBeltramiCoeff k μ :=
  ⟨hμ.isBeltramiCoeff, hμ.aestronglyMeasurable, hμ.ae_norm_le⟩

/-- Every constant `c ∈ ℂ` with `‖c‖ ≤ k` (`0 ≤ k < 1`) defines a global `k`-Beltrami
coefficient. -/
theorem isGlobalBeltramiCoeff_const {k : ℝ} {c : ℂ} (hk : IsBeltramiCoeff k) (hc : ‖c‖ ≤ k) :
    IsGlobalBeltramiCoeff k (fun _ : ℂ ↦ c) :=
  ⟨hk, aestronglyMeasurable_const, Eventually.of_forall fun _ ↦ hc⟩

/-- Positive witness: `0` is a global `0`-Beltrami coefficient. -/
theorem isGlobalBeltramiCoeff_zero : IsGlobalBeltramiCoeff 0 0 :=
  isCompactBeltramiCoeff_zero.isGlobalBeltramiCoeff

/-- Negative witness: `fun _ ↦ 1` is not a global `k`-Beltrami coefficient for any `k : ℝ`. -/
theorem not_isGlobalBeltramiCoeff_const_one (k : ℝ) :
    ¬ IsGlobalBeltramiCoeff k (fun _ : ℂ ↦ (1 : ℂ)) := by
  rintro ⟨hk, _, hbound⟩
  have hfalse : ∀ᵐ _ : ℂ ∂volume, False := by
    filter_upwards [hbound] with z hz
    rw [norm_one] at hz
    exact not_lt_of_ge hz hk.lt_one
  exact (Metric.measure_ball_pos volume (0 : ℂ) one_pos).ne'
    (measure_mono_null (Set.subset_univ _) (by simpa using ae_iff.mp hfalse))

/-- Negative threshold witness: no function satisfies `IsGlobalBeltramiCoeff 1 μ`. -/
theorem not_isGlobalBeltramiCoeff_one (μ : ℂ → ℂ) :
    ¬ IsGlobalBeltramiCoeff 1 μ := fun h ↦ not_isBeltramiCoeff_one h.isBeltramiCoeff

/-- Antipodal chart pushforward `μ̃(ζ) = μ(ζ⁻¹) * (ζ^2 / conj (ζ^2))` for `ζ ≠ 0` and `0` at `0`. -/
noncomputable def antipodalBeltramiPushforward (μ : ℂ → ℂ) (ζ : ℂ) : ℂ :=
  if ζ = 0 then 0 else μ ζ⁻¹ * (ζ ^ 2 / conj (ζ ^ 2))

/-- Definitional unfolding of `antipodalBeltramiPushforward`. -/
lemma antipodalBeltramiPushforward_def (μ : ℂ → ℂ) :
    antipodalBeltramiPushforward μ =
      fun ζ ↦ if ζ = 0 then 0 else μ ζ⁻¹ * (ζ ^ 2 / conj (ζ ^ 2)) := rfl

/-- Evaluation formula for `antipodalBeltramiPushforward μ` at `ζ`. -/
@[grind =]
lemma antipodalBeltramiPushforward_apply (μ : ℂ → ℂ) (ζ : ℂ) :
    antipodalBeltramiPushforward μ ζ =
      if ζ = 0 then 0 else μ ζ⁻¹ * (ζ ^ 2 / conj (ζ ^ 2)) := rfl

/-- The antipodal Beltrami pushforward takes the value `0` at `ζ = 0`. -/
@[simp, grind =]
lemma antipodalBeltramiPushforward_zero (μ : ℂ → ℂ) :
    antipodalBeltramiPushforward μ 0 = 0 := by simp [antipodalBeltramiPushforward_apply]

/-- Evaluation of `antipodalBeltramiPushforward μ` at a nonzero point `ζ ≠ 0`. -/
@[simp, grind =]
lemma antipodalBeltramiPushforward_of_ne_zero (μ : ℂ → ℂ) {ζ : ℂ} (hζ : ζ ≠ 0) :
    antipodalBeltramiPushforward μ ζ = μ ζ⁻¹ * (ζ ^ 2 / conj (ζ ^ 2)) := by
  simp [antipodalBeltramiPushforward_apply, hζ]

/-- For every `ζ ≠ 0`, `‖antipodalBeltramiPushforward μ ζ‖ = ‖μ ζ⁻¹‖`. -/
theorem norm_antipodalBeltramiPushforward (μ : ℂ → ℂ) {ζ : ℂ} (hζ : ζ ≠ 0) :
    ‖antipodalBeltramiPushforward μ ζ‖ = ‖μ ζ⁻¹‖ := by
  rw [antipodalBeltramiPushforward_of_ne_zero μ hζ, norm_mul, norm_div, norm_conj,
    div_self (norm_ne_zero_iff.mpr (pow_ne_zero 2 hζ)), mul_one]

end GlobalBeltramiCoeff

section SphericalAndPlanarBeltramiSolutions

/-- Planar restriction `f_Φ : ℂ → ℂ` of `Φ : OnePoint ℂ → OnePoint ℂ`, taking value `w` when
`Φ z = (w : OnePoint ℂ)` and `0` when `Φ z = ∞`. -/
noncomputable def planarRestriction (Φ : OnePoint ℂ → OnePoint ℂ) (z : ℂ) : ℂ :=
  OnePoint.rec 0 id (Φ z)

/-- Definitional unfolding of `planarRestriction`. -/
lemma planarRestriction_def (Φ : OnePoint ℂ → OnePoint ℂ) :
    planarRestriction Φ = fun z ↦ OnePoint.rec 0 id (Φ z) := rfl

/-- Evaluation formula for `planarRestriction Φ` at `z`. -/
@[grind =]
lemma planarRestriction_apply (Φ : OnePoint ℂ → OnePoint ℂ) (z : ℂ) :
    planarRestriction Φ z = OnePoint.rec 0 id (Φ z) := rfl

/-- When `Φ z = (w : OnePoint ℂ)`, the planar restriction of `Φ` at `z` equals `w`. -/
lemma planarRestriction_of_eq_coe {Φ : OnePoint ℂ → OnePoint ℂ} {z w : ℂ}
    (h : Φ z = w) : planarRestriction Φ z = w := by rw [planarRestriction_apply, h]; rfl

/-- When `Φ z = ∞`, the planar restriction of `Φ` at `z` takes the totalized default `0`. -/
lemma planarRestriction_of_eq_infty {Φ : OnePoint ℂ → OnePoint ℂ} {z : ℂ}
    (h : Φ z = ∞) : planarRestriction Φ z = 0 := by rw [planarRestriction_apply, h]; rfl

/-- Coercing `planarRestriction Φ z` back to `OnePoint ℂ` recovers `Φ z` whenever `Φ z ≠ ∞`. -/
lemma coe_planarRestriction_of_ne_infty {Φ : OnePoint ℂ → OnePoint ℂ} {z : ℂ}
    (hz : Φ z ≠ ∞) : ((planarRestriction Φ z : ℂ) : OnePoint ℂ) = Φ z := by
  obtain ⟨w, hw⟩ := OnePoint.ne_infty_iff_exists.mp hz
  rw [planarRestriction_of_eq_coe hw.symm, hw]

/-- Continuity of `planarRestriction Φ` at any finite non-pole point `Φ z ≠ ∞`. -/
theorem continuousAt_planarRestriction (Φ : OnePoint ℂ ≃ₜ OnePoint ℂ) {z : ℂ}
    (hz : Φ z ≠ ∞) : ContinuousAt (planarRestriction Φ) z := by
  obtain ⟨w, hw⟩ := OnePoint.ne_infty_iff_exists.mp hz
  rw [Metric.continuousAt_iff]
  intro ε hε
  have hV : (↑) '' Metric.ball w ε ∈ 𝓝 (Φ z) :=
    hw ▸ (OnePoint.nhds_coe_eq w).symm ▸ Filter.image_mem_map (Metric.ball_mem_nhds w hε)
  obtain ⟨δ, hδ, hsub⟩ := Metric.mem_nhds_iff.mp
    ((Φ.continuous.comp OnePoint.continuous_coe).continuousAt.preimage_mem_nhds hV)
  refine ⟨δ, hδ, fun u hu ↦ ?_⟩
  obtain ⟨v, hv_mem, hv_eq⟩ := hsub hu
  rwa [planarRestriction_of_eq_coe hv_eq.symm, planarRestriction_of_eq_coe hw.symm]

/-- One-point spherical extension `ŵ : OnePoint ℂ ≃ₜ OnePoint ℂ` of `w : ℂ ≃ₜ ℂ`. -/
noncomputable def onePointHomeomorph (w : ℂ ≃ₜ ℂ) : OnePoint ℂ ≃ₜ OnePoint ℂ := w.onePointCongr

/-- Definitional unfolding of `onePointHomeomorph` as `Homeomorph.onePointCongr`. -/
lemma onePointHomeomorph_def (w : ℂ ≃ₜ ℂ) : onePointHomeomorph w = w.onePointCongr := rfl

/-- On finite points `z : ℂ`, `onePointHomeomorph w` acts as `w z`. -/
@[simp, grind =]
lemma onePointHomeomorph_apply_coe (w : ℂ ≃ₜ ℂ) (z : ℂ) : onePointHomeomorph w z = w z := rfl

/-- `onePointHomeomorph w` fixes the point at infinity `∞`. -/
@[simp, grind =]
lemma onePointHomeomorph_apply_infty (w : ℂ ≃ₜ ℂ) : onePointHomeomorph w ∞ = ∞ := rfl

/-- The inverse of `onePointHomeomorph w` is `onePointHomeomorph w.symm`. -/
@[simp, grind =]
lemma onePointHomeomorph_symm (w : ℂ ≃ₜ ℂ) :
    (onePointHomeomorph w).symm = onePointHomeomorph w.symm := rfl

/-- The one-point extension of the identity homeomorphism on `ℂ` is the identity on
`OnePoint ℂ`. -/
@[simp]
lemma onePointHomeomorph_refl :
    onePointHomeomorph (Homeomorph.refl ℂ) = Homeomorph.refl (OnePoint ℂ) := by
  ext p; induction p using OnePoint.rec <;> rfl

/-- Functoriality of `onePointHomeomorph` under composition of planar homeomorphisms. -/
@[simp]
lemma onePointHomeomorph_trans (w₁ w₂ : ℂ ≃ₜ ℂ) :
    onePointHomeomorph (w₁.trans w₂) = (onePointHomeomorph w₁).trans (onePointHomeomorph w₂) := by
  ext p; induction p using OnePoint.rec <;> rfl

/-- The planar restriction of `onePointHomeomorph w` recovers `w`. -/
@[simp, grind =]
lemma planarRestriction_onePointHomeomorph (w : ℂ ≃ₜ ℂ) (z : ℂ) :
    planarRestriction (onePointHomeomorph w) z = w z := rfl

/-- The planar restriction of the identity homeomorphism on `OnePoint ℂ` is the identity on
`ℂ`. -/
@[simp]
lemma planarRestriction_refl (z : ℂ) :
    planarRestriction (Homeomorph.refl (OnePoint ℂ)) z = z := rfl

/-- If `Φ : OnePoint ℂ ≃ₜ OnePoint ℂ` fixes `∞`, `planarRestriction Φ` promotes to `ℂ ≃ₜ ℂ`. -/
noncomputable def planarHomeomorphOfFixInfty (Φ : OnePoint ℂ ≃ₜ OnePoint ℂ) (hΦ : Φ ∞ = ∞) :
    ℂ ≃ₜ ℂ where
  toFun := planarRestriction Φ
  invFun := planarRestriction Φ.symm
  left_inv z := by
    have hz : Φ z ≠ ∞ := fun h ↦ OnePoint.coe_ne_infty z (Φ.injective (h.trans hΦ.symm))
    exact planarRestriction_of_eq_coe <| Φ.injective <| by
      rw [Φ.apply_symm_apply, coe_planarRestriction_of_ne_infty hz]
  right_inv w := by
    have hsymm : Φ.symm ∞ = ∞ := Φ.injective (by rw [Φ.apply_symm_apply, hΦ])
    have hw : Φ.symm w ≠ ∞ := fun h ↦
      OnePoint.coe_ne_infty w (Φ.symm.injective (h.trans hsymm.symm))
    exact planarRestriction_of_eq_coe <| Φ.symm.injective <| by
      rw [Φ.symm_apply_apply, coe_planarRestriction_of_ne_infty hw]
  continuous_toFun := continuous_iff_continuousAt.mpr fun z ↦
    continuousAt_planarRestriction Φ fun h ↦ OnePoint.coe_ne_infty z (Φ.injective (h.trans hΦ.symm))
  continuous_invFun := by
    have hsymm : Φ.symm ∞ = ∞ := Φ.injective (by rw [Φ.apply_symm_apply, hΦ])
    exact continuous_iff_continuousAt.mpr fun z ↦
      continuousAt_planarRestriction Φ.symm fun h ↦
        OnePoint.coe_ne_infty z (Φ.symm.injective (h.trans hsymm.symm))

/-- Evaluation of `planarHomeomorphOfFixInfty Φ hΦ` as `planarRestriction Φ`. -/
@[simp, grind =]
lemma planarHomeomorphOfFixInfty_apply (Φ : OnePoint ℂ ≃ₜ OnePoint ℂ) (hΦ : Φ ∞ = ∞) (z : ℂ) :
    planarHomeomorphOfFixInfty Φ hΦ z = planarRestriction Φ z := rfl

/-- Evaluation of the inverse `(planarHomeomorphOfFixInfty Φ hΦ).symm` as
`planarRestriction Φ.symm`. -/
@[simp, grind =]
lemma planarHomeomorphOfFixInfty_symm_apply (Φ : OnePoint ℂ ≃ₜ OnePoint ℂ) (hΦ : Φ ∞ = ∞)
    (w : ℂ) : (planarHomeomorphOfFixInfty Φ hΦ).symm w = planarRestriction Φ.symm w := rfl

/-- Re-extending `planarHomeomorphOfFixInfty Φ hΦ` to `OnePoint ℂ` recovers `Φ`. -/
@[simp]
lemma onePointHomeomorph_planarHomeomorphOfFixInfty (Φ : OnePoint ℂ ≃ₜ OnePoint ℂ)
    (hΦ : Φ ∞ = ∞) : onePointHomeomorph (planarHomeomorphOfFixInfty Φ hΦ) = Φ := by
  ext p
  induction p using OnePoint.rec with
  | infty => exact hΦ.symm
  | coe z =>
    exact coe_planarRestriction_of_ne_infty fun h ↦
      OnePoint.coe_ne_infty z (Φ.injective (h.trans hΦ.symm))

/-- Spherical chordal metric `σ(p, q)` on `OnePoint ℂ` via `OnePoint.homeomorphSphere`. -/
noncomputable def sphericalChordalDist (p q : OnePoint ℂ) : ℝ :=
  dist (OnePoint.homeomorphSphere p) (OnePoint.homeomorphSphere q)

/-- Definitional unfolding of `sphericalChordalDist`. -/
lemma sphericalChordalDist_def :
    sphericalChordalDist =
      fun p q : OnePoint ℂ ↦ dist (OnePoint.homeomorphSphere p) (OnePoint.homeomorphSphere q) := rfl

/-- Pointwise evaluation formula for `sphericalChordalDist`. -/
@[grind =]
lemma sphericalChordalDist_apply (p q : OnePoint ℂ) :
    sphericalChordalDist p q =
      dist (OnePoint.homeomorphSphere p) (OnePoint.homeomorphSphere q) := rfl

/-- Nonnegativity of the spherical chordal metric. -/
theorem sphericalChordalDist_nonneg (p q : OnePoint ℂ) : 0 ≤ sphericalChordalDist p q :=
  dist_nonneg

/-- The spherical chordal distance from any point to itself is `0`. -/
@[simp, grind =]
lemma sphericalChordalDist_self (p : OnePoint ℂ) : sphericalChordalDist p p = 0 := dist_self _

/-- Identity of indiscernibles for the spherical chordal metric. -/
@[simp, grind =]
theorem sphericalChordalDist_eq_zero_iff {p q : OnePoint ℂ} :
    sphericalChordalDist p q = 0 ↔ p = q :=
  dist_eq_zero.trans OnePoint.homeomorphSphere.injective.eq_iff

/-- Symmetry of the spherical chordal metric. -/
theorem sphericalChordalDist_comm (p q : OnePoint ℂ) :
    sphericalChordalDist p q = sphericalChordalDist q p := dist_comm _ _

/-- Triangle inequality for the spherical chordal metric. -/
theorem sphericalChordalDist_triangle (p q r : OnePoint ℂ) :
    sphericalChordalDist p r ≤ sphericalChordalDist p q + sphericalChordalDist q r :=
  dist_triangle _ _ _

/-- Joint continuity of `sphericalChordalDist` on `OnePoint ℂ × OnePoint ℂ`. -/
theorem continuous_sphericalChordalDist :
    Continuous (fun pq : OnePoint ℂ × OnePoint ℂ ↦ sphericalChordalDist pq.1 pq.2) :=
  continuous_dist.comp
    ((OnePoint.homeomorphSphere.continuous.comp continuous_fst).prodMk
      (OnePoint.homeomorphSphere.continuous.comp continuous_snd))

/-- Convergence in `OnePoint ℂ` is equivalent to convergence to `0` in `sphericalChordalDist`. -/
theorem tendsto_sphericalChordalDist_iff {α : Type*} {l : Filter α} {f : α → OnePoint ℂ}
    {p : OnePoint ℂ} :
    Tendsto (fun x ↦ sphericalChordalDist (f x) p) l (𝓝 0) ↔ Tendsto f l (𝓝 p) := by
  rw [OnePoint.homeomorphSphere.isInducing.tendsto_nhds_iff]
  change Tendsto (fun x ↦ dist ((OnePoint.homeomorphSphere ∘ f) x) (OnePoint.homeomorphSphere p))
    l (𝓝 0) ↔ _
  exact tendsto_iff_dist_tendsto_zero.symm

/-- A homeomorphism `Φ : OnePoint ℂ ≃ₜ OnePoint ℂ` is a *general spherical `k`-Beltrami solution*
for `μ : ℂ → ℂ` if `0 ≤ k < 1`, `planarRestriction Φ` is `maximalDilatation k`-quasiconformal on
`{z ∈ ℂ | Φ z ≠ ∞}`, and `∂_{\bar z} f_Φ = μ * ∂_z f_Φ` a.e. there. -/
def IsSphericalBeltramiSolution (k : ℝ) (μ : ℂ → ℂ) (Φ : OnePoint ℂ ≃ₜ OnePoint ℂ) : Prop :=
  IsBeltramiCoeff k ∧
    IsQuasiconformalHomeomorphOn (maximalDilatation k) (planarRestriction Φ)
      {z : ℂ | Φ z ≠ ∞} (planarRestriction Φ '' {z : ℂ | Φ z ≠ ∞}) ∧
    ∀ᵐ z : ℂ ∂volume.restrict {z : ℂ | Φ z ≠ ∞},
      planarWirtingerDerivBar (planarRestriction Φ) z =
        μ z * planarWirtingerDeriv (planarRestriction Φ) z

/-- Definitional unfolding of `IsSphericalBeltramiSolution`. -/
lemma isSphericalBeltramiSolution_def (k : ℝ) (μ : ℂ → ℂ) (Φ : OnePoint ℂ ≃ₜ OnePoint ℂ) :
    IsSphericalBeltramiSolution k μ Φ =
      (IsBeltramiCoeff k ∧
        IsQuasiconformalHomeomorphOn (maximalDilatation k) (planarRestriction Φ)
          {z : ℂ | Φ z ≠ ∞} (planarRestriction Φ '' {z : ℂ | Φ z ≠ ∞}) ∧
        ∀ᵐ z : ℂ ∂volume.restrict {z : ℂ | Φ z ≠ ∞},
          planarWirtingerDerivBar (planarRestriction Φ) z =
            μ z * planarWirtingerDeriv (planarRestriction Φ) z) := rfl

/-- Characterization of `IsSphericalBeltramiSolution` in terms of `IsBeltramiCoeff k`,
quasiconformality on `{z : ℂ | Φ z ≠ ∞}`, and the a.e. Beltrami equation. -/
@[simp, grind =]
lemma isSphericalBeltramiSolution_iff {k : ℝ} {μ : ℂ → ℂ} {Φ : OnePoint ℂ ≃ₜ OnePoint ℂ} :
    IsSphericalBeltramiSolution k μ Φ ↔
      IsBeltramiCoeff k ∧
        IsQuasiconformalHomeomorphOn (maximalDilatation k) (planarRestriction Φ)
          {z : ℂ | Φ z ≠ ∞} (planarRestriction Φ '' {z : ℂ | Φ z ≠ ∞}) ∧
        ∀ᵐ z : ℂ ∂volume.restrict {z : ℂ | Φ z ≠ ∞},
          planarWirtingerDerivBar (planarRestriction Φ) z =
            μ z * planarWirtingerDeriv (planarRestriction Φ) z := Iff.rfl

/-- A homeomorphism `Φ : OnePoint ℂ ≃ₜ OnePoint ℂ` is a *`(0, 1, ∞)`-normalized spherical
`k`-Beltrami solution* for `μ` if it is a spherical `k`-Beltrami solution fixing `0`, `1`, `∞`. -/
def IsNormalizedSphericalBeltramiSolution (k : ℝ) (μ : ℂ → ℂ)
    (Φ : OnePoint ℂ ≃ₜ OnePoint ℂ) : Prop :=
  IsSphericalBeltramiSolution k μ Φ ∧
    Φ ((0 : ℂ) : OnePoint ℂ) = ((0 : ℂ) : OnePoint ℂ) ∧
    Φ ((1 : ℂ) : OnePoint ℂ) = ((1 : ℂ) : OnePoint ℂ) ∧
    Φ ∞ = ∞

/-- Definitional unfolding of `IsNormalizedSphericalBeltramiSolution`. -/
lemma isNormalizedSphericalBeltramiSolution_def (k : ℝ) (μ : ℂ → ℂ)
    (Φ : OnePoint ℂ ≃ₜ OnePoint ℂ) :
    IsNormalizedSphericalBeltramiSolution k μ Φ =
      (IsSphericalBeltramiSolution k μ Φ ∧
        Φ ((0 : ℂ) : OnePoint ℂ) = ((0 : ℂ) : OnePoint ℂ) ∧
        Φ ((1 : ℂ) : OnePoint ℂ) = ((1 : ℂ) : OnePoint ℂ) ∧
        Φ ∞ = ∞) := rfl

/-- Characterization of `IsNormalizedSphericalBeltramiSolution` as a spherical `k`-Beltrami
solution fixing `0`, `1`, and `∞`. -/
@[simp, grind =]
lemma isNormalizedSphericalBeltramiSolution_iff {k : ℝ} {μ : ℂ → ℂ}
    {Φ : OnePoint ℂ ≃ₜ OnePoint ℂ} :
    IsNormalizedSphericalBeltramiSolution k μ Φ ↔
      IsSphericalBeltramiSolution k μ Φ ∧
        Φ ((0 : ℂ) : OnePoint ℂ) = ((0 : ℂ) : OnePoint ℂ) ∧
        Φ ((1 : ℂ) : OnePoint ℂ) = ((1 : ℂ) : OnePoint ℂ) ∧
        Φ ∞ = ∞ := Iff.rfl

/-- Extract the underlying `IsSphericalBeltramiSolution` property from a normalized solution. -/
lemma IsNormalizedSphericalBeltramiSolution.isSphericalBeltramiSolution {k : ℝ} {μ : ℂ → ℂ}
    {Φ : OnePoint ℂ ≃ₜ OnePoint ℂ} (hΦ : IsNormalizedSphericalBeltramiSolution k μ Φ) :
    IsSphericalBeltramiSolution k μ Φ := hΦ.1

/-- A normalized spherical Beltrami solution fixes `0`. -/
lemma IsNormalizedSphericalBeltramiSolution.map_zero {k : ℝ} {μ : ℂ → ℂ}
    {Φ : OnePoint ℂ ≃ₜ OnePoint ℂ} (hΦ : IsNormalizedSphericalBeltramiSolution k μ Φ) :
    Φ ((0 : ℂ) : OnePoint ℂ) = ((0 : ℂ) : OnePoint ℂ) := hΦ.2.1

/-- A normalized spherical Beltrami solution fixes `1`. -/
lemma IsNormalizedSphericalBeltramiSolution.map_one {k : ℝ} {μ : ℂ → ℂ}
    {Φ : OnePoint ℂ ≃ₜ OnePoint ℂ} (hΦ : IsNormalizedSphericalBeltramiSolution k μ Φ) :
    Φ ((1 : ℂ) : OnePoint ℂ) = ((1 : ℂ) : OnePoint ℂ) := hΦ.2.2.1

/-- A normalized spherical Beltrami solution fixes `∞`. -/
lemma IsNormalizedSphericalBeltramiSolution.map_infty {k : ℝ} {μ : ℂ → ℂ}
    {Φ : OnePoint ℂ ≃ₜ OnePoint ℂ} (hΦ : IsNormalizedSphericalBeltramiSolution k μ Φ) :
    Φ ∞ = ∞ := hΦ.2.2.2

/-- The planar restriction of a normalized spherical Beltrami solution fixes `0`. -/
lemma IsNormalizedSphericalBeltramiSolution.planarRestriction_zero {k : ℝ} {μ : ℂ → ℂ}
    {Φ : OnePoint ℂ ≃ₜ OnePoint ℂ} (hΦ : IsNormalizedSphericalBeltramiSolution k μ Φ) :
    planarRestriction Φ 0 = 0 := planarRestriction_of_eq_coe hΦ.map_zero

/-- The planar restriction of a normalized spherical Beltrami solution fixes `1`. -/
lemma IsNormalizedSphericalBeltramiSolution.planarRestriction_one {k : ℝ} {μ : ℂ → ℂ}
    {Φ : OnePoint ℂ ≃ₜ OnePoint ℂ} (hΦ : IsNormalizedSphericalBeltramiSolution k μ Φ) :
    planarRestriction Φ 1 = 1 := planarRestriction_of_eq_coe hΦ.map_one

/-- Almost-everywhere congruence of Beltrami coefficients preserves
`IsSphericalBeltramiSolution`. -/
theorem IsSphericalBeltramiSolution.congr_ae {k : ℝ} {μ₁ μ₂ : ℂ → ℂ}
    {Φ : OnePoint ℂ ≃ₜ OnePoint ℂ} (hΦ : IsSphericalBeltramiSolution k μ₁ Φ)
    (hμ : μ₁ =ᵐ[volume] μ₂) : IsSphericalBeltramiSolution k μ₂ Φ := by
  refine ⟨hΦ.1, hΦ.2.1, ?_⟩
  filter_upwards [hΦ.2.2, ae_restrict_of_ae hμ] with z hz heq using heq ▸ hz

/-- Monotonicity of `IsSphericalBeltramiSolution` in `k < 1`. -/
theorem IsSphericalBeltramiSolution.mono {k₁ k₂ : ℝ} {μ : ℂ → ℂ}
    {Φ : OnePoint ℂ ≃ₜ OnePoint ℂ} (hΦ : IsSphericalBeltramiSolution k₁ μ Φ)
    (hle : k₁ ≤ k₂) (hk₂ : k₂ < 1) : IsSphericalBeltramiSolution k₂ μ Φ := by
  have hk₁ : IsBeltramiCoeff k₁ := hΦ.1
  have hk₂' : IsBeltramiCoeff k₂ := ⟨hk₁.nonneg.trans hle, hk₂⟩
  obtain ⟨_, he, hacl, hloc, hdf, hJ, hbar⟩ := hΦ.2.1
  refine ⟨hk₂', ⟨one_le_maximalDilatation hk₂', he, hacl, hloc, hdf, hJ, ?_⟩, hΦ.2.2⟩
  filter_upwards [hbar] with z hz
  rw [beltramiEccentricity_maximalDilatation hk₁.lt_one] at hz
  rw [beltramiEccentricity_maximalDilatation hk₂]
  exact hz.trans (mul_le_mul_of_nonneg_right hle (norm_nonneg _))

/-- Monotonicity of `IsNormalizedSphericalBeltramiSolution` in `k < 1`. -/
theorem IsNormalizedSphericalBeltramiSolution.mono {k₁ k₂ : ℝ} {μ : ℂ → ℂ}
    {Φ : OnePoint ℂ ≃ₜ OnePoint ℂ} (hΦ : IsNormalizedSphericalBeltramiSolution k₁ μ Φ)
    (hle : k₁ ≤ k₂) (hk₂ : k₂ < 1) : IsNormalizedSphericalBeltramiSolution k₂ μ Φ :=
  ⟨hΦ.1.mono hle hk₂, hΦ.2⟩

/-- A planar homeomorphism `w : ℂ ≃ₜ ℂ` is a *planar `k`-Beltrami solution* for `μ` if
`onePointHomeomorph w` is a general spherical `k`-Beltrami solution for `μ`. -/
def IsPlanarBeltramiSolution (k : ℝ) (μ : ℂ → ℂ) (w : ℂ ≃ₜ ℂ) : Prop :=
  IsSphericalBeltramiSolution k μ (onePointHomeomorph w)

/-- Definitional unfolding of `IsPlanarBeltramiSolution`. -/
lemma isPlanarBeltramiSolution_def (k : ℝ) (μ : ℂ → ℂ) (w : ℂ ≃ₜ ℂ) :
    IsPlanarBeltramiSolution k μ w =
      IsSphericalBeltramiSolution k μ (onePointHomeomorph w) := rfl

/-- Characterization of `IsPlanarBeltramiSolution` via the one-point spherical extension. -/
@[simp, grind =]
lemma isPlanarBeltramiSolution_iff {k : ℝ} {μ : ℂ → ℂ} {w : ℂ ≃ₜ ℂ} :
    IsPlanarBeltramiSolution k μ w ↔
      IsSphericalBeltramiSolution k μ (onePointHomeomorph w) := Iff.rfl

/-- Whole-plane characterization of `IsPlanarBeltramiSolution`. -/
theorem isPlanarBeltramiSolution_iff_univ {k : ℝ} {μ : ℂ → ℂ} {w : ℂ ≃ₜ ℂ} :
    IsPlanarBeltramiSolution k μ w ↔
      IsBeltramiCoeff k ∧
        IsQuasiconformalHomeomorphOn (maximalDilatation k) w Set.univ Set.univ ∧
        ∀ᵐ z : ℂ ∂volume, planarWirtingerDerivBar w z = μ z * planarWirtingerDeriv w z := by
  have hdom : {z : ℂ | onePointHomeomorph w z ≠ ∞} = Set.univ :=
    Set.eq_univ_of_forall fun z ↦ OnePoint.coe_ne_infty (w z)
  have hfun : planarRestriction (onePointHomeomorph w) = (w : ℂ → ℂ) := rfl
  have himg : (w : ℂ → ℂ) '' Set.univ = Set.univ := Set.image_univ_of_surjective w.surjective
  rw [isPlanarBeltramiSolution_iff, isSphericalBeltramiSolution_iff, hdom, hfun, himg,
    Measure.restrict_univ]

/-- A planar homeomorphism `w : ℂ ≃ₜ ℂ` is a *`(0, 1)`-normalized planar `k`-Beltrami solution*
for `μ` if `onePointHomeomorph w` is a `(0, 1, ∞)`-normalized spherical `k`-Beltrami solution. -/
def IsNormalizedPlanarBeltramiSolution (k : ℝ) (μ : ℂ → ℂ) (w : ℂ ≃ₜ ℂ) : Prop :=
  IsNormalizedSphericalBeltramiSolution k μ (onePointHomeomorph w)

/-- Definitional unfolding of `IsNormalizedPlanarBeltramiSolution`. -/
lemma isNormalizedPlanarBeltramiSolution_def (k : ℝ) (μ : ℂ → ℂ) (w : ℂ ≃ₜ ℂ) :
    IsNormalizedPlanarBeltramiSolution k μ w =
      IsNormalizedSphericalBeltramiSolution k μ (onePointHomeomorph w) := rfl

/-- Characterization of `IsNormalizedPlanarBeltramiSolution` via the one-point spherical
extension. -/
@[simp, grind =]
lemma isNormalizedPlanarBeltramiSolution_iff {k : ℝ} {μ : ℂ → ℂ} {w : ℂ ≃ₜ ℂ} :
    IsNormalizedPlanarBeltramiSolution k μ w ↔
      IsNormalizedSphericalBeltramiSolution k μ (onePointHomeomorph w) := Iff.rfl

/-- Characterization of `IsNormalizedPlanarBeltramiSolution` via `w 0 = 0` and `w 1 = 1`. -/
theorem isNormalizedPlanarBeltramiSolution_iff_map_zero_one {k : ℝ} {μ : ℂ → ℂ} {w : ℂ ≃ₜ ℂ} :
    IsNormalizedPlanarBeltramiSolution k μ w ↔
      IsPlanarBeltramiSolution k μ w ∧ w 0 = 0 ∧ w 1 = 1 := by
  rw [isNormalizedPlanarBeltramiSolution_iff, isNormalizedSphericalBeltramiSolution_iff,
    isPlanarBeltramiSolution_iff]
  simp

/-- Every compactly supported `k`-Beltrami solution conformal at `∞` is a planar `k`-Beltrami
solution. -/
theorem IsCompactBeltramiSolution.isPlanarBeltramiSolution {k : ℝ} {μ : ℂ → ℂ} {ρ : ℂ ≃ₜ ℂ}
    (hρ : IsCompactBeltramiSolution k μ ρ) : IsPlanarBeltramiSolution k μ ρ :=
  isPlanarBeltramiSolution_iff_univ.mpr
    ⟨hρ.isCompactBeltramiCoeff.isBeltramiCoeff, hρ.isQuasiconformalHomeomorphOn,
      hρ.ae_planarWirtingerDerivBar_eq⟩

/-- Positive witness: `Homeomorph.refl ℂ` is a `(0, 1)`-normalized planar `0`-Beltrami solution. -/
theorem isPlanarBeltramiSolution_refl :
    IsNormalizedPlanarBeltramiSolution 0 0 (Homeomorph.refl ℂ) :=
  isNormalizedPlanarBeltramiSolution_iff_map_zero_one.mpr
    ⟨isCompactBeltramiSolution_refl.isPlanarBeltramiSolution, rfl, rfl⟩

/-- Positive witness: `Homeomorph.refl (OnePoint ℂ)` is a `(0, 1, ∞)`-normalized spherical
`0`-Beltrami solution for `0`. -/
theorem isSphericalBeltramiSolution_refl :
    IsNormalizedSphericalBeltramiSolution 0 0 (Homeomorph.refl (OnePoint ℂ)) := by
  rw [← onePointHomeomorph_refl]
  exact isPlanarBeltramiSolution_refl

/-- For `‖c‖ ≤ k < 1` (`0 ≤ k < 1`), `affineBeltramiHomeomorph c hc` is a `(0, 1)`-normalized
planar `k`-Beltrami solution for `fun _ ↦ c`. -/
theorem isNormalizedPlanarBeltramiSolution_affineBeltramiHomeomorph {k : ℝ} {c : ℂ}
    (hk : IsBeltramiCoeff k) (hc_le : ‖c‖ ≤ k) :
    IsNormalizedPlanarBeltramiSolution k (fun _ : ℂ ↦ c)
      (affineBeltramiHomeomorph c (hc_le.trans_lt hk.lt_one)) := by
  have hc : ‖c‖ < 1 := hc_le.trans_lt hk.lt_one
  have h_norm_c : IsNormalizedPlanarBeltramiSolution ‖c‖ (fun _ : ℂ ↦ c)
      (affineBeltramiHomeomorph c hc) := by
    rw [isNormalizedPlanarBeltramiSolution_iff_map_zero_one, isPlanarBeltramiSolution_iff_univ]
    have hcoe : (⇑(affineBeltramiHomeomorph c hc) : ℂ → ℂ) = affineBeltramiMap c :=
      funext (affineBeltramiHomeomorph_apply c hc)
    refine ⟨⟨⟨norm_nonneg c, hc⟩, hcoe ▸ isQuasiconformalHomeomorphOn_affineBeltramiMap hc, ?_⟩,
      by simp, by simp [hc]⟩
    exact Eventually.of_forall fun z ↦ by
      rw [hcoe, planarWirtingerDerivBar_affineBeltramiMap_eq_mul]
  exact h_norm_c.mono hc_le hk.lt_one

/-- For `‖c‖ ≤ k < 1` (`0 ≤ k < 1`), `onePointHomeomorph (affineBeltramiHomeomorph c hc)` is a
`(0, 1, ∞)`-normalized spherical `k`-Beltrami solution for `fun _ ↦ c`. -/
theorem isNormalizedSphericalBeltramiSolution_affineBeltramiHomeomorph {k : ℝ} {c : ℂ}
    (hk : IsBeltramiCoeff k) (hc_le : ‖c‖ ≤ k) :
    IsNormalizedSphericalBeltramiSolution k (fun _ : ℂ ↦ c)
      (onePointHomeomorph (affineBeltramiHomeomorph c (hc_le.trans_lt hk.lt_one))) :=
  isNormalizedPlanarBeltramiSolution_affineBeltramiHomeomorph hk hc_le

/-- Negative witness: `conjCLE.toHomeomorph` is not a planar `k`-Beltrami solution. -/
theorem not_isPlanarBeltramiSolution_conj (k : ℝ) (μ : ℂ → ℂ) :
    ¬ IsPlanarBeltramiSolution k μ conjCLE.toHomeomorph := by
  rw [isPlanarBeltramiSolution_iff_univ]
  rintro ⟨_, hqc, _⟩
  exact not_isQuasiconformalHomeomorph_conj ⟨maximalDilatation k, hqc⟩

/-- Negative witness: `onePointHomeomorph conjCLE.toHomeomorph` is not a spherical `k`-Beltrami
solution. -/
theorem not_isSphericalBeltramiSolution_conj (k : ℝ) (μ : ℂ → ℂ) :
    ¬ IsSphericalBeltramiSolution k μ (onePointHomeomorph conjCLE.toHomeomorph) :=
  not_isPlanarBeltramiSolution_conj k μ

/-- Negative witness: at the critical threshold `k = 1`, no planar homeomorphism satisfies
`IsPlanarBeltramiSolution 1 μ w`. -/
theorem not_isPlanarBeltramiSolution_one (μ : ℂ → ℂ) (w : ℂ ≃ₜ ℂ) :
    ¬ IsPlanarBeltramiSolution 1 μ w :=
  fun h ↦ lt_irrefl 1 h.1.lt_one

/-- Negative witness: `Homeomorph.addRight (1 : ℂ)` fails `(0, 1)`-normalization. -/
theorem not_isNormalizedPlanarBeltramiSolution_shiftByOne (k : ℝ) (μ : ℂ → ℂ) :
    ¬ IsNormalizedPlanarBeltramiSolution k μ (Homeomorph.addRight (1 : ℂ)) := by
  rw [isNormalizedPlanarBeltramiSolution_iff_map_zero_one]
  rintro ⟨_, h0, _⟩
  have h10 : (0 : ℂ) + 1 = 0 := h0
  rw [zero_add] at h10
  exact one_ne_zero h10

/-- Negative witness: `onePointHomeomorph (Homeomorph.addRight (1 : ℂ))` fails `(0, 1, ∞)`-
normalization. -/
theorem not_isNormalizedSphericalBeltramiSolution_shiftByOne (k : ℝ) (μ : ℂ → ℂ) :
    ¬ IsNormalizedSphericalBeltramiSolution k μ
        (onePointHomeomorph (Homeomorph.addRight (1 : ℂ))) :=
  not_isNormalizedPlanarBeltramiSolution_shiftByOne k μ

private noncomputable def finiteDomainHomeomorph (Φ : OnePoint ℂ ≃ₜ OnePoint ℂ) :
    {z : ℂ | Φ z ≠ ∞} ≃ₜ (planarRestriction Φ '' {z : ℂ | Φ z ≠ ∞}) where
  toFun z := ⟨planarRestriction Φ z.val, ⟨z.val, z.property, rfl⟩⟩
  invFun w := by
    refine ⟨planarRestriction Φ.symm w.val, ?_⟩
    obtain ⟨z, hz, hzw⟩ := w.property
    have h1 : Φ.symm w.val = z := by
      apply Φ.injective; rw [Φ.apply_symm_apply, ← hzw, coe_planarRestriction_of_ne_infty hz]
    rwa [planarRestriction_of_eq_coe h1]
  left_inv z := Subtype.ext <| by
    change planarRestriction Φ.symm (planarRestriction Φ z.val) = z.val
    exact planarRestriction_of_eq_coe <| Φ.injective <| by
      rw [Φ.apply_symm_apply, coe_planarRestriction_of_ne_infty z.property]
  right_inv w := Subtype.ext <| by
    change planarRestriction Φ (planarRestriction Φ.symm w.val) = w.val
    obtain ⟨z, hz, hzw⟩ := w.property
    have h1 : Φ.symm w.val = z := by
      apply Φ.injective; rw [Φ.apply_symm_apply, ← hzw, coe_planarRestriction_of_ne_infty hz]
    rw [planarRestriction_of_eq_coe h1, hzw]
  continuous_toFun := by
    refine Continuous.subtype_mk ?_ _
    rw [continuous_iff_continuousAt]
    exact fun z ↦ (continuousAt_planarRestriction Φ z.property).comp
        continuous_subtypeVal.continuousAt
  continuous_invFun := by
    refine Continuous.subtype_mk ?_ _
    rw [continuous_iff_continuousAt]
    intro w
    obtain ⟨z, hz, hzw⟩ := w.property
    have h1 : Φ.symm w.val = z := by
      apply Φ.injective; rw [Φ.apply_symm_apply, ← hzw, coe_planarRestriction_of_ne_infty hz]
    have hw_ne : Φ.symm w.val ≠ ∞ := by rw [h1]; exact OnePoint.coe_ne_infty z
    exact (continuousAt_planarRestriction Φ.symm hw_ne).comp continuous_subtypeVal.continuousAt

private lemma mobiusPlanar_hasDerivAt {a b c d w : ℂ} (hcw : c * w + d ≠ 0) :
    HasDerivAt (fun u : ℂ ↦ (a * u + b) / (c * u + d)) ((a * d - b * c) / (c * w + d) ^ 2) w := by
  have hnum : HasDerivAt (fun u : ℂ ↦ a * u + b) a w := by
    simpa using ((hasDerivAt_id w).const_mul a).add_const b
  have hden : HasDerivAt (fun u : ℂ ↦ c * u + d) c w := by
    simpa using ((hasDerivAt_id w).const_mul c).add_const d
  convert hnum.div hden hcw using 1
  ring

/-- Post-composing any spherical `k`-Beltrami solution `Φ` fixing `∞` with `mobiusHomeomorph hdet`
yields a general spherical `k`-Beltrami solution for `μ`. -/
theorem IsSphericalBeltramiSolution.trans_mobiusHomeomorph_of_map_infty {k : ℝ} {μ : ℂ → ℂ}
    {Φ : OnePoint ℂ ≃ₜ OnePoint ℂ} (hΦ : IsSphericalBeltramiSolution k μ Φ) (hΦ_inf : Φ ∞ = ∞)
    {a b c d : ℂ} (hdet : a * d - b * c ≠ 0) :
    IsSphericalBeltramiSolution k μ (Φ.trans (mobiusHomeomorph hdet)) := by
  let Ψ := Φ.trans (mobiusHomeomorph hdet)
  let g : ℂ → ℂ := fun u ↦ (a * u + b) / (c * u + d)
  let f : ℂ → ℂ := planarRestriction Φ
  let U₀ : Set ℂ := {z : ℂ | Φ z ≠ ∞}
  let U : Set ℂ := {z : ℂ | Ψ z ≠ ∞}
  have hqc := hΦ.2.1
  have hΦ_ne_inf : ∀ z : ℂ, Φ z ≠ ∞ := fun z hz ↦
    OnePoint.coe_ne_infty z (Φ.injective (hz.trans hΦ_inf.symm))
  have hU_sub : U ⊆ U₀ := fun z _ ↦ hΦ_ne_inf z
  have hU₀_open : IsOpen U₀ :=
    (OnePoint.isClosed_infty.isOpen_compl.preimage Φ.continuous).preimage OnePoint.continuous_coe
  have hU_open : IsOpen U :=
    (OnePoint.isClosed_infty.isOpen_compl.preimage Ψ.continuous).preimage OnePoint.continuous_coe
  have hcw_ne : ∀ z ∈ U, c * f z + d ≠ 0 := fun z hzΨ hzero ↦ hzΨ <| by
    change mobiusMap a b c d (Φ z) = ∞
    rw [← coe_planarRestriction_of_ne_infty (hΦ_ne_inf z), mobiusMap_coe,
      ite_eq_left_iff.mpr fun h ↦ (h hzero).elim]
  have h_germ : ∀ z ∈ U, planarRestriction Ψ =ᶠ[𝓝 z] (g ∘ f) := fun z hz ↦ by
    filter_upwards [hU_open.mem_nhds hz] with u hu
    have hcw := hcw_ne u hu
    have hΨu : Ψ u = (((a * f u + b) / (c * f u + d) : ℂ) : OnePoint ℂ) := by
      change mobiusMap a b c d (Φ u) = _
      rw [← coe_planarRestriction_of_ne_infty (hΦ_ne_inf u), mobiusMap_coe,
        ite_eq_right_iff.mpr fun h ↦ (hcw h).elim]
    exact planarRestriction_of_eq_coe hΨu
  have h_chain : ∀ z : ℂ, Ψ z ≠ ∞ → DifferentiableAt ℝ f z →
      DifferentiableAt ℝ (planarRestriction Ψ) z ∧
        planarWirtingerDeriv (planarRestriction Ψ) z =
          ((a * d - b * c) / (c * f z + d) ^ 2) * planarWirtingerDeriv f z ∧
        planarWirtingerDerivBar (planarRestriction Ψ) z =
          ((a * d - b * c) / (c * f z + d) ^ 2) * planarWirtingerDerivBar f z := by
    intro z hzΨ hdf
    have hderiv_g := mobiusPlanar_hasDerivAt (a := a) (b := b) (c := c) (d := d) (hcw_ne z hzΨ)
    have hdg : DifferentiableAt ℂ g (f z) := hderiv_g.differentiableAt
    have hev := h_germ z hzΨ
    refine ⟨((hdg.restrictScalars ℝ).comp z hdf).congr_of_eventuallyEq hev, ?_, ?_⟩
    · rw [hev.planarWirtingerDeriv, planarWirtingerDeriv_comp_of_differentiableAt_left hdg hdf,
        hderiv_g.deriv]
    · rw [hev.planarWirtingerDerivBar,
        planarWirtingerDerivBar_comp_of_differentiableAt_left hdg hdf, hderiv_g.deriv]
  have hdf_U₀ := (ae_restrict_iff' hU₀_open.measurableSet).mp hqc.ae_differentiableAt
  have hJ_U₀ := (ae_restrict_iff' hU₀_open.measurableSet).mp hqc.ae_complexJacobian_pos
  have hle_U₀ := (ae_restrict_iff' hU₀_open.measurableSet).mp hqc.ae_norm_planarWirtingerDerivBar_le
  have hbel_U₀ := (ae_restrict_iff' hU₀_open.measurableSet).mp hΦ.2.2
  have hacl_Ψ : IsACLOn U (planarRestriction Ψ) := by
    let Vg : Set ℂ := {w : ℂ | c * w + d ≠ 0}
    have hVg_open : IsOpen Vg :=
      (isClosed_eq ((continuous_const.mul continuous_id).add continuous_const)
        continuous_const).isOpen_compl
    have hf_cont : ContinuousOn f U :=
      (planarHomeomorphOfFixInfty Φ hΦ_inf).continuous.continuousOn
    have hg_diff : DifferentiableOn ℂ g Vg := fun w hw ↦
      (mobiusPlanar_hasDerivAt (a := a) (b := b) (c := c) (d := d)
        hw).differentiableAt.differentiableWithinAt
    have hg_cd : ContDiffOn ℝ 1 g Vg :=
      (hg_diff.contDiffOn (n := 1) hVg_open).restrict_scalars ℝ
    have hmaps : Set.MapsTo f U Vg := fun z hz ↦ hcw_ne z hz
    exact (isACLOn_comp_left_contDiffOn (hqc.isACLOn.mono hU_sub) hf_cont hmaps hg_cd
      hVg_open).congr fun z hz ↦ ((h_germ z hz).eq_of_nhds).symm
  refine ⟨hΦ.1, ⟨hqc.one_le, ⟨finiteDomainHomeomorph Ψ, fun _ ↦ rfl⟩, hacl_Ψ, ?_, ?_, ?_, ?_⟩, ?_⟩
  · intro z₀ hz₀
    obtain ⟨V, hV_nhds, hV_int⟩ := hqc.locallyIntegrableOn z₀ (hU_sub hz₀)
    have hV' : V ∈ 𝓝 z₀ := by
      rwa [nhdsWithin_eq_nhds.mpr (hU₀_open.mem_nhds (hU_sub hz₀))] at hV_nhds
    let m : ℂ → ℂ := fun w ↦ (a * d - b * c) / (c * w + d) ^ 2
    have hm_cont : ContinuousAt (fun w ↦ ‖m w‖) (f z₀) :=
      continuous_norm.continuousAt.comp <| continuousAt_const.div
        (((continuous_const.mul continuous_id).add continuous_const).pow 2).continuousAt
        (pow_ne_zero 2 (hcw_ne z₀ hz₀))
    have hW₁ : (fun z ↦ ‖m (f z)‖) ⁻¹' Metric.ball ‖m (f z₀)‖ 1 ∈ 𝓝 z₀ :=
      (hm_cont.comp (planarHomeomorphOfFixInfty Φ hΦ_inf).continuous.continuousAt).preimage_mem_nhds
        (Metric.ball_mem_nhds _ one_pos)
    obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp
      (Filter.inter_mem (hU_open.mem_nhds hz₀) (Filter.inter_mem hV' hW₁))
    refine ⟨Metric.ball z₀ r, nhdsWithin_le_nhds (Metric.ball_mem_nhds z₀ hr), ?_⟩
    let M : ℝ := ‖m (f z₀)‖ + 1
    refine Integrable.mono
      ((hV_int.mono_set (fun z hz ↦ (hball hz).2.1)).const_mul (M ^ 2))
      (((measurable_fderiv ℝ (planarRestriction Ψ)).norm.pow_const 2).aestronglyMeasurable.restrict)
      ?_
    rw [ae_restrict_iff' Metric.isOpen_ball.measurableSet]
    filter_upwards [hdf_U₀] with z hdf hzW
    obtain ⟨hzU, _, hzM⟩ := hball hzW
    have hm_le : ‖m (f z)‖ ≤ M := by
      have hdist : dist ‖m (f z)‖ ‖m (f z₀)‖ < 1 := hzM
      rw [Real.dist_eq] at hdist
      linarith [abs_lt.mp hdist]
    have hderiv_g := mobiusPlanar_hasDerivAt (a := a) (b := b) (c := c) (d := d) (hcw_ne z hzU)
    have hfderiv_g_norm : ‖fderiv ℝ g (f z)‖ ≤ ‖m (f z)‖ :=
      ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v ↦ by
        rw [fderiv_apply_eq_planarWirtingerDeriv_add_planarWirtingerDerivBar,
          planarWirtingerDeriv_of_hasDerivAt hderiv_g,
          planarWirtingerDerivBar_of_hasDerivAt hderiv_g, zero_mul, add_zero, norm_mul]
    have hnorm_le : ‖fderiv ℝ (planarRestriction Ψ) z‖ ≤ M * ‖fderiv ℝ f z‖ := by
      rw [(h_germ z hzU).fderiv_eq,
        fderiv_comp z (hderiv_g.differentiableAt.restrictScalars ℝ) (hdf (hU_sub hzU))]
      exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
        (mul_le_mul_of_nonneg_right (hfderiv_g_norm.trans hm_le) (norm_nonneg _))
    rw [Real.norm_of_nonneg (sq_nonneg _),
      Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _)), ← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) hnorm_le 2
  · rw [ae_restrict_iff' hU_open.measurableSet]
    filter_upwards [hdf_U₀] with z hz hzΨ using (h_chain z hzΨ (hz (hU_sub hzΨ))).1
  · rw [ae_restrict_iff' hU_open.measurableSet]
    filter_upwards [hdf_U₀, hJ_U₀] with z hdf hJ hzΨ
    obtain ⟨_, hdz, hdzb⟩ := h_chain z hzΨ (hdf (hU_sub hzΨ))
    have hm_ne : (a * d - b * c) / (c * f z + d) ^ 2 ≠ 0 :=
      div_ne_zero hdet (pow_ne_zero 2 (hcw_ne z hzΨ))
    rw [complexJacobian_apply, hdz, hdzb, norm_mul, norm_mul, mul_pow, mul_pow, ← mul_sub]
    exact mul_pos (sq_pos_of_pos (norm_pos_iff.mpr hm_ne)) (hJ (hU_sub hzΨ))
  · rw [ae_restrict_iff' hU_open.measurableSet]
    filter_upwards [hdf_U₀, hle_U₀] with z hdf hle hzΨ
    obtain ⟨_, hdz, hdzb⟩ := h_chain z hzΨ (hdf (hU_sub hzΨ))
    rw [hdz, hdzb, norm_mul, norm_mul]
    exact (mul_le_mul_of_nonneg_left (hle (hU_sub hzΨ)) (norm_nonneg _)).trans_eq (by ring)
  · rw [ae_restrict_iff' hU_open.measurableSet]
    filter_upwards [hdf_U₀, hbel_U₀] with z hdf hbel hzΨ
    obtain ⟨_, hdz, hdzb⟩ := h_chain z hzΨ (hdf (hU_sub hzΨ))
    rw [hdzb, hdz, hbel (hU_sub hzΨ)]
    ring

end SphericalAndPlanarBeltramiSolutions

end Complex
