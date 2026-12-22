module

public import PaperLib.MeasureTheory.Group.AutomorphismModulus
public import PaperLib.Topology.Algebra.SemidirectProduct
public import Mathlib.MeasureTheory.Measure.Haar.Extension
public import TauCeti.MeasureTheory.Group.ModularCharacter
public import TauCeti.MeasureTheory.Group.TypeTags

import Mathlib.Topology.Algebra.Group.Units

/-!
# Automorphism Scaling, Haar Measure, and Modular Character on Topological Semidirect Products

Invariant measure theory and modular characters on topological semidirect products `N ⋊[φ] G`
(`SemidirectProduct N G φ`), developed both unconditionally on locally compact groups without
countability assumptions and in weighted product form under `SecondCountableTopologyEither`.

## Main declarations

- `ContinuousMulEquiv.conj`, `MeasureTheory.mulEquivHaarChar_conj_eq_modularCharacter`,
  `MeasureTheory.modularCharacter_map_continuousMulEquiv`: inner conjugation `G ≃ₜ* G`, equality of
  its Haar scaling factor with `Measure.modularCharacter`, and isomorphism invariance of `Δ`.
- `MeasureTheory.compactSpace_iff_haar_univ_lt_top`,
  `MeasureTheory.compactSpace_iff_haar_univ_ne_top`,
  `MeasureTheory.compactSpace_iff_isFiniteMeasure_haar`,
  `MonoidHom.apply_eq_one_of_compactSpace_nnreal`,
  `ContinuousMonoidHom.apply_eq_one_of_compactSpace_nnrealUnits`,
  `MeasureTheory.modularCharacter_eq_one_of_compactSpace`,
  `MeasureTheory.modularCharacter_eq_one_of_commGroup`,
  `MeasureTheory.isMulRightInvariant_iff_modularCharacter_eq_one`: compactness via finite Haar mass
  and unimodularity characterizations.
- `SemidirectProduct.continuousAction_of_discreteTopology_left`,
  `SemidirectProduct.continuousAction_iff_of_discreteTopology`,
  `SemidirectProduct.continuousMulEquivOfContinuousAction`,
  `SemidirectProduct.continuous_mulEquivHaarChar_continuousMulEquivOfContinuousAction`,
  `SemidirectProduct.haarCharContinuousMonoidHom`,
  `SemidirectProduct.mulEquivHaarChar_eq_one_of_compactSpace_right`: continuous twisting
  automorphisms `N ≃ₜ* N` and continuity of the Haar modulus homomorphism `G →ₜ* ℝ≥0ˣ`.
- `SemidirectProduct.prodMeasurableSpace`, `SemidirectProduct.prodMeasurableSpace_eq_borel`,
  `SemidirectProduct.prodHaarMeasure`, `SemidirectProduct.sigmaFinite_prodHaarMeasure`,
  `SemidirectProduct.lintegral_prodHaarMeasure`, `SemidirectProduct.integral_prodHaarMeasure`,
  `SemidirectProduct.isHaarMeasure_prodHaarMeasure`: weighted product Haar measure.
- `SemidirectProduct.isSES`, `SemidirectProduct.haarMeasure`,
  `SemidirectProduct.isHaarMeasure_haarMeasure`, `SemidirectProduct.regular_haarMeasure`,
  `SemidirectProduct.integral_haarMeasure_eq_iterated_action`,
  `SemidirectProduct.integral_haarMeasure_hasCompactSupport`,
  `SemidirectProduct.haarMeasure_eq_prodHaarMeasure`: regular Borel Haar measure without
  countability or σ-finiteness hypotheses, Bochner integral formula, and product compatibility.
- `SemidirectProduct.modularCharacter_eq`, `SemidirectProduct.modularCharacter_inl`,
  `SemidirectProduct.modularCharacter_inr`, `SemidirectProduct.modularCharacter_eq_one_iff`,
  `SemidirectProduct.modularCharacter_eq_one_of_compactSpace_right`,
  `SemidirectProduct.isMulRightInvariant_of_compactSpace_right`: unconditional modular character
  formula `Δ(n, g) = Δ_N(n) * δ(φ(g)) * Δ_G(g)` and unimodularity corollaries.
- `SemidirectProduct.realReflectionAction`, `SemidirectProduct.RealReflectionGroup`,
  `SemidirectProduct.dyadicAffineAction`, `SemidirectProduct.DyadicAffineGroup`: non-abelian
  unimodular (`ℝ ⋊ (ℤ/2ℤ)`) and non-unimodular (`ℝ ⋊_2 ℤ`, `Δ(x, k) = 2^k`) witnesses.

## Formalization notes

None.

## References

* Fatemeh Esmaeelzadeh, *The square integrable representations on generalized Weyl-Heisenberg
  groups*, arXiv:2102.08719 (2021) (source licensed under CC0 1.0).
-/

public section

open Filter Function MeasureTheory MeasureTheory.Measure Set Topology
open scoped CompactlySupported ENNReal NNReal Pointwise

/-! ### 1. Inner Conjugation, Isomorphism Invariance of `modularCharacter`, and Compactness -/

namespace ContinuousMulEquiv

section Conj

variable {G : Type*} [Group G] [TopologicalSpace G] [ContinuousMul G]

/-- Inner conjugation `x ↦ g * x * g⁻¹` as a bundled continuous group automorphism `G ≃ₜ* G`. -/
def conj (g : G) : G ≃ₜ* G where
  toMulEquiv := MulAut.conj g
  continuous_toFun := (continuous_const.mul continuous_id).mul continuous_const
  continuous_invFun := (continuous_const.mul continuous_id).mul continuous_const

/-- Definitional unfolding of `ContinuousMulEquiv.conj` to `MulAut.conj`. -/
theorem conj_def (g : G) : (conj g).toMulEquiv = MulAut.conj g := by rfl

@[simp, grind =] theorem conj_apply (g x : G) : conj g x = g * x * g⁻¹ := by rfl

@[simp, grind =] theorem conj_symm (g : G) : (conj g).symm = conj g⁻¹ := by
  ext x; change g⁻¹ * x * g = g⁻¹ * x * (g⁻¹)⁻¹; rw [inv_inv]

@[grind =] theorem conj_symm_apply (g x : G) : (conj g).symm x = g⁻¹ * x * g := by simp

@[simp, grind =] theorem conj_one : conj (1 : G) = ContinuousMulEquiv.refl G := by ext x; simp

@[simp, grind =] theorem conj_mul (g h : G) : conj (g * h) = (conj h).trans (conj g) := by
  ext x; simp [mul_assoc]

end Conj

end ContinuousMulEquiv

namespace MonoidHom

/-- Every continuous group homomorphism from a compact group into `ℝ≥0` is identically `1`. -/
theorem apply_eq_one_of_compactSpace_nnreal {G : Type*} [Group G] [TopologicalSpace G]
    [CompactSpace G] (ψ : G →* ℝ≥0) (hψ : Continuous ψ) (g : G) : ψ g = 1 := by
  obtain ⟨M, hM⟩ := (isCompact_range hψ).bddAbove
  have hle : ∀ x : G, ψ x ≤ 1 := fun x ↦ by
    by_contra hgt; push Not at hgt
    obtain ⟨n, hn⟩ := exists_nat_pow_near (le_max_left 1 (M : ℝ)) (by exact_mod_cast hgt)
    have h1 : (ψ (x ^ (n + 1)) : ℝ) ≤ (M : ℝ) := by
      exact_mod_cast hM (Set.mem_range_self (x ^ (n + 1)))
    rw [map_pow, NNReal.coe_pow] at h1
    exact hn.2.not_ge (h1.trans (le_max_right 1 (M : ℝ)))
  have hmul : ψ g * ψ g⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel, map_one]
  have hle_mul := mul_le_mul_of_nonneg_left (hle g⁻¹) (by positivity : 0 ≤ ψ g)
  rw [hmul, mul_one] at hle_mul
  exact le_antisymm (hle g) hle_mul

end MonoidHom

namespace ContinuousMonoidHom

/-- Every continuous group homomorphism from a compact group into `ℝ≥0ˣ` is identically `1`. -/
theorem apply_eq_one_of_compactSpace_nnrealUnits {G : Type*} [Group G] [TopologicalSpace G]
    [CompactSpace G] (ψ : G →ₜ* ℝ≥0ˣ) (g : G) : ψ g = 1 :=
  Units.ext <| ((Units.coeHom ℝ≥0).comp ψ.toMonoidHom).apply_eq_one_of_compactSpace_nnreal
    (Units.continuous_val.comp ψ.continuous) g

end ContinuousMonoidHom

namespace MeasureTheory

section AutomorphismModular

/-- The Haar scaling factor `mulEquivHaarChar` of inner conjugation `ContinuousMulEquiv.conj g`
coincides with the modular character `Measure.modularCharacter g`. -/
theorem mulEquivHaarChar_conj_eq_modularCharacter {G : Type*} [Group G] [TopologicalSpace G]
    [MeasurableSpace G] [BorelSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G] (g : G) :
    mulEquivHaarChar (ContinuousMulEquiv.conj g) = Measure.modularCharacter g := by
  let μ : Measure G := Measure.haar
  have hcomp : (⇑(ContinuousMulEquiv.conj g) : G → G) = (· * g⁻¹) ∘ (g * ·) := by
    ext x; simp [mul_assoc]
  have hmap : μ.map (ContinuousMulEquiv.conj g) = (Measure.modularCharacter g)⁻¹ • μ := by
    rw [hcomp, ← Measure.map_map (measurable_mul_const g⁻¹) (measurable_const_mul g),
      map_mul_left_eq_self μ g, Measure.map_right_mul_eq_modularCharacter_smul_of_regular μ g⁻¹,
      map_inv]
  have hsmul : (mulEquivHaarChar (ContinuousMulEquiv.conj g) * (Measure.modularCharacter g)⁻¹) • μ =
      μ := by rw [mul_smul, ← hmap, mulEquivHaarChar_smul_map μ (ContinuousMulEquiv.conj g)]
  let K₀ : TopologicalSpace.PositiveCompacts G := Classical.arbitrary _
  have hK₀_pos : μ (K₀ : Set G) ≠ 0 :=
    (measure_pos_of_nonempty_interior μ K₀.interior_nonempty).ne'
  have heval := congrArg (fun ν : Measure G ↦ ν (K₀ : Set G)) hsmul
  simp only [smul_apply, ENNReal.smul_def, smul_eq_mul] at heval
  have hone := (ENNReal.mul_left_inj hK₀_pos K₀.isCompact.measure_lt_top.ne).mp
    (heval.trans (one_mul _).symm)
  exact (mul_inv_eq_one₀ (Measure.modularCharacterFun_pos g).ne').mp (ENNReal.coe_injective hone)

/-- Every topological group isomorphism `ψ : G ≃ₜ* H` between locally compact topological groups
preserves the modular character: `Δ_H(ψ(g)) = Δ_G(g)`. -/
theorem modularCharacter_map_continuousMulEquiv {G H : Type*}
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]
    [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [LocallyCompactSpace H]
    (ψ : G ≃ₜ* H) (g : G) :
    Measure.modularCharacter (ψ g) = Measure.modularCharacter g := by
  borelize G H
  let μ : Measure G := Measure.haar
  let ν : Measure H := μ.map ψ
  have : ν.IsHaarMeasure := ψ.isHaarMeasure_map μ
  obtain ⟨f, hfc, hfn, hf1⟩ := exists_continuous_nonneg_pos (1 : H)
  have hf_int_pos : 0 < ∫ y, f y ∂ν :=
    f.continuous.integral_pos_of_hasCompactSupport_nonneg_ne_zero hfc hfn hf1
  have hf_comp_cont : Continuous (fun x : G ↦ f (ψ x)) := f.continuous.comp ψ.continuous
  have hf_comp_supp : HasCompactSupport (fun x : G ↦ f (ψ x)) :=
    hfc.comp_homeomorph ψ.toHomeomorph
  have hf_comp_int : ∫ x, f (ψ x) ∂μ = ∫ y, f y ∂ν :=
    (integral_map ψ.continuous.aemeasurable f.continuous.aestronglyMeasurable).symm
  have hm := integral_map (μ := μ) (φ := ⇑ψ) ψ.continuous.aemeasurable
    (f := fun y : H ↦ f (y * ψ g))
    (f.continuous.comp (continuous_id.mul continuous_const)).aestronglyMeasurable
  have hmap : ∫ y, f (y * ψ g) ∂ν = ∫ x, f (ψ (x * g)) ∂μ :=
    hm.trans (integral_congr_ae (Eventually.of_forall fun x ↦ by dsimp; rw [← map_mul ψ]))
  have hright : ∫ y, f (y * ψ g) ∂ν = (Measure.modularCharacter g : ℝ) * ∫ y, f y ∂ν := by
    rw [hmap, TauCeti.integral_mul_right_eq_modularCharacter_smul hf_comp_cont hf_comp_supp g,
      smul_eq_mul, hf_comp_int]
  exact NNReal.coe_injective <| by
    rw [TauCeti.modularCharacter_eq_integral_div f.continuous hfc hf_int_pos.ne' (ψ g), hright,
      mul_div_cancel_right₀ _ hf_int_pos.ne']

/-- Every compact topological group is unimodular (`Measure.modularCharacter g = 1`). -/
theorem modularCharacter_eq_one_of_compactSpace {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] (g : G) : Measure.modularCharacter g = 1 :=
  Measure.modularCharacter.apply_eq_one_of_compactSpace_nnreal TauCeti.continuous_modularCharacter g

/-- A regular left Haar measure `μ` on a locally compact topological group `G` is right-invariant
if and only if `Measure.modularCharacter` is identically `1`. -/
theorem isMulRightInvariant_iff_modularCharacter_eq_one {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G]
    (μ : Measure G) [μ.IsHaarMeasure] [μ.Regular] :
    μ.IsMulRightInvariant ↔ ∀ g : G, Measure.modularCharacter g = 1 := by
  refine ⟨fun _ g ↦ ?_, fun h ↦ ⟨fun g ↦ ?_⟩⟩
  · obtain ⟨f, hfc, hfn, hf1⟩ := exists_continuous_nonneg_pos (1 : G)
    have hpos : ∫ x, f x ∂μ ≠ 0 :=
      (f.continuous.integral_pos_of_hasCompactSupport_nonneg_ne_zero hfc hfn hf1).ne'
    exact NNReal.coe_injective <| by
      rw [TauCeti.modularCharacter_eq_integral_div f.continuous hfc hpos g,
        integral_mul_right_eq_self (⇑f) g, div_self hpos, NNReal.coe_one]
  · rw [Measure.map_right_mul_eq_modularCharacter_smul_of_regular μ g, h g, one_smul]

/-- Every locally compact commutative topological group is unimodular. -/
theorem modularCharacter_eq_one_of_commGroup {G : Type*} [CommGroup G] [TopologicalSpace G]
    [IsTopologicalGroup G] [LocallyCompactSpace G] (g : G) : Measure.modularCharacter g = 1 := by
  borelize G
  exact (isMulRightInvariant_iff_modularCharacter_eq_one (Measure.haar : Measure G)).mp
    inferInstance g

end AutomorphismModular

section CompactnessIffFiniteHaar

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [WeaklyLocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G]

/-- A weakly locally compact topological group `G` is compact if and only if any left Haar measure
`μ` on `G` assigns finite mass to `Set.univ`. -/
@[to_additive /-- A weakly locally compact topological additive group `G` is compact if and only if
any left additive Haar measure `μ` on `G` assigns finite mass to `Set.univ`. -/]
theorem compactSpace_iff_haar_univ_lt_top (μ : Measure G) [μ.IsHaarMeasure] :
    CompactSpace G ↔ μ Set.univ < ⊤ := by
  refine ⟨fun _ ↦ isCompact_univ.measure_lt_top, fun hlt ↦ by_contra fun hnc ↦ ?_⟩
  rw [not_compactSpace_iff] at hnc; exact hlt.ne (measure_univ_of_isMulLeftInvariant μ)

/-- Variant of `compactSpace_iff_haar_univ_lt_top` with `μ Set.univ ≠ ⊤`. -/
@[to_additive /-- Variant of `compactSpace_iff_addHaar_univ_lt_top` with `μ Set.univ ≠ ⊤`. -/]
theorem compactSpace_iff_haar_univ_ne_top (μ : Measure G) [μ.IsHaarMeasure] :
    CompactSpace G ↔ μ Set.univ ≠ ⊤ :=
  (compactSpace_iff_haar_univ_lt_top μ).trans lt_top_iff_ne_top

/-- A weakly locally compact topological group `G` is compact if and only if any left Haar measure
`μ` on `G` is a finite measure (`IsFiniteMeasure μ`). -/
@[to_additive /-- A weakly locally compact topological additive group `G` is compact if and only if
any left additive Haar measure `μ` on `G` is a finite measure (`IsFiniteMeasure μ`). -/]
theorem compactSpace_iff_isFiniteMeasure_haar (μ : Measure G) [μ.IsHaarMeasure] :
    CompactSpace G ↔ IsFiniteMeasure μ :=
  (compactSpace_iff_haar_univ_lt_top μ).trans ⟨fun h ↦ ⟨h⟩, fun h ↦ h.measure_univ_lt_top⟩

end CompactnessIffFiniteHaar

end MeasureTheory

/-! ### 2. Continuous Twisting Automorphisms and Continuity of the Haar Modulus Homomorphism -/

namespace SemidirectProduct

section ContinuousActionAutomorphism

variable {N G : Type*} [Group N] [Group G] [TopologicalSpace N] [TopologicalSpace G]

/-- When `G` carries the discrete topology, `φ : G →* MulAut N` has jointly continuous action on
`G × N` as soon as each fiber automorphism `φ g : N → N` is continuous. -/
theorem continuousAction_of_discreteTopology_left [DiscreteTopology G] {φ : G →* MulAut N}
    (h : ∀ g : G, Continuous (φ g)) : ContinuousAction φ where
  continuous_apply := continuous_iff_continuousAt.mpr fun ⟨g, n⟩ ↦ by
    refine ((h g).comp continuous_snd).continuousAt.congr ?_
    filter_upwards [((isOpen_discrete ({g} : Set G)).prod isOpen_univ).mem_nhds ⟨rfl, trivial⟩]
      with p hp
    rcases hp with ⟨rfl, -⟩; rfl

/-- On a discrete acting group `G`, `ContinuousAction φ` is equivalent to fiberwise continuity of
each `φ g`. -/
theorem continuousAction_iff_of_discreteTopology [DiscreteTopology G] (φ : G →* MulAut N) :
    ContinuousAction φ ↔ ∀ g : G, Continuous (φ g) :=
  ⟨fun _ g ↦ ContinuousAction.continuous_mulAut g, continuousAction_of_discreteTopology_left⟩

/-- Under `ContinuousAction φ`, each twisting automorphism `φ g` upgrades to a continuous
multiplicative equivalence `N ≃ₜ* N`. -/
def continuousMulEquivOfContinuousAction (φ : G →* MulAut N) [ContinuousAction φ] (g : G) :
    N ≃ₜ* N where
  toMulEquiv := φ g
  continuous_toFun := ContinuousAction.continuous_mulAut g
  continuous_invFun := by
    have hinv : (φ g).toEquiv.symm = ⇑(φ g⁻¹) := by ext n; simp
    rw [Equiv.invFun_as_coe, hinv]; exact ContinuousAction.continuous_mulAut g⁻¹

/-- Definitional unfolding of `continuousMulEquivOfContinuousAction` to `MulEquiv`. -/
theorem continuousMulEquivOfContinuousAction_def (φ : G →* MulAut N) [ContinuousAction φ] (g : G) :
    (continuousMulEquivOfContinuousAction φ g).toMulEquiv = φ g := by rfl

/-- Underlying homeomorphism of `continuousMulEquivOfContinuousAction`. -/
theorem continuousMulEquivOfContinuousAction_toHomeomorph (φ : G →* MulAut N) [ContinuousAction φ]
    (g : G) :
    (continuousMulEquivOfContinuousAction φ g).toHomeomorph = homeomorphOfContinuousAction φ g := by
  ext n; exact (homeomorphOfContinuousAction_apply φ g n).symm

@[simp, grind =] theorem continuousMulEquivOfContinuousAction_apply (φ : G →* MulAut N)
    [ContinuousAction φ] (g : G) (n : N) : continuousMulEquivOfContinuousAction φ g n = φ g n := by
  rfl

@[simp, grind =] theorem continuousMulEquivOfContinuousAction_symm (φ : G →* MulAut N)
    [ContinuousAction φ] (g : G) :
    (continuousMulEquivOfContinuousAction φ g).symm =
      continuousMulEquivOfContinuousAction φ g⁻¹ := by
  ext n; change (φ g)⁻¹ n = φ g⁻¹ n; rw [map_inv]

@[grind =] theorem continuousMulEquivOfContinuousAction_symm_apply (φ : G →* MulAut N)
    [ContinuousAction φ] (g : G) (n : N) :
    (continuousMulEquivOfContinuousAction φ g).symm n = φ g⁻¹ n := by simp

@[simp, grind =] theorem continuousMulEquivOfContinuousAction_one (φ : G →* MulAut N)
    [ContinuousAction φ] :
    continuousMulEquivOfContinuousAction φ 1 = ContinuousMulEquiv.refl N := by ext n; simp

@[grind =] theorem continuousMulEquivOfContinuousAction_mul (φ : G →* MulAut N)
    [ContinuousAction φ] (g₁ g₂ : G) :
    continuousMulEquivOfContinuousAction φ (g₁ * g₂) =
      (continuousMulEquivOfContinuousAction φ g₂).trans
        (continuousMulEquivOfContinuousAction φ g₁) := by ext n; simp [map_mul, MulAut.mul_apply]

end ContinuousActionAutomorphism

section HaarCharAction

variable {N G : Type*} [Group N] [TopologicalSpace N] [IsTopologicalGroup N]
  [LocallyCompactSpace N] [MeasurableSpace N] [BorelSpace N] [Group G] [TopologicalSpace G]

/-- Strict positivity of `mulEquivHaarChar (continuousMulEquivOfContinuousAction φ g)`. -/
theorem mulEquivHaarChar_continuousMulEquivOfContinuousAction_pos
    (φ : G →* MulAut N) [ContinuousAction φ] (g : G) :
    0 < mulEquivHaarChar (continuousMulEquivOfContinuousAction φ g) := mulEquivHaarChar_pos _

/-- The identity group element acts with unit Haar scaling factor on `N`. -/
@[grind =] theorem mulEquivHaarChar_continuousMulEquivOfContinuousAction_one
    (φ : G →* MulAut N) [ContinuousAction φ] :
    mulEquivHaarChar (continuousMulEquivOfContinuousAction φ 1) = 1 := by simp

@[simp, grind =] theorem mulEquivHaarChar_continuousMulEquivOfContinuousAction_mul
    (φ : G →* MulAut N) [ContinuousAction φ] (g₁ g₂ : G) :
    mulEquivHaarChar (continuousMulEquivOfContinuousAction φ (g₁ * g₂)) =
      mulEquivHaarChar (continuousMulEquivOfContinuousAction φ g₁) *
        mulEquivHaarChar (continuousMulEquivOfContinuousAction φ g₂) := by
  rw [continuousMulEquivOfContinuousAction_mul, mulEquivHaarChar_trans, mul_comm]

@[simp, grind =] theorem mulEquivHaarChar_continuousMulEquivOfContinuousAction_inv
    (φ : G →* MulAut N) [ContinuousAction φ] (g : G) :
    mulEquivHaarChar (continuousMulEquivOfContinuousAction φ g⁻¹) =
      (mulEquivHaarChar (continuousMulEquivOfContinuousAction φ g))⁻¹ := by
  rw [← continuousMulEquivOfContinuousAction_symm, mulEquivHaarChar_symm]

/-- Continuity of `g ↦ mulEquivHaarChar (continuousMulEquivOfContinuousAction φ g)` for any
topological group `G` acting continuously by automorphisms on a locally compact topological group
`N` (no local compactness assumption on `G` is required). -/
@[continuity, fun_prop]
theorem continuous_mulEquivHaarChar_continuousMulEquivOfContinuousAction [IsTopologicalGroup G]
    (φ : G →* MulAut N) [ContinuousAction φ] :
    Continuous fun g : G ↦ mulEquivHaarChar (continuousMulEquivOfContinuousAction φ g) := by
  set δ : G → ℝ≥0 := fun g ↦ mulEquivHaarChar (continuousMulEquivOfContinuousAction φ g)
  suffices h1 : ContinuousAt (fun g : G ↦ (δ g : ℝ)) 1 by
    refine continuous_induced_rng.mpr (continuous_iff_continuousAt.mpr fun g₀ ↦ ?_)
    have hstep : ContinuousAt (fun g : G ↦ (δ g₀ : ℝ) * (δ (g₀⁻¹ * g) : ℝ)) g₀ :=
      continuousAt_const.mul
        (ContinuousAt.comp (g := fun h : G ↦ (δ h : ℝ)) (by simpa [inv_mul_cancel] using h1)
          (continuous_const.mul continuous_id).continuousAt)
    refine hstep.congr (Eventually.of_forall fun g ↦ ?_)
    dsimp [δ]; rw [← NNReal.coe_mul, ← mulEquivHaarChar_continuousMulEquivOfContinuousAction_mul,
      mul_inv_cancel_left]; rfl
  let μ₀ : Measure N := Measure.haar
  obtain ⟨f, hfc, hfn, hf1⟩ := exists_continuous_nonneg_pos (1 : N)
  have hI_pos : 0 < ∫ n, f n ∂μ₀ :=
    f.continuous.integral_pos_of_hasCompactSupport_nonneg_ne_zero hfc hfn hf1
  suffices hreal : ContinuousAt (fun g : G ↦ ∫ n, f (φ g⁻¹ n) ∂μ₀) 1 by
    refine (hreal.div_const (∫ n, f n ∂μ₀)).congr (Eventually.of_forall fun g ↦ ?_)
    have hs : ∫ n, f (φ g⁻¹ n) ∂μ₀ = (δ g : ℝ) * ∫ n, f n ∂μ₀ := by
      simpa [continuousMulEquivOfContinuousAction_apply, smul_eq_mul] using
        integral_comp_mulEquiv μ₀ (continuousMulEquivOfContinuousAction φ g⁻¹) (⇑f)
    dsimp; rw [hs, mul_div_cancel_right₀ _ hI_pos.ne']
  obtain ⟨W₀, hW₀_comp, hW₀_nhds⟩ := exists_compact_mem_nhds (1 : N)
  have hΨ_cont : Continuous (fun p : G × N ↦ φ p.1 p.2 * p.2⁻¹) :=
    (continuous_fst.semidirectAction continuous_snd).mul continuous_snd.inv
  have hsub1 : ({1} : Set G) ×ˢ tsupport f ⊆ (fun p : G × N ↦ φ p.1 p.2 * p.2⁻¹) ⁻¹' interior W₀ :=
    fun ⟨g, _⟩ ⟨hg, _⟩ ↦ by
      rw [mem_singleton_iff] at hg; subst hg; simp [mem_interior_iff_mem_nhds.mpr hW₀_nhds]
  obtain ⟨V₀, W₀', hV₀_open, _, h1V₀, hSW₀', hV₀_sub⟩ :=
    generalized_tube_lemma isCompact_singleton hfc (isOpen_interior.preimage hΨ_cont) hsub1
  refine (continuousOn_integral_of_compact_support (f := fun g n ↦ f (φ g⁻¹ n))
    (hW₀_comp.mul hfc)
    (f.continuous.comp (continuous_fst.inv.semidirectAction continuous_snd)).continuousOn
    fun g n hg hnL ↦ by_contra fun hfnz ↦ ?_).continuousAt (hV₀_open.mem_nhds (h1V₀ rfl))
  have hmemS : φ g⁻¹ n ∈ tsupport f := subset_tsupport f hfnz
  refine hnL ⟨_, interior_subset (@hV₀_sub (g, φ g⁻¹ n) ⟨hg, hSW₀' hmemS⟩), φ g⁻¹ n, hmemS, ?_⟩
  dsimp only
  rw [mul_assoc, inv_mul_cancel, mul_one, ← MulAut.mul_apply, ← map_mul, mul_inv_cancel,
    map_one, MulAut.one_apply]

/-- Bundled continuous group homomorphism `G →ₜ* ℝ≥0ˣ` sending `g` to the positive Haar scaling
unit of `continuousMulEquivOfContinuousAction φ g`. -/
noncomputable def haarCharContinuousMonoidHom [IsTopologicalGroup G]
    (φ : G →* MulAut N) [ContinuousAction φ] : G →ₜ* ℝ≥0ˣ where
  toFun g := Units.mk0 (mulEquivHaarChar (continuousMulEquivOfContinuousAction φ g))
    (mulEquivHaarChar_continuousMulEquivOfContinuousAction_pos φ g).ne'
  map_one' := by ext; simp
  map_mul' _ _ := by ext; simp
  continuous_toFun := Units.continuous_iff.mpr
    ⟨continuous_mulEquivHaarChar_continuousMulEquivOfContinuousAction φ, by
      have hinv : (fun x : G ↦ ((Units.mk0
          (mulEquivHaarChar (continuousMulEquivOfContinuousAction φ x))
          (mulEquivHaarChar_continuousMulEquivOfContinuousAction_pos φ x).ne')⁻¹ : ℝ≥0ˣ).val) =
          fun x : G ↦ mulEquivHaarChar (continuousMulEquivOfContinuousAction φ x⁻¹) := by
        ext x; simp
      rw [hinv]
      exact (continuous_mulEquivHaarChar_continuousMulEquivOfContinuousAction φ).comp
        continuous_inv⟩

/-- Definitional unfolding of the value of `haarCharContinuousMonoidHom φ g`. -/
theorem haarCharContinuousMonoidHom_def [IsTopologicalGroup G]
    (φ : G →* MulAut N) [ContinuousAction φ] (g : G) :
    (haarCharContinuousMonoidHom φ g : ℝ≥0) =
      mulEquivHaarChar (continuousMulEquivOfContinuousAction φ g) := by rfl

@[simp, grind =] theorem val_haarCharContinuousMonoidHom_apply [IsTopologicalGroup G]
    (φ : G →* MulAut N) [ContinuousAction φ] (g : G) :
    (haarCharContinuousMonoidHom φ g : ℝ≥0) =
      mulEquivHaarChar (continuousMulEquivOfContinuousAction φ g) := by rfl

/-- Inversion of `haarCharContinuousMonoidHom φ g` evaluates at `g⁻¹`. -/
@[grind =] theorem inv_haarCharContinuousMonoidHom_apply [IsTopologicalGroup G]
    (φ : G →* MulAut N) [ContinuousAction φ] (g : G) :
    (haarCharContinuousMonoidHom φ g)⁻¹ = haarCharContinuousMonoidHom φ g⁻¹ := by rw [← map_inv]

/-- When the acting topological group `G` is compact, every twisting automorphism `φ g` preserves
Haar measure on `N` (`mulEquivHaarChar (continuousMulEquivOfContinuousAction φ g) = 1`). -/
theorem mulEquivHaarChar_eq_one_of_compactSpace_right
    [IsTopologicalGroup G] [CompactSpace G] (φ : G →* MulAut N) [ContinuousAction φ] (g : G) :
    mulEquivHaarChar (continuousMulEquivOfContinuousAction φ g) = 1 := by
  simpa using congrArg Units.val
    ((haarCharContinuousMonoidHom φ).apply_eq_one_of_compactSpace_nnrealUnits g)

private noncomputable abbrev invHaarChar (φ : G →* MulAut N) [ContinuousAction φ] (g : G) : ℝ≥0 :=
  (mulEquivHaarChar (continuousMulEquivOfContinuousAction φ g))⁻¹

private theorem continuous_inv_haarChar [IsTopologicalGroup G]
    (φ : G →* MulAut N) [ContinuousAction φ] : Continuous (invHaarChar φ) := by
  have heq : invHaarChar φ =
      fun g : G ↦ mulEquivHaarChar (continuousMulEquivOfContinuousAction φ g⁻¹) := by
    funext g; exact (mulEquivHaarChar_continuousMulEquivOfContinuousAction_inv φ g).symm
  rw [heq]
  exact (continuous_mulEquivHaarChar_continuousMulEquivOfContinuousAction φ).comp continuous_inv

end HaarCharAction

/-! ### 3. Product Measurable Structure and Semidirect Product Haar Measure -/

section ProdMeasurable

/-- Product measurable structure `Σ_N ⊗ Σ_G` pulled back along `toProd : N ⋊[φ] G → N × G`. -/
@[instance_reducible]
def prodMeasurableSpace {N G : Type*} [Group N] [Group G]
    [MeasurableSpace N] [MeasurableSpace G] {φ : G →* MulAut N} :
    MeasurableSpace (N ⋊[φ] G) := MeasurableSpace.comap toProd inferInstance

/-- Definitional unfolding of `prodMeasurableSpace`. -/
theorem prodMeasurableSpace_def {N G : Type*} [Group N] [Group G]
    [MeasurableSpace N] [MeasurableSpace G] {φ : G →* MulAut N} :
    prodMeasurableSpace (φ := φ) = MeasurableSpace.comap toProd inferInstance := by rfl

/-- When at least one of `N` or `G` is second-countable and both carry their Borel σ-algebras,
`prodMeasurableSpace` coincides with `borel (N ⋊[φ] G)`. -/
theorem prodMeasurableSpace_eq_borel {N G : Type*} [Group N] [Group G]
    [TopologicalSpace N] [TopologicalSpace G] [MeasurableSpace N] [BorelSpace N]
    [MeasurableSpace G] [BorelSpace G] [SecondCountableTopologyEither N G] (φ : G →* MulAut N) :
    prodMeasurableSpace (φ := φ) = borel (N ⋊[φ] G) := by
  rw [prodMeasurableSpace_def, BorelSpace.measurable_eq (α := N × G), ← borel_comap,
    ← isInducing_toProd.eq_induced]

end ProdMeasurable

section ProdHaarMeasureAPI

variable {N G : Type*} [Group N] [TopologicalSpace N] [IsTopologicalGroup N]
  [LocallyCompactSpace N] [MeasurableSpace N] [BorelSpace N]
  [Group G] [TopologicalSpace G] [MeasurableSpace G]
  (φ : G →* MulAut N) [ContinuousAction φ] [MeasurableSpace (N ⋊[φ] G)]

/-- Semidirect Haar product measure `(μN ⊗ (δ(φ ·)⁻¹ · μG)).map homeomorphProd.symm` on
`N ⋊[φ] G`. -/
noncomputable def prodHaarMeasure (μN : Measure N) (μG : Measure G) : Measure (N ⋊[φ] G) :=
  (μN.prod (μG.withDensity fun g ↦ (invHaarChar φ g : ℝ≥0∞))).map (homeomorphProd (φ := φ)).symm

/-- Definitional unfolding of `prodHaarMeasure`. -/
theorem prodHaarMeasure_def (μN : Measure N) (μG : Measure G) :
    prodHaarMeasure φ μN μG =
      (μN.prod (μG.withDensity fun g ↦
        (((mulEquivHaarChar (continuousMulEquivOfContinuousAction φ g))⁻¹ : ℝ≥0) : ℝ≥0∞))).map
        (homeomorphProd (φ := φ)).symm := by rfl

section SecondCountableEither

variable [IsTopologicalGroup G] [BorelSpace G] [BorelSpace (N ⋊[φ] G)]
  [SecondCountableTopologyEither N G]

/-- Under `SecondCountableTopologyEither N G`, `prodHaarMeasure φ μN μG` is σ-finite whenever `μN`
and `μG` are σ-finite. -/
instance sigmaFinite_prodHaarMeasure (μN : Measure N) [SigmaFinite μN]
    (μG : Measure G) [SigmaFinite μG] : SigmaFinite (prodHaarMeasure φ μN μG) := by
  let e : N × G ≃ᵐ (N ⋊[φ] G) := (homeomorphProd (φ := φ)).symm.toMeasurableEquiv
  change SigmaFinite ((μN.prod (μG.withDensity fun g ↦ (invHaarChar φ g : ℝ≥0∞))).map e)
  exact e.sigmaFinite_map

/-- Lower Lebesgue integral formula for `prodHaarMeasure φ μN μG` under
`SecondCountableTopologyEither N G`. -/
theorem lintegral_prodHaarMeasure (μN : Measure N) [SigmaFinite μN]
    (μG : Measure G) [SigmaFinite μG] {F : N ⋊[φ] G → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ x, F x ∂(prodHaarMeasure φ μN μG) =
      ∫⁻ g, (∫⁻ n, F ⟨n, g⟩ ∂μN) *
        (((mulEquivHaarChar (continuousMulEquivOfContinuousAction φ g))⁻¹ : ℝ≥0) : ℝ≥0∞) ∂μG := by
  let e : N × G ≃ᵐ (N ⋊[φ] G) := (homeomorphProd (φ := φ)).symm.toMeasurableEquiv
  have hw : Measurable fun g ↦ (invHaarChar φ g : ℝ≥0∞) :=
    measurable_coe_nnreal_ennreal.comp (continuous_inv_haarChar φ).measurable
  have hFe : Measurable (F ∘ e) := hF.comp e.measurable
  change ∫⁻ x, F x ∂((μN.prod (μG.withDensity fun g ↦ (invHaarChar φ g : ℝ≥0∞))).map e) = _
  rw [lintegral_map hF e.measurable]
  change ∫⁻ p, (F ∘ e) p ∂(μN.prod (μG.withDensity fun g ↦ (invHaarChar φ g : ℝ≥0∞))) = _
  rw [lintegral_prod_symm _ hFe.aemeasurable,
    lintegral_withDensity_eq_lintegral_mul _ hw hFe.lintegral_prod_left']
  congr 1 with g; dsimp only [Pi.mul_apply]
  have he_apply : (fun n : N ↦ (F ∘ e) (n, g)) = fun n : N ↦ F ⟨n, g⟩ := by
    ext n; change F ((homeomorphProd (φ := φ)).symm (n, g)) = F ⟨n, g⟩
    rw [homeomorphProd_symm_apply]
  rw [he_apply, mul_comm]

/-- Bochner integral formula for `prodHaarMeasure φ μN μG` under
`SecondCountableTopologyEither N G`. -/
theorem integral_prodHaarMeasure (μN : Measure N) [SigmaFinite μN]
    (μG : Measure G) [SigmaFinite μG] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : N ⋊[φ] G → E} (hF : Integrable F (prodHaarMeasure φ μN μG)) :
    ∫ x, F x ∂(prodHaarMeasure φ μN μG) =
      ∫ g, (mulEquivHaarChar (continuousMulEquivOfContinuousAction φ g) : ℝ)⁻¹ •
        ∫ n, F ⟨n, g⟩ ∂μN ∂μG := by
  let e : N × G ≃ᵐ (N ⋊[φ] G) := (homeomorphProd (φ := φ)).symm.toMeasurableEquiv
  have hFe : Integrable (F ∘ e) (μN.prod (μG.withDensity fun g ↦ (invHaarChar φ g : ℝ≥0∞))) :=
    (integrable_map_equiv e F).mp hF
  change ∫ x, F x ∂((μN.prod (μG.withDensity fun g ↦ (invHaarChar φ g : ℝ≥0∞))).map e) = _
  rw [integral_map_equiv e F]
  change ∫ p, (F ∘ e) p ∂(μN.prod (μG.withDensity fun g ↦ (invHaarChar φ g : ℝ≥0∞))) = _
  rw [integral_prod_symm _ hFe,
    integral_withDensity_eq_integral_smul (continuous_inv_haarChar φ).measurable]
  congr 1 with g
  have he_apply : (fun n : N ↦ (F ∘ e) (n, g)) = fun n : N ↦ F ⟨n, g⟩ := by
    ext n; change F ((homeomorphProd (φ := φ)).symm (n, g)) = F ⟨n, g⟩
    rw [homeomorphProd_symm_apply]
  rw [he_apply, NNReal.smul_def, NNReal.coe_inv]

/-- Under `SecondCountableTopologyEither N G`, if `μN` is a σ-finite regular left Haar measure on
`N` and `μG` is a σ-finite left Haar measure on `G`, then `prodHaarMeasure φ μN μG` is a left Haar
measure on `N ⋊[φ] G`. -/
instance isHaarMeasure_prodHaarMeasure [LocallyCompactSpace G]
    (μN : Measure N) [μN.IsHaarMeasure] [μN.Regular] [SigmaFinite μN]
    (μG : Measure G) [μG.IsHaarMeasure] [SigmaFinite μG] :
    (prodHaarMeasure φ μN μG).IsHaarMeasure := by
  let e : N × G ≃ₜ (N ⋊[φ] G) := (homeomorphProd (φ := φ)).symm
  let νG : Measure G := μG.withDensity fun g ↦ (invHaarChar φ g : ℝ≥0∞)
  have hw_cont : Continuous (invHaarChar φ) := continuous_inv_haarChar φ
  have hw_meas : Measurable fun g ↦ (invHaarChar φ g : ℝ≥0∞) :=
    measurable_coe_nnreal_ennreal.comp hw_cont.measurable
  have hνG_loc : IsLocallyFiniteMeasure νG := IsLocallyFiniteMeasure.withDensity_coe hw_cont
  have hνG_open : νG.IsOpenPosMeasure := ⟨fun U hU hUne ↦ by
    rw [withDensity_apply _ hU.measurableSet]
    refine ((setLIntegral_pos_iff hw_meas).mpr ?_).ne'
    have hsupp : Function.support (fun g : G ↦ (invHaarChar φ g : ℝ≥0∞)) = Set.univ := by
      ext g; simp [invHaarChar, (mulEquivHaarChar_pos _).ne']
    rw [hsupp, univ_inter]; exact hU.measure_pos μG hUne⟩
  have hprod_open : (μN.prod νG).IsOpenPosMeasure := ⟨fun W hW ⟨⟨n₀, g₀⟩, hng⟩ ↦ by
    obtain ⟨U₁, U₂, hU₁, hU₂, hn₀, hg₀, hsub⟩ := isOpen_prod_iff.mp hW n₀ g₀ hng
    refine ((ENNReal.mul_pos (hU₁.measure_pos μN ⟨n₀, hn₀⟩).ne'
      (hU₂.measure_pos νG ⟨g₀, hg₀⟩).ne').trans_le ?_).ne'
    rw [← Measure.prod_prod]; exact measure_mono hsub⟩
  refine
    { toIsFiniteMeasureOnCompacts := IsFiniteMeasureOnCompacts.map (μN.prod νG) e
      toIsOpenPosMeasure := e.continuous.isOpenPosMeasure_map e.surjective
      toIsMulLeftInvariant := ?_ }
  rw [← forall_measure_preimage_mul_iff]
  intro x₀ S hS
  have hpre_meas : Measurable (S.indicator (1 : N ⋊[φ] G → ℝ≥0∞) ∘ (x₀ * ·)) :=
    (measurable_const.indicator hS).comp (measurable_const_mul x₀)
  have hS_meas : Measurable (S.indicator (1 : N ⋊[φ] G → ℝ≥0∞)) := measurable_const.indicator hS
  rw [← lintegral_indicator_one (measurable_const_mul x₀ hS), ← lintegral_indicator_one hS]
  have hlhs : ∫⁻ x, ((x₀ * ·) ⁻¹' S).indicator 1 x ∂(prodHaarMeasure φ μN μG) =
      ∫⁻ x, (S.indicator 1 ∘ (x₀ * ·)) x ∂(prodHaarMeasure φ μN μG) := rfl
  rw [hlhs, lintegral_prodHaarMeasure φ μN μG hpre_meas, lintegral_prodHaarMeasure φ μN μG hS_meas]
  have hinner : ∀ g : G,
      (∫⁻ n, (S.indicator 1 ∘ (x₀ * ·)) ⟨n, g⟩ ∂μN) * (invHaarChar φ g : ℝ≥0∞) =
      (∫⁻ u, S.indicator 1 ⟨u, x₀.right * g⟩ ∂μN) * (invHaarChar φ (x₀.right * g) : ℝ≥0∞) :=
    fun g ↦ by
      have hmul_mk : ∀ n : N, x₀ * (⟨n, g⟩ : N ⋊[φ] G) = ⟨x₀.left * φ x₀.right n, x₀.right * g⟩ :=
        fun n ↦ by ext <;> simp
      simp only [Function.comp_apply, hmul_mk]
      have haut := lintegral_comp_mulEquiv μN (continuousMulEquivOfContinuousAction φ x₀.right)
        (fun u : N ↦ S.indicator 1 ⟨x₀.left * u, x₀.right * g⟩)
      simp only [continuousMulEquivOfContinuousAction_apply] at haut
      rw [haut, lintegral_mul_left_eq_self (fun u : N ↦ S.indicator 1 ⟨u, x₀.right * g⟩) x₀.left,
        mul_comm (invHaarChar φ x₀.right : ℝ≥0∞), mul_assoc, ← ENNReal.coe_mul, invHaarChar,
        ← mul_inv, ← mulEquivHaarChar_continuousMulEquivOfContinuousAction_mul]
  simp_rw [hinner]
  exact lintegral_mul_left_eq_self
    (fun h : G ↦ (∫⁻ u, S.indicator 1 ⟨u, h⟩ ∂μN) * (invHaarChar φ h : ℝ≥0∞)) x₀.right

end SecondCountableEither

end ProdHaarMeasureAPI

/-! ### 4. General Regular Borel Semidirect Haar Measure without Countability Hypotheses -/

section RegularBorelHaar

/-- When `G` is a `T₁` space, `1 → N →[inl] N ⋊[φ] G →[rightHom] G → 1` is a short exact sequence
of topological groups (`TopologicalGroup.IsSES`). -/
theorem isSES {N G : Type*} [Group N] [Group G] [TopologicalSpace N] [TopologicalSpace G]
    [T1Space G] (φ : G →* MulAut N) :
    TopologicalGroup.IsSES (inl : N →* N ⋊[φ] G) (rightHom : N ⋊[φ] G →* G) where
  isClosedEmbedding := isClosedEmbedding_inl
  isOpenQuotientMap := isOpenQuotientMap_rightHom
  mulExact x := by
    simpa [MonoidHom.mem_ker, MonoidHom.mem_range] using
      SetLike.ext_iff.mp ker_rightHom_eq_range_inl x

private theorem pushforward_isSES_apply {N G E : Type*}
    [Group N] [TopologicalSpace N] [IsTopologicalGroup N] [LocallyCompactSpace N]
    [MeasurableSpace N] [BorelSpace N]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G] [T1Space G]
    (φ : G →* MulAut N) [ContinuousAction φ] [NormedAddCommGroup E] [NormedSpace ℝ E]
    (μN : Measure N) [μN.IsHaarMeasure] (f : C_c(N ⋊[φ] G, E)) (g : G) :
    (isSES φ).pushforward μN f g = ∫ n, f ⟨φ g n, g⟩ ∂μN := by
  have hg : (rightHom : N ⋊[φ] G →* G) (inr g) = g := right_inr (φ := φ) g
  conv_lhs => rw [← hg]
  rw [(isSES φ).pushforward_apply_apply μN f (inr g)]
  congr 1 with n; rw [(isSES φ).pullback_def]
  have hmul : (inr g : N ⋊[φ] G) * (inl n : N ⋊[φ] G) = ⟨φ g n, g⟩ := by ext <;> simp
  rw [hmul]

variable {N G : Type*} [Group N] [TopologicalSpace N] [IsTopologicalGroup N]
  [LocallyCompactSpace N] [T2Space N] [MeasurableSpace N] [BorelSpace N]
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
  (φ : G →* MulAut N) [ContinuousAction φ] [MeasurableSpace (N ⋊[φ] G)] [BorelSpace (N ⋊[φ] G)]

/-- Regular Borel left Haar measure on `N ⋊[φ] G` induced from left Haar measures `μN` on `N` and
`μG` on `G` via `TopologicalGroup.IsSES.inducedMeasure`, requiring neither second-countability nor
σ-finiteness. -/
noncomputable def haarMeasure (μN : Measure N) [μN.IsHaarMeasure]
    (μG : Measure G) [μG.IsHaarMeasure] : Measure (N ⋊[φ] G) := (isSES φ).inducedMeasure μN μG

/-- Definitional unfolding of `SemidirectProduct.haarMeasure`. -/
theorem haarMeasure_def (μN : Measure N) [μN.IsHaarMeasure] (μG : Measure G) [μG.IsHaarMeasure] :
    haarMeasure φ μN μG = (isSES φ).inducedMeasure μN μG := by rfl

/-- `SemidirectProduct.haarMeasure φ μN μG` is a left Haar measure on `N ⋊[φ] G`. -/
instance isHaarMeasure_haarMeasure (μN : Measure N) [μN.IsHaarMeasure]
    (μG : Measure G) [μG.IsHaarMeasure] : (haarMeasure φ μN μG).IsHaarMeasure :=
  (isSES φ).isHaarMeasure_inducedMeasure μN μG

/-- `SemidirectProduct.haarMeasure φ μN μG` is a regular Borel measure on `N ⋊[φ] G`. -/
instance regular_haarMeasure (μN : Measure N) [μN.IsHaarMeasure]
    (μG : Measure G) [μG.IsHaarMeasure] : (haarMeasure φ μN μG).Regular :=
  (isSES φ).inducedMeasure_regular μN μG

/-- Bochner integral of any continuous compactly supported function against
`haarMeasure φ μN μG` in terms of the twisted action fiber integral
`∫ g, (∫ n, f ⟨φ g n, g⟩ ∂μN) ∂μG` (without requiring `μN.Regular`). -/
theorem integral_haarMeasure_eq_iterated_action {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (μN : Measure N) [μN.IsHaarMeasure] (μG : Measure G) [μG.IsHaarMeasure]
    {f : N ⋊[φ] G → E} (hf : Continuous f) (hfc : HasCompactSupport f) :
    ∫ x, f x ∂(haarMeasure φ μN μG) = ∫ g, (∫ n, f ⟨φ g n, g⟩ ∂μN) ∂μG := by
  by_cases hE : CompleteSpace E
  · let fc : C_c(N ⋊[φ] G, E) := ⟨⟨f, hf⟩, hfc⟩
    have hpush_eq := pushforward_isSES_apply φ μN fc
    rw [show (∫ g, (∫ n, f ⟨φ g n, g⟩ ∂μN) ∂μG) = ∫ g, (isSES φ).pushforward μN fc g ∂μG by
      congr 1 with g; exact (hpush_eq g).symm]
    refine (SeparatingDual.eq_iff_forall_dual_eq (R := ℝ)).mpr fun L ↦ ?_
    rw [← L.integral_comp_comm (hf.integrable_of_hasCompactSupport hfc),
      ← L.integral_comp_comm ((isSES φ).pushforward μN fc).integrable]
    let Lfc : C_c(N ⋊[φ] G, ℝ) :=
      ⟨⟨fun x ↦ L (f x), L.continuous.comp hf⟩, hfc.comp_left L.map_zero⟩
    change ∫ x, Lfc x ∂(haarMeasure φ μN μG) = _
    rw [haarMeasure_def, (isSES φ).integral_inducedMeasure μN μG Lfc, (isSES φ).integrate_apply]
    congr 1 with g; rw [pushforward_isSES_apply φ μN Lfc g, hpush_eq g]
    have hpull_eq : (fun n : N ↦ f ⟨φ g n, g⟩) = ⇑((isSES φ).pullback fc (inr g)) := by
      ext n; rw [(isSES φ).pullback_def]
      have hmul : (inr g : N ⋊[φ] G) * (inl n : N ⋊[φ] G) = ⟨φ g n, g⟩ := by ext <;> simp
      rw [hmul]; rfl
    exact L.integral_comp_comm (hpull_eq ▸ ((isSES φ).pullback fc (inr g)).integrable)
  · simp [integral_of_not_completeSpace hE]

/-- When `μN` is regular, the Bochner integral of any continuous compactly supported function
`f : N ⋊[φ] G → E` against `haarMeasure φ μN μG` equals
`∫ g, (mulEquivHaarChar (continuousMulEquivOfContinuousAction φ g) : ℝ)⁻¹ • ∫ n, f ⟨n, g⟩ ∂μN ∂μG`.
-/
theorem integral_haarMeasure_hasCompactSupport {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (μN : Measure N) [μN.IsHaarMeasure] [μN.Regular] (μG : Measure G) [μG.IsHaarMeasure]
    {f : N ⋊[φ] G → E} (hf : Continuous f) (hfc : HasCompactSupport f) :
    ∫ x, f x ∂(haarMeasure φ μN μG) =
      ∫ g, (mulEquivHaarChar (continuousMulEquivOfContinuousAction φ g) : ℝ)⁻¹ •
        ∫ n, f ⟨n, g⟩ ∂μN ∂μG := by
  rw [integral_haarMeasure_eq_iterated_action φ μN μG hf hfc]; congr 1 with g
  exact integral_comp_mulEquiv μN (continuousMulEquivOfContinuousAction φ g) (fun n ↦ f ⟨n, g⟩)

/-- When at least one of `N` or `G` is second-countable and `μN`, `μG` are σ-finite (with `μN`
regular), the general regular Borel Haar measure `haarMeasure φ μN μG` coincides identically with
the weighted product measure `prodHaarMeasure φ μN μG`. -/
theorem haarMeasure_eq_prodHaarMeasure [SecondCountableTopologyEither N G]
    (μN : Measure N) [μN.IsHaarMeasure] [μN.Regular] [SigmaFinite μN]
    (μG : Measure G) [μG.IsHaarMeasure] [SigmaFinite μG] :
    haarMeasure φ μN μG = prodHaarMeasure φ μN μG := by
  set μ := haarMeasure φ μN μG; set μ' := prodHaarMeasure φ μN μG
  obtain ⟨f, hfc, hfn, hf1⟩ := exists_continuous_nonneg_pos (1 : N ⋊[φ] G)
  have hf_int_pos : ∫ x, f x ∂μ ≠ 0 :=
    (f.continuous.integral_pos_of_hasCompactSupport_nonneg_ne_zero hfc hfn hf1).ne'
  have hf_eq : ∫ x, f x ∂μ' = ∫ x, f x ∂μ := by
    rw [integral_prodHaarMeasure φ μN μG (f.continuous.integrable_of_hasCompactSupport hfc),
      integral_haarMeasure_hasCompactSupport φ μN μG f.continuous hfc]
  have hsf : haarScalarFactor μ' μ = 1 := NNReal.coe_injective <| by
    rw [haarScalarFactor_eq_integral_div μ' μ f.continuous hfc hf_int_pos, hf_eq,
      div_self hf_int_pos, NNReal.coe_one]
  have hle : μ' ≤ μ := Measure.le_iff'.mpr fun s ↦ by
    rw [s.measure_eq_iInf_isOpen μ]
    refine le_iInf₂ fun U hsU ↦ le_iInf fun hU ↦ (measure_mono hsU).trans_eq ?_
    rw [measure_isHaarMeasure_eq_smul_of_isOpen μ' μ hU, hsf, one_smul]
  have heq_lt : ∀ {E : Set (N ⋊[φ] G)}, MeasurableSet E → μ E ≠ ⊤ → μ' E = μ E :=
    fun {E} hE hE_top ↦ le_antisymm (hle E) <| by
      rw [hE.measure_eq_iSup_isCompact_of_ne_top hE_top]
      refine iSup₂_le fun K hKE ↦ iSup_le fun hK ↦ ?_
      rw [← one_smul ℝ≥0 (μ K), ← hsf,
        ← measure_isMulInvariant_eq_smul_of_isCompact_closure μ' μ hK.closure]
      exact measure_mono hKE
  obtain ⟨k, hk_nhds, hk_comp, hk_closed⟩ := exists_mem_nhds_isCompact_isClosed (1 : N ⋊[φ] G)
  have h1k : (1 : N ⋊[φ] G) ∈ k := mem_of_mem_nhds hk_nhds
  let A : Set (Set (N ⋊[φ] G)) := {t | PairwiseDisjoint t fun x ↦ x • k}
  obtain ⟨m, hm_max⟩ := zorn_subset A fun c hcA hchain ↦
    ⟨⋃ a ∈ c, a, fun x hx y hy hxy ↦ by
      rcases mem_iUnion₂.mp hx with ⟨a, hac, hxa⟩; rcases mem_iUnion₂.mp hy with ⟨b, hbc, hyb⟩
      obtain ⟨d, hdc, had, hbd⟩ := hchain.directedOn a hac b hbc
      exact hcA hdc (had hxa) (hbd hyb) hxy, fun a hac ↦ subset_biUnion_of_mem (u := id) hac⟩
  have hm_disj : PairwiseDisjoint m fun x ↦ x • k := hm_max.prop
  have hm_cov : (Set.univ : Set (N ⋊[φ] G)) = ⋃ x ∈ m, x • (k * k⁻¹) := by
    refine Subset.antisymm (fun y _ ↦ ?_) (subset_univ _)
    by_cases hy : insert y m ∈ A
    · exact mem_biUnion (hm_max.mem_of_prop_insert hy)
        ⟨1, ⟨1, h1k, 1, by simpa using h1k, mul_one 1⟩, by simp⟩
    · simp only [A, mem_ofPred_eq, pairwiseDisjoint_insert, hm_disj, true_and, not_forall,
        not_disjoint_iff] at hy
      obtain ⟨x, hxm, -, z, hzy, hzx⟩ := hy
      refine mem_biUnion hxm ⟨(x⁻¹ * z) * (y⁻¹ * z)⁻¹, ?_, by dsimp only; rw [smul_eq_mul]; group⟩
      exact Set.mul_mem_mul ((mem_leftCoset_iff x).mp hzx)
        (Set.inv_mem_inv.mpr ((mem_leftCoset_iff y).mp hzy))
  have hm_nonempty : m.Nonempty := by_contra fun hm_empty ↦ by
    rw [not_nonempty_iff_eq_empty] at hm_empty
    have h1univ : (1 : N ⋊[φ] G) ∈ (Set.univ : Set (N ⋊[φ] G)) := trivial
    rw [hm_cov, hm_empty] at h1univ; simp at h1univ
  have hm_count : m.Countable := by
    have hm_union : m = ⋃ j : ℕ, (Subtype.val : m → N ⋊[φ] G) ''
        Function.support (fun x : m ↦ μ' ((x.val • k) ∩ spanningSets μ' j)) := by
      ext x; simp only [mem_iUnion, mem_image, Function.mem_support, ne_eq, Subtype.exists]
      refine ⟨fun hxm ↦ by_contra fun hall0 ↦ ?_, fun ⟨_, _, hxm, _, rfl⟩ ↦ hxm⟩
      push Not at hall0
      have hpos : 0 < μ' (x • k) := ((isOpen_interior.smul x).measure_pos μ'
        ⟨x, ⟨1, mem_interior_iff_mem_nhds.mpr hk_nhds, mul_one x⟩⟩).trans_le
        (measure_mono fun _ ⟨u, hu, hEq⟩ ↦ ⟨u, interior_subset hu, hEq⟩)
      have hcov_xk : x • k = ⋃ j : ℕ, (x • k) ∩ spanningSets μ' j := by
        rw [← inter_iUnion, iUnion_spanningSets, inter_univ]
      exact hpos.ne'
        (hcov_xk ▸ measure_iUnion_null fun j ↦ by_contra fun hne ↦ hall0 j x hxm hne rfl)
    rw [hm_union]; refine countable_iUnion fun j ↦ Countable.image ?_ _
    have hmeas_j : ∀ x : m, MeasurableSet ((x.val • k) ∩ spanningSets μ' j) :=
      fun x ↦ (hk_closed.smul x.val).measurableSet.inter (measurableSet_spanningSets μ' j)
    have hdisj_j : Pairwise (Disjoint on fun x : m ↦ (x.val • k) ∩ spanningSets μ' j) :=
      (hm_disj.mono fun _ ↦ inter_subset_left).on_injective Subtype.val_injective fun x ↦ x.property
    exact Summable.countable_support_ennreal
      ((MeasureTheory.tsum_meas_le_meas_iUnion_of_disjoint μ' hmeas_j hdisj_j).trans_lt
        ((measure_mono (iUnion_subset fun _ ↦ inter_subset_right)).trans_lt
          (measure_spanningSets_lt_top μ' j))).ne
  obtain ⟨cseq, hcseq⟩ := hm_count.exists_eq_range hm_nonempty
  ext E hE; symm
  let K : ℕ → Set (N ⋊[φ] G) := fun n ↦ cseq n • (k * k⁻¹)
  have hK_comp : ∀ n, IsCompact (K n) := fun n ↦ (hk_comp.mul hk_comp.inv).smul (cseq n)
  let D : ℕ → Set (N ⋊[φ] G) := disjointed fun n ↦ E ∩ K n
  have hD_meas : ∀ n, MeasurableSet (D n) :=
    MeasurableSet.disjointed fun n ↦ hE.inter (hK_comp n).isClosed.measurableSet
  have hE_eq : E = ⋃ n : ℕ, D n := by
    rw [iUnion_disjointed, ← inter_iUnion, show (⋃ n : ℕ, K n) = Set.univ by
      rw [hm_cov, hcseq]; simp [K], inter_univ]
  calc
    μ' E = ∑' n : ℕ, μ' (D n) := by
      conv_lhs => rw [hE_eq]
      exact measure_iUnion (disjoint_disjointed _) hD_meas
    _ = ∑' n : ℕ, μ (D n) := tsum_congr fun n ↦ heq_lt (hD_meas n)
      (((measure_mono ((disjointed_subset _ n).trans inter_subset_right)).trans_lt
        (hK_comp n).measure_lt_top).ne)
    _ = μ E := by
      conv_rhs => rw [hE_eq]
      exact (measure_iUnion (disjoint_disjointed _) hD_meas).symm

end RegularBorelHaar

/-! ### 5. Unconditional Modular Character Formula and Unimodularity Criteria -/

section ModularCharacter

private theorem continuous_hasCompactSupport_integral {X Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] [RegularSpace X]
    [MeasurableSpace Y] [OpensMeasurableSpace Y] {ν : Measure Y} [IsFiniteMeasureOnCompacts ν]
    {F : X → Y → ℝ} (hF : Continuous F.uncurry) {KX : Set X} {KY : Set Y}
    (hKX : IsCompact KX) (hKY : IsCompact KY) (hsupp : ∀ x y, F x y ≠ 0 → x ∈ KX ∧ y ∈ KY) :
    Continuous (fun x ↦ ∫ y, F x y ∂ν) ∧ HasCompactSupport (fun x ↦ ∫ y, F x y ∂ν) :=
  ⟨continuousOn_univ.mp <| continuousOn_integral_of_compact_support hKY hF.continuousOn
      fun x y _ hy ↦ by_contra fun hnz ↦ hy (hsupp x y hnz).2,
    HasCompactSupport.intro' hKX.closure isClosed_closure fun x hx ↦ by
      simp [show ∀ y, F x y = 0 from fun y ↦
        by_contra fun hnz ↦ hx (subset_closure (hsupp x y hnz).1)]⟩

variable {N G : Type*} [Group N] [TopologicalSpace N] [IsTopologicalGroup N]
  [LocallyCompactSpace N] [MeasurableSpace N] [BorelSpace N]
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]
  (φ : G →* MulAut N) [ContinuousAction φ]

private noncomputable abbrev semidirectModChar (x : N ⋊[φ] G) : ℝ≥0 :=
  Measure.modularCharacter x.left *
    mulEquivHaarChar (continuousMulEquivOfContinuousAction φ x.right) *
    Measure.modularCharacter x.right

private theorem iterated_haar_mul_right [MeasurableSpace G] [BorelSpace G]
    (μN : Measure N) [μN.IsHaarMeasure] [μN.Regular] (μG : Measure G) [μG.IsHaarMeasure]
    {f : N ⋊[φ] G → ℝ} (hf : Continuous f) (hfc : HasCompactSupport f) (z : N ⋊[φ] G) :
    ∫ g, (∫ m, f (inr g * inl m * z) ∂μN) ∂μG =
      (semidirectModChar φ z : ℝ) *
        ∫ g, (invHaarChar φ g : ℝ) * (∫ n, f ⟨n, g⟩ ∂μN) ∂μG := by
  have hsec_mul : ∀ g m, (inr g : N ⋊[φ] G) * inl m * z = ⟨φ g (m * z.left), g * z.right⟩ :=
    fun g m ↦ by ext <;> simp [map_mul]
  simp_rw [hsec_mul]
  have hsliceN : ∀ h : G, HasCompactSupport (fun n : N ↦ f ⟨n, h⟩) := fun h ↦
    HasCompactSupport.intro' (hfc.image continuous_left).closure isClosed_closure
      fun n hn ↦ by_contra fun hnz ↦ hn (subset_closure ⟨⟨n, h⟩, subset_tsupport f hnz, rfl⟩)
  have hinnerN : ∀ g : G, ∫ m, f ⟨φ g (m * z.left), g * z.right⟩ ∂μN =
      (Measure.modularCharacter z.left : ℝ) *
        ((invHaarChar φ g : ℝ) * ∫ n, f ⟨n, g * z.right⟩ ∂μN) := fun g ↦ by
    have hc1 : Continuous (fun u : N ↦ f ⟨φ g u, g * z.right⟩) :=
      hf.comp (continuous_mk (ContinuousAction.continuous_mulAut g) continuous_const)
    have hs1 : HasCompactSupport (fun u : N ↦ f ⟨φ g u, g * z.right⟩) :=
      (hsliceN (g * z.right)).comp_homeomorph
        (continuousMulEquivOfContinuousAction φ g).toHomeomorph
    have hcov := integral_comp_mulEquiv μN (continuousMulEquivOfContinuousAction φ g)
      (fun n ↦ f ⟨n, g * z.right⟩)
    simp only [continuousMulEquivOfContinuousAction_apply, smul_eq_mul] at hcov
    rw [TauCeti.integral_mul_right_eq_modularCharacter_smul hc1 hs1 z.left, smul_eq_mul, hcov,
      NNReal.coe_inv]
  simp_rw [hinnerN, integral_const_mul]
  let ψG : G → ℝ := fun h ↦ (invHaarChar φ h : ℝ) * ∫ n, f ⟨n, h⟩ ∂μN
  have hψG_rew : ∀ g : G, (invHaarChar φ g : ℝ) * ∫ n, f ⟨n, g * z.right⟩ ∂μN =
      (mulEquivHaarChar (continuousMulEquivOfContinuousAction φ z.right) : ℝ) *
        ψG (g * z.right) := fun g ↦ by
    dsimp [ψG, invHaarChar]
    have hpos : (mulEquivHaarChar (continuousMulEquivOfContinuousAction φ z.right) : ℝ) ≠ 0 :=
      NNReal.coe_ne_zero.mpr (mulEquivHaarChar_pos _).ne'
    rw [mulEquivHaarChar_continuousMulEquivOfContinuousAction_mul, NNReal.coe_mul, mul_inv]
    calc
      (mulEquivHaarChar (continuousMulEquivOfContinuousAction φ g) : ℝ)⁻¹ *
          ∫ n, f ⟨n, g * z.right⟩ ∂μN
        = ((mulEquivHaarChar (continuousMulEquivOfContinuousAction φ z.right) : ℝ) *
            (mulEquivHaarChar (continuousMulEquivOfContinuousAction φ z.right) : ℝ)⁻¹) *
          ((mulEquivHaarChar (continuousMulEquivOfContinuousAction φ g) : ℝ)⁻¹ *
            ∫ n, f ⟨n, g * z.right⟩ ∂μN) := by rw [mul_inv_cancel₀ hpos, one_mul]
      _ = _ := by ring
  have hN_part := continuous_hasCompactSupport_integral (X := G) (Y := N) (ν := μN)
    (F := fun h n ↦ f ⟨n, h⟩) (hf.comp (continuous_mk continuous_snd continuous_fst))
    (hfc.image continuous_right) (hfc.image continuous_left) fun h n hnz ↦
      ⟨⟨⟨n, h⟩, subset_tsupport f hnz, rfl⟩, ⟨⟨n, h⟩, subset_tsupport f hnz, rfl⟩⟩
  have hψG_cont : Continuous ψG :=
    (NNReal.continuous_coe.comp (continuous_inv_haarChar φ)).mul hN_part.1
  have hψG_supp : HasCompactSupport ψG := hN_part.2.mul_left
  simp_rw [hψG_rew, integral_const_mul]
  rw [TauCeti.integral_mul_right_eq_modularCharacter_smul hψG_cont hψG_supp z.right, smul_eq_mul]
  dsimp [semidirectModChar, ψG]; ring

private theorem exists_pos_haar_integral_eq_iterated [MeasurableSpace G] [BorelSpace G]
    [MeasurableSpace (N ⋊[φ] G)] [BorelSpace (N ⋊[φ] G)]
    (μ : Measure (N ⋊[φ] G)) [μ.IsHaarMeasure]
    (μN : Measure N) [μN.IsHaarMeasure] [μN.Regular] (μG : Measure G) [μG.IsHaarMeasure] :
    ∃ c : ℝ, c ≠ 0 ∧ ∀ (f : N ⋊[φ] G → ℝ), Continuous f → HasCompactSupport f →
      ∫ x, f x ∂μ = c * ∫ g, (invHaarChar φ g : ℝ) * (∫ n, f ⟨n, g⟩ ∂μN) ∂μG := by
  obtain ⟨uN, huNc, huNn, huN1⟩ := exists_continuous_nonneg_pos (1 : N)
  obtain ⟨uG, huGc, huGn, huG1⟩ := exists_continuous_nonneg_pos (1 : G)
  have hIN : 0 < ∫ n, uN n ∂μN :=
    uN.continuous.integral_pos_of_hasCompactSupport_nonneg_ne_zero huNc huNn huN1
  have hIG : 0 < ∫ g, uG g ∂μG :=
    uG.continuous.integral_pos_of_hasCompactSupport_nonneg_ne_zero huGc huGn huG1
  let v : N ⋊[φ] G → ℝ := fun y ↦
    ((∫ n, uN n ∂μN) * ∫ g, uG g ∂μG)⁻¹ * (uN y.left⁻¹ * uG y.right⁻¹)
  have hv_cont : Continuous v :=
    continuous_const.mul ((uN.continuous.comp continuous_left.inv).mul
      (uG.continuous.comp continuous_right.inv))
  have hv_comp : HasCompactSupport v :=
    HasCompactSupport.intro'
      ((huNc.inv.prod huGc.inv).image (homeomorphProd (φ := φ)).symm.continuous).closure
      isClosed_closure fun y hy ↦ by_contra fun hnz ↦ hy (subset_closure ⟨(y.left, y.right),
        ⟨Set.mem_inv.mpr (by simpa using subset_tsupport uN fun h0 ↦ hnz (by simp [v, h0])),
          Set.mem_inv.mpr (by simpa using subset_tsupport uG fun h0 ↦ hnz (by simp [v, h0]))⟩,
        by simp⟩)
  let sec : G → N → N ⋊[φ] G := fun g m ↦ inr g * inl m
  have hsec_cont : Continuous (fun p : G × N ↦ sec p.1 p.2) :=
    (continuous_inr.comp continuous_fst).mul (continuous_inl.comp continuous_snd)
  have hv_part : ∀ x : N ⋊[φ] G, ∫ g, (∫ m, v ((sec g m)⁻¹ * x) ∂μN) ∂μG = 1 := fun x ↦ by
    have hval : ∀ g m, v ((sec g m)⁻¹ * x) = ((∫ n, uN n ∂μN) * ∫ h, uG h ∂μG)⁻¹ *
        (uN ((φ g⁻¹ x.left)⁻¹ * m) * uG (x.right⁻¹ * g)) := fun g m ↦ by
      have heq : (sec g m)⁻¹ * x = inl m⁻¹ * (inr g⁻¹ * x) := by
        dsimp only [sec]; rw [mul_inv_rev, ← map_inv, ← map_inv, mul_assoc]
      have hl : ((sec g m)⁻¹ * x).left⁻¹ = (φ g⁻¹ x.left)⁻¹ * m := by rw [heq]; simp [mul_inv_rev]
      have hr : ((sec g m)⁻¹ * x).right⁻¹ = x.right⁻¹ * g := by rw [heq]; simp [mul_inv_rev]
      dsimp only [v]; rw [hl, hr]
    have hinner_m : ∀ g : G, ∫ m, v ((sec g m)⁻¹ * x) ∂μN =
        ((∫ n, uN n ∂μN) * ∫ h, uG h ∂μG)⁻¹ * ((∫ n, uN n ∂μN) * uG (x.right⁻¹ * g)) := fun g ↦ by
      simp_rw [hval g, integral_const_mul, integral_mul_const,
        integral_mul_left_eq_self (⇑uN) (φ g⁻¹ x.left)⁻¹]
    simp_rw [hinner_m, integral_const_mul, integral_mul_left_eq_self (⇑uG) x.right⁻¹]
    exact inv_mul_cancel₀ (mul_pos hIN hIG).ne'
  have hmod_cont : Continuous (fun z ↦ (semidirectModChar φ z : ℝ)) :=
    NNReal.continuous_coe.comp
      (((TauCeti.continuous_modularCharacter.comp continuous_left).mul
        ((continuous_mulEquivHaarChar_continuousMulEquivOfContinuousAction φ).comp
          continuous_right)).mul (TauCeti.continuous_modularCharacter.comp continuous_right))
  have hmod_pos : ∀ z, 0 < (semidirectModChar φ z : ℝ) := fun z ↦
    NNReal.coe_pos.mpr <| mul_pos (mul_pos (Measure.modularCharacterFun_pos z.left)
      (mulEquivHaarChar_pos _)) (Measure.modularCharacterFun_pos z.right)
  have hc_pos : 0 < ∫ z, v z * (semidirectModChar φ z : ℝ) ∂μ :=
    (hv_cont.mul hmod_cont).integral_pos_of_hasCompactSupport_nonneg_ne_zero hv_comp.mul_right
      (fun z ↦ mul_nonneg (mul_nonneg (inv_nonneg.mpr (mul_nonneg hIN.le hIG.le))
        (mul_nonneg (huNn _) (huGn _))) (hmod_pos z).le)
      (mul_ne_zero (by simp [v, hIN.ne', hIG.ne', huN1, huG1]) (hmod_pos 1).ne')
  refine ⟨∫ z, v z * (semidirectModChar φ z : ℝ) ∂μ, hc_pos.ne', fun f hf hfc ↦ ?_⟩
  let MH : Set (N ⋊[φ] G) := tsupport f * (tsupport v)⁻¹
  have hMH : IsCompact MH := hfc.mul hv_comp.inv
  let MG : Set G := SemidirectProduct.right '' MH
  let MN : Set N := (fun y : N ⋊[φ] G ↦ φ y.right⁻¹ y.left) '' MH
  have hMG : IsCompact MG := hMH.image continuous_right
  have hMN : IsCompact MN := hMH.image (continuous_right.inv.semidirectAction continuous_left)
  have hsec_mem : ∀ {g : G} {m : N}, sec g m ∈ MH → g ∈ MG ∧ m ∈ MN := fun {g} {m} hmem ↦ by
    have hgm : sec g m = ⟨φ g m, g⟩ := by ext <;> simp [sec]
    refine ⟨⟨sec g m, hmem, by rw [hgm]⟩, ⟨sec g m, hmem, ?_⟩⟩
    rw [hgm]; dsimp only
    rw [← MulAut.mul_apply, ← map_mul, inv_mul_cancel, map_one, MulAut.one_apply]
  let A : N ⋊[φ] G → G → N → ℝ := fun x g m ↦ f x * v ((sec g m)⁻¹ * x)
  let B : N ⋊[φ] G → G → N → ℝ := fun z g m ↦ f (sec g m * z) * v z
  have hA_supp : ∀ x g m, A x g m ≠ 0 → x ∈ tsupport f ∧ g ∈ MG ∧ m ∈ MN := fun x g m hnz ↦
    ⟨subset_tsupport f (left_ne_zero_of_mul hnz), hsec_mem ⟨x,
      subset_tsupport f (left_ne_zero_of_mul hnz), ((sec g m)⁻¹ * x)⁻¹,
      Set.inv_mem_inv.mpr (subset_tsupport v (right_ne_zero_of_mul hnz)), by group⟩⟩
  have hB_supp : ∀ z g m, B z g m ≠ 0 → z ∈ tsupport v ∧ g ∈ MG ∧ m ∈ MN := fun z g m hnz ↦
    ⟨subset_tsupport v (right_ne_zero_of_mul hnz), hsec_mem ⟨sec g m * z,
      subset_tsupport f (left_ne_zero_of_mul hnz), z⁻¹,
      Set.inv_mem_inv.mpr (subset_tsupport v (right_ne_zero_of_mul hnz)), by group⟩⟩
  have hA_inner := continuous_hasCompactSupport_integral (X := (N ⋊[φ] G) × G) (Y := N) (ν := μN)
    (F := fun p m ↦ A p.1 p.2 m)
    ((hf.comp (continuous_fst.comp continuous_fst)).mul
      (hv_cont.comp (((hsec_cont.comp ((continuous_snd.comp continuous_fst).prodMk
        continuous_snd)).inv).mul (continuous_fst.comp continuous_fst))))
    (hfc.prod hMG) hMN fun p m hnz ↦
      ⟨⟨(hA_supp p.1 p.2 m hnz).1, (hA_supp p.1 p.2 m hnz).2.1⟩, (hA_supp p.1 p.2 m hnz).2.2⟩
  have hB_inner := continuous_hasCompactSupport_integral (X := G × (N ⋊[φ] G)) (Y := N) (ν := μN)
    (F := fun p m ↦ B p.2 p.1 m)
    ((hf.comp ((hsec_cont.comp ((continuous_fst.comp continuous_fst).prodMk continuous_snd)).mul
      (continuous_snd.comp continuous_fst))).mul
      (hv_cont.comp (continuous_snd.comp continuous_fst)))
    (hMG.prod hv_comp) hMN fun p m hnz ↦
      ⟨⟨(hB_supp p.2 p.1 m hnz).2.1, (hB_supp p.2 p.1 m hnz).1⟩, (hB_supp p.2 p.1 m hnz).2.2⟩
  have hswap1 : ∫ x, f x ∂μ = ∫ g, (∫ m, (∫ x, A x g m ∂μ) ∂μN) ∂μG := by
    have h1 : ∫ x, f x ∂μ = ∫ x, (∫ g, (∫ m, A x g m ∂μN) ∂μG) ∂μ := by
      congr 1 with x; simp_rw [A, integral_const_mul, hv_part x, mul_one]
    rw [h1, integral_integral_swap_of_hasCompactSupport hA_inner.1 hA_inner.2]
    congr 1 with g
    exact integral_integral_swap_of_hasCompactSupport (f := fun x m ↦ A x g m)
      ((hf.comp continuous_fst).mul
        (hv_cont.comp ((hsec_cont.comp (continuous_const.prodMk continuous_snd)).inv.mul
          continuous_fst)))
      (HasCompactSupport.intro' (hfc.prod hMN).closure isClosed_closure fun p hxm ↦
        by_contra fun hnz ↦
          hxm (subset_closure ⟨(hA_supp p.1 g p.2 hnz).1, (hA_supp p.1 g p.2 hnz).2.2⟩))
  have hswap2 : ∫ g, (∫ m, (∫ x, A x g m ∂μ) ∂μN) ∂μG =
      ∫ z, v z * (∫ g, (∫ m, f (sec g m * z) ∂μN) ∂μG) ∂μ := by
    have hshift : ∀ g m, ∫ x, A x g m ∂μ = ∫ z, B z g m ∂μ := fun g m ↦ by
      rw [← integral_mul_left_eq_self (fun x ↦ A x g m) (sec g m)]
      congr 1 with z; simp [A, B, inv_mul_cancel_left]
    simp_rw [hshift]
    have hmid : ∀ g, ∫ m, (∫ z, B z g m ∂μ) ∂μN = ∫ z, (∫ m, B z g m ∂μN) ∂μ := fun g ↦
      (integral_integral_swap_of_hasCompactSupport (f := fun z m ↦ B z g m)
        ((hf.comp ((hsec_cont.comp (continuous_const.prodMk continuous_snd)).mul
          continuous_fst)).mul (hv_cont.comp continuous_fst))
        (HasCompactSupport.intro' (hv_comp.prod hMN).closure isClosed_closure fun p hzm ↦
          by_contra fun hnz ↦
            hzm (subset_closure ⟨(hB_supp p.1 g p.2 hnz).1, (hB_supp p.1 g p.2 hnz).2.2⟩))).symm
    simp_rw [hmid]
    rw [integral_integral_swap_of_hasCompactSupport hB_inner.1 hB_inner.2]
    congr 1 with z; simp_rw [B, mul_comm (f _) (v z), integral_const_mul]
  rw [hswap1, hswap2]
  simp_rw [sec, iterated_haar_mul_right φ μN μG hf hfc, ← mul_assoc, integral_mul_const]

/-- **Exact modular character formula for topological semidirect products**: for any locally compact
topological groups `N` and `G` and any continuous twisting action `φ : G →* MulAut N`,
`Δ_{N ⋊[φ] G}(x) = Δ_N(x.left) * δ(φ(x.right)) * Δ_G(x.right)` (with neither Hausdorff separation
nor second-countability required). -/
theorem modularCharacter_eq (x : N ⋊[φ] G) :
    Measure.modularCharacter x =
      Measure.modularCharacter x.left *
        mulEquivHaarChar (continuousMulEquivOfContinuousAction φ x.right) *
        Measure.modularCharacter x.right := by
  borelize G (N ⋊[φ] G)
  let μ : Measure (N ⋊[φ] G) := Measure.haar
  let μN : Measure N := Measure.haar
  let μG : Measure G := Measure.haar
  obtain ⟨c, _, hc_eq⟩ := exists_pos_haar_integral_eq_iterated φ μ μN μG
  obtain ⟨f₀, hf₀c, hf₀n, hf₀1⟩ := exists_continuous_nonneg_pos (1 : N ⋊[φ] G)
  have hf₀_ne : ∫ y, f₀ y ∂μ ≠ 0 :=
    (f₀.continuous.integral_pos_of_hasCompactSupport_nonneg_ne_zero hf₀c hf₀n hf₀1).ne'
  have hFR_eq : ∫ y, f₀ (y * x) ∂μ = (semidirectModChar φ x : ℝ) * ∫ y, f₀ y ∂μ := by
    rw [hc_eq (fun y ↦ f₀ (y * x)) (f₀.continuous.comp (continuous_id.mul continuous_const))
      (hf₀c.comp_homeomorph (Homeomorph.mulRight x))]
    have hcov : ∀ g : G, (invHaarChar φ g : ℝ) * ∫ n, f₀ (⟨n, g⟩ * x) ∂μN =
        ∫ m, f₀ (inr g * inl m * x) ∂μN := fun g ↦ by
      have hm : ∀ m : N, (inr g : N ⋊[φ] G) * inl m * x = ⟨φ g m, g⟩ * x := fun m ↦ by
        congr 1; ext <;> simp
      simp_rw [hm, invHaarChar, NNReal.coe_inv]
      exact (integral_comp_mulEquiv μN (continuousMulEquivOfContinuousAction φ g)
        (fun n ↦ f₀ (⟨n, g⟩ * x))).symm
    simp_rw [hcov]
    rw [iterated_haar_mul_right φ μN μG f₀.continuous hf₀c x, ← mul_assoc, mul_comm c,
      mul_assoc, ← hc_eq f₀ f₀.continuous hf₀c]
  exact NNReal.coe_injective <| by
    rw [TauCeti.modularCharacter_eq_integral_div f₀.continuous hf₀c hf₀_ne x, hFR_eq,
      mul_div_cancel_right₀ _ hf₀_ne]

@[simp, grind =] theorem modularCharacter_inl (n : N) :
    Measure.modularCharacter (inl n : N ⋊[φ] G) = Measure.modularCharacter n := by
  simp [modularCharacter_eq φ (inl n)]

@[simp, grind =] theorem modularCharacter_inr (g : G) :
    Measure.modularCharacter (inr g : N ⋊[φ] G) =
      mulEquivHaarChar (continuousMulEquivOfContinuousAction φ g) *
        Measure.modularCharacter g := by
  simp [modularCharacter_eq φ (inr g)]

/-- When `N` and `G` are unimodular, `N ⋊[φ] G` is unimodular if and only if every twisting
automorphism `φ g` has Haar scaling factor `1`. -/
theorem modularCharacter_eq_one_iff (hN : ∀ n : N, Measure.modularCharacter n = 1)
    (hG : ∀ g : G, Measure.modularCharacter g = 1) :
    (∀ x : N ⋊[φ] G, Measure.modularCharacter x = 1) ↔
      ∀ g : G, mulEquivHaarChar (continuousMulEquivOfContinuousAction φ g) = 1 :=
  ⟨fun h g ↦ by simpa [hG g] using h (inr g),
    fun h x ↦ by simp [modularCharacter_eq φ x, hN x.left, hG x.right, h x.right]⟩

end ModularCharacter

section CompactRight

variable {N G : Type*} [Group N] [TopologicalSpace N] [IsTopologicalGroup N] [LocallyCompactSpace N]
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  (φ : G →* MulAut N) [ContinuousAction φ]

/-- If `N` is unimodular and `G` is compact, then `N ⋊[φ] G` is unimodular. -/
theorem modularCharacter_eq_one_of_compactSpace_right
    (hN : ∀ n : N, Measure.modularCharacter n = 1) (x : N ⋊[φ] G) :
    Measure.modularCharacter x = 1 := by
  borelize N
  rw [modularCharacter_eq φ x, hN x.left, mulEquivHaarChar_eq_one_of_compactSpace_right φ x.right,
    modularCharacter_eq_one_of_compactSpace x.right, mul_one, mul_one]

/-- Any regular left Haar measure on `N ⋊[φ] G` is right-invariant whenever `N` is unimodular and
`G` is compact. -/
theorem isMulRightInvariant_of_compactSpace_right
    [MeasurableSpace (N ⋊[φ] G)] [BorelSpace (N ⋊[φ] G)]
    (μ : Measure (N ⋊[φ] G)) [μ.IsHaarMeasure] [μ.Regular]
    (hN : ∀ n : N, Measure.modularCharacter n = 1) : μ.IsMulRightInvariant :=
  (isMulRightInvariant_iff_modularCharacter_eq_one μ).mpr
    (modularCharacter_eq_one_of_compactSpace_right φ hN)

end CompactRight

/-! ### 6. Concrete Non-Abelian Unimodular and Non-Unimodular Semidirect Witnesses -/

section Witnesses

/-- Reflection twisting action `Multiplicative (ZMod 2) →* MulAut (Multiplicative ℝ)` where the
generator acts on `ℝ` by `x ↦ -x`. -/
def realReflectionAction : Multiplicative (ZMod 2) →* MulAut (Multiplicative ℝ) where
  toFun g := if Multiplicative.toAdd g = 0 then 1 else MulEquiv.inv (Multiplicative ℝ)
  map_one' := rfl
  map_mul' a b := by
    ext x
    rcases (by decide : ∀ u : ZMod 2, u = 0 ∨ u = 1) (Multiplicative.toAdd a) with ha | ha <;>
      rcases (by decide : ∀ u : ZMod 2, u = 0 ∨ u = 1) (Multiplicative.toAdd b) with hb | hb <;>
      simp [toAdd_mul, ha, hb]
    have h11 : (1 : ZMod 2) + 1 = 0 := by decide
    simp [h11]

/-- Definitional unfolding of `realReflectionAction`. -/
theorem realReflectionAction_def (g : Multiplicative (ZMod 2)) :
    realReflectionAction g =
      if Multiplicative.toAdd g = 0 then 1 else MulEquiv.inv (Multiplicative ℝ) := by rfl

@[simp, grind =] theorem realReflectionAction_ofAdd_one (x : Multiplicative ℝ) :
    realReflectionAction (Multiplicative.ofAdd (1 : ZMod 2)) x = x⁻¹ := by
  have h10 : (1 : ZMod 2) ≠ 0 := by decide
  rw [realReflectionAction_def, toAdd_ofAdd, ite_eq_right_iff.mpr fun h ↦ False.elim (h10 h)]; rfl

/-- Joint continuity of `realReflectionAction` on `Multiplicative (ZMod 2) × Multiplicative ℝ`. -/
instance instContinuousActionRealReflectionAction : ContinuousAction realReflectionAction :=
  continuousAction_of_discreteTopology_left fun g ↦ by
    rw [realReflectionAction_def]; split_ifs; exacts [continuous_id, continuous_inv]

/-- One-dimensional Euclidean reflection motion group `ℝ ⋊ (ℤ / 2ℤ)`. -/
abbrev RealReflectionGroup : Type :=
  Multiplicative ℝ ⋊[realReflectionAction] Multiplicative (ZMod 2)

/-- `RealReflectionGroup` is non-abelian. -/
theorem exists_mul_ne_comm_realReflectionGroup :
    ∃ x y : RealReflectionGroup, x * y ≠ y * x := by
  refine ⟨inl (Multiplicative.ofAdd (1 : ℝ)), inr (Multiplicative.ofAdd (1 : ZMod 2)), fun h ↦ ?_⟩
  have hl := congrArg (Multiplicative.toAdd ∘ SemidirectProduct.left) h
  simp only [Function.comp_apply, mul_left, left_inl, right_inl, map_one, left_inr, mul_one,
    right_inr, realReflectionAction_ofAdd_one, one_mul, toAdd_inv, toAdd_ofAdd] at hl
  linarith

/-- `RealReflectionGroup` is unimodular (`Measure.modularCharacter x = 1`). -/
@[grind =] theorem modularCharacter_realReflectionGroup (x : RealReflectionGroup) :
    Measure.modularCharacter x = 1 :=
  modularCharacter_eq_one_of_compactSpace_right realReflectionAction
    modularCharacter_eq_one_of_commGroup x

/-- Continuous additive automorphism `x ↦ 2^k * x` of `ℝ` for `k : ℤ`. -/
noncomputable def dyadicScaleContinuousAddEquiv (k : ℤ) : ℝ ≃ₜ+ ℝ where
  toFun x := (2 : ℝ) ^ k * x
  invFun x := (2 : ℝ) ^ (-k) * x
  left_inv x := by
    dsimp only; rw [← mul_assoc, ← zpow_add₀ two_ne_zero, neg_add_cancel, zpow_zero, one_mul]
  right_inv x := by
    dsimp only; rw [← mul_assoc, ← zpow_add₀ two_ne_zero, add_neg_cancel, zpow_zero, one_mul]
  map_add' x y := mul_add ((2 : ℝ) ^ k) x y
  continuous_toFun := continuous_const.mul continuous_id
  continuous_invFun := continuous_const.mul continuous_id

/-- Dyadic dilation twisting action `Multiplicative ℤ →* MulAut (Multiplicative ℝ)` sending `k` to
`x ↦ 2^k * x` on additive `ℝ`. -/
noncomputable def dyadicAffineAction : Multiplicative ℤ →* MulAut (Multiplicative ℝ) where
  toFun k := (dyadicScaleContinuousAddEquiv (Multiplicative.toAdd k)).toAddEquiv.toMultiplicative
  map_one' := by
    ext x; change Multiplicative.ofAdd ((2 : ℝ) ^ (0 : ℤ) * Multiplicative.toAdd x) = x; simp
  map_mul' a b := by
    ext x
    change Multiplicative.ofAdd ((2 : ℝ) ^ (Multiplicative.toAdd a + Multiplicative.toAdd b) *
      Multiplicative.toAdd x) =
      Multiplicative.ofAdd ((2 : ℝ) ^ Multiplicative.toAdd a *
        ((2 : ℝ) ^ Multiplicative.toAdd b * Multiplicative.toAdd x))
    rw [zpow_add₀ two_ne_zero, mul_assoc]

/-- Definitional unfolding of `dyadicAffineAction`. -/
theorem dyadicAffineAction_def (k : Multiplicative ℤ) :
    dyadicAffineAction k =
      (dyadicScaleContinuousAddEquiv (Multiplicative.toAdd k)).toAddEquiv.toMultiplicative := by
  rfl

@[simp, grind =] theorem toAdd_dyadicAffineAction_apply (k : Multiplicative ℤ)
    (x : Multiplicative ℝ) :
    Multiplicative.toAdd (dyadicAffineAction k x) =
      (2 : ℝ) ^ Multiplicative.toAdd k * Multiplicative.toAdd x := by rfl

/-- Joint continuity of `dyadicAffineAction` on discrete `Multiplicative ℤ` times Euclidean
`Multiplicative ℝ`. -/
instance instContinuousActionDyadicAffineAction : ContinuousAction dyadicAffineAction :=
  continuousAction_of_discreteTopology_left fun k ↦
    (dyadicScaleContinuousAddEquiv (Multiplicative.toAdd k)).continuous

/-- Dyadic `ax + b` group `ℝ ⋊_2 ℤ`. -/
abbrev DyadicAffineGroup : Type :=
  Multiplicative ℝ ⋊[dyadicAffineAction] Multiplicative ℤ

/-- Haar scaling factor of `dyadicAffineAction k` on `Multiplicative ℝ` equals `2 ^ toAdd k`. -/
@[simp, grind =] theorem mulEquivHaarChar_dyadicAffineAction (k : Multiplicative ℤ) :
    mulEquivHaarChar (continuousMulEquivOfContinuousAction dyadicAffineAction k) =
      (2 : ℝ≥0) ^ Multiplicative.toAdd k := by
  let A := dyadicScaleContinuousAddEquiv (Multiplicative.toAdd k)
  let φk := continuousMulEquivOfContinuousAction dyadicAffineAction k
  let μR : Measure ℝ := volume
  let μM : Measure (Multiplicative ℝ) := μR
  have : μM.IsHaarMeasure := TauCeti.instIsHaarMeasureMultiplicative μR
  have : μM.Regular := (inferInstance : μR.Regular)
  have h1 := measure_preimage_mulEquiv μM φk (Set.Ioo (Multiplicative.ofAdd (0 : ℝ))
    (Multiplicative.ofAdd (1 : ℝ)))
  have h2 := measure_preimage_addEquiv μR A (Set.Ioo (0 : ℝ) 1)
  have hsame : μM (φk ⁻¹' Set.Ioo (Multiplicative.ofAdd (0 : ℝ)) (Multiplicative.ofAdd (1 : ℝ))) =
      μR (A ⁻¹' Set.Ioo (0 : ℝ) 1) := rfl
  have hIoo : μM (Set.Ioo (Multiplicative.ofAdd (0 : ℝ)) (Multiplicative.ofAdd (1 : ℝ))) =
      μR (Set.Ioo (0 : ℝ) 1) := rfl
  rw [h1, h2, hIoo, Real.volume_Ioo, sub_zero, ENNReal.ofReal_one, ENNReal.smul_def, smul_eq_mul,
    mul_one, ENNReal.smul_def, smul_eq_mul, mul_one] at hsame
  rw [inv_injective (ENNReal.coe_injective hsame), addEquivAddHaarChar_continuousAddEquiv_real A]
  change ‖(2 : ℝ) ^ Multiplicative.toAdd k * 1‖₊ = (2 : ℝ≥0) ^ Multiplicative.toAdd k
  rw [mul_one, nnNorm_zpow]; congr 1; ext; norm_num

/-- Exact modular character of the dyadic affine group: `Δ(x, k) = 2^k`. -/
@[grind =] theorem modularCharacter_dyadicAffineGroup (x : DyadicAffineGroup) :
    Measure.modularCharacter x = (2 : ℝ≥0) ^ Multiplicative.toAdd x.right := by
  rw [modularCharacter_eq dyadicAffineAction x, modularCharacter_eq_one_of_commGroup x.left,
    modularCharacter_eq_one_of_commGroup x.right, mulEquivHaarChar_dyadicAffineAction,
    one_mul, mul_one]

/-- `DyadicAffineGroup` is non-abelian and not unimodular (`Δ(0, 1) = 2 ≠ 1`). -/
theorem nonabelian_and_not_unimodular_dyadicAffineGroup :
    (∃ x y : DyadicAffineGroup, x * y ≠ y * x) ∧
      Measure.modularCharacter (inr (Multiplicative.ofAdd (1 : ℤ)) : DyadicAffineGroup) = 2 ∧
      Measure.modularCharacter (inr (Multiplicative.ofAdd (1 : ℤ)) : DyadicAffineGroup) ≠ 1 := by
  refine ⟨⟨inl (Multiplicative.ofAdd (1 : ℝ)), inr (Multiplicative.ofAdd (1 : ℤ)), fun h ↦ ?_⟩,
    by rw [modularCharacter_dyadicAffineGroup]; simp,
    by rw [modularCharacter_dyadicAffineGroup]; simp⟩
  have hl := congrArg (Multiplicative.toAdd ∘ SemidirectProduct.left) h
  simp only [Function.comp_apply, mul_left, left_inl, right_inl, map_one, left_inr, mul_one,
    right_inr, toAdd_dyadicAffineAction_apply, one_mul, toAdd_ofAdd, zpow_one] at hl
  linarith

end Witnesses

end SemidirectProduct
