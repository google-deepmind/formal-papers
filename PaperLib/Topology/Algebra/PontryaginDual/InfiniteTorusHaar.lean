/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.MeasureTheory.Group.Circle
public import Mathlib.Probability.ProductMeasure
public import PaperLib.Topology.Algebra.PontryaginDual.CompactAbelian
public import TauCeti.Analysis.Fourier.AddCircle
public import TauCeti.RepresentationTheory.Compact.RegularRepresentation

/-!
# Haar Measure on Infinite Product Tori, Circle Parametrization, and $L^2$ Translation

This module connects the normalized Haar probability measure `TauCeti.haarProb` on `Circle` and
countable product tori `ι → Circle` with Mathlib's additive circle measure `AddCircle.haarAddCircle`
and Kolmogorov product measure `MeasureTheory.Measure.infinitePi`, and establishes the action of
TauCeti's left regular representation `TauCeti.leftRegularLp` on Pontryagin characters and Fourier
coefficients:

1. **Circle identification and Haar pushforward**: the topological group isomorphism
   `PontryaginDual.circleAddEquiv` between `Multiplicative (AddCircle (1 : ℝ))` and `Circle` via
   `AddCircle.toCircle` ($t \mapsto \exp(2\pi i t)$), together with the pushforward identity
   `Measure.map AddCircle.toCircle (AddCircle.haarAddCircle (T := 1)) = TauCeti.haarProb Circle`
   (`PontryaginDual.map_toCircle_haarAddCircle`) and the $[t_0, t_0 + 1]$ interval-integral
   formula (`PontryaginDual.integral_haarProb_circle_eq_intervalIntegral`).
2. **Countable product torus Haar measure**: left-invariance of the infinite product probability
   measure `MeasureTheory.Measure.infinitePi (fun _ : ι ↦ TauCeti.haarProb Circle)`, equality with
   `TauCeti.haarProb (ι → Circle)` for `[Countable ι]` (`PontryaginDual.haarProb_pi_eq_infinitePi`),
   cylinder-box product formulas (`PontryaginDual.haarProb_pi_cylinder`), and finite-marginal and
   `AddCircle 1` pushforward identities.
3. **Pontryagin characters under `TauCeti.leftRegularLp`**: the $L^2$ inner-product characterization
   of Fourier coefficients (`PontryaginDual.inner_toLp_eq_fourierCoeff`), the eigenvalue relation of
   `TauCeti.leftRegularLp ℂ G` on Pontryagin characters (`PontryaginDual.leftRegularLp_toLp`), and
   Fourier-coefficient equivariance (`PontryaginDual.leftRegularLp_fourierCoeff`).

All results are proved under standard Lean axioms.

## Main definitions

- `PontryaginDual.circleAddEquiv`: topological group isomorphism
  `Multiplicative (AddCircle (1 : ℝ)) ≃ₜ* Circle`.

## Main results

- `PontryaginDual.map_toCircle_haarAddCircle`, `PontryaginDual.measurePreserving_toCircle`,
  `PontryaginDual.integral_haarProb_circle_eq_haarAddCircle`,
  `PontryaginDual.integral_haarProb_circle_eq_intervalIntegral`: Haar pushforward and period-one
  interval-integral formulas on `Circle`.
- `PontryaginDual.isMulLeftInvariant_infinitePi_haarProb`,
  `PontryaginDual.haarProb_pi_eq_infinitePi`, `PontryaginDual.haarProb_pi_cylinder`,
  `PontryaginDual.haarProb_pi_pi_univ`, `PontryaginDual.measurePreserving_eval_haarProb_pi`,
  `PontryaginDual.haarProb_pi_map_restrict`, `PontryaginDual.haarProb_pi_eq_pi`: identification of
  `TauCeti.haarProb (ι → Circle)` with Kolmogorov infinite product measure and finite marginals.
- `PontryaginDual.inner_toLp_eq_fourierCoeff`, `PontryaginDual.leftRegularLp_toLp`,
  `PontryaginDual.leftRegularLp_fourierCoeff`: character eigenvalues and Fourier-coefficient
  equivariance of `TauCeti.leftRegularLp ℂ G` on compact abelian groups.

## References

- G. B. Folland, *A Course in Abstract Harmonic Analysis*, 2nd ed., CRC Press, 2016,
  `doi:10.1201/b19172`, `ISBN 978-1-4987-2713-6`.
- E. Hewitt and K. A. Ross, *Abstract Harmonic Analysis*, Grundlehren der mathematischen
  Wissenschaften, Springer, 1963, `doi:10.1007/978-3-662-40409-6`, `ISBN 978-3-662-39358-1`.
- V. I. Bogachev, *Measure Theory. Vol. I, II*, Springer-Verlag, Berlin, 2007,
  `doi:10.1007/978-3-540-34514-5`, `ISBN 978-3-540-34513-8`.
* A. P. Sowa, J. Fransson, *Solving the Bose-Hubbard model in new ways*, arXiv:2106.09324 (2021)
  (source licensed under CC BY 4.0).

## Tags

Haar measure, infinite product torus, circle parametrization, Pontryagin dual, left translation
-/

public section

noncomputable section

open Filter MeasureTheory MeasureTheory.Measure Set Topology
open scoped ENNReal InnerProductSpace Real

namespace PontryaginDual

/-! ### 1. Circle Identification and Normalized Haar Pushforward -/

section CircleParametrization

/-- Topological group isomorphism
$\mathrm{Multiplicative}\,(\mathbb{R}/\mathbb{Z}) \simeq_{\mathrm{top}} \mathbb{T}$ induced by
$t \mapsto \exp(2\pi i t)$. -/
def circleAddEquiv : Multiplicative (AddCircle (1 : ℝ)) ≃ₜ* Circle where
  toFun x := AddCircle.toCircle (Multiplicative.toAdd x)
  invFun z :=
    Multiplicative.ofAdd ((AddCircle.homeomorphCircle (T := (1 : ℝ)) one_ne_zero).symm z)
  left_inv x := by
    change Multiplicative.ofAdd
      ((AddCircle.homeomorphCircle (T := (1 : ℝ)) one_ne_zero).symm
        (AddCircle.toCircle (Multiplicative.toAdd x))) = x
    rw [← AddCircle.homeomorphCircle_apply one_ne_zero]
    simp
  right_inv z := by
    change AddCircle.toCircle
      ((AddCircle.homeomorphCircle (T := (1 : ℝ)) one_ne_zero).symm z) = z
    rw [← AddCircle.homeomorphCircle_apply one_ne_zero]
    simp
  map_mul' x y := by rw [toAdd_mul, AddCircle.toCircle_add]
  continuous_toFun := AddCircle.continuous_toCircle
  continuous_invFun := (AddCircle.homeomorphCircle (T := (1 : ℝ)) one_ne_zero).symm.continuous

/-- Definitional formula for `PontryaginDual.circleAddEquiv` as a function. -/
theorem circleAddEquiv_def :
    (circleAddEquiv : Multiplicative (AddCircle (1 : ℝ)) → Circle) =
      fun x ↦ AddCircle.toCircle (Multiplicative.toAdd x) := by
  rfl

/-- Evaluation of `PontryaginDual.circleAddEquiv` at an element of
`Multiplicative (AddCircle (1 : ℝ))`. -/
@[simp, grind =]
theorem circleAddEquiv_apply (x : Multiplicative (AddCircle (1 : ℝ))) :
    circleAddEquiv x = AddCircle.toCircle (Multiplicative.toAdd x) := by
  rfl

/-- Applying `AddCircle.toCircle` to the underlying additive circle element of
`circleAddEquiv.symm z` recovers `z`. -/
@[simp, grind =]
theorem toCircle_circleAddEquiv_symm (z : Circle) :
    AddCircle.toCircle (Multiplicative.toAdd (circleAddEquiv.symm z)) = z := by
  exact circleAddEquiv.apply_symm_apply z

/-- Explicit inverse formula for `PontryaginDual.circleAddEquiv.symm`. -/
theorem circleAddEquiv_symm_apply (z : Circle) :
    circleAddEquiv.symm z =
      Multiplicative.ofAdd ((AddCircle.homeomorphCircle (T := (1 : ℝ)) one_ne_zero).symm z) := by
  rfl

/-- Pushing forward the normalized additive Haar measure `AddCircle.haarAddCircle (T := 1)`
along `AddCircle.toCircle` yields `TauCeti.haarProb Circle`. -/
theorem map_toCircle_haarAddCircle :
    Measure.map (AddCircle.toCircle (T := (1 : ℝ))) (AddCircle.haarAddCircle (T := 1)) =
      TauCeti.haarProb Circle := by
  let μ : Measure Circle :=
    Measure.map (AddCircle.toCircle (T := (1 : ℝ))) (AddCircle.haarAddCircle (T := 1))
  have hmeas : Measurable (AddCircle.toCircle (T := (1 : ℝ))) :=
    AddCircle.continuous_toCircle.measurable
  have hleft : μ.IsMulLeftInvariant := by
    refine ⟨fun z ↦ ?_⟩
    obtain ⟨x, rfl⟩ := (AddCircle.homeomorphCircle (T := (1 : ℝ)) one_ne_zero).surjective z
    rw [AddCircle.homeomorphCircle_apply]
    have hcomp :
        (fun w : Circle ↦ AddCircle.toCircle x * w) ∘ AddCircle.toCircle (T := (1 : ℝ)) =
          AddCircle.toCircle (T := (1 : ℝ)) ∘ (fun y : AddCircle (1 : ℝ) ↦ x + y) := by
      funext y
      exact (AddCircle.toCircle_add x y).symm
    change Measure.map (fun w : Circle ↦ AddCircle.toCircle x * w)
        (Measure.map (AddCircle.toCircle (T := (1 : ℝ))) (AddCircle.haarAddCircle (T := 1))) =
      Measure.map (AddCircle.toCircle (T := (1 : ℝ))) (AddCircle.haarAddCircle (T := 1))
    rw [Measure.map_map (continuous_const_mul _).measurable hmeas, hcomp,
      ← Measure.map_map hmeas (continuous_const_add x).measurable,
      MeasureTheory.map_add_left_eq_self]
  refine Measure.isMulLeftInvariant_eq_of_measure_univ_eq μ (TauCeti.haarProb Circle) ?_
  rw [Measure.map_apply hmeas MeasurableSet.univ, preimage_univ, measure_univ, measure_univ]

/-- `AddCircle.toCircle` is measure-preserving from `(AddCircle (1 : ℝ), AddCircle.haarAddCircle)`
to `(Circle, TauCeti.haarProb Circle)`. -/
theorem measurePreserving_toCircle :
    MeasurePreserving (AddCircle.toCircle (T := (1 : ℝ))) (AddCircle.haarAddCircle (T := 1))
      (TauCeti.haarProb Circle) :=
  ⟨AddCircle.continuous_toCircle.measurable, map_toCircle_haarAddCircle⟩

private lemma measurableEmbedding_toCircle :
    MeasurableEmbedding (AddCircle.toCircle (T := (1 : ℝ))) := by
  let hhomeo := AddCircle.homeomorphCircle (T := (1 : ℝ)) one_ne_zero
  have heq : (AddCircle.toCircle (T := (1 : ℝ))) = ⇑hhomeo.toMeasurableEquiv := by
    funext t
    simpa [hhomeo] using (AddCircle.homeomorphCircle_apply one_ne_zero t).symm
  rw [heq]
  exact hhomeo.toMeasurableEquiv.measurableEmbedding

/-- Pushing forward `TauCeti.haarProb Circle` along the inverse parametrization
`circleAddEquiv.symm` recovers `AddCircle.haarAddCircle (T := 1)`. -/
theorem map_toCircle_symm_haarProb :
    Measure.map (fun z : Circle ↦ Multiplicative.toAdd (circleAddEquiv.symm z))
        (TauCeti.haarProb Circle) =
      AddCircle.haarAddCircle (T := 1) := by
  rw [← map_toCircle_haarAddCircle, Measure.map_map]
  · have hid : (fun z : Circle ↦ Multiplicative.toAdd (circleAddEquiv.symm z)) ∘
        (AddCircle.toCircle (T := (1 : ℝ))) = id := by
      funext t
      exact Multiplicative.toAdd.injective (circleAddEquiv.left_inv (Multiplicative.ofAdd t))
    rw [hid, Measure.map_id]
  · exact (AddCircle.homeomorphCircle (T := (1 : ℝ)) one_ne_zero).symm.continuous.measurable
  · exact AddCircle.continuous_toCircle.measurable

/-- Bochner integration against `TauCeti.haarProb Circle` reduces to integration against
`AddCircle.haarAddCircle (T := 1)` via `AddCircle.toCircle`, for arbitrary integrands. -/
theorem integral_haarProb_circle_eq_haarAddCircle {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (f : Circle → E) :
    ∫ z : Circle, f z ∂TauCeti.haarProb Circle =
      ∫ t : AddCircle (1 : ℝ), f (AddCircle.toCircle t) ∂AddCircle.haarAddCircle := by
  rw [← map_toCircle_haarAddCircle, measurableEmbedding_toCircle.integral_map]

/-- Lebesgue lower integration against `TauCeti.haarProb Circle` reduces to integration against
`AddCircle.haarAddCircle (T := 1)` via `AddCircle.toCircle`. -/
theorem lintegral_haarProb_circle_eq_haarAddCircle (f : Circle → ℝ≥0∞) :
    ∫⁻ z : Circle, f z ∂TauCeti.haarProb Circle =
      ∫⁻ t : AddCircle (1 : ℝ), f (AddCircle.toCircle t) ∂AddCircle.haarAddCircle := by
  rw [← map_toCircle_haarAddCircle, measurableEmbedding_toCircle.lintegral_map]

/-- Circle-parameter interval integral formula for `TauCeti.haarProb Circle` over any period-one
interval `[t₀, t₀ + 1]`. -/
theorem integral_haarProb_circle_eq_intervalIntegral {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (f : Circle → E) (t₀ : ℝ) :
    ∫ z : Circle, f z ∂TauCeti.haarProb Circle =
      ∫ t in t₀..t₀ + 1, f (Circle.exp (2 * Real.pi * t)) := by
  rw [integral_haarProb_circle_eq_haarAddCircle]
  have h1 : (∫ t : AddCircle (1 : ℝ), f (AddCircle.toCircle t) ∂AddCircle.haarAddCircle) =
      ∫ t : AddCircle (1 : ℝ), f (AddCircle.toCircle t) := by
    rw [AddCircle.integral_haarAddCircle, inv_one, one_smul]
  rw [h1, ← AddCircle.intervalIntegral_preimage 1 t₀]
  refine intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall fun t _ ↦ ?_)
  rw [AddCircle.toCircle_apply_mk, div_one]

end CircleParametrization

/-! ### 2. Infinite Product Torus Haar Measure -/

section InfiniteTorusHaar

/-- The infinite product measure `Measure.infinitePi (fun _ : ι ↦ TauCeti.haarProb Circle)` is
left-invariant under coordinatewise multiplication on `ι → Circle` for arbitrary index types `ι`. -/
theorem isMulLeftInvariant_infinitePi_haarProb (ι : Type*) :
    (Measure.infinitePi (fun _ : ι ↦ TauCeti.haarProb Circle)).IsMulLeftInvariant := by
  refine ⟨fun g ↦ ?_⟩
  refine Measure.eq_infinitePi (fun _ : ι ↦ TauCeti.haarProb Circle) fun s t ht ↦ ?_
  have hmul_meas : Measurable (fun z : ι → Circle ↦ g * z) :=
    measurable_pi_iff.mpr fun i ↦
      (continuous_const_mul (g i)).measurable.comp (measurable_pi_apply i)
  have hpre : (fun z : ι → Circle ↦ g * z) ⁻¹' Set.pi (s : Set ι) t =
      Set.pi (s : Set ι) fun i ↦ (fun w : Circle ↦ g i * w) ⁻¹' t i := by
    ext z; simp
  rw [Measure.map_apply hmul_meas (.pi s.countable_toSet ht), hpre,
    Measure.infinitePi_pi _ fun i hi ↦ (continuous_const_mul (g i)).measurable (ht i hi)]
  refine Finset.prod_congr rfl fun i hi ↦ ?_
  rw [← Measure.map_apply (continuous_const_mul (g i)).measurable (ht i hi),
    MeasureTheory.map_mul_left_eq_self]

section CountableIndex

variable {ι : Type*} [Countable ι]

/-- On a countable product torus `ι → Circle`, the normalized Haar probability measure coincides
with the infinite product measure `Measure.infinitePi (fun _ : ι ↦ TauCeti.haarProb Circle)`. -/
theorem haarProb_pi_eq_infinitePi :
    TauCeti.haarProb (ι → Circle) =
      Measure.infinitePi (fun _ : ι ↦ TauCeti.haarProb Circle) := by
  let μpi : Measure (ι → Circle) := Measure.infinitePi (fun _ : ι ↦ TauCeti.haarProb Circle)
  have : μpi.IsMulLeftInvariant := isMulLeftInvariant_infinitePi_haarProb ι
  exact (Measure.isMulLeftInvariant_eq_of_measure_univ_eq μpi (TauCeti.haarProb (ι → Circle))
    (by rw [measure_univ, measure_univ])).symm

/-- Cylinder-box factorization formula for `TauCeti.haarProb (ι → Circle)` on measurable sets
indexed by a finite subset `s : Finset ι`. -/
theorem haarProb_pi_cylinder {s : Finset ι} {t : (i : ι) → Set Circle}
    (ht : ∀ i ∈ s, MeasurableSet (t i)) :
    TauCeti.haarProb (ι → Circle) (Set.pi (s : Set ι) t) =
      ∏ i ∈ s, TauCeti.haarProb Circle (t i) := by
  rw [haarProb_pi_eq_infinitePi]
  exact Measure.infinitePi_pi _ ht

/-- Countable full-product box formula for `TauCeti.haarProb (ι → Circle)`. -/
theorem haarProb_pi_pi_univ {t : (i : ι) → Set Circle} (ht : ∀ i : ι, MeasurableSet (t i)) :
    TauCeti.haarProb (ι → Circle) (Set.univ.pi t) = ∏' i : ι, TauCeti.haarProb Circle (t i) := by
  rw [haarProb_pi_eq_infinitePi]
  exact Measure.infinitePi_pi_univ _ ht

/-- Coordinate evaluation `fun z : ι → Circle ↦ z i` is measure-preserving from
`TauCeti.haarProb (ι → Circle)` to `TauCeti.haarProb Circle`. -/
theorem measurePreserving_eval_haarProb_pi (i : ι) :
    MeasurePreserving (Function.eval i) (TauCeti.haarProb (ι → Circle))
      (TauCeti.haarProb Circle) := by
  rw [haarProb_pi_eq_infinitePi]
  exact measurePreserving_eval_infinitePi _ i

/-- Marginal of `TauCeti.haarProb (ι → Circle)` under restriction `s.restrict` to a finite set
`s : Finset ι`. -/
theorem haarProb_pi_map_restrict (s : Finset ι) :
    (TauCeti.haarProb (ι → Circle)).map s.restrict =
      Measure.pi (fun _ : s ↦ TauCeti.haarProb Circle) := by
  rw [haarProb_pi_eq_infinitePi]
  exact Measure.infinitePi_map_restrict _

/-- Integration of a function depending only on a finite coordinate subset `s : Finset ι` reduces
to finite-product Haar integration. -/
theorem integral_restrict_haarProb_pi {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {s : Finset ι} {f : (s → Circle) → E}
    (hf : AEStronglyMeasurable f (Measure.pi fun _ : s ↦ TauCeti.haarProb Circle)) :
    ∫ z : ι → Circle, f (s.restrict z) ∂TauCeti.haarProb (ι → Circle) =
      ∫ w : s → Circle, f w ∂Measure.pi (fun _ : s ↦ TauCeti.haarProb Circle) := by
  rw [haarProb_pi_eq_infinitePi]
  exact integral_restrict_infinitePi _ hf

/-- Pushing forward the infinite product of `AddCircle.haarAddCircle (T := 1)` along the
coordinatewise map `AddCircle.toCircle` yields `TauCeti.haarProb (ι → Circle)`. -/
theorem map_pi_toCircle_infinitePi_haarAddCircle :
    Measure.map (fun x : ι → AddCircle (1 : ℝ) ↦ fun i ↦ AddCircle.toCircle (x i))
        (Measure.infinitePi (fun _ : ι ↦ AddCircle.haarAddCircle (T := 1))) =
      TauCeti.haarProb (ι → Circle) := by
  rw [Measure.infinitePi_map_pi _ fun _ ↦ AddCircle.continuous_toCircle.measurable,
    haarProb_pi_eq_infinitePi]
  simp_rw [map_toCircle_haarAddCircle]

end CountableIndex

/-- On any finite index type `ι`, `TauCeti.haarProb (ι → Circle)` agrees with `Measure.pi`. -/
theorem haarProb_pi_eq_pi {ι : Type*} [Fintype ι] :
    TauCeti.haarProb (ι → Circle) = Measure.pi (fun _ : ι ↦ TauCeti.haarProb Circle) := by
  rw [haarProb_pi_eq_infinitePi, Measure.infinitePi_eq_pi]

end InfiniteTorusHaar

/-! ### 3. Pontryagin Characters under `TauCeti.leftRegularLp` -/

section LeftRegularLp

variable {G : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G]

/-- The $L^2$ inner product of `toLp χ` against `F` equals the Fourier coefficient
`fourierCoeff (F : G → ℂ) χ`. -/
theorem inner_toLp_eq_fourierCoeff (F : Lp ℂ 2 (TauCeti.haarProb G)) (χ : PontryaginDual G) :
    ⟪toLp χ, F⟫_ℂ = fourierCoeff (F : G → ℂ) χ := by
  rw [← coe_hilbertBasis, ← HilbertBasis.repr_apply_apply, hilbertBasis_repr_apply]

/-- A continuous character $\chi \in \widehat{G}$ is an eigenvector of `TauCeti.leftRegularLp ℂ G a`
with eigenvalue $\overline{\chi(a)}$:
`TauCeti.leftRegularLp ℂ G a (toLp χ) = (star (χ a : ℂ)) • toLp χ`. -/
theorem leftRegularLp_toLp (a : G) (χ : PontryaginDual G) :
    TauCeti.leftRegularLp ℂ G a (toLp χ) = (star (χ a : ℂ)) • toLp χ := by
  refine Lp.ext ?_
  have hsmul : (((star (χ a : ℂ)) • toLp χ : Lp ℂ 2 (TauCeti.haarProb G)) : G → ℂ) =ᵐ[
      TauCeti.haarProb G] fun g ↦ star (χ a : ℂ) * (toLp χ : G → ℂ) g :=
    Lp.coeFn_smul (star (χ a : ℂ)) (toLp χ)
  have hcomp : (fun g : G ↦ (toLp χ : G → ℂ) (a⁻¹ * g)) =ᵐ[TauCeti.haarProb G]
      fun g ↦ (χ (a⁻¹ * g) : ℂ) :=
    (measurePreserving_mul_left (TauCeti.haarProb G) a⁻¹).quasiMeasurePreserving.ae_eq_comp
      (coeFn_toLp χ)
  filter_upwards [TauCeti.coeFn_leftRegularLp (𝕜 := ℂ) a (toLp χ), hcomp, hsmul, coeFn_toLp χ]
    with g h₁ h₂ h₃ h₄
  rw [h₁, h₂, h₃, h₄, MulHomClass.map_mul χ a⁻¹ g, Circle.coe_mul, map_inv, Circle.coe_inv_eq_conj]
  rfl

/-- Fourier coefficients of `TauCeti.leftRegularLp ℂ G a F` satisfy
`fourierCoeff (TauCeti.leftRegularLp ℂ G a F : G → ℂ) χ = star (χ a : ℂ) * fourierCoeff F χ`. -/
theorem leftRegularLp_fourierCoeff (a : G) (F : Lp ℂ 2 (TauCeti.haarProb G))
    (χ : PontryaginDual G) :
    fourierCoeff (TauCeti.leftRegularLp ℂ G a F : G → ℂ) χ =
      star (χ a : ℂ) * fourierCoeff (F : G → ℂ) χ := by
  rw [← inner_toLp_eq_fourierCoeff, (TauCeti.isUnitary_leftRegularLp ℂ G).inner_map_right,
    leftRegularLp_toLp a⁻¹ χ, inner_smul_left, inner_toLp_eq_fourierCoeff, map_inv,
    Circle.coe_inv_eq_conj]
  simp

end LeftRegularLp

end PontryaginDual

end
