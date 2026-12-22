module

public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import TauCeti.MeasureTheory.Function.Lp.Order

/-!
# Köthe Function Spaces, the Fatou Property, and Riesz–Fischer Convergence

Over a measure space $(\Omega, \Sigma, \mu)$ with $L^0(\mu)$ (`Ω →ₘ[μ] ℝ`), this module develops:
1. **Köthe and Banach function spaces**: `KoetheFunctionSpace μ X`, `IsBanachFunctionSpace μ X`,
   and the Fatou / isometric Fatou properties (`HasFatouProperty`, `HasIsometricFatouProperty`).
2. **Order-ideal, indicator, and countable-infimum calculus**: Riesz homomorphism laws, ideal
   preimages (`ofAbsLe`), measurable-set indicator projections (`indicator`), canonical embeddings
   (`constOne`, `const`, `indicatorConst`, `ofLpTop`, `ofSimpleFunc`), and countable infima
   (`seqInf`, `seqInfOfNonneg`).
3. **Riesz–Fischer convergence and $L^p(\mu)$ instances**: $1$-Lipschitz lattice maps, closedness
   of the positive cone, $\mu$-a.e. series summability/representation, $\mu$-a.e. convergent
   subsequence extraction, and canonical `Lp ℝ p μ` instances with concrete witnesses.

## Main declarations

- `KoetheFunctionSpace`, `IsBanachFunctionSpace`, `HasFatouProperty`, `HasIsometricFatouProperty`,
  `HasIsometricFatouProperty.toHasFatouProperty`, `HasIsometricFatouProperty.norm_le_ciSup`,
  `HasIsometricFatouProperty.norm_eq_ciSup_of_nonneg`.
- `KoetheFunctionSpace`: `ofAbsLe`, `indicator`, `constOne`, `const`, `indicatorConst`, `ofLpTop`,
  `ofSimpleFunc`, `seqInf`, `seqInfOfNonneg`, `lipschitzWith_neg_sup_zero`, `lipschitzWith_abs`,
  `isClosed_nonneg`, `ae_summable_norm_toAEEqFun`, `ae_toAEEqFun_tsum`, `abs_toAEEqFun_tsum_le`,
  `exists_subseq_ae_tendsto_of_tendsto`.
- `Lp.instKoetheFunctionSpace`, `KoetheFunctionSpace.toAEEqFun_lp`,
  `Lp.instHasIsometricFatouProperty`, `Lp.instIsBanachFunctionSpaceTop`,
  `Lp.instIsBanachFunctionSpaceOfIsFiniteMeasure`,
  `nontrivial_and_isBanachFunctionSpace_lp_two_Icc`, `not_isBanachFunctionSpace_lp_one_real`.

## References

* Roger Arnau, Jose M. Calabuig, Ezgi Erdoğan, Enrique A. Sánchez Pérez, *Lattice Lipschitz
  superposition operators on Banach function spaces*, arXiv:2406.03895 (2024) (source licensed
  under CC BY 4.0).
-/

public noncomputable section

open Filter Set
open scoped ENNReal NNReal Topology

namespace MeasureTheory

/-! ### Köthe Function Spaces, Banach Function Spaces, and Fatou Properties -/

/-- A *Köthe function space* over `(Ω, μ)` is a real Banach lattice `X` equipped with an injective
linear embedding `toAEEqFun : X →ₗ[ℝ] (Ω →ₘ[μ] ℝ)` whose lattice order coincides with the `μ`-a.e.
order and whose range is a solid order ideal in `L⁰(μ)`. -/
class KoetheFunctionSpace {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (X : Type*)
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [Lattice X] [IsOrderedAddMonoid X] [PosSMulMono ℝ X] [HasSolidNorm X] where
  /-- Canonical linear embedding into `L⁰(μ)` (`Ω →ₘ[μ] ℝ`). -/
  toAEEqFun : X →ₗ[ℝ] (Ω →ₘ[μ] ℝ)
  /-- Elements of `X` are uniquely determined by their `μ`-a.e. class. -/
  toAEEqFun_injective : Function.Injective toAEEqFun
  /-- The lattice order on `X` coincides with the `μ`-a.e. order in `L⁰(μ)`. -/
  le_iff_toAEEqFun_le : ∀ x y : X, x ≤ y ↔ toAEEqFun x ≤ toAEEqFun y
  /-- Ideal completeness: any `h ∈ L⁰(μ)` dominated in absolute value by `toAEEqFun g`
  belongs to the range of `toAEEqFun`. -/
  exists_of_abs_le : ∀ (h : Ω →ₘ[μ] ℝ) (g : X), |h| ≤ |toAEEqFun g| → ∃ f : X, toAEEqFun f = h

section MixinClasses
variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (X : Type*)
  [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  [Lattice X] [IsOrderedAddMonoid X] [PosSMulMono ℝ X] [HasSolidNorm X] [KoetheFunctionSpace μ X]

/-- A Köthe function space `X` over `(Ω, μ)` is a *Banach function space* (order-unit convention)
if the constant function class `1 ∈ L⁰(μ)` belongs to `range toAEEqFun`. -/
class IsBanachFunctionSpace : Prop where
  /-- Existence of an element in `X` whose `L⁰(μ)` class is `AEEqFun.const Ω 1`. -/
  exists_toAEEqFun_eq_const_one :
    ∃ u : X, KoetheFunctionSpace.toAEEqFun (μ := μ) u = AEEqFun.const Ω (1 : ℝ)

/-- Defining equivalence for `IsBanachFunctionSpace`. -/
@[grind =] theorem isBanachFunctionSpace_iff : IsBanachFunctionSpace μ X ↔
    ∃ u : X, KoetheFunctionSpace.toAEEqFun (μ := μ) u = AEEqFun.const Ω (1 : ℝ) :=
  ⟨fun h ↦ h.exists_toAEEqFun_eq_const_one, fun h ↦ ⟨h⟩⟩

/-- A Köthe function space `X` over `(Ω, μ)` has the *Fatou property* if every monotone
norm-bounded sequence in `X` converging `μ`-a.e. to `g ∈ L⁰(μ)` has `g` in `range toAEEqFun`. -/
class HasFatouProperty : Prop where
  /-- Monotone norm-bounded `μ`-a.e. convergent sequences admit a limit preimage in `X`. -/
  exists_toAEEqFun_eq_of_monotone : ∀ ⦃f : ℕ → X⦄ ⦃g : Ω →ₘ[μ] ℝ⦄,
    Monotone f → BddAbove (Set.range fun n ↦ ‖f n‖) →
    (∀ᵐ ω ∂μ, Filter.Tendsto (fun n ↦ KoetheFunctionSpace.toAEEqFun (μ := μ) (f n) ω)
      Filter.atTop (nhds (g ω))) → ∃ h : X, KoetheFunctionSpace.toAEEqFun (μ := μ) h = g

/-- Defining equivalence for `HasFatouProperty`. -/
@[grind =] theorem hasFatouProperty_iff : HasFatouProperty μ X ↔
    ∀ ⦃f : ℕ → X⦄ ⦃g : Ω →ₘ[μ] ℝ⦄, Monotone f → BddAbove (Set.range fun n ↦ ‖f n‖) →
      (∀ᵐ ω ∂μ, Filter.Tendsto (fun n ↦ KoetheFunctionSpace.toAEEqFun (μ := μ) (f n) ω)
        Filter.atTop (nhds (g ω))) → ∃ h : X, KoetheFunctionSpace.toAEEqFun (μ := μ) h = g :=
  ⟨fun h ↦ h.exists_toAEEqFun_eq_of_monotone, fun h ↦ ⟨h⟩⟩

/-- A Köthe function space `X` over `(Ω, μ)` has the *isometric Fatou property* if every monotone
norm-bounded sequence `(f n)` in `X` converging `μ`-a.e. to `g ∈ L⁰(μ)` admits a preimage `h : X`
respecting every uniform norm upper bound `C` on `(f n)`. -/
class HasIsometricFatouProperty : Prop where
  /-- Monotone norm-bounded `μ`-a.e. convergent sequences admit a preimage `h : X` respecting every
  uniform norm upper bound on `(f n)`. -/
  exists_toAEEqFun_eq_and_norm_le_of_monotone : ∀ ⦃f : ℕ → X⦄ ⦃g : Ω →ₘ[μ] ℝ⦄,
    Monotone f → BddAbove (Set.range fun n ↦ ‖f n‖) →
    (∀ᵐ ω ∂μ, Filter.Tendsto (fun n ↦ KoetheFunctionSpace.toAEEqFun (μ := μ) (f n) ω)
      Filter.atTop (nhds (g ω))) →
    ∃ h : X, KoetheFunctionSpace.toAEEqFun (μ := μ) h = g ∧ ∀ C : ℝ, (∀ n, ‖f n‖ ≤ C) → ‖h‖ ≤ C

/-- Defining equivalence for `HasIsometricFatouProperty`. -/
@[grind =] theorem hasIsometricFatouProperty_iff : HasIsometricFatouProperty μ X ↔
    ∀ ⦃f : ℕ → X⦄ ⦃g : Ω →ₘ[μ] ℝ⦄, Monotone f → BddAbove (Set.range fun n ↦ ‖f n‖) →
      (∀ᵐ ω ∂μ, Filter.Tendsto (fun n ↦ KoetheFunctionSpace.toAEEqFun (μ := μ) (f n) ω)
        Filter.atTop (nhds (g ω))) →
      ∃ h : X,
        KoetheFunctionSpace.toAEEqFun (μ := μ) h = g ∧ ∀ C : ℝ, (∀ n, ‖f n‖ ≤ C) → ‖h‖ ≤ C :=
  ⟨fun h ↦ h.exists_toAEEqFun_eq_and_norm_le_of_monotone, fun h ↦ ⟨h⟩⟩

/-- Every Köthe function space with the isometric Fatou property has the Fatou property. -/
instance HasIsometricFatouProperty.toHasFatouProperty [HasIsometricFatouProperty μ X] :
    HasFatouProperty μ X where
  exists_toAEEqFun_eq_of_monotone {_ _} hf hbdd hae :=
    let ⟨h, hh, _⟩ :=
      HasIsometricFatouProperty.exists_toAEEqFun_eq_and_norm_le_of_monotone hf hbdd hae
    ⟨h, hh⟩
end MixinClasses

/-! ### Order-Ideal Calculus, Indicator Truncation, and Countable Infima -/

namespace KoetheFunctionSpace

section SolidLattice
variable {X : Type*} [NormedAddCommGroup X] [Lattice X] [IsOrderedAddMonoid X] [HasSolidNorm X]

/-- In a normed lattice with solid norm, the negative-part map `f ↦ (-f) ⊔ 0` is `1`-Lipschitz. -/
theorem lipschitzWith_neg_sup_zero : LipschitzWith 1 (fun f : X ↦ (-f) ⊔ 0) :=
  LipschitzWith.of_dist_le_mul fun f g ↦ by
    rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm]
    exact (norm_sup_sub_sup_le_norm (-f) (-g) 0).trans_eq (by rw [neg_sub_neg, norm_sub_rev])

/-- In a normed lattice with solid norm, the absolute-value map `f ↦ |f|` is `1`-Lipschitz. -/
theorem lipschitzWith_abs : LipschitzWith 1 (fun f : X ↦ |f|) :=
  LipschitzWith.of_dist_le_mul fun f g ↦ by
    simpa only [NNReal.coe_one, one_mul, dist_eq_norm] using norm_abs_sub_abs f g

/-- In a normed lattice with solid norm, the positive cone `{f : X | 0 ≤ f}` is norm-closed. -/
theorem isClosed_nonneg : IsClosed {f : X | 0 ≤ f} := by
  have hcone : {f : X | 0 ≤ f} = (fun f : X ↦ (-f) ⊔ 0) ⁻¹' {0} := by ext f; simp [sup_eq_right]
  exact hcone ▸ isClosed_singleton.preimage lipschitzWith_neg_sup_zero.continuous
end SolidLattice

section KoetheCalculus
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {X : Type*}
  [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  [Lattice X] [IsOrderedAddMonoid X] [PosSMulMono ℝ X] [HasSolidNorm X] [KoetheFunctionSpace μ X]

/-- Elements of a Köthe function space are equal when their `L⁰(μ)` classes agree. -/
theorem ext {x y : X} (h : toAEEqFun (μ := μ) x = toAEEqFun (μ := μ) y) : x = y :=
  toAEEqFun_injective h

/-- Elements of a Köthe function space are equal when their representatives agree `μ`-a.e. -/
theorem ext_ae {x y : X} (h : (toAEEqFun (μ := μ) x : Ω → ℝ) =ᵐ[μ] toAEEqFun (μ := μ) y) : x = y :=
  ext (AEEqFun.ext h)

/-- Injectivity equivalence for `KoetheFunctionSpace.toAEEqFun`. -/
@[simp, grind =] theorem toAEEqFun_inj {x y : X} :
    toAEEqFun (μ := μ) x = toAEEqFun (μ := μ) y ↔ x = y := toAEEqFun_injective.eq_iff

/-- An element of `X` vanishes in `L⁰(μ)` if and only if it is zero in `X`. -/
@[simp, grind =] theorem toAEEqFun_eq_zero {x : X} : toAEEqFun (μ := μ) x = 0 ↔ x = 0 := by
  rw [← map_zero (toAEEqFun (μ := μ) (X := X)), toAEEqFun_inj]

/-- Order reflection and preservation of `KoetheFunctionSpace.toAEEqFun`. -/
@[simp, grind =] theorem toAEEqFun_le_toAEEqFun {x y : X} :
    toAEEqFun (μ := μ) x ≤ toAEEqFun (μ := μ) y ↔ x ≤ y := (le_iff_toAEEqFun_le x y).symm

/-- Nonnegativity in `X` is equivalent to `μ`-a.e. nonnegativity in `L⁰(μ)`. -/
theorem nonneg_iff_toAEEqFun_nonneg {x : X} : 0 ≤ x ↔ 0 ≤ toAEEqFun (μ := μ) x := by
  rw [le_iff_toAEEqFun_le (μ := μ), map_zero]

/-- Simp normal form for nonnegativity of `toAEEqFun x` in `L⁰(μ)`. -/
@[simp, grind =] theorem toAEEqFun_nonneg {x : X} : 0 ≤ toAEEqFun (μ := μ) x ↔ 0 ≤ x :=
  nonneg_iff_toAEEqFun_nonneg.symm

/-- Almost-everywhere inequality of representatives characterizes `x ≤ y` in `X`. -/
theorem ae_le_iff_le {x y : X} :
    (toAEEqFun (μ := μ) x : Ω → ℝ) ≤ᵐ[μ] toAEEqFun (μ := μ) y ↔ x ≤ y := by
  rw [AEEqFun.coeFn_le, toAEEqFun_le_toAEEqFun]

/-- Almost-everywhere nonnegativity of a representative characterizes `0 ≤ x` in `X`. -/
theorem ae_nonneg_iff_nonneg {x : X} : (0 : Ω → ℝ) ≤ᵐ[μ] toAEEqFun (μ := μ) x ↔ 0 ≤ x := by
  rw [nonneg_iff_toAEEqFun_nonneg (μ := μ), ← AEEqFun.coeFn_le]
  have h0 : ((0 : Ω →ₘ[μ] ℝ) : Ω → ℝ) =ᵐ[μ] (0 : Ω → ℝ) := AEEqFun.coeFn_zero
  exact ⟨h0.trans_le, h0.symm.trans_le⟩

private lemma abs_le_abs_iff_ae {a b : Ω →ₘ[μ] ℝ} : |a| ≤ |b| ↔ ∀ᵐ ω ∂μ, |a ω| ≤ |b ω| := by
  rw [← AEEqFun.coeFn_le]
  exact ⟨fun h ↦ by filter_upwards [h, AEEqFun.coeFn_abs a, AEEqFun.coeFn_abs b] with ω hω ha hb
                    rwa [ha, hb] at hω,
         fun h ↦ by filter_upwards [h, AEEqFun.coeFn_abs a, AEEqFun.coeFn_abs b] with ω hω ha hb
                    rwa [ha, hb]⟩

/-- The canonical embedding `toAEEqFun : X →ₗ[ℝ] (Ω →ₘ[μ] ℝ)` preserves binary suprema. -/
@[simp, grind =] theorem toAEEqFun_sup (x y : X) :
    toAEEqFun (μ := μ) (x ⊔ y) = toAEEqFun (μ := μ) x ⊔ toAEEqFun (μ := μ) y := by
  refine le_antisymm ?_ (sup_le ((le_iff_toAEEqFun_le _ _).mp le_sup_left)
    ((le_iff_toAEEqFun_le _ _).mp le_sup_right))
  have hx_le : (toAEEqFun (μ := μ) x : Ω → ℝ) ≤ᵐ[μ] toAEEqFun (μ := μ) (|x| + |y|) :=
    (ae_le_iff_le (μ := μ)).mpr ((le_abs_self x).trans (le_add_of_nonneg_right (abs_nonneg y)))
  have hy_le : (toAEEqFun (μ := μ) y : Ω → ℝ) ≤ᵐ[μ] toAEEqFun (μ := μ) (|x| + |y|) :=
    (ae_le_iff_le (μ := μ)).mpr ((le_abs_self y).trans (le_add_of_nonneg_left (abs_nonneg x)))
  have hnx_le : (toAEEqFun (μ := μ) (-(|x| + |y|)) : Ω → ℝ) ≤ᵐ[μ] toAEEqFun (μ := μ) x :=
    (ae_le_iff_le (μ := μ)).mpr
      (neg_le.mpr ((neg_le_abs x).trans (le_add_of_nonneg_right (abs_nonneg y))))
  have hdom : |toAEEqFun (μ := μ) x ⊔ toAEEqFun (μ := μ) y| ≤
      |toAEEqFun (μ := μ) (|x| + |y|)| := by
    rw [abs_le_abs_iff_ae]
    filter_upwards [hx_le, hy_le, (map_neg (toAEEqFun (μ := μ)) (|x| + |y|)) ▸ hnx_le,
      AEEqFun.coeFn_neg (toAEEqFun (μ := μ) (|x| + |y|)),
      AEEqFun.coeFn_sup (toAEEqFun (μ := μ) x) (toAEEqFun (μ := μ) y)] with ω hxω hyω hnxω hnω hsω
    rw [hsω]; rw [hnω, Pi.neg_apply] at hnxω
    exact (abs_le.mpr ⟨hnxω.trans le_sup_left, sup_le hxω hyω⟩).trans (le_abs_self _)
  obtain ⟨u, hu⟩ := exists_of_abs_le _ (|x| + |y|) hdom
  exact hu ▸ (le_iff_toAEEqFun_le _ _).mp
    (sup_le ((le_iff_toAEEqFun_le _ _).mpr (hu ▸ le_sup_left))
      ((le_iff_toAEEqFun_le _ _).mpr (hu ▸ le_sup_right)))

/-- The canonical embedding `toAEEqFun : X →ₗ[ℝ] (Ω →ₘ[μ] ℝ)` preserves binary infima. -/
@[simp, grind =] theorem toAEEqFun_inf (x y : X) :
    toAEEqFun (μ := μ) (x ⊓ y) = toAEEqFun (μ := μ) x ⊓ toAEEqFun (μ := μ) y := by
  have hxy : x ⊓ y = -((-x) ⊔ (-y)) := by rw [neg_sup, neg_neg, neg_neg]
  rw [hxy, map_neg, toAEEqFun_sup, map_neg, map_neg]; apply AEEqFun.ext
  filter_upwards [AEEqFun.coeFn_neg ((-toAEEqFun (μ := μ) x) ⊔ (-toAEEqFun (μ := μ) y)),
    AEEqFun.coeFn_sup (-toAEEqFun (μ := μ) x) (-toAEEqFun (μ := μ) y),
    AEEqFun.coeFn_neg (toAEEqFun (μ := μ) x), AEEqFun.coeFn_neg (toAEEqFun (μ := μ) y),
    AEEqFun.coeFn_inf (toAEEqFun (μ := μ) x) (toAEEqFun (μ := μ) y)] with ω h1 h2 h3 h4 h5
  rw [h1, Pi.neg_apply, h2, h3, h4, h5, Pi.neg_apply, Pi.neg_apply, neg_sup, neg_neg, neg_neg]

/-- The canonical embedding `toAEEqFun : X →ₗ[ℝ] (Ω →ₘ[μ] ℝ)` preserves lattice absolute values. -/
@[simp, grind =] theorem toAEEqFun_abs (x : X) :
    toAEEqFun (μ := μ) |x| = |toAEEqFun (μ := μ) x| := by
  change toAEEqFun (μ := μ) (x ⊔ -x) = toAEEqFun (μ := μ) x ⊔ -toAEEqFun (μ := μ) x
  rw [toAEEqFun_sup, map_neg]

/-- The canonical embedding `toAEEqFun : X →ₗ[ℝ] (Ω →ₘ[μ] ℝ)` preserves positive parts `x⁺`. -/
@[simp, grind =] theorem toAEEqFun_posPart (x : X) :
    toAEEqFun (μ := μ) x⁺ = (toAEEqFun (μ := μ) x)⁺ := by
  rw [posPart_def, posPart_def, toAEEqFun_sup, map_zero]

/-- The canonical embedding `toAEEqFun : X →ₗ[ℝ] (Ω →ₘ[μ] ℝ)` preserves negative parts `x⁻`. -/
@[simp, grind =] theorem toAEEqFun_negPart (x : X) :
    toAEEqFun (μ := μ) x⁻ = (toAEEqFun (μ := μ) x)⁻ := by
  rw [negPart_def, negPart_def, toAEEqFun_sup, map_neg, map_zero]

/-- Explicit `x ⊔ 0` form of positive-part preservation for `toAEEqFun`. -/
theorem toAEEqFun_sup_zero (x : X) : toAEEqFun (μ := μ) (x ⊔ 0) = toAEEqFun (μ := μ) x ⊔ 0 := by
  rw [toAEEqFun_sup, map_zero]

/-- Explicit `(-x) ⊔ 0` form of negative-part preservation for `toAEEqFun`. -/
theorem toAEEqFun_neg_sup_zero (x : X) :
    toAEEqFun (μ := μ) ((-x) ⊔ 0) = (-toAEEqFun (μ := μ) x) ⊔ 0 := by
  rw [toAEEqFun_sup, map_neg, map_zero]

/-- Solid norm monotonicity: `|toAEEqFun x| ≤ |toAEEqFun y|` implies `‖x‖ ≤ ‖y‖`. -/
theorem norm_le_norm_of_abs_toAEEqFun_le {x y : X}
    (h : |toAEEqFun (μ := μ) x| ≤ |toAEEqFun (μ := μ) y|) : ‖x‖ ≤ ‖y‖ := by
  rw [← toAEEqFun_abs, ← toAEEqFun_abs, toAEEqFun_le_toAEEqFun] at h; exact HasSolidNorm.solid h

/-- Solid norm equality: `|toAEEqFun x| = |toAEEqFun y|` implies `‖x‖ = ‖y‖`. -/
theorem norm_eq_norm_of_abs_toAEEqFun_eq {x y : X}
    (h : |toAEEqFun (μ := μ) x| = |toAEEqFun (μ := μ) y|) : ‖x‖ = ‖y‖ :=
  le_antisymm (norm_le_norm_of_abs_toAEEqFun_le h.le) (norm_le_norm_of_abs_toAEEqFun_le h.ge)

/-- Preimage constructor in `X` for `h ∈ L⁰(μ)` given `|h| ≤ |toAEEqFun g|`. -/
@[expose] def ofAbsLe {h : Ω →ₘ[μ] ℝ} {g : X} (hle : |h| ≤ |toAEEqFun (μ := μ) g|) : X :=
  (exists_of_abs_le h g hle).choose

/-- Defining identity for `KoetheFunctionSpace.ofAbsLe`. -/
theorem ofAbsLe_def {h : Ω →ₘ[μ] ℝ} {g : X} (hle : |h| ≤ |toAEEqFun (μ := μ) g|) :
    ofAbsLe hle = (exists_of_abs_le h g hle).choose := rfl

/-- The `L⁰(μ)` class of `ofAbsLe hle` is `h`. -/
@[simp, grind =] theorem toAEEqFun_ofAbsLe {h : Ω →ₘ[μ] ℝ} {g : X}
    (hle : |h| ≤ |toAEEqFun (μ := μ) g|) : toAEEqFun (μ := μ) (ofAbsLe hle) = h :=
  (exists_of_abs_le h g hle).choose_spec

/-- Norm contraction bound for `ofAbsLe`: `‖ofAbsLe hle‖ ≤ ‖g‖`. -/
theorem norm_ofAbsLe_le {h : Ω →ₘ[μ] ℝ} {g : X} (hle : |h| ≤ |toAEEqFun (μ := μ) g|) :
    ‖ofAbsLe hle‖ ≤ ‖g‖ :=
  norm_le_norm_of_abs_toAEEqFun_le (by rwa [toAEEqFun_ofAbsLe])

/-! #### Measurable-Set Indicator Truncation -/

private abbrev indicatorAEEqFun {A : Set Ω} (hA : MeasurableSet A) (f : X) : Ω →ₘ[μ] ℝ :=
  AEEqFun.mk (A.indicator (toAEEqFun (μ := μ) f))
    ((toAEEqFun (μ := μ) f).aestronglyMeasurable.indicator hA)

private lemma coeFn_indicatorAEEqFun {A : Set Ω} (hA : MeasurableSet A) (f : X) :
    (indicatorAEEqFun (μ := μ) hA f : Ω → ℝ) =ᵐ[μ] A.indicator (toAEEqFun (μ := μ) f) :=
  AEEqFun.coeFn_mk _ _

private lemma indicatorAEEqFun_abs_le {A : Set Ω} (hA : MeasurableSet A) (f : X) :
    |indicatorAEEqFun (μ := μ) hA f| ≤ |toAEEqFun (μ := μ) f| := by
  rw [abs_le_abs_iff_ae]
  filter_upwards [coeFn_indicatorAEEqFun (μ := μ) hA f] with ω hω
  rw [hω]; simpa only [Real.norm_eq_abs] using
    norm_indicator_le_norm_self (s := A) (toAEEqFun (μ := μ) f : Ω → ℝ) ω

private lemma ae_not_mem_inter_of_aeDisjoint {A B : Set Ω} (hAB : AEDisjoint μ A B) :
    ∀ᵐ ω ∂μ, ω ∉ A ∩ B := by
  rw [ae_iff, show {ω : Ω | ¬ ω ∉ A ∩ B} = A ∩ B by ext; simp]; exact hAB

/-- Continuous linear truncation operator on `X` multiplying by the indicator of `A ⊆ Ω`. -/
def indicator {A : Set Ω} (hA : MeasurableSet A) : X →L[ℝ] X :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ ofAbsLe (indicatorAEEqFun_abs_le (μ := μ) hA f)
      map_add' := fun f g ↦ by
        apply ext_ae (μ := μ); simp only [toAEEqFun_ofAbsLe, map_add]
        filter_upwards [coeFn_indicatorAEEqFun (μ := μ) hA (f + g),
          coeFn_indicatorAEEqFun (μ := μ) hA f, coeFn_indicatorAEEqFun (μ := μ) hA g,
          AEEqFun.coeFn_add (toAEEqFun (μ := μ) f) (toAEEqFun (μ := μ) g),
          AEEqFun.coeFn_add (indicatorAEEqFun (μ := μ) hA f) (indicatorAEEqFun (μ := μ) hA g)]
          with ω hfgω hfω hgω hadd₁ hadd₂
        rw [hfgω, hadd₂, Pi.add_apply, hfω, hgω, map_add]
        by_cases hωA : ω ∈ A
        · simp [hωA, hadd₁]
        · simp [hωA]
      map_smul' := fun c f ↦ by
        apply ext_ae (μ := μ); simp only [toAEEqFun_ofAbsLe, RingHom.id_apply, map_smul]
        filter_upwards [coeFn_indicatorAEEqFun (μ := μ) hA (c • f),
          coeFn_indicatorAEEqFun (μ := μ) hA f, AEEqFun.coeFn_smul c (toAEEqFun (μ := μ) f),
          AEEqFun.coeFn_smul c (indicatorAEEqFun (μ := μ) hA f)] with ω hcfω hfω hsm₁ hsm₂
        rw [hcfω, hsm₂, Pi.smul_apply, hfω, map_smul]
        by_cases hωA : ω ∈ A
        · simp [hωA, hsm₁]
        · simp [hωA] }
    1 (fun f ↦ (norm_ofAbsLe_le (indicatorAEEqFun_abs_le (μ := μ) hA f)).trans_eq
      (one_mul ‖f‖).symm)

/-- The `L⁰(μ)` class of `(indicator hA) f` is `AEEqFun.mk (A.indicator (toAEEqFun f)) _`. -/
theorem toAEEqFun_indicator_eq_mk {A : Set Ω} (hA : MeasurableSet A) (f : X) :
    toAEEqFun (μ := μ) ((indicator (μ := μ) hA) f) = AEEqFun.mk (A.indicator (toAEEqFun (μ := μ) f))
      ((toAEEqFun (μ := μ) f).aestronglyMeasurable.indicator hA) :=
  toAEEqFun_ofAbsLe (indicatorAEEqFun_abs_le (μ := μ) hA f)

/-- Representative characterization of `(indicator hA) f`. -/
theorem coeFn_toAEEqFun_indicator {A : Set Ω} (hA : MeasurableSet A) (f : X) :
    (toAEEqFun (μ := μ) ((indicator (μ := μ) hA) f) : Ω → ℝ) =ᵐ[μ]
      A.indicator (toAEEqFun (μ := μ) f) := by
  rw [toAEEqFun_indicator_eq_mk]; exact AEEqFun.coeFn_mk _ _

/-- Measurable-set indicator truncation is norm-contractive: `‖(indicator hA) f‖ ≤ ‖f‖`. -/
theorem norm_indicator_apply_le {A : Set Ω} (hA : MeasurableSet A) (f : X) :
    ‖(indicator (μ := μ) hA) f‖ ≤ ‖f‖ := norm_ofAbsLe_le (indicatorAEEqFun_abs_le (μ := μ) hA f)

/-- Indicator truncation on `Set.univ` is the identity continuous linear operator. -/
@[simp, grind =] theorem indicator_univ :
    indicator (μ := μ) (X := X) MeasurableSet.univ = ContinuousLinearMap.id ℝ X := by
  ext f; apply ext_ae (μ := μ)
  filter_upwards [coeFn_toAEEqFun_indicator (μ := μ) MeasurableSet.univ f] with ω hω; simpa using hω

/-- Indicator truncation on `∅` is the zero continuous linear operator. -/
@[simp, grind =] theorem indicator_empty : indicator (μ := μ) (X := X) MeasurableSet.empty = 0 := by
  ext f; apply ext_ae (μ := μ); rw [zero_apply, map_zero]
  have h0 : ((0 : Ω →ₘ[μ] ℝ) : Ω → ℝ) =ᵐ[μ] (0 : Ω → ℝ) := AEEqFun.coeFn_zero
  filter_upwards [coeFn_toAEEqFun_indicator (μ := μ) MeasurableSet.empty f, h0] with ω hω h0ω
  simp [hω, h0ω]

/-- Additivity of `indicator` over the union of two `μ`-almost-disjoint measurable sets. -/
theorem indicator_union_of_ae_disjoint {A B : Set Ω} (hA : MeasurableSet A) (hB : MeasurableSet B)
    (hAB : AEDisjoint μ A B) (f : X) : (indicator (μ := μ) (hA.union hB)) f =
      (indicator (μ := μ) hA) f + (indicator (μ := μ) hB) f := by
  apply ext_ae (μ := μ); rw [map_add]
  filter_upwards [coeFn_toAEEqFun_indicator (μ := μ) (hA.union hB) f,
    coeFn_toAEEqFun_indicator (μ := μ) hA f, coeFn_toAEEqFun_indicator (μ := μ) hB f,
    AEEqFun.coeFn_add (toAEEqFun (μ := μ) ((indicator (μ := μ) hA) f))
      (toAEEqFun (μ := μ) ((indicator (μ := μ) hB) f)),
    ae_not_mem_inter_of_aeDisjoint hAB] with ω huω hAω hBω haddω hnotAB
  rw [huω, haddω, Pi.add_apply, hAω, hBω]
  by_cases hωA : ω ∈ A <;> by_cases hωB : ω ∈ B
  · exact (hnotAB ⟨hωA, hωB⟩).elim
  all_goals simp [hωA, hωB]

/-- Additivity of `indicator` over the union of two disjoint measurable sets. -/
theorem indicator_union_of_disjoint {A B : Set Ω} (hA : MeasurableSet A) (hB : MeasurableSet B)
    (hAB : Disjoint A B) (f : X) : (indicator (μ := μ) (hA.union hB)) f =
      (indicator (μ := μ) hA) f + (indicator (μ := μ) hB) f :=
  indicator_union_of_ae_disjoint hA hB hAB.aedisjoint f

/-- Iterated indicator truncation equals truncation onto the intersection. -/
@[simp, grind =] theorem indicator_indicator {A B : Set Ω}
    (hA : MeasurableSet A) (hB : MeasurableSet B) (f : X) :
    (indicator (μ := μ) hA) ((indicator (μ := μ) hB) f) = (indicator (μ := μ) (hA.inter hB)) f := by
  apply ext_ae (μ := μ)
  filter_upwards [coeFn_toAEEqFun_indicator (μ := μ) hA ((indicator (μ := μ) hB) f),
    coeFn_toAEEqFun_indicator (μ := μ) hB f,
    coeFn_toAEEqFun_indicator (μ := μ) (hA.inter hB) f] with ω h1 h2 h3
  rw [h1, h3]
  by_cases hωA : ω ∈ A
  · rw [Set.indicator_of_mem hωA, h2]; by_cases hωB : ω ∈ B <;> simp [hωA, hωB]
  · simp [hωA]

/-- Indicator truncation commutes with lattice absolute values. -/
@[simp, grind =] theorem abs_indicator {A : Set Ω} (hA : MeasurableSet A) (f : X) :
    |(indicator (μ := μ) hA) f| = (indicator (μ := μ) hA) |f| := by
  apply ext_ae (μ := μ); rw [toAEEqFun_abs]
  filter_upwards [AEEqFun.coeFn_abs (toAEEqFun (μ := μ) ((indicator (μ := μ) hA) f)),
    coeFn_toAEEqFun_indicator (μ := μ) hA f, coeFn_toAEEqFun_indicator (μ := μ) hA |f|,
    AEEqFun.coeFn_abs (toAEEqFun (μ := μ) f)] with ω habs₁ h₁ h₂ ha₂
  rw [habs₁, h₁, h₂]
  by_cases hωA : ω ∈ A
  · simp [hωA, ha₂]
  · simp [hωA]

/-- Lattice orthogonality of indicator truncations onto `μ`-almost-disjoint measurable sets. -/
theorem abs_indicator_inf_abs_indicator_of_ae_disjoint {A B : Set Ω}
    (hA : MeasurableSet A) (hB : MeasurableSet B) (hAB : AEDisjoint μ A B) (f g : X) :
    |(indicator (μ := μ) hA) f| ⊓ |(indicator (μ := μ) hB) g| = 0 := by
  apply ext_ae (μ := μ); rw [toAEEqFun_inf, toAEEqFun_abs, toAEEqFun_abs, map_zero]
  filter_upwards [AEEqFun.coeFn_inf |toAEEqFun (μ := μ) ((indicator (μ := μ) hA) f)|
      |toAEEqFun (μ := μ) ((indicator (μ := μ) hB) g)|,
    AEEqFun.coeFn_abs (toAEEqFun (μ := μ) ((indicator (μ := μ) hA) f)),
    AEEqFun.coeFn_abs (toAEEqFun (μ := μ) ((indicator (μ := μ) hB) g)),
    coeFn_toAEEqFun_indicator (μ := μ) hA f, coeFn_toAEEqFun_indicator (μ := μ) hB g,
    (AEEqFun.coeFn_zero : ((0 : Ω →ₘ[μ] ℝ) : Ω → ℝ) =ᵐ[μ] 0),
    ae_not_mem_inter_of_aeDisjoint hAB] with ω hinf habsA habsB hAω hBω h0 hnotAB
  rw [hinf, habsA, habsB, hAω, hBω, h0, Pi.zero_apply]
  by_cases hωA : ω ∈ A <;> by_cases hωB : ω ∈ B
  · exact (hnotAB ⟨hωA, hωB⟩).elim
  all_goals simp [hωA, hωB]

/-- Lattice orthogonality of indicator truncations onto disjoint measurable sets. -/
theorem abs_indicator_inf_abs_indicator_of_disjoint {A B : Set Ω}
    (hA : MeasurableSet A) (hB : MeasurableSet B) (hAB : Disjoint A B) (f g : X) :
    |(indicator (μ := μ) hA) f| ⊓ |(indicator (μ := μ) hB) g| = 0 :=
  abs_indicator_inf_abs_indicator_of_ae_disjoint hA hB hAB.aedisjoint f g

/-! #### Countable Order-Bounded Infima -/

private abbrev seqInfAEEqFun (g : ℕ → X) : Ω →ₘ[μ] ℝ :=
  AEEqFun.mk (fun ω ↦ ⨅ n, toAEEqFun (μ := μ) (g n) ω)
    (Measurable.iInf fun n ↦ (toAEEqFun (μ := μ) (g n)).measurable).aestronglyMeasurable

private lemma seqInf_mk_abs_le (g : ℕ → X) (w : X)
    (hg : ∀ n, |toAEEqFun (μ := μ) (g n)| ≤ |toAEEqFun (μ := μ) w|) :
    |seqInfAEEqFun (μ := μ) g| ≤ |toAEEqFun (μ := μ) w| := by
  rw [abs_le_abs_iff_ae]
  filter_upwards [ae_all_iff.mpr fun n ↦ abs_le_abs_iff_ae.mp (hg n),
    AEEqFun.coeFn_mk (fun ω ↦ ⨅ n, toAEEqFun (μ := μ) (g n) ω)
      (Measurable.iInf fun n ↦ (toAEEqFun (μ := μ) (g n)).measurable).aestronglyMeasurable]
    with ω hbd hmkω
  rw [hmkω, abs_le]
  exact ⟨le_ciInf fun n ↦ (abs_le.mp (hbd n)).1,
    (ciInf_le ⟨-|toAEEqFun (μ := μ) w ω|,
      Set.forall_mem_range.mpr fun n ↦ (abs_le.mp (hbd n)).1⟩ 0).trans (abs_le.mp (hbd 0)).2⟩

/-- Pointwise countable infimum in `X` of `g : ℕ → X` dominated in absolute value by `w : X`. -/
def seqInf (g : ℕ → X) (w : X) (hg : ∀ n, |toAEEqFun (μ := μ) (g n)| ≤ |toAEEqFun (μ := μ) w|) :
    X := ofAbsLe (seqInf_mk_abs_le g w hg)

/-- Representative characterization of `seqInf g w hg` via the pointwise infimum. -/
theorem coeFn_toAEEqFun_seqInf (g : ℕ → X) (w : X)
    (hg : ∀ n, |toAEEqFun (μ := μ) (g n)| ≤ |toAEEqFun (μ := μ) w|) :
    (toAEEqFun (μ := μ) (seqInf g w hg) : Ω → ℝ) =ᵐ[μ] fun ω ↦ ⨅ n, toAEEqFun (μ := μ) (g n) ω := by
  change (toAEEqFun (μ := μ) (ofAbsLe (seqInf_mk_abs_le g w hg)) : Ω → ℝ) =ᵐ[μ] _
  rw [toAEEqFun_ofAbsLe]; exact AEEqFun.coeFn_mk _ _

/-- Norm domination bound for `seqInf`: `‖seqInf g w hg‖ ≤ ‖w‖`. -/
theorem norm_seqInf_le (g : ℕ → X) (w : X)
    (hg : ∀ n, |toAEEqFun (μ := μ) (g n)| ≤ |toAEEqFun (μ := μ) w|) : ‖seqInf g w hg‖ ≤ ‖w‖ :=
  norm_ofAbsLe_le (seqInf_mk_abs_le g w hg)

/-- `seqInf g w hg` is a lower bound of `(g n)` in `X`. -/
theorem seqInf_le (g : ℕ → X) (w : X)
    (hg : ∀ n, |toAEEqFun (μ := μ) (g n)| ≤ |toAEEqFun (μ := μ) w|) (n : ℕ) :
    seqInf g w hg ≤ g n := by
  rw [← ae_le_iff_le (μ := μ)]
  filter_upwards [coeFn_toAEEqFun_seqInf g w hg,
    ae_all_iff.mpr fun k ↦ abs_le_abs_iff_ae.mp (hg k)] with ω hinfω hbd
  exact hinfω.trans_le (ciInf_le ⟨-|toAEEqFun (μ := μ) w ω|,
    Set.forall_mem_range.mpr fun k ↦ (abs_le.mp (hbd k)).1⟩ n)

/-- Any lower bound `u` of `(g n)` in `X` lies below `seqInf g w hg`. -/
theorem le_seqInf {g : ℕ → X} {w : X}
    (hg : ∀ n, |toAEEqFun (μ := μ) (g n)| ≤ |toAEEqFun (μ := μ) w|) {u : X} (hu : ∀ n, u ≤ g n) :
    u ≤ seqInf g w hg := by
  rw [← ae_le_iff_le (μ := μ)]
  filter_upwards [coeFn_toAEEqFun_seqInf g w hg,
    ae_all_iff.mpr fun n ↦ (ae_le_iff_le (μ := μ)).mpr (hu n)] with ω hinfω huω
  exact (le_ciInf huω).trans_eq hinfω.symm

/-- `seqInf g w hg` is the greatest lower bound of `Set.range g` in `X`. -/
theorem isGLB_range_seqInf (g : ℕ → X) (w : X)
    (hg : ∀ n, |toAEEqFun (μ := μ) (g n)| ≤ |toAEEqFun (μ := μ) w|) :
    IsGLB (Set.range g) (seqInf g w hg) :=
  ⟨Set.forall_mem_range.mpr (seqInf_le g w hg),
    fun _ hu ↦ le_seqInf hg (Set.forall_mem_range.mp hu)⟩

private lemma seqInfOfNonneg_mk_abs_le (g : ℕ → X) (hg : ∀ n, 0 ≤ g n) :
    |seqInfAEEqFun (μ := μ) g| ≤ |toAEEqFun (μ := μ) (g 0)| := by
  rw [abs_le_abs_iff_ae]
  filter_upwards [ae_all_iff.mpr fun n ↦ (ae_nonneg_iff_nonneg (μ := μ)).mpr (hg n),
    AEEqFun.coeFn_mk (fun ω ↦ ⨅ n, toAEEqFun (μ := μ) (g n) ω)
      (Measurable.iInf fun n ↦ (toAEEqFun (μ := μ) (g n)).measurable).aestronglyMeasurable]
    with ω hnn hmkω
  rw [hmkω, abs_of_nonneg (le_ciInf hnn), abs_of_nonneg (hnn 0)]
  exact ciInf_le ⟨0, Set.forall_mem_range.mpr hnn⟩ 0

/-- Pointwise countable infimum in a Köthe function space `X` of a nonnegative sequence `g`. -/
def seqInfOfNonneg (g : ℕ → X) (hg : ∀ n, 0 ≤ g n) : X :=
  ofAbsLe (seqInfOfNonneg_mk_abs_le (μ := μ) g hg)

/-- A representative of `seqInfOfNonneg g hg` agrees `μ`-a.e. with `ω ↦ ⨅ n, toAEEqFun (g n) ω`. -/
theorem coeFn_toAEEqFun_seqInfOfNonneg (g : ℕ → X) (hg : ∀ n, 0 ≤ g n) :
    (toAEEqFun (μ := μ) (seqInfOfNonneg (μ := μ) g hg) : Ω → ℝ) =ᵐ[μ]
      fun ω ↦ ⨅ n, toAEEqFun (μ := μ) (g n) ω := by
  change (toAEEqFun (μ := μ) (ofAbsLe (seqInfOfNonneg_mk_abs_le (μ := μ) g hg)) : Ω → ℝ) =ᵐ[μ] _
  rw [toAEEqFun_ofAbsLe]; exact AEEqFun.coeFn_mk _ _

/-- `seqInfOfNonneg g hg` is the greatest lower bound of `Set.range g` in `X`. -/
theorem isGLB_range_seqInfOfNonneg (g : ℕ → X) (hg : ∀ n, 0 ≤ g n) :
    IsGLB (Set.range g) (seqInfOfNonneg (μ := μ) g hg) := by
  refine ⟨Set.forall_mem_range.mpr fun n ↦ ?_, fun u hu ↦ ?_⟩
  · rw [← ae_le_iff_le (μ := μ)]
    filter_upwards [coeFn_toAEEqFun_seqInfOfNonneg (μ := μ) g hg,
      ae_all_iff.mpr fun k ↦ (ae_nonneg_iff_nonneg (μ := μ)).mpr (hg k)] with ω hinfω hnn
    exact hinfω.trans_le (ciInf_le ⟨0, Set.forall_mem_range.mpr hnn⟩ n)
  · rw [← ae_le_iff_le (μ := μ)]
    filter_upwards [coeFn_toAEEqFun_seqInfOfNonneg (μ := μ) g hg,
      ae_all_iff.mpr fun n ↦ (ae_le_iff_le (μ := μ)).mpr (hu (Set.mem_range_self n))]
      with ω hinfω huω
    exact (le_ciInf huω).trans_eq hinfω.symm
end KoetheCalculus

/-! #### Order Unit, Bounded Measurable Functions, and Simple Functions -/

section BanachFunctionSpaceCalculus
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {X : Type*}
  [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  [Lattice X] [IsOrderedAddMonoid X] [PosSMulMono ℝ X] [HasSolidNorm X]
  [KoetheFunctionSpace μ X] [IsBanachFunctionSpace μ X]

variable (μ X) in
/-- Order-unit element in a Banach function space `X` over `(Ω, μ)` with `L⁰(μ)` class `1`. -/
@[expose] def constOne : X :=
  (IsBanachFunctionSpace.exists_toAEEqFun_eq_const_one (μ := μ) (X := X)).choose

/-- Defining identity for `constOne μ X`. -/
theorem constOne_def : constOne μ X =
    (IsBanachFunctionSpace.exists_toAEEqFun_eq_const_one (μ := μ) (X := X)).choose := rfl

/-- The `L⁰(μ)` class of `constOne μ X` is `AEEqFun.const Ω 1`. -/
@[simp, grind =] theorem toAEEqFun_constOne :
    toAEEqFun (μ := μ) (constOne μ X) = AEEqFun.const Ω (1 : ℝ) :=
  (IsBanachFunctionSpace.exists_toAEEqFun_eq_const_one (μ := μ) (X := X)).choose_spec

variable (μ X) in
/-- The order unit `constOne μ X` is nonnegative in `X`. -/
theorem constOne_nonneg : 0 ≤ constOne μ X := by
  rw [nonneg_iff_toAEEqFun_nonneg (μ := μ), toAEEqFun_constOne, ← AEEqFun.coeFn_le]
  have h0 : ((0 : Ω →ₘ[μ] ℝ) : Ω → ℝ) =ᵐ[μ] (0 : Ω → ℝ) := AEEqFun.coeFn_zero
  filter_upwards [h0, AEEqFun.coeFn_const Ω (1 : ℝ)] with ω h0ω h1ω; simp [h0ω, h1ω]

/-- Lattice absolute value of `constOne μ X` equals `constOne μ X`. -/
@[simp, grind =] theorem abs_constOne : |constOne μ X| = constOne μ X :=
  abs_of_nonneg (constOne_nonneg μ X)

variable (μ X) in
/-- Constant-function element `c • 1` in a Banach function space `X` over `(Ω, μ)`. -/
@[expose] def const (c : ℝ) : X := c • constOne μ X

/-- Defining identity for `const μ X c`. -/
theorem const_def (c : ℝ) : const μ X c = c • constOne μ X := rfl

/-- The `L⁰(μ)` class of `const μ X c` is `AEEqFun.const Ω c`. -/
@[simp, grind =] theorem toAEEqFun_const (c : ℝ) :
    toAEEqFun (μ := μ) (const μ X c) = AEEqFun.const Ω c := by
  rw [const_def, map_smul, toAEEqFun_constOne]; apply AEEqFun.ext
  filter_upwards [AEEqFun.coeFn_smul c (AEEqFun.const Ω (1 : ℝ)),
    AEEqFun.coeFn_const Ω (1 : ℝ), AEEqFun.coeFn_const Ω c] with ω hsm h1 hc; simp [hsm, h1, hc]

/-- `const μ X 0` is zero. -/
@[simp, grind =] theorem const_zero : const μ X 0 = 0 := zero_smul ℝ (constOne μ X)

/-- `const μ X 1` is `constOne μ X`. -/
@[simp, grind =] theorem const_one : const μ X 1 = constOne μ X := one_smul ℝ (constOne μ X)

/-- Norm of `const μ X c` in terms of `constOne μ X`. -/
theorem norm_const (c : ℝ) : ‖const μ X c‖ = |c| * ‖constOne μ X‖ := by
  rw [const_def, norm_smul, Real.norm_eq_abs]

variable (μ X) in
/-- Indicator-constant element `c · 1_A` in a Banach function space `X` over `(Ω, μ)`. -/
@[expose] def indicatorConst {A : Set Ω} (hA : MeasurableSet A) (c : ℝ) : X :=
  (indicator (μ := μ) hA) (const μ X c)

/-- Defining identity for `indicatorConst μ X hA c`. -/
theorem indicatorConst_def {A : Set Ω} (hA : MeasurableSet A) (c : ℝ) :
    indicatorConst μ X hA c = (indicator (μ := μ) hA) (const μ X c) := rfl

/-- The `L⁰(μ)` class of `indicatorConst μ X hA c` is `AEEqFun.mk (A.indicator fun _ ↦ c) _`. -/
theorem toAEEqFun_indicatorConst_eq_mk {A : Set Ω} (hA : MeasurableSet A) (c : ℝ) :
    toAEEqFun (μ := μ) (indicatorConst μ X hA c) =
      AEEqFun.mk (A.indicator fun _ ↦ c) (aestronglyMeasurable_const.indicator hA) := by
  rw [indicatorConst_def, toAEEqFun_indicator_eq_mk]; refine AEEqFun.mk_eq_mk.mpr ?_
  simp only [toAEEqFun_const]; filter_upwards [AEEqFun.coeFn_const Ω c] with ω hω
  by_cases hωA : ω ∈ A <;> simp [hωA, hω]

/-- Representative characterization of `indicatorConst μ X hA c`. -/
theorem coeFn_toAEEqFun_indicatorConst {A : Set Ω} (hA : MeasurableSet A) (c : ℝ) :
    (toAEEqFun (μ := μ) (indicatorConst μ X hA c) : Ω → ℝ) =ᵐ[μ] A.indicator fun _ ↦ c := by
  rw [toAEEqFun_indicatorConst_eq_mk]; exact AEEqFun.coeFn_mk _ _

/-- `indicatorConst` with scalar `0` is `0`. -/
@[simp, grind =] theorem indicatorConst_zero {A : Set Ω} (hA : MeasurableSet A) :
    indicatorConst μ X hA 0 = 0 := by rw [indicatorConst_def, const_zero, map_zero]

/-- `indicatorConst` on `∅` is `0`. -/
@[simp, grind =] theorem indicatorConst_empty (c : ℝ) :
    indicatorConst μ X MeasurableSet.empty c = 0 := by
  rw [indicatorConst_def, indicator_empty, zero_apply]

/-- `indicatorConst` on `Set.univ` is `const μ X c`. -/
@[simp, grind =] theorem indicatorConst_univ (c : ℝ) :
    indicatorConst μ X MeasurableSet.univ c = const μ X c := by
  rw [indicatorConst_def, indicator_univ, ContinuousLinearMap.id_apply]

/-- Norm bound for `indicatorConst`: `‖indicatorConst μ X hA c‖ ≤ |c| * ‖constOne μ X‖`. -/
theorem norm_indicatorConst_le {A : Set Ω} (hA : MeasurableSet A) (c : ℝ) :
    ‖indicatorConst μ X hA c‖ ≤ |c| * ‖constOne μ X‖ :=
  (norm_indicator_apply_le (μ := μ) hA (const μ X c)).trans_eq (norm_const c)

/-- For `c ≠ 0`, `indicatorConst μ X hA c` vanishes in `X` if and only if `μ A = 0`. -/
theorem indicatorConst_eq_zero_iff {A : Set Ω} (hA : MeasurableSet A) {c : ℝ} (hc : c ≠ 0) :
    indicatorConst μ X hA c = 0 ↔ μ A = 0 := by
  rw [← toAEEqFun_eq_zero (μ := μ), toAEEqFun_indicatorConst_eq_mk]
  change AEEqFun.mk (A.indicator fun _ ↦ c) _ = AEEqFun.mk 0 aestronglyMeasurable_zero ↔ μ A = 0
  rw [AEEqFun.mk_eq_mk]; change (∀ᵐ ω ∂μ, A.indicator (fun _ ↦ c) ω = 0) ↔ μ A = 0
  rw [ae_iff]; suffices {ω : Ω | ¬ A.indicator (fun _ ↦ c) ω = 0} = A by rw [this]
  ext ω; by_cases hω : ω ∈ A <;> simp [hω, hc]

private lemma ofLpTop_abs_le (h : Lp ℝ ∞ μ) :
    |(h : Ω →ₘ[μ] ℝ)| ≤ |toAEEqFun (μ := μ) (const μ X ‖h‖)| := by
  rw [toAEEqFun_const, abs_le_abs_iff_ae]
  filter_upwards [eNorm_ae_le_eLpNormEssSup h μ, AEEqFun.coeFn_const Ω ‖h‖] with ω hω hc
  rw [hc, Function.const_apply, abs_of_nonneg (norm_nonneg h)]
  have htop : eLpNorm h ∞ μ = eLpNormEssSup h μ := eLpNorm_exponent_top (Lp.aestronglyMeasurable h)
  simpa only [Real.eNorm_eq_ofReal_abs, ENNReal.toReal_ofReal (abs_nonneg _), Lp.norm_def, htop]
    using ENNReal.toReal_mono (htop ▸ Lp.eLpNorm_ne_top h) hω

variable (μ X) in
/-- Canonical continuous linear embedding `Lp ℝ ∞ μ →L[ℝ] X` into a Banach function space `X`. -/
def ofLpTop : Lp ℝ ∞ μ →L[ℝ] X :=
  LinearMap.mkContinuous
    { toFun := fun h ↦ ofAbsLe (ofLpTop_abs_le (μ := μ) (X := X) h)
      map_add' := fun _ _ ↦ ext (μ := μ) (by simp only [toAEEqFun_ofAbsLe, map_add,
        AddSubgroup.coe_add])
      map_smul' := fun _ _ ↦ ext (μ := μ) (by
        simp only [toAEEqFun_ofAbsLe, RingHom.id_apply, map_smul]; rfl) }
    ‖constOne μ X‖ (fun h ↦ (norm_ofAbsLe_le (ofLpTop_abs_le (μ := μ) (X := X) h)).trans_eq <| by
      rw [norm_const, abs_of_nonneg (norm_nonneg h), mul_comm])

/-- The `L⁰(μ)` class of `ofLpTop μ X h` equals `(h : Ω →ₘ[μ] ℝ)`. -/
@[simp, grind =] theorem toAEEqFun_ofLpTop (h : Lp ℝ ∞ μ) :
    toAEEqFun (μ := μ) (ofLpTop μ X h) = (h : Ω →ₘ[μ] ℝ) :=
  toAEEqFun_ofAbsLe (ofLpTop_abs_le (μ := μ) (X := X) h)

/-- Norm estimate for `ofLpTop`: `‖ofLpTop μ X h‖ ≤ ‖h‖ * ‖constOne μ X‖`. -/
theorem norm_ofLpTop_apply_le (h : Lp ℝ ∞ μ) : ‖ofLpTop μ X h‖ ≤ ‖h‖ * ‖constOne μ X‖ := by
  change ‖ofAbsLe (ofLpTop_abs_le (μ := μ) (X := X) h)‖ ≤ _
  exact (norm_ofAbsLe_le (ofLpTop_abs_le (μ := μ) (X := X) h)).trans_eq <| by
    rw [norm_const, abs_of_nonneg (norm_nonneg h)]

private lemma simpleFunc_memLp_top (s : SimpleFunc Ω ℝ) : MemLp s ∞ μ :=
  memLp_top_of_bound s.aestronglyMeasurable (∑ r ∈ s.range, |r|) (Eventually.of_forall fun ω ↦ by
    rw [Real.norm_eq_abs]; exact Finset.single_le_sum (fun r _ ↦ abs_nonneg r) (s.mem_range_self ω))

variable (μ X) in
/-- Canonical linear embedding `SimpleFunc Ω ℝ →ₗ[ℝ] X` into a Banach function space `X`. -/
def ofSimpleFunc : SimpleFunc Ω ℝ →ₗ[ℝ] X where
  toFun s := ofLpTop μ X ((simpleFunc_memLp_top (μ := μ) s).toLp s)
  map_add' _ _ := ext (μ := μ) (by simp only [toAEEqFun_ofLpTop, map_add]; rfl)
  map_smul' _ _ := ext (μ := μ) (by simp only [toAEEqFun_ofLpTop, RingHom.id_apply, map_smul]; rfl)

/-- The `L⁰(μ)` class of `ofSimpleFunc μ X s` is `AEEqFun.mk s s.aestronglyMeasurable`. -/
@[simp, grind =] theorem toAEEqFun_ofSimpleFunc (s : SimpleFunc Ω ℝ) :
    toAEEqFun (μ := μ) (ofSimpleFunc μ X s) = AEEqFun.mk s s.aestronglyMeasurable :=
  toAEEqFun_ofLpTop ((simpleFunc_memLp_top (μ := μ) s).toLp s)

/-- Representative characterization of `ofSimpleFunc μ X s`. -/
theorem coeFn_toAEEqFun_ofSimpleFunc (s : SimpleFunc Ω ℝ) :
    (toAEEqFun (μ := μ) (ofSimpleFunc μ X s) : Ω → ℝ) =ᵐ[μ] s := by
  rw [toAEEqFun_ofSimpleFunc]; exact AEEqFun.coeFn_mk _ _
end BanachFunctionSpaceCalculus

/-! ### Riesz–Fischer Almost-Everywhere Summability and Subsequential Convergence -/

section RieszFischer
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {X : Type*}
  [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  [Lattice X] [IsOrderedAddMonoid X] [PosSMulMono ℝ X] [HasSolidNorm X] [KoetheFunctionSpace μ X]

private lemma ae_finsetSum_norm_le_tail {f : ℕ → X} (hf : Summable fun k ↦ ‖f k‖) :
    ∀ᵐ ω ∂μ, ∀ N m : ℕ, ∑ k ∈ Finset.range m, ‖toAEEqFun (μ := μ) (f (k + N)) ω‖ ≤
      toAEEqFun (μ := μ) (∑' k, |f (k + N)|) ω := by
  have habs_norm : Summable fun k ↦ ‖|f k|‖ := by simpa only [norm_abs_eq_norm] using hf
  have hdom : ∀ N m : ℕ, ∑ k ∈ Finset.range m, |f (k + N)| ≤ ∑' k, |f (k + N)| := fun N m ↦ by
    have hshift : Summable fun k ↦ |f (k + N)| := .of_norm ((summable_nat_add_iff N).mpr habs_norm)
    have htend := hshift.hasSum.tendsto_sum_nat.sub
      (tendsto_const_nhds (x := ∑ k ∈ Finset.range m, |f (k + N)|))
    have hev : ∀ᶠ M in atTop,
        0 ≤ (∑ k ∈ Finset.range M, |f (k + N)|) - ∑ k ∈ Finset.range m, |f (k + N)| := by
      filter_upwards [eventually_ge_atTop m] with M hmM
      exact sub_nonneg.mpr (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hmM)
        fun _ _ _ ↦ abs_nonneg _)
    exact sub_nonneg.mp ((isClosed_nonneg (X := X)).mem_of_tendsto htend hev)
  have hae_Nm : ∀ N m : ℕ, ∀ᵐ ω ∂μ,
      ∑ k ∈ Finset.range m, ‖toAEEqFun (μ := μ) (f (k + N)) ω‖ ≤
        toAEEqFun (μ := μ) (∑' k, |f (k + N)|) ω := fun N m ↦ by
    have hle_ae := (ae_le_iff_le (μ := μ)).mpr (hdom N m); rw [map_sum] at hle_ae
    have h2 : ∀ k ∈ Finset.range m, (toAEEqFun (μ := μ) |f (k + N)| : Ω → ℝ) =ᵐ[μ]
        fun ω ↦ ‖toAEEqFun (μ := μ) (f (k + N)) ω‖ := fun k _ ↦ by
      rw [toAEEqFun_abs]
      filter_upwards [AEEqFun.coeFn_abs (toAEEqFun (μ := μ) (f (k + N)))] with ω hω
      rw [hω, Real.norm_eq_abs]
    filter_upwards [hle_ae, AEEqFun.coeFn_fun_finsetSum (Finset.range m)
      (fun k ↦ toAEEqFun (μ := μ) |f (k + N)|), (Finset.range m).eventually_all.mpr h2]
      with ω hleω hω₁ hω₂
    rwa [hω₁, Finset.sum_congr rfl fun k hk ↦ hω₂ k hk] at hleω
  simpa only [ae_all_iff] using hae_Nm

/-- **Riesz–Fischer almost-everywhere absolute summability**: `∑' k, ‖f k‖ < ∞` implies
`μ`-a.e. summability of `k ↦ ‖toAEEqFun (f k) ω‖`. -/
theorem ae_summable_norm_toAEEqFun {f : ℕ → X} (hf : Summable fun k ↦ ‖f k‖) :
    ∀ᵐ ω ∂μ, Summable fun k ↦ ‖toAEEqFun (μ := μ) (f k) ω‖ := by
  filter_upwards [ae_finsetSum_norm_le_tail (μ := μ) hf] with ω hω
  exact summable_of_sum_range_le (fun _ ↦ norm_nonneg _) fun m ↦ by
    simpa only [Nat.add_zero] using hω 0 m

/-- **Riesz–Fischer almost-everywhere series representation**: if `∑' k, ‖f k‖ < ∞` in `X`, then
`toAEEqFun (∑' k, f k)` agrees `μ`-a.e. with `ω ↦ ∑' k, toAEEqFun (f k) ω`. -/
theorem ae_toAEEqFun_tsum {f : ℕ → X} (hf : Summable fun k ↦ ‖f k‖) :
    ∀ᵐ ω ∂μ, toAEEqFun (μ := μ) (∑' k, f k) ω = ∑' k, toAEEqFun (μ := μ) (f k) ω := by
  have habs_norm : Summable fun k ↦ ‖|f k|‖ := by simpa only [norm_abs_eq_norm] using hf
  have htail_ae := ae_finsetSum_norm_le_tail (μ := μ) hf
  have hsum_ae := ae_summable_norm_toAEEqFun (μ := μ) hf
  let s : Ω → ℝ := fun ω ↦ ∑' k, toAEEqFun (μ := μ) (f k) ω
  have hs_tendsto : ∀ᵐ ω ∂μ,
      Tendsto (fun N ↦ ∑ k ∈ Finset.range N, toAEEqFun (μ := μ) (f k) ω) atTop (nhds (s ω)) := by
    filter_upwards [hsum_ae] with ω hω using hω.of_norm.hasSum.tendsto_sum_nat
  have hs_meas : AEStronglyMeasurable s μ :=
    aestronglyMeasurable_of_tendsto_ae atTop (fun N ↦ by fun_prop) hs_tendsto
  have hs_dom : |AEEqFun.mk s hs_meas| ≤ |toAEEqFun (μ := μ) (∑' k, |f k|)| := by
    rw [abs_le_abs_iff_ae]
    filter_upwards [htail_ae, hsum_ae, AEEqFun.coeFn_mk s hs_meas] with ω hω hsum_ω hmk
    rw [hmk]; exact (Real.norm_eq_abs _ ▸ norm_tsum_le_tsum_norm hsum_ω).trans
      ((hsum_ω.tsum_le_of_sum_range_le fun m ↦ by
        simpa only [Nat.add_zero] using hω 0 m).trans (le_abs_self _))
  let S' : X := ofAbsLe hs_dom
  have hS'_diff : ∀ N : ℕ, ‖S' - ∑ k ∈ Finset.range N, f k‖ ≤ ∑' k, ‖f (k + N)‖ := fun N ↦ by
    have habs_le : |toAEEqFun (μ := μ) (S' - ∑ k ∈ Finset.range N, f k)| ≤
        |toAEEqFun (μ := μ) (∑' k, |f (k + N)|)| := by
      rw [map_sub, toAEEqFun_ofAbsLe, map_sum, abs_le_abs_iff_ae]
      filter_upwards [htail_ae, hsum_ae, AEEqFun.coeFn_mk s hs_meas,
        AEEqFun.coeFn_sub (AEEqFun.mk s hs_meas) (∑ k ∈ Finset.range N, toAEEqFun (μ := μ) (f k)),
        AEEqFun.coeFn_fun_finsetSum (Finset.range N) (fun k ↦ toAEEqFun (μ := μ) (f k))]
        with ω hω hsum_ω hmk hsub hfin
      rw [hsub, Pi.sub_apply, hmk, hfin,
        (eq_sub_of_add_eq' (hsum_ω.of_norm.sum_add_tsum_nat_add N)).symm]
      have hsh : Summable fun k ↦ ‖toAEEqFun (μ := μ) (f (k + N)) ω‖ :=
        (summable_nat_add_iff N).mpr hsum_ω
      exact (Real.norm_eq_abs _ ▸ norm_tsum_le_tsum_norm hsh).trans
        ((hsh.tsum_le_of_sum_range_le (hω N)).trans (le_abs_self _))
    calc ‖S' - ∑ k ∈ Finset.range N, f k‖
        ≤ ‖∑' k, |f (k + N)|‖ := norm_le_norm_of_abs_toAEEqFun_le (μ := μ) habs_le
      _ ≤ ∑' k, ‖|f (k + N)|‖ := norm_tsum_le_tsum_norm ((summable_nat_add_iff N).mpr habs_norm)
      _ = ∑' k, ‖f (k + N)‖ := by simp_rw [norm_abs_eq_norm]
  have htail_zero : Tendsto (fun N ↦ ∑' k, ‖f (k + N)‖) atTop (nhds 0) := by
    rw [show (fun N ↦ ∑' k, ‖f (k + N)‖) = fun N ↦ (∑' k, ‖f k‖) - ∑ k ∈ Finset.range N, ‖f k‖ from
      funext fun N ↦ eq_sub_of_add_eq' (hf.sum_add_tsum_nat_add N), ← sub_self (∑' k, ‖f k‖)]
    exact tendsto_const_nhds.sub hf.hasSum.tendsto_sum_nat
  have hS'_tendsto : Tendsto (fun N ↦ ∑ k ∈ Finset.range N, f k) atTop (nhds S') :=
    tendsto_iff_norm_sub_tendsto_zero.mpr <| squeeze_zero (fun _ ↦ norm_nonneg _)
      (fun N ↦ by simpa only [norm_sub_rev] using hS'_diff N) htail_zero
  rw [tendsto_nhds_unique (Summable.of_norm hf).hasSum.tendsto_sum_nat hS'_tendsto]
  change (toAEEqFun (μ := μ) (ofAbsLe hs_dom) : Ω → ℝ) =ᵐ[μ] s
  rw [toAEEqFun_ofAbsLe]; exact AEEqFun.coeFn_mk s hs_meas

/-- Triangle inequality in `L⁰(μ)` for absolutely summable series in `X`. -/
theorem abs_toAEEqFun_tsum_le {f : ℕ → X} (hf : Summable fun k ↦ ‖f k‖) :
    |toAEEqFun (μ := μ) (∑' k, f k)| ≤ toAEEqFun (μ := μ) (∑' k, |f k|) := by
  have habs_norm : Summable fun k ↦ ‖|f k|‖ := by simpa only [norm_abs_eq_norm] using hf
  have habs_k_ae : ∀ k, ∀ᵐ ω ∂μ,
      toAEEqFun (μ := μ) |f k| ω = ‖toAEEqFun (μ := μ) (f k) ω‖ := fun k ↦ by
    rw [toAEEqFun_abs]; filter_upwards [AEEqFun.coeFn_abs (toAEEqFun (μ := μ) (f k))] with ω hω
    rw [hω, Real.norm_eq_abs]
  rw [← AEEqFun.coeFn_le]
  filter_upwards [ae_summable_norm_toAEEqFun (μ := μ) hf, ae_toAEEqFun_tsum (μ := μ) hf,
    ae_toAEEqFun_tsum (μ := μ) habs_norm, AEEqFun.coeFn_abs (toAEEqFun (μ := μ) (∑' k, f k)),
    ae_all_iff.mpr habs_k_ae] with ω hsum_ω htsum₁ htsum₂ habs_ω habs_k
  rw [habs_ω, htsum₁, htsum₂]
  calc |∑' k, toAEEqFun (μ := μ) (f k) ω|
      ≤ ∑' k, ‖toAEEqFun (μ := μ) (f k) ω‖ := by
        simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm hsum_ω
    _ = ∑' k, toAEEqFun (μ := μ) |f k| ω := tsum_congr fun k ↦ (habs_k k).symm

/-- **Riesz–Fischer subsequential almost-everywhere convergence**: norm convergence in `X` implies
existence of a strictly increasing subsequence converging `μ`-almost everywhere. -/
theorem exists_subseq_ae_tendsto_of_tendsto {g : ℕ → X} {g₀ : X} (hg : Tendsto g atTop (nhds g₀)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ᵐ ω ∂μ,
      Tendsto (fun k ↦ toAEEqFun (μ := μ) (g (φ k)) ω) atTop (nhds (toAEEqFun (μ := μ) g₀ ω)) := by
  have hnorm := tendsto_iff_norm_sub_tendsto_zero.mp hg
  have hev : ∀ k : ℕ, ∃ N : ℕ, ∀ n ≥ N, ‖g n - g₀‖ < ((1 : ℝ) / 2) ^ k := fun k ↦
    eventually_atTop.mp (hnorm.eventually (gt_mem_nhds (by positivity)))
  let φ : ℕ → ℕ := Nat.rec (hev 0).choose fun k prev ↦ max (prev + 1) (hev (k + 1)).choose
  have hφ_mono : StrictMono φ := strictMono_nat_of_lt_succ fun k ↦
    lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_left _ _)
  have hφ_lt : ∀ k, ‖g (φ k) - g₀‖ < ((1 : ℝ) / 2) ^ k := fun k ↦ by
    cases k with
    | zero => exact (hev 0).choose_spec _ le_rfl
    | succ k => exact (hev (k + 1)).choose_spec _ (le_max_right _ _)
  have hsum : Summable fun k ↦ ‖g (φ k) - g₀‖ :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ (hφ_lt k).le) summable_geometric_two
  refine ⟨φ, hφ_mono, ?_⟩
  filter_upwards [ae_summable_norm_toAEEqFun (μ := μ) hsum,
    ae_all_iff.mpr fun k ↦ (map_sub (toAEEqFun (μ := μ)) (g (φ k)) g₀) ▸
      AEEqFun.coeFn_sub (toAEEqFun (μ := μ) (g (φ k))) (toAEEqFun (μ := μ) g₀)]
    with ω hsum_ω hsub_ω
  rw [tendsto_iff_norm_sub_tendsto_zero]
  exact (hsum_ω.congr fun k ↦ by rw [hsub_ω k, Pi.sub_apply]).tendsto_atTop_zero
end RieszFischer

end KoetheFunctionSpace

/-! ### Isometric Fatou Norm Corollaries -/

namespace HasIsometricFatouProperty
section Corollaries
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {X : Type*}
  [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  [Lattice X] [IsOrderedAddMonoid X] [PosSMulMono ℝ X] [HasSolidNorm X]
  [KoetheFunctionSpace μ X] [HasIsometricFatouProperty μ X]

/-- Under `HasIsometricFatouProperty`, monotone `μ`-a.e. convergence yields `‖h‖ ≤ ⨆ n, ‖f n‖`. -/
theorem norm_le_ciSup {f : ℕ → X} {h : X}
    (hf : Monotone f) (hbdd : BddAbove (Set.range fun n ↦ ‖f n‖))
    (hae : ∀ᵐ ω ∂μ, Filter.Tendsto (fun n ↦ KoetheFunctionSpace.toAEEqFun (μ := μ) (f n) ω)
      Filter.atTop (nhds (KoetheFunctionSpace.toAEEqFun (μ := μ) h ω))) : ‖h‖ ≤ ⨆ n, ‖f n‖ := by
  obtain ⟨h', hh', hbound⟩ := exists_toAEEqFun_eq_and_norm_le_of_monotone hf hbdd hae
  exact (KoetheFunctionSpace.ext hh' : h' = h) ▸ hbound (⨆ n, ‖f n‖) (fun n ↦ le_ciSup hbdd n)

/-- Under `HasIsometricFatouProperty`, monotone nonnegative `μ`-a.e. convergence yields
`‖h‖ = ⨆ n, ‖f n‖`. -/
theorem norm_eq_ciSup_of_nonneg {f : ℕ → X} {h : X}
    (hf : Monotone f) (hf0 : 0 ≤ f 0) (hbdd : BddAbove (Set.range fun n ↦ ‖f n‖))
    (hae : ∀ᵐ ω ∂μ, Filter.Tendsto (fun n ↦ KoetheFunctionSpace.toAEEqFun (μ := μ) (f n) ω)
      Filter.atTop (nhds (KoetheFunctionSpace.toAEEqFun (μ := μ) h ω))) : ‖h‖ = ⨆ n, ‖f n‖ := by
  refine le_antisymm (norm_le_ciSup hf hbdd hae) (ciSup_le fun n ↦ ?_)
  have hall : ∀ᵐ ω ∂μ, ∀ m, n ≤ m → KoetheFunctionSpace.toAEEqFun (μ := μ) (f n) ω ≤
      KoetheFunctionSpace.toAEEqFun (μ := μ) (f m) ω := by
    rw [ae_all_iff]; intro m; by_cases hnm : n ≤ m
    · filter_upwards [(KoetheFunctionSpace.ae_le_iff_le (μ := μ)).mpr (hf hnm)] with ω hω _ using hω
    · exact Eventually.of_forall fun _ h ↦ (hnm h).elim
  have hfn_le_h : f n ≤ h := by
    rw [← KoetheFunctionSpace.ae_le_iff_le (μ := μ)]
    filter_upwards [hall, hae] with ω hω hlim
    exact ge_of_tendsto hlim (eventually_atTop.mpr ⟨n, hω⟩)
  have hfn_nn : 0 ≤ f n := hf0.trans (hf (Nat.zero_le n))
  exact HasSolidNorm.solid ((abs_of_nonneg hfn_nn).trans_le
    (hfn_le_h.trans_eq (abs_of_nonneg (hfn_nn.trans hfn_le_h)).symm))
end Corollaries
end HasIsometricFatouProperty

/-! ### Canonical `Lp ℝ p μ` Instances and Sharpness Witnesses -/

namespace Lp
section Instances
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {p : ℝ≥0∞}

/-- For `1 ≤ p ≤ ∞`, `Lp ℝ p μ` is a Köthe function space over `(Ω, μ)`. -/
instance instKoetheFunctionSpace [Fact (1 ≤ p)] : KoetheFunctionSpace μ (Lp ℝ p μ) where
  toAEEqFun := (LpSubmodule ℝ ℝ p μ).subtype
  toAEEqFun_injective := Subtype.val_injective
  le_iff_toAEEqFun_le _ _ := Iff.rfl
  exists_of_abs_le h g hle := by
    change |h| ≤ |(g : Ω →ₘ[μ] ℝ)| at hle
    have hae : ∀ᵐ ω ∂μ, ‖h ω‖ ≤ ‖(g : Ω → ℝ) ω‖ := by
      filter_upwards [AEEqFun.coeFn_le.mpr hle, AEEqFun.coeFn_abs h,
        AEEqFun.coeFn_abs (g : Ω →ₘ[μ] ℝ)] with ω hω habs₁ habs₂
      simpa only [Real.norm_eq_abs, habs₁, habs₂] using hω
    exact ⟨⟨h, Lp.mem_Lp_iff_memLp.mpr ((Lp.memLp g).norm.mono' h.aestronglyMeasurable hae)⟩, rfl⟩
end Instances
end Lp

/-- For `f : Lp ℝ p μ`, `KoetheFunctionSpace.toAEEqFun f` is definitionally `(f : Ω →ₘ[μ] ℝ)`. -/
@[simp, grind =] theorem KoetheFunctionSpace.toAEEqFun_lp {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {p : ℝ≥0∞} [Fact (1 ≤ p)] (f : Lp ℝ p μ) :
    KoetheFunctionSpace.toAEEqFun (μ := μ) f = (f : Ω →ₘ[μ] ℝ) := rfl

namespace Lp
section FatouAndBanach
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {p : ℝ≥0∞}

/-- For `1 ≤ p ≤ ∞`, `Lp ℝ p μ` satisfies the isometric Fatou property over `(Ω, μ)`. -/
instance instHasIsometricFatouProperty [Fact (1 ≤ p)] :
    HasIsometricFatouProperty μ (Lp ℝ p μ) where
  exists_toAEEqFun_eq_and_norm_le_of_monotone {f g} _ hbdd hae := by
    have heLp_le : ∀ C : ℝ, (∀ n, ‖f n‖ ≤ C) → eLpNorm g p μ ≤ ENNReal.ofReal C := fun C hC ↦ by
      refine (Lp.eLpNorm_lim_le_liminf_eLpNorm (fun n ↦ Lp.aestronglyMeasurable (f n))
        g g.aestronglyMeasurable hae).trans ?_
      refine liminf_le_of_le ⟨0, Eventually.of_forall fun _ ↦ by positivity⟩ fun b hb ↦ ?_
      obtain ⟨n, hn⟩ := hb.exists
      exact hn.trans ((ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top (f n))) ▸
        ENNReal.ofReal_le_ofReal (hC n))
    obtain ⟨M, hM⟩ := hbdd
    have hg_lt : eLpNorm g p μ < ∞ :=
      (heLp_le M fun n ↦ hM (Set.mem_range_self n)).trans_lt ENNReal.ofReal_lt_top
    have hp : p ≠ 0 := (zero_lt_one.trans_le Fact.out).ne'
    refine ⟨⟨g, (Lp.mem_Lp_iff_eLpNorm_lt_top_of_ne_zero hp).mpr hg_lt⟩, rfl, fun C hC ↦ ?_⟩
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top (heLp_le C hC)).trans_eq
      (ENNReal.toReal_ofReal ((norm_nonneg (f 0)).trans (hC 0)))

/-- `Lp ℝ ∞ μ` is unconditionally a Banach function space over any measure space `(Ω, μ)`. -/
instance instIsBanachFunctionSpaceTop : IsBanachFunctionSpace μ (Lp ℝ ∞ μ) where
  exists_toAEEqFun_eq_const_one :=
    ⟨⟨AEEqFun.const Ω (1 : ℝ),
      (Lp.mem_Lp_iff_eLpNorm_lt_top_of_ne_zero ENNReal.top_ne_zero).mpr
        (memLp_top_const (1 : ℝ)).eLpNorm_mk_lt_top⟩, rfl⟩

/-- Over a finite measure space `(Ω, μ)`, `Lp ℝ p μ` is a Banach function space for `1 ≤ p ≤ ∞`. -/
instance instIsBanachFunctionSpaceOfIsFiniteMeasure [Fact (1 ≤ p)] [IsFiniteMeasure μ] :
    IsBanachFunctionSpace μ (Lp ℝ p μ) where
  exists_toAEEqFun_eq_const_one :=
    ⟨⟨AEEqFun.const Ω (1 : ℝ), Lp.const_mem_Lp Ω μ (1 : ℝ)⟩, rfl⟩
end FatouAndBanach
end Lp

/-! ### Concrete Positive and Negative Lebesgue Witnesses -/

/-- `Lp ℝ 2 (volume.restrict (Set.Icc 0 1))` is a nontrivial `IsBanachFunctionSpace` with
`HasIsometricFatouProperty`. -/
theorem nontrivial_and_isBanachFunctionSpace_lp_two_Icc :
    Nontrivial (Lp ℝ 2 ((volume : Measure ℝ).restrict (Set.Icc (0 : ℝ) 1))) ∧
      IsBanachFunctionSpace ((volume : Measure ℝ).restrict (Set.Icc (0 : ℝ) 1))
        (Lp ℝ 2 ((volume : Measure ℝ).restrict (Set.Icc (0 : ℝ) 1))) ∧
      HasIsometricFatouProperty ((volume : Measure ℝ).restrict (Set.Icc (0 : ℝ) 1))
        (Lp ℝ 2 ((volume : Measure ℝ).restrict (Set.Icc (0 : ℝ) 1))) := by
  let μ₀ : Measure ℝ := (volume : Measure ℝ).restrict (Set.Icc (0 : ℝ) 1)
  have hfin : Fact ((volume : Measure ℝ) (Set.Icc (0 : ℝ) 1) < ∞) := ⟨measure_Icc_lt_top⟩
  have hbfs : IsBanachFunctionSpace μ₀ (Lp ℝ 2 μ₀) := inferInstance
  refine ⟨⟨KoetheFunctionSpace.constOne μ₀ (Lp ℝ 2 μ₀), 0, fun h0 ↦ ?_⟩, hbfs, inferInstance⟩
  have hμ₀_univ : μ₀ Set.univ ≠ 0 := by rw [Measure.restrict_apply_univ, Real.volume_Icc]; norm_num
  have h0' := (KoetheFunctionSpace.indicatorConst_univ (μ := μ₀) (X := Lp ℝ 2 μ₀) (1 : ℝ)).trans
    ((KoetheFunctionSpace.const_one (μ := μ₀) (X := Lp ℝ 2 μ₀)).trans h0)
  exact hμ₀_univ ((KoetheFunctionSpace.indicatorConst_eq_zero_iff
    (μ := μ₀) (X := Lp ℝ 2 μ₀) MeasurableSet.univ one_ne_zero).mp h0')

/-- `Lp ℝ 1 (volume : Measure ℝ)` is not a Banach function space (`1 ∉ L¹(ℝ)`). -/
theorem not_isBanachFunctionSpace_lp_one_real :
    ¬ IsBanachFunctionSpace (volume : Measure ℝ) (Lp ℝ 1 (volume : Measure ℝ)) := by
  rintro ⟨u, hu⟩
  let c1 : ℝ →ₘ[volume] ℝ := AEEqFun.const ℝ (1 : ℝ)
  have hmem : c1 ∈ Lp ℝ 1 (volume : Measure ℝ) := by
    rw [show c1 = (u : ℝ →ₘ[volume] ℝ) from hu.symm]; exact u.property
  rw [Lp.mem_Lp_iff_eLpNorm_lt_top_of_ne_zero one_ne_zero] at hmem
  have heLp : eLpNorm c1 1 (volume : Measure ℝ) = ∞ := by
    change eLpNorm (AEEqFun.mk (fun _ : ℝ ↦ (1 : ℝ)) aestronglyMeasurable_const)
      1 (volume : Measure ℝ) = ∞
    rw [eLpNorm_aeeqFun, eLpNorm_const (1 : ℝ) one_ne_zero (NeZero.ne (volume : Measure ℝ))]; simp
  exact (heLp ▸ hmem).false

end MeasureTheory
