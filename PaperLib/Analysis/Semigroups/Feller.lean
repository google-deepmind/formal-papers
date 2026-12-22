module

public import Mathlib.Topology.ContinuousMap.Compact
public import TauCeti.Analysis.Semigroups.Dissipative.Basic

import PaperLib.Analysis.Semigroups.Approximation
import PaperLib.Analysis.Semigroups.Ergodic
import Mathlib.Analysis.Convex.Cone.Basic
import TauCeti.Analysis.Semigroups.Generation.LumerPhillips
import TauCeti.LinearAlgebra.LinearPMap.Basic

/-!
# Feller Semigroups, the Positive Maximum Principle, and Generator Maximality

This module develops the Feller semigroup generation theorem on `C(K, ℝ)` for a compact
topological space `K`, together with the algebraic maximality criterion for extensions of
semigroup generators.

1. **Generator maximality**: for partial linear maps `A ≤ B` over a ring `R`, surjectivity of
   `lam • I - A` combined with injectivity of `lam • I - B` forces `A = B`. Applied to a
   `C₀`-semigroup `S` with growth bound `(ω, M)` and any `lam > ω`, any operator `A ≤ S.generator`
   for which `lam • I - A` is surjective coincides with `S.generator`.
2. **Positive maximum principle, positivity, conservativity, and Feller generators**: predicates
   `SatisfiesPositiveMaxPrinciple`, `IsPositiveSemigroup`, `IsConservativeSemigroup`, and
   `IsFellerGenerator` on `C(K, ℝ)` with definitional unfolding lemmas, uniqueness of the
   generated Feller semigroup, and the positive minimum principle for generators of positive
   semigroups.
3. **Feller–Miyadera / Kallenberg generation theorem**: on `C(K, ℝ)` with `K` compact, the
   positive maximum principle implies dissipativity and resolvent positivity `R(lam, A) g ≥ 0`
   whenever `g ≥ 0` and `lam > 0`. Combined with dense domain and a single positive surjectivity
   witness `lam • I - A : D(A) → C(K, ℝ)`, the Lumer–Phillips theorem and closed convex cone
   resolvent invariance produce a unique positive contraction semigroup with generator `A`.
   Conversely, every Feller generator satisfies the positive maximum principle, yielding a full
   characterization. Conservativity `S(t) 1 = 1` is equivalent to `1 ∈ D(A)` with `A 1 = 0`.
4. **Non-vacuity and sharpness witnesses on `C(Bool, ℝ)`**: the two-state flip generator
   `f ↦ (fun b ↦ f (!b) - f b)` generates a conservative Feller semigroup; the killing generator
   `f ↦ -f` generates a non-conservative Feller semigroup; the identity operator `f ↦ f` is
   densely defined with `2 • I - A` surjective yet violates the positive maximum principle and is
   not a Feller generator; and the negated swap operator generates a non-positive `C₀`-semigroup.

## Main declarations

* `TauCeti.Semigroups.StronglyContinuousSemigroup.generator_eq_of_le_of_surjective`,
  `TauCeti.Semigroups.ContractionSemigroup.generator_eq_of_le_of_surjective`.
* `Semigroups.SatisfiesPositiveMaxPrinciple`,
  `Semigroups.IsPositiveSemigroup`,
  `Semigroups.IsConservativeSemigroup`,
  `Semigroups.IsFellerGenerator`,
  `Semigroups.IsFellerGenerator.existsUnique`,
  `Semigroups.IsPositiveSemigroup.generator_nonneg_of_eq_zero`.
* `Semigroups.SatisfiesPositiveMaxPrinciple.isDissipative`,
  `Semigroups.SatisfiesPositiveMaxPrinciple.nonneg_of_smul_sub_nonneg`,
  `Semigroups.SatisfiesPositiveMaxPrinciple.resolvent_nonneg`,
  `Semigroups.SatisfiesPositiveMaxPrinciple.isMDissipative_of_surjective`,
  `Semigroups.SatisfiesPositiveMaxPrinciple.isFellerGenerator_of_dense_surjective`,
  `Semigroups.IsFellerGenerator.satisfiesPositiveMaxPrinciple`,
  `Semigroups.isFellerGenerator_iff_dense_pmp_surjective`,
  `Semigroups.isConservativeSemigroup_iff_generator_one_eq_zero`,
  `Semigroups.isConservativeSemigroup_of_generator_one_eq_zero`.
* `Semigroups.twoStateFlipGenerator`,
  `Semigroups.twoStateFlipGenerator_isFellerGenerator`,
  `Semigroups.twoStateFlipGenerator_exists_conservative_feller`,
  `Semigroups.killingGenerator_feller_not_conservative`,
  `Semigroups.id_not_satisfiesPositiveMaxPrinciple`,
  `Semigroups.id_not_isFellerGenerator`,
  `Semigroups.exists_dense_surjective_not_isFellerGenerator`,
  `Semigroups.negSwap_not_isPositiveSemigroup`.

## References

* Adam Bobrowski, Elżbieta Ratajczyk, *From snapping out Brownian motions to Walsh's spider
  processes on star-like graphs*, arXiv:2406.16800 (2025) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter Set
open scoped NNReal Topology

/-! ### Generator maximality from containment and surjectivity -/

namespace TauCeti.Semigroups

section GeneratorMaximality

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]

/-- **Generator maximality for `C₀`-semigroups**: if `S` has growth bound `(ω, M)`, `ω < lam`,
`A ≤ S.generator`, and `lam • I - A` maps `A.domain` onto `X`, then `A = S.generator`. -/
theorem StronglyContinuousSemigroup.generator_eq_of_le_of_surjective
    (S : StronglyContinuousSemigroup X) {ω M lam : ℝ}
    (hb : S.HasGrowthBound ω M) (hlam : ω < lam) {A : X →ₗ.[ℝ] X}
    (hAB : A ≤ S.generator)
    (hsurj : Function.Surjective fun x : A.domain ↦ lam • (x : X) - A x) :
    A = S.generator :=
  LinearPMap.eq_of_le_of_smul_sub_surjective_of_injective hAB hsurj
    (S.smul_sub_generator_bijective hb hlam).injective

/-- **Generator maximality for contraction semigroups**: if `0 < lam`, `A ≤ S.generator`, and
`lam • I - A` maps `A.domain` onto `X`, then `A = S.generator`. -/
theorem ContractionSemigroup.generator_eq_of_le_of_surjective
    (S : ContractionSemigroup X) {lam : ℝ} (hlam : 0 < lam) {A : X →ₗ.[ℝ] X}
    (hAB : A ≤ S.toStronglyContinuousSemigroup.generator)
    (hsurj : Function.Surjective fun x : A.domain ↦ lam • (x : X) - A x) :
    A = S.toStronglyContinuousSemigroup.generator :=
  S.toStronglyContinuousSemigroup.generator_eq_of_le_of_surjective S.hasGrowthBound hlam hAB hsurj

end GeneratorMaximality

end TauCeti.Semigroups

namespace Semigroups

open TauCeti.Semigroups

/-! ### Positive maximum principle, positivity, conservativity, and Feller generators -/

section PositiveMaxPrincipleBasic

variable {K : Type*} [TopologicalSpace K]

/-- An unbounded linear operator `A` on `C(K, ℝ)` satisfies the **positive maximum principle**
if whenever `f ∈ D(A)` attains a nonnegative global maximum at `x₀ ∈ K`, we have `A f x₀ ≤ 0`. -/
@[expose]
def SatisfiesPositiveMaxPrinciple (A : C(K, ℝ) →ₗ.[ℝ] C(K, ℝ)) : Prop :=
  ∀ f : A.domain, ∀ x₀ : K, 0 ≤ (f : C(K, ℝ)) x₀ →
    (∀ x : K, (f : C(K, ℝ)) x ≤ (f : C(K, ℝ)) x₀) → A f x₀ ≤ 0

theorem satisfiesPositiveMaxPrinciple_def (A : C(K, ℝ) →ₗ.[ℝ] C(K, ℝ)) :
    SatisfiesPositiveMaxPrinciple A =
      (∀ f : A.domain, ∀ x₀ : K, 0 ≤ (f : C(K, ℝ)) x₀ →
        (∀ x : K, (f : C(K, ℝ)) x ≤ (f : C(K, ℝ)) x₀) → A f x₀ ≤ 0) :=
  rfl

@[simp, grind =]
theorem satisfiesPositiveMaxPrinciple_iff {A : C(K, ℝ) →ₗ.[ℝ] C(K, ℝ)} :
    SatisfiesPositiveMaxPrinciple A ↔
      ∀ f : A.domain, ∀ x₀ : K, 0 ≤ (f : C(K, ℝ)) x₀ →
        (∀ x : K, (f : C(K, ℝ)) x ≤ (f : C(K, ℝ)) x₀) → A f x₀ ≤ 0 :=
  Iff.rfl

/-- The positive maximum principle passes to restrictions `A ≤ B`. -/
theorem SatisfiesPositiveMaxPrinciple.of_le {A B : C(K, ℝ) →ₗ.[ℝ] C(K, ℝ)}
    (hB : SatisfiesPositiveMaxPrinciple B) (hAB : A ≤ B) :
    SatisfiesPositiveMaxPrinciple A := by
  intro f x₀ hfx₀ hmax
  obtain ⟨g, hgcoe, hgval⟩ := LinearPMap.exists_of_le hAB f
  exact hgval ▸ hB g x₀ (hgcoe ▸ hfx₀) (fun x ↦ hgcoe ▸ hmax x)

/-- Nonnegative scalar multiples preserve the positive maximum principle. -/
theorem SatisfiesPositiveMaxPrinciple.smul {A : C(K, ℝ) →ₗ.[ℝ] C(K, ℝ)}
    (hA : SatisfiesPositiveMaxPrinciple A) {c : ℝ} (hc : 0 ≤ c) :
    SatisfiesPositiveMaxPrinciple (c • A) := by
  intro f x₀ hfx₀ hmax
  rw [LinearPMap.smul_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
  exact mul_nonpos_of_nonneg_of_nonpos hc (hA f x₀ hfx₀ hmax)

/-- The zero operator on `C(K, ℝ)` satisfies the positive maximum principle. -/
theorem satisfiesPositiveMaxPrinciple_zero :
    SatisfiesPositiveMaxPrinciple (0 : C(K, ℝ) →ₗ.[ℝ] C(K, ℝ)) :=
  fun _ _ _ _ ↦ by simp

end PositiveMaxPrincipleBasic

section FellerPredicates

variable {K : Type*} [TopologicalSpace K] [CompactSpace K]

/-- A `C₀`-semigroup `S` on `C(K, ℝ)` is **positive** if `S(t) f ≥ 0` pointwise for every
nonnegative `f ∈ C(K, ℝ)` and every `t ≥ 0`. -/
@[expose]
def IsPositiveSemigroup (S : StronglyContinuousSemigroup C(K, ℝ)) : Prop :=
  ∀ (t : ℝ≥0) (f : C(K, ℝ)), (∀ x : K, 0 ≤ f x) → ∀ x : K, 0 ≤ S t f x

theorem isPositiveSemigroup_def (S : StronglyContinuousSemigroup C(K, ℝ)) :
    IsPositiveSemigroup S =
      (∀ (t : ℝ≥0) (f : C(K, ℝ)), (∀ x : K, 0 ≤ f x) → ∀ x : K, 0 ≤ S t f x) :=
  rfl

@[simp, grind =]
theorem isPositiveSemigroup_iff {S : StronglyContinuousSemigroup C(K, ℝ)} :
    IsPositiveSemigroup S ↔
      ∀ (t : ℝ≥0) (f : C(K, ℝ)), (∀ x : K, 0 ≤ f x) → ∀ x : K, 0 ≤ S t f x :=
  Iff.rfl

/-- Pointwise evaluation form of `IsPositiveSemigroup`. -/
theorem IsPositiveSemigroup.apply_nonneg {S : StronglyContinuousSemigroup C(K, ℝ)}
    (hS : IsPositiveSemigroup S) (t : ℝ≥0) {f : C(K, ℝ)} (hf : ∀ x : K, 0 ≤ f x) (x : K) :
    0 ≤ S t f x :=
  hS t f hf x

/-- Positive semigroups on `C(K, ℝ)` are pointwise order-preserving. -/
theorem IsPositiveSemigroup.mono {S : StronglyContinuousSemigroup C(K, ℝ)}
    (hS : IsPositiveSemigroup S) (t : ℝ≥0) {f g : C(K, ℝ)} (hfg : ∀ x : K, f x ≤ g x) (x : K) :
    S t f x ≤ S t g x := by
  have hdiff : 0 ≤ S t (g - f) x := hS t (g - f) (fun y ↦ sub_nonneg.mpr (hfg y)) x
  rwa [map_sub, FunLike.coe_sub, Pi.sub_apply, sub_nonneg] at hdiff

/-- Real-time characterization of positivity for a `C₀`-semigroup on `C(K, ℝ)`. -/
theorem isPositiveSemigroup_iff_realOperator {S : StronglyContinuousSemigroup C(K, ℝ)} :
    IsPositiveSemigroup S ↔
      ∀ (t : ℝ) (f : C(K, ℝ)), (∀ x : K, 0 ≤ f x) → ∀ x : K, 0 ≤ S.realOperator t f x :=
  ⟨fun hS t f hf x ↦ S.realOperator_def t ▸ hS t.toNNReal f hf x,
   fun hS t f hf x ↦ by simpa only [S.realOperator_coe] using hS (t : ℝ) f hf x⟩

/-- **Positive minimum principle** for generators of positive `C₀`-semigroups on `C(K, ℝ)`: if `f`
in the generator domain is nonnegative everywhere and vanishes at `x₀`, then `A f x₀ ≥ 0`. -/
theorem IsPositiveSemigroup.generator_nonneg_of_eq_zero {S : StronglyContinuousSemigroup C(K, ℝ)}
    (hS : IsPositiveSemigroup S) (f : S.generator.domain) {x₀ : K}
    (hf : ∀ x : K, 0 ≤ (f : C(K, ℝ)) x) (hfx₀ : (f : C(K, ℝ)) x₀ = 0) :
    0 ≤ S.generator f x₀ := by
  have hdom : (f : C(K, ℝ)) ∈ S.domain := by rw [← S.generator_domain]; exact f.property
  have hlim : Tendsto
      (fun t : ℝ ↦ ((1 / t) • (S.realOperator t (f : C(K, ℝ)) - (f : C(K, ℝ)))) x₀)
      (𝓝[>] 0) (𝓝 (S.generator f x₀)) :=
    ((continuous_eval_const (F := C(K, ℝ)) x₀).tendsto (S.generator f)).comp
      (S.generator_tendsto ⟨(f : C(K, ℝ)), hdom⟩)
  refine ge_of_tendsto hlim ?_
  filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
  rw [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, FunLike.coe_sub, Pi.sub_apply,
    hfx₀, sub_zero]
  exact mul_nonneg (one_div_nonneg.mpr ht.le)
    ((isPositiveSemigroup_iff_realOperator.mp hS) t (f : C(K, ℝ)) hf x₀)

/-- A `C₀`-semigroup `S` on `C(K, ℝ)` is **conservative** (Markovian) if `S(t) 1 = 1` for every
`t ≥ 0`. -/
@[expose]
def IsConservativeSemigroup (S : StronglyContinuousSemigroup C(K, ℝ)) : Prop :=
  ∀ t : ℝ≥0, S t 1 = 1

theorem isConservativeSemigroup_def (S : StronglyContinuousSemigroup C(K, ℝ)) :
    IsConservativeSemigroup S = (∀ t : ℝ≥0, S t 1 = 1) :=
  rfl

@[simp, grind =]
theorem isConservativeSemigroup_iff {S : StronglyContinuousSemigroup C(K, ℝ)} :
    IsConservativeSemigroup S ↔ ∀ t : ℝ≥0, S t 1 = 1 :=
  Iff.rfl

/-- Evaluation of a conservative semigroup on the constant function `1`. -/
theorem IsConservativeSemigroup.apply_one {S : StronglyContinuousSemigroup C(K, ℝ)}
    (hS : IsConservativeSemigroup S) (t : ℝ≥0) : S t 1 = 1 :=
  hS t

/-- Real-time evaluation of a conservative semigroup on the constant function `1`. -/
theorem IsConservativeSemigroup.realOperator_one {S : StronglyContinuousSemigroup C(K, ℝ)}
    (hS : IsConservativeSemigroup S) (t : ℝ) : S.realOperator t 1 = 1 :=
  S.realOperator_def t ▸ hS t.toNNReal

/-- An unbounded linear operator `A` on `C(K, ℝ)` is a **Feller generator** if it is the
infinitesimal generator of a positive contraction `C₀`-semigroup on `C(K, ℝ)`. -/
@[expose]
def IsFellerGenerator (A : C(K, ℝ) →ₗ.[ℝ] C(K, ℝ)) : Prop :=
  ∃ S : ContractionSemigroup C(K, ℝ),
    IsPositiveSemigroup S.toStronglyContinuousSemigroup ∧
      S.toStronglyContinuousSemigroup.generator = A

theorem isFellerGenerator_def (A : C(K, ℝ) →ₗ.[ℝ] C(K, ℝ)) :
    IsFellerGenerator A =
      (∃ S : ContractionSemigroup C(K, ℝ),
        IsPositiveSemigroup S.toStronglyContinuousSemigroup ∧
          S.toStronglyContinuousSemigroup.generator = A) :=
  rfl

@[simp, grind =]
theorem isFellerGenerator_iff {A : C(K, ℝ) →ₗ.[ℝ] C(K, ℝ)} :
    IsFellerGenerator A ↔
      ∃ S : ContractionSemigroup C(K, ℝ),
        IsPositiveSemigroup S.toStronglyContinuousSemigroup ∧
          S.toStronglyContinuousSemigroup.generator = A :=
  Iff.rfl

/-- Every Feller generator uniquely determines its positive contraction semigroup. -/
theorem IsFellerGenerator.existsUnique {A : C(K, ℝ) →ₗ.[ℝ] C(K, ℝ)}
    (hA : IsFellerGenerator A) :
    ∃! S : ContractionSemigroup C(K, ℝ),
      IsPositiveSemigroup S.toStronglyContinuousSemigroup ∧
        S.toStronglyContinuousSemigroup.generator = A := by
  obtain ⟨S, hpos, hgen⟩ := hA
  exact ⟨S, ⟨hpos, hgen⟩,
    fun T ⟨_, hTgen⟩ ↦ ContractionSemigroup.eq_of_generator_eq (hTgen.trans hgen.symm)⟩

end FellerPredicates

/-! ### Feller–Miyadera / Kallenberg generation theorem and conservativity -/

section FellerGeneration

variable {K : Type*} [TopologicalSpace K] [CompactSpace K]

private theorem SatisfiesPositiveMaxPrinciple.mul_apply_le_norm_smul_sub
    {A : C(K, ℝ) →ₗ.[ℝ] C(K, ℝ)} (hA : SatisfiesPositiveMaxPrinciple A) {lam : ℝ}
    (f : A.domain) {x₀ : K} (hfx₀ : 0 ≤ (f : C(K, ℝ)) x₀)
    (hmax : ∀ x : K, (f : C(K, ℝ)) x ≤ (f : C(K, ℝ)) x₀) :
    lam * (f : C(K, ℝ)) x₀ ≤ ‖lam • (f : C(K, ℝ)) - A f‖ := by
  have hAf : A f x₀ ≤ 0 := hA f x₀ hfx₀ hmax
  calc lam * (f : C(K, ℝ)) x₀
      ≤ lam * (f : C(K, ℝ)) x₀ - A f x₀ := by linarith
    _ = (lam • (f : C(K, ℝ)) - A f) x₀ := by simp
    _ ≤ ‖lam • (f : C(K, ℝ)) - A f‖ := ContinuousMap.apply_le_norm _ x₀

/-- **Dissipativity from the positive maximum principle**: on `C(K, ℝ)` with `K` compact, every
operator satisfying the positive maximum principle is dissipative. -/
theorem SatisfiesPositiveMaxPrinciple.isDissipative {A : C(K, ℝ) →ₗ.[ℝ] C(K, ℝ)}
    (hA : SatisfiesPositiveMaxPrinciple A) : IsDissipative A := by
  intro lam _ f
  by_cases hK : IsEmpty K
  · have hf0 : (f : C(K, ℝ)) = 0 := by ext x; exact hK.elim x
    rw [hf0, norm_zero, mul_zero]; exact norm_nonneg _
  · rw [not_isEmpty_iff] at hK
    obtain ⟨x₀, -, hx₀max⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty
      (f : C(K, ℝ)).continuous.abs.continuousOn
    have hnorm : ‖(f : C(K, ℝ))‖ = |(f : C(K, ℝ)) x₀| :=
      le_antisymm ((ContinuousMap.norm_le _ (abs_nonneg _)).mpr fun x ↦ hx₀max (mem_univ x))
        ((f : C(K, ℝ)).norm_coe_le_norm x₀)
    rw [hnorm]
    rcases le_total 0 ((f : C(K, ℝ)) x₀) with hpos | hneg
    · rw [abs_of_nonneg hpos]
      exact hA.mul_apply_le_norm_smul_sub f hpos fun x ↦
        (le_abs_self _).trans ((hx₀max (mem_univ x)).trans_eq (abs_of_nonneg hpos))
    · rw [abs_of_nonpos hneg]
      have hstep := hA.mul_apply_le_norm_smul_sub (lam := lam) (-f)
        (by simpa using neg_nonneg.mpr hneg)
        (fun x ↦ by
          change -((f : C(K, ℝ)) x) ≤ -((f : C(K, ℝ)) x₀)
          exact (neg_le_abs _).trans ((hx₀max (mem_univ x)).trans_eq (abs_of_nonpos hneg)))
      have hneg_eq : lam • ((-f : A.domain) : C(K, ℝ)) - A (-f) =
          -(lam • (f : C(K, ℝ)) - A f) := by
        rw [Submodule.coe_neg, LinearPMap.map_neg, smul_neg, neg_sub_neg, neg_sub]
      rw [hneg_eq, norm_neg] at hstep
      simpa using hstep

/-- **Positivity of shifted solutions**: if `A` satisfies the positive maximum principle on
`C(K, ℝ)` (`K` compact), `0 < lam`, and `lam • f - A f ≥ 0` pointwise for `f ∈ D(A)`, then
`f ≥ 0` pointwise. -/
theorem SatisfiesPositiveMaxPrinciple.nonneg_of_smul_sub_nonneg
    {A : C(K, ℝ) →ₗ.[ℝ] C(K, ℝ)} (hA : SatisfiesPositiveMaxPrinciple A) {lam : ℝ}
    (hlam : 0 < lam) {f : A.domain}
    (hfg : ∀ x : K, 0 ≤ (lam • (f : C(K, ℝ)) - A f) x) :
    ∀ x : K, 0 ≤ (f : C(K, ℝ)) x := by
  intro x
  have : Nonempty K := ⟨x⟩
  obtain ⟨x₀, -, hx₀max⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty
    ((f : C(K, ℝ)).continuous.neg).continuousOn
  have hmin : ∀ y : K, (f : C(K, ℝ)) x₀ ≤ (f : C(K, ℝ)) y := fun y ↦
    neg_le_neg_iff.mp (hx₀max (mem_univ y))
  suffices h0 : 0 ≤ (f : C(K, ℝ)) x₀ from h0.trans (hmin x)
  by_contra hlt
  push Not at hlt
  have hpmp : A (-f) x₀ ≤ 0 :=
    hA (-f) x₀ (by simpa using neg_nonneg.mpr hlt.le) fun y ↦ by
      change -((f : C(K, ℝ)) y) ≤ -((f : C(K, ℝ)) x₀)
      exact hx₀max (mem_univ y)
  have hAf : 0 ≤ A f x₀ := by
    rwa [LinearPMap.map_neg, FunLike.coe_neg, Pi.neg_apply, neg_nonpos] at hpmp
  have hg₀ : 0 ≤ lam * (f : C(K, ℝ)) x₀ - A f x₀ := by simpa using hfg x₀
  nlinarith

/-- **Resolvent positivity from the positive maximum principle**: if `A` satisfies the positive
maximum principle on `C(K, ℝ)` (`K` compact) and `0 < lam` lies in `A.continuousResolventSet`, then
`R(lam, A)` maps nonnegative continuous functions to nonnegative continuous functions. -/
theorem SatisfiesPositiveMaxPrinciple.resolvent_nonneg {A : C(K, ℝ) →ₗ.[ℝ] C(K, ℝ)}
    (hA : SatisfiesPositiveMaxPrinciple A) {lam : ℝ} (hlam0 : 0 < lam)
    (hlam : lam ∈ LinearPMap.continuousResolventSet A) {g : C(K, ℝ)} (hg : ∀ x : K, 0 ≤ g x) :
    ∀ x : K, 0 ≤ LinearPMap.resolvent A lam g x := by
  let f : A.domain := ⟨LinearPMap.resolvent A lam g, LinearPMap.resolvent_mem_domain hlam g⟩
  refine hA.nonneg_of_smul_sub_nonneg hlam0 (f := f) fun x ↦ ?_
  rw [show lam • (f : C(K, ℝ)) - A f = g from LinearPMap.smul_sub_apply_resolvent hlam g]
  exact hg x

/-- **m-dissipativity from the positive maximum principle and a positive range condition**. -/
theorem SatisfiesPositiveMaxPrinciple.isMDissipative_of_surjective
    {A : C(K, ℝ) →ₗ.[ℝ] C(K, ℝ)} (hA : SatisfiesPositiveMaxPrinciple A)
    (hsurj : ∃ lam : ℝ, 0 < lam ∧
      Function.Surjective fun f : A.domain ↦ lam • (f : C(K, ℝ)) - A f) :
    IsMDissipative A :=
  ⟨hA.isDissipative, hsurj⟩

/-- **Feller–Miyadera / Kallenberg generation theorem**: on `C(K, ℝ)` with `K` compact, a densely
defined linear operator satisfying the positive maximum principle and the positive range condition
`lam • I - A : D(A) → C(K, ℝ)` surjective for some `lam > 0` generates a positive contraction
`C₀`-semigroup. -/
theorem SatisfiesPositiveMaxPrinciple.isFellerGenerator_of_dense_surjective
    {A : C(K, ℝ) →ₗ.[ℝ] C(K, ℝ)} (hA : SatisfiesPositiveMaxPrinciple A)
    (hdense : Dense (A.domain : Set C(K, ℝ)))
    (hsurj : ∃ lam : ℝ, 0 < lam ∧
      Function.Surjective fun f : A.domain ↦ lam • (f : C(K, ℝ)) - A f) :
    IsFellerGenerator A := by
  have hm : IsMDissipative A := hA.isMDissipative_of_surjective hsurj
  obtain ⟨S, hgen⟩ := hm.exists_contractionSemigroup_generator_eq hdense
  let P : ConvexCone ℝ C(K, ℝ) :=
    { carrier := {f : C(K, ℝ) | ∀ x : K, 0 ≤ f x}
      smul_mem' := fun _ hc _ hf x ↦ mul_nonneg hc.le (hf x)
      add_mem' := fun _ hf _ hg x ↦ add_nonneg (hf x) (hg x) }
  have hPclosed : IsClosed (P : Set C(K, ℝ)) := by
    have heq : (P : Set C(K, ℝ)) = ⋂ x : K, (fun f : C(K, ℝ) ↦ f x) ⁻¹' Set.Ici (0 : ℝ) := by
      ext f; simp [P]
    rw [heq]
    exact isClosed_iInter fun x ↦
      isClosed_Ici.preimage (continuous_eval_const (F := C(K, ℝ)) x)
  have hmaps : ∀ t : ℝ≥0, MapsTo (S.toStronglyContinuousSemigroup t) (P : Set C(K, ℝ)) P := by
    refine (S.toStronglyContinuousSemigroup.mapsTo_convexCone_iff_forall_gt_mapsTo_resolvent
      S.hasGrowthBound hPclosed).mpr fun mu hmu g hg ↦ ?_
    rw [hgen]
    exact hA.resolvent_nonneg hmu (hm.mem_continuousResolventSet hmu) hg
  exact ⟨S, fun t f hf x ↦ hmaps t hf x, hgen⟩

/-- **Converse of the Feller generation theorem**: every Feller generator on `C(K, ℝ)` (`K`
compact) satisfies the positive maximum principle. -/
theorem IsFellerGenerator.satisfiesPositiveMaxPrinciple {A : C(K, ℝ) →ₗ.[ℝ] C(K, ℝ)}
    (hA : IsFellerGenerator A) : SatisfiesPositiveMaxPrinciple A := by
  obtain ⟨S, hpos, rfl⟩ := hA
  intro f x₀ hfx₀ hmax
  have hdom : (f : C(K, ℝ)) ∈ S.toStronglyContinuousSemigroup.domain := by
    rw [← S.toStronglyContinuousSemigroup.generator_domain]; exact f.property
  have hlim : Tendsto
      (fun t : ℝ ↦ ((1 / t) • (S.toStronglyContinuousSemigroup.realOperator t (f : C(K, ℝ)) -
        (f : C(K, ℝ)))) x₀)
      (𝓝[>] 0) (𝓝 (S.toStronglyContinuousSemigroup.generator f x₀)) :=
    ((continuous_eval_const (F := C(K, ℝ)) x₀).tendsto
      (S.toStronglyContinuousSemigroup.generator f)).comp
      (S.toStronglyContinuousSemigroup.generator_tendsto ⟨(f : C(K, ℝ)), hdom⟩)
  refine le_of_tendsto hlim ?_
  filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
  rw [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, FunLike.coe_sub, Pi.sub_apply]
  refine mul_nonpos_of_nonneg_of_nonpos (one_div_nonneg.mpr ht.le) ?_
  let g : C(K, ℝ) := ContinuousMap.const K ((f : C(K, ℝ)) x₀)
  have hmono : S.toStronglyContinuousSemigroup.realOperator t (f : C(K, ℝ)) x₀ ≤
      S.toStronglyContinuousSemigroup.realOperator t g x₀ := by
    rw [S.toStronglyContinuousSemigroup.realOperator_def]
    exact hpos.mono t.toNNReal hmax x₀
  have hgnorm : ‖g‖ ≤ (f : C(K, ℝ)) x₀ :=
    (ContinuousMap.norm_le g hfx₀).mpr fun _ ↦ by
      simp [g, Real.norm_eq_abs, abs_of_nonneg hfx₀]
  have hbound : S.toStronglyContinuousSemigroup.realOperator t g x₀ ≤ (f : C(K, ℝ)) x₀ :=
    calc S.toStronglyContinuousSemigroup.realOperator t g x₀
        ≤ ‖S.toStronglyContinuousSemigroup.realOperator t g‖ := ContinuousMap.apply_le_norm _ x₀
      _ ≤ ‖S.toStronglyContinuousSemigroup.realOperator t‖ * ‖g‖ :=
          ContinuousLinearMap.le_opNorm _ _
      _ ≤ 1 * ‖g‖ := mul_le_mul_of_nonneg_right (S.contracting_real t) (norm_nonneg g)
      _ = ‖g‖ := one_mul _
      _ ≤ (f : C(K, ℝ)) x₀ := hgnorm
  linarith

/-- **Full Feller–Miyadera / Kallenberg characterization**: on `C(K, ℝ)` (`K` compact), an
unbounded operator `A` is a Feller generator if and only if it is densely defined, satisfies the
positive maximum principle, and has `lam • I - A` surjective for some `lam > 0`. -/
theorem isFellerGenerator_iff_dense_pmp_surjective (A : C(K, ℝ) →ₗ.[ℝ] C(K, ℝ)) :
    IsFellerGenerator A ↔
      Dense (A.domain : Set C(K, ℝ)) ∧
        SatisfiesPositiveMaxPrinciple A ∧
        ∃ lam : ℝ, 0 < lam ∧
          Function.Surjective fun f : A.domain ↦ lam • (f : C(K, ℝ)) - A f := by
  refine ⟨fun hA ↦ ?_, fun ⟨hdense, hpmp, hsurj⟩ ↦
    hpmp.isFellerGenerator_of_dense_surjective hdense hsurj⟩
  have hpmp := hA.satisfiesPositiveMaxPrinciple
  obtain ⟨S, -, rfl⟩ := hA
  have hlp := (exists_contractionSemigroup_generator_eq_iff
    S.toStronglyContinuousSemigroup.generator).mp ⟨S, rfl⟩
  exact ⟨hlp.1, hpmp, hlp.2.exists_smul_sub_surjective⟩

/-- **Conservativity characterization**: a `C₀`-semigroup `S` on `C(K, ℝ)` (`K` compact) is
conservative if and only if the constant function `1` belongs to `S.generator.domain` and is
annihilated by `S.generator`. -/
theorem isConservativeSemigroup_iff_generator_one_eq_zero
    (S : StronglyContinuousSemigroup C(K, ℝ)) :
    IsConservativeSemigroup S ↔
      ∃ h1 : (1 : C(K, ℝ)) ∈ S.generator.domain, S.generator ⟨1, h1⟩ = 0 := by
  rw [isConservativeSemigroup_iff, ← S.mem_fixedSubmodule_iff,
    S.fixedSubmodule_eq_ker_generator, LinearPMap.mem_ker_iff]
  constructor
  · rintro ⟨⟨g, hg⟩, hcoe, hzero⟩; dsimp only at hcoe; subst hcoe; exact ⟨hg, hzero⟩
  · rintro ⟨h1, hzero⟩; exact ⟨⟨1, h1⟩, rfl, hzero⟩

/-- **Conservativity from `A 1 = 0`**: if `1 ∈ D(A)` and `A 1 = 0` for the generator `A` of a
`C₀`-semigroup `S` on `C(K, ℝ)` (`K` compact), then `S(t) 1 = 1` for all `t ≥ 0`. -/
theorem isConservativeSemigroup_of_generator_one_eq_zero
    {S : StronglyContinuousSemigroup C(K, ℝ)}
    (h1 : (1 : C(K, ℝ)) ∈ S.generator.domain) (hgen : S.generator ⟨1, h1⟩ = 0) :
    IsConservativeSemigroup S :=
  (isConservativeSemigroup_iff_generator_one_eq_zero S).mpr ⟨h1, hgen⟩

end FellerGeneration

/-! ### Non-vacuity and sharpness `[Nontrivial]` witnesses on `C(Bool, ℝ)` -/

section Witnesses

private def twoStateFlipLinear : C(Bool, ℝ) →ₗ[ℝ] C(Bool, ℝ) where
  toFun f := ⟨fun b : Bool ↦ f (!b) - f b, continuous_of_discreteTopology⟩
  map_add' f g := by ext b; simp; ring
  map_smul' c f := by ext b; simp [mul_sub]

/-- The concrete two-state Markov flip generator `f ↦ (fun b ↦ f (!b) - f b)` on `C(Bool, ℝ)`. -/
def twoStateFlipGenerator : C(Bool, ℝ) →ₗ.[ℝ] C(Bool, ℝ) :=
  twoStateFlipLinear.toPMap ⊤

theorem twoStateFlipGenerator_def (f : twoStateFlipGenerator.domain) (b : Bool) :
    twoStateFlipGenerator f b = (f : C(Bool, ℝ)) (!b) - (f : C(Bool, ℝ)) b := by
  rfl

@[simp, grind =]
theorem twoStateFlipGenerator_domain : twoStateFlipGenerator.domain = ⊤ := by
  rfl

@[simp, grind =]
theorem twoStateFlipGenerator_apply (f : twoStateFlipGenerator.domain) (b : Bool) :
    twoStateFlipGenerator f b = (f : C(Bool, ℝ)) (!b) - (f : C(Bool, ℝ)) b := by
  rfl

/-- The two-state flip generator is densely defined on `C(Bool, ℝ)`. -/
theorem dense_twoStateFlipGenerator_domain :
    Dense (twoStateFlipGenerator.domain : Set C(Bool, ℝ)) := by
  simp

/-- The two-state flip generator satisfies the positive maximum principle on `C(Bool, ℝ)`. -/
theorem twoStateFlipGenerator_satisfiesPositiveMaxPrinciple :
    SatisfiesPositiveMaxPrinciple twoStateFlipGenerator := fun f b₀ _ hmax ↦ by
  rw [twoStateFlipGenerator_apply]; linarith [hmax (!b₀)]

/-- The two-state flip generator is a Feller generator on `C(Bool, ℝ)`. -/
theorem twoStateFlipGenerator_isFellerGenerator :
    IsFellerGenerator twoStateFlipGenerator := by
  refine twoStateFlipGenerator_satisfiesPositiveMaxPrinciple.isFellerGenerator_of_dense_surjective
    dense_twoStateFlipGenerator_domain ⟨1, one_pos, fun g ↦ ?_⟩
  let f : C(Bool, ℝ) :=
    ⟨fun b : Bool ↦ (2 * g b + g (!b)) / 3, continuous_of_discreteTopology⟩
  refine ⟨⟨f, trivial⟩, ?_⟩
  ext b
  simp only [one_smul, FunLike.coe_sub, Pi.sub_apply, twoStateFlipGenerator_apply, f,
    ContinuousMap.coe_mk, Bool.not_not]
  ring

/-- Positive witness on the nontrivial space `C(Bool, ℝ)`: the two-state flip operator generates
a conservative positive contraction semigroup. -/
theorem twoStateFlipGenerator_exists_conservative_feller :
    ∃ S : ContractionSemigroup C(Bool, ℝ),
      IsPositiveSemigroup S.toStronglyContinuousSemigroup ∧
        IsConservativeSemigroup S.toStronglyContinuousSemigroup ∧
        S.toStronglyContinuousSemigroup.generator = twoStateFlipGenerator := by
  obtain ⟨S, hpos, hgen⟩ := twoStateFlipGenerator_isFellerGenerator
  have h1 : (1 : C(Bool, ℝ)) ∈ S.toStronglyContinuousSemigroup.generator.domain := by
    rw [hgen, twoStateFlipGenerator_domain]; trivial
  have hgen1 : S.toStronglyContinuousSemigroup.generator ⟨1, h1⟩ = 0 := by
    ext b
    have hval := LinearPMap.congr_fun hgen h1 (by rw [twoStateFlipGenerator_domain]; trivial)
    rw [hval, twoStateFlipGenerator_apply]; simp
  exact ⟨S, hpos, isConservativeSemigroup_of_generator_one_eq_zero h1 hgen1, hgen⟩

/-- Separation witness on `C(Bool, ℝ)`: the killing operator `f ↦ -f` is a Feller generator whose
generated Feller semigroup is not conservative. -/
theorem killingGenerator_feller_not_conservative :
    ∃ A : C(Bool, ℝ) →ₗ.[ℝ] C(Bool, ℝ),
      IsFellerGenerator A ∧
        ∀ S : ContractionSemigroup C(Bool, ℝ),
          S.toStronglyContinuousSemigroup.generator = A →
            ¬ IsConservativeSemigroup S.toStronglyContinuousSemigroup := by
  let A : C(Bool, ℝ) →ₗ.[ℝ] C(Bool, ℝ) := (-LinearMap.id : C(Bool, ℝ) →ₗ[ℝ] C(Bool, ℝ)).toPMap ⊤
  have hpmp : SatisfiesPositiveMaxPrinciple A := fun f b₀ hfb₀ _ ↦ by
    change -((f : C(Bool, ℝ)) b₀) ≤ 0; linarith
  have hsurj : ∃ lam : ℝ, 0 < lam ∧
      Function.Surjective fun f : A.domain ↦ lam • (f : C(Bool, ℝ)) - A f := by
    refine ⟨1, one_pos, fun g ↦ ⟨⟨(2⁻¹ : ℝ) • g, trivial⟩, ?_⟩⟩
    ext b; change (1 : ℝ) * (2⁻¹ * g b) - -(2⁻¹ * g b) = g b; ring
  refine ⟨A, hpmp.isFellerGenerator_of_dense_surjective (by simp [A]) hsurj, fun S hgen hcons ↦ ?_⟩
  obtain ⟨h1, hzero⟩ := (isConservativeSemigroup_iff_generator_one_eq_zero _).mp hcons
  have hval := LinearPMap.congr_fun hgen h1 (by simp [A])
  have heval := congrArg (fun h : C(Bool, ℝ) ↦ h false) (hzero.symm.trans hval)
  change (0 : ℝ) = -(1 : ℝ) at heval; linarith

/-- Sharpness witness on `C(Bool, ℝ)`: the identity operator `f ↦ f` fails the positive maximum
principle. -/
theorem id_not_satisfiesPositiveMaxPrinciple :
    ¬ SatisfiesPositiveMaxPrinciple (LinearMap.id.toPMap (⊤ : Submodule ℝ C(Bool, ℝ))) := by
  intro hpmp
  have h := hpmp ⟨1, trivial⟩ false (by simp) (fun _ ↦ by simp)
  change (1 : ℝ) ≤ 0 at h; linarith

/-- Sharpness witness on `C(Bool, ℝ)`: the identity operator `f ↦ f` is not a Feller generator. -/
theorem id_not_isFellerGenerator :
    ¬ IsFellerGenerator (LinearMap.id.toPMap (⊤ : Submodule ℝ C(Bool, ℝ))) :=
  fun hF ↦ id_not_satisfiesPositiveMaxPrinciple hF.satisfiesPositiveMaxPrinciple

/-- Full hypothesis-sharpness witness on `C(Bool, ℝ)`: the positive maximum principle cannot be
dropped from the Feller generation theorem, since the identity operator is densely defined and
has `2 • I - A` surjective yet is not a Feller generator. -/
theorem exists_dense_surjective_not_isFellerGenerator :
    ∃ A : C(Bool, ℝ) →ₗ.[ℝ] C(Bool, ℝ),
      Dense (A.domain : Set C(Bool, ℝ)) ∧
        (∃ lam : ℝ, 0 < lam ∧
          Function.Surjective fun f : A.domain ↦ lam • (f : C(Bool, ℝ)) - A f) ∧
        ¬ SatisfiesPositiveMaxPrinciple A ∧
        ¬ IsFellerGenerator A := by
  refine ⟨LinearMap.id.toPMap ⊤, by simp, ⟨2, by norm_num, fun g ↦ ⟨⟨g, trivial⟩, ?_⟩⟩,
    id_not_satisfiesPositiveMaxPrinciple, id_not_isFellerGenerator⟩
  ext b; change (2 : ℝ) * g b - g b = g b; ring

/-- Negative witness for `IsPositiveSemigroup` on `C(Bool, ℝ)`: the uniformly continuous semigroup
generated by the negated swap operator `f ↦ (fun b ↦ -f (!b))` is not positive. -/
theorem negSwap_not_isPositiveSemigroup :
    ∃ S : StronglyContinuousSemigroup C(Bool, ℝ), ¬ IsPositiveSemigroup S := by
  let B : C(Bool, ℝ) →L[ℝ] C(Bool, ℝ) :=
    LinearMap.mkContinuous
      { toFun := fun f ↦ ⟨fun b : Bool ↦ -f (!b), continuous_of_discreteTopology⟩
        map_add' := fun f g ↦ by ext b; simp; ring
        map_smul' := fun c f ↦ by ext b; simp [mul_neg] }
      1 (fun f ↦ by
        rw [one_mul]
        exact (ContinuousMap.norm_le _ (norm_nonneg f)).mpr fun b ↦ by
          simpa using f.norm_coe_le_norm (!b))
  refine ⟨StronglyContinuousSemigroup.ofBounded B, fun hpos ↦ ?_⟩
  let f : C(Bool, ℝ) := ⟨fun b : Bool ↦ if b then 1 else 0, continuous_of_discreteTopology⟩
  have hfdom : f ∈ (StronglyContinuousSemigroup.ofBounded B).generator.domain := by
    rw [StronglyContinuousSemigroup.ofBounded_generator]; trivial
  have hge := hpos.generator_nonneg_of_eq_zero ⟨f, hfdom⟩ (x₀ := false)
    (fun b ↦ by cases b <;> simp [f]) (by simp [f])
  have heval := congrArg (fun h : C(Bool, ℝ) ↦ h false)
    (LinearPMap.congr_fun (StronglyContinuousSemigroup.ofBounded_generator B) hfdom (by simp))
  rw [heval] at hge; change (0 : ℝ) ≤ -(1 : ℝ) at hge; linarith

end Witnesses

end Semigroups

end
