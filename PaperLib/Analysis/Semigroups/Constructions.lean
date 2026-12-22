module

public import TauCeti.Analysis.Semigroups.Identity
public import TauCeti.Analysis.Semigroups.Similarity
public import TauCeti.LinearAlgebra.LinearPMap.Restrict

import TauCeti.Analysis.Normed.Operator.Exponential
import TauCeti.Analysis.Semigroups.BoundedGenerator.Basic
import TauCeti.LinearAlgebra.LinearPMap.Basic

/-!
# Algebraic and Topological Constructions of Strongly Continuous Semigroups

This module develops five standard algebraic and topological constructions for strongly continuous
one-parameter semigroups (`StronglyContinuousSemigroup`) and contraction semigroups
(`ContractionSemigroup`) on real normed spaces, together with their exponential growth bounds and
infinitesimal generators:

1. **Time rescaling (`rescale`)**: sends `S` to `t ↦ S (c * t)` for `c : ℝ≥0`, scales exponential
   growth rates by `c`, collapses the generator to `0` on `⊤` at `c = 0`, and preserves the
   generator domain while scaling the generator by `c` when `0 < c`.
2. **Direct products (`prod`)**: combines `S` on `X` and `T` on `Y` into `t ↦ (S t).prodMap (T t)`
   on `X × Y` with growth parameters `(max ω₁ ω₂, max M₁ M₂)`, domain `S.domain.prod T.domain`, and
   coordinatewise generator `(S.generator, T.generator)`.
3. **Invariant submodule restriction (`restrict`)**: restricts `S` to an `S`-invariant submodule
   `W` without increasing operator norms or growth bounds; when `W` is closed in `X`, the
   restricted generator domain is `{w ∈ W | (w : X) ∈ S.domain}` and the restricted generator is
   the part of `S.generator` in `W` without completeness assumptions on `X`.
4. **Dense-core strong continuity (`continuousAt_zero_of_dense`, `ofDense`)**: upgrades strong
   continuity at `0` from a dense subset `D ⊆ X` to all of `X` under local norm boundedness
   near `0`.
5. **Extended similarity and isometric similarity (`similar`, `similarIsometry`)**: proves
   reflexivity, transitivity, and growth-bound transport for conjugation by continuous linear
   equivalences, plus contraction preservation under linear isometric equivalences.

## Main declarations

* `TauCeti.Semigroups.StronglyContinuousSemigroup.rescale`,
  `TauCeti.Semigroups.ContractionSemigroup.rescale`,
  `TauCeti.Semigroups.StronglyContinuousSemigroup.rescale_domain_of_pos`,
  `TauCeti.Semigroups.StronglyContinuousSemigroup.rescale_generator_of_pos`: time rescaling and its
  generator scaling law.
* `TauCeti.Semigroups.StronglyContinuousSemigroup.prod`,
  `TauCeti.Semigroups.ContractionSemigroup.prod`,
  `TauCeti.Semigroups.StronglyContinuousSemigroup.prod_domain`,
  `TauCeti.Semigroups.StronglyContinuousSemigroup.prod_generator_apply`: direct product semigroups
  and coordinatewise generators.
* `TauCeti.Semigroups.StronglyContinuousSemigroup.restrict`,
  `TauCeti.Semigroups.ContractionSemigroup.restrict`,
  `TauCeti.Semigroups.StronglyContinuousSemigroup.mem_restrict_domain_iff`,
  `TauCeti.Semigroups.StronglyContinuousSemigroup.coe_restrict_generator_apply`,
  `TauCeti.Semigroups.StronglyContinuousSemigroup.restrict_generator`: invariant submodule
  restrictions and the closed invariant subspace generator theorem.
* `TauCeti.Semigroups.continuousAt_zero_of_dense`,
  `TauCeti.Semigroups.StronglyContinuousSemigroup.ofDense`: dense-core strong continuity at zero.
* `TauCeti.Semigroups.StronglyContinuousSemigroup.similar_refl`,
  `TauCeti.Semigroups.StronglyContinuousSemigroup.similar_trans`,
  `TauCeti.Semigroups.StronglyContinuousSemigroup.HasGrowthBound.similar`,
  `TauCeti.Semigroups.ContractionSemigroup.similarIsometry`: similarity algebra and isometric
  conjugation of contraction semigroups.

## References

* Robert Salzmann, *Quantitative Quantum Zeno and Strong Damping Limits in Strong Topology*,
  arXiv:2409.06469 (2024) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open scoped Topology NNReal
open Filter

namespace TauCeti.Semigroups

/-! ### 1. Time rescaling -/

section Rescale

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

namespace StronglyContinuousSemigroup

/-- Time-rescaled strongly continuous semigroup `t ↦ S (c * t)` for `c : ℝ≥0`. -/
def rescale (S : StronglyContinuousSemigroup X) (c : ℝ≥0) : StronglyContinuousSemigroup X where
  toFun t := S (c * t)
  map_zero' := by rw [mul_zero, S.map_zero]
  map_add' s t := by rw [mul_add, S.map_add]
  continuousAt_zero' x :=
    (S.continuousAt_zero x).comp_of_eq (continuous_const.mul continuous_id).continuousAt
      (mul_zero c)

/-- Function-level unfolding of `StronglyContinuousSemigroup.rescale`. -/
theorem rescale_def (S : StronglyContinuousSemigroup X) (c : ℝ≥0) :
    ⇑(S.rescale c) = fun t ↦ S (c * t) := by rw [rescale]; rfl

/-- Operator of `S.rescale c` at nonnegative time `t`. -/
@[simp, grind =]
theorem rescale_apply (S : StronglyContinuousSemigroup X) (c t : ℝ≥0) :
    S.rescale c t = S (c * t) := by rw [rescale]; rfl

/-- Pointwise evaluation of `S.rescale c` at nonnegative time `t` and vector `x`. -/
theorem rescale_apply_apply (S : StronglyContinuousSemigroup X) (c t : ℝ≥0) (x : X) :
    S.rescale c t x = S (c * t) x := by rw [rescale_apply]

/-- Rescaling time by `0` yields the identity semigroup. -/
@[simp]
theorem rescale_zero (S : StronglyContinuousSemigroup X) :
    S.rescale 0 = StronglyContinuousSemigroup.id X := by ext t x; simp

/-- Rescaling time by `1` leaves the semigroup unchanged. -/
@[simp]
theorem rescale_one (S : StronglyContinuousSemigroup X) :
    S.rescale 1 = S := by ext t x; simp

/-- Iterated time rescalings multiply the rescaling factors. -/
theorem rescale_rescale (S : StronglyContinuousSemigroup X) (c d : ℝ≥0) :
    (S.rescale c).rescale d = S.rescale (d * c) := by
  ext t x
  simp only [rescale_apply]
  rw [← mul_assoc, mul_comm c d, mul_assoc]

/-- Real-time operator of `S.rescale c` at any `t : ℝ` (including `t ≤ 0` and `c = 0`). -/
@[simp]
theorem rescale_realOperator (S : StronglyContinuousSemigroup X) (c : ℝ≥0) (t : ℝ) :
    (S.rescale c).realOperator t = S.realOperator ((c : ℝ) * t) := by
  rw [realOperator_def, realOperator_def, rescale_apply, Real.toNNReal_mul c.coe_nonneg,
    Real.toNNReal_coe]

/-- Rescaling time by `c : ℝ≥0` scales the exponential growth rate `ω` by `c` while preserving
the multiplicative constant `M`. -/
theorem HasGrowthBound.rescale {S : StronglyContinuousSemigroup X} {ω M : ℝ}
    (hb : S.HasGrowthBound ω M) (c : ℝ≥0) :
    (S.rescale c).HasGrowthBound ((c : ℝ) * ω) M := by
  refine hasGrowthBound_of_bound hb.one_le fun t ht ↦ ?_
  rw [S.rescale_realOperator c t]
  calc ‖S.realOperator ((c : ℝ) * t)‖
      ≤ M * Real.exp (ω * ((c : ℝ) * t)) := hb.bound ((c : ℝ) * t) (mul_nonneg c.coe_nonneg ht)
    _ = M * Real.exp (((c : ℝ) * ω) * t) := by ring_nf

/-- Rescaling time by `0` makes the generator domain equal to the whole space `⊤`. -/
theorem rescale_zero_domain (S : StronglyContinuousSemigroup X) :
    (S.rescale 0).domain = ⊤ := by simp

/-- Rescaling time by `0` collapses the infinitesimal generator to `0`. -/
theorem rescale_zero_generator (S : StronglyContinuousSemigroup X) :
    (S.rescale 0).generator = 0 := by simp

private theorem tendsto_rescale_genQuot {S : StronglyContinuousSemigroup X} {c : ℝ≥0}
    (hc : 0 < c) {x y : X}
    (hx : Tendsto (fun t : ℝ ↦ (1 / t) • (S.realOperator t x - x)) (𝓝[>] 0) (𝓝 y)) :
    Tendsto (fun t : ℝ ↦ (1 / t) • ((S.rescale c).realOperator t x - x))
      (𝓝[>] 0) (𝓝 ((c : ℝ) • y)) := by
  have hc' : 0 < (c : ℝ) := NNReal.coe_pos.mpr hc
  have hcont : Continuous (fun t : ℝ ↦ (c : ℝ) * t) := continuous_const.mul continuous_id'
  have hmul : Tendsto (fun t : ℝ ↦ (c : ℝ) * t) (𝓝[>] 0) (𝓝[>] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      ((hcont.tendsto' 0 0 (mul_zero _)).mono_left nhdsWithin_le_nhds)
      (eventually_nhdsWithin_of_forall fun t ht ↦ mul_pos hc' ht)
  refine ((hx.comp hmul).const_smul (c : ℝ)).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht' : t ≠ 0 := (Set.mem_Ioi.mp ht).ne'
  dsimp only [Function.comp_apply]
  rw [S.rescale_realOperator c t, smul_smul]
  congr 1
  field_simp [hc'.ne', ht']

/-- Positive time rescaling preserves membership in the generator domain. -/
theorem mem_rescale_domain_iff_of_pos (S : StronglyContinuousSemigroup X) {c : ℝ≥0}
    (hc : 0 < c) (x : X) :
    x ∈ (S.rescale c).domain ↔ x ∈ S.domain := by
  constructor
  · intro hx
    obtain ⟨y, hy⟩ := (S.rescale c).mem_domain_iff_tendsto x |>.mp hx
    have hinv := tendsto_rescale_genQuot (inv_pos.mpr hc) hy
    rw [S.rescale_rescale c c⁻¹, inv_mul_cancel₀ hc.ne', S.rescale_one] at hinv
    exact (S.mem_domain_iff_tendsto x).mpr ⟨_, hinv⟩
  · intro hx
    obtain ⟨y, hy⟩ := (S.mem_domain_iff_tendsto x).mp hx
    exact ((S.rescale c).mem_domain_iff_tendsto x).mpr ⟨_, tendsto_rescale_genQuot hc hy⟩

/-- Positive time rescaling preserves the generator domain submodule. -/
theorem rescale_domain_of_pos (S : StronglyContinuousSemigroup X) {c : ℝ≥0} (hc : 0 < c) :
    (S.rescale c).domain = S.domain :=
  Submodule.ext (S.mem_rescale_domain_iff_of_pos hc)

/-- For `0 < c`, the infinitesimal generator of `S.rescale c` is `(c : ℝ) • S.generator`. -/
theorem rescale_generator_of_pos (S : StronglyContinuousSemigroup X) {c : ℝ≥0} (hc : 0 < c) :
    (S.rescale c).generator = (c : ℝ) • S.generator := by
  refine LinearPMap.ext ?_ fun x hx₁ hx₂ ↦ ?_
  · rw [(S.rescale c).generator_domain, LinearPMap.smul_domain, S.generator_domain,
      S.rescale_domain_of_pos hc]
  · have hxS : x ∈ S.domain := by simpa [S.generator_domain] using hx₂
    have hxR : x ∈ (S.rescale c).domain := by simpa [(S.rescale c).generator_domain] using hx₁
    change (S.rescale c).generator ⟨x, hx₁⟩ = ((c : ℝ) • S.generator) ⟨x, hx₂⟩
    rw [LinearPMap.smul_apply]
    exact (S.rescale c).generator_eq_of_tendsto hxR
      (tendsto_rescale_genQuot hc (S.generator_tendsto ⟨x, hxS⟩))

end StronglyContinuousSemigroup

namespace ContractionSemigroup

/-- Time-rescaled contraction semigroup `t ↦ S (c * t)` for `c : ℝ≥0`. -/
def rescale (S : ContractionSemigroup X) (c : ℝ≥0) : ContractionSemigroup X where
  toStronglyContinuousSemigroup := S.toStronglyContinuousSemigroup.rescale c
  contracting t := S.contracting (c * t)

/-- Function-level unfolding of `ContractionSemigroup.rescale`. -/
theorem rescale_def (S : ContractionSemigroup X) (c : ℝ≥0) :
    ⇑(S.rescale c) = fun t ↦ S (c * t) := by funext t; rw [rescale]; rfl

/-- Underlying strongly continuous semigroup of `ContractionSemigroup.rescale`. -/
@[simp]
theorem rescale_toStronglyContinuousSemigroup (S : ContractionSemigroup X) (c : ℝ≥0) :
    (S.rescale c).toStronglyContinuousSemigroup = S.toStronglyContinuousSemigroup.rescale c := by
  rw [rescale]

/-- Operator of `ContractionSemigroup.rescale` at nonnegative time `t`. -/
@[simp, grind =]
theorem rescale_apply (S : ContractionSemigroup X) (c t : ℝ≥0) :
    S.rescale c t = S (c * t) := by
  rw [← toStronglyContinuousSemigroup_apply, rescale_toStronglyContinuousSemigroup,
    StronglyContinuousSemigroup.rescale_apply, toStronglyContinuousSemigroup_apply]

end ContractionSemigroup

end Rescale

/-! ### 2. Direct product semigroups -/

section Prod

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

private theorem norm_prodMap_le {X₁ Y₁ X₂ Y₂ : Type*}
    [SeminormedAddCommGroup X₁] [NormedSpace ℝ X₁]
    [SeminormedAddCommGroup Y₁] [NormedSpace ℝ Y₁]
    [SeminormedAddCommGroup X₂] [NormedSpace ℝ X₂]
    [SeminormedAddCommGroup Y₂] [NormedSpace ℝ Y₂]
    (A : X₁ →L[ℝ] X₂) (B : Y₁ →L[ℝ] Y₂) :
    ‖A.prodMap B‖ ≤ max ‖A‖ ‖B‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (le_max_of_le_left (norm_nonneg A)) fun p ↦ ?_
  rw [ContinuousLinearMap.coe_prodMap', Prod.map_apply, Prod.norm_def, Prod.norm_def]
  exact max_le
    ((A.le_opNorm p.1).trans (mul_le_mul (le_max_left _ _) (le_max_left _ _) (norm_nonneg _)
      (le_max_of_le_left (norm_nonneg A))))
    ((B.le_opNorm p.2).trans (mul_le_mul (le_max_right _ _) (le_max_right _ _) (norm_nonneg _)
      (le_max_of_le_left (norm_nonneg A))))

namespace StronglyContinuousSemigroup

/-- Direct product `t ↦ (S t).prodMap (T t)` of strongly continuous semigroups on `X × Y`. -/
def prod (S : StronglyContinuousSemigroup X) (T : StronglyContinuousSemigroup Y) :
    StronglyContinuousSemigroup (X × Y) where
  toFun t := (S t).prodMap (T t)
  map_zero' := by ext p <;> simp
  map_add' s t := by ext p <;> simp
  continuousAt_zero' p := (S.continuousAt_zero p.1).prodMk_nhds (T.continuousAt_zero p.2)

/-- Function-level unfolding of `StronglyContinuousSemigroup.prod`. -/
theorem prod_def (S : StronglyContinuousSemigroup X) (T : StronglyContinuousSemigroup Y) :
    ⇑(S.prod T) = fun t ↦ (S t).prodMap (T t) := by rw [prod]; rfl

/-- Operator of `S.prod T` at nonnegative time `t`. -/
@[simp, grind =]
theorem prod_apply (S : StronglyContinuousSemigroup X) (T : StronglyContinuousSemigroup Y)
    (t : ℝ≥0) :
    (S.prod T) t = (S t).prodMap (T t) := by rw [prod]; rfl

/-- Pointwise evaluation of `S.prod T` on `p : X × Y`. -/
theorem prod_apply_apply (S : StronglyContinuousSemigroup X) (T : StronglyContinuousSemigroup Y)
    (t : ℝ≥0) (p : X × Y) :
    (S.prod T) t p = (S t p.1, T t p.2) := by
  rw [prod_apply, ContinuousLinearMap.coe_prodMap', Prod.map_apply]

/-- Real-time operator of `S.prod T` at any `t : ℝ`. -/
@[simp]
theorem prod_realOperator (S : StronglyContinuousSemigroup X) (T : StronglyContinuousSemigroup Y)
    (t : ℝ) :
    (S.prod T).realOperator t = (S.realOperator t).prodMap (T.realOperator t) := by
  rw [realOperator_def, realOperator_def, realOperator_def, prod_apply]

/-- Pointwise evaluation of `(S.prod T).realOperator t` on `p : X × Y`. -/
theorem prod_realOperator_apply (S : StronglyContinuousSemigroup X)
    (T : StronglyContinuousSemigroup Y) (t : ℝ) (p : X × Y) :
    (S.prod T).realOperator t p = (S.realOperator t p.1, T.realOperator t p.2) := by
  rw [prod_realOperator, ContinuousLinearMap.coe_prodMap', Prod.map_apply]

/-- The direct product of the identity semigroups on `X` and `Y` is the identity semigroup on
`X × Y`. -/
@[simp]
theorem id_prod_id :
    (StronglyContinuousSemigroup.id X).prod (StronglyContinuousSemigroup.id Y) =
      StronglyContinuousSemigroup.id (X × Y) := by ext t p <;> simp

/-- Exponential growth bound of a direct product semigroup `S.prod T`: if `S` has bound `(ω₁, M₁)`
and `T` has bound `(ω₂, M₂)`, then `S.prod T` has bound `(max ω₁ ω₂, max M₁ M₂)`. -/
theorem HasGrowthBound.prod {S : StronglyContinuousSemigroup X}
    {T : StronglyContinuousSemigroup Y} {ω₁ M₁ ω₂ M₂ : ℝ}
    (hS : S.HasGrowthBound ω₁ M₁) (hT : T.HasGrowthBound ω₂ M₂) :
    (S.prod T).HasGrowthBound (max ω₁ ω₂) (max M₁ M₂) := by
  refine hasGrowthBound_of_bound (hS.one_le.trans (le_max_left M₁ M₂)) fun t ht ↦ ?_
  rw [S.prod_realOperator T t]
  exact (norm_prodMap_le _ _).trans (max_le
    ((hS.mono (le_max_left ω₁ ω₂) (le_max_left M₁ M₂)).bound t ht)
    ((hT.mono (le_max_right ω₁ ω₂) (le_max_right M₁ M₂)).bound t ht))

private theorem prod_genQuot_eq (S : StronglyContinuousSemigroup X)
    (T : StronglyContinuousSemigroup Y) (t : ℝ) (p : X × Y) :
    (1 / t) • ((S.prod T).realOperator t p - p) =
      ((1 / t) • (S.realOperator t p.1 - p.1), (1 / t) • (T.realOperator t p.2 - p.2)) := by
  rw [S.prod_realOperator_apply T t p]; rfl

/-- A pair `p : X × Y` lies in `(S.prod T).domain` if and only if `p.1 ∈ S.domain` and
`p.2 ∈ T.domain`. -/
@[simp]
theorem mem_prod_domain_iff (S : StronglyContinuousSemigroup X)
    (T : StronglyContinuousSemigroup Y) (p : X × Y) :
    p ∈ (S.prod T).domain ↔ p.1 ∈ S.domain ∧ p.2 ∈ T.domain := by
  simp only [mem_domain_iff_tendsto, prod_genQuot_eq, Prod.exists, nhds_prod_eq, tendsto_prod_iff']
  exact ⟨fun ⟨a, b, ha, hb⟩ ↦ ⟨⟨a, ha⟩, ⟨b, hb⟩⟩, fun ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ ↦ ⟨a, b, ha, hb⟩⟩

/-- The generator domain of `S.prod T` is the submodule product `S.domain.prod T.domain`. -/
theorem prod_domain (S : StronglyContinuousSemigroup X) (T : StronglyContinuousSemigroup Y) :
    (S.prod T).domain = S.domain.prod T.domain := by ext p; simp [Submodule.mem_prod]

/-- The generator of `S.prod T` acts coordinatewise by `(S.generator, T.generator)`. -/
@[simp]
theorem prod_generator_apply (S : StronglyContinuousSemigroup X)
    (T : StronglyContinuousSemigroup Y) (p : (S.prod T).generator.domain) :
    (S.prod T).generator p =
      (S.generator ⟨(p : X × Y).1,
          S.generator_domain.symm ▸
            ((S.mem_prod_domain_iff T p).mp ((S.prod T).generator_domain ▸ p.property)).1⟩,
        T.generator ⟨(p : X × Y).2,
          T.generator_domain.symm ▸
            ((S.mem_prod_domain_iff T p).mp ((S.prod T).generator_domain ▸ p.property)).2⟩) := by
  have hp : (p : X × Y) ∈ (S.prod T).domain := (S.prod T).generator_domain ▸ p.property
  have hp₁ : (p : X × Y).1 ∈ S.domain := ((S.mem_prod_domain_iff T p).mp hp).1
  have hp₂ : (p : X × Y).2 ∈ T.domain := ((S.mem_prod_domain_iff T p).mp hp).2
  refine (S.prod T).generator_eq_of_tendsto hp ?_
  exact ((S.generator_tendsto ⟨(p : X × Y).1, hp₁⟩).prodMk_nhds
    (T.generator_tendsto ⟨(p : X × Y).2, hp₂⟩)).congr'
    (Eventually.of_forall fun t ↦ (prod_genQuot_eq S T t p).symm)

end StronglyContinuousSemigroup

namespace ContractionSemigroup

/-- Direct product `t ↦ (S t).prodMap (T t)` of contraction semigroups on `X × Y`. -/
def prod (S : ContractionSemigroup X) (T : ContractionSemigroup Y) :
    ContractionSemigroup (X × Y) where
  toStronglyContinuousSemigroup :=
    S.toStronglyContinuousSemigroup.prod T.toStronglyContinuousSemigroup
  contracting t := (norm_prodMap_le (S t) (T t)).trans (max_le (S.contracting t) (T.contracting t))

/-- Function-level unfolding of `ContractionSemigroup.prod`. -/
theorem prod_def (S : ContractionSemigroup X) (T : ContractionSemigroup Y) :
    ⇑(S.prod T) = fun t ↦ (S t).prodMap (T t) := by funext t; rw [prod]; rfl

/-- Underlying strongly continuous semigroup of `ContractionSemigroup.prod`. -/
@[simp]
theorem prod_toStronglyContinuousSemigroup (S : ContractionSemigroup X)
    (T : ContractionSemigroup Y) :
    (S.prod T).toStronglyContinuousSemigroup =
      S.toStronglyContinuousSemigroup.prod T.toStronglyContinuousSemigroup := by rw [prod]

/-- Operator of `ContractionSemigroup.prod` at nonnegative time `t`. -/
@[simp, grind =]
theorem prod_apply (S : ContractionSemigroup X) (T : ContractionSemigroup Y) (t : ℝ≥0) :
    (S.prod T) t = (S t).prodMap (T t) := by
  rw [← toStronglyContinuousSemigroup_apply, prod_toStronglyContinuousSemigroup,
    StronglyContinuousSemigroup.prod_apply, toStronglyContinuousSemigroup_apply,
    toStronglyContinuousSemigroup_apply]

end ContractionSemigroup

end Prod

/-! ### 3. Invariant submodule restriction and the closed subspace generator theorem -/

section Restrict

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

namespace StronglyContinuousSemigroup

/-- Restriction of a strongly continuous semigroup `S` to an `S`-invariant submodule `W`. -/
def restrict (S : StronglyContinuousSemigroup X) (W : Submodule ℝ X)
    (hW : ∀ t : ℝ≥0, ∀ x ∈ W, S t x ∈ W) : StronglyContinuousSemigroup W where
  toFun t := (S t).restrict (hW t)
  map_zero' := by ext w; simp
  map_add' s t := by ext w; simp
  continuousAt_zero' w :=
    Topology.IsInducing.subtypeVal.continuousAt_iff.mpr (S.continuousAt_zero (w : X))

/-- Function-level unfolding of `StronglyContinuousSemigroup.restrict`. -/
theorem restrict_def (S : StronglyContinuousSemigroup X) (W : Submodule ℝ X)
    (hW : ∀ t : ℝ≥0, ∀ x ∈ W, S t x ∈ W) :
    ⇑(S.restrict W hW) = fun t ↦ (S t).restrict (hW t) := by rw [restrict]; rfl

/-- Operator of `S.restrict W hW` at nonnegative time `t`. -/
theorem restrict_apply (S : StronglyContinuousSemigroup X) (W : Submodule ℝ X)
    (hW : ∀ t : ℝ≥0, ∀ x ∈ W, S t x ∈ W) (t : ℝ≥0) :
    S.restrict W hW t = (S t).restrict (hW t) := by rw [restrict]; rfl

/-- Coercing the restricted semigroup orbit back into `X` recovers the ambient orbit. -/
@[simp, grind =]
theorem coe_restrict_apply (S : StronglyContinuousSemigroup X) (W : Submodule ℝ X)
    (hW : ∀ t : ℝ≥0, ∀ x ∈ W, S t x ∈ W) (t : ℝ≥0) (w : W) :
    ((S.restrict W hW t w : W) : X) = S t w := by
  rw [restrict_apply, ContinuousLinearMap.coe_restrict_apply]

/-- Coercing the restricted real-time operator back into `X` recovers the ambient real-time
operator at every `t : ℝ`. -/
@[simp]
theorem coe_restrict_realOperator_apply (S : StronglyContinuousSemigroup X) (W : Submodule ℝ X)
    (hW : ∀ t : ℝ≥0, ∀ x ∈ W, S t x ∈ W) (t : ℝ) (w : W) :
    (((S.restrict W hW).realOperator t w : W) : X) = S.realOperator t w := by
  rw [realOperator_def, realOperator_def, coe_restrict_apply]

/-- Restricting a semigroup operator to an invariant submodule does not increase its operator
norm. -/
theorem norm_restrict_apply_le (S : StronglyContinuousSemigroup X) (W : Submodule ℝ X)
    (hW : ∀ t : ℝ≥0, ∀ x ∈ W, S t x ∈ W) (t : ℝ≥0) :
    ‖S.restrict W hW t‖ ≤ ‖S t‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun w ↦ ?_
  change ‖((S.restrict W hW t w : W) : X)‖ ≤ ‖S t‖ * ‖(w : X)‖
  rw [coe_restrict_apply]
  exact (S t).le_opNorm (w : X)

/-- Any exponential growth bound `(ω, M)` of `S` passes unchanged to `S.restrict W hW`. -/
theorem HasGrowthBound.restrict {S : StronglyContinuousSemigroup X} {ω M : ℝ}
    (hb : S.HasGrowthBound ω M) (W : Submodule ℝ X)
    (hW : ∀ t : ℝ≥0, ∀ x ∈ W, S t x ∈ W) :
    (S.restrict W hW).HasGrowthBound ω M := by
  refine hasGrowthBound_of_bound hb.one_le fun t ht ↦ ?_
  rw [realOperator_def]
  exact (S.norm_restrict_apply_le W hW t.toNNReal).trans
    (by rw [← realOperator_def]; exact hb.bound t ht)

private theorem coe_restrict_genQuot (S : StronglyContinuousSemigroup X) (W : Submodule ℝ X)
    (hW : ∀ t : ℝ≥0, ∀ x ∈ W, S t x ∈ W) (t : ℝ) (w : W) :
    (((1 / t) • ((S.restrict W hW).realOperator t w - w) : W) : X) =
      (1 / t) • (S.realOperator t w - w) := by
  rw [Submodule.coe_smul_of_tower, AddSubgroupClass.coe_sub, coe_restrict_realOperator_apply]

private theorem eventually_genQuot_mem_of_invariant (S : StronglyContinuousSemigroup X)
    (W : Submodule ℝ X) (hW : ∀ t : ℝ≥0, ∀ x ∈ W, S t x ∈ W) {x : X} (hxW : x ∈ W) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, (1 / t) • (S.realOperator t x - x) ∈ (W : Set X) :=
  Eventually.of_forall fun t ↦ by
    rw [SetLike.mem_coe, realOperator_def]
    exact W.smul_mem (1 / t) (W.sub_mem (hW t.toNNReal x hxW) hxW)

/-- Every vector in the generator domain of an invariant submodule restriction also lies in the
ambient generator domain `S.domain`. -/
theorem coe_mem_domain_of_mem_restrict_domain (S : StronglyContinuousSemigroup X)
    (W : Submodule ℝ X) (hW : ∀ t : ℝ≥0, ∀ x ∈ W, S t x ∈ W) {w : W}
    (hw : w ∈ (S.restrict W hW).domain) :
    (w : X) ∈ S.domain := by
  rw [mem_domain_iff_tendsto] at hw ⊢
  obtain ⟨u, hu⟩ := hw
  exact ⟨(u : X), (W.subtypeL.continuous.tendsto u |>.comp hu).congr'
    (Eventually.of_forall fun t ↦ coe_restrict_genQuot S W hW t w)⟩

/-- **Closed invariant subspace generator domain characterization.** When `W` is a closed
`S`-invariant submodule of `X`, a vector `w : W` lies in `(S.restrict W hW).domain` if and only if
`(w : X) ∈ S.domain` (requiring no completeness assumption on `X`). -/
theorem mem_restrict_domain_iff (S : StronglyContinuousSemigroup X) (W : Submodule ℝ X)
    (hW : ∀ t : ℝ≥0, ∀ x ∈ W, S t x ∈ W) (hWc : IsClosed (W : Set X)) (w : W) :
    w ∈ (S.restrict W hW).domain ↔ (w : X) ∈ S.domain := by
  refine ⟨S.coe_mem_domain_of_mem_restrict_domain W hW, fun hw ↦ ?_⟩
  rw [mem_domain_iff_tendsto] at hw ⊢
  obtain ⟨y, hy⟩ := hw
  have hyW : y ∈ W := hWc.mem_of_tendsto hy (eventually_genQuot_mem_of_invariant S W hW w.property)
  exact ⟨⟨y, hyW⟩, Topology.IsInducing.subtypeVal.tendsto_nhds_iff.mpr <|
    hy.congr' (Eventually.of_forall fun t ↦ (coe_restrict_genQuot S W hW t w).symm)⟩

/-- When `W` is a closed `S`-invariant submodule of `X`, the restricted generator domain is the
preimage `S.domain.comap W.subtype`. -/
theorem restrict_domain (S : StronglyContinuousSemigroup X) (W : Submodule ℝ X)
    (hW : ∀ t : ℝ≥0, ∀ x ∈ W, S t x ∈ W) (hWc : IsClosed (W : Set X)) :
    (S.restrict W hW).domain = S.domain.comap W.subtype :=
  Submodule.ext (S.mem_restrict_domain_iff W hW hWc)

/-- Coercing the restricted generator value back into `X` agrees with `S.generator` on every
element of `(S.restrict W hW).generator.domain`. -/
@[simp]
theorem coe_restrict_generator_apply (S : StronglyContinuousSemigroup X) (W : Submodule ℝ X)
    (hW : ∀ t : ℝ≥0, ∀ x ∈ W, S t x ∈ W) (w : (S.restrict W hW).generator.domain) :
    (((S.restrict W hW).generator w : W) : X) =
      S.generator ⟨(w : X),
        S.generator_domain.symm ▸
          S.coe_mem_domain_of_mem_restrict_domain W hW
            ((S.restrict W hW).generator_domain ▸ w.property)⟩ := by
  have hwR : (w : W) ∈ (S.restrict W hW).domain := (S.restrict W hW).generator_domain ▸ w.property
  have hwX : ((w : W) : X) ∈ S.domain := S.coe_mem_domain_of_mem_restrict_domain W hW hwR
  symm
  refine S.generator_eq_of_tendsto hwX ?_
  exact (W.subtypeL.continuous.tendsto ((S.restrict W hW).generator w) |>.comp
    ((S.restrict W hW).generator_tendsto ⟨(w : W), hwR⟩)).congr'
    (Eventually.of_forall fun t ↦ coe_restrict_genQuot S W hW t (w : W))

/-- A closed `S`-invariant submodule `W` is invariant under the infinitesimal generator
`S.generator` in the sense of `LinearPMap.IsInvariant`. -/
theorem generator_isInvariant_of_isClosed (S : StronglyContinuousSemigroup X) (W : Submodule ℝ X)
    (hW : ∀ t : ℝ≥0, ∀ x ∈ W, S t x ∈ W) (hWc : IsClosed (W : Set X)) :
    S.generator.IsInvariant W := by
  rw [LinearPMap.isInvariant_iff]
  intro x hxW
  exact hWc.mem_of_tendsto (S.generator_tendsto ⟨(x : X), S.generator_domain ▸ x.property⟩)
    (eventually_genQuot_mem_of_invariant S W hW hxW)

/-- **Closed invariant subspace generator theorem.** When `W` is a closed `S`-invariant submodule,
the generator of `S.restrict W hW` is the `LinearPMap.restrict` part of `S.generator` in `W`. -/
theorem restrict_generator (S : StronglyContinuousSemigroup X) (W : Submodule ℝ X)
    (hW : ∀ t : ℝ≥0, ∀ x ∈ W, S t x ∈ W) (hWc : IsClosed (W : Set X)) :
    (S.restrict W hW).generator =
      S.generator.restrict (S.generator_isInvariant_of_isClosed W hW hWc).apply_mem := by
  refine LinearPMap.ext ?_ fun w hw₁ hw₂ ↦ Subtype.ext ?_
  · rw [(S.restrict W hW).generator_domain, S.restrict_domain W hW hWc,
      LinearPMap.restrict_domain, S.generator_domain]
  · change (((S.restrict W hW).generator ⟨w, hw₁⟩ : W) : X) =
      ((S.generator.restrict (S.generator_isInvariant_of_isClosed W hW hWc).apply_mem
        ⟨w, hw₂⟩ : W) : X)
    rw [S.coe_restrict_generator_apply W hW ⟨w, hw₁⟩, LinearPMap.coe_restrict_apply]

end StronglyContinuousSemigroup

namespace ContractionSemigroup

/-- Restriction of a contraction semigroup `S` to an `S`-invariant submodule `W`. -/
def restrict (S : ContractionSemigroup X) (W : Submodule ℝ X)
    (hW : ∀ t : ℝ≥0, ∀ x ∈ W, S t x ∈ W) : ContractionSemigroup W where
  toStronglyContinuousSemigroup := S.toStronglyContinuousSemigroup.restrict W hW
  contracting t :=
    (S.toStronglyContinuousSemigroup.norm_restrict_apply_le W hW t).trans (S.contracting t)

/-- Function-level unfolding of `ContractionSemigroup.restrict`. -/
theorem restrict_def (S : ContractionSemigroup X) (W : Submodule ℝ X)
    (hW : ∀ t : ℝ≥0, ∀ x ∈ W, S t x ∈ W) :
    ⇑(S.restrict W hW) = fun t ↦ (S t).restrict (hW t) := by funext t; rw [restrict]; rfl

/-- Underlying strongly continuous semigroup of `ContractionSemigroup.restrict`. -/
@[simp]
theorem restrict_toStronglyContinuousSemigroup (S : ContractionSemigroup X) (W : Submodule ℝ X)
    (hW : ∀ t : ℝ≥0, ∀ x ∈ W, S t x ∈ W) :
    (S.restrict W hW).toStronglyContinuousSemigroup =
      S.toStronglyContinuousSemigroup.restrict W hW := by rw [restrict]

/-- Coercing the restricted contraction semigroup orbit back into `X` recovers the ambient
orbit. -/
@[simp, grind =]
theorem coe_restrict_apply (S : ContractionSemigroup X) (W : Submodule ℝ X)
    (hW : ∀ t : ℝ≥0, ∀ x ∈ W, S t x ∈ W) (t : ℝ≥0) (w : W) :
    ((S.restrict W hW t w : W) : X) = S t w := by
  rw [← toStronglyContinuousSemigroup_apply, restrict_toStronglyContinuousSemigroup,
    StronglyContinuousSemigroup.coe_restrict_apply, toStronglyContinuousSemigroup_apply]

end ContractionSemigroup

end Restrict

/-! ### 4. Dense-core strong continuity constructor -/

section DenseCore

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- **Dense-core strong continuity at zero.** If an operator family `F : ℝ≥0 → X →L[ℝ] X` satisfies
`F 0 = id`, is uniformly bounded in operator norm on `[0, δ)` for some `δ > 0`, and is strongly
continuous at `0` on a dense subset `D ⊆ X`, then `t ↦ F t x` is continuous at `0` for every
`x : X`. -/
theorem continuousAt_zero_of_dense {F : ℝ≥0 → X →L[ℝ] X}
    (h0 : F 0 = ContinuousLinearMap.id ℝ X)
    (hbdd : ∃ δ : ℝ≥0, 0 < δ ∧ ∃ M : ℝ, ∀ t : ℝ≥0, t < δ → ‖F t‖ ≤ M)
    {D : Set X} (hD : Dense D)
    (hcont : ∀ x ∈ D, ContinuousAt (fun t : ℝ≥0 ↦ F t x) 0) :
    ∀ x : X, ContinuousAt (fun t : ℝ≥0 ↦ F t x) 0 := by
  obtain ⟨δ₀, hδ₀, M, hM⟩ := hbdd
  have hM_nonneg : 0 ≤ M := (norm_nonneg (F 0)).trans (hM 0 hδ₀)
  have hM2_pos : 0 < M + 2 := by linarith
  have hM1_pos : 0 < M + 1 := by linarith
  intro x
  rw [Metric.continuousAt_iff]
  intro ε hε
  obtain ⟨y, hyx, hyD⟩ := Metric.dense_iff.mp hD x (ε / (M + 2)) (div_pos hε hM2_pos)
  rw [Metric.mem_ball, dist_comm, dist_eq_norm] at hyx
  obtain ⟨δ₁, hδ₁, hFy⟩ :=
    Metric.continuousAt_iff.mp (hcont y hyD) (ε / (M + 2)) (div_pos hε hM2_pos)
  refine ⟨min (δ₀ : ℝ) δ₁, lt_min (NNReal.coe_pos.mpr hδ₀) hδ₁, fun {t} ht ↦ ?_⟩
  have ht₀ : t < δ₀ := NNReal.coe_lt_coe.mp <| by
    simpa [NNReal.dist_eq, abs_of_nonneg t.coe_nonneg] using ht.trans_le (min_le_left _ _)
  have hFty : ‖F t y - y‖ < ε / (M + 2) := by
    simpa [h0, dist_eq_norm] using hFy (ht.trans_le (min_le_right _ _))
  have hsplit : F t x - x = F t (x - y) + (F t y - y) + (y - x) := by rw [map_sub]; abel
  rw [h0, ContinuousLinearMap.id_apply, dist_eq_norm, hsplit]
  calc ‖F t (x - y) + (F t y - y) + (y - x)‖
      ≤ ‖F t (x - y) + (F t y - y)‖ + ‖y - x‖ := norm_add_le _ _
    _ ≤ ‖F t (x - y)‖ + ‖F t y - y‖ + ‖x - y‖ := by
        gcongr
        · exact norm_add_le _ _
        · rw [norm_sub_rev]
    _ ≤ M * ‖x - y‖ + ‖F t y - y‖ + ‖x - y‖ := by
        gcongr; exact ((F t).le_opNorm (x - y)).trans
          (mul_le_mul_of_nonneg_right (hM t ht₀) (norm_nonneg _))
    _ = (M + 1) * ‖x - y‖ + ‖F t y - y‖ := by ring
    _ < (M + 1) * (ε / (M + 2)) + ε / (M + 2) :=
        add_lt_add (mul_lt_mul_of_pos_left hyx hM1_pos) hFty
    _ = ε := by
        rw [show (M + 1) * (ε / (M + 2)) + ε / (M + 2) = (M + 2) * (ε / (M + 2)) by ring,
          mul_div_cancel₀ ε hM2_pos.ne']

namespace StronglyContinuousSemigroup

/-- Construct a strongly continuous semigroup from an algebraic operator semigroup `F` that is
locally bounded in operator norm near `0` and strongly continuous at `0` on a dense subset `D`. -/
def ofDense (F : ℝ≥0 → X →L[ℝ] X)
    (h0 : F 0 = ContinuousLinearMap.id ℝ X)
    (hadd : ∀ s t : ℝ≥0, F (s + t) = (F s).comp (F t))
    (hbdd : ∃ δ : ℝ≥0, 0 < δ ∧ ∃ M : ℝ, ∀ t : ℝ≥0, t < δ → ‖F t‖ ≤ M)
    {D : Set X} (hD : Dense D)
    (hcont : ∀ x ∈ D, ContinuousAt (fun t : ℝ≥0 ↦ F t x) 0) :
    StronglyContinuousSemigroup X where
  toFun := F
  map_zero' := h0
  map_add' := hadd
  continuousAt_zero' := continuousAt_zero_of_dense h0 hbdd hD hcont

/-- Function-level unfolding of `StronglyContinuousSemigroup.ofDense`. -/
theorem ofDense_def (F : ℝ≥0 → X →L[ℝ] X)
    (h0 : F 0 = ContinuousLinearMap.id ℝ X)
    (hadd : ∀ s t : ℝ≥0, F (s + t) = (F s).comp (F t))
    (hbdd : ∃ δ : ℝ≥0, 0 < δ ∧ ∃ M : ℝ, ∀ t : ℝ≥0, t < δ → ‖F t‖ ≤ M)
    {D : Set X} (hD : Dense D)
    (hcont : ∀ x ∈ D, ContinuousAt (fun t : ℝ≥0 ↦ F t x) 0) :
    ⇑(ofDense F h0 hadd hbdd hD hcont) = F := by rw [ofDense]; rfl

/-- Operator of `StronglyContinuousSemigroup.ofDense` at nonnegative time `t`. -/
@[simp, grind =]
theorem ofDense_apply (F : ℝ≥0 → X →L[ℝ] X)
    (h0 : F 0 = ContinuousLinearMap.id ℝ X)
    (hadd : ∀ s t : ℝ≥0, F (s + t) = (F s).comp (F t))
    (hbdd : ∃ δ : ℝ≥0, 0 < δ ∧ ∃ M : ℝ, ∀ t : ℝ≥0, t < δ → ‖F t‖ ≤ M)
    {D : Set X} (hD : Dense D)
    (hcont : ∀ x ∈ D, ContinuousAt (fun t : ℝ≥0 ↦ F t x) 0) (t : ℝ≥0) :
    ofDense F h0 hadd hbdd hD hcont t = F t := by rw [ofDense]; rfl

end StronglyContinuousSemigroup

end DenseCore

/-! ### 5. Extended similarity algebra and isometric similarity -/

section Similarity

variable {X Y Z : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]

namespace StronglyContinuousSemigroup

/-- Operator of the similar semigroup `S.similar e` at nonnegative time `t` as a composition of
continuous linear maps. -/
@[simp]
theorem similar_apply (S : StronglyContinuousSemigroup X) (e : X ≃L[ℝ] Y) (t : ℝ≥0) :
    S.similar e t = (e : X →L[ℝ] Y).comp ((S t).comp (e.symm : Y →L[ℝ] X)) :=
  ContinuousLinearMap.ext (S.similar_apply_apply e t)

/-- Real-time operator of `S.similar e` at any `t : ℝ` as a composition of continuous linear
maps. -/
theorem similar_realOperator (S : StronglyContinuousSemigroup X) (e : X ≃L[ℝ] Y) (t : ℝ) :
    (S.similar e).realOperator t =
      (e : X →L[ℝ] Y).comp ((S.realOperator t).comp (e.symm : Y →L[ℝ] X)) :=
  ContinuousLinearMap.ext (S.similar_realOperator_apply e t)

/-- Transporting a semigroup along the identity continuous linear equivalence returns `S`. -/
@[simp]
theorem similar_refl (S : StronglyContinuousSemigroup X) :
    S.similar (ContinuousLinearEquiv.refl ℝ X) = S := by ext t x; simp

/-- Transporting a semigroup along `e₁` and then `e₂` agrees with transporting along
`e₁.trans e₂`. -/
theorem similar_trans (S : StronglyContinuousSemigroup X) (e₁ : X ≃L[ℝ] Y) (e₂ : Y ≃L[ℝ] Z) :
    (S.similar e₁).similar e₂ = S.similar (e₁.trans e₂) := by ext t z; simp

/-- Conjugating `S` by `e : X ≃L[ℝ] Y` preserves the exponential growth rate `ω` and replaces the
multiplicative constant `M` by `max 1 (‖e‖ * ‖e.symm‖ * M)` (valid unconditionally, including on
trivial spaces where operator norms vanish). -/
theorem HasGrowthBound.similar {S : StronglyContinuousSemigroup X} {ω M : ℝ}
    (hb : S.HasGrowthBound ω M) (e : X ≃L[ℝ] Y) :
    (S.similar e).HasGrowthBound ω
      (max 1 (‖(e : X →L[ℝ] Y)‖ * ‖(e.symm : Y →L[ℝ] X)‖ * M)) := by
  refine hasGrowthBound_of_bound (le_max_left _ _) fun t ht ↦ ?_
  rw [S.similar_realOperator e t]
  calc ‖(e : X →L[ℝ] Y).comp ((S.realOperator t).comp (e.symm : Y →L[ℝ] X))‖
      ≤ ‖(e : X →L[ℝ] Y)‖ * (‖S.realOperator t‖ * ‖(e.symm : Y →L[ℝ] X)‖) :=
        (ContinuousLinearMap.opNorm_comp_le _ _).trans
          (mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _))
    _ ≤ ‖(e : X →L[ℝ] Y)‖ * ((M * Real.exp (ω * t)) * ‖(e.symm : Y →L[ℝ] X)‖) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right (hb.bound t ht) (norm_nonneg _)) (norm_nonneg _)
    _ = (‖(e : X →L[ℝ] Y)‖ * ‖(e.symm : Y →L[ℝ] X)‖ * M) * Real.exp (ω * t) := by ring
    _ ≤ max 1 (‖(e : X →L[ℝ] Y)‖ * ‖(e.symm : Y →L[ℝ] X)‖ * M) * Real.exp (ω * t) :=
        mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_nonneg _)

/-- On a nontrivial normed space `X`, `1 ≤ ‖e‖ * ‖e.symm‖ * M`, so `S.similar e` has growth bound
`(ω, ‖e‖ * ‖e.symm‖ * M)` without `max 1`. -/
theorem HasGrowthBound.similar_of_nontrivial [Nontrivial X]
    {S : StronglyContinuousSemigroup X} {ω M : ℝ}
    (hb : S.HasGrowthBound ω M) (e : X ≃L[ℝ] Y) :
    (S.similar e).HasGrowthBound ω (‖(e : X →L[ℝ] Y)‖ * ‖(e.symm : Y →L[ℝ] X)‖ * M) := by
  have hcomp : (e.symm : Y →L[ℝ] X).comp (e : X →L[ℝ] Y) = ContinuousLinearMap.id ℝ X := by
    ext x; simp
  have hone : 1 ≤ ‖(e : X →L[ℝ] Y)‖ * ‖(e.symm : Y →L[ℝ] X)‖ := by
    calc (1 : ℝ) = ‖ContinuousLinearMap.id ℝ X‖ := ContinuousLinearMap.norm_id.symm
      _ = ‖(e.symm : Y →L[ℝ] X).comp (e : X →L[ℝ] Y)‖ := by rw [hcomp]
      _ ≤ ‖(e.symm : Y →L[ℝ] X)‖ * ‖(e : X →L[ℝ] Y)‖ := ContinuousLinearMap.opNorm_comp_le _ _
      _ = ‖(e : X →L[ℝ] Y)‖ * ‖(e.symm : Y →L[ℝ] X)‖ := mul_comm _ _
  have hM : 1 ≤ ‖(e : X →L[ℝ] Y)‖ * ‖(e.symm : Y →L[ℝ] X)‖ * M := by
    simpa using mul_le_mul hone hb.one_le zero_le_one (zero_le_one.trans hone)
  simpa only [max_eq_right hM] using hb.similar e

end StronglyContinuousSemigroup

namespace ContractionSemigroup

/-- Isometric similarity of a contraction semigroup `S` along a linear isometric equivalence
`e : X ≃ₗᵢ[ℝ] Y`. -/
def similarIsometry (S : ContractionSemigroup X) (e : X ≃ₗᵢ[ℝ] Y) : ContractionSemigroup Y where
  toStronglyContinuousSemigroup := S.toStronglyContinuousSemigroup.similar e.toContinuousLinearEquiv
  contracting t := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun y ↦ ?_
    change ‖(S.toStronglyContinuousSemigroup.similar e.toContinuousLinearEquiv) t y‖ ≤ 1 * ‖y‖
    rw [StronglyContinuousSemigroup.similar_apply_apply, one_mul]
    calc ‖e.toContinuousLinearEquiv (S t (e.toContinuousLinearEquiv.symm y))‖
        = ‖S t (e.symm y)‖ := e.norm_map _
      _ ≤ ‖S t‖ * ‖e.symm y‖ := (S t).le_opNorm _
      _ ≤ 1 * ‖y‖ := by
          rw [e.symm.norm_map]
          exact mul_le_mul_of_nonneg_right (S.contracting t) (norm_nonneg y)
      _ = ‖y‖ := one_mul _

/-- Function-level unfolding of `ContractionSemigroup.similarIsometry`. -/
theorem similarIsometry_def (S : ContractionSemigroup X) (e : X ≃ₗᵢ[ℝ] Y) :
    ⇑(S.similarIsometry e) =
      ⇑(S.toStronglyContinuousSemigroup.similar e.toContinuousLinearEquiv) := by
  funext t; rw [similarIsometry]; rfl

/-- Underlying strongly continuous semigroup of `ContractionSemigroup.similarIsometry`. -/
@[simp]
theorem similarIsometry_toStronglyContinuousSemigroup (S : ContractionSemigroup X)
    (e : X ≃ₗᵢ[ℝ] Y) :
    (S.similarIsometry e).toStronglyContinuousSemigroup =
      S.toStronglyContinuousSemigroup.similar e.toContinuousLinearEquiv := by rw [similarIsometry]

/-- Operator of `ContractionSemigroup.similarIsometry` at nonnegative time `t`. -/
@[simp, grind =]
theorem similarIsometry_apply (S : ContractionSemigroup X) (e : X ≃ₗᵢ[ℝ] Y) (t : ℝ≥0) :
    S.similarIsometry e t =
      (e.toContinuousLinearEquiv : X →L[ℝ] Y).comp
        ((S t).comp (e.toContinuousLinearEquiv.symm : Y →L[ℝ] X)) := by
  rw [← toStronglyContinuousSemigroup_apply, similarIsometry_toStronglyContinuousSemigroup,
    StronglyContinuousSemigroup.similar_apply, toStronglyContinuousSemigroup_apply]

/-- Pointwise evaluation of `ContractionSemigroup.similarIsometry` at nonnegative time `t`. -/
theorem similarIsometry_apply_apply (S : ContractionSemigroup X) (e : X ≃ₗᵢ[ℝ] Y) (t : ℝ≥0)
    (y : Y) :
    S.similarIsometry e t y = e (S t (e.symm y)) :=
  S.toStronglyContinuousSemigroup.similar_apply_apply e.toContinuousLinearEquiv t y

end ContractionSemigroup

end Similarity

/-! ### 6. Domain-authentic nontrivial witnesses on `ℝ × ℝ` -/

section Witnesses

private theorem ofBounded_smul_id_apply (c : ℝ) (t : ℝ≥0) (x : ℝ) :
    StronglyContinuousSemigroup.ofBounded (c • ContinuousLinearMap.id ℝ ℝ) t x =
      Real.exp ((t : ℝ) * c) * x := by
  have heig : ((t : ℝ) • (c • ContinuousLinearMap.id ℝ ℝ)) x = ((t : ℝ) * c) • x := by
    simp
    ring
  rw [StronglyContinuousSemigroup.ofBounded_apply_apply,
    ContinuousLinearMap.exp_apply_of_apply_eq_smul _ heig, ← Real.exp_eq_exp_ℝ, smul_eq_mul]

/-- Non-vacuity and separation witness on the nontrivial Banach space `ℝ × ℝ`: the direct product
of two `ofBounded` scalar semigroups with distinct rates `-1` and `2` has a nonzero generator that
is strictly altered by `rescale 0`, admits the first coordinate axis `LinearMap.ker (snd)` as a
proper nonzero closed invariant subspace with nonzero restricted generator, and fails to preserve
the closed diagonal subspace `LinearMap.ker (fst - snd)`. -/
theorem exists_anisotropic_prod_restrict_rescale_witness :
    ∃ (S : StronglyContinuousSemigroup (ℝ × ℝ))
      (W U : Submodule ℝ (ℝ × ℝ))
      (hW : ∀ t : ℝ≥0, ∀ p ∈ W, S t p ∈ W),
      S.generator ≠ 0 ∧
      (S.rescale 0).generator ≠ S.generator ∧
      ⊥ < W ∧ W < ⊤ ∧ IsClosed (W : Set (ℝ × ℝ)) ∧
      (S.restrict W hW).generator ≠ 0 ∧
      ⊥ < U ∧ U < ⊤ ∧ IsClosed (U : Set (ℝ × ℝ)) ∧
      ¬ (∀ t : ℝ≥0, ∀ p ∈ U, S t p ∈ U) := by
  let S₁ := StronglyContinuousSemigroup.ofBounded ((-1 : ℝ) • ContinuousLinearMap.id ℝ ℝ)
  let S₂ := StronglyContinuousSemigroup.ofBounded ((2 : ℝ) • ContinuousLinearMap.id ℝ ℝ)
  let S : StronglyContinuousSemigroup (ℝ × ℝ) := S₁.prod S₂
  let W : Submodule ℝ (ℝ × ℝ) := (ContinuousLinearMap.snd ℝ ℝ ℝ).ker
  let U : Submodule ℝ (ℝ × ℝ) :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ - ContinuousLinearMap.snd ℝ ℝ ℝ).ker
  have hW : ∀ t : ℝ≥0, ∀ p ∈ W, S t p ∈ W := fun t p hp ↦ by
    rw [LinearMap.mem_ker] at hp ⊢
    change (S t p).2 = 0
    rw [StronglyContinuousSemigroup.prod_apply_apply]
    change S₂ t p.2 = 0
    have hp2 : p.2 = 0 := hp
    rw [hp2, map_zero]
  have hWc : IsClosed (W : Set (ℝ × ℝ)) := (ContinuousLinearMap.snd ℝ ℝ ℝ).isClosed_ker
  have hUc : IsClosed (U : Set (ℝ × ℝ)) :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ - ContinuousLinearMap.snd ℝ ℝ ℝ).isClosed_ker
  have he1_mem_W : ((1 : ℝ), (0 : ℝ)) ∈ W := by simp [W]
  have he1_dom_X : ((1 : ℝ), (0 : ℝ)) ∈ S.domain := by simp [S, S₁, S₂]
  have he1_dom_W : (⟨(1, 0), he1_mem_W⟩ : W) ∈ (S.restrict W hW).generator.domain :=
    (S.restrict W hW).generator_domain.symm ▸
      (S.mem_restrict_domain_iff W hW hWc ⟨(1, 0), he1_mem_W⟩).mpr he1_dom_X
  have hS1_gen : ∀ (x : ℝ) (hx : x ∈ S₁.generator.domain), S₁.generator ⟨x, hx⟩ = -x :=
    fun x hx ↦ by
    simpa using LinearPMap.congr_fun
      (StronglyContinuousSemigroup.ofBounded_generator ((-1 : ℝ) • ContinuousLinearMap.id ℝ ℝ))
      hx trivial
  have hgenW_ne : (S.restrict W hW).generator ≠ 0 := fun h0 ↦ by
    have hval : (S.restrict W hW).generator ⟨⟨(1, 0), he1_mem_W⟩, he1_dom_W⟩ = 0 :=
      LinearPMap.congr_fun h0 he1_dom_W trivial
    have hcoe : (((S.restrict W hW).generator ⟨⟨(1, 0), he1_mem_W⟩, he1_dom_W⟩ : W) : ℝ × ℝ) = 0 :=
      by rw [hval, Submodule.coe_zero]
    rw [S.coe_restrict_generator_apply W hW, S₁.prod_generator_apply S₂] at hcoe
    have h1 := congrArg Prod.fst hcoe
    dsimp only at h1
    rw [hS1_gen 1 _] at h1
    norm_num at h1
  have hgenS_ne : S.generator ≠ 0 := fun h0 ↦ by
    have hp_dom : ((1, 0) : ℝ × ℝ) ∈ S.generator.domain := S.generator_domain.symm ▸ he1_dom_X
    have hval : S.generator ⟨(1, 0), hp_dom⟩ = 0 := LinearPMap.congr_fun h0 hp_dom trivial
    rw [S₁.prod_generator_apply S₂] at hval
    have h1 := congrArg Prod.fst hval
    dsimp only at h1
    rw [hS1_gen 1 _] at h1
    norm_num at h1
  refine ⟨S, W, U, hW, hgenS_ne, S.rescale_zero_generator ▸ hgenS_ne.symm, ?_, ?_, hWc,
    hgenW_ne, ?_, ?_, hUc, ?_⟩
  · rw [bot_lt_iff_ne_bot, Submodule.ne_bot_iff]; exact ⟨(1, 0), he1_mem_W, by simp⟩
  · rw [lt_top_iff_ne_top]; intro htop
    have h01 : ((0 : ℝ), (1 : ℝ)) ∈ W := htop ▸ trivial; simp [W] at h01
  · rw [bot_lt_iff_ne_bot, Submodule.ne_bot_iff]; exact ⟨(1, 1), by simp [U], by simp⟩
  · rw [lt_top_iff_ne_top]; intro htop
    have h10 : ((1 : ℝ), (0 : ℝ)) ∈ U := htop ▸ trivial; simp [U] at h10
  · intro hU
    have hmem := hU 1 (1, 1) (by simp [U])
    rw [LinearMap.mem_ker] at hmem
    change (S 1 (1, 1)).1 - (S 1 (1, 1)).2 = 0 at hmem
    rw [StronglyContinuousSemigroup.prod_apply_apply] at hmem
    dsimp only at hmem
    rw [ofBounded_smul_id_apply (-1) 1 1, ofBounded_smul_id_apply 2 1 1, sub_eq_zero] at hmem
    norm_num at hmem

/-- Non-vacuity and separation witness for `StronglyContinuousSemigroup.ofDense` and
`ContractionSemigroup.similarIsometry` on `ℝ × ℝ`: an anisotropic contraction semigroup `C` on
`ℝ × ℝ` is non-trivially conjugated (`C.similarIsometry e ≠ C`) by the coordinate-swap linear
isometry `e`, and `ofDense` reconstructs a non-identity semigroup from strong continuity restricted
to the proper dense punctured plane `{0}ᶜ ⊂ ℝ × ℝ`. -/
theorem exists_ofDense_and_similarIsometry_witness :
    ∃ (C : ContractionSemigroup (ℝ × ℝ))
      (e : (ℝ × ℝ) ≃ₗᵢ[ℝ] (ℝ × ℝ))
      (D : Set (ℝ × ℝ))
      (hD : Dense D),
      D ≠ Set.univ ∧
      C.similarIsometry e ≠ C ∧
      StronglyContinuousSemigroup.ofDense (fun t ↦ C t) C.map_zero C.map_add
        ⟨1, one_pos, 1, fun t _ ↦ C.contracting t⟩ hD
        (fun x _ ↦ C.continuousAt_zero x) ≠ StronglyContinuousSemigroup.id (ℝ × ℝ) := by
  let S₁ := StronglyContinuousSemigroup.ofBounded ((-1 : ℝ) • ContinuousLinearMap.id ℝ ℝ)
  let C₁ : ContractionSemigroup ℝ :=
    { toStronglyContinuousSemigroup := S₁
      contracting := fun t ↦ ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ by
        change ‖S₁ t x‖ ≤ 1 * ‖x‖
        rw [ofBounded_smul_id_apply (-1) t x, norm_mul, Real.norm_of_nonneg (Real.exp_nonneg _)]
        exact mul_le_mul_of_nonneg_right
          (Real.exp_le_one_iff.mpr (by linarith [t.coe_nonneg])) (norm_nonneg x) }
  let C : ContractionSemigroup (ℝ × ℝ) := C₁.prod (ContractionSemigroup.id ℝ)
  let e : (ℝ × ℝ) ≃ₗᵢ[ℝ] (ℝ × ℝ) :=
    { toLinearEquiv := LinearEquiv.prodComm ℝ ℝ ℝ
      norm_map' := fun p ↦ max_comm ‖p.2‖ ‖p.1‖ }
  let D : Set (ℝ × ℝ) := {(0 : ℝ × ℝ)}ᶜ
  have hD : Dense D := fun p ↦ by
    by_cases hp : p = 0
    · subst hp
      rw [Metric.mem_closure_iff]
      intro ε hε
      refine ⟨(ε / 2, 0), fun h0 ↦ ?_, ?_⟩
      · simp only [Set.mem_singleton_iff, Prod.mk_eq_zero] at h0; linarith [h0.1]
      · rw [dist_zero_left, Prod.norm_def, norm_zero, Real.norm_of_nonneg (by positivity),
          max_eq_left (by positivity)]
        linarith
    · exact subset_closure hp
  have hD_ne : D ≠ Set.univ := fun huniv ↦ (huniv ▸ Set.mem_univ (0 : ℝ × ℝ)) rfl
  have hC1 : (C 1 (1, 0)).1 = Real.exp (-1) := by
    change S₁ 1 1 = Real.exp (-1)
    rw [ofBounded_smul_id_apply (-1) 1 1]
    norm_num
  have hsim_ne : C.similarIsometry e ≠ C := fun heq ↦ by
    have h1 := congrArg (fun K : ContractionSemigroup (ℝ × ℝ) ↦ (K 1 (1, 0)).1) heq
    have lhs_eq : ((C.similarIsometry e) 1 (1, 0)).1 = 1 := by
      rw [ContractionSemigroup.similarIsometry_apply_apply]
      change (C 1 (0, 1)).2 = 1
      simp [C]
    rw [lhs_eq, hC1] at h1
    exact (Real.exp_lt_one_iff.mpr (by norm_num : (-1 : ℝ) < 0)).ne h1.symm
  have hofDense_ne :
      StronglyContinuousSemigroup.ofDense (fun t ↦ C t) C.map_zero C.map_add
        ⟨1, one_pos, 1, fun t _ ↦ C.contracting t⟩ hD
        (fun x _ ↦ C.continuousAt_zero x) ≠ StronglyContinuousSemigroup.id (ℝ × ℝ) := fun hid ↦ by
    have h1 := congrArg (fun K : StronglyContinuousSemigroup (ℝ × ℝ) ↦ (K 1 (1, 0)).1) hid
    simp only [StronglyContinuousSemigroup.ofDense_apply, StronglyContinuousSemigroup.id_apply,
      ContinuousLinearMap.id_apply, hC1] at h1
    exact (Real.exp_lt_one_iff.mpr (by norm_num : (-1 : ℝ) < 0)).ne h1
  exact ⟨C, e, D, hD, hD_ne, hsim_ne, hofDense_ne⟩

end Witnesses

end TauCeti.Semigroups

end
