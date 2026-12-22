module

public import PaperLib.AlgebraicGeometry.Real.ConicCaratheodory
public import Mathlib.Algebra.GradedMonoid

import Mathlib.Topology.Algebra.Polynomial

/-!
# Multiplicative Divisor Filtrations, Sum-of-Squares Cone Duality, and Multiplier Transfers

This module develops multiplicative evaluation families (`Submodule.IsMulEvalFamily`) on graded
submodule filtrations `L : Λ → Submodule ℝ A` of commutative `ℝ`-algebras, their nonnegativity
cones `Submodule.nonnegSectionCone`, `k`-term and unbounded sum-of-squares cones
(`Submodule.sumSqTermSet`, `Submodule.sumSqSectionCone`), point-evaluation and dual cones
(`Submodule.pointEvalCone`, `Submodule.dualSumSqSectionCone`), total reality, and multiplier
support/obstruction loci (`Submodule.SupportsSumSqMultipliers`, `Submodule.noMultiplierSet`),
establishing graded product closure, the `Module.finrank` Pythagoras bound, closedness, bipolar cone
duality, open multiplier obstruction with strict Hahn–Banach separation, unconditional parity-free
transfer product certificates, and univariate polynomial witnesses via `Polynomial.degreeLE`.

## Main declarations

* `Submodule.IsMulEvalFamily`, `Submodule.nonnegSectionCone`, `Submodule.sumSqTermSet`,
  `Submodule.sumSqSectionCone`, `Submodule.pointEvalCone`, `Submodule.dualSumSqSectionCone`,
  `Submodule.IsTotallyRealSection`, `Submodule.SupportsSumSqMultipliers`,
  `Submodule.noMultiplierSet`.
* `Submodule.sumSqSectionCone_le_nonnegSectionCone`,
  `Submodule.evenSectionMul_mem_nonnegSectionCone`, `Submodule.evenSectionMul_mem_sumSqSectionCone`,
  `Submodule.mem_dualSumSqSectionCone_iff_sectionSq`,
  `Submodule.pointEvalCone_le_dualSumSqSectionCone`.
* `Submodule.sumSqSectionCone_eq_sumSqTermSet_finrank`, `Submodule.isClosed_nonnegSectionCone`,
  `Submodule.salient_nonnegSectionCone`, `Submodule.isClosed_sumSqSectionCone`,
  `Submodule.salient_sumSqSectionCone`, `Submodule.dual_nonnegSectionCone_eq_closure_pointEvalCone`,
  `Submodule.sumSqSectionCone_eq_nonnegSectionCone_iff_dual`, `Submodule.isOpen_noMultiplierSet`,
  `Submodule.exists_linearMap_vanishing_mul_pos_on_sumSqSectionCone`,
  `Submodule.prod_succ_mem_sumSqSectionCone`, `Submodule.prod_mem_sumSqSectionCone`.
-/

@[expose] public section

namespace Submodule

section UnindexedDefinitions

variable {Λ A P : Type*} [CommRing A] [Algebra ℝ A]

/-- Transport of sections `L D ≃ₗ[ℝ] L E` along an equality `D = E` in `Λ`. -/
def castSection (L : Λ → Submodule ℝ A) {D E : Λ} (hDE : D = E) :
    L D ≃ₗ[ℝ] L E where
  toFun s := ⟨(s : A), hDE ▸ s.property⟩
  invFun s := ⟨(s : A), hDE.symm ▸ s.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Definitional unfolding of `Submodule.castSection`. -/
theorem castSection_def (L : Λ → Submodule ℝ A) {D E : Λ} (hDE : D = E) (s : L D) :
    castSection L hDE s = ⟨(s : A), hDE ▸ s.property⟩ := rfl

/-- Coercing a transported section `Submodule.castSection L hDE s` to `A` returns `(s : A)`. -/
@[simp, grind =]
theorem coe_castSection (L : Λ → Submodule ℝ A) {D E : Λ} (hDE : D = E) (s : L D) :
    ((castSection L hDE s : L E) : A) = (s : A) := rfl

/-- Evaluating a transported section `Submodule.castSection L hDE s` agrees with evaluating `s`. -/
@[simp]
theorem eval_castSection (L : Λ → Submodule ℝ A) (ev : P → ∀ D : Λ, L D →ₗ[ℝ] ℝ)
    {D E : Λ} (hDE : D = E) (p : P) (s : L D) :
    ev p E (castSection L hDE s) = ev p D s := by
  subst hDE
  rfl

/-- We say that `L D` is *totally real* relative to `ev` if `ev p D s = 0` for all `p : P` implies
`s = 0`. -/
def IsTotallyRealSection (L : Λ → Submodule ℝ A) (ev : P → ∀ D : Λ, L D →ₗ[ℝ] ℝ)
    (D : Λ) : Prop := ∀ s : L D, (∀ p : P, ev p D s = 0) → s = 0

/-- Definitional unfolding of `Submodule.IsTotallyRealSection`. -/
theorem isTotallyRealSection_def (L : Λ → Submodule ℝ A) (ev : P → ∀ D : Λ, L D →ₗ[ℝ] ℝ)
    (D : Λ) :
    IsTotallyRealSection L ev D = (∀ s : L D, (∀ p : P, ev p D s = 0) → s = 0) := rfl

/-- Characterization of `Submodule.IsTotallyRealSection`. -/
@[grind =]
theorem isTotallyRealSection_iff (L : Λ → Submodule ℝ A) (ev : P → ∀ D : Λ, L D →ₗ[ℝ] ℝ)
    (D : Λ) :
    IsTotallyRealSection L ev D ↔ ∀ s : L D, (∀ p : P, ev p D s = 0) → s = 0 := Iff.rfl

end UnindexedDefinitions

section Definitions

variable {Λ A P : Type*} [AddCommMonoid Λ] [CommRing A] [Algebra ℝ A]

/-- A family `ev : P → ∀ D : Λ, L D →ₗ[ℝ] ℝ` of `ℝ`-linear functionals on a multiplicative
submodule filtration `L : Λ → Submodule ℝ A` (`[SetLike.GradedMonoid L]`) is a *multiplicative
evaluation family* if it sends the unit section `1 ∈ L 0` to `1` and preserves graded products
across `D, E : Λ`. -/
class IsMulEvalFamily (L : Λ → Submodule ℝ A) [SetLike.GradedMonoid L]
    (ev : P → ∀ D : Λ, L D →ₗ[ℝ] ℝ) : Prop where
  /-- Evaluation of the unit section `1 ∈ L 0` at every point `p : P` equals `1`. -/
  eval_one : ∀ p : P, ev p 0 ⟨1, SetLike.one_mem_graded L⟩ = 1
  /-- Evaluation commutes with graded multiplication across `D, E : Λ`. -/
  eval_mul : ∀ (p : P) {D E : Λ} (f : L D) (g : L E),
    ev p (D + E) ⟨(f : A) * (g : A), SetLike.mul_mem_graded f.property g.property⟩ =
      ev p D f * ev p E g

/-- Characterization of `Submodule.IsMulEvalFamily` by unit and product preservation. -/
@[grind =]
theorem isMulEvalFamily_iff (L : Λ → Submodule ℝ A) [SetLike.GradedMonoid L]
    (ev : P → ∀ D : Λ, L D →ₗ[ℝ] ℝ) :
    IsMulEvalFamily L ev ↔
      (∀ p : P, ev p 0 ⟨1, SetLike.one_mem_graded L⟩ = 1) ∧
        ∀ (p : P) {D E : Λ} (f : L D) (g : L E),
          ev p (D + E) ⟨(f : A) * (g : A), SetLike.mul_mem_graded f.property g.property⟩ =
              ev p D f * ev p E g :=
  ⟨fun h ↦ ⟨h.eval_one, h.eval_mul⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, h2⟩⟩

/-- Bilinear graded multiplication `L D →ₗ[ℝ] L E →ₗ[ℝ] L (D + E)` on `L`. -/
def sectionMul (L : Λ → Submodule ℝ A) [SetLike.GradedMonoid L] (D E : Λ) :
    L D →ₗ[ℝ] L E →ₗ[ℝ] L (D + E) where
  toFun f :=
    { toFun := fun g ↦ ⟨(f : A) * (g : A), SetLike.mul_mem_graded f.property g.property⟩
      map_add' := fun g₁ g₂ ↦ Subtype.ext (mul_add (f : A) (g₁ : A) (g₂ : A))
      map_smul' := fun r g ↦ Subtype.ext (mul_smul_comm r (f : A) (g : A)) }
  map_add' f₁ f₂ := LinearMap.ext fun g ↦ Subtype.ext (add_mul (f₁ : A) (f₂ : A) (g : A))
  map_smul' r f := LinearMap.ext fun g ↦ Subtype.ext (smul_mul_assoc r (f : A) (g : A))

/-- Definitional unfolding of `Submodule.sectionMul`. -/
theorem sectionMul_def (L : Λ → Submodule ℝ A) [SetLike.GradedMonoid L] (D E : Λ)
    (f : L D) (g : L E) :
    sectionMul L D E f g = ⟨(f : A) * (g : A), SetLike.mul_mem_graded f.property g.property⟩ := rfl

/-- Coercing `Submodule.sectionMul L D E f g` to `A` returns `(f : A) * (g : A)`. -/
@[simp, grind =]
theorem coe_sectionMul (L : Λ → Submodule ℝ A) [SetLike.GradedMonoid L] (D E : Λ)
    (f : L D) (g : L E) :
    ((sectionMul L D E f g : L (D + E)) : A) = (f : A) * (g : A) := rfl

/-- Evaluating a graded product `Submodule.sectionMul L D E f g` under a multiplicative evaluation
family factors as `ev p D f * ev p E g`. -/
@[simp]
theorem eval_sectionMul (L : Λ → Submodule ℝ A) [SetLike.GradedMonoid L]
    (ev : P → ∀ D : Λ, L D →ₗ[ℝ] ℝ) [IsMulEvalFamily L ev]
    (p : P) (D E : Λ) (f : L D) (g : L E) :
    ev p (D + E) (sectionMul L D E f g) = ev p D f * ev p E g :=
  IsMulEvalFamily.eval_mul p f g

/-- Symmetric bilinear multiplication `L D →ₗ[ℝ] L D →ₗ[ℝ] L (2 • D)` via `D + D = 2 • D`. -/
def sectionPairMul (L : Λ → Submodule ℝ A) [SetLike.GradedMonoid L] (D : Λ) :
    L D →ₗ[ℝ] L D →ₗ[ℝ] L (2 • D) :=
  LinearMap.compr₂ (sectionMul L D D) (castSection L (two_nsmul D).symm).toLinearMap

/-- Definitional unfolding of `Submodule.sectionPairMul`. -/
theorem sectionPairMul_def (L : Λ → Submodule ℝ A) [SetLike.GradedMonoid L] (D : Λ) :
    sectionPairMul L D =
      LinearMap.compr₂ (sectionMul L D D) (castSection L (two_nsmul D).symm).toLinearMap := rfl

/-- Coercing `Submodule.sectionPairMul L D f g` to `A` returns `(f : A) * (g : A)`. -/
@[simp, grind =]
theorem coe_sectionPairMul (L : Λ → Submodule ℝ A) [SetLike.GradedMonoid L] (D : Λ)
    (f g : L D) :
    ((sectionPairMul L D f g : L (2 • D)) : A) = (f : A) * (g : A) := rfl

/-- Evaluating `Submodule.sectionPairMul L D f g` under a multiplicative evaluation family factors
as `ev p D f * ev p D g`. -/
@[simp]
theorem eval_sectionPairMul (L : Λ → Submodule ℝ A) [SetLike.GradedMonoid L]
    (ev : P → ∀ D : Λ, L D →ₗ[ℝ] ℝ) [IsMulEvalFamily L ev] (p : P) (D : Λ) (f g : L D) :
    ev p (2 • D) (sectionPairMul L D f g) = ev p D f * ev p D g := by
  simp [sectionPairMul]

/-- The squaring map `s ↦ s^2` from `L D` to `L (2 • D)`. -/
def sectionSq (L : Λ → Submodule ℝ A) [SetLike.GradedMonoid L] (D : Λ) (s : L D) :
    L (2 • D) :=
  ⟨(s : A) ^ 2, two_nsmul D ▸ sq (s : A) ▸ SetLike.mul_mem_graded s.property s.property⟩

/-- Definitional unfolding of `Submodule.sectionSq`. -/
theorem sectionSq_def (L : Λ → Submodule ℝ A) [SetLike.GradedMonoid L] (D : Λ) (s : L D) :
    sectionSq L D s =
      ⟨(s : A) ^ 2, two_nsmul D ▸ sq (s : A) ▸ SetLike.mul_mem_graded s.property s.property⟩ := rfl

/-- Coercing `Submodule.sectionSq L D s` to `A` returns `(s : A) ^ 2`. -/
@[simp, grind =]
theorem coe_sectionSq (L : Λ → Submodule ℝ A) [SetLike.GradedMonoid L] (D : Λ) (s : L D) :
    ((sectionSq L D s : L (2 • D)) : A) = (s : A) ^ 2 := rfl

/-- `Submodule.sectionSq L D s` equals the diagonal value `sectionPairMul L D s s`. -/
theorem sectionSq_eq_sectionPairMul (L : Λ → Submodule ℝ A) [SetLike.GradedMonoid L] (D : Λ)
    (s : L D) :
    sectionSq L D s = sectionPairMul L D s s :=
  Subtype.ext (sq (s : A))

/-- Evaluating `Submodule.sectionSq L D s` under a multiplicative evaluation family yields
`(ev p D s) ^ 2`. -/
@[simp]
theorem eval_sectionSq (L : Λ → Submodule ℝ A) [SetLike.GradedMonoid L]
    (ev : P → ∀ D : Λ, L D →ₗ[ℝ] ℝ) [IsMulEvalFamily L ev] (p : P) (D : Λ) (s : L D) :
    ev p (2 • D) (sectionSq L D s) = ev p D s ^ 2 := by
  rw [sectionSq_eq_sectionPairMul, eval_sectionPairMul, sq]

/-- `Submodule.sectionSq L D` is positively homogeneous of degree `2`. -/
@[simp]
theorem sectionSq_smul (L : Λ → Submodule ℝ A) [SetLike.GradedMonoid L] (D : Λ)
    (t : ℝ) (s : L D) :
    sectionSq L D (t • s) = (t ^ 2) • sectionSq L D s :=
  Subtype.ext (by
    simp [Algebra.smul_def]
    ring)

/-- Bilinear multiplication `L (2 • D) →ₗ[ℝ] L (2 • E) →ₗ[ℝ] L (2 • (D + E))` on even degrees. -/
def evenSectionMul (L : Λ → Submodule ℝ A) [SetLike.GradedMonoid L] (D E : Λ) :
    L (2 • D) →ₗ[ℝ] L (2 • E) →ₗ[ℝ] L (2 • (D + E)) :=
  LinearMap.compr₂ (sectionMul L (2 • D) (2 • E))
    (castSection L (nsmul_add D E 2).symm).toLinearMap

/-- Definitional unfolding of `Submodule.evenSectionMul`. -/
theorem evenSectionMul_def (L : Λ → Submodule ℝ A) [SetLike.GradedMonoid L] (D E : Λ) :
    evenSectionMul L D E =
      LinearMap.compr₂ (sectionMul L (2 • D) (2 • E))
        (castSection L (nsmul_add D E 2).symm).toLinearMap := rfl

/-- Coercing `Submodule.evenSectionMul L D E f g` to `A` returns `(f : A) * (g : A)`. -/
@[simp, grind =]
theorem coe_evenSectionMul (L : Λ → Submodule ℝ A) [SetLike.GradedMonoid L] (D E : Λ)
    (f : L (2 • D)) (g : L (2 • E)) :
    ((evenSectionMul L D E f g : L (2 • (D + E))) : A) = (f : A) * (g : A) := rfl

/-- Evaluating `Submodule.evenSectionMul L D E f g` under a multiplicative evaluation family
factors as `ev p (2 • D) f * ev p (2 • E) g`. -/
@[simp]
theorem eval_evenSectionMul (L : Λ → Submodule ℝ A) [SetLike.GradedMonoid L]
    (ev : P → ∀ D : Λ, L D →ₗ[ℝ] ℝ) [IsMulEvalFamily L ev]
    (p : P) (D E : Λ) (f : L (2 • D)) (g : L (2 • E)) :
    ev p (2 • (D + E)) (evenSectionMul L D E f g) = ev p (2 • D) f * ev p (2 • E) g := by
  simp [evenSectionMul]

/-- The *nonnegativity cone* `P_{2D}(L, ev) := {f ∈ L (2 • D) | ∀ p ∈ P, ev p (2 • D) f ≥ 0}` as
a `PointedCone` over `ℝ`. -/
def nonnegSectionCone (L : Λ → Submodule ℝ A) (ev : P → ∀ D : Λ, L D →ₗ[ℝ] ℝ) (D : Λ) :
    PointedCone ℝ (L (2 • D)) where
  carrier := {f : L (2 • D) | ∀ p : P, 0 ≤ ev p (2 • D) f}
  zero_mem' := by simp
  add_mem' hf hg p := map_add (ev p (2 • D)) _ _ ▸ add_nonneg (hf p) (hg p)
  smul_mem' c _ hf p :=
      LinearMap.map_smul_of_tower (ev p (2 • D)) c _ ▸ mul_nonneg c.val_nonneg (hf p)

/-- Definitional unfolding of `Submodule.nonnegSectionCone`. -/
theorem nonnegSectionCone_def (L : Λ → Submodule ℝ A) (ev : P → ∀ D : Λ, L D →ₗ[ℝ] ℝ)
    (D : Λ) :
    (nonnegSectionCone L ev D : Set (L (2 • D))) =
      {f : L (2 • D) | ∀ p : P, 0 ≤ ev p (2 • D) f} := rfl

/-- Membership characterization for `Submodule.nonnegSectionCone`. -/
@[grind =]
theorem mem_nonnegSectionCone_iff (L : Λ → Submodule ℝ A) (ev : P → ∀ D : Λ, L D →ₗ[ℝ] ℝ)
    (D : Λ) (f : L (2 • D)) :
    f ∈ nonnegSectionCone L ev D ↔ ∀ p : P, 0 ≤ ev p (2 • D) f := Iff.rfl

/-- The *`k`-term sum-of-squares set* `Σ_{2D, k}(L) ⊆ L (2 • D)` consisting of sections
`f ∈ L (2 • D)` expressible as `∑ i : Fin k, (h i)^2` in `A` for `h : Fin k → L D`. -/
def sumSqTermSet (L : Λ → Submodule ℝ A) (D : Λ) (k : ℕ) : Set (L (2 • D)) :=
  {f : L (2 • D) | ∃ h : Fin k → L D, ∑ i, (h i : A) ^ 2 = (f : A)}

/-- Definitional unfolding of `Submodule.sumSqTermSet`. -/
theorem sumSqTermSet_def (L : Λ → Submodule ℝ A) (D : Λ) (k : ℕ) :
    sumSqTermSet L D k = {f : L (2 • D) | ∃ h : Fin k → L D, ∑ i, (h i : A) ^ 2 = (f : A)} := rfl

/-- Membership characterization for `Submodule.sumSqTermSet`. -/
@[grind =]
theorem mem_sumSqTermSet_iff (L : Λ → Submodule ℝ A) (D : Λ) (k : ℕ) (f : L (2 • D)) :
    f ∈ sumSqTermSet L D k ↔ ∃ h : Fin k → L D, ∑ i, (h i : A) ^ 2 = (f : A) := Iff.rfl

/-- Identification of `Submodule.sumSqTermSet L D k` with
`PointedCone.quadSumSet (sectionSq L D) k`. -/
theorem sumSqTermSet_eq_quadSumSet_sectionSq (L : Λ → Submodule ℝ A) [SetLike.GradedMonoid L]
    (D : Λ) (k : ℕ) :
    sumSqTermSet L D k = PointedCone.quadSumSet (sectionSq L D) k :=
  Set.ext fun _ ↦ by
    rw [mem_sumSqTermSet_iff, PointedCone.mem_quadSumSet_iff]
    simp [Subtype.ext_iff]

/-- The *sum-of-squares pointed cone* `Σ_{2D}(L) = ⋃ k : ℕ, Σ_{2D, k}(L)` in `L (2 • D)`. -/
noncomputable def sumSqSectionCone (L : Λ → Submodule ℝ A) (D : Λ) :
    PointedCone ℝ (L (2 • D)) where
  carrier := {f : L (2 • D) | ∃ k : ℕ, f ∈ sumSqTermSet L D k}
  zero_mem' := ⟨0, Fin.elim0, by simp⟩
  add_mem' {f g} := by
    rintro ⟨kf, hf, hsumf⟩ ⟨kg, hg, hsumg⟩
    refine ⟨kf + kg, Fin.append hf hg, ?_⟩
    rw [Fin.sum_univ_add]
    simp [Fin.append_left, Fin.append_right, hsumf, hsumg]
  smul_mem' c {f} := by
    rintro ⟨k, h, hsum⟩
    refine ⟨k, fun i ↦ Real.sqrt (c : ℝ) • h i, ?_⟩
    have hterm : ∀ i : Fin k, ((Real.sqrt (c : ℝ) • h i : L D) : A) ^ 2 = (c : ℝ) • (h i : A) ^ 2 :=
      fun i ↦ by rw [Submodule.coe_smul_of_tower, Algebra.smul_def, mul_pow, ← map_pow,
        Real.sq_sqrt c.val_nonneg, ← Algebra.smul_def]
    simp_rw [hterm, ← Finset.smul_sum, hsum]
    rfl

/-- Definitional unfolding of `Submodule.sumSqSectionCone`. -/
theorem sumSqSectionCone_def (L : Λ → Submodule ℝ A) (D : Λ) :
    (sumSqSectionCone L D : Set (L (2 • D))) =
      {f : L (2 • D) | ∃ k : ℕ, f ∈ sumSqTermSet L D k} := rfl

/-- Membership characterization for `Submodule.sumSqSectionCone`. -/
@[grind =]
theorem mem_sumSqSectionCone_iff (L : Λ → Submodule ℝ A) (D : Λ) (f : L (2 • D)) :
    f ∈ sumSqSectionCone L D ↔ ∃ (k : ℕ) (h : Fin k → L D), ∑ i, (h i : A) ^ 2 = (f : A) := Iff.rfl

/-- Equivalence of `sumSqSectionCone L D` with the countable union `⋃ k : ℕ, sumSqTermSet L D k`. -/
theorem coe_sumSqSectionCone_eq_iUnion_sumSqTermSet (L : Λ → Submodule ℝ A) (D : Λ) :
    (sumSqSectionCone L D : Set (L (2 • D))) = ⋃ k : ℕ, sumSqTermSet L D k :=
  Set.ext fun _ ↦ by
    rw [SetLike.mem_coe, mem_sumSqSectionCone_iff, Set.mem_iUnion]
    simp_rw [mem_sumSqTermSet_iff]

/-- Every section square `Submodule.sectionSq L D s` belongs to `sumSqSectionCone L D`. -/
theorem sectionSq_mem_sumSqSectionCone (L : Λ → Submodule ℝ A) [SetLike.GradedMonoid L]
    (D : Λ) (s : L D) :
    sectionSq L D s ∈ sumSqSectionCone L D :=
  ⟨1, fun _ ↦ s, by simp⟩

/-- `Submodule.sumSqSectionCone L D` equals the pointed conic hull of the image of
`Submodule.sectionSq L D`. -/
theorem sumSqSectionCone_eq_hull_range_sectionSq (L : Λ → Submodule ℝ A) [SetLike.GradedMonoid L]
    (D : Λ) :
    sumSqSectionCone L D = PointedCone.hull ℝ (Set.range (sectionSq L D)) := by
  apply le_antisymm
  · rintro f ⟨k, h, hsum⟩
    have hf_eq : ∑ i, sectionSq L D (h i) = f := Subtype.ext (by simpa using hsum)
    rw [← hf_eq]
    exact Submodule.sum_mem _ fun i _ ↦ PointedCone.subset_hull ⟨h i, rfl⟩
  · refine Submodule.span_le.mpr ?_
    rintro _ ⟨s, rfl⟩
    exact sectionSq_mem_sumSqSectionCone L D s

/-- The *point-evaluation cone* `C_{2D}(L, ev) := PointedCone.hull ℝ {ev p (2 • D) : p ∈ P}` in
`Module.Dual ℝ (L (2 • D))`. -/
def pointEvalCone (L : Λ → Submodule ℝ A) (ev : P → ∀ D : Λ, L D →ₗ[ℝ] ℝ) (D : Λ) :
    PointedCone ℝ (Module.Dual ℝ (L (2 • D))) :=
  PointedCone.hull ℝ (Set.range fun p : P ↦ ev p (2 • D))

/-- Definitional unfolding of `Submodule.pointEvalCone`. -/
theorem pointEvalCone_def (L : Λ → Submodule ℝ A) (ev : P → ∀ D : Λ, L D →ₗ[ℝ] ℝ)
    (D : Λ) :
    pointEvalCone L ev D = PointedCone.hull ℝ (Set.range fun p : P ↦ ev p (2 • D)) := rfl

/-- Every point-evaluation functional `ev p (2 • D)` lies in `Submodule.pointEvalCone L ev D`. -/
@[simp]
theorem eval_mem_pointEvalCone (L : Λ → Submodule ℝ A) (ev : P → ∀ D : Λ, L D →ₗ[ℝ] ℝ)
    (D : Λ) (p : P) :
    ev p (2 • D) ∈ pointEvalCone L ev D :=
  PointedCone.subset_hull ⟨p, rfl⟩

/-- The *dual sum-of-squares cone* `Σ_{2D}(L)^∨ := {ℓ ∈ L(2D)^* | ∀ f ∈ Σ_{2D}(L), 0 ≤ ℓ f}` in
`Module.Dual ℝ (L (2 • D))`. -/
noncomputable def dualSumSqSectionCone (L : Λ → Submodule ℝ A) (D : Λ) :
    PointedCone ℝ (Module.Dual ℝ (L (2 • D))) :=
  PointedCone.dual (Module.Dual.eval ℝ (L (2 • D))) (sumSqSectionCone L D : Set (L (2 • D)))

/-- Definitional unfolding of `Submodule.dualSumSqSectionCone`. -/
theorem dualSumSqSectionCone_def (L : Λ → Submodule ℝ A) (D : Λ) :
    dualSumSqSectionCone L D =
      PointedCone.dual (Module.Dual.eval ℝ (L (2 • D)))
        (sumSqSectionCone L D : Set (L (2 • D))) := rfl

/-- Membership characterization for `Submodule.dualSumSqSectionCone`. -/
@[grind =]
theorem mem_dualSumSqSectionCone_iff (L : Λ → Submodule ℝ A) (D : Λ)
    (ℓ : Module.Dual ℝ (L (2 • D))) :
    ℓ ∈ dualSumSqSectionCone L D ↔ ∀ f ∈ sumSqSectionCone L D, 0 ≤ ℓ f := Iff.rfl

/-- We say that `E : Λ` *supports sum-of-squares multipliers* for `D : Λ` if for every
`f ∈ nonnegSectionCone L ev D` there exists `g ∈ L (2 • E) \ {0}` such that
`f * g ∈ sumSqSectionCone L (D + E)`. -/
def SupportsSumSqMultipliers (L : Λ → Submodule ℝ A) [SetLike.GradedMonoid L]
    (ev : P → ∀ D : Λ, L D →ₗ[ℝ] ℝ) (D E : Λ) : Prop :=
  ∀ f ∈ nonnegSectionCone L ev D,
    ∃ g : L (2 • E), g ≠ 0 ∧ evenSectionMul L D E f g ∈ sumSqSectionCone L (D + E)

/-- Definitional unfolding of `Submodule.SupportsSumSqMultipliers`. -/
theorem supportsSumSqMultipliers_def (L : Λ → Submodule ℝ A) [SetLike.GradedMonoid L]
    (ev : P → ∀ D : Λ, L D →ₗ[ℝ] ℝ) (D E : Λ) :
    SupportsSumSqMultipliers L ev D E =
      (∀ f ∈ nonnegSectionCone L ev D,
        ∃ g : L (2 • E), g ≠ 0 ∧ evenSectionMul L D E f g ∈ sumSqSectionCone L (D + E)) := rfl

/-- Characterization of `Submodule.SupportsSumSqMultipliers`. -/
@[grind =]
theorem supportsSumSqMultipliers_iff (L : Λ → Submodule ℝ A) [SetLike.GradedMonoid L]
    (ev : P → ∀ D : Λ, L D →ₗ[ℝ] ℝ) (D E : Λ) :
    SupportsSumSqMultipliers L ev D E ↔
      ∀ f ∈ nonnegSectionCone L ev D,
        ∃ g : L (2 • E), g ≠ 0 ∧ evenSectionMul L D E f g ∈ sumSqSectionCone L (D + E) := Iff.rfl

/-- The *multiplier-free obstruction locus*
`𝒰_{D, E} := {f ∈ L (2 • D) | ∀ g ∈ L (2 • E) \ {0}, f * g ∉ Σ_{2(D + E)}(L)}`. -/
def noMultiplierSet (L : Λ → Submodule ℝ A) [SetLike.GradedMonoid L] (D E : Λ) :
    Set (L (2 • D)) :=
  {f : L (2 • D) | ∀ g : L (2 • E), g ≠ 0 →
    evenSectionMul L D E f g ∉ sumSqSectionCone L (D + E)}

/-- Definitional unfolding of `Submodule.noMultiplierSet`. -/
theorem noMultiplierSet_def (L : Λ → Submodule ℝ A) [SetLike.GradedMonoid L] (D E : Λ) :
    noMultiplierSet L D E =
      {f : L (2 • D) | ∀ g : L (2 • E), g ≠ 0 →
        evenSectionMul L D E f g ∉ sumSqSectionCone L (D + E)} := rfl

/-- Membership characterization for `Submodule.noMultiplierSet`. -/
@[grind =]
theorem mem_noMultiplierSet_iff (L : Λ → Submodule ℝ A) [SetLike.GradedMonoid L] (D E : Λ)
    (f : L (2 • D)) :
    f ∈ noMultiplierSet L D E ↔
      ∀ g : L (2 • E), g ≠ 0 → evenSectionMul L D E f g ∉ sumSqSectionCone L (D + E) := Iff.rfl

end Definitions

section PureSumSqProperties

variable {Λ A : Type*} [AddCommMonoid Λ] [CommRing A] [Algebra ℝ A]

/-- Graded product closure of sum-of-squares cones: `f ∈ Σ_{2D}(L)` and `g ∈ Σ_{2E}(L)` imply
`f * g ∈ Σ_{2(D + E)}(L)`. -/
theorem evenSectionMul_mem_sumSqSectionCone {L : Λ → Submodule ℝ A} [SetLike.GradedMonoid L]
    {D E : Λ} {f : L (2 • D)} {g : L (2 • E)}
    (hf : f ∈ sumSqSectionCone L D) (hg : g ∈ sumSqSectionCone L E) :
    evenSectionMul L D E f g ∈ sumSqSectionCone L (D + E) := by
  rcases hf with ⟨kf, hf, hsumf⟩
  rcases hg with ⟨kg, hg, hsumg⟩
  let e := finProdFinEquiv (m := kf) (n := kg)
  refine ⟨kf * kg, fun k ↦ sectionMul L D E (hf (e.symm k).1) (hg (e.symm k).2), ?_⟩
  have hsum :
      ∑ k : Fin (kf * kg),
          ((sectionMul L D E (hf (e.symm k).1) (hg (e.symm k).2) : L (D + E)) : A) ^ 2 =
        ∑ p : Fin kf × Fin kg, ((hf p.1 : A) * (hg p.2 : A)) ^ 2 :=
    Equiv.sum_comp e.symm fun p : Fin kf × Fin kg ↦
      ((sectionMul L D E (hf p.1) (hg p.2) : L (D + E)) : A) ^ 2
  rw [hsum, Fintype.sum_prod_type]
  calc
    ∑ i : Fin kf, ∑ j : Fin kg, ((hf i : A) * (hg j : A)) ^ 2
        = ∑ i : Fin kf, (hf i : A) ^ 2 * ∑ j : Fin kg, (hg j : A) ^ 2 := by
          simp_rw [mul_pow, ← Finset.mul_sum]
    _ = (∑ i : Fin kf, (hf i : A) ^ 2) * ∑ j : Fin kg, (hg j : A) ^ 2 := by
          rw [← Finset.sum_mul]
    _ = ((evenSectionMul L D E f g : L (2 • (D + E))) : A) := by
          rw [hsumf, hsumg, coe_evenSectionMul]

/-- A linear functional `ℓ ∈ L(2D)^*` lies in `Σ_{2D}(L)^∨` if and only if `0 ≤ ℓ (s^2)` for every
`s ∈ L D`. -/
theorem mem_dualSumSqSectionCone_iff_sectionSq (L : Λ → Submodule ℝ A) [SetLike.GradedMonoid L]
    (D : Λ) (ℓ : Module.Dual ℝ (L (2 • D))) :
    ℓ ∈ dualSumSqSectionCone L D ↔ ∀ s : L D, 0 ≤ ℓ (sectionSq L D s) := by
  rw [mem_dualSumSqSectionCone_iff]
  constructor
  · intro hℓ s
    exact hℓ _ (sectionSq_mem_sumSqSectionCone L D s)
  · rintro hsq f ⟨k, h, hsum⟩
    have hf_eq : ∑ i, sectionSq L D (h i) = f := Subtype.ext (by simpa using hsum)
    rw [← hf_eq, map_sum]
    exact Finset.sum_nonneg fun i _ ↦ hsq (h i)

end PureSumSqProperties

section StructuralProperties

variable {Λ A P : Type*} [AddCommMonoid Λ] [CommRing A] [Algebra ℝ A]
  (L : Λ → Submodule ℝ A) [SetLike.GradedMonoid L]
  (ev : P → ∀ D : Λ, L D →ₗ[ℝ] ℝ) [IsMulEvalFamily L ev]

/-- Every sum-of-squares section in `Σ_{2D}(L)` belongs to the nonnegativity cone
`P_{2D}(L, ev)`. -/
theorem sumSqSectionCone_le_nonnegSectionCone (D : Λ) :
    sumSqSectionCone L D ≤ nonnegSectionCone L ev D := by
  rintro f ⟨k, h, hsum⟩ p
  have hf_eq : ∑ i, sectionSq L D (h i) = f := Subtype.ext (by simpa using hsum)
  rw [← hf_eq, map_sum]
  exact Finset.sum_nonneg fun i _ ↦ by
    rw [eval_sectionSq]
    exact sq_nonneg _

/-- Graded product closure of nonnegativity cones: `f ∈ P_{2D}(L, ev)` and `g ∈ P_{2E}(L, ev)`
imply `f * g ∈ P_{2(D + E)}(L, ev)`. -/
theorem evenSectionMul_mem_nonnegSectionCone {D E : Λ} {f : L (2 • D)} {g : L (2 • E)}
    (hf : f ∈ nonnegSectionCone L ev D) (hg : g ∈ nonnegSectionCone L ev E) :
    evenSectionMul L D E f g ∈ nonnegSectionCone L ev (D + E) := fun p ↦ by
  rw [eval_evenSectionMul]
  exact mul_nonneg (hf p) (hg p)

/-- The point-evaluation cone `C_{2D}(L, ev)` is contained in the dual sum-of-squares cone
`Σ_{2D}(L)^∨`. -/
theorem pointEvalCone_le_dualSumSqSectionCone (D : Λ) :
    pointEvalCone L ev D ≤ dualSumSqSectionCone L D := by
  rw [pointEvalCone_def, Submodule.span_le]
  rintro ℓ ⟨p, rfl⟩ f hf
  exact sumSqSectionCone_le_nonnegSectionCone L ev D hf p

end StructuralProperties

section ClosednessAndBipolarDuality

variable {Λ A P : Type*} [AddCommMonoid Λ] [CommRing A] [Algebra ℝ A]

/-- In the module topology on `L (2 • D)`, the nonnegativity cone `P_{2D}(L, ev)` is closed. -/
theorem isClosed_nonnegSectionCone (L : Λ → Submodule ℝ A)
    (ev : P → ∀ D : Λ, L D →ₗ[ℝ] ℝ) (D : Λ)
    [TopologicalSpace (L (2 • D))] [IsModuleTopology ℝ (L (2 • D))] :
    IsClosed (nonnegSectionCone L ev D : Set (L (2 • D))) := by
  have heq : (nonnegSectionCone L ev D : Set (L (2 • D))) =
      ⋂ p : P, {f : L (2 • D) | 0 ≤ ev p (2 • D) f} :=
    Set.ext fun _ ↦ by rw [SetLike.mem_coe, mem_nonnegSectionCone_iff, Set.mem_iInter]; simp
  exact heq ▸ isClosed_iInter fun p ↦
    isClosed_Ici.preimage (IsModuleTopology.continuous_of_linearMap (ev p (2 • D)))

/-- When `L (2 • D)` is totally real relative to `ev`, the nonnegativity cone `P_{2D}(L, ev)` is
salient. -/
theorem salient_nonnegSectionCone {L : Λ → Submodule ℝ A} {ev : P → ∀ D : Λ, L D →ₗ[ℝ] ℝ}
    {D : Λ} (htr : IsTotallyRealSection L ev (2 • D)) :
    (nonnegSectionCone L ev D : ConvexCone ℝ (L (2 • D))).Salient := by
  intro f hf hne hnf
  apply hne
  refine htr f fun p ↦ ?_
  have h1 : 0 ≤ ev p (2 • D) f := hf p
  have h2 : 0 ≤ -ev p (2 • D) f := by simpa using hnf p
  linarith

/-- When `L (2 • D)` is totally real relative to `ev`, the sum-of-squares cone `Σ_{2D}(L)` is
salient. -/
theorem salient_sumSqSectionCone {L : Λ → Submodule ℝ A} [SetLike.GradedMonoid L]
    {ev : P → ∀ D : Λ, L D →ₗ[ℝ] ℝ} [IsMulEvalFamily L ev] {D : Λ}
    (htr : IsTotallyRealSection L ev (2 • D)) :
    (sumSqSectionCone L D : ConvexCone ℝ (L (2 • D))).Salient :=
  (salient_nonnegSectionCone htr).anti (sumSqSectionCone_le_nonnegSectionCone L ev D)

/-- Continuity of the section-squaring map `sectionSq L D : L D → L (2 • D)` when `L D` is
finite-dimensional and both spaces carry their module topologies. -/
theorem continuous_sectionSq (L : Λ → Submodule ℝ A) [SetLike.GradedMonoid L] (D : Λ)
    [FiniteDimensional ℝ (L D)] [TopologicalSpace (L D)] [IsModuleTopology ℝ (L D)]
    [TopologicalSpace (L (2 • D))] [IsModuleTopology ℝ (L (2 • D))] :
    Continuous (sectionSq L D) := by
  have hbilin : Continuous (fun p : L D × L D ↦ sectionPairMul L D p.1 p.2) :=
    IsModuleTopology.continuous_bilinear_of_finite_left (sectionPairMul L D)
  have heq : sectionSq L D = fun s ↦ sectionPairMul L D s s :=
    funext (sectionSq_eq_sectionPairMul L D)
  rw [heq]
  exact hbilin.comp (continuous_id.prodMk continuous_id)

/-- **Pythagoras term bound**: when `L (2 • D)` is finite-dimensional, the sum-of-squares cone
`Σ_{2D}(L)` coincides with the `(Module.finrank ℝ (L (2 • D)))`-term sum-of-squares set
`sumSqTermSet L D (Module.finrank ℝ (L (2 • D)))`. -/
theorem sumSqSectionCone_eq_sumSqTermSet_finrank (L : Λ → Submodule ℝ A) [SetLike.GradedMonoid L]
    (D : Λ) [FiniteDimensional ℝ (L (2 • D))] :
    (sumSqSectionCone L D : Set (L (2 • D))) =
      sumSqTermSet L D (Module.finrank ℝ (L (2 • D))) := by
  rw [sumSqSectionCone_eq_hull_range_sectionSq,
    PointedCone.hull_range_eq_quadSumSet_finrank (sectionSq_smul L D),
    sumSqTermSet_eq_quadSumSet_sectionSq]

/-- In a finite-dimensional section space `L (2 • D)` whose dual `Module.Dual ℝ (L (2 • D))`
carries its module topology, the dual cone of `nonnegSectionCone L ev D` equals the closure of
`pointEvalCone L ev D`. -/
theorem dual_nonnegSectionCone_eq_closure_pointEvalCone (L : Λ → Submodule ℝ A)
    (ev : P → ∀ D : Λ, L D →ₗ[ℝ] ℝ) (D : Λ) [FiniteDimensional ℝ (L (2 • D))]
    [TopologicalSpace (Module.Dual ℝ (L (2 • D)))]
    [IsModuleTopology ℝ (Module.Dual ℝ (L (2 • D)))] :
    (PointedCone.dual (Module.Dual.eval ℝ (L (2 • D)))
      (nonnegSectionCone L ev D : Set (L (2 • D))) : Set (Module.Dual ℝ (L (2 • D)))) =
      closure (pointEvalCone L ev D : Set (Module.Dual ℝ (L (2 • D)))) := by
  let : TopologicalSpace (L (2 • D)) := moduleTopology ℝ (L (2 • D))
  have : IsModuleTopology ℝ (L (2 • D)) := ⟨rfl⟩
  have hnonneg_eq : (nonnegSectionCone L ev D : Set (L (2 • D))) =
      (PointedCone.dual (Module.Dual.eval ℝ (L (2 • D))).flip
        (pointEvalCone L ev D : Set (Module.Dual ℝ (L (2 • D)))) : Set (L (2 • D))) := by
    rw [pointEvalCone_def, PointedCone.dual_hull]
    ext f
    rw [SetLike.mem_coe, mem_nonnegSectionCone_iff]
    simp
  rw [hnonneg_eq]
  exact PointedCone.dual_dual_flip_eq_closure (pointEvalCone L ev D)

section FiniteDimSumSq

variable {L : Λ → Submodule ℝ A} [SetLike.GradedMonoid L]
  {ev : P → ∀ D : Λ, L D →ₗ[ℝ] ℝ} [IsMulEvalFamily L ev] {D : Λ}
  [TopologicalSpace (L D)] [IsModuleTopology ℝ (L D)] [FiniteDimensional ℝ (L D)]
  [TopologicalSpace (L (2 • D))] [IsModuleTopology ℝ (L (2 • D))]
  [FiniteDimensional ℝ (L (2 • D))]

/-- Under finite-dimensionality of `L D` and `L (2 • D)` with module topologies, square-anisotropy
`∀ s : L D, (s : A) ^ 2 = 0 → s = 0`, and total reality of `L (2 • D)`, every `k`-term
sum-of-squares set `sumSqTermSet L D k` is closed in `L (2 • D)`. -/
theorem isClosed_sumSqTermSet (hs : ∀ s : L D, (s : A) ^ 2 = 0 → s = 0)
    (htr : IsTotallyRealSection L ev (2 • D)) (k : ℕ) :
    IsClosed (sumSqTermSet L D k) := by
  rw [sumSqTermSet_eq_quadSumSet_sectionSq]
  refine PointedCone.isClosed_quadSumSet_of_salient (continuous_sectionSq L D)
    (sectionSq_smul L D) (fun s hs0 ↦ hs s (congrArg Subtype.val hs0)) ?_ k
  rw [← sumSqSectionCone_eq_hull_range_sectionSq]
  exact salient_sumSqSectionCone htr

/-- Under finite-dimensionality of `L D` and `L (2 • D)` with module topologies, square-anisotropy
`∀ s : L D, (s : A) ^ 2 = 0 → s = 0`, and total reality of `L (2 • D)`, the sum-of-squares cone
`Σ_{2D}(L)` is closed in `L (2 • D)`. -/
theorem isClosed_sumSqSectionCone (hs : ∀ s : L D, (s : A) ^ 2 = 0 → s = 0)
    (htr : IsTotallyRealSection L ev (2 • D)) :
    IsClosed (sumSqSectionCone L D : Set (L (2 • D))) := by
  rw [sumSqSectionCone_eq_sumSqTermSet_finrank]
  exact isClosed_sumSqTermSet hs htr (Module.finrank ℝ (L (2 • D)))

/-- **Bipolar sum-of-squares cone duality**: under finite-dimensionality and module topologies on
`L D`, `L (2 • D)`, and `Module.Dual ℝ (L (2 • D))`, square-anisotropy on `L D`, and total reality
of `L (2 • D)`, we have `Σ_{2D}(L) = P_{2D}(L, ev)` if and only if
`Σ_{2D}(L)^∨ = closure (C_{2D}(L, ev))`. -/
theorem sumSqSectionCone_eq_nonnegSectionCone_iff_dual
    [TopologicalSpace (Module.Dual ℝ (L (2 • D)))]
    [IsModuleTopology ℝ (Module.Dual ℝ (L (2 • D)))]
    (hs : ∀ s : L D, (s : A) ^ 2 = 0 → s = 0) (htr : IsTotallyRealSection L ev (2 • D)) :
    sumSqSectionCone L D = nonnegSectionCone L ev D ↔
      (dualSumSqSectionCone L D : Set (Module.Dual ℝ (L (2 • D)))) =
        closure (pointEvalCone L ev D : Set (Module.Dual ℝ (L (2 • D)))) := by
  rw [← dual_nonnegSectionCone_eq_closure_pointEvalCone L ev D, dualSumSqSectionCone_def]
  refine ⟨fun heq ↦ by rw [heq], fun hdual_eq ↦ SetLike.coe_injective ?_⟩
  rw [← PointedCone.dual_flip_dual_eq_of_isClosed (sumSqSectionCone L D)
      (isClosed_sumSqSectionCone hs htr),
    ← PointedCone.dual_flip_dual_eq_of_isClosed (nonnegSectionCone L ev D)
      (isClosed_nonnegSectionCone L ev D),
    hdual_eq]

end FiniteDimSumSq

end ClosednessAndBipolarDuality

section OpenMultiplierObstruction

variable {Λ A P : Type*} [AddCommMonoid Λ] [CommRing A] [Algebra ℝ A]
  {L : Λ → Submodule ℝ A} [SetLike.GradedMonoid L]
  {ev : P → ∀ D : Λ, L D →ₗ[ℝ] ℝ} [IsMulEvalFamily L ev] {D E : Λ}
  [TopologicalSpace (L (D + E))] [IsModuleTopology ℝ (L (D + E))]
  [FiniteDimensional ℝ (L (D + E))]
  [TopologicalSpace (L (2 • (D + E)))] [IsModuleTopology ℝ (L (2 • (D + E)))]
  [FiniteDimensional ℝ (L (2 • (D + E)))]

/-- Under finite-dimensionality and module topologies on `L (2 • D)`, `L (2 • E)`, `L (D + E)`,
and `L (2 • (D + E))`, homogeneous cancellation
`∀ {D₁ D₂} {f : L D₁} {g : L D₂}, (f : A) * (g : A) = 0 → f = 0 ∨ g = 0`, and total reality of
`L (2 • (D + E))`, the multiplier-free locus `noMultiplierSet L D E` is open in `L (2 • D)`. -/
theorem isOpen_noMultiplierSet
    [TopologicalSpace (L (2 • D))] [IsModuleTopology ℝ (L (2 • D))]
    [FiniteDimensional ℝ (L (2 • D))]
    [TopologicalSpace (L (2 • E))] [IsModuleTopology ℝ (L (2 • E))]
    [FiniteDimensional ℝ (L (2 • E))]
    (hmul0 : ∀ {D₁ D₂ : Λ} {f : L D₁} {g : L D₂}, (f : A) * (g : A) = 0 → f = 0 ∨ g = 0)
    (htr : IsTotallyRealSection L ev (2 • (D + E))) :
    IsOpen (noMultiplierSet L D E) := by
  have hs : ∀ s : L (D + E), (s : A) ^ 2 = 0 → s = 0 := fun s hs0 ↦
    (hmul0 (sq (s : A) ▸ hs0)).elim id id
  exact PointedCone.isOpen_forall_ne_zero_notMem_of_isClosed (isClosed_sumSqSectionCone hs htr)
    (IsModuleTopology.continuous_bilinear_of_finite_left (evenSectionMul L D E))

/-- Convenience specialization of `Submodule.isOpen_noMultiplierSet` when `A` has no zero
divisors (`[NoZeroDivisors A]`). -/
theorem isOpen_noMultiplierSet_of_noZeroDivisors [NoZeroDivisors A]
    [TopologicalSpace (L (2 • D))] [IsModuleTopology ℝ (L (2 • D))]
    [FiniteDimensional ℝ (L (2 • D))]
    [TopologicalSpace (L (2 • E))] [IsModuleTopology ℝ (L (2 • E))]
    [FiniteDimensional ℝ (L (2 • E))]
    (htr : IsTotallyRealSection L ev (2 • (D + E))) :
    IsOpen (noMultiplierSet L D E) :=
  isOpen_noMultiplierSet (fun hfg ↦ (mul_eq_zero.mp hfg).imp Subtype.ext Subtype.ext) htr

/-- **Strict Hahn–Banach separation for multiplier-free sections**: under finite-dimensionality and
module topologies on `L (D + E)` and `L (2 • (D + E))`, homogeneous cancellation, and total reality
of `L (2 • (D + E))` (without needing topologies or finite-dimensionality on `L (2 • D)` or
`L (2 • E)`), every `f ∈ noMultiplierSet L D E` admits `ℓ ∈ Module.Dual ℝ (L (2 • (D + E)))`
vanishing on `{h : L (2 • (D + E)) | ∃ g : L (2 • E), (h : A) = (f : A) * (g : A)}` and strictly
positive on every nonzero `q ∈ sumSqSectionCone L (D + E)`. -/
theorem exists_linearMap_vanishing_mul_pos_on_sumSqSectionCone
    (hmul0 : ∀ {D₁ D₂ : Λ} {f : L D₁} {g : L D₂}, (f : A) * (g : A) = 0 → f = 0 ∨ g = 0)
    (htr : IsTotallyRealSection L ev (2 • (D + E)))
    {f : L (2 • D)} (hf : f ∈ noMultiplierSet L D E) :
    ∃ ℓ : Module.Dual ℝ (L (2 • (D + E))),
      (∀ h ∈ {h : L (2 • (D + E)) | ∃ g : L (2 • E), (h : A) = (f : A) * (g : A)}, ℓ h = 0) ∧
        ∀ q ∈ sumSqSectionCone L (D + E), q ≠ 0 → 0 < ℓ q := by
  have hs : ∀ s : L (D + E), (s : A) ^ 2 = 0 → s = 0 := fun s hs0 ↦
    (hmul0 (sq (s : A) ▸ hs0)).elim id id
  let W : Submodule ℝ (L (2 • (D + E))) := LinearMap.range (evenSectionMul L D E f)
  have hdisj : ∀ q ∈ sumSqSectionCone L (D + E), q ∈ W → q = 0 := by
    rintro q hq ⟨g, rfl⟩
    by_cases hg0 : g = 0
    · simp [hg0]
    · exact False.elim (hf g hg0 hq)
  obtain ⟨ℓ, hℓ_van, hℓ_pos⟩ :=
    PointedCone.exists_linearMap_vanishing_subspace_pos_on_salient_cone
      (sumSqSectionCone L (D + E)) W
      (isClosed_sumSqSectionCone hs htr) (salient_sumSqSectionCone htr) hdisj
  exact ⟨ℓ, fun h ⟨g, hfg⟩ ↦ hℓ_van h ⟨g, Subtype.ext hfg.symm⟩, hℓ_pos⟩

/-- Convenience specialization of `Submodule.exists_linearMap_vanishing_mul_pos_on_sumSqSectionCone`
when `A` has no zero divisors (`[NoZeroDivisors A]`). -/
theorem exists_linearMap_vanishing_mul_pos_on_sumSqSectionCone_of_noZeroDivisors
    [NoZeroDivisors A] (htr : IsTotallyRealSection L ev (2 • (D + E)))
    {f : L (2 • D)} (hf : f ∈ noMultiplierSet L D E) :
    ∃ ℓ : Module.Dual ℝ (L (2 • (D + E))),
      (∀ h ∈ {h : L (2 • (D + E)) | ∃ g : L (2 • E), (h : A) = (f : A) * (g : A)}, ℓ h = 0) ∧
        ∀ q ∈ sumSqSectionCone L (D + E), q ≠ 0 → 0 < ℓ q :=
  exists_linearMap_vanishing_mul_pos_on_sumSqSectionCone
    (fun hfg ↦ (mul_eq_zero.mp hfg).imp Subtype.ext Subtype.ext) htr hf

end OpenMultiplierObstruction

section ParityFreeTransferChains

variable {Λ A : Type*} [AddCommMonoid Λ] [CommRing A] [Algebra ℝ A]

private lemma castSection_mem_sumSqSectionCone (L : Λ → Submodule ℝ A) {D₁ D₂ : Λ}
    (hD : D₁ = D₂) {f : L (2 • D₁)} (hf : f ∈ sumSqSectionCone L D₁) :
    castSection L (congrArg (2 • ·) hD) f ∈ sumSqSectionCone L D₂ := by
  subst hD
  exact hf

variable (L : Λ → Submodule ℝ A) [SetLike.GradedMonoid L]

/-- Graded product membership `∏ i, f_i ∈ L (2 • ∑ i, D_i)` for a family of sections
`f : ∀ i : ι, L (2 • D i)` indexed by a finite type `ι`. -/
theorem prod_even_mem_graded {ι : Type*} [Fintype ι] (D : ι → Λ)
    (f : ∀ i : ι, L (2 • D i)) :
    (∏ i : ι, (f i : A)) ∈ L (2 • ∑ i : ι, D i) := by
  rw [Finset.smul_sum]
  exact SetLike.prod_mem_graded L (fun i ↦ 2 • D i) (fun i ↦ (f i : A)) fun i _ ↦ (f i).property

private lemma prod_mem_sumSqSectionCone_aux :
    ∀ (t : ℕ) (D : Fin (t + 1) → Λ) (f : ∀ i : Fin (t + 1), L (2 • D i)),
      (∀ i : Fin t,
        evenSectionMul L (D i.castSucc) (D i.succ) (f i.castSucc) (f i.succ) ∈
          sumSqSectionCone L (D i.castSucc + D i.succ)) →
      f (Fin.last t) ∈ sumSqSectionCone L (D (Fin.last t)) →
      ⟨∏ i : Fin t, (f i.succ : A),
          prod_even_mem_graded L (fun i : Fin t ↦ D i.succ) (fun i : Fin t ↦ f i.succ)⟩ ∈
        sumSqSectionCone L (∑ i : Fin t, D i.succ) ∧
      ⟨∏ i : Fin (t + 1), (f i : A), prod_even_mem_graded L D f⟩ ∈
        sumSqSectionCone L (∑ i : Fin (t + 1), D i)
  | 0, D, f, _, hlast => by
    refine ⟨⟨1, fun _ ↦ ⟨1, SetLike.one_mem_graded L⟩, by simp⟩, ?_⟩
    have hD : D 0 = ∑ i : Fin 1, D i := by simp
    refine Eq.ndrec (motive := (· ∈ sumSqSectionCone L (∑ i : Fin 1, D i)))
      (castSection_mem_sumSqSectionCone L hD hlast) (Subtype.ext (by simp))
  | 1, D, f, hsos, hlast => by
    refine ⟨?_, ?_⟩
    · have hD : D 1 = ∑ i : Fin 1, D i.succ := by simp
      refine Eq.ndrec (motive := (· ∈ sumSqSectionCone L (∑ i : Fin 1, D i.succ)))
        (castSection_mem_sumSqSectionCone L hD hlast) (Subtype.ext (by simp))
    · have hD : D 0 + D 1 = ∑ i : Fin 2, D i := by simp [Fin.sum_univ_two]
      refine Eq.ndrec (motive := (· ∈ sumSqSectionCone L (∑ i : Fin 2, D i)))
        (castSection_mem_sumSqSectionCone L hD (hsos 0)) (Subtype.ext (by simp [Fin.prod_univ_two]))
  | t + 2, D, f, hsos, hlast => by
    let D2 : Fin (t + 1) → Λ := fun k ↦ D k.succ.succ
    let f2 : ∀ k : Fin (t + 1), L (2 • D2 k) := fun k ↦ f k.succ.succ
    have hsos2 : ∀ i : Fin t,
        evenSectionMul L (D2 i.castSucc) (D2 i.succ) (f2 i.castSucc) (f2 i.succ) ∈
          sumSqSectionCone L (D2 i.castSucc + D2 i.succ) :=
      fun i ↦ hsos i.succ.succ
    have hlast2 : f2 (Fin.last t) ∈ sumSqSectionCone L (D2 (Fin.last t)) := by
      simpa [D2, f2, Fin.last] using hlast
    obtain ⟨hmult2, hfull2⟩ := prod_mem_sumSqSectionCone_aux t D2 f2 hsos2 hlast2
    have h12 : evenSectionMul L (D 1) (D 2) (f 1) (f 2) ∈
        sumSqSectionCone L (D 1 + D 2) := hsos 1
    have h01 : evenSectionMul L (D 0) (D 1) (f 0) (f 1) ∈
        sumSqSectionCone L (D 0 + D 1) := hsos 0
    refine ⟨?_, ?_⟩
    · have hprod1 := evenSectionMul_mem_sumSqSectionCone h12 hmult2
      have hD1 : (D 1 + D 2) + ∑ i : Fin t, D2 i.succ = ∑ i : Fin (t + 2), D i.succ := by
        rw [Fin.sum_univ_succ (fun i : Fin (t + 2) ↦ D i.succ),
          Fin.sum_univ_succ (fun i : Fin (t + 1) ↦ D i.succ.succ), ← add_assoc]
        rfl
      have hmem1 := castSection_mem_sumSqSectionCone L hD1 hprod1
      refine Eq.ndrec (motive := (· ∈ sumSqSectionCone L (∑ i : Fin (t + 2), D i.succ))) hmem1 ?_
      apply Subtype.ext
      change ((f 1 : A) * (f 2 : A)) * (∏ i : Fin t, (f2 i.succ : A)) =
        ∏ i : Fin (t + 2), (f i.succ : A)
      rw [Fin.prod_univ_succ (fun i : Fin (t + 2) ↦ (f i.succ : A)),
        Fin.prod_univ_succ (fun i : Fin (t + 1) ↦ (f i.succ.succ : A)), ← mul_assoc]
      rfl
    · have hprod0 := evenSectionMul_mem_sumSqSectionCone h01 hfull2
      have hD0 : (D 0 + D 1) + ∑ i : Fin (t + 1), D2 i = ∑ i : Fin (t + 3), D i := by
        rw [Fin.sum_univ_succ (fun i : Fin (t + 3) ↦ D i),
          Fin.sum_univ_succ (fun i : Fin (t + 2) ↦ D i.succ), ← add_assoc]
        rfl
      have hmem0 := castSection_mem_sumSqSectionCone L hD0 hprod0
      refine Eq.ndrec (motive := (· ∈ sumSqSectionCone L (∑ i : Fin (t + 3), D i))) hmem0 ?_
      apply Subtype.ext
      change ((f 0 : A) * (f 1 : A)) * (∏ i : Fin (t + 1), (f2 i : A)) =
        ∏ i : Fin (t + 3), (f i : A)
      rw [Fin.prod_univ_succ (fun i : Fin (t + 3) ↦ (f i : A)),
        Fin.prod_univ_succ (fun i : Fin (t + 2) ↦ (f i.succ : A)), ← mul_assoc]
      rfl

/-- **Parity-free composite multiplier certificate**: unconditionally for any `t : ℕ`, divisors
`D : Fin (t + 1) → Λ`, and sections `f : ∀ i : Fin (t + 1), L (2 • D i)` satisfying
`f_{i-1} * f_i ∈ Σ_{2(D_{i-1} + D_i)}(L)` for all `i : Fin t` and `f_t ∈ Σ_{2 D_t}(L)`, the
tail product `∏ i : Fin t, f i.succ` belongs to `Σ_{2 ∑ i : Fin t, D i.succ}(L)`. -/
theorem prod_succ_mem_sumSqSectionCone {t : ℕ} (D : Fin (t + 1) → Λ)
    (f : ∀ i : Fin (t + 1), L (2 • D i))
    (hsos : ∀ i : Fin t,
      evenSectionMul L (D i.castSucc) (D i.succ) (f i.castSucc) (f i.succ) ∈
        sumSqSectionCone L (D i.castSucc + D i.succ))
    (hlast : f (Fin.last t) ∈ sumSqSectionCone L (D (Fin.last t))) :
    ⟨∏ i : Fin t, (f i.succ : A),
        prod_even_mem_graded L (fun i : Fin t ↦ D i.succ) (fun i : Fin t ↦ f i.succ)⟩ ∈
      sumSqSectionCone L (∑ i : Fin t, D i.succ) :=
  (prod_mem_sumSqSectionCone_aux L t D f hsos hlast).1

/-- **Parity-free full transfer product certificate**: unconditionally for any `t : ℕ`, divisors
`D : Fin (t + 1) → Λ`, and sections `f : ∀ i : Fin (t + 1), L (2 • D i)` satisfying
`f_{i-1} * f_i ∈ Σ_{2(D_{i-1} + D_i)}(L)` for all `i : Fin t` and `f_t ∈ Σ_{2 D_t}(L)`, the
full product `∏ i : Fin (t + 1), f i` belongs to `Σ_{2 ∑ i : Fin (t + 1), D i}(L)`. -/
theorem prod_mem_sumSqSectionCone {t : ℕ} (D : Fin (t + 1) → Λ)
    (f : ∀ i : Fin (t + 1), L (2 • D i))
    (hsos : ∀ i : Fin t,
      evenSectionMul L (D i.castSucc) (D i.succ) (f i.castSucc) (f i.succ) ∈
        sumSqSectionCone L (D i.castSucc + D i.succ))
    (hlast : f (Fin.last t) ∈ sumSqSectionCone L (D (Fin.last t))) :
    ⟨∏ i : Fin (t + 1), (f i : A), prod_even_mem_graded L D f⟩ ∈
      sumSqSectionCone L (∑ i : Fin (t + 1), D i) :=
  (prod_mem_sumSqSectionCone_aux L t D f hsos hlast).2

end ParityFreeTransferChains

end Submodule

section PolynomialWitnesses

namespace Polynomial

/-- The degree filtration `d ↦ Polynomial.degreeLE R d` on `R[X]` indexed by `d : ℕ`. -/
noncomputable abbrev degreeLEFiltration (R : Type*) [Semiring R] (d : ℕ) : Submodule R R[X] :=
  degreeLE R d

/-- `Polynomial.degreeLEFiltration R` is a multiplicative graded monoid of submodules. -/
instance instGradedMonoidDegreeLEFiltration {R : Type*} [Semiring R] :
    SetLike.GradedMonoid (degreeLEFiltration R) where
  one_mem := by simp [mem_degreeLE]
  mul_mem d e {f g} hf hg := by
    rw [mem_degreeLE] at hf hg ⊢
    exact (degree_mul_le f g).trans (by simpa [Nat.cast_add] using add_le_add hf hg)

/-- Every `Polynomial.degreeLE ℝ d` is finite-dimensional over `ℝ`. -/
instance instFiniteDimensionalDegreeLE (d : ℕ) :
    FiniteDimensional ℝ (degreeLE ℝ d) :=
  Module.Finite.equiv
    (((LinearEquiv.ofEq _ _ degreeLT_succ_eq_degreeLE.symm).trans (degreeLTEquiv ℝ (d + 1))).symm)

/-- Point evaluation `ev_{x, d}(p) = p.eval x` on `Polynomial.degreeLEFiltration ℝ`. -/
noncomputable def degreeLEEval (x : ℝ) (d : ℕ) : degreeLEFiltration ℝ d →ₗ[ℝ] ℝ :=
  (aeval x : ℝ[X] →ₐ[ℝ] ℝ).toLinearMap.domRestrict (degreeLEFiltration ℝ d)

/-- Definitional unfolding of `Polynomial.degreeLEEval`. -/
theorem degreeLEEval_def (x : ℝ) (d : ℕ) :
    degreeLEEval x d =
      (aeval x : ℝ[X] →ₐ[ℝ] ℝ).toLinearMap.domRestrict (degreeLEFiltration ℝ d) := rfl

/-- Applying `Polynomial.degreeLEEval x d` to a polynomial `p` evaluates `p` at `x`. -/
@[simp, grind =]
theorem degreeLEEval_apply (x : ℝ) (d : ℕ) (p : degreeLEFiltration ℝ d) :
    degreeLEEval x d p = (p : ℝ[X]).eval x :=
  aeval_def x (p : ℝ[X])

/-- `Polynomial.degreeLEEval` is a multiplicative evaluation family on `degreeLEFiltration ℝ`. -/
instance instIsMulEvalFamilyDegreeLEEval :
    Submodule.IsMulEvalFamily (degreeLEFiltration ℝ) degreeLEEval where
  eval_one x := by simp
  eval_mul x f g := by simp

/-- Every degree space `degreeLEFiltration ℝ d` is totally real relative to `degreeLEEval`. -/
theorem isTotallyRealSection_degreeLEEval (d : ℕ) :
    Submodule.IsTotallyRealSection (degreeLEFiltration ℝ) degreeLEEval d := by
  intro s hs
  refine Subtype.ext (by_contra fun hne ↦ ?_)
  have hfin : {x : ℝ | (s : ℝ[X]).eval x = 0}.Finite :=
    ((s : ℝ[X]).roots.toFinset.finite_toSet).subset fun x hx ↦
      Multiset.mem_toFinset.mpr ((mem_roots hne).mpr hx)
  have huniv : {x : ℝ | (s : ℝ[X]).eval x = 0} = Set.univ :=
    Set.eq_univ_iff_forall.mpr fun x ↦ by simpa using hs x
  exact Set.infinite_univ (huniv ▸ hfin)

/-- Positive witness for `SupportsSumSqMultipliers`: degree `0` supports sum-of-squares
multipliers for degree `0` in `degreeLEFiltration ℝ`. -/
theorem supportsSumSqMultipliers_degreeLEEval_zero_zero :
    Submodule.SupportsSumSqMultipliers (degreeLEFiltration ℝ) degreeLEEval 0 0 := by
  intro f hf
  have hdeg : (f : ℝ[X]).degree ≤ 0 := mem_degreeLE.mp f.property
  have hconst : (f : ℝ[X]) = C ((f : ℝ[X]).coeff 0) := eq_C_of_degree_le_zero hdeg
  have hnn : 0 ≤ (f : ℝ[X]).coeff 0 := by
    have h0 := hf 0
    rwa [degreeLEEval_apply, hconst, eval_C] at h0
  let u1 : degreeLEFiltration ℝ (2 • 0) := ⟨1, by simp [mem_degreeLE]⟩
  have hu1_ne : u1 ≠ 0 := fun h0 ↦ one_ne_zero (congrArg Subtype.val h0)
  have hc_mem : C (Real.sqrt ((f : ℝ[X]).coeff 0)) ∈ degreeLEFiltration ℝ (0 + 0) :=
    mem_degreeLE.mpr (degree_C_le.trans (by simp))
  refine ⟨u1, hu1_ne, 1, fun _ ↦ ⟨C (Real.sqrt ((f : ℝ[X]).coeff 0)), hc_mem⟩, ?_⟩
  rw [Submodule.coe_evenSectionMul]
  simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, u1, mul_one,
    ← map_pow, Real.sq_sqrt hnn]
  exact hconst.symm

/-- The indefinite quadratic polynomial `X^2 - 1 ∈ degreeLEFiltration ℝ (2 • 1)` belongs to
`noMultiplierSet (degreeLEFiltration ℝ) 1 0`. -/
theorem X_sq_sub_one_mem_noMultiplierSet_degreeLE :
    (⟨X ^ 2 - 1, by rw [mem_degreeLE]; compute_degree!⟩ : degreeLEFiltration ℝ (2 • 1)) ∈
      Submodule.noMultiplierSet (degreeLEFiltration ℝ) 1 0 := by
  intro g hg_ne hprod
  have hnn := Submodule.sumSqSectionCone_le_nonnegSectionCone
    (degreeLEFiltration ℝ) degreeLEEval (1 + 0) hprod
  have hg_deg : (g : ℝ[X]).degree ≤ 0 := mem_degreeLE.mp g.property
  have hg_eq : (g : ℝ[X]) = C ((g : ℝ[X]).coeff 0) := eq_C_of_degree_le_zero hg_deg
  have hc_ne : (g : ℝ[X]).coeff 0 ≠ 0 := fun hc0 ↦
    hg_ne (Subtype.ext (by rw [hg_eq, hc0, map_zero, Submodule.coe_zero]))
  have heval : ∀ x : ℝ, 0 ≤ (x ^ 2 - 1) * (g : ℝ[X]).coeff 0 := fun x ↦ by
    have hx := hnn x
    rw [Submodule.eval_evenSectionMul (degreeLEFiltration ℝ) degreeLEEval,
      degreeLEEval_apply, degreeLEEval_apply, hg_eq] at hx
    simpa using hx
  exact hc_ne (by linarith [heval 0, heval 2])

/-- Non-vacuity witness: `noMultiplierSet (degreeLEFiltration ℝ) 1 0` is nonempty. -/
theorem noMultiplierSet_degreeLEEval_one_zero_nonempty :
    (Submodule.noMultiplierSet (degreeLEFiltration ℝ) 1 0).Nonempty :=
  ⟨⟨X ^ 2 - 1, by rw [mem_degreeLE]; compute_degree!⟩,
    X_sq_sub_one_mem_noMultiplierSet_degreeLE⟩

/-- Non-tautology witness: `1 ∉ noMultiplierSet (degreeLEFiltration ℝ) 1 0`. -/
theorem one_notMem_noMultiplierSet_degreeLEEval_one_zero :
    (⟨1, by simp [mem_degreeLE]⟩ : degreeLEFiltration ℝ (2 • 1)) ∉
      Submodule.noMultiplierSet (degreeLEFiltration ℝ) 1 0 := by
  intro hno
  let g : degreeLEFiltration ℝ (2 • 0) := ⟨1, by simp [mem_degreeLE]⟩
  have hg_ne : g ≠ 0 := fun h0 ↦ one_ne_zero (congrArg Subtype.val h0)
  refine hno g hg_ne ⟨1, fun _ ↦ ⟨1, by simp [mem_degreeLE]⟩, ?_⟩
  rw [Submodule.coe_evenSectionMul]
  simp [g]

/-- Negative witness for `SupportsSumSqMultipliers` on `(ℕ, ℝ[X], ℝ)`: with evaluation at `x^2 + 1`,
the polynomial `X - 1 ∈ degreeLEFiltration ℝ (2 • 1)` is nonnegative everywhere on `ℝ` under this
multiplicative evaluation family, yet admits no nonzero degree-`0` sum-of-squares multiplier. -/
theorem not_supportsSumSqMultipliers_degreeLEEval_pos :
    ¬Submodule.SupportsSumSqMultipliers (degreeLEFiltration ℝ)
      (fun x : ℝ ↦ degreeLEEval (x ^ 2 + 1)) 1 0 := by
  intro hsupp
  let f : degreeLEFiltration ℝ (2 • 1) := ⟨X - 1, by rw [mem_degreeLE]; compute_degree!⟩
  have hf_nn : f ∈ Submodule.nonnegSectionCone (degreeLEFiltration ℝ)
      (fun x : ℝ ↦ degreeLEEval (x ^ 2 + 1)) 1 := fun x ↦ by
    change 0 ≤ degreeLEEval (x ^ 2 + 1) (2 • 1) f
    rw [degreeLEEval_apply]
    simp [f, sq_nonneg]
  obtain ⟨g, hg_ne, hprod⟩ := hsupp f hf_nn
  have hnn_R := Submodule.sumSqSectionCone_le_nonnegSectionCone
    (degreeLEFiltration ℝ) degreeLEEval (1 + 0) hprod
  have hg_eq : (g : ℝ[X]) = C ((g : ℝ[X]).coeff 0) :=
    eq_C_of_degree_le_zero (mem_degreeLE.mp g.property)
  have hc_ne : (g : ℝ[X]).coeff 0 ≠ 0 := fun hc0 ↦
    hg_ne (Subtype.ext (by rw [hg_eq, hc0, map_zero, Submodule.coe_zero]))
  have heval : ∀ x : ℝ, 0 ≤ (x - 1) * (g : ℝ[X]).coeff 0 := fun x ↦ by
    have hx := hnn_R x
    rw [Submodule.eval_evenSectionMul (degreeLEFiltration ℝ) degreeLEEval,
      degreeLEEval_apply, degreeLEEval_apply, hg_eq] at hx
    simpa [f] using hx
  exact hc_ne (by linarith [heval 0, heval 2])

/-- Degenerate zero-evaluation family on `degreeLEFiltration ℝ`, serving as a negative witness for
`IsMulEvalFamily` and `IsTotallyRealSection`. -/
noncomputable def zeroDegreeLEEval (_ : ℝ) (d : ℕ) : degreeLEFiltration ℝ d →ₗ[ℝ] ℝ := 0

/-- Definitional unfolding of `Polynomial.zeroDegreeLEEval`. -/
theorem zeroDegreeLEEval_def (x : ℝ) (d : ℕ) :
    zeroDegreeLEEval x d = 0 := rfl

/-- Applying `Polynomial.zeroDegreeLEEval x d` to any polynomial returns `0`. -/
@[simp, grind =]
theorem zeroDegreeLEEval_apply (x : ℝ) (d : ℕ) (p : degreeLEFiltration ℝ d) :
    zeroDegreeLEEval x d p = 0 := rfl

/-- `Polynomial.zeroDegreeLEEval` does not satisfy `Submodule.IsMulEvalFamily`. -/
theorem not_isMulEvalFamily_zeroDegreeLEEval :
    ¬Submodule.IsMulEvalFamily (degreeLEFiltration ℝ) zeroDegreeLEEval := fun h ↦ by
  have h1 := h.eval_one 0
  simp at h1

/-- `Polynomial.zeroDegreeLEEval` is not totally real at any degree `d : ℕ`. -/
theorem not_isTotallyRealSection_zeroDegreeLEEval (d : ℕ) :
    ¬Submodule.IsTotallyRealSection (degreeLEFiltration ℝ) zeroDegreeLEEval d := by
  intro h
  have h0 : (⟨1, by simp [mem_degreeLE]⟩ : degreeLEFiltration ℝ d) = 0 := h _ fun _ ↦ rfl
  exact one_ne_zero (congrArg Subtype.val h0)

end Polynomial

end PolynomialWitnesses
