/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.StarAlgebra.Hulanicki
public import Mathlib.Data.Pi.Interval

import Mathlib.Analysis.Normed.Algebra.GelfandFormula
import Mathlib.Analysis.Normed.Lp.PiLp
import Mathlib.Analysis.Normed.Lp.ProdLp
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Closed Symmetric Derivations, Higher-Order Domains, and Inverse-Closedness

Inverse-closedness and inherited symmetry for domains of closed unbounded `⋆`-derivations on
symmetric unital complex Banach `⋆`-algebras (Gröchenig–Klotz 2010, *Constr. Approx.* 32,
Theorem 3.4, Lemma 3.6, and Proposition 3.7). For `δ : ClosedStarDerivation A`, `δ.GraphDomain`
with `‖a‖ = ‖(a : A)‖ + ‖δ a‖` satisfies `spectralRadius ℂ (a : A) = spectralRadius ℂ a` when `A`
is complete, yielding inverse-closedness, spectral invariance, symmetry, `δ (u⁻¹) = -(u⁻¹ * δ u *
u⁻¹)`, and `‖u⁻¹‖ ≤ ‖(u⁻¹ : A)‖ ^ 2 * ‖u‖` via Hulanicki's lemma, together with `lift` and
higher-order multi-index domains `D.IterDomain α` under standard Lean axioms.

## Main declarations

* `StarAlgebra.ClosedStarDerivation`, `StarAlgebra.ClosedStarDerivation.GraphDomain`,
  `StarAlgebra.ClosedStarDerivation.spectralRadius_coe`,
  `StarAlgebra.ClosedStarDerivation.isUnit_coe_iff`,
  `StarAlgebra.ClosedStarDerivation.instIsSymmetricStarAlgebraGraphDomain`,
  `StarAlgebra.ClosedStarDerivation.inv_mem_domain`, `StarAlgebra.ClosedStarDerivation.lift`
* `StarAlgebra.multiBinom`, `StarAlgebra.CommutingClosedStarDerivations`,
  `StarAlgebra.CommutingClosedStarDerivations.IterDomain`,
  `StarAlgebra.CommutingClosedStarDerivations.leibniz`,
  `StarAlgebra.CommutingClosedStarDerivations.isUnit_coe_iff`,
  `StarAlgebra.CommutingClosedStarDerivations.instIsSymmetricStarAlgebraIterDomain`,
  `StarAlgebra.diagCommutatorDerivation`, `StarAlgebra.diagCommutatorDerivationsTwo`,
  `StarAlgebra.swapComplexProd_zeroDerivation_not_isSymmetric`

## References

* Lukas Köhldorfer, Peter Balazs, *Wiener pairs of Banach algebras of operator-valued matrices*,
  arXiv:2407.16416 (2024) (source licensed under CC BY 4.0).
-/

public section
open Filter Topology
open scoped ENNReal NNReal

namespace StarAlgebra

private theorem spectralRadius_of_gelfandRadius_eq
    {A B : Type*} [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A]
    [NormedRing B] [NormedAlgebra ℂ B] [CompleteSpace B]
    (φ : B →ₐ[ℂ] A) (hφ : ∀ b : B, gelfandRadius (φ b) = gelfandRadius b) (b : B) :
    spectralRadius ℂ (φ b) = spectralRadius ℂ b := by
  rw [spectrum.spectralRadius_eq_gelfandRadius, spectrum.spectralRadius_eq_gelfandRadius, hφ b]
private theorem isUnit_iff_of_spectralRadius_eq
    {A B : Type*} [NormedRing A] [StarRing A] [NormedAlgebra ℂ A] [StarModule ℂ A]
    [CompleteSpace A] [IsSymmetricStarAlgebra A] [Ring B] [StarRing B] [Algebra ℂ B]
    [StarModule ℂ B]
    (φ : B →⋆ₐ[ℂ] A) (hφ : ∀ b : B, spectralRadius ℂ (φ b) = spectralRadius ℂ b) (b : B) :
    IsUnit (φ b) ↔ IsUnit b :=
  ⟨isUnit_of_isUnit_map_of_spectralRadius_le φ (fun h _ ↦ (hφ h).symm.le), IsUnit.map φ⟩
private theorem inv_mem_of_isUnit_iff
    {A B : Type*} [Ring A] [Ring B] (val : B → A) (h1 : val 1 = 1)
    (hmul : ∀ x y, val (x * y) = val x * val y) (P : A → Prop) (hP : ∀ b : B, P (val b))
    {u : Aˣ} (hu : ∃ b : B, val b = (u : A) ∧ IsUnit b) : P ((u⁻¹ : Aˣ) : A) := by
  obtain ⟨b, hbu, ⟨v, rfl⟩⟩ := hu
  have h1' : (u : A) * val (↑v⁻¹ : B) = 1 := by rw [← hbu, ← hmul, v.mul_inv, h1]
  exact (show val (↑v⁻¹ : B) = ((u⁻¹ : Aˣ) : A) by
    rw [← one_mul (val (↑v⁻¹ : B)), ← u.inv_mul, mul_assoc, h1', mul_one]) ▸ hP (↑v⁻¹ : B)
private theorem embContinuousStar {W E : Type*} [MetricSpace W] [Star W] [MetricSpace E]
    (f : W → E) (hf : ∀ x y, dist (f x) (f y) = dist x y) (g : E → E) (hg : Continuous g)
    (hfg : f ∘ star = g ∘ f) : ContinuousStar W where
  continuous_star := by
    rw [(Isometry.of_dist_eq hf).isEmbedding.continuous_iff, hfg]
    exact hg.comp (Isometry.of_dist_eq hf).continuous
private theorem embCompleteSpace {W E : Type*} [MetricSpace W] [MetricSpace E] [CompleteSpace E]
    (f : W → E) (hf : ∀ x y, dist (f x) (f y) = dist x y) {S : Set E} (hS : IsClosed S)
    (hfr : Set.range f = S) : CompleteSpace W :=
  (completeSpace_iff_isComplete_range (Isometry.of_dist_eq hf).isUniformInducing).mpr
    (hfr ▸ hS.isComplete)

/-! ### Closed unbounded `⋆`-derivations and graph domains -/

/-- A closed unbounded `⋆`-derivation on a unital complex normed `⋆`-algebra `A`, defined on
a unital `⋆`-subalgebra `domain : StarSubalgebra ℂ A`, satisfying the Leibniz rule,
`⋆`-equivariance, and closedness of its graph in `A × A`. -/
structure ClosedStarDerivation (A : Type*)
    [NormedRing A] [StarRing A] [NormedAlgebra ℂ A] [StarModule ℂ A] where
  /-- Domain of definition of the derivation. -/
  domain : StarSubalgebra ℂ A
  /-- Underlying `ℂ`-linear derivation map on `domain`. -/
  toFun : domain →ₗ[ℂ] A
  /-- Leibniz rule on `domain`. -/
  leibniz' : ∀ a b : domain, toFun (a * b) = (a : A) * toFun b + toFun a * (b : A)
  /-- Compatibility with the involution `star`. -/
  map_star' : ∀ a : domain, toFun (star a) = star (toFun a)
  /-- Closedness of the graph in `A × A`. -/
  isClosed_graph' : IsClosed (Set.range fun a : domain ↦ ((a : A), toFun a))

namespace ClosedStarDerivation
section Basic
variable {A : Type*} [NormedRing A] [StarRing A] [NormedAlgebra ℂ A] [StarModule ℂ A]
/-- Extensionality for `ClosedStarDerivation`. -/
@[ext] theorem ext {δ₁ δ₂ : ClosedStarDerivation A} (hdom : δ₁.domain = δ₂.domain)
    (hfun : ∀ x (hx₁ : x ∈ δ₁.domain) (hx₂ : x ∈ δ₂.domain),
      δ₁.toFun ⟨x, hx₁⟩ = δ₂.toFun ⟨x, hx₂⟩) : δ₁ = δ₂ := by
  cases δ₁; cases δ₂; subst hdom; congr 1; exact LinearMap.ext fun ⟨x, hx⟩ ↦ hfun x hx hx
/-- Dedicated graph-normed `⋆`-algebra wrapper type for the domain of a `ClosedStarDerivation`. -/
@[ext] structure GraphDomain (δ : ClosedStarDerivation A) where
  /-- Underlying element of the ambient algebra `A`. -/
  val : A
  /-- Membership of `val` in `δ.domain`. -/
  mem_domain' : val ∈ δ.domain

section GraphDomainAlgebra
variable {δ : ClosedStarDerivation A}
/-- Coercion from `δ.GraphDomain` into the ambient algebra `A`. -/
instance instCoeOutGraphDomain : CoeOut δ.GraphDomain A where coe := GraphDomain.val
/-- Injectivity of coercion from `δ.GraphDomain` into `A`. -/
theorem GraphDomain.val_injective : Function.Injective (GraphDomain.val : δ.GraphDomain → A) :=
  fun _ _ h ↦ GraphDomain.ext h
/-- Membership of `(x : A)` in `δ.domain`. -/
theorem GraphDomain.mem_domain (x : δ.GraphDomain) : (x : A) ∈ δ.domain := x.mem_domain'
/-- View an element of `δ.GraphDomain` as an element of `δ.domain`. -/
def GraphDomain.toSubalgebra (x : δ.GraphDomain) : δ.domain := ⟨x.val, x.mem_domain'⟩
@[simp, grind =] theorem GraphDomain.val_toSubalgebra (x : δ.GraphDomain) :
    (x.toSubalgebra : A) = (x : A) := by unfold GraphDomain.toSubalgebra; rfl
/-- Unital ring structure on `δ.GraphDomain`. -/
instance instRingGraphDomain : Ring δ.GraphDomain :=
  let : Zero δ.GraphDomain := ⟨⟨0, zero_mem _⟩⟩; let : One δ.GraphDomain := ⟨⟨1, one_mem _⟩⟩
  let : Add δ.GraphDomain := ⟨fun x y ↦ ⟨x.val + y.val, add_mem x.mem_domain' y.mem_domain'⟩⟩
  let : Neg δ.GraphDomain := ⟨fun x ↦ ⟨-x.val, neg_mem x.mem_domain'⟩⟩
  let : Sub δ.GraphDomain := ⟨fun x y ↦ ⟨x.val - y.val, sub_mem x.mem_domain' y.mem_domain'⟩⟩
  let : Mul δ.GraphDomain := ⟨fun x y ↦ ⟨x.val * y.val, mul_mem x.mem_domain' y.mem_domain'⟩⟩
  let : Pow δ.GraphDomain ℕ := ⟨fun x n ↦ ⟨x.val ^ n, pow_mem x.mem_domain' n⟩⟩
  let : NatCast δ.GraphDomain := ⟨fun n ↦ ⟨n, natCast_mem _ n⟩⟩
  let : IntCast δ.GraphDomain := ⟨fun n ↦ ⟨n, intCast_mem _ n⟩⟩
  let : SMul ℕ δ.GraphDomain := ⟨fun n x ↦ ⟨n • x.val, nsmul_mem x.mem_domain' n⟩⟩
  let : SMul ℤ δ.GraphDomain := ⟨fun n x ↦ ⟨n • x.val, zsmul_mem x.mem_domain' n⟩⟩
  fast_instance% GraphDomain.val_injective.ring GraphDomain.val rfl rfl (fun _ _ ↦ rfl)
    (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
    (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl)
/-- Unital `⋆`-ring structure on `δ.GraphDomain`. -/
instance instStarRingGraphDomain : StarRing δ.GraphDomain :=
  let : Star δ.GraphDomain := ⟨fun x ↦ ⟨star x.val, star_mem x.mem_domain'⟩⟩
  { star_involutive := fun x ↦ GraphDomain.val_injective (star_star (x : A))
    star_mul := fun x y ↦ GraphDomain.val_injective (star_mul (x : A) (y : A))
    star_add := fun x y ↦ GraphDomain.val_injective (star_add (x : A) (y : A)) }
/-- Unital `ℂ`-algebra structure on `δ.GraphDomain`. -/
instance instAlgebraComplexGraphDomain : Algebra ℂ δ.GraphDomain :=
  let : SMul ℂ δ.GraphDomain := ⟨fun c x ↦ ⟨c • x.val, δ.domain.smul_mem x.mem_domain' c⟩⟩
  { algebraMap := { toFun := fun c ↦ ⟨algebraMap ℂ A c, algebraMap_mem δ.domain c⟩,
                    map_one' := GraphDomain.ext (map_one _),
                    map_zero' := GraphDomain.ext (map_zero _),
                    map_mul' := fun _ _ ↦ GraphDomain.ext (map_mul _ _ _),
                    map_add' := fun _ _ ↦ GraphDomain.ext (map_add _ _ _) },
    commutes' := fun c x ↦ GraphDomain.ext (Algebra.commutes c (x : A)),
    smul_def' := fun c x ↦ GraphDomain.ext (Algebra.smul_def c (x : A)) }
/-- Conjugate-linear `StarModule ℂ` structure on `δ.GraphDomain`. -/
instance instStarModuleComplexGraphDomain : StarModule ℂ δ.GraphDomain where
  star_smul c x := GraphDomain.val_injective (star_smul c (x : A))
@[simp, grind =] theorem GraphDomain.val_zero : ((0 : δ.GraphDomain) : A) = 0 := rfl
@[simp, grind =] theorem GraphDomain.val_one : ((1 : δ.GraphDomain) : A) = 1 := rfl
@[simp, grind =] theorem GraphDomain.val_add (x y : δ.GraphDomain) :
    (↑(x + y) : A) = (x : A) + (y : A) := rfl
@[simp, grind =] theorem GraphDomain.val_neg (x : δ.GraphDomain) : (↑(-x) : A) = -(x : A) := rfl
@[simp, grind =] theorem GraphDomain.val_sub (x y : δ.GraphDomain) :
    (↑(x - y) : A) = (x : A) - (y : A) := rfl
@[simp, grind =] theorem GraphDomain.val_mul (x y : δ.GraphDomain) :
    (↑(x * y) : A) = (x : A) * (y : A) := rfl
@[simp, grind =] theorem GraphDomain.val_pow (x : δ.GraphDomain) (n : ℕ) :
    (↑(x ^ n) : A) = (x : A) ^ n := rfl
@[simp, grind =] theorem GraphDomain.val_natCast (n : ℕ) : ((n : δ.GraphDomain) : A) = n := rfl
@[simp, grind =] theorem GraphDomain.val_intCast (n : ℤ) : ((n : δ.GraphDomain) : A) = n := rfl
@[simp, grind =] theorem GraphDomain.val_nsmul (n : ℕ) (x : δ.GraphDomain) :
    (↑(n • x) : A) = n • (x : A) := rfl
@[simp, grind =] theorem GraphDomain.val_zsmul (n : ℤ) (x : δ.GraphDomain) :
    (↑(n • x) : A) = n • (x : A) := rfl
@[simp, grind =] theorem GraphDomain.val_smul (c : ℂ) (x : δ.GraphDomain) :
    (↑(c • x) : A) = c • (x : A) := rfl
@[simp, grind =] theorem GraphDomain.val_star (x : δ.GraphDomain) :
    (↑(star x) : A) = star (x : A) := rfl
@[simp, grind =] theorem GraphDomain.val_algebraMap (c : ℂ) :
    (↑(algebraMap ℂ δ.GraphDomain c) : A) = algebraMap ℂ A c := rfl
/-- Canonical unital `⋆`-algebra inclusion `δ.GraphDomain →⋆ₐ[ℂ] A`. -/
def valStarAlgHom (δ : ClosedStarDerivation A) : δ.GraphDomain →⋆ₐ[ℂ] A where
  toFun := GraphDomain.val; map_one' := rfl; map_mul' _ _ := rfl; map_zero' := rfl
  map_add' _ _ := rfl; commutes' _ := rfl; map_star' _ := rfl
/-- Definitional formula for `ClosedStarDerivation.valStarAlgHom`. -/
theorem valStarAlgHom_def (δ : ClosedStarDerivation A) :
    (δ.valStarAlgHom : δ.GraphDomain → A) = GraphDomain.val := by unfold valStarAlgHom; rfl
/-- Pointwise evaluation of `ClosedStarDerivation.valStarAlgHom`. -/
@[simp, grind =] theorem valStarAlgHom_apply (δ : ClosedStarDerivation A) (x : δ.GraphDomain) :
    δ.valStarAlgHom x = (x : A) := by unfold valStarAlgHom; rfl
end GraphDomainAlgebra
/-- Function coercion evaluating a `ClosedStarDerivation` on `δ.GraphDomain`. -/
instance instCoeFunClosedStarDerivation :
    CoeFun (ClosedStarDerivation A) (fun δ ↦ δ.GraphDomain → A) where
  coe δ x := δ.toFun x.toSubalgebra
/-- Definitional formula for evaluating a `ClosedStarDerivation` on `δ.GraphDomain`. -/
theorem coe_def (δ : ClosedStarDerivation A) :
    (δ : δ.GraphDomain → A) = fun x ↦ δ.toFun x.toSubalgebra := rfl
/-- Pointwise evaluation of `δ` on `x : δ.GraphDomain`. -/
theorem coe_apply (δ : ClosedStarDerivation A) (x : δ.GraphDomain) :
    δ x = δ.toFun x.toSubalgebra := rfl
/-- `δ` as a `ℂ`-linear map `δ.GraphDomain →ₗ[ℂ] A`. -/
def toLinearMap (δ : ClosedStarDerivation A) : δ.GraphDomain →ₗ[ℂ] A where
  toFun := δ; map_add' x y := δ.toFun.map_add x.toSubalgebra y.toSubalgebra
  map_smul' c x := δ.toFun.map_smul c x.toSubalgebra
/-- Definitional formula for `ClosedStarDerivation.toLinearMap`. -/
theorem toLinearMap_def (δ : ClosedStarDerivation A) :
    (δ.toLinearMap : δ.GraphDomain → A) = δ := by unfold toLinearMap; rfl
/-- Pointwise evaluation of `ClosedStarDerivation.toLinearMap`. -/
@[simp, grind =] theorem toLinearMap_apply (δ : ClosedStarDerivation A) (x : δ.GraphDomain) :
    δ.toLinearMap x = δ x := by unfold toLinearMap; rfl
@[simp] theorem map_zero (δ : ClosedStarDerivation A) : δ 0 = 0 := δ.toLinearMap.map_zero
@[simp] theorem map_add (δ : ClosedStarDerivation A) (a b : δ.GraphDomain) :
    δ (a + b) = δ a + δ b := δ.toLinearMap.map_add a b
@[simp] theorem map_neg (δ : ClosedStarDerivation A) (a : δ.GraphDomain) :
    δ (-a) = -δ a := δ.toLinearMap.map_neg a
@[simp] theorem map_sub (δ : ClosedStarDerivation A) (a b : δ.GraphDomain) :
    δ (a - b) = δ a - δ b := δ.toLinearMap.map_sub a b
@[simp] theorem map_smul (δ : ClosedStarDerivation A) (c : ℂ) (a : δ.GraphDomain) :
    δ (c • a) = c • δ a := δ.toLinearMap.map_smul c a
/-- Leibniz rule for `δ : ClosedStarDerivation A`. -/
theorem leibniz (δ : ClosedStarDerivation A) (a b : δ.GraphDomain) :
    δ (a * b) = (a : A) * δ b + δ a * (b : A) := δ.leibniz' a.toSubalgebra b.toSubalgebra
@[simp] theorem map_one (δ : ClosedStarDerivation A) : δ 1 = 0 := by
  have h := δ.leibniz 1 1; rw [GraphDomain.val_one, mul_one, one_mul, mul_one] at h
  exact left_eq_add.mp h
@[simp] theorem map_algebraMap (δ : ClosedStarDerivation A) (c : ℂ) :
    δ (algebraMap ℂ δ.GraphDomain c) = 0 := by
  rw [Algebra.algebraMap_eq_smul_one, δ.map_smul, δ.map_one, smul_zero]
@[simp] theorem map_star (δ : ClosedStarDerivation A) (a : δ.GraphDomain) :
    δ (star a) = star (δ a) := δ.map_star' a.toSubalgebra
/-- Closedness of the graph of `δ` in `A × A` indexed by `δ.GraphDomain`. -/
theorem isClosed_graph (δ : ClosedStarDerivation A) :
    IsClosed (Set.range fun a : δ.GraphDomain ↦ ((a : A), δ a)) := by
  convert δ.isClosed_graph' using 1; ext p
  exact ⟨fun ⟨a, ha⟩ ↦ ⟨a.toSubalgebra, ha⟩, fun ⟨a, ha⟩ ↦ ⟨⟨a.val, a.property⟩, ha⟩⟩

section NormedStructure
variable {δ : ClosedStarDerivation A}
/-- Graph norm `‖x‖ = ‖(x : A)‖ + ‖δ x‖` on `δ.GraphDomain`. -/
noncomputable instance instNormGraphDomain : Norm δ.GraphDomain where norm x := ‖(x : A)‖ + ‖δ x‖
/-- Graph norm on `δ.GraphDomain`: `‖x‖ = ‖(x : A)‖ + ‖δ x‖`. -/
theorem GraphDomain.norm_def (x : δ.GraphDomain) : ‖x‖ = ‖(x : A)‖ + ‖δ x‖ := rfl
/-- Metric space structure on `δ.GraphDomain` induced by its `ℓ¹` graph embedding into `A × A`. -/
noncomputable instance instMetricSpaceGraphDomain : MetricSpace δ.GraphDomain :=
  MetricSpace.induced (fun x : δ.GraphDomain ↦ WithLp.toLp 1 ((x : A), δ x))
    (fun _ _ h ↦ GraphDomain.val_injective (congrArg (fun z : WithLp 1 (A × A) ↦ z.fst) h))
    inferInstance
/-- Normed unital ring structure on `δ.GraphDomain` with submultiplicativity constant `1`. -/
noncomputable instance instNormedRingGraphDomain : NormedRing δ.GraphDomain where
  dist_eq x y := by
    change dist (WithLp.toLp 1 ((x : A), δ x)) (WithLp.toLp 1 ((y : A), δ y)) =
      ‖(-x + y : δ.GraphDomain)‖
    rw [dist_eq_norm_neg_add, show -WithLp.toLp 1 ((x : A), δ x) + WithLp.toLp 1 ((y : A), δ y) =
        WithLp.toLp 1 ((((-x + y : δ.GraphDomain) : A)), δ (-x + y)) from
        WithLp.ofLp_injective (p := 1) (by simp), WithLp.prod_norm_eq_of_L1, GraphDomain.norm_def]
    rfl
  norm_mul_le x y := by
    simp only [GraphDomain.norm_def, GraphDomain.val_mul, δ.leibniz]
    have h1 := norm_mul_le (x : A) (y : A); have h2 := norm_mul_le (x : A) (δ y)
    have h3 := norm_mul_le (δ x) (y : A); have h4 := norm_add_le ((x : A) * δ y) (δ x * (y : A))
    nlinarith [norm_nonneg (δ x), norm_nonneg (δ y)]
/-- Normed `ℂ`-algebra structure on `δ.GraphDomain`. -/
noncomputable instance instNormedAlgebraComplexGraphDomain : NormedAlgebra ℂ δ.GraphDomain where
  norm_smul_le c x := by
    simp only [GraphDomain.norm_def, GraphDomain.val_smul, δ.map_smul, norm_smul, mul_add, le_rfl]
/-- Inclusion `(x : A)` is contractive with respect to the graph norm. -/
theorem norm_val_le (x : δ.GraphDomain) : ‖(x : A)‖ ≤ ‖x‖ := le_add_of_nonneg_right (norm_nonneg _)
/-- Evaluation `δ x` is contractive with respect to the graph norm. -/
theorem norm_apply_le (x : δ.GraphDomain) : ‖δ x‖ ≤ ‖x‖ := le_add_of_nonneg_left (norm_nonneg _)
/-- Continuity of the canonical inclusion `δ.GraphDomain → A`. -/
theorem continuous_val (δ : ClosedStarDerivation A) :
    Continuous (fun x : δ.GraphDomain ↦ (x : A)) :=
  AddMonoidHomClass.continuous_of_bound δ.valStarAlgHom 1 fun x ↦ by
    rw [one_mul, valStarAlgHom_apply]; exact norm_val_le x
/-- Continuity of `δ : δ.GraphDomain → A` in the graph norm. -/
theorem continuous_apply (δ : ClosedStarDerivation A) : Continuous (fun x : δ.GraphDomain ↦ δ x) :=
  AddMonoidHomClass.continuous_of_bound δ.toLinearMap 1 fun x ↦ by
    rw [one_mul, toLinearMap_apply]; exact norm_apply_le x
/-- Continuous star involution on `δ.GraphDomain` when `A` has `ContinuousStar`. -/
instance instContinuousStarGraphDomain [ContinuousStar A] : ContinuousStar δ.GraphDomain :=
  embContinuousStar (fun x : δ.GraphDomain ↦ WithLp.toLp 1 ((x : A), δ x)) (fun _ _ ↦ rfl)
    (fun p ↦ WithLp.toLp 1 (star (WithLp.ofLp p).1, star (WithLp.ofLp p).2))
    ((WithLp.prod_continuous_toLp 1 A A).comp
      (((continuous_star.comp continuous_fst).prodMk (continuous_star.comp continuous_snd)).comp
        (WithLp.prod_continuous_ofLp 1 A A)))
    (funext fun x ↦ congrArg (WithLp.toLp 1) (Prod.ext rfl (δ.map_star x)))
/-- Isometric star involution on `δ.GraphDomain` when `A` has `NormedStarGroup`. -/
instance instNormedStarGroupGraphDomain [NormedStarGroup A] : NormedStarGroup δ.GraphDomain where
  norm_star_le x := by
    simp only [GraphDomain.norm_def, GraphDomain.val_star, δ.map_star, norm_star, le_rfl]
/-- Completeness of `δ.GraphDomain` whenever `A` is complete. -/
instance instCompleteSpaceGraphDomain [CompleteSpace A] : CompleteSpace δ.GraphDomain :=
  embCompleteSpace (fun x : δ.GraphDomain ↦ WithLp.toLp 1 ((x : A), δ x)) (fun _ _ ↦ rfl)
    (δ.isClosed_graph.preimage (WithLp.prod_continuous_ofLp 1 A A))
    (by ext p; simp only [Set.mem_range, Set.mem_preimage]
        exact ⟨fun ⟨a, ha⟩ ↦ ⟨a, ha ▸ rfl⟩, fun ⟨a, ha⟩ ↦ ⟨a, WithLp.ofLp_injective (p := 1) ha⟩⟩)
end NormedStructure

/-! ### `d = 1` spectral permanence, inverse-closedness, and symmetry -/

section SingleDerivationTheorem
/-- Power Leibniz formula for `δ : ClosedStarDerivation A`. -/
theorem apply_pow (δ : ClosedStarDerivation A) (a : δ.GraphDomain) (n : ℕ) :
    δ (a ^ n) = ∑ j ∈ Finset.range n, (a : A) ^ j * δ a * (a : A) ^ (n - 1 - j) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, δ.leibniz, GraphDomain.val_pow, ih, Finset.sum_mul, Finset.sum_range_succ,
      add_comm, Nat.add_sub_cancel, Nat.sub_self, pow_zero, mul_one]
    congr 1; refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjn := Finset.mem_range.mp hj
    rw [mul_assoc, ← pow_succ, show n - 1 - j + 1 = n - j by omega]
private theorem exists_bound_add_one_pow_mul_pow_ratio (m : ℕ) {ρ r : ℝ}
    (hρ_pos : 0 < ρ) (hρr : ρ < r) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ n : ℕ, ((n : ℝ) + 1) ^ m * ρ ^ n ≤ K * r ^ n := by
  have hr_pos : 0 < r := hρ_pos.trans hρr
  obtain ⟨M, hM⟩ := (tendsto_pow_const_mul_const_pow_of_lt_one m
    (div_nonneg hρ_pos.le hr_pos.le) ((div_lt_one hr_pos).mpr hρr)).bddAbove_range
  refine ⟨max M 0 * (r / ρ), by positivity, fun n ↦ ?_⟩
  have hbd := le_trans (hM ⟨n + 1, rfl⟩) (le_max_left M 0)
  have hrn_pos : 0 < r ^ n := pow_pos hr_pos n
  calc ((n : ℝ) + 1) ^ m * ρ ^ n
      = (((n + 1 : ℕ) : ℝ) ^ m * (ρ / r) ^ (n + 1)) * (r / ρ) * r ^ n := by
        push_cast; rw [pow_succ, div_pow]; field_simp [hρ_pos.ne', hr_pos.ne', hrn_pos.ne']
    _ ≤ max M 0 * (r / ρ) * r ^ n := by gcongr
/-- Under completeness of `A`, `δ.GraphDomain` has the same Gelfand spectral radius as `A`. -/
theorem gelfandRadius_coe [CompleteSpace A] (δ : ClosedStarDerivation A) (a : δ.GraphDomain) :
    gelfandRadius (a : A) = gelfandRadius a := by
  refine le_antisymm (gelfandRadius_map_le_of_algHom δ.valStarAlgHom.toAlgHom a)
    (le_of_forall_gt_imp_ge_of_dense fun r hr ↦ ?_)
  obtain ⟨ρ, hρ_gt, hρ_lt⟩ := exists_between hr
  have hρ_pos : 0 < ρ := (gelfandRadius_nonneg (a : A)).trans_lt hρ_gt
  obtain ⟨C, hC_pos, hC⟩ := norm_pow_le_mul_pow_of_gelfandRadius_lt (a : A) hρ_gt
  obtain ⟨K, _, hK⟩ := exists_bound_add_one_pow_mul_pow_ratio 1 hρ_pos hρ_lt
  refine gelfandRadius_le_of_bound (C := C + C ^ 2 * ‖δ a‖ * ρ⁻¹ * K)
    ((gelfandRadius_nonneg (a : A)).trans hr.le) fun n ↦ ?_
  rw [GraphDomain.norm_def, GraphDomain.val_pow, δ.apply_pow]
  have h1 : ‖(a : A) ^ n‖ ≤ C * r ^ n :=
    (hC n).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hρ_pos.le hρ_lt.le n) hC_pos.le)
  have h2 : ‖∑ j ∈ Finset.range n, (a : A) ^ j * δ a * (a : A) ^ (n - 1 - j)‖ ≤
      C ^ 2 * ‖δ a‖ * ρ⁻¹ * K * r ^ n := by
    calc ‖∑ j ∈ Finset.range n, (a : A) ^ j * δ a * (a : A) ^ (n - 1 - j)‖
        ≤ ∑ _j ∈ Finset.range n, C ^ 2 * ‖δ a‖ * ρ ^ (n - 1) := by
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j hj ↦ ?_)
          have hjn := Finset.mem_range.mp hj; have hsum : j + (n - 1 - j) = n - 1 := by omega
          calc ‖(a : A) ^ j * δ a * (a : A) ^ (n - 1 - j)‖
              ≤ (C * ρ ^ j) * ‖δ a‖ * (C * ρ ^ (n - 1 - j)) :=
                ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _)
                  (norm_nonneg _))).trans (by gcongr <;> exact hC _)
            _ = C ^ 2 * ‖δ a‖ * ρ ^ (n - 1) := by
                conv_rhs => rw [← hsum, pow_add]
                dsimp only [coe_apply]; ring
      _ = (C ^ 2 * ‖δ a‖ * ρ⁻¹) * ((n : ℝ) * ρ ^ n) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; rcases n with _ | n
          · simp
          · rw [Nat.add_sub_cancel, pow_succ]; field_simp [hρ_pos.ne']; ring
      _ ≤ (C ^ 2 * ‖δ a‖ * ρ⁻¹) * (((n : ℝ) + 1) ^ 1 * ρ ^ n) := by
          gcongr; linarith [pow_one ((n : ℝ) + 1)]
      _ ≤ C ^ 2 * ‖δ a‖ * ρ⁻¹ * K * r ^ n :=
          (mul_le_mul_of_nonneg_left (hK n) (by positivity)).trans_eq (by ring)
  linarith
/-- Under completeness of `A`, `δ.valStarAlgHom` preserves complex spectral radii. -/
theorem spectralRadius_coe [CompleteSpace A] (δ : ClosedStarDerivation A) (a : δ.GraphDomain) :
    spectralRadius ℂ (a : A) = spectralRadius ℂ a :=
  spectralRadius_of_gelfandRadius_eq δ.valStarAlgHom.toAlgHom δ.gelfandRadius_coe a
/-- Inverse-closedness of `δ.GraphDomain` in `A` when `A` is a symmetric unital complex
Banach `⋆`-algebra. -/
theorem isUnit_coe_iff [CompleteSpace A] [IsSymmetricStarAlgebra A]
    (δ : ClosedStarDerivation A) (a : δ.GraphDomain) : IsUnit (a : A) ↔ IsUnit a :=
  isUnit_iff_of_spectralRadius_eq δ.valStarAlgHom δ.spectralRadius_coe a
/-- Full spectral invariance `spectrum ℂ (a : A) = spectrum ℂ a` for `δ.GraphDomain`. -/
theorem spectrum_coe_eq [CompleteSpace A] [IsSymmetricStarAlgebra A]
    (δ : ClosedStarDerivation A) (a : δ.GraphDomain) : spectrum ℂ (a : A) = spectrum ℂ a :=
  spectrum_map_eq_of_spectralRadius_le δ.valStarAlgHom
    (fun h _ ↦ (δ.spectralRadius_coe h).symm.le) a
/-- Inherited symmetry of `δ.GraphDomain` when `A` is a symmetric unital complex
Banach `⋆`-algebra. -/
instance instIsSymmetricStarAlgebraGraphDomain {δ : ClosedStarDerivation A}
    [CompleteSpace A] [IsSymmetricStarAlgebra A] : IsSymmetricStarAlgebra δ.GraphDomain :=
  isSymmetricStarAlgebra_of_spectralRadius_le δ.valStarAlgHom
    (fun h _ ↦ (δ.spectralRadius_coe h).symm.le)
/-- Explicit domain stability under inversion: if `(u : A) ∈ δ.domain`, then
`(u⁻¹ : A) ∈ δ.domain`. -/
theorem inv_mem_domain [CompleteSpace A] [IsSymmetricStarAlgebra A]
    (δ : ClosedStarDerivation A) {u : Aˣ} (hu : (u : A) ∈ δ.domain) :
    ((u⁻¹ : Aˣ) : A) ∈ δ.domain :=
  inv_mem_of_isUnit_iff (GraphDomain.val : δ.GraphDomain → A) rfl (fun _ _ ↦ rfl)
    (· ∈ δ.domain) GraphDomain.mem_domain
    ⟨⟨(u : A), hu⟩, rfl, (δ.isUnit_coe_iff ⟨(u : A), hu⟩).mp u.isUnit⟩
/-- Quotient rule for a closed `⋆`-derivation: `δ (↑u⁻¹ : δ.GraphDomain) = -(v * δ u * v)`. -/
theorem map_inv (δ : ClosedStarDerivation A) (u : δ.GraphDomainˣ) :
    δ (↑u⁻¹ : δ.GraphDomain) =
      -((((↑u⁻¹ : δ.GraphDomain) : A)) * δ (u : δ.GraphDomain) *
        (((↑u⁻¹ : δ.GraphDomain) : A))) := by
  have h1 : δ ((u : δ.GraphDomain) * (↑u⁻¹ : δ.GraphDomain)) = 0 := by rw [u.mul_inv, δ.map_one]
  rw [δ.leibniz] at h1
  have h2 := congrArg ((((↑u⁻¹ : δ.GraphDomain) : A)) * ·) (eq_neg_of_add_eq_zero_left h1)
  rw [← mul_assoc, ← GraphDomain.val_mul, u.inv_mul, GraphDomain.val_one, one_mul, mul_neg] at h2
  rwa [← mul_assoc] at h2
/-- Explicit inverse graph-norm bound (without `[NormOneClass A]`):
`‖(↑u⁻¹ : δ.GraphDomain)‖ ≤ ‖((↑u⁻¹ : δ.GraphDomain) : A)‖ ^ 2 * ‖(u : δ.GraphDomain)‖`. -/
theorem norm_inv_graph_le (δ : ClosedStarDerivation A) (u : δ.GraphDomainˣ) :
    ‖(↑u⁻¹ : δ.GraphDomain)‖ ≤ ‖(((↑u⁻¹ : δ.GraphDomain) : A))‖ ^ 2 * ‖(u : δ.GraphDomain)‖ := by
  set v : A := (((↑u⁻¹ : δ.GraphDomain) : A))
  have htriple : ∀ w : A, ‖v * w * v‖ ≤ ‖v‖ ^ 2 * ‖w‖ := fun w ↦
    ((norm_mul_le _ _).trans
      (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))).trans_eq (by ring)
  have hv_le : ‖v‖ ≤ ‖v‖ ^ 2 * ‖((u : δ.GraphDomain) : A)‖ := by
    conv_lhs => rw [show v = v * ((u : δ.GraphDomain) : A) * v by
      rw [mul_assoc, ← GraphDomain.val_mul, u.mul_inv, GraphDomain.val_one, mul_one]]
    exact htriple _
  have hdv_le : ‖δ (↑u⁻¹ : δ.GraphDomain)‖ ≤ ‖v‖ ^ 2 * ‖δ (u : δ.GraphDomain)‖ := by
    rw [δ.map_inv u, norm_neg]; exact htriple _
  rw [GraphDomain.norm_def, GraphDomain.norm_def]
  exact (add_le_add hv_le hdv_le).trans_eq (by ring)
end SingleDerivationTheorem

/-! ### Lifting closed `⋆`-derivations to graph domains -/

section Lift
/-- Underlying `⋆`-subalgebra of `δ.GraphDomain` on which `η` acts into `δ.GraphDomain`. -/
def liftDomain (η δ : ClosedStarDerivation A) : StarSubalgebra ℂ δ.GraphDomain where
  carrier := {a : δ.GraphDomain |
    (a : A) ∈ η.domain ∧ ∀ ha : (a : A) ∈ η.domain, η ⟨(a : A), ha⟩ ∈ δ.domain}
  zero_mem' := ⟨zero_mem _, fun ha ↦ (show η ⟨0, ha⟩ = 0 from η.map_zero) ▸ zero_mem _⟩
  add_mem' := fun ⟨ha, hda⟩ ⟨hb, hdb⟩ ↦
    ⟨add_mem ha hb, fun _ ↦ (η.map_add ⟨_, ha⟩ ⟨_, hb⟩) ▸ add_mem (hda ha) (hdb hb)⟩
  one_mem' := ⟨one_mem _, fun ha ↦ (show η ⟨1, ha⟩ = 0 from η.map_one) ▸ zero_mem _⟩
  mul_mem' := fun {a b} ⟨ha, hda⟩ ⟨hb, hdb⟩ ↦ ⟨mul_mem ha hb, fun _ ↦
    (η.leibniz ⟨_, ha⟩ ⟨_, hb⟩) ▸
      add_mem (mul_mem a.mem_domain (hdb hb)) (mul_mem (hda ha) b.mem_domain)⟩
  algebraMap_mem' := fun c ↦ ⟨algebraMap_mem _ c, fun hc ↦
    (show η ⟨algebraMap ℂ A c, hc⟩ = 0 from η.map_algebraMap c) ▸ zero_mem _⟩
  star_mem' := fun ⟨ha, hda⟩ ↦ ⟨star_mem ha, fun _ ↦ (η.map_star ⟨_, ha⟩) ▸ star_mem (hda ha)⟩
/-- Membership characterization for `liftDomain η δ`. -/
@[simp, grind =] theorem mem_liftDomain_iff (η δ : ClosedStarDerivation A) (a : δ.GraphDomain) :
    a ∈ liftDomain η δ ↔
      (a : A) ∈ η.domain ∧ ∀ ha : (a : A) ∈ η.domain, η ⟨(a : A), ha⟩ ∈ δ.domain := by
  unfold liftDomain; rfl
/-- Lift a closed `⋆`-derivation `η` on `A` to a closed `⋆`-derivation `η.lift δ` on the graph
domain `δ.GraphDomain`, with domain `liftDomain η δ`. -/
def lift (η δ : ClosedStarDerivation A) : ClosedStarDerivation δ.GraphDomain where
  domain := liftDomain η δ
  toFun := { toFun := fun a ↦ ⟨η ⟨(a.val : A), ((mem_liftDomain_iff η δ a.val).mp a.property).1⟩,
               ((mem_liftDomain_iff η δ a.val).mp a.property).2 _⟩
             map_add' := fun _ _ ↦ GraphDomain.val_injective (η.map_add ⟨_, _⟩ ⟨_, _⟩)
             map_smul' := fun c _ ↦ GraphDomain.val_injective (η.map_smul c ⟨_, _⟩) }
  leibniz' _ _ := GraphDomain.val_injective (η.leibniz ⟨_, _⟩ ⟨_, _⟩)
  map_star' _ := GraphDomain.val_injective (η.map_star ⟨_, _⟩)
  isClosed_graph' := by
    let proj : δ.GraphDomain × δ.GraphDomain → A × A := fun p ↦ ((p.1 : A), (p.2 : A))
    let mkLift : liftDomain η δ → δ.GraphDomain := fun a ↦
      ⟨η ⟨((a : δ.GraphDomain) : A), ((mem_liftDomain_iff η δ a.val).mp a.property).1⟩,
        ((mem_liftDomain_iff η δ a.val).mp a.property).2 _⟩
    have hpre : (Set.range fun a : liftDomain η δ ↦ ((a : δ.GraphDomain), mkLift a)) =
        proj ⁻¹' (Set.range fun b : η.GraphDomain ↦ ((b : A), η b)) := by
      ext ⟨x, y⟩; simp only [proj, mkLift, Set.mem_range, Set.mem_preimage]
      refine ⟨fun ⟨a, ha⟩ ↦ ⟨⟨_, ((mem_liftDomain_iff η δ a.val).mp a.property).1⟩,
        Prod.ext (congrArg (fun p ↦ (p.1 : A)) ha) (congrArg (fun p ↦ (p.2 : A)) ha)⟩, ?_⟩
      rintro ⟨b, hb⟩; have hxb : (b : A) = (x : A) := congrArg Prod.fst hb
      have hηx : ∀ hx : (x : A) ∈ η.domain, η ⟨(x : A), hx⟩ = (y : A) := fun hx ↦ by
        rw [show (⟨(x : A), hx⟩ : η.GraphDomain) = b from GraphDomain.val_injective hxb.symm]
        exact congrArg Prod.snd hb
      exact ⟨⟨x, (mem_liftDomain_iff η δ x).mpr
        ⟨hxb ▸ b.mem_domain, fun hx ↦ (hηx hx).symm ▸ y.mem_domain⟩⟩,
        Prod.ext rfl (GraphDomain.val_injective (hηx _))⟩
    change IsClosed (Set.range fun a : liftDomain η δ ↦ ((a : δ.GraphDomain), mkLift a))
    exact hpre ▸ η.isClosed_graph.preimage
      ((δ.continuous_val.comp continuous_fst).prodMk (δ.continuous_val.comp continuous_snd))
/-- Membership characterization for `(η.lift δ).domain`. -/
@[simp, grind =] theorem mem_lift_domain_iff (η δ : ClosedStarDerivation A) (a : δ.GraphDomain) :
    a ∈ (η.lift δ).domain ↔
      (a : A) ∈ η.domain ∧ ∀ ha : (a : A) ∈ η.domain, η ⟨(a : A), ha⟩ ∈ δ.domain := by
  unfold lift; exact mem_liftDomain_iff η δ a
/-- Evaluation formula for `(η.lift δ)` on `(η.lift δ).GraphDomain` in the ambient algebra `A`. -/
@[simp, grind =] theorem val_lift_apply (η δ : ClosedStarDerivation A)
    (a : (η.lift δ).GraphDomain) : ((η.lift δ a : δ.GraphDomain) : A) =
      η ⟨((a : δ.GraphDomain) : A), ((mem_lift_domain_iff η δ _).mp a.mem_domain).1⟩ := by
  rw [coe_apply]; unfold lift; rfl
/-- Iterated inverse-closedness across `ClosedStarDerivation.lift`. -/
theorem isUnit_lift_coe_iff [CompleteSpace A] [IsSymmetricStarAlgebra A]
    (η δ : ClosedStarDerivation A) (a : (η.lift δ).GraphDomain) :
    IsUnit (((a : δ.GraphDomain) : A)) ↔ IsUnit a :=
  (δ.isUnit_coe_iff (a : δ.GraphDomain)).trans ((η.lift δ).isUnit_coe_iff a)
end Lift

section InnerDerivation
/-- Bounded inner commutator derivation `x ↦ m * x - x * m` induced by `star m = -m`. -/
def ofSkewAdjointCommutator (m : A) (hm : star m = -m) : ClosedStarDerivation A where
  domain := ⊤
  toFun := { toFun := fun x ↦ m * (x : A) - (x : A) * m
             map_add' := fun _ _ ↦ by simp only [AddMemClass.coe_add, mul_add, add_mul]; abel
             map_smul' := fun c x ↦ by
               change m * (c • (x : A)) - (c • (x : A)) * m = c • (m * (x : A) - (x : A) * m)
               rw [mul_smul_comm, smul_mul_assoc, smul_sub] }
  leibniz' x y := by
    change m * ((x : A) * (y : A)) - ((x : A) * (y : A)) * m =
      (x : A) * (m * (y : A) - (y : A) * m) + (m * (x : A) - (x : A) * m) * (y : A)
    simp only [mul_sub, sub_mul, mul_assoc]; abel
  map_star' x := by
    change m * star (x : A) - star (x : A) * m = star (m * (x : A) - (x : A) * m)
    rw [star_sub, star_mul, star_mul, hm, neg_mul, mul_neg]; abel
  isClosed_graph' := by
    have heq : (Set.range fun x : (⊤ : StarSubalgebra ℂ A) ↦
        ((x : A), m * (x : A) - (x : A) * m)) = {p : A × A | m * p.1 - p.1 * m - p.2 = 0} := by
      ext ⟨x, y⟩; simp only [Set.mem_range, Set.mem_ofPred_eq, sub_eq_zero]
      exact ⟨fun ⟨a, ha⟩ ↦ by rw [← (Prod.mk.inj ha).1, ← (Prod.mk.inj ha).2],
        fun h ↦ ⟨⟨x, trivial⟩, Prod.ext rfl h⟩⟩
    change IsClosed (Set.range fun x : (⊤ : StarSubalgebra ℂ A) ↦
      ((x : A), m * (x : A) - (x : A) * m))
    exact heq ▸ isClosed_singleton.preimage
      ((((continuous_const.mul continuous_id).sub (continuous_id.mul continuous_const)).comp
        continuous_fst).sub continuous_snd)
@[simp, grind =] theorem ofSkewAdjointCommutator_apply (m : A) (hm : star m = -m)
    (x : (ofSkewAdjointCommutator m hm).GraphDomain) :
    ofSkewAdjointCommutator m hm x = m * (x : A) - (x : A) * m := by
  rw [coe_apply]; unfold ofSkewAdjointCommutator; rfl
@[simp] theorem ofSkewAdjointCommutator_domain (m : A) (hm : star m = -m) :
    (ofSkewAdjointCommutator m hm).domain = ⊤ := by unfold ofSkewAdjointCommutator; rfl
end InnerDerivation
end Basic
/-- Trivial zero closed `⋆`-derivation on `A` with domain `⊤`. -/
noncomputable def zeroDerivation (A : Type*) [NormedRing A] [StarRing A] [NormedAlgebra ℂ A]
    [StarModule ℂ A] : ClosedStarDerivation A where
  domain := ⊤; toFun := 0; leibniz' _ _ := (by simp); map_star' _ := (by simp)
  isClosed_graph' := by
    have heq : (Set.range fun x : (⊤ : StarSubalgebra ℂ A) ↦ ((x : A), (0 : A))) =
        Set.univ ×ˢ {(0 : A)} := by
      ext ⟨x, y⟩; simp only [Set.mem_range, Set.mem_prod, Set.mem_univ, Set.mem_singleton_iff,
        true_and]
      exact ⟨fun ⟨_, ha⟩ ↦ (congrArg Prod.snd ha).symm,
        fun hy ↦ ⟨⟨x, trivial⟩, Prod.ext rfl hy.symm⟩⟩
    change IsClosed (Set.range fun x : (⊤ : StarSubalgebra ℂ A) ↦ ((x : A), (0 : A)))
    exact heq ▸ isClosed_univ.prod isClosed_singleton
section ZeroDerivation
variable {A : Type*} [NormedRing A] [StarRing A] [NormedAlgebra ℂ A] [StarModule ℂ A]
@[simp, grind =] theorem zeroDerivation_apply (x : (zeroDerivation A).GraphDomain) :
    zeroDerivation A x = 0 := by rw [coe_apply]; unfold zeroDerivation; rfl
@[simp] theorem zeroDerivation_domain : (zeroDerivation A).domain = ⊤ := by
  unfold zeroDerivation; rfl
end ZeroDerivation
end ClosedStarDerivation

/-! ### Multi-index commuting closed `⋆`-derivations -/

/-- Multi-index binomial weight `∏ j, (α j).choose (β j)`. -/
def multiBinom {d : ℕ} (α β : Fin d → ℕ) : ℕ := ∏ j : Fin d, (α j).choose (β j)
@[simp] theorem multiBinom_self {d : ℕ} (α : Fin d → ℕ) : multiBinom α α = 1 := by simp [multiBinom]
@[simp] theorem multiBinom_zero_right {d : ℕ} (α : Fin d → ℕ) : multiBinom α 0 = 1 := by
  simp [multiBinom]
/-- Positivity of `multiBinom α β` when `β ≤ α`. -/
theorem multiBinom_pos {d : ℕ} {α β : Fin d → ℕ} (h : β ≤ α) : 0 < multiBinom α β :=
  Finset.prod_pos fun j _ ↦ Nat.choose_pos (h j)
private theorem multiBinom_mul_le {d : ℕ} {α β γ : Fin d → ℕ} (hγβ : γ ≤ β) :
    multiBinom α β * multiBinom β γ ≤ multiBinom α γ * multiBinom α (β - γ) := by
  dsimp only [multiBinom]; rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  exact Finset.prod_le_prod fun j _ ↦ (Nat.choose_mul (hγβ j)) ▸
    Nat.mul_le_mul_left _ (Nat.choose_le_choose _ (Nat.sub_le _ _))
/-- A family of `d` closed unbounded `⋆`-derivations on `A` that commute pairwise on their
mutual second-order domains. -/
@[ext] structure CommutingClosedStarDerivations (A : Type*) (d : ℕ)
    [NormedRing A] [StarRing A] [NormedAlgebra ℂ A] [StarModule ℂ A] where
  /-- Constituent closed `⋆`-derivations `δ_0, ..., δ_{d-1}`. -/
  deriv : Fin d → ClosedStarDerivation A
  /-- Pairwise commutativity on common second-order domains. -/
  comm' : ∀ (i j : Fin d) (x : A) (hi : x ∈ (deriv i).domain) (hj : x ∈ (deriv j).domain)
    (hij : (deriv i).toFun ⟨x, hi⟩ ∈ (deriv j).domain)
    (hji : (deriv j).toFun ⟨x, hj⟩ ∈ (deriv i).domain),
    (deriv j).toFun ⟨(deriv i).toFun ⟨x, hi⟩, hij⟩ =
      (deriv i).toFun ⟨(deriv j).toFun ⟨x, hj⟩, hji⟩

namespace CommutingClosedStarDerivations
section Core
variable {A : Type*} [NormedRing A] [StarRing A] [NormedAlgebra ℂ A] [StarModule ℂ A]
/-- View a single `ClosedStarDerivation A` as a 1-parameter `CommutingClosedStarDerivations`. -/
def ofSingle (δ : ClosedStarDerivation A) : CommutingClosedStarDerivations A 1 where
  deriv _ := δ; comm' i j _ _ _ _ _ := by obtain rfl : i = j := Subsingleton.elim i j; rfl
/-- Construct `CommutingClosedStarDerivations A d` from pairwise commuting skew-adjoint
elements `m : Fin d → A`. -/
def ofCommutingSkewAdjoint {d : ℕ} (m : Fin d → A) (hstar : ∀ j, star (m j) = -m j)
    (hcomm : ∀ i j, m i * m j = m j * m i) : CommutingClosedStarDerivations A d where
  deriv j := ClosedStarDerivation.ofSkewAdjointCommutator (m j) (hstar j)
  comm' i j x _ _ _ _ := by
    change m j * (m i * x - x * m i) - (m i * x - x * m i) * m j =
      m i * (m j * x - x * m j) - (m j * x - x * m j) * m i
    have h1 : m j * (m i * x) = m i * (m j * x) := by rw [← mul_assoc, ← mul_assoc, hcomm j i]
    have h2 : x * (m i * m j) = x * (m j * m i) := by rw [hcomm i j]
    simp only [mul_sub, sub_mul, mul_assoc, h1, h2]; abel
@[simp] theorem ofCommutingSkewAdjoint_deriv {d : ℕ} (m : Fin d → A)
    (hstar : ∀ j, star (m j) = -m j) (hcomm : ∀ i j, m i * m j = m j * m i) (j : Fin d) :
    (ofCommutingSkewAdjoint m hstar hcomm).deriv j =
      ClosedStarDerivation.ofSkewAdjointCommutator (m j) (hstar j) := by
  unfold ofCommutingSkewAdjoint; rfl
variable {d : ℕ} (D : CommutingClosedStarDerivations A d)
private def unitVec {d : ℕ} (j : Fin d) : Fin d → ℕ := Pi.single j 1
private theorem unitVec_apply_self {d : ℕ} (j : Fin d) : unitVec j j = 1 := by simp [unitVec]
private theorem unitVec_apply_ne {d : ℕ} {i j : Fin d} (h : i ≠ j) : unitVec j i = 0 := by
  simp [unitVec, Pi.single_eq_of_ne h]
private theorem add_unitVec_sub_unitVec (β : Fin d → ℕ) (j : Fin d) :
    β + unitVec j - unitVec j = β := by
  ext k; by_cases hk : k = j <;> [subst hk; skip] <;> simp [unitVec, *]
private theorem sub_unitVec_add_unitVec {α : Fin d → ℕ} {j : Fin d} (hj : α j ≠ 0) :
    α - unitVec j + unitVec j = α := by
  ext k; by_cases hk : k = j
  · subst hk; simp [unitVec]; omega
  · simp [unitVec, hk]
private theorem sum_sub_unitVec_add_one {α : Fin d → ℕ} {j : Fin d} (hj : α j ≠ 0) :
    ∑ k, (α - unitVec j) k + 1 = ∑ k, α k := by
  simpa [Finset.sum_add_distrib, unitVec] using
    congrArg (fun f : Fin d → ℕ ↦ ∑ k, f k) (sub_unitVec_add_unitVec hj)
private theorem sum_eq_zero_iff_pi {α : Fin d → ℕ} : (∑ j, α j = 0) ↔ α = 0 := by
  rw [Finset.sum_eq_zero_iff, funext_iff]; simp
private theorem le_sub_unitVec_iff {α β : Fin d → ℕ} {j : Fin d} (hj : α j ≠ 0) :
    β ≤ α - unitVec j ↔ β + unitVec j ≤ α := by
  refine ⟨fun h k ↦ ?_, fun h k ↦ ?_⟩ <;> specialize h k <;> by_cases hk : k = j
  · subst hk; simp [unitVec] at h ⊢; omega
  · simpa [unitVec, hk] using h
  · subst hk; simp [unitVec] at h ⊢; omega
  · simpa [unitVec, hk] using h
private theorem sub_unitVec_add_unitVec_eq {α β : Fin d → ℕ} {j : Fin d} (hj : α j ≠ 0)
    (h : β ≤ α - unitVec j) : (α - unitVec j - β) + unitVec j = α - β := by
  ext k; have hk0 := h k; by_cases hk : k = j
  · subst hk; simp [unitVec] at hk0 hj ⊢; omega
  · simp [unitVec, hk]
section MultiAux
private noncomputable def multiAux (α : Fin d → ℕ) (a : A) : Prop × A := by
  classical exact if hα : α = 0 then (True, a) else
    let j₀ : Fin d := (Function.ne_iff.mp hα).choose
    let hj₀ : α j₀ ≠ 0 := (Function.ne_iff.mp hα).choose_spec
    let prev (j : Fin d) (_hj : α j ≠ 0) : Prop × A := multiAux (α - unitVec j) a
    ⟨∀ j hj, (prev j hj).1 ∧ (prev j hj).2 ∈ (D.deriv j).domain,
      if hmem : ∀ j hj, (prev j hj).1 ∧ (prev j hj).2 ∈ (D.deriv j).domain then
        (D.deriv j₀).toFun ⟨(prev j₀ hj₀).2, (hmem j₀ hj₀).2⟩ else 0⟩
termination_by ∑ j, α j
decreasing_by have := sum_sub_unitVec_add_one _hj; omega
private noncomputable def multiMem (α : Fin d → ℕ) (a : A) : Prop := (D.multiAux α a).1
private noncomputable def multiRaw (α : Fin d → ℕ) (a : A) : A := (D.multiAux α a).2
private theorem multiMem_zero (a : A) : D.multiMem 0 a := by
  classical dsimp only [multiMem]; rw [multiAux]; simp
private theorem multiRaw_zero (a : A) : D.multiRaw 0 a = a := by
  classical dsimp only [multiRaw]; rw [multiAux]; simp
private theorem multiMem_iff_of_ne_zero {α : Fin d → ℕ} (hα : α ≠ 0) {a : A} :
    D.multiMem α a ↔ ∀ j : Fin d, α j ≠ 0 →
      D.multiMem (α - unitVec j) a ∧ D.multiRaw (α - unitVec j) a ∈ (D.deriv j).domain := by
  classical dsimp only [multiMem, multiRaw]; rw [multiAux, dite_eq_right_of_eq_false (eq_false hα)]
private theorem multiRaw_step_aux :
    ∀ (n : ℕ) (α : Fin d → ℕ), ∑ k, α k = n → ∀ (hα : α ≠ 0) {a : A} (ha : D.multiMem α a)
      {j : Fin d} (hj : α j ≠ 0),
      D.multiRaw α a = (D.deriv j).toFun ⟨D.multiRaw (α - unitVec j) a,
        ((D.multiMem_iff_of_ne_zero hα).mp ha j hj).2⟩
  | 0, α, hn, hα, _, _, _, _ => absurd (sum_eq_zero_iff_pi.mp hn) hα
  | n + 1, α, hn, hα, a, ha, j, hj => by
    classical
    let j₀ : Fin d := (Function.ne_iff.mp hα).choose
    have hj₀ : α j₀ ≠ 0 := (Function.ne_iff.mp hα).choose_spec
    have ha' := (D.multiMem_iff_of_ne_zero hα).mp ha
    have hdef : D.multiRaw α a =
        (D.deriv j₀).toFun ⟨D.multiRaw (α - unitVec j₀) a, (ha' j₀ hj₀).2⟩ := by
      dsimp only [multiRaw]; dsimp only [multiMem, multiRaw] at ha'
      conv_lhs =>
        rw [multiAux, dite_eq_right_of_eq_false (eq_false hα)]
        dsimp only; rw [dite_eq_left_of_eq_true (eq_true ha')]
    by_cases hjj₀ : j = j₀
    · subst hjj₀; exact hdef
    · rw [hdef]; set α₁ := α - unitVec j₀; set α₂ := α - unitVec j; set γ := α₁ - unitVec j
      have hα₁_j : α₁ j ≠ 0 := by simp [α₁, unitVec_apply_ne hjj₀, hj]
      have hα₂_j₀ : α₂ j₀ ≠ 0 := by simp [α₂, unitVec_apply_ne (Ne.symm hjj₀), hj₀]
      have hα₁_ne : α₁ ≠ 0 := Function.ne_iff.mpr ⟨j, hα₁_j⟩
      have hα₂_ne : α₂ ≠ 0 := Function.ne_iff.mpr ⟨j₀, hα₂_j₀⟩
      have hγ₂ : α₂ - unitVec j₀ = γ := by ext k; simp only [α₁, α₂, γ, Pi.sub_apply]; omega
      have hstep₁ := multiRaw_step_aux n α₁
        (by have := sum_sub_unitVec_add_one hj₀; dsimp only [α₁]; omega) hα₁_ne (ha' j₀ hj₀).1 hα₁_j
      have hstep₂ := multiRaw_step_aux n α₂
        (by have := sum_sub_unitVec_add_one hj; dsimp only [α₂]; omega) hα₂_ne (ha' j hj).1 hα₂_j₀
      have hmemγ_j := ((D.multiMem_iff_of_ne_zero hα₁_ne).mp (ha' j₀ hj₀).1 j hα₁_j).2
      have hmemγ_j₀ := hγ₂ ▸ ((D.multiMem_iff_of_ne_zero hα₂_ne).mp (ha' j hj).1 j₀ hα₂_j₀).2
      have hij : (D.deriv j).toFun ⟨D.multiRaw γ a, hmemγ_j⟩ ∈ (D.deriv j₀).domain :=
        hstep₁ ▸ (ha' j₀ hj₀).2
      have hstep₂' : D.multiRaw α₂ a = (D.deriv j₀).toFun ⟨D.multiRaw γ a, hmemγ_j₀⟩ :=
        hstep₂.trans (congrArg (D.deriv j₀).toFun (Subtype.ext (congrArg (D.multiRaw · a) hγ₂)))
      have hji : (D.deriv j₀).toFun ⟨D.multiRaw γ a, hmemγ_j₀⟩ ∈ (D.deriv j).domain :=
        hstep₂' ▸ (ha' j hj).2
      exact (congrArg (D.deriv j₀).toFun (Subtype.ext hstep₁)).trans
        ((D.comm' j j₀ (D.multiRaw γ a) hmemγ_j hmemγ_j₀ hij hji).trans
          (congrArg (D.deriv j).toFun (Subtype.ext hstep₂'.symm)))
private theorem multiRaw_step {α : Fin d → ℕ} (hα : α ≠ 0) {a : A} (ha : D.multiMem α a)
    {j : Fin d} (hj : α j ≠ 0) :
    D.multiRaw α a = (D.deriv j).toFun ⟨D.multiRaw (α - unitVec j) a,
      ((D.multiMem_iff_of_ne_zero hα).mp ha j hj).2⟩ :=
  D.multiRaw_step_aux (∑ k, α k) α rfl hα ha hj
private theorem multiRaw_eq_deriv {α : Fin d → ℕ} (hα : α ≠ 0) {a : A} (ha : D.multiMem α a)
    {j : Fin d} (hj : α j ≠ 0) {y : A} (hy : y ∈ (D.deriv j).domain)
    (heq : D.multiRaw (α - unitVec j) a = y) :
    D.multiRaw α a = (D.deriv j).toFun ⟨y, hy⟩ :=
  (D.multiRaw_step hα ha hj).trans (congrArg (D.deriv j).toFun (Subtype.ext heq))
private theorem multiMem_mono_aux :
    ∀ (k : ℕ) {α β : Fin d → ℕ}, ∑ j, α j - ∑ j, β j = k → β ≤ α →
      ∀ {a : A}, D.multiMem α a → D.multiMem β a
  | 0, α, β, hk, hβα, _, ha => by
    obtain rfl : β = α := by
      ext j; by_contra hne
      have := Finset.sum_lt_sum (fun i _ ↦ hβα i) ⟨j, Finset.mem_univ j, lt_of_le_of_ne (hβα j) hne⟩
      have := Nat.sub_eq_zero_iff_le.mp hk; omega
    exact ha
  | k + 1, α, β, hk, hβα, _, ha => by
    obtain ⟨j, hjne⟩ := Function.ne_iff.mp fun heq : β = α ↦ by
      rw [heq, Nat.sub_self] at hk; exact Nat.succ_ne_zero k hk.symm
    have hβj : β j < α j := lt_of_le_of_ne (hβα j) hjne; have hj0 : α j ≠ 0 := by omega
    have hβle : β ≤ α - unitVec j := fun i ↦ by
      by_cases hi : i = j
      · subst hi; simp [unitVec]; omega
      · simp [unitVec, hi, hβα i]
    exact multiMem_mono_aux k (by have := sum_sub_unitVec_add_one hj0; omega) hβle
      (((D.multiMem_iff_of_ne_zero (Function.ne_iff.mpr ⟨j, hj0⟩)).mp ha j hj0).1)
private theorem multiMem_mono {α β : Fin d → ℕ} (hβα : β ≤ α) {a : A}
    (ha : D.multiMem α a) : D.multiMem β a :=
  D.multiMem_mono_aux (∑ j, α j - ∑ j, β j) rfl hβα ha

omit [StarRing A] [StarModule ℂ A] in
private theorem pascal_leibniz_sum {α : Fin d → ℕ} {j : Fin d} (hj : α j ≠ 0)
    (f g : (Fin d → ℕ) → A) :
    ∑ β ∈ Finset.Iic (α - unitVec j), (multiBinom (α - unitVec j) β : ℂ) •
      (f β * g (α - β) + f (β + unitVec j) * g ((α - unitVec j) - β)) =
    ∑ γ ∈ Finset.Iic α, (multiBinom α γ : ℂ) • (f γ * g (α - γ)) := by
  set α' := α - unitVec j
  have h1 : ∑ β ∈ Finset.Iic α', (multiBinom α' β : ℂ) • (f β * g (α - β)) =
      ∑ γ ∈ Finset.Iic α, (multiBinom α' γ : ℂ) • (f γ * g (α - γ)) := by
    refine Finset.sum_subset (Finset.Iic_subset_Iic.mpr fun _ ↦ Nat.sub_le _ _) fun γ _ hγα' ↦ ?_
    obtain ⟨k, hk⟩ := not_forall.mp fun h ↦ hγα' (Finset.mem_Iic.mpr h)
    rw [show (multiBinom α' γ : ℂ) = 0 from Nat.cast_eq_zero.mpr
      (Finset.prod_eq_zero (Finset.mem_univ k) (Nat.choose_eq_zero_of_lt (lt_of_not_ge hk))),
      zero_smul]
  have h2 : ∑ β ∈ Finset.Iic α', (multiBinom α' β : ℂ) • (f (β + unitVec j) * g (α' - β)) =
      ∑ γ ∈ Finset.Iic α,
        (if 0 < γ j then (multiBinom α' (γ - unitVec j) : ℂ) else 0) • (f γ * g (α - γ)) := by
    have hinj : Finset.Iic α' =
        ((Finset.Iic α).filter (fun γ ↦ 0 < γ j)).image (fun γ ↦ γ - unitVec j) := by
      ext β; simp only [Finset.mem_Iic, Finset.mem_image, Finset.mem_filter]
      refine ⟨fun hβ ↦ ⟨β + unitVec j, ⟨(le_sub_unitVec_iff hj).mp hβ, by simp [unitVec]⟩,
          add_unitVec_sub_unitVec β j⟩, fun ⟨γ, ⟨hγ, hγpos⟩, h⟩ k ↦ ?_⟩
      rw [← h]; by_cases hk : k = j
      · subst hk; have hγk : γ k ≤ α k := hγ k; simp only [α', Pi.sub_apply, unitVec_apply_self]
        omega
      · simp [α', unitVec, hk, hγ k]
    rw [hinj, Finset.sum_image fun x hx y hy hxy ↦ by
      have hx0 : 0 < x j := (Finset.mem_filter.mp (Finset.mem_coe.mp hx)).2
      have hy0 : 0 < y j := (Finset.mem_filter.mp (Finset.mem_coe.mp hy)).2
      ext k; have hk := congrFun hxy k; by_cases hkj : k = j
      · subst hkj; simp only [Pi.sub_apply, unitVec_apply_self] at hk; omega
      · simpa [unitVec, hkj] using hk, Finset.sum_filter]
    refine Finset.sum_congr rfl fun γ _ ↦ ?_; split_ifs with hpos
    · have hsub : α' - (γ - unitVec j) = α - γ := by
        ext k; by_cases hk : k = j
        · subst hk; simp [α', unitVec]; omega
        · simp [α', unitVec, hk]
      rw [sub_unitVec_add_unitVec hpos.ne', hsub]
    · simp
  simp_rw [smul_add, Finset.sum_add_distrib, h1, h2, ← Finset.sum_add_distrib, ← add_smul]
  refine Finset.sum_congr rfl fun γ _ ↦ ?_
  congr 1; norm_cast; have hαj : α j = α' j + 1 := by simp [α', unitVec]; omega
  dsimp only [multiBinom]
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j),
    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j),
    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
  have hp1 : ∀ g : Fin d → ℕ, (∀ k ≠ j, g k = γ k) →
      ∏ k ∈ Finset.univ.erase j, (α' k).choose (g k) =
        ∏ k ∈ Finset.univ.erase j, (α k).choose (γ k) := fun g hg ↦
    Finset.prod_congr rfl fun k hk ↦ by
      have hkj := (Finset.mem_erase.mp hk).1; simp [α', unitVec, Pi.single_eq_of_ne hkj, hg k hkj]
  rw [hp1 γ fun _ _ ↦ rfl, hp1 (γ - unitVec j) fun k hk ↦ by simp [unitVec_apply_ne hk]]
  split_ifs with hpos
  · obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'
    rw [show (γ - unitVec j) j = m by simp [unitVec, hm], hαj, hm, Nat.choose_succ_succ,
      add_mul, add_comm]
  · rw [Nat.eq_zero_of_not_pos hpos, hαj, Nat.choose_zero_right, Nat.choose_zero_right, add_zero]
private theorem multi_ind_aux (P : (Fin d → ℕ) → Prop) (h0 : P 0)
    (hstep : ∀ {α : Fin d → ℕ}, α ≠ 0 → (∀ j, α j ≠ 0 → P (α - unitVec j)) → P α) :
    ∀ (n : ℕ) (α : Fin d → ℕ), ∑ j, α j = n → P α
  | 0, α, hn => (sum_eq_zero_iff_pi.mp hn) ▸ h0
  | n + 1, α, hn =>
    hstep (fun h ↦ by rw [h] at hn; simp at hn) fun j hj ↦ multi_ind_aux P h0 hstep n
      (α - unitVec j) (by have := sum_sub_unitVec_add_one hj; omega)
private theorem multi_one_aux (n : ℕ) (α : Fin d → ℕ) (hn : ∑ j, α j = n) :
    D.multiMem α 1 ∧ D.multiRaw α 1 = if α = 0 then 1 else 0 :=
  multi_ind_aux (fun α ↦ D.multiMem α 1 ∧ D.multiRaw α 1 = if α = 0 then 1 else 0)
    ⟨D.multiMem_zero 1, by simp [D.multiRaw_zero]⟩ (fun {α} hα ih ↦ by
      obtain ⟨j₀, hj₀⟩ := Function.ne_iff.mp hα
      have hm : D.multiMem α 1 := (D.multiMem_iff_of_ne_zero hα).mpr fun j hj ↦ ⟨(ih j hj).1,
        by rw [(ih j hj).2]; split_ifs <;> [exact one_mem _; exact zero_mem _]⟩
      refine ⟨hm, ?_⟩; rw [ite_eq_right_iff.mpr fun h ↦ absurd h hα]
      by_cases h0 : α - unitVec j₀ = 0
      · exact (D.multiRaw_eq_deriv hα hm hj₀ (one_mem _)
          ((ih j₀ hj₀).2.trans (by simp [h0]))).trans (D.deriv j₀).map_one
      · exact (D.multiRaw_eq_deriv hα hm hj₀ (zero_mem _)
          ((ih j₀ hj₀).2.trans (by simp [h0]))).trans (D.deriv j₀).toFun.map_zero) n α hn
private theorem multi_binary_aux (op : A → A → A)
    (hop_mem : ∀ j x y, x ∈ (D.deriv j).domain → y ∈ (D.deriv j).domain →
      op x y ∈ (D.deriv j).domain)
    (hop_fun : ∀ j x y (hx : x ∈ (D.deriv j).domain) (hy : y ∈ (D.deriv j).domain)
      (hxy : op x y ∈ (D.deriv j).domain),
      (D.deriv j).toFun ⟨op x y, hxy⟩ =
        op ((D.deriv j).toFun ⟨x, hx⟩) ((D.deriv j).toFun ⟨y, hy⟩))
    (n : ℕ) (α : Fin d → ℕ) (hn : ∑ j, α j = n) (a b : A)
    (ha : D.multiMem α a) (hb : D.multiMem α b) :
    D.multiMem α (op a b) ∧ D.multiRaw α (op a b) = op (D.multiRaw α a) (D.multiRaw α b) :=
  multi_ind_aux (fun α ↦ ∀ a b, D.multiMem α a → D.multiMem α b →
      D.multiMem α (op a b) ∧ D.multiRaw α (op a b) = op (D.multiRaw α a) (D.multiRaw α b))
    (fun _ _ _ _ ↦ ⟨D.multiMem_zero _, by simp [D.multiRaw_zero]⟩) (fun {α} hα ih a b ha hb ↦ by
      obtain ⟨j₀, hj₀⟩ := Function.ne_iff.mp hα
      have hm : D.multiMem α (op a b) := (D.multiMem_iff_of_ne_zero hα).mpr fun j hj ↦
        let ha' := (D.multiMem_iff_of_ne_zero hα).mp ha j hj
        let hb' := (D.multiMem_iff_of_ne_zero hα).mp hb j hj
        ⟨(ih j hj a b ha'.1 hb'.1).1, (ih j hj a b ha'.1 hb'.1).2 ▸ hop_mem j _ _ ha'.2 hb'.2⟩
      have ha' := (D.multiMem_iff_of_ne_zero hα).mp ha j₀ hj₀
      have hb' := (D.multiMem_iff_of_ne_zero hα).mp hb j₀ hj₀
      exact ⟨hm, by
        rw [D.multiRaw_eq_deriv hα hm hj₀ (hop_mem j₀ _ _ ha'.2 hb'.2)
          (ih j₀ hj₀ a b ha'.1 hb'.1).2, D.multiRaw_step hα ha hj₀, D.multiRaw_step hα hb hj₀,
          hop_fun]⟩) n α hn a b ha hb
private theorem multi_add_aux (n : ℕ) (α : Fin d → ℕ) (hn : ∑ j, α j = n) (a b : A)
    (ha : D.multiMem α a) (hb : D.multiMem α b) :
    D.multiMem α (a + b) ∧ D.multiRaw α (a + b) = D.multiRaw α a + D.multiRaw α b :=
  D.multi_binary_aux (· + ·) (fun _ _ _ ↦ add_mem)
    (fun j _ _ hx hy _ ↦ (D.deriv j).toFun.map_add ⟨_, hx⟩ ⟨_, hy⟩) n α hn a b ha hb
private theorem multi_smul_aux (c : ℂ) {α : Fin d → ℕ} {a : A} (ha : D.multiMem α a) :
    D.multiMem α (c • a) ∧ D.multiRaw α (c • a) = c • D.multiRaw α a :=
  D.multi_binary_aux (fun _ x ↦ c • x) (fun j _ _ _ hy ↦ (D.deriv j).domain.smul_mem hy c)
    (fun j _ _ _ hy _ ↦ (D.deriv j).toFun.map_smul c ⟨_, hy⟩) (∑ j, α j) α rfl a a ha ha
private theorem multi_star_aux {α : Fin d → ℕ} {a : A} (ha : D.multiMem α a) :
    D.multiMem α (star a) ∧ D.multiRaw α (star a) = star (D.multiRaw α a) :=
  D.multi_binary_aux (fun _ x ↦ star x) (fun _ _ _ _ ↦ star_mem)
    (fun j _ _ _ hy _ ↦ (D.deriv j).map_star' ⟨_, hy⟩) (∑ j, α j) α rfl a a ha ha
private theorem multi_mul_aux (n : ℕ) (α : Fin d → ℕ) (hn : ∑ j, α j = n) (a b : A)
    (ha : D.multiMem α a) (hb : D.multiMem α b) :
    D.multiMem α (a * b) ∧ D.multiRaw α (a * b) = ∑ β ∈ Finset.Iic α,
      (multiBinom α β : ℂ) • (D.multiRaw β a * D.multiRaw (α - β) b) :=
  multi_ind_aux (fun α ↦ ∀ a b, D.multiMem α a → D.multiMem α b →
      D.multiMem α (a * b) ∧ D.multiRaw α (a * b) = ∑ β ∈ Finset.Iic α,
        (multiBinom α β : ℂ) • (D.multiRaw β a * D.multiRaw (α - β) b))
    (fun _ _ _ _ ↦ ⟨D.multiMem_zero _, by
      have hIic0 : Finset.Iic (0 : Fin d → ℕ) = {0} := by ext; simp
      simp [hIic0, show (0 : Fin d → ℕ) - 0 = 0 from funext fun _ ↦ Nat.sub_self 0,
        D.multiRaw_zero]⟩)
    (fun {α} hα ih a b ha hb ↦ by
      obtain ⟨j₀, hj₀⟩ := Function.ne_iff.mp hα
      have hterm_mem : ∀ j (hj : α j ≠ 0), ∀ β ∈ Finset.Iic (α - unitVec j),
          D.multiRaw β a ∈ (D.deriv j).domain ∧
          D.multiRaw (α - unitVec j - β) b ∈ (D.deriv j).domain := fun j hj β hβ ↦ by
        have hβle := Finset.mem_Iic.mp hβ
        have hj1 : (β + unitVec j) j ≠ 0 := by rw [Pi.add_apply, unitVec_apply_self]; omega
        have hj2 : (α - unitVec j - β + unitVec j) j ≠ 0 := by
          rw [Pi.add_apply, unitVec_apply_self]; omega
        have ha1 := ((D.multiMem_iff_of_ne_zero (Function.ne_iff.mpr ⟨j, hj1⟩)).mp
          (D.multiMem_mono ((le_sub_unitVec_iff hj).mp hβle) ha) j hj1).2
        have hb_le : α - unitVec j - β + unitVec j ≤ α :=
          (sub_unitVec_add_unitVec_eq hj hβle).trans_le fun _ ↦ Nat.sub_le _ _
        have hb1 := ((D.multiMem_iff_of_ne_zero (Function.ne_iff.mpr ⟨j, hj2⟩)).mp
          (D.multiMem_mono hb_le hb) j hj2).2
        rw [add_unitVec_sub_unitVec] at ha1 hb1; exact ⟨ha1, hb1⟩
      have hm : D.multiMem α (a * b) := (D.multiMem_iff_of_ne_zero hα).mpr fun j hj ↦
        let hml := ih j hj a b ((D.multiMem_iff_of_ne_zero hα).mp ha j hj).1
          ((D.multiMem_iff_of_ne_zero hα).mp hb j hj).1
        ⟨hml.1, hml.2 ▸ sum_mem fun β hβ ↦
          (D.deriv j).domain.smul_mem (mul_mem (hterm_mem j hj β hβ).1 (hterm_mem j hj β hβ).2) _⟩
      refine ⟨hm, ?_⟩; set α' := α - unitVec j₀
      have hml := ih j₀ hj₀ a b ((D.multiMem_iff_of_ne_zero hα).mp ha j₀ hj₀).1
        ((D.multiMem_iff_of_ne_zero hα).mp hb j₀ hj₀).1
      let S : (D.deriv j₀).domain :=
        ∑ β ∈ (Finset.Iic α').attach, (multiBinom α' β.val : ℂ) •
          (⟨D.multiRaw β.val a, (hterm_mem j₀ hj₀ β.val β.property).1⟩ *
           ⟨D.multiRaw (α' - β.val) b, (hterm_mem j₀ hj₀ β.val β.property).2⟩)
      have hSeq : D.multiRaw α' (a * b) = (S : A) := by
        change D.multiRaw α' (a * b) = (D.deriv j₀).domain.toSubalgebra.val S
        rw [map_sum]; simp only [Subalgebra.val_apply]
        exact hml.2.trans (Finset.sum_attach (Finset.Iic α') fun β ↦
          (multiBinom α' β : ℂ) • (D.multiRaw β a * D.multiRaw (α' - β) b)).symm
      rw [D.multiRaw_eq_deriv hα hm hj₀ S.property hSeq]
      dsimp only [S]; rw [map_sum]; simp only [LinearMap.map_smul, (D.deriv j₀).leibniz']
      have hstep : ∀ β ∈ (Finset.Iic α').attach,
          (D.multiRaw β.val a * (D.deriv j₀).toFun ⟨D.multiRaw (α' - β.val) b,
              (hterm_mem j₀ hj₀ β.val β.property).2⟩ +
            (D.deriv j₀).toFun ⟨D.multiRaw β.val a, (hterm_mem j₀ hj₀ β.val β.property).1⟩ *
              D.multiRaw (α' - β.val) b) =
          (D.multiRaw β.val a * D.multiRaw (α - β.val) b +
            D.multiRaw (β.val + unitVec j₀) a * D.multiRaw (α' - β.val) b) := fun β _ ↦ by
        have hβle := Finset.mem_Iic.mp β.property; have hβj₀ : β.val j₀ ≤ α' j₀ := hβle j₀
        dsimp only [α'] at hβj₀; rw [Pi.sub_apply, unitVec_apply_self] at hβj₀
        have hj1 : (β.val + unitVec j₀) j₀ ≠ 0 := by rw [Pi.add_apply, unitVec_apply_self]; omega
        have hj2 : (α - β.val) j₀ ≠ 0 := Nat.sub_ne_zero_of_lt
          (Nat.lt_of_le_of_lt hβj₀ (Nat.sub_lt (Nat.pos_of_ne_zero hj₀) zero_lt_one))
        rw [← D.multiRaw_eq_deriv (Function.ne_iff.mpr ⟨j₀, hj1⟩)
              (D.multiMem_mono ((le_sub_unitVec_iff hj₀).mp hβle) ha) hj1
              (hterm_mem j₀ hj₀ β.val β.property).1
              (congrArg (D.multiRaw · a) (add_unitVec_sub_unitVec β.val j₀)),
            ← D.multiRaw_eq_deriv (Function.ne_iff.mpr ⟨j₀, hj2⟩)
              (D.multiMem_mono (fun k ↦ Nat.sub_le _ _ : α - β.val ≤ α) hb) hj2
              (hterm_mem j₀ hj₀ β.val β.property).2 (congrArg (D.multiRaw · b)
                (by rw [← sub_unitVec_add_unitVec_eq hj₀ hβle, add_unitVec_sub_unitVec]))]
      rw [Finset.sum_congr rfl fun β hβ ↦ by rw [hstep β hβ],
        Finset.sum_attach (Finset.Iic α') fun β ↦ (multiBinom α' β : ℂ) •
          (D.multiRaw β a * D.multiRaw (α - β) b +
            D.multiRaw (β + unitVec j₀) a * D.multiRaw (α' - β) b)]
      exact pascal_leibniz_sum hj₀ (fun γ ↦ D.multiRaw γ a) (fun γ ↦ D.multiRaw γ b))
    n α hn a b ha hb
end MultiAux

/-- Multi-index domain `StarSubalgebra ℂ A` for order `α : Fin d → ℕ`. -/
def domain (α : Fin d → ℕ) : StarSubalgebra ℂ A where
  carrier := {a : A | D.multiMem α a}
  zero_mem' := by simpa using (D.multi_smul_aux 0 (D.multi_one_aux (∑ j, α j) α rfl).1).1
  add_mem' ha hb := (D.multi_add_aux (∑ j, α j) α rfl _ _ ha hb).1
  one_mem' := (D.multi_one_aux (∑ j, α j) α rfl).1
  mul_mem' ha hb := (D.multi_mul_aux (∑ j, α j) α rfl _ _ ha hb).1
  algebraMap_mem' c := by
    rw [Algebra.algebraMap_eq_smul_one]
    exact (D.multi_smul_aux c (D.multi_one_aux (∑ j, α j) α rfl).1).1
  star_mem' ha := (D.multi_star_aux ha).1
/-- Antitonicity of multi-index domains: `β ≤ α → D.domain α ≤ D.domain β`. -/
theorem domain_antitone {α β : Fin d → ℕ} (h : β ≤ α) : D.domain α ≤ D.domain β :=
  fun _ ha ↦ D.multiMem_mono h ha
/-- Zeroth-order domain `D.domain 0` is `⊤`. -/
theorem domain_zero : D.domain 0 = ⊤ := le_antisymm le_top fun a _ ↦ D.multiMem_zero a

/-- Dedicated wrapper type for the multi-index domain `D.domain α`. -/
@[ext] structure IterDomain (D : CommutingClosedStarDerivations A d) (α : Fin d → ℕ) where
  /-- Underlying element of the ambient algebra `A`. -/
  val : A
  /-- Membership of `val` in `D.domain α`. -/
  mem_domain' : val ∈ D.domain α

section IterDomainAlgebra
variable {D} {α : Fin d → ℕ}
/-- Coercion from `D.IterDomain α` to the ambient algebra `A`. -/
instance instCoeOutIterDomain : CoeOut (D.IterDomain α) A where coe := IterDomain.val
/-- Injectivity of coercion from `D.IterDomain α` into `A`. -/
theorem IterDomain.val_injective : Function.Injective (IterDomain.val : D.IterDomain α → A) :=
  fun _ _ h ↦ IterDomain.ext h
/-- Membership of `(x : A)` in `D.domain α`. -/
theorem IterDomain.mem_domain (x : D.IterDomain α) : (x : A) ∈ D.domain α := x.mem_domain'
/-- Restriction of `x : D.IterDomain α` to `D.IterDomain β` for `β ≤ α`. -/
def IterDomain.restrict {β : Fin d → ℕ} (h : β ≤ α) (x : D.IterDomain α) : D.IterDomain β :=
  ⟨x.val, D.domain_antitone h x.mem_domain'⟩
@[simp, grind =] theorem IterDomain.val_restrict {β : Fin d → ℕ} (h : β ≤ α)
    (x : D.IterDomain α) : (x.restrict h : A) = (x : A) := by unfold IterDomain.restrict; rfl
/-- Unital ring structure on `D.IterDomain α`. -/
instance instRingIterDomain : Ring (D.IterDomain α) :=
  let : Zero (D.IterDomain α) := ⟨⟨0, zero_mem _⟩⟩; let : One (D.IterDomain α) := ⟨⟨1, one_mem _⟩⟩
  let : Add (D.IterDomain α) := ⟨fun x y ↦ ⟨x.val + y.val, add_mem x.mem_domain' y.mem_domain'⟩⟩
  let : Neg (D.IterDomain α) := ⟨fun x ↦ ⟨-x.val, neg_mem x.mem_domain'⟩⟩
  let : Sub (D.IterDomain α) := ⟨fun x y ↦ ⟨x.val - y.val, sub_mem x.mem_domain' y.mem_domain'⟩⟩
  let : Mul (D.IterDomain α) := ⟨fun x y ↦ ⟨x.val * y.val, mul_mem x.mem_domain' y.mem_domain'⟩⟩
  let : Pow (D.IterDomain α) ℕ := ⟨fun x n ↦ ⟨x.val ^ n, pow_mem x.mem_domain' n⟩⟩
  let : NatCast (D.IterDomain α) := ⟨fun n ↦ ⟨n, natCast_mem _ n⟩⟩
  let : IntCast (D.IterDomain α) := ⟨fun n ↦ ⟨n, intCast_mem _ n⟩⟩
  let : SMul ℕ (D.IterDomain α) := ⟨fun n x ↦ ⟨n • x.val, nsmul_mem x.mem_domain' n⟩⟩
  let : SMul ℤ (D.IterDomain α) := ⟨fun n x ↦ ⟨n • x.val, zsmul_mem x.mem_domain' n⟩⟩
  fast_instance% IterDomain.val_injective.ring IterDomain.val rfl rfl (fun _ _ ↦ rfl)
    (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
    (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl)
/-- Unital `⋆`-ring structure on `D.IterDomain α`. -/
instance instStarRingIterDomain : StarRing (D.IterDomain α) :=
  let : Star (D.IterDomain α) := ⟨fun x ↦ ⟨star x.val, star_mem x.mem_domain'⟩⟩
  { star_involutive := fun x ↦ IterDomain.val_injective (star_star (x : A))
    star_mul := fun x y ↦ IterDomain.val_injective (star_mul (x : A) (y : A))
    star_add := fun x y ↦ IterDomain.val_injective (star_add (x : A) (y : A)) }
/-- Unital `ℂ`-algebra structure on `D.IterDomain α`. -/
instance instAlgebraComplexIterDomain : Algebra ℂ (D.IterDomain α) :=
  let : SMul ℂ (D.IterDomain α) := ⟨fun c x ↦ ⟨c • x.val, (D.domain α).smul_mem x.mem_domain' c⟩⟩
  { algebraMap := { toFun := fun c ↦ ⟨algebraMap ℂ A c, algebraMap_mem (D.domain α) c⟩,
                    map_one' := IterDomain.ext (map_one _),
                    map_zero' := IterDomain.ext (map_zero _),
                    map_mul' := fun _ _ ↦ IterDomain.ext (map_mul _ _ _),
                    map_add' := fun _ _ ↦ IterDomain.ext (map_add _ _ _) },
    commutes' := fun c x ↦ IterDomain.ext (Algebra.commutes c (x : A)),
    smul_def' := fun c x ↦ IterDomain.ext (Algebra.smul_def c (x : A)) }
/-- Conjugate-linear `StarModule ℂ` structure on `D.IterDomain α`. -/
instance instStarModuleComplexIterDomain : StarModule ℂ (D.IterDomain α) where
  star_smul c x := IterDomain.val_injective (star_smul c (x : A))
@[simp, grind =] theorem IterDomain.val_zero : ((0 : D.IterDomain α) : A) = 0 := rfl
@[simp, grind =] theorem IterDomain.val_one : ((1 : D.IterDomain α) : A) = 1 := rfl
@[simp, grind =] theorem IterDomain.val_add (x y : D.IterDomain α) :
    (↑(x + y) : A) = (x : A) + (y : A) := rfl
@[simp, grind =] theorem IterDomain.val_neg (x : D.IterDomain α) : (↑(-x) : A) = -(x : A) := rfl
@[simp, grind =] theorem IterDomain.val_sub (x y : D.IterDomain α) :
    (↑(x - y) : A) = (x : A) - (y : A) := rfl
@[simp, grind =] theorem IterDomain.val_mul (x y : D.IterDomain α) :
    (↑(x * y) : A) = (x : A) * (y : A) := rfl
@[simp, grind =] theorem IterDomain.val_pow (x : D.IterDomain α) (n : ℕ) :
    (↑(x ^ n) : A) = (x : A) ^ n := rfl
@[simp, grind =] theorem IterDomain.val_natCast (n : ℕ) : ((n : D.IterDomain α) : A) = n := rfl
@[simp, grind =] theorem IterDomain.val_intCast (n : ℤ) : ((n : D.IterDomain α) : A) = n := rfl
@[simp, grind =] theorem IterDomain.val_nsmul (n : ℕ) (x : D.IterDomain α) :
    (↑(n • x) : A) = n • (x : A) := rfl
@[simp, grind =] theorem IterDomain.val_zsmul (n : ℤ) (x : D.IterDomain α) :
    (↑(n • x) : A) = n • (x : A) := rfl
@[simp, grind =] theorem IterDomain.val_smul (c : ℂ) (x : D.IterDomain α) :
    (↑(c • x) : A) = c • (x : A) := rfl
@[simp, grind =] theorem IterDomain.val_star (x : D.IterDomain α) :
    (↑(star x) : A) = star (x : A) := rfl
@[simp, grind =] theorem IterDomain.val_algebraMap (c : ℂ) :
    (↑(algebraMap ℂ (D.IterDomain α) c) : A) = algebraMap ℂ A c := rfl
/-- Canonical unital `⋆`-algebra inclusion `D.IterDomain α →⋆ₐ[ℂ] A`. -/
def valStarAlgHom (D : CommutingClosedStarDerivations A d) (α : Fin d → ℕ) :
    D.IterDomain α →⋆ₐ[ℂ] A where
  toFun := IterDomain.val; map_one' := rfl; map_mul' _ _ := rfl; map_zero' := rfl
  map_add' _ _ := rfl; commutes' _ := rfl; map_star' _ := rfl
/-- Definitional formula for `CommutingClosedStarDerivations.valStarAlgHom`. -/
theorem valStarAlgHom_def (α : Fin d → ℕ) :
    (D.valStarAlgHom α : D.IterDomain α → A) = IterDomain.val := by unfold valStarAlgHom; rfl
/-- Pointwise evaluation of `CommutingClosedStarDerivations.valStarAlgHom`. -/
@[simp, grind =] theorem valStarAlgHom_apply (α : Fin d → ℕ) (x : D.IterDomain α) :
    D.valStarAlgHom α x = (x : A) := by unfold valStarAlgHom; rfl
end IterDomainAlgebra
/-- Higher-order derivation operator `δ^α : D.IterDomain α →ₗ[ℂ] A`. -/
noncomputable def apply (α : Fin d → ℕ) : D.IterDomain α →ₗ[ℂ] A where
  toFun x := D.multiRaw α x.val
  map_add' x y := (D.multi_add_aux (∑ j, α j) α rfl _ _ x.mem_domain y.mem_domain).2
  map_smul' c x := (D.multi_smul_aux c x.mem_domain).2
@[simp] theorem apply_zero (x : D.IterDomain 0) : D.apply 0 x = (x : A) := D.multiRaw_zero x.val
@[simp] theorem apply_one {α : Fin d → ℕ} :
    D.apply α 1 = if α = 0 then (1 : A) else 0 := (D.multi_one_aux (∑ j, α j) α rfl).2
@[simp] theorem apply_star {α : Fin d → ℕ} (x : D.IterDomain α) :
    D.apply α (star x) = star (D.apply α x) := (D.multi_star_aux x.mem_domain).2
/-- Coherence of `D.apply` across `IterDomain.restrict`. -/
theorem apply_eq_of_val {β₁ β₂ : Fin d → ℕ} (x : D.IterDomain β₁) (y : D.IterDomain β₂)
    (hβ : β₁ = β₂) (hxy : (x : A) = (y : A)) : D.apply β₁ x = D.apply β₂ y := by
  subst hβ; exact congrArg (D.apply β₁) (IterDomain.val_injective hxy)
/-- Generalized multi-index Leibniz rule for `D.apply α`. -/
theorem leibniz {α : Fin d → ℕ} (a b : D.IterDomain α) :
    D.apply α (a * b) = ∑ β ∈ (Finset.Iic α).attach,
      (multiBinom α β.val : ℂ) •
        (D.apply β.val (a.restrict (Finset.mem_Iic.mp β.property)) *
          D.apply (α - β.val) (b.restrict (fun _ ↦ Nat.sub_le _ _))) := by
  change D.multiRaw α (a.val * b.val) = _
  simp only [apply, LinearMap.coe_mk, AddHom.coe_mk, IterDomain.val_restrict]
  rw [Finset.sum_attach (Finset.Iic α) fun β ↦
    (multiBinom α β : ℂ) • (D.multiRaw β a.val * D.multiRaw (α - β) b.val)]
  exact (D.multi_mul_aux (∑ j, α j) α rfl _ _ a.mem_domain b.mem_domain).2
/-- Inductive characterization of higher-order domain membership for nonzero multi-index `α ≠ 0`. -/
theorem mem_domain_iff_of_ne_zero {α : Fin d → ℕ} (hα : α ≠ 0) {a : A} :
    a ∈ D.domain α ↔ ∀ j : Fin d, α j ≠ 0 →
      ∃ hsub : a ∈ D.domain (α - Pi.single j 1),
        D.apply (α - Pi.single j 1) ⟨a, hsub⟩ ∈ (D.deriv j).domain :=
  (D.multiMem_iff_of_ne_zero hα).trans
    ⟨fun h j hj ↦ ⟨(h j hj).1, (h j hj).2⟩, fun h j hj ↦ ⟨(h j hj).1, (h j hj).2⟩⟩
/-- Membership of the `(α - e_j)`-derivative in `(D.deriv j).domain` when `α j ≠ 0`. -/
theorem apply_sub_mem_deriv_domain {α : Fin d → ℕ} (hα : α ≠ 0) (x : D.IterDomain α)
    {j : Fin d} (hj : α j ≠ 0) :
    D.apply (α - Pi.single j 1) (x.restrict (fun _ ↦ Nat.sub_le _ _)) ∈ (D.deriv j).domain :=
  ((D.multiMem_iff_of_ne_zero hα).mp x.mem_domain j hj).2
/-- Recursive step identity `δ^α(x) = δ_j(δ^{α - e_j}(x))` for any `j` with `α j ≠ 0`. -/
theorem apply_eq_deriv_sub {α : Fin d → ℕ} (hα : α ≠ 0) (x : D.IterDomain α)
    {j : Fin d} (hj : α j ≠ 0) :
    D.apply α x = (D.deriv j) ⟨D.apply (α - Pi.single j 1) (x.restrict (fun _ ↦ Nat.sub_le _ _)),
      D.apply_sub_mem_deriv_domain hα x hj⟩ :=
  D.multiRaw_step hα x.mem_domain hj
section IterNormed
variable {α : Fin d → ℕ}
/-- Binomial-weighted graph norm instance on `D.IterDomain α`. -/
noncomputable instance instNormIterDomain : Norm (D.IterDomain α) where
  norm x := ∑ β : ↑(Finset.Iic α),
    (multiBinom α β.val : ℝ) * ‖D.apply β.val (x.restrict (Finset.mem_Iic.mp β.property))‖
/-- Binomial-weighted graph norm on `D.IterDomain α`. -/
theorem IterDomain.norm_def (x : D.IterDomain α) :
    ‖x‖ = ∑ β : ↑(Finset.Iic α),
      (multiBinom α β.val : ℝ) * ‖D.apply β.val (x.restrict (Finset.mem_Iic.mp β.property))‖ := rfl
/-- Metric space structure on `D.IterDomain α` induced by its `ℓ¹` graph embedding. -/
noncomputable instance instMetricSpaceIterDomain : MetricSpace (D.IterDomain α) :=
  MetricSpace.induced
    (fun x : D.IterDomain α ↦ WithLp.toLp 1 fun β : ↑(Finset.Iic α) ↦
      ((multiBinom α β.val : ℕ) : ℂ) • D.apply β.val (x.restrict (Finset.mem_Iic.mp β.property)))
    (fun _ _ h ↦ by
      have h0' := congrFun (congrArg WithLp.ofLp h) ⟨0, Finset.mem_Iic.mpr bot_le⟩
      simp only [multiBinom_zero_right, Nat.cast_one, one_smul, D.apply_zero] at h0'
      exact IterDomain.val_injective h0')
    inferInstance
private theorem norm_eq_sum_raw (x : D.IterDomain α) :
    ‖x‖ = ∑ β ∈ Finset.Iic α, (multiBinom α β : ℝ) * ‖D.multiRaw β (x : A)‖ := by
  rw [IterDomain.norm_def, Finset.univ_eq_attach]
  exact Finset.sum_attach (Finset.Iic α) fun β ↦ (multiBinom α β : ℝ) * ‖D.multiRaw β (x : A)‖
/-- Normed unital ring structure on `D.IterDomain α` with submultiplicativity constant `1`. -/
noncomputable instance instNormedRingIterDomain : NormedRing (D.IterDomain α) where
  dist_eq x y := by
    let emb : D.IterDomain α → PiLp 1 (fun _ : ↑(Finset.Iic α) ↦ A) := fun z ↦
      WithLp.toLp 1 fun β : ↑(Finset.Iic α) ↦
        ((multiBinom α β.val : ℕ) : ℂ) • D.apply β.val (z.restrict (Finset.mem_Iic.mp β.property))
    change dist (emb x) (emb y) = ‖(-x + y : D.IterDomain α)‖
    have heq : -emb x + emb y = emb (-x + y) := WithLp.ofLp_injective (p := 1) (funext fun β ↦ by
      change -(((multiBinom α β.val : ℕ) : ℂ) • D.apply β.val _) +
        ((multiBinom α β.val : ℕ) : ℂ) • D.apply β.val _ = ((multiBinom α β.val : ℕ) : ℂ) • _
      rw [show (-x + y : D.IterDomain α).restrict (Finset.mem_Iic.mp β.property) =
          -(x.restrict (Finset.mem_Iic.mp β.property)) +
            y.restrict (Finset.mem_Iic.mp β.property) from
          IterDomain.val_injective rfl, map_add, map_neg, smul_add, smul_neg])
    rw [dist_eq_norm_neg_add, heq, PiLp.norm_eq_of_nat 1 (by norm_cast), IterDomain.norm_def]
    simp only [emb, norm_smul, Complex.norm_natCast, Nat.cast_one, pow_one, div_one, Real.rpow_one]
  norm_mul_le x y := by
    rw [D.norm_eq_sum_raw, D.norm_eq_sum_raw, D.norm_eq_sum_raw]
    have hstep : ∑ β ∈ Finset.Iic α, (multiBinom α β : ℝ) *
        ‖D.multiRaw β ((x * y : D.IterDomain α) : A)‖ ≤
        ∑ β ∈ Finset.Iic α, ∑ γ ∈ Finset.Iic β,
          ((multiBinom α γ : ℝ) * ‖D.multiRaw γ (x : A)‖) *
            ((multiBinom α (β - γ) : ℝ) * ‖D.multiRaw (β - γ) (y : A)‖) := by
      refine Finset.sum_le_sum fun β hβ ↦ ?_
      have hβle := Finset.mem_Iic.mp hβ
      rw [IterDomain.val_mul, (D.multi_mul_aux (∑ j, β j) β rfl _ _
        (D.multiMem_mono hβle x.mem_domain) (D.multiMem_mono hβle y.mem_domain)).2]
      refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (Nat.cast_nonneg _)).trans ?_
      rw [Finset.mul_sum]; refine Finset.sum_le_sum fun γ hγ ↦ ?_
      have hmono : ((multiBinom α β * multiBinom β γ : ℕ) : ℝ) ≤
          ((multiBinom α γ * multiBinom α (β - γ) : ℕ) : ℝ) :=
        Nat.cast_le.mpr (multiBinom_mul_le (Finset.mem_Iic.mp hγ))
      rw [norm_smul, Complex.norm_natCast, ← mul_assoc, ← Nat.cast_mul]
      refine (mul_le_mul hmono (norm_mul_le _ _) (norm_nonneg _) (Nat.cast_nonneg _)).trans_eq ?_
      push_cast; ring
    have h1 : ∀ β ∈ Finset.Iic α, (Finset.Iic α).filter (fun γ ↦ γ ≤ β) = Finset.Iic β :=
      fun β hβ ↦ by ext γ; simp only [Finset.mem_filter, Finset.mem_Iic]; exact
        ⟨fun h ↦ h.2, fun h ↦ ⟨h.trans (Finset.mem_Iic.mp hβ), h⟩⟩
    have hfilt : ∑ β ∈ Finset.Iic α, ∑ γ ∈ Finset.Iic β,
          ((multiBinom α γ : ℝ) * ‖D.multiRaw γ (x : A)‖) *
            ((multiBinom α (β - γ) : ℝ) * ‖D.multiRaw (β - γ) (y : A)‖) =
        ∑ γ ∈ Finset.Iic α, ((multiBinom α γ : ℝ) * ‖D.multiRaw γ (x : A)‖) *
          ∑ β ∈ (Finset.Iic α).filter (fun β ↦ γ ≤ β),
            (multiBinom α (β - γ) : ℝ) * ‖D.multiRaw (β - γ) (y : A)‖ := by
      rw [Finset.sum_congr rfl fun β hβ ↦ by rw [← h1 β hβ, Finset.sum_filter], Finset.sum_comm]
      refine Finset.sum_congr rfl fun γ _ ↦ ?_; conv_rhs => rw [Finset.sum_filter, Finset.mul_sum]
      exact Finset.sum_congr rfl fun β _ ↦ by split_ifs <;> ring
    refine hstep.trans ?_; rw [hfilt, Finset.sum_mul_sum]; refine Finset.sum_le_sum fun γ _ ↦ ?_
    rw [← Finset.mul_sum]; refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [← Finset.sum_image (g := fun β ↦ β - γ)
      (f := fun η ↦ (multiBinom α η : ℝ) * ‖D.multiRaw η (y : A)‖)
      (s := (Finset.Iic α).filter (fun β ↦ γ ≤ β)) (fun β₁ h₁ β₂ h₂ h ↦ by
        ext k; have hk := congrFun h k; simp only [Pi.sub_apply] at hk
        have h₁k : γ k ≤ β₁ k := (Finset.mem_filter.mp (Finset.mem_coe.mp h₁)).2 k
        have h₂k : γ k ≤ β₂ k := (Finset.mem_filter.mp (Finset.mem_coe.mp h₂)).2 k; omega)]
    exact Finset.sum_le_sum_of_subset_of_nonneg (fun η hη ↦ by
      rcases Finset.mem_image.mp hη with ⟨β, hβ, rfl⟩
      exact Finset.mem_Iic.mpr fun k ↦
        (Nat.sub_le _ _).trans ((Finset.mem_Iic.mp (Finset.mem_filter.mp hβ).1) k))
      fun _ _ _ ↦ by positivity
/-- Normed `ℂ`-algebra structure on `D.IterDomain α`. -/
noncomputable instance instNormedAlgebraComplexIterDomain : NormedAlgebra ℂ (D.IterDomain α) where
  norm_smul_le c x := by
    rw [IterDomain.norm_def, IterDomain.norm_def, Finset.mul_sum]
    refine (Finset.sum_congr rfl fun β _ ↦ ?_).le
    rw [show (c • x : D.IterDomain α).restrict (Finset.mem_Iic.mp β.property) =
        c • x.restrict (Finset.mem_Iic.mp β.property) from IterDomain.val_injective rfl,
      map_smul, norm_smul]; ring
/-- Inclusion `(x : A)` is contractive with respect to the weighted graph norm. -/
theorem IterDomain.norm_val_le {D : CommutingClosedStarDerivations A d}
    (x : D.IterDomain α) : ‖(x : A)‖ ≤ ‖x‖ := by
  rw [IterDomain.norm_def]; refine (Finset.single_le_sum (f := fun β : ↑(Finset.Iic α) ↦
    (multiBinom α β.val : ℝ) * ‖D.apply β.val (x.restrict (Finset.mem_Iic.mp β.property))‖)
    (fun _ _ ↦ by positivity) (Finset.mem_univ ⟨0, Finset.mem_Iic.mpr bot_le⟩)).trans' ?_
  simp [D.apply_zero]
/-- Evaluation `D.apply β (x.restrict hβ)` is controlled by the weighted graph norm. -/
theorem IterDomain.norm_apply_le {D : CommutingClosedStarDerivations A d}
    (x : D.IterDomain α) {β : Fin d → ℕ} (hβ : β ≤ α) :
    ‖D.apply β (x.restrict hβ)‖ ≤ ‖x‖ := by
  have h1 : (1 : ℝ) ≤ (multiBinom α β : ℝ) := by
    exact_mod_cast Nat.succ_le_of_lt (multiBinom_pos hβ)
  rw [IterDomain.norm_def]; refine (le_mul_of_one_le_left (norm_nonneg _) h1).trans ?_
  exact Finset.single_le_sum (f := fun γ : ↑(Finset.Iic α) ↦
    (multiBinom α γ.val : ℝ) * ‖D.apply γ.val (x.restrict (Finset.mem_Iic.mp γ.property))‖)
    (fun _ _ ↦ by positivity) (Finset.mem_univ ⟨β, Finset.mem_Iic.mpr hβ⟩)
/-- Continuity of the canonical inclusion `D.IterDomain α → A`. -/
theorem IterDomain.continuous_val (D : CommutingClosedStarDerivations A d) (α : Fin d → ℕ) :
    Continuous (fun x : D.IterDomain α ↦ (x : A)) :=
  AddMonoidHomClass.continuous_of_bound (D.valStarAlgHom α) 1 fun x ↦ by
    rw [one_mul, valStarAlgHom_apply]; exact IterDomain.norm_val_le x
/-- Continuity of `x ↦ D.apply β (x.restrict hβ)` on `D.IterDomain α`. -/
theorem IterDomain.continuous_apply (D : CommutingClosedStarDerivations A d)
    {α β : Fin d → ℕ} (hβ : β ≤ α) :
    Continuous (fun x : D.IterDomain α ↦ D.apply β (x.restrict hβ)) :=
  AddMonoidHomClass.continuous_of_bound
    ({ toFun := fun x ↦ D.apply β (x.restrict hβ),
       map_add' := fun x y ↦ by rw [show (x + y).restrict hβ = x.restrict hβ + y.restrict hβ from
         IterDomain.val_injective rfl, map_add],
       map_smul' := fun c x ↦ by rw [show (c • x).restrict hβ = c • x.restrict hβ from
         IterDomain.val_injective rfl, map_smul]; rfl } : D.IterDomain α →ₗ[ℂ] A)
    1 fun x ↦ by rw [one_mul]; exact IterDomain.norm_apply_le x hβ
/-- Continuity of the star involution on `D.IterDomain α`. -/
instance instContinuousStarIterDomain [ContinuousStar A] : ContinuousStar (D.IterDomain α) :=
  embContinuousStar
    (fun x : D.IterDomain α ↦ WithLp.toLp 1 fun β : ↑(Finset.Iic α) ↦
      ((multiBinom α β.val : ℕ) : ℂ) • D.apply β.val (x.restrict (Finset.mem_Iic.mp β.property)))
    (fun _ _ ↦ rfl) (fun p ↦ WithLp.toLp 1 fun β ↦ star (WithLp.ofLp p β))
    ((PiLp.continuous_toLp 1 (fun _ : ↑(Finset.Iic α) ↦ A)).comp (continuous_pi fun β ↦
      continuous_star.comp ((continuous_apply β).comp
        (PiLp.continuous_ofLp 1 (fun _ : ↑(Finset.Iic α) ↦ A)))))
    (funext fun x ↦ WithLp.ofLp_injective (p := 1) (funext fun β ↦ by
      change ((multiBinom α β.val : ℕ) : ℂ) • D.apply β.val _ =
        star (((multiBinom α β.val : ℕ) : ℂ) • D.apply β.val _)
      rw [show (star x : D.IterDomain α).restrict (Finset.mem_Iic.mp β.property) =
          star (x.restrict (Finset.mem_Iic.mp β.property)) from IterDomain.val_injective rfl,
        D.apply_star, star_smul, star_natCast]))
/-- Isometric star involution on `D.IterDomain α` when `A` has `NormedStarGroup`. -/
instance instNormedStarGroupIterDomain [NormedStarGroup A] :
    NormedStarGroup (D.IterDomain α) where
  norm_star_le x := by
    rw [IterDomain.norm_def, IterDomain.norm_def]; refine (Finset.sum_congr rfl fun β _ ↦ ?_).le
    rw [show (star x : D.IterDomain α).restrict (Finset.mem_Iic.mp β.property) =
      star (x.restrict (Finset.mem_Iic.mp β.property)) from IterDomain.val_injective rfl,
      D.apply_star, norm_star]
/-- Completeness of `D.IterDomain α` whenever the ambient algebra `A` is complete. -/
instance instCompleteSpaceIterDomain [CompleteSpace A] : CompleteSpace (D.IterDomain α) := by
  let f : D.IterDomain α → PiLp 1 (fun _ : ↑(Finset.Iic α) ↦ A) := fun x ↦
    WithLp.toLp 1 fun β : ↑(Finset.Iic α) ↦
      ((multiBinom α β.val : ℕ) : ℂ) • D.apply β.val (x.restrict (Finset.mem_Iic.mp β.property))
  let unscale : PiLp 1 (fun _ : ↑(Finset.Iic α) ↦ A) → (↑(Finset.Iic α) → A) :=
    fun p β ↦ (((multiBinom α β.val : ℕ) : ℂ)⁻¹) • (WithLp.ofLp p β)
  have hunscale : Continuous unscale := continuous_pi fun β ↦ continuous_const.smul
    ((continuous_apply β).comp (PiLp.continuous_ofLp 1 (fun _ : ↑(Finset.Iic α) ↦ A)))
  have hbnz : ∀ γ : ↑(Finset.Iic α), ((multiBinom α γ.val : ℕ) : ℂ) ≠ 0 :=
    fun γ ↦ Nat.cast_ne_zero.mpr (multiBinom_pos (Finset.mem_Iic.mp γ.property)).ne'
  let S : Set (↑(Finset.Iic α) → A) :=
    ⋂ (β : ↑(Finset.Iic α)) (j : Fin d) (_ : β.val j ≠ 0),
      (fun u : ↑(Finset.Iic α) → A ↦
        (u ⟨β.val - unitVec j, Finset.mem_Iic.mpr
          (fun k ↦ (Nat.sub_le _ _).trans (Finset.mem_Iic.mp β.property k))⟩, u β)) ⁻¹'
      (Set.range fun z : (D.deriv j).GraphDomain ↦ ((z : A), D.deriv j z))
  have hS_closed : IsClosed S := isClosed_iInter fun _ ↦ isClosed_iInter fun j ↦
    isClosed_iInter fun _ ↦ (D.deriv j).isClosed_graph.preimage
      ((continuous_apply _).prodMk (continuous_apply _))
  refine embCompleteSpace f (fun _ _ ↦ rfl) (hS_closed.preimage hunscale) ?_
  ext p; simp only [Set.mem_range, Set.mem_preimage, S, Set.mem_iInter]; constructor
  · rintro ⟨x, rfl⟩ β j hj
    have hu : ∀ γ : ↑(Finset.Iic α),
        unscale (f x) γ = D.apply γ.val (x.restrict (Finset.mem_Iic.mp γ.property)) := fun γ ↦ by
      simp [unscale, f, smul_smul, inv_mul_cancel₀ (hbnz γ)]
    have hβne : β.val ≠ 0 := Function.ne_iff.mpr ⟨j, hj⟩
    have hsub_le : β.val - unitVec j ≤ α :=
      fun k ↦ (Nat.sub_le _ _).trans (Finset.mem_Iic.mp β.property k)
    have hmem_j := ((D.multiMem_iff_of_ne_zero hβne).mp
      (D.multiMem_mono (Finset.mem_Iic.mp β.property) x.mem_domain) j hj).2
    refine ⟨⟨D.apply (β.val - unitVec j) (x.restrict hsub_le), hmem_j⟩, Prod.ext ?_ ?_⟩
    · change D.apply (β.val - unitVec j) (x.restrict hsub_le) = unscale (f x) _; rw [hu]
    · change (D.deriv j) ⟨D.apply (β.val - unitVec j) (x.restrict hsub_le), hmem_j⟩ =
        unscale (f x) β
      rw [hu, D.apply_eq_deriv_sub hβne (x.restrict (Finset.mem_Iic.mp β.property)) hj]
      exact congrArg (D.deriv j) (ClosedStarDerivation.GraphDomain.ext
        (D.apply_eq_of_val _ _ rfl rfl))
  · intro hp; set u : ↑(Finset.Iic α) → A := unscale p
    set a : A := u ⟨0, Finset.mem_Iic.mpr bot_le⟩
    have hind : ∀ (n : ℕ) (β : ↑(Finset.Iic α)), ∑ j, β.val j = n →
        D.multiMem β.val a ∧ D.multiRaw β.val a = u β := by
      intro n; induction n with
      | zero =>
        intro β hn; obtain rfl : β = ⟨0, Finset.mem_Iic.mpr bot_le⟩ :=
          Subtype.ext (sum_eq_zero_iff_pi.mp hn)
        exact ⟨D.multiMem_zero a, D.multiRaw_zero a⟩
      | succ n ih =>
        intro β hn; have hβne : β.val ≠ 0 := fun h ↦ by rw [h] at hn; simp at hn
        have mk_step : ∀ j (hj : β.val j ≠ 0), ∃ z : (D.deriv j).GraphDomain,
            (z : A) = D.multiRaw (β.val - unitVec j) a ∧ D.deriv j z = u β ∧
            D.multiMem (β.val - unitVec j) a := fun j hj ↦ by
          let β' : ↑(Finset.Iic α) := ⟨β.val - unitVec j,
            Finset.mem_Iic.mpr (fun k ↦ (Nat.sub_le _ _).trans (Finset.mem_Iic.mp β.property k))⟩
          have ih' := ih β' (by have := sum_sub_unitVec_add_one hj; dsimp only [β']; omega)
          obtain ⟨z, hz⟩ := hp β j hj
          exact ⟨z, (congrArg Prod.fst hz).trans ih'.2.symm, congrArg Prod.snd hz, ih'.1⟩
        have hmem : D.multiMem β.val a := (D.multiMem_iff_of_ne_zero hβne).mpr fun j hj ↦ by
          obtain ⟨z, hzx, _, hm'⟩ := mk_step j hj; exact ⟨hm', hzx ▸ z.mem_domain⟩
        obtain ⟨j₀, hj₀⟩ := Function.ne_iff.mp hβne; obtain ⟨z, hzx, hzy, _⟩ := mk_step j₀ hj₀
        exact ⟨hmem, (D.multiRaw_eq_deriv hβne hmem hj₀ z.mem_domain hzx.symm).trans hzy⟩
    have ha_mem : D.multiMem α a := (hind (∑ j, α j) ⟨α, Finset.mem_Iic.mpr le_rfl⟩ rfl).1
    refine ⟨⟨a, ha_mem⟩, WithLp.ofLp_injective (p := 1) (funext fun β ↦ ?_)⟩
    change ((multiBinom α β.val : ℕ) : ℂ) • D.apply β.val _ = WithLp.ofLp p β
    rw [show D.apply β.val
        ((⟨a, ha_mem⟩ : D.IterDomain α).restrict (Finset.mem_Iic.mp β.property)) =
      u β from (hind (∑ j, β.val j) β rfl).2]
    simp [u, unscale, smul_smul, mul_inv_cancel₀ (hbnz β)]
end IterNormed

section MultiOrderTheorem
private theorem apply_pow_growth_bound (D : CommutingClosedStarDerivations A d)
    {α : Fin d → ℕ} (a : D.IterDomain α) {ρ : ℝ} (hρ_gt : gelfandRadius (a : A) < ρ) :
    ∀ (k : ℕ) (β : Fin d → ℕ) (hβα : β ≤ α), ∑ j, β j = k →
      ∃ C ≥ 0, ∀ n : ℕ, ‖D.apply β (a.restrict hβα ^ n)‖ ≤ C * ((n : ℝ) + 1) ^ k * ρ ^ n := by
  have hρ_pos : 0 < ρ := (gelfandRadius_nonneg (a : A)).trans_lt hρ_gt
  obtain ⟨C₀, hC₀_pos, hC₀⟩ := norm_pow_le_mul_pow_of_gelfandRadius_lt (a : A) hρ_gt
  intro k; induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro β hβα hsum; rcases Nat.eq_zero_or_pos k with rfl | hk_pos
    · obtain rfl : β = 0 := sum_eq_zero_iff_pi.mp hsum
      exact ⟨C₀, hC₀_pos.le, fun n ↦ by simpa [D.apply_zero] using hC₀ n⟩
    · have hβne : β ≠ 0 := fun h ↦ by rw [h] at hsum; simp at hsum; omega
      set b : D.IterDomain β := a.restrict hβα
      let S := (Finset.Iic β).attach.erase ⟨0, Finset.mem_Iic.mpr bot_le⟩
      let R : ℕ → A := fun m ↦ ∑ γ ∈ S, (multiBinom β γ.val : ℂ) •
        (D.apply γ.val (b.restrict (Finset.mem_Iic.mp γ.property)) *
          D.apply (β - γ.val) ((b ^ m).restrict (fun _ ↦ Nat.sub_le _ _)))
      have hrec : ∀ m : ℕ, D.apply β (b ^ (m + 1)) = (a : A) * D.apply β (b ^ m) + R m := fun m ↦ by
        rw [pow_succ', D.leibniz,
          ← Finset.add_sum_erase _ _ (Finset.mem_attach _ ⟨0, Finset.mem_Iic.mpr bot_le⟩)]
        refine congrArg (· + R m) ?_
        rw [multiBinom_zero_right, Nat.cast_one, one_smul, D.apply_zero,
          D.apply_eq_of_val _ (b ^ m) (by ext; simp) rfl]; rfl
      have hduhamel : ∀ n : ℕ, D.apply β (b ^ n) =
          ∑ m ∈ Finset.range n, (a : A) ^ (n - 1 - m) * R m := fun n ↦ by
        induction n with
        | zero => simp [D.apply_one, hβne]
        | succ n ihn =>
          rw [hrec, ihn, Finset.mul_sum, Finset.sum_range_succ]
          refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun m hm ↦ ?_) (by simp)
          have hmn := Finset.mem_range.mp hm
          rw [← mul_assoc, ← pow_succ', show n - 1 - m + 1 = n + 1 - 1 - m by omega]
      have hR_bound : ∀ γ : ↑(Finset.Iic β), ∃ Cγ ≥ 0, γ.val ≠ 0 → ∀ m : ℕ,
          ‖D.apply (β - γ.val) ((b ^ m).restrict (fun _ ↦ Nat.sub_le _ _))‖ ≤
            Cγ * ((m : ℝ) + 1) ^ (k - 1) * ρ ^ m := fun γ ↦ by
        by_cases hγ0 : γ.val = 0
        · exact ⟨0, le_rfl, fun h ↦ absurd hγ0 h⟩
        · have hsum_add : ∑ j, (β - γ.val) j + ∑ j, γ.val j = ∑ j, β j := by
            rw [← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl fun j _ ↦ Nat.sub_add_cancel (Finset.mem_Iic.mp γ.property j)
          have hγ_pos : 0 < ∑ j, γ.val j := Nat.pos_of_ne_zero fun h ↦ hγ0 (sum_eq_zero_iff_pi.mp h)
          have hsubα : β - γ.val ≤ α := fun j ↦ (Nat.sub_le _ _).trans (hβα j)
          obtain ⟨Cγ, hCγ0, hCγ⟩ := ih (∑ j, (β - γ.val) j) (by omega) (β - γ.val) hsubα rfl
          refine ⟨Cγ, hCγ0, fun _ m ↦ ?_⟩
          rw [D.apply_eq_of_val _ (a.restrict hsubα ^ m) rfl (by simp [b])]
          exact (hCγ m).trans (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by linarith) (by omega)) hCγ0)
            (pow_nonneg hρ_pos.le m))
      classical choose Cγ hCγ0 hCγ using hR_bound
      let KR : ℝ := ∑ γ ∈ S, (multiBinom β γ.val : ℝ) *
        ‖D.apply γ.val (b.restrict (Finset.mem_Iic.mp γ.property))‖ * Cγ γ
      have hKR0 : 0 ≤ KR := Finset.sum_nonneg fun γ _ ↦ by have := hCγ0 γ; positivity
      have hR_le : ∀ m : ℕ, ‖R m‖ ≤ KR * ((m : ℝ) + 1) ^ (k - 1) * ρ ^ m := fun m ↦ by
        refine (norm_sum_le _ _).trans ?_; dsimp only [KR]; rw [Finset.sum_mul, Finset.sum_mul]
        refine Finset.sum_le_sum fun γ hγ ↦ ?_
        have hγne : γ.val ≠ 0 := fun h0 ↦ (Finset.mem_erase.mp hγ).1 (Subtype.ext h0)
        rw [norm_smul, Complex.norm_natCast]
        exact (mul_le_mul_of_nonneg_left ((norm_mul_le _ _).trans
          (mul_le_mul_of_nonneg_left (hCγ γ hγne m) (norm_nonneg _)))
          (Nat.cast_nonneg _)).trans_eq (by ring)
      refine ⟨C₀ * KR * ρ⁻¹, by positivity, fun n ↦ ?_⟩; rcases n with _ | n
      · rw [pow_zero, D.apply_one, ite_eq_right_iff.mpr fun h ↦ absurd h hβne, norm_zero]
        positivity
      · rw [hduhamel]
        have hsum_bd : ‖∑ m ∈ Finset.range (n + 1), (a : A) ^ (n + 1 - 1 - m) * R m‖ ≤
            ∑ _m ∈ Finset.range (n + 1),
              C₀ * KR * (((n + 1 : ℕ) : ℝ) + 1) ^ (k - 1) * ρ ^ n := by
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun m hm ↦ ?_)
          have hmn : m ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
          have hm_le : (m : ℝ) ≤ n := Nat.cast_le.mpr hmn
          have hpow : ((m : ℝ) + 1) ^ (k - 1) ≤ (((n + 1 : ℕ) : ℝ) + 1) ^ (k - 1) :=
            pow_le_pow_left₀ (by positivity) (by push_cast; linarith) _
          rw [Nat.add_sub_cancel]
          refine ((norm_mul_le _ _).trans (mul_le_mul (hC₀ _) (hR_le m) (norm_nonneg _)
            (by positivity))).trans ?_
          rw [show (C₀ * ρ ^ (n - m)) * (KR * ((m : ℝ) + 1) ^ (k - 1) * ρ ^ m) =
              C₀ * KR * ((m : ℝ) + 1) ^ (k - 1) * (ρ ^ (n - m) * ρ ^ m) by ring,
            ← pow_add, Nat.sub_add_cancel hmn]
          have := hC₀_pos.le; have := pow_nonneg hρ_pos.le n; gcongr
        refine hsum_bd.trans ?_; rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        have hnn : 0 ≤ C₀ * KR * (((n + 1 : ℕ) : ℝ) + 1) ^ (k - 1) * ρ ^ n := by positivity
        refine (mul_le_mul_of_nonneg_right
          (le_add_of_nonneg_right zero_le_one : ((n + 1 : ℕ) : ℝ) ≤ (((n + 1 : ℕ) : ℝ) + 1))
          hnn).trans_eq ?_
        conv_rhs => rw [(Nat.sub_add_cancel hk_pos).symm, pow_succ, pow_succ]
        field_simp [hρ_pos.ne']
/-- Under completeness of `A`, `D.IterDomain α` has the same Gelfand spectral radius as `A`. -/
theorem gelfandRadius_coe [CompleteSpace A] {α : Fin d → ℕ} (a : D.IterDomain α) :
    gelfandRadius (a : A) = gelfandRadius a := by
  refine le_antisymm (gelfandRadius_map_le_of_algHom (D.valStarAlgHom α).toAlgHom a)
    (le_of_forall_gt_imp_ge_of_dense fun r hr ↦ ?_)
  obtain ⟨ρ, hρ_gt, hρ_lt⟩ := exists_between hr
  have hρ_pos : 0 < ρ := (gelfandRadius_nonneg (a : A)).trans_lt hρ_gt
  have hbd : ∀ β : ↑(Finset.Iic α), ∃ Kβ ≥ 0, ∀ n : ℕ,
      ‖D.apply β.val (a.restrict (Finset.mem_Iic.mp β.property) ^ n)‖ ≤ Kβ * r ^ n := fun β ↦ by
    obtain ⟨Cβ, hCβ0, hCβ⟩ :=
      D.apply_pow_growth_bound a hρ_gt (∑ j, β.val j) β.val (Finset.mem_Iic.mp β.property) rfl
    obtain ⟨Mβ, hMβ0, hMβ⟩ :=
      ClosedStarDerivation.exists_bound_add_one_pow_mul_pow_ratio (∑ j, β.val j) hρ_pos hρ_lt
    exact ⟨Cβ * Mβ, mul_nonneg hCβ0 hMβ0, fun n ↦
      (hCβ n).trans (by simpa [mul_assoc] using mul_le_mul_of_nonneg_left (hMβ n) hCβ0)⟩
  classical choose Kβ _ hKβ using hbd
  refine gelfandRadius_le_of_bound (C := ∑ β : ↑(Finset.Iic α), (multiBinom α β.val : ℝ) * Kβ β)
    ((gelfandRadius_nonneg (a : A)).trans hr.le) fun n ↦ ?_
  rw [IterDomain.norm_def, Finset.sum_mul]; refine Finset.sum_le_sum fun β _ ↦ ?_
  rw [show (a ^ n : D.IterDomain α).restrict (Finset.mem_Iic.mp β.property) =
    a.restrict (Finset.mem_Iic.mp β.property) ^ n from rfl]
  exact (mul_le_mul_of_nonneg_left (hKβ β n) (Nat.cast_nonneg _)).trans_eq (by ring)
/-- Under completeness of `A`, `D.valStarAlgHom α` preserves complex spectral radii. -/
theorem spectralRadius_coe [CompleteSpace A] {α : Fin d → ℕ} (a : D.IterDomain α) :
    spectralRadius ℂ (a : A) = spectralRadius ℂ a :=
  spectralRadius_of_gelfandRadius_eq (D.valStarAlgHom α).toAlgHom D.gelfandRadius_coe a
/-- Inverse-closedness of `D.IterDomain α` in a symmetric unital complex Banach `⋆`-algebra `A`. -/
theorem isUnit_coe_iff [CompleteSpace A] [IsSymmetricStarAlgebra A] {α : Fin d → ℕ}
    (a : D.IterDomain α) : IsUnit (a : A) ↔ IsUnit a :=
  isUnit_iff_of_spectralRadius_eq (D.valStarAlgHom α) D.spectralRadius_coe a
/-- Spectral permanence `spectrum ℂ (a : A) = spectrum ℂ a` for `D.IterDomain α` when `A` is a
symmetric unital complex Banach `⋆`-algebra. -/
theorem spectrum_coe_eq [CompleteSpace A] [IsSymmetricStarAlgebra A] {α : Fin d → ℕ}
    (a : D.IterDomain α) : spectrum ℂ (a : A) = spectrum ℂ a :=
  spectrum_map_eq_of_spectralRadius_le (D.valStarAlgHom α)
    (fun h _ ↦ (D.spectralRadius_coe h).symm.le) a
/-- Inherited symmetry of `D.IterDomain α` when `A` is a symmetric unital complex Banach
`⋆`-algebra. -/
instance instIsSymmetricStarAlgebraIterDomain [CompleteSpace A] [IsSymmetricStarAlgebra A]
    {α : Fin d → ℕ} : IsSymmetricStarAlgebra (D.IterDomain α) :=
  isSymmetricStarAlgebra_of_spectralRadius_le (D.valStarAlgHom α)
    (fun h _ ↦ (D.spectralRadius_coe h).symm.le)
/-- Explicit higher-order domain stability under inversion: `(u : A) ∈ D.domain α` implies
`(u⁻¹ : A) ∈ D.domain α`. -/
theorem inv_mem_domain [CompleteSpace A] [IsSymmetricStarAlgebra A] {α : Fin d → ℕ}
    {u : Aˣ} (hu : (u : A) ∈ D.domain α) : ((u⁻¹ : Aˣ) : A) ∈ D.domain α :=
  inv_mem_of_isUnit_iff (IterDomain.val : D.IterDomain α → A) rfl (fun _ _ ↦ rfl)
    (· ∈ D.domain α) IterDomain.mem_domain
    ⟨⟨(u : A), hu⟩, rfl, (D.isUnit_coe_iff ⟨(u : A), hu⟩).mp u.isUnit⟩
end MultiOrderTheorem
end Core
end CommutingClosedStarDerivations

/-! ### Positive and sharpness witnesses -/

section Witnesses
open scoped Matrix.Norms.L2Operator
private theorem diagonal_skew_adjoint (d : Fin 2 → ℂ) (hd : ∀ i, star (d i) = -d i) :
    star (Matrix.diagonal d) = -Matrix.diagonal d := by
  ext i j; by_cases hij : i = j <;> simp [hij, Ne.symm, hd]
/-- Concrete nontrivial closed `⋆`-derivation on `Matrix (Fin 2) (Fin 2) ℂ` given by the
commutator with `diagonal ![0, Complex.I]`. -/
noncomputable def diagCommutatorDerivation : ClosedStarDerivation (Matrix (Fin 2) (Fin 2) ℂ) :=
  ClosedStarDerivation.ofSkewAdjointCommutator (Matrix.diagonal ![0, Complex.I])
    (diagonal_skew_adjoint ![0, Complex.I] fun i ↦ by fin_cases i <;> simp)
@[simp] theorem diagCommutatorDerivation_domain : diagCommutatorDerivation.domain = ⊤ := by
  unfold diagCommutatorDerivation; rfl
@[simp] theorem diagCommutatorDerivation_apply (x : diagCommutatorDerivation.GraphDomain) :
    diagCommutatorDerivation x =
      Matrix.diagonal ![0, Complex.I] * (x : Matrix (Fin 2) (Fin 2) ℂ) -
        (x : Matrix (Fin 2) (Fin 2) ℂ) * Matrix.diagonal ![0, Complex.I] := by
  rw [ClosedStarDerivation.coe_apply]; unfold diagCommutatorDerivation; rfl
/-- **Positive `d = 1` witness**: `diagCommutatorDerivation` is nontrivial and its graph domain
is symmetric and inverse-closed in `Matrix (Fin 2) (Fin 2) ℂ`. -/
theorem diagCommutatorDerivation_witness :
    diagCommutatorDerivation ⟨Matrix.of ![![0, (1 : ℂ)], ![0, 0]], by simp⟩ ≠ 0 ∧
    IsSymmetricStarAlgebra diagCommutatorDerivation.GraphDomain ∧
    ∀ a : diagCommutatorDerivation.GraphDomain,
      IsUnit (a : Matrix (Fin 2) (Fin 2) ℂ) ↔ IsUnit a := by
  refine ⟨fun h ↦ ?_, inferInstance, fun a ↦ diagCommutatorDerivation.isUnit_coe_iff a⟩
  rw [diagCommutatorDerivation_apply] at h
  have h01 := congrFun (congrFun h 0) 1; simp [Matrix.vecMul] at h01
/-- Concrete pair of distinct commuting closed `⋆`-derivations on `Matrix (Fin 2) (Fin 2) ℂ`
induced by `diagonal ![0, Complex.I]` and `diagonal ![Complex.I, 0]`. -/
noncomputable def diagCommutatorDerivationsTwo :
    CommutingClosedStarDerivations (Matrix (Fin 2) (Fin 2) ℂ) 2 :=
  CommutingClosedStarDerivations.ofCommutingSkewAdjoint
    ![Matrix.diagonal ![0, Complex.I], Matrix.diagonal ![Complex.I, 0]]
    (fun j ↦ by fin_cases j <;> exact diagonal_skew_adjoint _ fun i ↦ by fin_cases i <;> simp)
    (fun i j ↦ by fin_cases i <;> fin_cases j <;> ext r s <;> fin_cases r <;> fin_cases s <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two])
@[simp] theorem diagCommutatorDerivationsTwo_domain (j : Fin 2) :
    (diagCommutatorDerivationsTwo.deriv j).domain = ⊤ := by
  unfold diagCommutatorDerivationsTwo; rfl
@[simp] theorem diagCommutatorDerivationsTwo_deriv_apply (j : Fin 2)
    (x : (diagCommutatorDerivationsTwo.deriv j).GraphDomain) :
    (diagCommutatorDerivationsTwo.deriv j) x =
      (![Matrix.diagonal ![0, Complex.I], Matrix.diagonal ![Complex.I, 0]] j) *
        (x : Matrix (Fin 2) (Fin 2) ℂ) -
      (x : Matrix (Fin 2) (Fin 2) ℂ) *
        (![Matrix.diagonal ![0, Complex.I], Matrix.diagonal ![Complex.I, 0]] j) := by
  rw [ClosedStarDerivation.coe_apply]; unfold diagCommutatorDerivationsTwo; rfl
/-- **Positive `d = 2` witness**: `diagCommutatorDerivationsTwo` has distinct constituent
derivations and its `(1, 1)`-iterated domain is symmetric and inverse-closed. -/
theorem diagCommutatorDerivationsTwo_witness :
    (diagCommutatorDerivationsTwo.deriv 0) ⟨Matrix.of ![![0, (1 : ℂ)], ![0, 0]], by simp⟩ ≠
    (diagCommutatorDerivationsTwo.deriv 1) ⟨Matrix.of ![![0, (1 : ℂ)], ![0, 0]], by simp⟩ ∧
    IsSymmetricStarAlgebra (diagCommutatorDerivationsTwo.IterDomain ![1, 1]) ∧
    ∀ a : diagCommutatorDerivationsTwo.IterDomain ![1, 1],
      IsUnit (a : Matrix (Fin 2) (Fin 2) ℂ) ↔ IsUnit a := by
  refine ⟨fun h ↦ ?_, inferInstance, fun a ↦ diagCommutatorDerivationsTwo.isUnit_coe_iff a⟩
  rw [diagCommutatorDerivationsTwo_deriv_apply, diagCommutatorDerivationsTwo_deriv_apply] at h
  have h01 := congrFun (congrFun h 0) 1; simp [Matrix.vecMul, Complex.ext_iff] at h01
  norm_num at h01
/-- **Sharpness counterexample**: ambient symmetry of `A` cannot be omitted, as
`(zeroDerivation SwapComplexProd).GraphDomain` fails to be symmetric. -/
theorem swapComplexProd_zeroDerivation_not_isSymmetric :
    ¬ IsSymmetricStarAlgebra
        (ClosedStarDerivation.zeroDerivation SwapComplexProd).GraphDomain := by
  intro hsym; apply SwapComplexProd.not_isSymmetricStarAlgebra
  rw [isSymmetricStarAlgebra_iff_forall_isUnit_one_add_star_mul_self]; intro a
  let x : (ClosedStarDerivation.zeroDerivation SwapComplexProd).GraphDomain := ⟨a, by simp⟩
  simpa [x] using (isUnit_one_add_star_mul_self x).map
    (ClosedStarDerivation.zeroDerivation SwapComplexProd).valStarAlgHom
end Witnesses

end StarAlgebra
