/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Analysis.Calculus.Deriv.Polynomial
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import TauCeti.Analysis.Complex.HolomorphicFunctions.Basic

import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Topology.Baire.CompleteMetrizable
import Mathlib.Topology.ContinuousMap.SecondCountableSpace
import Mathlib.Topology.Metrizable.ContinuousMap
import TauCeti.Topology.Sets.Opens

/-!
# Fréchet Algebra of Entire Functions, Polynomial Density, and Basic Operators

This module develops Wave 1 of the theory of continuous linear operators on the Fréchet algebra
$H(\mathbb{C}) = \mathrm{TauCeti.holomorphicFunctions}\ (\top : \mathrm{Opens}\ \mathbb{C})$ of
entire functions endowed with the compact-open topology:

1. **Whole-plane holomorphic functions and closed-disc seminorm criterion**:
   `TauCeti.HolomorphicFunctions.ofEntire`, whole-plane extensionality (`entire_ext`), global
   differentiability and algebraic evaluation laws for `extend`, characterization of compact-open
   convergence via locally uniform convergence (`tendsto_entire_iff_tendstoLocallyUniformly`) and
   uniform convergence on closed discs (`tendsto_entire_iff_forall_closedBall`,
   `tendsto_atTop_entire_iff_forall_closedBall`), and the closed-disc seminorm criterion for
   continuity of linear maps (`continuous_linearMap_of_closedBall_bound`).
2. **Complex polynomials and density**:
   the injective $\mathbb{C}$-algebra homomorphism `ofPoly : Polynomial ℂ →ₐ[ℂ] H(ℂ)`, its range
   subalgebra `polySubalgebra`, and density of `polySubalgebra` in $H(\mathbb{C})$
   (`dense_polySubalgebra`) via global convergence of Taylor partial sums at $0$.
3. **Affine composition operators and translations**:
   the continuous linear affine composition operators `compAffineOp lam b` ($f \mapsto (z \mapsto
   f(\lambda z + b))$), composition and power laws (`compAffineOp_comp`, `compAffineOp_pow`) via
   the geometric shift `geomShift lam b n`, and translation operators `translationOp a`.
4. **Differentiation, translation commutation, and exponential eigenfunctions**:
   the translation-commutation predicate `CommutesWithTranslations`, the continuous linear
   differentiation operator `derivOp`, its action on polynomials and exponentials `expFun a`
   ($z \mapsto \exp(a z)$), the commutation law
   `derivOp.comp (compAffineOp lam b) = lam • ((compAffineOp lam b).comp derivOp)` and its
   iterates, and sharp positive/negative translation-commutativity witnesses.

## Main declarations

* `TauCeti.HolomorphicFunctions.ofEntire`, `TauCeti.HolomorphicFunctions.entire_ext`,
  `TauCeti.HolomorphicFunctions.differentiable_extend`,
  `TauCeti.HolomorphicFunctions.tendsto_entire_iff_tendstoLocallyUniformly`,
  `TauCeti.HolomorphicFunctions.tendsto_atTop_entire_iff_forall_closedBall`,
  `TauCeti.HolomorphicFunctions.continuous_linearMap_of_closedBall_bound`:
  whole-plane API and seminorm continuity criterion on $H(\mathbb{C})$.
* `TauCeti.HolomorphicFunctions.ofPoly`, `TauCeti.HolomorphicFunctions.polySubalgebra`,
  `TauCeti.HolomorphicFunctions.dense_polySubalgebra`:
  complex polynomial embedding and compact-open density in $H(\mathbb{C})$.
* `TauCeti.HolomorphicFunctions.compAffineOp`, `TauCeti.HolomorphicFunctions.geomShift`,
  `TauCeti.HolomorphicFunctions.translationOp`,
  `TauCeti.HolomorphicFunctions.CommutesWithTranslations`:
  affine composition operators, geometric shifts, translations, and commutation predicate.
* `TauCeti.HolomorphicFunctions.derivOp`, `TauCeti.HolomorphicFunctions.expFun`,
  `TauCeti.HolomorphicFunctions.derivOp_commutesWithTranslations`,
  `TauCeti.HolomorphicFunctions.commutesWithTranslations_compAffineOp_iff`:
  differentiation, exponential eigenfunctions, and positive/negative translation-commutativity
  witnesses.

## References

* Alex Myers, Muhammadyusuf Odinaev, David Walmsley, *Two Families of Hypercyclic
  Non-Convolution Operators*, arXiv:2011.14208 (2020) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Metric Set TopologicalSpace Topology
open scoped ENNReal NNReal Uniformity

namespace TauCeti.HolomorphicFunctions

/-! ### Section 1: Whole-Plane Holomorphic Functions and Compact-Open Topology -/

section EntireSpace

/-- Embed an entire function `g : ℂ → ℂ` into `TauCeti.holomorphicFunctions (⊤ : Opens ℂ)`. -/
noncomputable def ofEntire (g : ℂ → ℂ) (hg : Differentiable ℂ g) :
    holomorphicFunctions (⊤ : Opens ℂ) :=
  of ⊤ g hg.differentiableOn

/-- Definitional unfolding of `TauCeti.HolomorphicFunctions.ofEntire`. -/
theorem ofEntire_def (g : ℂ → ℂ) (hg : Differentiable ℂ g) :
    ofEntire g hg = of ⊤ g hg.differentiableOn :=
  rfl

/-- Pointwise evaluation of `TauCeti.HolomorphicFunctions.ofEntire g hg` on `↥(⊤ : Opens ℂ)`. -/
@[simp, grind =]
theorem ofEntire_apply (g : ℂ → ℂ) (hg : Differentiable ℂ g) (z : (⊤ : Opens ℂ)) :
    (ofEntire g hg).val z = g z := by
  rw [ofEntire_def, of_apply]

/-- Extensionality on `TauCeti.holomorphicFunctions (⊤ : Opens ℂ)` in terms of `extend`. -/
@[ext]
theorem entire_ext {f g : holomorphicFunctions (⊤ : Opens ℂ)}
    (h : ∀ z : ℂ, extend f z = extend g z) : f = g := by
  apply Subtype.ext
  ext z
  simpa only [extend_apply] using h z

/-- Every `f : TauCeti.holomorphicFunctions (⊤ : Opens ℂ)` has globally differentiable zero
extension `extend f : ℂ → ℂ`. -/
@[fun_prop]
theorem differentiable_extend (f : holomorphicFunctions (⊤ : Opens ℂ)) :
    Differentiable ℂ (extend f) :=
  differentiableOn_univ.mp (differentiableOn_extend f)

/-- Evaluating `extend` on `ofEntire g hg` recovers `g` everywhere on `ℂ`. -/
@[simp, grind =]
theorem extend_ofEntire (g : ℂ → ℂ) (hg : Differentiable ℂ g) (z : ℂ) :
    extend (ofEntire g hg) z = g z := by
  simpa only [ofEntire_apply] using
    extend_apply (ofEntire g hg) ⟨z, Opens.mem_top z⟩

/-- Injectivity of `TauCeti.HolomorphicFunctions.ofEntire`. -/
theorem ofEntire_inj {g₁ g₂ : ℂ → ℂ} {hg₁ : Differentiable ℂ g₁} {hg₂ : Differentiable ℂ g₂} :
    ofEntire g₁ hg₁ = ofEntire g₂ hg₂ ↔ g₁ = g₂ := by
  constructor
  · intro h
    funext z
    have hz := congrArg (fun f ↦ extend f z) h
    simpa only [extend_ofEntire] using hz
  · intro h
    subst h
    rfl

/-- Recovering an entire function from its global extension `extend f` leaves it unchanged. -/
@[simp]
theorem ofEntire_extend (f : holomorphicFunctions (⊤ : Opens ℂ)) :
    ofEntire (extend f) (differentiable_extend f) = f := by
  ext z
  simp

/-- Evaluating `extend` on `1` returns `1`. -/
@[simp, grind =]
theorem extend_one (z : ℂ) : extend (1 : holomorphicFunctions (⊤ : Opens ℂ)) z = 1 := by
  simpa only [Subalgebra.coe_one, one_apply] using
    extend_apply (1 : holomorphicFunctions (⊤ : Opens ℂ)) ⟨z, Opens.mem_top z⟩

/-- Evaluating `extend` distributes over addition. -/
@[simp, grind =]
theorem extend_add (f g : holomorphicFunctions (⊤ : Opens ℂ)) (z : ℂ) :
    extend (f + g) z = extend f z + extend g z := by
  calc
    extend (f + g) z = (f + g).val ⟨z, Opens.mem_top z⟩ := extend_apply (f + g) ⟨z, Opens.mem_top z⟩
    _ = f.val ⟨z, Opens.mem_top z⟩ + g.val ⟨z, Opens.mem_top z⟩ := rfl
    _ = extend f z + extend g z := by simp only [← extend_apply]

/-- Evaluating `extend` distributes over negation. -/
@[simp, grind =]
theorem extend_neg (f : holomorphicFunctions (⊤ : Opens ℂ)) (z : ℂ) :
    extend (-f) z = -extend f z := by
  calc
    extend (-f) z = (-f).val ⟨z, Opens.mem_top z⟩ := extend_apply (-f) ⟨z, Opens.mem_top z⟩
    _ = -f.val ⟨z, Opens.mem_top z⟩ := rfl
    _ = -extend f z := by rw [← extend_apply]

/-- Evaluating `extend` distributes over subtraction. -/
@[simp, grind =]
theorem extend_sub (f g : holomorphicFunctions (⊤ : Opens ℂ)) (z : ℂ) :
    extend (f - g) z = extend f z - extend g z := by
  rw [sub_eq_add_neg, extend_add, extend_neg, ← sub_eq_add_neg]

/-- Evaluating `extend` distributes over multiplication. -/
@[simp, grind =]
theorem extend_mul (f g : holomorphicFunctions (⊤ : Opens ℂ)) (z : ℂ) :
    extend (f * g) z = extend f z * extend g z := by
  calc
    extend (f * g) z = (f * g).val ⟨z, Opens.mem_top z⟩ := extend_apply (f * g) ⟨z, Opens.mem_top z⟩
    _ = f.val ⟨z, Opens.mem_top z⟩ * g.val ⟨z, Opens.mem_top z⟩ := rfl
    _ = extend f z * extend g z := by simp only [← extend_apply]

/-- Evaluating `extend` distributes over scalar multiplication. -/
@[simp, grind =]
theorem extend_smul (c : ℂ) (f : holomorphicFunctions (⊤ : Opens ℂ)) (z : ℂ) :
    extend (c • f) z = c * extend f z := by
  calc
    extend (c • f) z = (c • f).val ⟨z, Opens.mem_top z⟩ :=
      extend_apply (c • f) ⟨z, Opens.mem_top z⟩
    _ = c * f.val ⟨z, Opens.mem_top z⟩ := rfl
    _ = c * extend f z := by rw [← extend_apply]

/-- Evaluating `extend` distributes over natural-number powers. -/
@[simp, grind =]
theorem extend_pow (f : holomorphicFunctions (⊤ : Opens ℂ)) (n : ℕ) (z : ℂ) :
    extend (f ^ n) z = extend f z ^ n := by
  induction n with
  | zero => simp [pow_zero]
  | succ n ih => simp [pow_succ, ih]

/-- Evaluating `extend` on a natural-number cast returns `(n : ℂ)`. -/
@[simp, grind =]
theorem extend_natCast (n : ℕ) (z : ℂ) :
    extend (n : holomorphicFunctions (⊤ : Opens ℂ)) z = (n : ℂ) := by
  induction n with
  | zero => simp
  | succ n ih => simp [Nat.cast_add, ih]

/-- Evaluating `extend` on an integer cast returns `(n : ℂ)`. -/
@[simp, grind =]
theorem extend_intCast (n : ℤ) (z : ℂ) :
    extend (n : holomorphicFunctions (⊤ : Opens ℂ)) z = (n : ℂ) := by
  cases n with
  | ofNat n => simp
  | negSucc n => simp [Int.negSucc_eq]

/-- Evaluating `extend` on `algebraMap ℂ H(ℂ) c` returns `c`. -/
@[simp, grind =]
theorem extend_algebraMap (c : ℂ) (z : ℂ) :
    extend (algebraMap ℂ (holomorphicFunctions (⊤ : Opens ℂ)) c) z = c := by
  rw [Algebra.algebraMap_eq_smul_one, extend_smul, extend_one, mul_one]

/-- Evaluating `extend` distributes over finite sums. -/
@[simp]
theorem extend_sum {ι : Type*} (s : Finset ι) (f : ι → holomorphicFunctions (⊤ : Opens ℂ))
    (z : ℂ) :
    extend (∑ i ∈ s, f i) z = ∑ i ∈ s, extend (f i) z := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert a s ha ih => simp [Finset.sum_insert ha, ih]

/-- `TauCeti.holomorphicFunctions (⊤ : Opens ℂ)` is second-countable. -/
theorem secondCountableTopology_entire :
    SecondCountableTopology (holomorphicFunctions (⊤ : Opens ℂ)) := by
  have : LocallyCompactSpace (⊤ : Opens ℂ) := (⊤ : Opens ℂ).isOpen.locallyCompactSpace
  exact inferInstanceAs
    (SecondCountableTopology (holomorphicFunctions (⊤ : Opens ℂ) : Set C((⊤ : Opens ℂ), ℂ)))

/-- `TauCeti.holomorphicFunctions (⊤ : Opens ℂ)` is a Baire space. -/
theorem baireSpace_entire :
    BaireSpace (holomorphicFunctions (⊤ : Opens ℂ)) := by
  have : LocallyCompactSpace (⊤ : Opens ℂ) := (⊤ : Opens ℂ).isOpen.locallyCompactSpace
  have : (𝓤 (holomorphicFunctions (⊤ : Opens ℂ))).IsCountablyGenerated :=
    inferInstanceAs
      ((𝓤 (holomorphicFunctions (⊤ : Opens ℂ) : Set C((⊤ : Opens ℂ), ℂ))).IsCountablyGenerated)
  infer_instance

/-- Convergence in `TauCeti.holomorphicFunctions (⊤ : Opens ℂ)` is equivalent to locally uniform
convergence on `ℂ`. -/
theorem tendsto_entire_iff_tendstoLocallyUniformly {ι : Type*} {p : Filter ι}
    {F : ι → holomorphicFunctions (⊤ : Opens ℂ)} {f : holomorphicFunctions (⊤ : Opens ℂ)} :
    Tendsto F p (𝓝 f) ↔ TendstoLocallyUniformly (fun i ↦ extend (F i)) (extend f) p := by
  rw [tendsto_iff_tendstoLocallyUniformlyOn, Opens.coe_top, tendstoLocallyUniformlyOn_univ]

/-- Convergence in `TauCeti.holomorphicFunctions (⊤ : Opens ℂ)` is equivalent to uniform
convergence on every closed disc `Metric.closedBall (0 : ℂ) R` (`0 ≤ R`). -/
theorem tendsto_entire_iff_forall_closedBall {ι : Type*} {p : Filter ι}
    {F : ι → holomorphicFunctions (⊤ : Opens ℂ)} {f : holomorphicFunctions (⊤ : Opens ℂ)} :
    Tendsto F p (𝓝 f) ↔
      ∀ R : ℝ, 0 ≤ R →
        TendstoUniformlyOn (fun i ↦ extend (F i)) (extend f) p (Metric.closedBall 0 R) := by
  rw [tendsto_entire_iff_tendstoLocallyUniformly, tendstoLocallyUniformly_iff_forall_isCompact]
  constructor
  · intro h R _
    exact h (Metric.closedBall 0 R) (isCompact_closedBall 0 R)
  · intro h K hK
    obtain ⟨R, hKR⟩ := hK.isBounded.subset_closedBall (0 : ℂ)
    exact (h (max R 0) (le_max_right R 0)).mono
      (hKR.trans (Metric.closedBall_subset_closedBall (le_max_left R 0)))

/-- Sequential convergence in `TauCeti.holomorphicFunctions (⊤ : Opens ℂ)` is equivalent to
uniform convergence on every closed disc `Metric.closedBall (0 : ℂ) R` (`0 ≤ R`). -/
theorem tendsto_atTop_entire_iff_forall_closedBall
    {F : ℕ → holomorphicFunctions (⊤ : Opens ℂ)} {f : holomorphicFunctions (⊤ : Opens ℂ)} :
    Tendsto F atTop (𝓝 f) ↔
      ∀ R : ℝ, 0 ≤ R → ∀ ε : ℝ, 0 < ε →
        ∃ N : ℕ, ∀ n ≥ N, ∀ z ∈ Metric.closedBall (0 : ℂ) R,
          ‖extend (F n) z - extend f z‖ < ε := by
  rw [tendsto_entire_iff_forall_closedBall]
  refine forall₂_congr fun R _ ↦ ?_
  rw [Metric.tendstoUniformlyOn_iff]
  simp only [Filter.eventually_atTop, ge_iff_le, dist_eq_norm, norm_sub_rev]

/-- **Closed-disc seminorm criterion for continuity**: a `ℂ`-linear endomorphism `L` of
`TauCeti.holomorphicFunctions (⊤ : Opens ℂ)` is continuous provided every closed-disc radius `R ≥ 0`
is controlled by some closed-disc radius `S ≥ 0` and scalar factor `C ≥ 0`. -/
theorem continuous_linearMap_of_closedBall_bound
    (L : holomorphicFunctions (⊤ : Opens ℂ) →ₗ[ℂ] holomorphicFunctions (⊤ : Opens ℂ))
    (hL : ∀ R : ℝ, 0 ≤ R → ∃ S ≥ 0, ∃ C ≥ 0,
      ∀ (M : ℝ) (f : holomorphicFunctions (⊤ : Opens ℂ)),
        (∀ w ∈ Metric.closedBall (0 : ℂ) S, ‖extend f w‖ ≤ M) →
        ∀ z ∈ Metric.closedBall (0 : ℂ) R, ‖extend (L f) z‖ ≤ C * M) :
    Continuous L := by
  refine continuous_of_continuousAt_zero L.toAddMonoidHom ?_
  change Tendsto L (𝓝 0) (𝓝 (L 0))
  rw [map_zero, tendsto_entire_iff_forall_closedBall]
  intro R hR
  obtain ⟨S, hS0, C, hC, hbound⟩ := hL R hR
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  set M : ℝ := ε / (2 * (C + 1))
  have hM : 0 < M := div_pos hε (by positivity)
  have hid : Tendsto (fun f : holomorphicFunctions (⊤ : Opens ℂ) ↦ f) (𝓝 0) (𝓝 0) :=
    tendsto_id
  rw [tendsto_entire_iff_forall_closedBall] at hid
  have hS : TendstoUniformlyOn (fun f : holomorphicFunctions (⊤ : Opens ℂ) ↦ extend f)
      (extend (0 : holomorphicFunctions (⊤ : Opens ℂ))) (𝓝 0) (Metric.closedBall 0 S) :=
    hid S hS0
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp hS M hM] with f hf z hz
  have hfM : ∀ w ∈ Metric.closedBall (0 : ℂ) S, ‖extend f w‖ ≤ M := by
    intro w hw
    have hdw := hf w hw
    rw [extend_zero, Pi.zero_apply, dist_zero_left] at hdw
    exact hdw.le
  have hLz := hbound M f hfM z hz
  rw [extend_zero, Pi.zero_apply, dist_zero_left]
  calc
    ‖extend (L f) z‖ ≤ C * M := hLz
    _ ≤ (C + 1) * M := mul_le_mul_of_nonneg_right (by linarith) hM.le
    _ = ε / 2 := by
      dsimp only [M]
      field_simp
    _ < ε := half_lt_self hε

end EntireSpace

/-! ### Section 2: Complex Polynomials and Density -/

section Polynomials

/-- The canonical `ℂ`-algebra embedding of `Polynomial ℂ` into
`TauCeti.holomorphicFunctions (⊤ : Opens ℂ)`. -/
noncomputable def ofPoly : Polynomial ℂ →ₐ[ℂ] holomorphicFunctions (⊤ : Opens ℂ) where
  toFun p := ofEntire (fun z ↦ p.eval z) p.differentiable
  map_one' := by ext z; simp
  map_mul' p q := by ext z; simp
  map_zero' := by ext z; simp
  map_add' p q := by ext z; simp
  commutes' c := by ext z; simp

/-- Definitional unfolding of `TauCeti.HolomorphicFunctions.ofPoly`. -/
theorem ofPoly_def (p : Polynomial ℂ) :
    ofPoly p = ofEntire (fun z ↦ p.eval z) p.differentiable :=
  rfl

/-- Pointwise evaluation of `TauCeti.HolomorphicFunctions.ofPoly p` on `↥(⊤ : Opens ℂ)`. -/
@[simp, grind =]
theorem ofPoly_apply (p : Polynomial ℂ) (z : (⊤ : Opens ℂ)) :
    (ofPoly p).val z = p.eval (z : ℂ) := by
  rw [ofPoly_def, ofEntire_apply]

/-- Evaluating `extend` on `TauCeti.HolomorphicFunctions.ofPoly p` recovers `p.eval` everywhere
on `ℂ`. -/
@[simp, grind =]
theorem extend_ofPoly (p : Polynomial ℂ) (z : ℂ) :
    extend (ofPoly p) z = p.eval z := by
  rw [ofPoly_def, extend_ofEntire]

/-- `TauCeti.HolomorphicFunctions.ofPoly` is injective. -/
theorem ofPoly_injective : Function.Injective ofPoly := by
  intro p q hpq
  apply Polynomial.funext
  intro z
  have hz := congrArg (fun f ↦ extend f z) hpq
  simpa only [extend_ofPoly] using hz

/-- `TauCeti.HolomorphicFunctions.ofPoly` maps constant polynomials to scalar multiples of `1`. -/
theorem ofPoly_C (c : ℂ) :
    ofPoly (Polynomial.C c) = algebraMap ℂ (holomorphicFunctions (⊤ : Opens ℂ)) c := by
  ext z
  simp

/-- `TauCeti.HolomorphicFunctions.ofPoly` maps `Polynomial.X` to the identity function. -/
theorem ofPoly_X : ofPoly Polynomial.X = ofEntire id differentiable_id := by
  ext z
  simp

/-- `TauCeti.HolomorphicFunctions.ofPoly` maps `Polynomial.X ^ n` to `(z ↦ z ^ n)`. -/
theorem ofPoly_X_pow (n : ℕ) :
    ofPoly (Polynomial.X ^ n) = ofEntire (fun z ↦ z ^ n) (differentiable_id.pow n) := by
  ext z
  simp

/-- The polynomial subalgebra of `TauCeti.holomorphicFunctions (⊤ : Opens ℂ)`. -/
noncomputable def polySubalgebra : Subalgebra ℂ (holomorphicFunctions (⊤ : Opens ℂ)) :=
  ofPoly.range

/-- Definitional unfolding of `TauCeti.HolomorphicFunctions.polySubalgebra`. -/
theorem polySubalgebra_def : polySubalgebra = ofPoly.range :=
  rfl

/-- Membership characterization for `TauCeti.HolomorphicFunctions.polySubalgebra`. -/
@[simp, grind =]
theorem mem_polySubalgebra_iff {f : holomorphicFunctions (⊤ : Opens ℂ)} :
    f ∈ polySubalgebra ↔ ∃ p : Polynomial ℂ, ofPoly p = f :=
  Iff.rfl

/-- Every polynomial image `ofPoly p` lies in `polySubalgebra`. -/
theorem ofPoly_mem_polySubalgebra (p : Polynomial ℂ) :
    ofPoly p ∈ polySubalgebra :=
  ⟨p, rfl⟩

private lemma partialSum_eq_poly_eval
    (p : FormalMultilinearSeries ℂ ℂ ℂ) (N : ℕ) (z : ℂ) :
    (∑ k ∈ Finset.range N, Polynomial.C (p k fun _ ↦ 1) * Polynomial.X ^ k).eval z =
      p.partialSum N z := by
  simp only [Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_pow, Polynomial.eval_X, FormalMultilinearSeries.partialSum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hsmul := (p k).map_smul_univ (fun _ ↦ z) (fun _ ↦ (1 : ℂ))
  simp only [smul_eq_mul, mul_one, Finset.prod_const, Finset.card_fin] at hsmul
  rw [hsmul, mul_comm]

/-- **Polynomial density in $H(\mathbb{C})$**: the polynomial subalgebra is dense in
`TauCeti.holomorphicFunctions (⊤ : Opens ℂ)` with respect to the compact-open topology, via
global convergence of the Taylor partial sums at $0$. -/
theorem dense_polySubalgebra :
    Dense (polySubalgebra : Set (holomorphicFunctions (⊤ : Opens ℂ))) := by
  intro f
  obtain ⟨p, hps⟩ : ∃ p : FormalMultilinearSeries ℂ ℂ ℂ,
      HasFPowerSeriesOnBall (extend f) p 0 ⊤ :=
    ⟨_, (differentiable_extend f).hasFPowerSeriesOnBall 0 one_pos⟩
  let P : ℕ → Polynomial ℂ := fun N ↦
    ∑ k ∈ Finset.range N, Polynomial.C (p k fun _ ↦ 1) * Polynomial.X ^ k
  have hP_eq : (fun N z ↦ extend (ofPoly (P N)) z) = (fun N z ↦ p.partialSum N (z - 0)) := by
    funext N z
    rw [extend_ofPoly, sub_zero]
    exact partialSum_eq_poly_eval p N z
  have htend : Tendsto (fun N ↦ ofPoly (P N)) atTop (𝓝 f) := by
    rw [tendsto_entire_iff_tendstoLocallyUniformly, hP_eq]
    have hloc := hps.tendstoLocallyUniformlyOn'
    rwa [Metric.eball_top_eq_univ, tendstoLocallyUniformlyOn_univ] at hloc
  exact mem_closure_of_tendsto htend (Eventually.of_forall fun N ↦ ofPoly_mem_polySubalgebra (P N))

end Polynomials

/-! ### Section 3: Affine Composition Operators and Translations -/

section AffineComposition

/-- The continuous linear affine composition operator `f ↦ (z ↦ f (lam * z + b))` on
`TauCeti.holomorphicFunctions (⊤ : Opens ℂ)`. -/
noncomputable def compAffineOp (lam b : ℂ) :
    holomorphicFunctions (⊤ : Opens ℂ) →L[ℂ] holomorphicFunctions (⊤ : Opens ℂ) :=
  let L : holomorphicFunctions (⊤ : Opens ℂ) →ₗ[ℂ] holomorphicFunctions (⊤ : Opens ℂ) :=
    { toFun := fun f ↦
        ofEntire (fun z ↦ extend f (lam * z + b))
          ((differentiable_extend f).comp
            (((differentiable_const lam).mul differentiable_id).add_const b))
      map_add' := fun f g ↦ by ext z; simp
      map_smul' := fun c f ↦ by ext z; simp }
  { toLinearMap := L
    cont := by
      refine continuous_linearMap_of_closedBall_bound L fun R hR ↦ ?_
      refine ⟨‖lam‖ * R + ‖b‖, by positivity, 1, zero_le_one, fun M f hf z hz ↦ ?_⟩
      have hzR : ‖z‖ ≤ R := by simpa only [Metric.mem_closedBall, dist_zero_right] using hz
      have hw : lam * z + b ∈ Metric.closedBall (0 : ℂ) (‖lam‖ * R + ‖b‖) := by
        rw [Metric.mem_closedBall, dist_zero_right]
        calc
          ‖lam * z + b‖ ≤ ‖lam * z‖ + ‖b‖ := norm_add_le _ _
          _ = ‖lam‖ * ‖z‖ + ‖b‖ := by rw [norm_mul]
          _ ≤ ‖lam‖ * R + ‖b‖ := by gcongr
      simpa only [L, LinearMap.coe_mk, AddHom.coe_mk, extend_ofEntire, one_mul] using hf _ hw }

/-- Definitional unfolding of `TauCeti.HolomorphicFunctions.compAffineOp`. -/
theorem compAffineOp_def (lam b : ℂ) (f : holomorphicFunctions (⊤ : Opens ℂ)) :
    compAffineOp lam b f =
      ofEntire (fun z ↦ extend f (lam * z + b))
        ((differentiable_extend f).comp
          (((differentiable_const lam).mul differentiable_id).add_const b)) :=
  rfl

/-- Pointwise evaluation of `compAffineOp lam b f` on `↥(⊤ : Opens ℂ)`. -/
@[simp, grind =]
theorem compAffineOp_apply (lam b : ℂ) (f : holomorphicFunctions (⊤ : Opens ℂ))
    (z : (⊤ : Opens ℂ)) :
    (compAffineOp lam b f).val z = extend f (lam * z + b) := by
  rw [compAffineOp_def, ofEntire_apply]

/-- Evaluating `extend` on `compAffineOp lam b f`. -/
@[simp, grind =]
theorem extend_compAffineOp (lam b : ℂ) (f : holomorphicFunctions (⊤ : Opens ℂ)) (z : ℂ) :
    extend (compAffineOp lam b f) z = extend f (lam * z + b) := by
  rw [compAffineOp_def, extend_ofEntire]

/-- The affine composition operator with `lam = 1` and `b = 0` is the identity operator. -/
@[simp]
theorem compAffineOp_one_zero :
    compAffineOp 1 0 = ContinuousLinearMap.id ℂ (holomorphicFunctions (⊤ : Opens ℂ)) := by
  ext f z
  simp

/-- Composition law for affine composition operators:
`(compAffineOp lam₁ b₁).comp (compAffineOp lam₂ b₂) =
  compAffineOp (lam₂ * lam₁) (lam₂ * b₁ + b₂)`. -/
theorem compAffineOp_comp (lam₁ b₁ lam₂ b₂ : ℂ) :
    (compAffineOp lam₁ b₁).comp (compAffineOp lam₂ b₂) =
      compAffineOp (lam₂ * lam₁) (lam₂ * b₁ + b₂) := by
  ext f z
  simp only [ContinuousLinearMap.comp_apply, extend_compAffineOp]
  ring_nf

/-- Action of `compAffineOp lam b` on embedded polynomials. -/
theorem compAffineOp_ofPoly (lam b : ℂ) (p : Polynomial ℂ) :
    compAffineOp lam b (ofPoly p) =
      ofPoly (p.comp (Polynomial.C lam * Polynomial.X + Polynomial.C b)) := by
  ext z
  simp

/-- Iterated affine shift `b * ∑ i ∈ Finset.range n, lam ^ i` arising in powers of
`compAffineOp lam b`. -/
def geomShift (lam b : ℂ) (n : ℕ) : ℂ :=
  b * ∑ i ∈ Finset.range n, lam ^ i

/-- Definitional unfolding of `TauCeti.HolomorphicFunctions.geomShift`. -/
theorem geomShift_def (lam b : ℂ) (n : ℕ) :
    geomShift lam b n = b * ∑ i ∈ Finset.range n, lam ^ i :=
  rfl

/-- Iterated affine shift at order `0` vanishes. -/
@[simp]
theorem geomShift_zero (lam b : ℂ) : geomShift lam b 0 = 0 := by
  simp [geomShift_def]

/-- Recurrence relation for the iterated affine shift `geomShift lam b (n + 1)`. -/
theorem geomShift_succ (lam b : ℂ) (n : ℕ) :
    geomShift lam b (n + 1) = b + lam * geomShift lam b n := by
  simp only [geomShift_def, Finset.sum_range_succ', pow_zero, pow_succ', ← Finset.mul_sum]
  ring

/-- At `lam = 1`, the `n`-fold affine shift equals `(n : ℂ) * b`. -/
@[simp]
theorem geomShift_one (b : ℂ) (n : ℕ) : geomShift 1 b n = (n : ℂ) * b := by
  simp [geomShift_def, mul_comm]

/-- Closed-form geometric-series formula for `geomShift lam b n` when `lam ≠ 1`. -/
theorem geomShift_eq_mul_div (lam b : ℂ) (hlam : lam ≠ 1) (n : ℕ) :
    geomShift lam b n = b * (1 - lam ^ n) / (1 - lam) := by
  have h1 : (1 - lam) * geomShift lam b n = b * (1 - lam ^ n) := by
    rw [geomShift_def, mul_left_comm, ← neg_sub lam 1, neg_mul, mul_geom_sum, neg_sub]
  exact eq_div_of_mul_eq (sub_ne_zero.mpr hlam.symm) (by simpa only [mul_comm] using h1)

/-- Polynomial-exponential bound for `‖geomShift lam b n‖` when `1 ≤ ‖lam‖`. -/
theorem norm_geomShift_le_of_one_le {lam : ℂ} (hlam : 1 ≤ ‖lam‖) (b : ℂ) (n : ℕ) :
    ‖geomShift lam b n‖ ≤ (n : ℝ) * ‖b‖ * ‖lam‖ ^ n := by
  rw [geomShift_def, norm_mul]
  calc
    ‖b‖ * ‖∑ i ∈ Finset.range n, lam ^ i‖
      ≤ ‖b‖ * ∑ i ∈ Finset.range n, ‖lam ^ i‖ := by
        gcongr
        exact norm_sum_le _ _
    _ = ‖b‖ * ∑ i ∈ Finset.range n, ‖lam‖ ^ i := by
        simp only [norm_pow]
    _ ≤ ‖b‖ * ∑ _i ∈ Finset.range n, ‖lam‖ ^ n := by
        gcongr with i hi
        exact (Finset.mem_range.mp hi).le
    _ = (n : ℝ) * ‖b‖ * ‖lam‖ ^ n := by
        simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        ring

/-- Power formula for affine composition operators:
`(compAffineOp lam b) ^ n = compAffineOp (lam ^ n) (geomShift lam b n)`. -/
theorem compAffineOp_pow (lam b : ℂ) (n : ℕ) :
    (compAffineOp lam b) ^ n = compAffineOp (lam ^ n) (geomShift lam b n) := by
  induction n with
  | zero =>
    ext f z
    simp
  | succ n ih =>
    rw [pow_succ, ContinuousLinearMap.mul_def, ih, compAffineOp_comp, ← pow_succ',
      geomShift_succ, add_comm b]

/-- The translation operator `f ↦ (z ↦ f (z + a))` on
`TauCeti.holomorphicFunctions (⊤ : Opens ℂ)`, defined as `compAffineOp 1 a`. -/
noncomputable def translationOp (a : ℂ) :
    holomorphicFunctions (⊤ : Opens ℂ) →L[ℂ] holomorphicFunctions (⊤ : Opens ℂ) :=
  compAffineOp 1 a

/-- Definitional unfolding of `TauCeti.HolomorphicFunctions.translationOp`. -/
theorem translationOp_def (a : ℂ) : translationOp a = compAffineOp 1 a :=
  rfl

/-- Pointwise evaluation of `translationOp a f` on `↥(⊤ : Opens ℂ)`. -/
@[simp, grind =]
theorem translationOp_apply (a : ℂ) (f : holomorphicFunctions (⊤ : Opens ℂ))
    (z : (⊤ : Opens ℂ)) :
    (translationOp a f).val z = extend f (z + a) := by
  simpa only [translationOp_def, one_mul] using compAffineOp_apply 1 a f z

/-- Evaluating `extend` on `translationOp a f`. -/
@[simp, grind =]
theorem extend_translationOp (a : ℂ) (f : holomorphicFunctions (⊤ : Opens ℂ)) (z : ℂ) :
    extend (translationOp a f) z = extend f (z + a) := by
  rw [translationOp_def, extend_compAffineOp, one_mul]

/-- Translation by `0` is the identity operator. -/
@[simp]
theorem translationOp_zero :
    translationOp 0 = ContinuousLinearMap.id ℂ (holomorphicFunctions (⊤ : Opens ℂ)) := by
  rw [translationOp_def, compAffineOp_one_zero]

/-- Translations form an additive representation of `ℂ`:
`(translationOp a).comp (translationOp b) = translationOp (a + b)`. -/
theorem translationOp_comp (a b : ℂ) :
    (translationOp a).comp (translationOp b) = translationOp (a + b) := by
  rw [translationOp_def, translationOp_def, compAffineOp_comp, one_mul, one_mul, translationOp_def]

/-- Iterating `translationOp a` `n` times translates by `(n : ℂ) * a`. -/
theorem translationOp_pow (a : ℂ) (n : ℕ) :
    (translationOp a) ^ n = translationOp ((n : ℂ) * a) := by
  rw [translationOp_def, compAffineOp_pow, one_pow, geomShift_one, translationOp_def]

/-- Any two translation operators commute. -/
theorem translationOp_comm (a b : ℂ) :
    (translationOp a).comp (translationOp b) = (translationOp b).comp (translationOp a) := by
  rw [translationOp_comp, translationOp_comp, add_comm]

end AffineComposition

/-! ### Section 4: Differentiation, Translation Commutation, and Exponentials -/

section DifferentiationAndExponentials

/-- A continuous linear operator on `TauCeti.holomorphicFunctions (⊤ : Opens ℂ)` commutes with
translations when `T.comp (translationOp a) = (translationOp a).comp T` for all `a : ℂ`. -/
def CommutesWithTranslations
    (T : holomorphicFunctions (⊤ : Opens ℂ) →L[ℂ] holomorphicFunctions (⊤ : Opens ℂ)) : Prop :=
  ∀ a : ℂ, T.comp (translationOp a) = (translationOp a).comp T

/-- Definitional unfolding of `TauCeti.HolomorphicFunctions.CommutesWithTranslations`. -/
theorem commutesWithTranslations_def
    (T : holomorphicFunctions (⊤ : Opens ℂ) →L[ℂ] holomorphicFunctions (⊤ : Opens ℂ)) :
    CommutesWithTranslations T =
      ∀ a : ℂ, T.comp (translationOp a) = (translationOp a).comp T :=
  rfl

/-- Characterization of `TauCeti.HolomorphicFunctions.CommutesWithTranslations`. -/
@[simp, grind =]
theorem commutesWithTranslations_iff
    (T : holomorphicFunctions (⊤ : Opens ℂ) →L[ℂ] holomorphicFunctions (⊤ : Opens ℂ)) :
    CommutesWithTranslations T ↔
      ∀ a : ℂ, T.comp (translationOp a) = (translationOp a).comp T :=
  Iff.rfl

/-- Every translation operator commutes with translations. -/
theorem translationOp_commutesWithTranslations (a : ℂ) :
    CommutesWithTranslations (translationOp a) := fun b ↦
  translationOp_comm a b

/-- Operators commuting with translations are closed under composition. -/
theorem CommutesWithTranslations.comp
    {S T : holomorphicFunctions (⊤ : Opens ℂ) →L[ℂ] holomorphicFunctions (⊤ : Opens ℂ)}
    (hS : CommutesWithTranslations S) (hT : CommutesWithTranslations T) :
    CommutesWithTranslations (S.comp T) := by
  intro a
  rw [ContinuousLinearMap.comp_assoc, hT a, ← ContinuousLinearMap.comp_assoc, hS a,
    ContinuousLinearMap.comp_assoc]

/-- Operators commuting with translations are closed under natural-number powers. -/
theorem CommutesWithTranslations.pow
    {T : holomorphicFunctions (⊤ : Opens ℂ) →L[ℂ] holomorphicFunctions (⊤ : Opens ℂ)}
    (hT : CommutesWithTranslations T) (n : ℕ) :
    CommutesWithTranslations (T ^ n) := by
  induction n with
  | zero =>
    intro a
    ext f z
    simp
  | succ n ih =>
    rw [pow_succ, ContinuousLinearMap.mul_def]
    exact ih.comp hT

/-- The continuous linear differentiation operator `f ↦ f'` on
`TauCeti.holomorphicFunctions (⊤ : Opens ℂ)`. -/
noncomputable def derivOp :
    holomorphicFunctions (⊤ : Opens ℂ) →L[ℂ] holomorphicFunctions (⊤ : Opens ℂ) :=
  let L : holomorphicFunctions (⊤ : Opens ℂ) →ₗ[ℂ] holomorphicFunctions (⊤ : Opens ℂ) :=
    { toFun := fun f ↦ ofEntire (deriv (extend f)) (differentiable_extend f).deriv
      map_add' := fun f g ↦ by
        ext z
        have hsum : extend (f + g) = extend f + extend g := funext (extend_add f g)
        simp only [extend_ofEntire, hsum, extend_add]
        exact deriv_add (differentiable_extend f z) (differentiable_extend g z)
      map_smul' := fun c f ↦ by
        ext z
        have hsmul : extend (c • f) = c • extend f := funext (extend_smul c f)
        simp only [extend_ofEntire, RingHom.id_apply, hsmul, extend_smul]
        exact deriv_const_mul c (differentiable_extend f z) }
  { toLinearMap := L
    cont := by
      refine continuous_linearMap_of_closedBall_bound L fun R hR ↦ ?_
      refine ⟨R + 1, by linarith, 1, zero_le_one, fun M f hf z hz ↦ ?_⟩
      have hzR : ‖z‖ ≤ R := by simpa only [Metric.mem_closedBall, dist_zero_right] using hz
      have hbound :
          ‖deriv (extend f) z‖ ≤ M / 1 := by
        refine Complex.norm_deriv_le_of_forall_mem_sphere_norm_le one_pos
          (differentiable_extend f).diffContOnCl fun w hw ↦ ?_
        have hwz : ‖w - z‖ = 1 := by simpa only [Metric.mem_sphere, dist_eq_norm] using hw
        have hwS : w ∈ Metric.closedBall (0 : ℂ) (R + 1) := by
          rw [Metric.mem_closedBall, dist_zero_right]
          calc
            ‖w‖ = ‖(w - z) + z‖ := by ring_nf
            _ ≤ ‖w - z‖ + ‖z‖ := norm_add_le _ _
            _ ≤ 1 + R := by linarith
            _ = R + 1 := add_comm 1 R
        exact hf w hwS
      simpa only [L, LinearMap.coe_mk, AddHom.coe_mk, extend_ofEntire, div_one, one_mul] using
        hbound }

/-- Definitional unfolding of `TauCeti.HolomorphicFunctions.derivOp`. -/
theorem derivOp_def (f : holomorphicFunctions (⊤ : Opens ℂ)) :
    derivOp f = ofEntire (deriv (extend f)) (differentiable_extend f).deriv :=
  rfl

/-- Pointwise evaluation of `derivOp f` on `↥(⊤ : Opens ℂ)`. -/
@[simp, grind =]
theorem derivOp_apply (f : holomorphicFunctions (⊤ : Opens ℂ)) (z : (⊤ : Opens ℂ)) :
    (derivOp f).val z = deriv (extend f) z := by
  rw [derivOp_def, ofEntire_apply]

/-- Evaluating `extend` on `derivOp f`. -/
@[simp, grind =]
theorem extend_derivOp (f : holomorphicFunctions (⊤ : Opens ℂ)) (z : ℂ) :
    extend (derivOp f) z = deriv (extend f) z := by
  rw [derivOp_def, extend_ofEntire]

/-- Iterates of `derivOp` compute higher-order complex derivatives. -/
theorem extend_derivOp_pow (n : ℕ) (f : holomorphicFunctions (⊤ : Opens ℂ)) (z : ℂ) :
    extend ((derivOp ^ n) f) z = iteratedDeriv n (extend f) z := by
  induction n generalizing f with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply, ih (derivOp f),
      show extend (derivOp f) = deriv (extend f) from funext (extend_derivOp f),
      ← iteratedDeriv_succ']

/-- Action of `derivOp` on embedded polynomials. -/
theorem derivOp_ofPoly (p : Polynomial ℂ) :
    derivOp (ofPoly p) = ofPoly p.derivative := by
  ext z
  have hpoly : extend (ofPoly p) = fun w ↦ p.eval w := funext (extend_ofPoly p)
  simp [hpoly]

/-- Action of `derivOp ^ n` on embedded polynomials. -/
theorem derivOp_pow_ofPoly (n : ℕ) (p : Polynomial ℂ) :
    (derivOp ^ n) (ofPoly p) = ofPoly (Polynomial.derivative^[n] p) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply, ih, derivOp_ofPoly,
      Function.iterate_succ_apply']

/-- Iterated differentiation annihilates embedded polynomials of natural degree `< n`. -/
theorem derivOp_pow_ofPoly_eq_zero {n : ℕ} {p : Polynomial ℂ} (hp : p.natDegree < n) :
    (derivOp ^ n) (ofPoly p) = 0 := by
  rw [derivOp_pow_ofPoly, Polynomial.iterate_derivative_eq_zero hp, map_zero]

/-- Commutation law between differentiation and affine composition:
`derivOp ∘ C_{lam, b} = lam • (C_{lam, b} ∘ derivOp)`. -/
theorem derivOp_comp_compAffineOp (lam b : ℂ) :
    derivOp.comp (compAffineOp lam b) = lam • ((compAffineOp lam b).comp derivOp) := by
  ext f z
  have hext : extend (compAffineOp lam b f) = fun w ↦ extend f (lam * w + b) :=
    funext (extend_compAffineOp lam b f)
  have haff : HasDerivAt (fun w : ℂ ↦ lam * w + b) lam z := by
    simpa using ((hasDerivAt_id z).const_mul lam).add_const b
  have hf : HasDerivAt (extend f) (deriv (extend f) (lam * z + b)) (lam * z + b) :=
    (differentiable_extend f _).hasDerivAt
  have hcomp : HasDerivAt (fun w : ℂ ↦ extend f (lam * w + b))
      (deriv (extend f) (lam * z + b) * lam) z :=
    hf.comp z haff
  simp only [ContinuousLinearMap.comp_apply, FunLike.coe_smul, Pi.smul_apply, extend_derivOp,
    extend_smul, extend_compAffineOp, hext, hcomp.deriv, mul_comm]

/-- Iterated commutation law between `derivOp ^ n` and `compAffineOp lam b`. -/
theorem derivOp_pow_comp_compAffineOp (n : ℕ) (lam b : ℂ) :
    (derivOp ^ n).comp (compAffineOp lam b) =
      (lam ^ n) • ((compAffineOp lam b).comp (derivOp ^ n)) := by
  induction n with
  | zero =>
    ext f z
    simp
  | succ n ih =>
    calc
      (derivOp ^ (n + 1)).comp (compAffineOp lam b)
        = (derivOp ^ n).comp (derivOp.comp (compAffineOp lam b)) := by
          rw [pow_succ, ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_assoc]
      _ = (derivOp ^ n).comp (lam • ((compAffineOp lam b).comp derivOp)) := by
          rw [derivOp_comp_compAffineOp]
      _ = lam • (((derivOp ^ n).comp (compAffineOp lam b)).comp derivOp) := by
          rw [ContinuousLinearMap.comp_smul, ContinuousLinearMap.comp_assoc]
      _ = lam • ((lam ^ n • ((compAffineOp lam b).comp (derivOp ^ n))).comp derivOp) := by
          rw [ih]
      _ = (lam ^ (n + 1)) • ((compAffineOp lam b).comp (derivOp ^ (n + 1))) := by
          rw [ContinuousLinearMap.smul_comp, smul_smul, ← pow_succ']
          congr 1

/-- Differentiation `derivOp` commutes with all translations. -/
theorem derivOp_commutesWithTranslations : CommutesWithTranslations derivOp := by
  intro a
  simpa only [translationOp_def, one_smul] using derivOp_comp_compAffineOp 1 a

/-- Every iterate `derivOp ^ n` commutes with all translations. -/
theorem derivOp_pow_commutesWithTranslations (n : ℕ) :
    CommutesWithTranslations (derivOp ^ n) :=
  derivOp_commutesWithTranslations.pow n

/-- The entire exponential function `z ↦ Complex.exp (a * z)` in
`TauCeti.holomorphicFunctions (⊤ : Opens ℂ)`. -/
noncomputable def expFun (a : ℂ) : holomorphicFunctions (⊤ : Opens ℂ) :=
  ofEntire (fun z ↦ Complex.exp (a * z)) ((differentiable_const a).mul differentiable_id).cexp

/-- Definitional unfolding of `TauCeti.HolomorphicFunctions.expFun`. -/
theorem expFun_def (a : ℂ) :
    expFun a =
      ofEntire (fun z ↦ Complex.exp (a * z))
        ((differentiable_const a).mul differentiable_id).cexp :=
  rfl

/-- Pointwise evaluation of `expFun a` on `↥(⊤ : Opens ℂ)`. -/
@[simp, grind =]
theorem expFun_apply (a : ℂ) (z : (⊤ : Opens ℂ)) :
    (expFun a).val z = Complex.exp (a * z) := by
  rw [expFun_def, ofEntire_apply]

/-- Evaluating `extend` on `expFun a`. -/
@[simp, grind =]
theorem extend_expFun (a z : ℂ) : extend (expFun a) z = Complex.exp (a * z) := by
  rw [expFun_def, extend_ofEntire]

/-- At frequency `0`, `expFun 0` is the constant function `1`. -/
@[simp]
theorem expFun_zero : expFun 0 = 1 := by
  ext z
  simp

/-- Every exponential function `expFun a` is nonzero in `H(ℂ)`. -/
theorem expFun_ne_zero (a : ℂ) : expFun a ≠ 0 := by
  intro h
  have h0 := congrArg (fun f ↦ extend f 0) h
  simp at h0

/-- Exponential functions are eigenfunctions of `derivOp`: `derivOp (expFun a) = a • expFun a`. -/
@[simp]
theorem derivOp_expFun (a : ℂ) : derivOp (expFun a) = a • expFun a := by
  ext z
  have hext : extend (expFun a) = fun w ↦ Complex.exp (a * w) := funext (extend_expFun a)
  have hd : HasDerivAt (fun w : ℂ ↦ Complex.exp (a * w)) (Complex.exp (a * z) * a) z := by
    simpa only [id_eq, mul_one] using ((hasDerivAt_id z).const_mul a).cexp
  rw [extend_derivOp, extend_smul, extend_expFun, hext, hd.deriv, mul_comm]

/-- Iterated differentiation on exponentials: `(derivOp ^ n) (expFun a) = (a ^ n) • expFun a`. -/
theorem derivOp_pow_expFun (n : ℕ) (a : ℂ) :
    (derivOp ^ n) (expFun a) = (a ^ n) • expFun a := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply, ih,
      map_smul, derivOp_expFun, smul_smul, ← pow_succ]

/-- Action of `compAffineOp lam b` on exponential functions. -/
theorem compAffineOp_expFun (lam b a : ℂ) :
    compAffineOp lam b (expFun a) = Complex.exp (a * b) • expFun (a * lam) := by
  ext z
  simp only [extend_compAffineOp, extend_expFun, extend_smul, ← Complex.exp_add]
  congr 1
  ring

/-- Exponential functions are eigenfunctions of `translationOp c`. -/
theorem translationOp_expFun (c a : ℂ) :
    translationOp c (expFun a) = Complex.exp (a * c) • expFun a := by
  simpa only [translationOp_def, mul_one] using compAffineOp_expFun 1 c a

end DifferentiationAndExponentials

/-! ### Section 5: Positive and Negative Translation-Commutativity Witnesses -/

section Witnesses

/-- Non-triviality witness for `derivOp`: for `a ≠ 0`, `derivOp (expFun a) ≠ 0`. -/
theorem derivOp_expFun_ne_zero {a : ℂ} (ha : a ≠ 0) : derivOp (expFun a) ≠ 0 := by
  intro h
  rw [derivOp_expFun] at h
  have h0 := congrArg (fun f ↦ extend f 0) h
  simp [ha] at h0

/-- Negative witness: for `lam ≠ 1`, `compAffineOp lam b` does not commute with translations. -/
theorem not_commutesWithTranslations_compAffineOp {lam : ℂ} (hlam : lam ≠ 1) (b : ℂ) :
    ¬ CommutesWithTranslations (compAffineOp lam b) := by
  intro hcomm
  have h1 := congrArg (fun T ↦ extend (T (ofPoly Polynomial.X)) 0) (hcomm 1)
  simp only [ContinuousLinearMap.comp_apply, extend_compAffineOp, extend_translationOp,
    extend_ofPoly, Polynomial.eval_X, mul_zero, zero_add] at h1
  apply hlam
  linear_combination -h1

/-- Exact characterization of translation-commutativity among affine composition operators. -/
theorem commutesWithTranslations_compAffineOp_iff {lam b : ℂ} :
    CommutesWithTranslations (compAffineOp lam b) ↔ lam = 1 := by
  constructor
  · intro hcomm
    by_contra hne
    exact not_commutesWithTranslations_compAffineOp hne b hcomm
  · rintro rfl
    exact translationOp_commutesWithTranslations b

end Witnesses

end TauCeti.HolomorphicFunctions
