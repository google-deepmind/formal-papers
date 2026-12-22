module

public import PaperLib.Optimization.Complementarity.Basic
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import TauCeti.Analysis.Convex.Polyhedron.Basic

import PaperLib.Optimization.NonlinearProgramming.QuadraticAttainment
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Cone Complementarity, Fischer–Burmeister Merit Functions, and Natural Residuals

This module develops positive dual cones (`Complementarity.dualCone`) and Karamardian's cone
complementarity equivalence (`Complementarity.isVariationalInequalitySol_iff_dualCone`), mixed
equality-orthant complementarity on `WithLp 2 (E₁ × EuclideanSpace ℝ ι)`
(`Complementarity.mixedOrthantCone`), the Fischer–Burmeister NCP function
(`Complementarity.fischerBurmeister`) and its globally Fréchet differentiable squared merit
functional (`Complementarity.fischerBurmeisterMerit`), the natural $\min$-residual
(`Complementarity.natResidualVec`, `Complementarity.natResidualSq`) and its global polyhedral
attainment for affine maps via the Frank–Wolfe theorem, and concrete two-dimensional separation
and sharpness witnesses.

## Main declarations

- Dual cones and Karamardian's theorem: `Complementarity.dualCone`, `Complementarity.dualCone_def`,
  `Complementarity.mem_dualCone_iff`, `Complementarity.zero_mem_dualCone`,
  `Complementarity.add_mem_dualCone`, `Complementarity.smul_mem_dualCone`,
  `Complementarity.convex_dualCone`, `Complementarity.isClosed_dualCone`,
  `Complementarity.dualCone_anti`, `Complementarity.dualCone_univ`,
  `Complementarity.dualCone_singleton_zero`,
  `Complementarity.isVariationalInequalitySol_iff_dualCone`,
  `Complementarity.isVariationalInequalitySol_iff_dualCone_of_cone`.
- Mixed orthant complementarity: `Complementarity.mixedOrthantCone`,
  `Complementarity.mixedOrthantCone_def`, `Complementarity.mem_mixedOrthantCone_iff`,
  `Complementarity.zero_mem_mixedOrthantCone`, `Complementarity.add_mem_mixedOrthantCone`,
  `Complementarity.smul_mem_mixedOrthantCone`, `Complementarity.convex_mixedOrthantCone`,
  `Complementarity.isClosed_mixedOrthantCone`, `Complementarity.mem_dualCone_mixedOrthantCone_iff`,
  `Complementarity.isVariationalInequalitySol_mixedOrthantCone_iff_inner`,
  `Complementarity.isVariationalInequalitySol_mixedOrthantCone_iff`.
- Scalar and vector Fischer–Burmeister maps and merit functional:
  `Complementarity.fischerBurmeister`, `Complementarity.fischerBurmeister_def`,
  `Complementarity.fischerBurmeister_comm`, `Complementarity.fischerBurmeister_zero_left`,
  `Complementarity.fischerBurmeister_zero_right`, `Complementarity.fischerBurmeister_zero_zero`,
  `Complementarity.fischerBurmeister_nonpos_of_nonneg`,
  `Complementarity.fischerBurmeister_eq_zero_iff`, `Complementarity.continuous_fischerBurmeister`,
  `Complementarity.differentiableAt_fischerBurmeister_of_ne_zero`,
  `Complementarity.not_differentiableAt_fischerBurmeister_zero`,
  `Complementarity.differentiableAt_fischerBurmeister_iff`,
  `Complementarity.hasFDerivAt_sq_fischerBurmeister_zero`,
  `Complementarity.differentiable_sq_fischerBurmeister`, `Complementarity.fischerBurmeisterVec`,
  `Complementarity.fischerBurmeisterVec_def`, `Complementarity.fischerBurmeisterVec_apply`,
  `Complementarity.fischerBurmeisterVec_comm`, `Complementarity.fischerBurmeisterVec_eq_zero_iff`,
  `Complementarity.isNCPSolution_iff_fischerBurmeisterVec_eq_zero`,
  `Complementarity.isLCPSolution_iff_fischerBurmeisterVec_eq_zero`,
  `Complementarity.fischerBurmeisterMerit`, `Complementarity.fischerBurmeisterMerit_def`,
  `Complementarity.fischerBurmeisterMerit_nonneg`,
  `Complementarity.fischerBurmeisterMerit_eq_zero_iff_isNCPSolution`,
  `Complementarity.fischerBurmeisterMerit_affine_eq_zero_iff_isLCPSolution`,
  `Complementarity.differentiable_fischerBurmeisterMerit_euclidean`.
- Natural residual and polyhedral attainment: `Complementarity.natResidualVec`,
  `Complementarity.natResidualVec_def`, `Complementarity.natResidualVec_apply`,
  `Complementarity.natResidualVec_apply_eq_sub_max`,
  `Complementarity.natResidualVec_eq_zero_iff_isNCPSolution`, `Complementarity.natResidualSq`,
  `Complementarity.natResidualSq_def`, `Complementarity.natResidualSq_nonneg`,
  `Complementarity.natResidualSq_eq_zero_iff_isNCPSolution`,
  `Complementarity.natResidualSq_affine_eq_zero_iff_isLCPSolution`,
  `Complementarity.isConvexPolyhedron_nonnegOrthant`,
  `Complementarity.exists_isMinOn_natResidualSq_affine_of_isConvexPolyhedron`,
  `Complementarity.exists_isMinOn_natResidualSq_affine_nonnegOrthant`,
  `Complementarity.exists_isMinOn_natResidualSq_affine_euclidean_of_isConvexPolyhedron`.
- Separation witnesses: `Complementarity.exists_inconsistent_lcp_natResidualSq_fin_two`,
  `Complementarity.not_exists_isMinOn_natResidualSq_nonlinear_fin_two`,
  `Complementarity.exists_isVariationalInequalitySol_mixedOrthantCone_fin_two`.

## References

* Louis Shuo Wang, *Introduction to Mathematical Programming with Equilibrium Constraints
  (MPECs) and Bilevel Optimization*, arXiv:2605.00386 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Matrix Set
open scoped BigOperators Topology

namespace Complementarity

/-! ### Positive dual cones and Karamardian's cone complementarity theorem -/

section DualCone

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The **positive dual cone** of a subset `K : Set E` in a real inner product space `E`,
consisting of all vectors `z : E` satisfying `0 ≤ inner ℝ z v` for every `v ∈ K`. -/
def dualCone (K : Set E) : Set E := {z | ∀ v ∈ K, 0 ≤ inner ℝ z v}

/-- Definitional expansion of `Complementarity.dualCone`. -/
theorem dualCone_def (K : Set E) : dualCone K = {z | ∀ v ∈ K, 0 ≤ inner ℝ z v} := rfl

/-- Logical equivalence unfolding membership in `Complementarity.dualCone`. -/
@[simp, grind =]
theorem mem_dualCone_iff {K : Set E} {z : E} :
    z ∈ dualCone K ↔ ∀ v ∈ K, 0 ≤ inner ℝ z v := Iff.rfl

/-- The zero vector belongs to `Complementarity.dualCone K` for every subset `K`. -/
theorem zero_mem_dualCone (K : Set E) : (0 : E) ∈ dualCone K := fun _ _ ↦ by simp

/-- `Complementarity.dualCone K` is closed under vector addition. -/
theorem add_mem_dualCone {K : Set E} {z₁ z₂ : E}
    (hz₁ : z₁ ∈ dualCone K) (hz₂ : z₂ ∈ dualCone K) : z₁ + z₂ ∈ dualCone K := fun v hv ↦ by
  rw [inner_add_left]; exact add_nonneg (hz₁ v hv) (hz₂ v hv)

/-- `Complementarity.dualCone K` is closed under nonnegative scalar multiplication. -/
theorem smul_mem_dualCone {K : Set E} {t : ℝ} (ht : 0 ≤ t) {z : E} (hz : z ∈ dualCone K) :
    t • z ∈ dualCone K := fun v hv ↦ by
  rw [real_inner_smul_left]; exact mul_nonneg ht (hz v hv)

/-- For every subset `K : Set E`, `Complementarity.dualCone K` is convex over `ℝ`. -/
theorem convex_dualCone (K : Set E) : Convex ℝ (dualCone K) :=
  fun _ hz₁ _ hz₂ _ _ ha hb _ ↦
    add_mem_dualCone (smul_mem_dualCone ha hz₁) (smul_mem_dualCone hb hz₂)

/-- For every subset `K : Set E`, `Complementarity.dualCone K` is topologically closed. -/
theorem isClosed_dualCone (K : Set E) : IsClosed (dualCone K) := by
  have heq : dualCone K = ⋂ v ∈ K, {z : E | 0 ≤ inner ℝ z v} := by ext z; simp [dualCone_def]
  rw [heq]
  exact isClosed_biInter fun _ _ ↦
    isClosed_le continuous_const (continuous_id.inner continuous_const)

/-- Taking `Complementarity.dualCone` reverses set inclusion. -/
theorem dualCone_anti {K₁ K₂ : Set E} (h : K₁ ⊆ K₂) : dualCone K₂ ⊆ dualCone K₁ :=
  fun _ hz v hv ↦ hz v (h hv)

/-- The positive dual cone of the whole space `Set.univ : Set E` is `{(0 : E)}`. -/
@[simp]
theorem dualCone_univ : dualCone (Set.univ : Set E) = {(0 : E)} := by
  ext z
  simp only [mem_dualCone_iff, mem_univ, forall_true_left, mem_singleton_iff]
  refine ⟨fun hz ↦ ?_, fun h ↦ by subst h; intro; simp⟩
  have hneg : 0 ≤ inner ℝ z (-z) := hz (-z)
  rw [inner_neg_right, neg_nonneg] at hneg
  exact real_inner_self_nonpos.mp hneg

/-- The positive dual cone of `{(0 : E)}` is the whole space `Set.univ`. -/
@[simp]
theorem dualCone_singleton_zero : dualCone ({(0 : E)} : Set E) = Set.univ := by ext z; simp

/-- **Karamardian's cone complementarity theorem (1971)**: if `(0 : E) ∈ K` and `K` is closed under
doubling `y ↦ (2 : ℝ) • y`, then `y` solves the Stampacchia variational inequality `VI(K, G)` if
and only if `y ∈ K`, `G y ∈ dualCone K`, and `inner ℝ y (G y) = 0`. -/
theorem isVariationalInequalitySol_iff_dualCone {K : Set E} (h0 : (0 : E) ∈ K)
    (h2 : ∀ y ∈ K, (2 : ℝ) • y ∈ K) (G : E → E) (y : E) :
    GameTheory.IsVariationalInequalitySol K G y ↔
      y ∈ K ∧ G y ∈ dualCone K ∧ inner ℝ y (G y) = 0 := by
  rw [GameTheory.isVariationalInequalitySol_iff, mem_dualCone_iff]
  constructor
  · rintro ⟨hy, hvi⟩
    have hle : inner ℝ (G y) y ≤ 0 := by
      have htest := hvi 0 h0
      rw [zero_sub, inner_neg_right, neg_nonneg] at htest
      exact htest
    have hge : 0 ≤ inner ℝ (G y) y := by
      have htest := hvi ((2 : ℝ) • y) (h2 y hy)
      have htwo : (2 : ℝ) • y - y = y := by
        rw [two_smul, add_sub_cancel_right]
      rwa [htwo] at htest
    have horth : inner ℝ (G y) y = 0 := le_antisymm hle hge
    refine ⟨hy, fun v hv ↦ ?_, by rw [real_inner_comm, horth]⟩
    have htest := hvi v hv
    rwa [inner_sub_right, horth, sub_zero] at htest
  · rintro ⟨hy, hdual, horth⟩
    refine ⟨hy, fun v hv ↦ ?_⟩
    rw [inner_sub_right, ← real_inner_comm (G y) y, horth, sub_zero]
    exact hdual v hv

/-- Cone specialization of `Complementarity.isVariationalInequalitySol_iff_dualCone` for any subset
`K : Set E` containing `0` and closed under nonnegative scalar multiplication. -/
theorem isVariationalInequalitySol_iff_dualCone_of_cone {K : Set E} (h0 : (0 : E) ∈ K)
    (hcone : ∀ t : ℝ, 0 ≤ t → ∀ y ∈ K, t • y ∈ K) (G : E → E) (y : E) :
    GameTheory.IsVariationalInequalitySol K G y ↔
      y ∈ K ∧ G y ∈ dualCone K ∧ inner ℝ y (G y) = 0 :=
  isVariationalInequalitySol_iff_dualCone h0 (hcone 2 zero_le_two) G y

end DualCone

/-! ### Mixed equality-orthant complementarity on `WithLp 2 (E₁ × EuclideanSpace ℝ ι)` -/

section MixedOrthantCone

/-- The **mixed orthant cone** in `WithLp 2 (E₁ × EuclideanSpace ℝ ι)`, leaving the first factor
`E₁` unconstrained while restricting the second factor `EuclideanSpace ℝ ι` to the nonnegative
orthant. -/
def mixedOrthantCone (E₁ : Type*) (ι : Type*) : Set (WithLp 2 (E₁ × EuclideanSpace ℝ ι)) :=
  {p | ∀ i : ι, 0 ≤ (WithLp.ofLp p).2 i}

/-- Definitional expansion of `Complementarity.mixedOrthantCone`. -/
theorem mixedOrthantCone_def (E₁ : Type*) (ι : Type*) :
    mixedOrthantCone E₁ ι = {p | ∀ i : ι, 0 ≤ (WithLp.ofLp p).2 i} := rfl

/-- Logical equivalence unfolding membership in `Complementarity.mixedOrthantCone`. -/
@[simp, grind =]
theorem mem_mixedOrthantCone_iff {E₁ ι : Type*} {p : WithLp 2 (E₁ × EuclideanSpace ℝ ι)} :
    p ∈ mixedOrthantCone E₁ ι ↔ ∀ i : ι, 0 ≤ (WithLp.ofLp p).2 i := Iff.rfl

/-- Zero belongs to `Complementarity.mixedOrthantCone E₁ ι`. -/
theorem zero_mem_mixedOrthantCone {E₁ ι : Type*} [AddCommGroup E₁] :
    (0 : WithLp 2 (E₁ × EuclideanSpace ℝ ι)) ∈ mixedOrthantCone E₁ ι := fun _ ↦ le_rfl

/-- `Complementarity.mixedOrthantCone E₁ ι` is closed under addition. -/
theorem add_mem_mixedOrthantCone {E₁ ι : Type*} [AddCommGroup E₁]
    {p q : WithLp 2 (E₁ × EuclideanSpace ℝ ι)}
    (hp : p ∈ mixedOrthantCone E₁ ι) (hq : q ∈ mixedOrthantCone E₁ ι) :
    p + q ∈ mixedOrthantCone E₁ ι := fun i ↦ add_nonneg (hp i) (hq i)

/-- `Complementarity.mixedOrthantCone E₁ ι` is closed under nonnegative scalar multiplication. -/
theorem smul_mem_mixedOrthantCone {E₁ ι : Type*} [AddCommGroup E₁] [Module ℝ E₁] {t : ℝ}
    (ht : 0 ≤ t) {p : WithLp 2 (E₁ × EuclideanSpace ℝ ι)} (hp : p ∈ mixedOrthantCone E₁ ι) :
    t • p ∈ mixedOrthantCone E₁ ι := fun i ↦ mul_nonneg ht (hp i)

/-- `Complementarity.mixedOrthantCone E₁ ι` is convex over `ℝ`. -/
theorem convex_mixedOrthantCone (E₁ : Type*) (ι : Type*) [AddCommGroup E₁] [Module ℝ E₁] :
    Convex ℝ (mixedOrthantCone E₁ ι) :=
  fun _ hp _ hq _ _ ha hb _ ↦
    add_mem_mixedOrthantCone (smul_mem_mixedOrthantCone ha hp) (smul_mem_mixedOrthantCone hb hq)

/-- `Complementarity.mixedOrthantCone E₁ ι` is closed in `WithLp 2 (E₁ × EuclideanSpace ℝ ι)`. -/
theorem isClosed_mixedOrthantCone (E₁ : Type*) (ι : Type*) [TopologicalSpace E₁] :
    IsClosed (mixedOrthantCone E₁ ι) := by
  have heq : mixedOrthantCone E₁ ι =
      ⋂ i : ι, {p : WithLp 2 (E₁ × EuclideanSpace ℝ ι) | 0 ≤ (WithLp.ofLp p).2 i} := by
    ext p; simp [mixedOrthantCone_def]
  rw [heq]
  exact isClosed_iInter fun i ↦ isClosed_le continuous_const <|
    (PiLp.continuous_apply 2 (fun _ : ι ↦ ℝ) i).comp <|
      continuous_snd.comp (WithLp.prod_continuous_ofLp 2 E₁ (EuclideanSpace ℝ ι))

/-- Dual-cone characterization of `Complementarity.mixedOrthantCone E₁ ι`: a pair `z` lies in
`dualCone (mixedOrthantCone E₁ ι)` if and only if its first component vanishes and its second
component is entrywise nonnegative. -/
theorem mem_dualCone_mixedOrthantCone_iff {E₁ ι : Type*}
    [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁] [Fintype ι]
    {z : WithLp 2 (E₁ × EuclideanSpace ℝ ι)} :
    z ∈ dualCone (mixedOrthantCone E₁ ι) ↔
      (WithLp.ofLp z).1 = 0 ∧ ∀ i : ι, 0 ≤ (WithLp.ofLp z).2 i := by
  classical
  rw [mem_dualCone_iff]
  constructor
  · intro hz
    have hz1 : (WithLp.ofLp z).1 = 0 := by
      let v : WithLp 2 (E₁ × EuclideanSpace ℝ ι) := WithLp.toLp 2 (-(WithLp.ofLp z).1, 0)
      have hv : v ∈ mixedOrthantCone E₁ ι := fun _ ↦ le_rfl
      have htest := hz v hv
      rw [WithLp.prod_inner_apply] at htest
      simp only [v, inner_neg_right, inner_zero_right, add_zero, neg_nonneg] at htest
      exact real_inner_self_nonpos.mp htest
    refine ⟨hz1, fun i ↦ ?_⟩
    let v : WithLp 2 (E₁ × EuclideanSpace ℝ ι) := WithLp.toLp 2 (0, EuclideanSpace.single i 1)
    have hv : v ∈ mixedOrthantCone E₁ ι := fun j ↦ by
      simp only [v, EuclideanSpace.single, PiLp.single_apply]; split_ifs <;> norm_num
    have htest := hz v hv
    rw [WithLp.prod_inner_apply] at htest
    simp only [v, inner_zero_right, zero_add, PiLp.inner_apply, EuclideanSpace.single,
      PiLp.single_apply, RCLike.inner_apply, conj_trivial] at htest
    simpa using htest
  · rintro ⟨hz1, hz2⟩ v hv
    rw [WithLp.prod_inner_apply, hz1, inner_zero_left, zero_add, PiLp.inner_apply]
    refine Finset.sum_nonneg fun i _ ↦ ?_
    simp only [RCLike.inner_apply, conj_trivial]; exact mul_nonneg (hv i) (hz2 i)

/-- Inner-product characterization of Stampacchia variational inequality solutions on
`Complementarity.mixedOrthantCone E₁ ι`. -/
theorem isVariationalInequalitySol_mixedOrthantCone_iff_inner {E₁ ι : Type*}
    [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁] [Fintype ι]
    (G : WithLp 2 (E₁ × EuclideanSpace ℝ ι) → WithLp 2 (E₁ × EuclideanSpace ℝ ι))
    (p : WithLp 2 (E₁ × EuclideanSpace ℝ ι)) :
    GameTheory.IsVariationalInequalitySol (mixedOrthantCone E₁ ι) G p ↔
      (WithLp.ofLp (G p)).1 = 0 ∧ (∀ i, 0 ≤ (WithLp.ofLp p).2 i) ∧
      (∀ i, 0 ≤ (WithLp.ofLp (G p)).2 i) ∧ inner ℝ (WithLp.ofLp p).2 (WithLp.ofLp (G p)).2 = 0 := by
  rw [isVariationalInequalitySol_iff_dualCone zero_mem_mixedOrthantCone
    (fun y hy ↦ smul_mem_mixedOrthantCone zero_le_two hy) G p,
    mem_mixedOrthantCone_iff, mem_dualCone_mixedOrthantCone_iff, WithLp.prod_inner_apply]
  refine ⟨fun ⟨hp2, ⟨hG1, hG2⟩, hinner⟩ ↦ ?_, fun ⟨hG1, hp2, hG2, hinner⟩ ↦ ⟨hp2, ⟨hG1, hG2⟩, ?_⟩⟩
  · rw [hG1, inner_zero_right, zero_add] at hinner; exact ⟨hG1, hp2, hG2, hinner⟩
  · rw [hG1, inner_zero_right, zero_add, hinner]

/-- Coordinatewise mixed complementarity characterization of variational inequality solutions on
`Complementarity.mixedOrthantCone E₁ ι`: `p` solves `VI(mixedOrthantCone E₁ ι, G)` if and only if
`(WithLp.ofLp (G p)).1 = 0` and `(WithLp.ofLp p).2` is nonnegative, `(WithLp.ofLp (G p)).2` is
nonnegative, and their coordinatewise products vanish. -/
theorem isVariationalInequalitySol_mixedOrthantCone_iff {E₁ ι : Type*}
    [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁] [Fintype ι]
    (G : WithLp 2 (E₁ × EuclideanSpace ℝ ι) → WithLp 2 (E₁ × EuclideanSpace ℝ ι))
    (p : WithLp 2 (E₁ × EuclideanSpace ℝ ι)) :
    GameTheory.IsVariationalInequalitySol (mixedOrthantCone E₁ ι) G p ↔
      (WithLp.ofLp (G p)).1 = 0 ∧ (∀ i, 0 ≤ (WithLp.ofLp p).2 i) ∧
      (∀ i, 0 ≤ (WithLp.ofLp (G p)).2 i) ∧
      ∀ i, (WithLp.ofLp p).2 i * (WithLp.ofLp (G p)).2 i = 0 := by
  rw [isVariationalInequalitySol_mixedOrthantCone_iff_inner]
  refine and_congr_right fun _ ↦ and_congr_right fun hp2 ↦ and_congr_right fun hG2 ↦ ?_
  rw [PiLp.inner_apply]; simp only [RCLike.inner_apply, conj_trivial]
  refine ⟨fun hsum i ↦ ?_, fun hprod ↦ Finset.sum_eq_zero fun i _ ↦ by rw [mul_comm]; exact hprod i⟩
  have h0 := Finset.sum_eq_zero_iff_of_nonneg
    (fun j _ ↦ mul_nonneg (hG2 j) (hp2 j)) |>.mp hsum i (Finset.mem_univ i)
  rwa [mul_comm] at h0

end MixedOrthantCone

/-! ### Fischer–Burmeister NCP function and smooth squared merit functional -/

section FischerBurmeisterScalar

/-- The scalar **Fischer–Burmeister function** `φ_FB(a, b) = √(a ^ 2 + b ^ 2) - (a + b)`, whose
zero locus in `ℝ × ℝ` is `{ (a, b) | 0 ≤ a ∧ 0 ≤ b ∧ a * b = 0 }`. -/
noncomputable def fischerBurmeister (a b : ℝ) : ℝ :=
  √(a ^ 2 + b ^ 2) - (a + b)

/-- Definitional expansion of `Complementarity.fischerBurmeister`. -/
theorem fischerBurmeister_def (a b : ℝ) : fischerBurmeister a b = √(a ^ 2 + b ^ 2) - (a + b) := rfl

/-- Symmetry of `Complementarity.fischerBurmeister`. -/
theorem fischerBurmeister_comm (a b : ℝ) : fischerBurmeister a b = fischerBurmeister b a := by
  simp only [fischerBurmeister_def, add_comm]

/-- Left-zero evaluation of `Complementarity.fischerBurmeister`: `φ_FB(0, b) = |b| - b`. -/
@[simp]
theorem fischerBurmeister_zero_left (b : ℝ) : fischerBurmeister 0 b = |b| - b := by
  simp [fischerBurmeister_def, Real.sqrt_sq_eq_abs]

/-- Right-zero evaluation of `Complementarity.fischerBurmeister`: `φ_FB(a, 0) = |a| - a`. -/
@[simp]
theorem fischerBurmeister_zero_right (a : ℝ) : fischerBurmeister a 0 = |a| - a := by
  simp [fischerBurmeister_def, Real.sqrt_sq_eq_abs]

/-- Value of `Complementarity.fischerBurmeister` at `(0, 0)`. -/
theorem fischerBurmeister_zero_zero : fischerBurmeister 0 0 = 0 := by simp

/-- On the nonnegative quadrant `0 ≤ a`, `0 ≤ b`, `Complementarity.fischerBurmeister a b ≤ 0`. -/
theorem fischerBurmeister_nonpos_of_nonneg {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    fischerBurmeister a b ≤ 0 := by
  rw [fischerBurmeister_def, sub_nonpos]
  exact Real.sqrt_le_iff.mpr ⟨add_nonneg ha hb, by nlinarith⟩

/-- **Fundamental Fischer–Burmeister NCP equivalence**: `fischerBurmeister a b = 0` if and only if
`0 ≤ a`, `0 ≤ b`, and `a * b = 0`. -/
theorem fischerBurmeister_eq_zero_iff {a b : ℝ} :
    fischerBurmeister a b = 0 ↔ 0 ≤ a ∧ 0 ≤ b ∧ a * b = 0 := by
  rw [fischerBurmeister_def, sub_eq_zero]
  constructor
  · intro heq
    have hsum_nn : 0 ≤ a + b := heq ▸ Real.sqrt_nonneg (a ^ 2 + b ^ 2)
    have hsq : a ^ 2 + b ^ 2 = (a + b) ^ 2 := by
      calc a ^ 2 + b ^ 2
          = √(a ^ 2 + b ^ 2) ^ 2 := (Real.sq_sqrt (by positivity)).symm
        _ = (a + b) ^ 2 := by rw [heq]
    have hab : a * b = 0 := by linarith
    rcases mul_eq_zero.mp hab with rfl | rfl
    · exact ⟨le_rfl, by simpa using hsum_nn, hab⟩
    · exact ⟨by simpa using hsum_nn, le_rfl, hab⟩
  · rintro ⟨ha, hb, hab⟩
    have hsq : a ^ 2 + b ^ 2 = (a + b) ^ 2 := by linear_combination -2 * hab
    rw [hsq, Real.sqrt_sq (add_nonneg ha hb)]

/-- Joint continuity of `Complementarity.fischerBurmeister` on `ℝ × ℝ`. -/
theorem continuous_fischerBurmeister :
    Continuous (fun p : ℝ × ℝ ↦ fischerBurmeister p.1 p.2) :=
  (((continuous_fst.pow 2).add (continuous_snd.pow 2)).sqrt).sub
    (continuous_fst.add continuous_snd)

/-- On `EuclideanSpace ℝ (Fin 2)`, `p ↦ fischerBurmeister (p 0) (p 1)` is Fréchet differentiable at
every nonzero point `p ≠ 0`. -/
theorem differentiableAt_fischerBurmeister_of_ne_zero {p : EuclideanSpace ℝ (Fin 2)}
    (hp : p ≠ 0) :
    DifferentiableAt ℝ (fun q : EuclideanSpace ℝ (Fin 2) ↦ fischerBurmeister (q 0) (q 1)) p := by
  have hsq_ne : (p 0) ^ 2 + (p 1) ^ 2 ≠ 0 := by
    intro h0
    have hp0 : p 0 = 0 := by nlinarith [sq_nonneg (p 0), sq_nonneg (p 1)]
    have hp1 : p 1 = 0 := by nlinarith [sq_nonneg (p 0), sq_nonneg (p 1)]
    apply hp
    ext i
    fin_cases i <;> simp [hp0, hp1]
  have hd0 : DifferentiableAt ℝ (fun q : EuclideanSpace ℝ (Fin 2) ↦ q 0) p :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).differentiableAt
  have hd1 : DifferentiableAt ℝ (fun q : EuclideanSpace ℝ (Fin 2) ↦ q 1) p :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).differentiableAt
  exact (((hd0.pow 2).add (hd1.pow 2)).sqrt hsq_ne).sub (hd0.add hd1)

/-- Non-differentiability of `Complementarity.fischerBurmeister` at the origin of
`EuclideanSpace ℝ (Fin 2)`. -/
theorem not_differentiableAt_fischerBurmeister_zero :
    ¬ DifferentiableAt ℝ
        (fun p : EuclideanSpace ℝ (Fin 2) ↦ fischerBurmeister (p 0) (p 1)) 0 := by
  intro hdiff
  have hfd := hdiff.hasFDerivAt
  set L := fderiv ℝ (fun p : EuclideanSpace ℝ (Fin 2) ↦ fischerBurmeister (p 0) (p 1)) 0
  have hev := hfd.isLittleO.def (by norm_num : (0 : ℝ) < 1 / 2)
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp hev
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  have he₀_norm : ‖e₀‖ = 1 := by simp [e₀]
  have hz0 : fischerBurmeister ((0 : EuclideanSpace ℝ (Fin 2)) 0)
      ((0 : EuclideanSpace ℝ (Fin 2)) 1) = 0 := by simp
  set t : ℝ := δ / 2
  have ht : 0 < t := half_pos hδ
  have ht_lt : t < δ := half_lt_self hδ
  have hpos_est : |L e₀| ≤ 1 / 2 := by
    have hdist : dist (t • e₀) 0 < δ := by
      rw [dist_zero_right, norm_smul, Real.norm_of_nonneg ht.le, he₀_norm, mul_one]
      exact ht_lt
    have hb := hball hdist
    have hval0 : fischerBurmeister ((t • e₀) 0) ((t • e₀) 1) = 0 := by
      simp [e₀, EuclideanSpace.single, abs_of_pos ht]
    rw [hz0, hval0, sub_zero, zero_sub, sub_zero, map_smul, smul_eq_mul, norm_neg,
      Real.norm_eq_abs, abs_mul, abs_of_pos ht, norm_smul, Real.norm_of_nonneg ht.le,
      he₀_norm, mul_one] at hb
    exact le_of_mul_le_mul_left (by linarith) ht
  have hneg_est : |2 + L e₀| ≤ 1 / 2 := by
    have hdist : dist ((-t) • e₀) 0 < δ := by
      rw [dist_zero_right, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos ht, he₀_norm, mul_one]
      exact ht_lt
    have hb := hball hdist
    have hval_neg : fischerBurmeister (((-t) • e₀) 0) (((-t) • e₀) 1) = 2 * t := by
      have h0 : ((-t) • e₀) 0 = -t := by simp [e₀, EuclideanSpace.single]
      have h1 : ((-t) • e₀) 1 = 0 := by simp [e₀, EuclideanSpace.single]
      rw [h0, h1, fischerBurmeister_zero_right, abs_neg, abs_of_pos ht]
      ring
    rw [hz0, hval_neg, sub_zero, sub_zero, map_smul, smul_eq_mul, neg_mul, sub_neg_eq_add,
      Real.norm_eq_abs, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos ht, he₀_norm,
      mul_one] at hb
    have hfac : |2 * t + t * L e₀| = t * |2 + L e₀| := by
      rw [show 2 * t + t * L e₀ = t * (2 + L e₀) by ring, abs_mul, abs_of_pos ht]
    rw [hfac] at hb
    exact le_of_mul_le_mul_left (by linarith) ht
  linarith [abs_le.mp hpos_est, abs_le.mp hneg_est]

/-- Exact Fréchet differentiability locus of `Complementarity.fischerBurmeister` on
`EuclideanSpace ℝ (Fin 2)`: differentiable at `p` if and only if `p ≠ 0`. -/
theorem differentiableAt_fischerBurmeister_iff {p : EuclideanSpace ℝ (Fin 2)} :
    DifferentiableAt ℝ
      (fun q : EuclideanSpace ℝ (Fin 2) ↦ fischerBurmeister (q 0) (q 1)) p ↔ p ≠ 0 :=
  ⟨fun hd h0 ↦ not_differentiableAt_fischerBurmeister_zero (h0 ▸ hd),
    differentiableAt_fischerBurmeister_of_ne_zero⟩

/-- Although `Complementarity.fischerBurmeister` has a conical kink at `0`, its square has Fréchet
derivative `0` at `0 : EuclideanSpace ℝ (Fin 2)`. -/
theorem hasFDerivAt_sq_fischerBurmeister_zero :
    HasFDerivAt (fun p : EuclideanSpace ℝ (Fin 2) ↦ (fischerBurmeister (p 0) (p 1)) ^ 2)
      (0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) 0 := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  refine Asymptotics.isLittleO_iff.mpr fun c hc ↦ ?_
  have hz0 : fischerBurmeister ((0 : EuclideanSpace ℝ (Fin 2)) 0)
      ((0 : EuclideanSpace ℝ (Fin 2)) 1) = 0 := by simp
  filter_upwards [Metric.ball_mem_nhds (0 : EuclideanSpace ℝ (Fin 2)) (by positivity : 0 < c / 9)]
    with h hh
  rw [Metric.mem_ball, dist_zero_right] at hh
  rw [zero_add, hz0, zero_pow two_ne_zero, sub_zero, zero_apply, sub_zero, Real.norm_eq_abs]
  have hnorm_sq : (h 0) ^ 2 + (h 1) ^ 2 = ‖h‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  have hsqrt : √((h 0) ^ 2 + (h 1) ^ 2) = ‖h‖ := by
    rw [hnorm_sq, Real.sqrt_sq (norm_nonneg h)]
  have h0_le : -‖h‖ ≤ h 0 ∧ h 0 ≤ ‖h‖ :=
    abs_le_of_sq_le_sq' (by linarith [sq_nonneg (h 1)]) (norm_nonneg h)
  have h1_le : -‖h‖ ≤ h 1 ∧ h 1 ≤ ‖h‖ :=
    abs_le_of_sq_le_sq' (by linarith [sq_nonneg (h 0)]) (norm_nonneg h)
  have hfb_le : |fischerBurmeister (h 0) (h 1)| ≤ 3 * ‖h‖ := by
    rw [fischerBurmeister_def, hsqrt]
    exact abs_le.mpr ⟨by linarith [h0_le.2, h1_le.2, norm_nonneg h],
      by linarith [h0_le.1, h1_le.1, norm_nonneg h]⟩
  have hsq_le : |(fischerBurmeister (h 0) (h 1)) ^ 2| ≤ 9 * ‖h‖ ^ 2 := by
    rw [abs_of_nonneg (sq_nonneg _), ← sq_abs]
    nlinarith [abs_nonneg (fischerBurmeister (h 0) (h 1))]
  nlinarith [norm_nonneg h]

/-- The squared Fischer–Burmeister function `p ↦ (fischerBurmeister (p 0) (p 1)) ^ 2` is globally
Fréchet differentiable everywhere on `EuclideanSpace ℝ (Fin 2)`. -/
theorem differentiable_sq_fischerBurmeister :
    Differentiable ℝ (fun p : EuclideanSpace ℝ (Fin 2) ↦ (fischerBurmeister (p 0) (p 1)) ^ 2) := by
  intro p
  by_cases hp : p = 0
  · subst hp
    exact hasFDerivAt_sq_fischerBurmeister_zero.differentiableAt
  · exact (differentiableAt_fischerBurmeister_of_ne_zero hp).pow 2

end FischerBurmeisterScalar

section FischerBurmeisterVector

/-- Coordinatewise **Fischer–Burmeister vector map**
`Φ_FB(u, v) i = fischerBurmeister (u i) (v i)`. -/
noncomputable def fischerBurmeisterVec {ι : Type*} (u v : ι → ℝ) (i : ι) : ℝ :=
  fischerBurmeister (u i) (v i)

/-- Definitional expansion of `Complementarity.fischerBurmeisterVec`. -/
theorem fischerBurmeisterVec_def {ι : Type*} (u v : ι → ℝ) :
    fischerBurmeisterVec u v = fun i ↦ fischerBurmeister (u i) (v i) := rfl

/-- Coordinate evaluation of `Complementarity.fischerBurmeisterVec`. -/
@[simp, grind =]
theorem fischerBurmeisterVec_apply {ι : Type*} (u v : ι → ℝ) (i : ι) :
    fischerBurmeisterVec u v i = fischerBurmeister (u i) (v i) := rfl

/-- Symmetry of `Complementarity.fischerBurmeisterVec`. -/
theorem fischerBurmeisterVec_comm {ι : Type*} (u v : ι → ℝ) :
    fischerBurmeisterVec u v = fischerBurmeisterVec v u := by
  ext i; exact fischerBurmeister_comm (u i) (v i)

/-- Root characterization of `Complementarity.fischerBurmeisterVec`: `Φ_FB(u, v) = 0` if and only
if `u ≥ 0`, `v ≥ 0`, and `u i * v i = 0` for all `i`. -/
theorem fischerBurmeisterVec_eq_zero_iff {ι : Type*} {u v : ι → ℝ} :
    fischerBurmeisterVec u v = 0 ↔
      (∀ i, 0 ≤ u i) ∧ (∀ i, 0 ≤ v i) ∧ ∀ i, u i * v i = 0 := by
  rw [funext_iff]
  simp only [fischerBurmeisterVec_apply, Pi.zero_apply, fischerBurmeister_eq_zero_iff]
  exact ⟨fun h ↦ ⟨fun i ↦ (h i).1, fun i ↦ (h i).2.1, fun i ↦ (h i).2.2⟩,
    fun ⟨hu, hv, huv⟩ i ↦ ⟨hu i, hv i, huv i⟩⟩

/-- Nonsmooth equation characterization of `Complementarity.IsNCPSolution` via
`Complementarity.fischerBurmeisterVec`. -/
theorem isNCPSolution_iff_fischerBurmeisterVec_eq_zero {ι : Type*}
    {f : (ι → ℝ) → (ι → ℝ)} {x : ι → ℝ} :
    IsNCPSolution f x ↔ fischerBurmeisterVec x (f x) = 0 := by
  rw [isNCPSolution_iff, fischerBurmeisterVec_eq_zero_iff]

/-- Nonsmooth equation characterization of `Complementarity.IsLCPSolution` via
`Complementarity.fischerBurmeisterVec`. -/
theorem isLCPSolution_iff_fischerBurmeisterVec_eq_zero {ι : Type*} [Fintype ι]
    {M : Matrix ι ι ℝ} {q x : ι → ℝ} :
    IsLCPSolution M q x ↔ fischerBurmeisterVec x (M *ᵥ x + q) = 0 := by
  rw [isLCPSolution_def, isNCPSolution_iff_fischerBurmeisterVec_eq_zero]

/-- The **Fischer–Burmeister merit functional**
`Ψ_FB(f; x) = (1 / 2) * ∑ i, (fischerBurmeister (x i) (f x i)) ^ 2`. -/
noncomputable def fischerBurmeisterMerit {ι : Type*} [Fintype ι]
    (f : (ι → ℝ) → (ι → ℝ)) (x : ι → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∑ i, (fischerBurmeister (x i) (f x i)) ^ 2

/-- Definitional expansion of `Complementarity.fischerBurmeisterMerit`. -/
theorem fischerBurmeisterMerit_def {ι : Type*} [Fintype ι]
    (f : (ι → ℝ) → (ι → ℝ)) (x : ι → ℝ) :
    fischerBurmeisterMerit f x = (1 / 2 : ℝ) * ∑ i, (fischerBurmeister (x i) (f x i)) ^ 2 := rfl

/-- Nonnegativity of `Complementarity.fischerBurmeisterMerit`. -/
theorem fischerBurmeisterMerit_nonneg {ι : Type*} [Fintype ι]
    (f : (ι → ℝ) → (ι → ℝ)) (x : ι → ℝ) : 0 ≤ fischerBurmeisterMerit f x :=
  mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- Zero-merit equivalence for `Complementarity.fischerBurmeisterMerit`: `Ψ_FB(f; x) = 0` if and
only if `x` solves `NCP(f)`. -/
theorem fischerBurmeisterMerit_eq_zero_iff_isNCPSolution {ι : Type*} [Fintype ι]
    {f : (ι → ℝ) → (ι → ℝ)} {x : ι → ℝ} :
    fischerBurmeisterMerit f x = 0 ↔ IsNCPSolution f x := by
  rw [fischerBurmeisterMerit_def, mul_eq_zero, isNCPSolution_iff_fischerBurmeisterVec_eq_zero,
    funext_iff]
  simp only [one_div, inv_eq_zero, OfNat.ofNat_ne_zero, false_or, fischerBurmeisterVec_apply,
    Pi.zero_apply]
  rw [Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _]; simp

/-- Affine specialization of `Complementarity.fischerBurmeisterMerit_eq_zero_iff_isNCPSolution` to
`LCP(M, q)`. -/
theorem fischerBurmeisterMerit_affine_eq_zero_iff_isLCPSolution {ι : Type*} [Fintype ι]
    {M : Matrix ι ι ℝ} {q x : ι → ℝ} :
    fischerBurmeisterMerit (fun v ↦ M *ᵥ v + q) x = 0 ↔ IsLCPSolution M q x := by
  rw [fischerBurmeisterMerit_eq_zero_iff_isNCPSolution, ← isLCPSolution_def]

/-- **Fischer's smooth merit theorem (1992)**: for any globally Fréchet differentiable operator
`F : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι`, the Fischer–Burmeister merit functional is globally
Fréchet differentiable on `EuclideanSpace ℝ ι`. -/
theorem differentiable_fischerBurmeisterMerit_euclidean {ι : Type*} [Fintype ι]
    {F : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} (hF : Differentiable ℝ F) :
    Differentiable ℝ (fun x : EuclideanSpace ℝ ι ↦
      fischerBurmeisterMerit (fun v ↦ (F (WithLp.toLp 2 v)).ofLp) x.ofLp) := by
  have hterm (i : ι) :
      Differentiable ℝ (fun x : EuclideanSpace ℝ ι ↦ (fischerBurmeister (x i) (F x i)) ^ 2) := by
    let pair : EuclideanSpace ℝ ι → EuclideanSpace ℝ (Fin 2) := fun x ↦
      (x i) • EuclideanSpace.single 0 1 + (F x i) • EuclideanSpace.single 1 1
    have hpair_diff : Differentiable ℝ pair :=
      (((EuclideanSpace.proj (𝕜 := ℝ) i).differentiable).smul_const _).add
        ((((EuclideanSpace.proj (𝕜 := ℝ) i).differentiable).comp hF).smul_const _)
    have hcomp : (fun x : EuclideanSpace ℝ ι ↦ (fischerBurmeister (x i) (F x i)) ^ 2) =
        (fun p : EuclideanSpace ℝ (Fin 2) ↦ (fischerBurmeister (p 0) (p 1)) ^ 2) ∘ pair := by
      ext x; simp [pair, EuclideanSpace.single]
    rw [hcomp]
    exact differentiable_sq_fischerBurmeister.comp hpair_diff
  intro x
  change DifferentiableAt ℝ
    (fun y : EuclideanSpace ℝ ι ↦
      (1 / 2 : ℝ) * ∑ i : ι, (fischerBurmeister (y i) (F y i)) ^ 2) x
  exact (DifferentiableAt.fun_sum fun i _ ↦ (hterm i) x).const_mul (1 / 2 : ℝ)

end FischerBurmeisterVector

/-! ### Natural `min`-residual and polyhedral Frank–Wolfe attainment -/

section NatResidual

private lemma min_eq_zero_iff_nonneg_mul_eq_zero {a b : ℝ} :
    min a b = 0 ↔ 0 ≤ a ∧ 0 ≤ b ∧ a * b = 0 := by
  refine ⟨fun hmin ↦ ⟨hmin ▸ min_le_left a b, hmin ▸ min_le_right a b, ?_⟩, ?_⟩
  · rcases min_choice a b with h | h <;> (rw [h] at hmin; simp [hmin])
  · rintro ⟨ha, hb, hab⟩
    rcases mul_eq_zero.mp hab with rfl | rfl
    · exact min_eq_left hb
    · exact min_eq_right ha

/-- Coordinatewise **natural residual vector** `natResidualVec f x i = min (x i) (f x i)`. -/
def natResidualVec {ι : Type*} (f : (ι → ℝ) → (ι → ℝ)) (x : ι → ℝ) (i : ι) : ℝ :=
  min (x i) (f x i)

/-- Definitional expansion of `Complementarity.natResidualVec`. -/
theorem natResidualVec_def {ι : Type*} (f : (ι → ℝ) → (ι → ℝ)) (x : ι → ℝ) :
    natResidualVec f x = fun i ↦ min (x i) (f x i) := rfl

/-- Coordinate evaluation of `Complementarity.natResidualVec`. -/
@[simp, grind =]
theorem natResidualVec_apply {ι : Type*} (f : (ι → ℝ) → (ι → ℝ)) (x : ι → ℝ) (i : ι) :
    natResidualVec f x i = min (x i) (f x i) := rfl

/-- Projected fixed-point residual identity: `min (x i) (f x i) = x i - max (x i - f x i) 0`. -/
theorem natResidualVec_apply_eq_sub_max {ι : Type*} (f : (ι → ℝ) → (ι → ℝ)) (x : ι → ℝ) (i : ι) :
    natResidualVec f x i = x i - max (x i - f x i) 0 := by
  rw [natResidualVec_apply]
  rcases le_total (x i) (f x i) with hle | hge
  · rw [min_eq_left hle, max_eq_right (sub_nonpos.mpr hle), sub_zero]
  · rw [min_eq_right hge, max_eq_left (sub_nonneg.mpr hge), sub_sub_cancel]

/-- Nonsmooth equation characterization of `Complementarity.IsNCPSolution` via
`Complementarity.natResidualVec`. -/
theorem natResidualVec_eq_zero_iff_isNCPSolution {ι : Type*}
    {f : (ι → ℝ) → (ι → ℝ)} {x : ι → ℝ} :
    natResidualVec f x = 0 ↔ IsNCPSolution f x := by
  rw [funext_iff, isNCPSolution_iff]
  simp only [natResidualVec_apply, Pi.zero_apply, min_eq_zero_iff_nonneg_mul_eq_zero]
  exact ⟨fun h ↦ ⟨fun i ↦ (h i).1, fun i ↦ (h i).2.1, fun i ↦ (h i).2.2⟩,
    fun ⟨hx, hfx, hmul⟩ i ↦ ⟨hx i, hfx i, hmul i⟩⟩

/-- The **squared natural residual** merit functional
`natResidualSq f x = (1 / 2) * ∑ i, (min (x i) (f x i)) ^ 2`. -/
noncomputable def natResidualSq {ι : Type*} [Fintype ι] (f : (ι → ℝ) → (ι → ℝ)) (x : ι → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∑ i, (min (x i) (f x i)) ^ 2

/-- Definitional expansion of `Complementarity.natResidualSq`. -/
theorem natResidualSq_def {ι : Type*} [Fintype ι] (f : (ι → ℝ) → (ι → ℝ)) (x : ι → ℝ) :
    natResidualSq f x = (1 / 2 : ℝ) * ∑ i, (min (x i) (f x i)) ^ 2 := rfl

/-- Nonnegativity of `Complementarity.natResidualSq`. -/
theorem natResidualSq_nonneg {ι : Type*} [Fintype ι] (f : (ι → ℝ) → (ι → ℝ)) (x : ι → ℝ) :
    0 ≤ natResidualSq f x :=
  mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- Zero-merit equivalence for `Complementarity.natResidualSq`: `natResidualSq f x = 0` if and only
if `x` solves `NCP(f)`. -/
theorem natResidualSq_eq_zero_iff_isNCPSolution {ι : Type*} [Fintype ι]
    {f : (ι → ℝ) → (ι → ℝ)} {x : ι → ℝ} :
    natResidualSq f x = 0 ↔ IsNCPSolution f x := by
  rw [natResidualSq_def, mul_eq_zero, ← natResidualVec_eq_zero_iff_isNCPSolution, funext_iff]
  simp only [one_div, inv_eq_zero, OfNat.ofNat_ne_zero, false_or, natResidualVec_apply,
    Pi.zero_apply]
  rw [Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _]
  simp

/-- Affine specialization of `Complementarity.natResidualSq_eq_zero_iff_isNCPSolution` to
`LCP(M, q)`. -/
theorem natResidualSq_affine_eq_zero_iff_isLCPSolution {ι : Type*} [Fintype ι]
    {M : Matrix ι ι ℝ} {q x : ι → ℝ} :
    natResidualSq (fun v ↦ M *ᵥ v + q) x = 0 ↔ IsLCPSolution M q x := by
  rw [natResidualSq_eq_zero_iff_isNCPSolution, ← isLCPSolution_def]

/-- Over a finite index set, the nonnegative orthant `{x : ι → ℝ | ∀ i, 0 ≤ x i}` is a convex
polyhedron (`TauCeti.IsConvexPolyhedron`). -/
theorem isConvexPolyhedron_nonnegOrthant (ι : Type*) [Finite ι] :
    TauCeti.IsConvexPolyhedron {x : ι → ℝ | ∀ i, 0 ≤ x i} := by
  let g (i : ι) : (ι → ℝ) →ᴬ[ℝ] ℝ :=
    -(ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) i).toContinuousAffineMap
  have heq : {x : ι → ℝ | ∀ i, 0 ≤ x i} = {x : ι → ℝ | ∀ i, g i x ≤ 0} := by ext x; simp [g]
  rw [heq]
  exact TauCeti.isConvexPolyhedron_setOf_forall g

/-- **Polyhedral global attainment for the squared natural residual**: for any square matrix
`M : Matrix ι ι ℝ`, vector `q : ι → ℝ`, and nonempty convex polyhedron `P ⊆ (ι → ℝ)`
(`TauCeti.IsConvexPolyhedron P`), the merit functional `natResidualSq (fun x ↦ M *ᵥ x + q)` attains
its global minimum on `P` (with no monotonicity, symmetry, or solvability assumption on `(M, q)`).
-/
theorem exists_isMinOn_natResidualSq_affine_of_isConvexPolyhedron
    {ι : Type*} [Fintype ι] (M : Matrix ι ι ℝ) (q : ι → ℝ)
    {P : Set (ι → ℝ)} (hP : TauCeti.IsConvexPolyhedron P) (hne : P.Nonempty) :
    ∃ xStar ∈ P, IsMinOn (natResidualSq (fun x ↦ M *ᵥ x + q)) P xStar := by
  classical
  let φ : (ι → ℝ) → ℝ := natResidualSq (fun x ↦ M *ᵥ x + q)
  let projAff (i : ι) : (ι → ℝ) →ᴬ[ℝ] ℝ :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) i).toContinuousAffineMap
  let rowLin (i : ι) : (ι → ℝ) →L[ℝ] ℝ :=
    ∑ j : ι, M i j • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) j
  let rowAff (i : ι) : (ι → ℝ) →ᴬ[ℝ] ℝ :=
    (rowLin i).toContinuousAffineMap + ContinuousAffineMap.const ℝ (ι → ℝ) (q i)
  have hrowAff (i : ι) (x : ι → ℝ) : rowAff i x = (M *ᵥ x + q) i := by
    simp [rowAff, rowLin, mulVec, dotProduct]
  let ineqAff (J : Finset ι) (i : ι) : (ι → ℝ) →ᴬ[ℝ] ℝ :=
    if i ∈ J then projAff i - rowAff i else rowAff i - projAff i
  let piece (J : Finset ι) : Set (ι → ℝ) :=
    P ∩ {x : ι → ℝ | ∀ i : ι, ineqAff J i x ≤ 0}
  have hpiece_poly (J : Finset ι) : TauCeti.IsConvexPolyhedron (piece J) :=
    hP.inter (TauCeti.isConvexPolyhedron_setOf_forall (ineqAff J))
  let sel (x : ι → ℝ) : Finset ι := Finset.univ.filter fun i ↦ x i ≤ (M *ᵥ x + q) i
  have hsel_mem {x : ι → ℝ} (hx : x ∈ P) : x ∈ piece (sel x) := by
    refine ⟨hx, fun i ↦ ?_⟩
    by_cases hi : i ∈ sel x
    · have hle : x i ≤ (M *ᵥ x + q) i := (Finset.mem_filter.mp hi).2
      simp only [ineqAff, hi, ↓reduceIte, ContinuousAffineMap.sub_apply, projAff,
        ContinuousLinearMap.coe_toContinuousAffineMap, ContinuousLinearMap.proj_apply, hrowAff]
      linarith
    · have hge : (M *ᵥ x + q) i ≤ x i :=
        le_of_not_ge fun hle ↦ hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hle⟩)
      simp only [ineqAff, hi, ↓reduceIte, ContinuousAffineMap.sub_apply, projAff,
        ContinuousLinearMap.coe_toContinuousAffineMap, ContinuousLinearMap.proj_apply, hrowAff]
      linarith
  have hpiece_min (J : Finset ι) (hJ : (piece J).Nonempty) :
      ∃ xJ ∈ piece J, IsMinOn φ (piece J) xJ := by
    let LJ : (ι → ℝ) →ₗ[ℝ] (ι → ℝ) :=
      { toFun := fun u i ↦ if i ∈ J then u i else (M *ᵥ u) i
        map_add' := fun u v ↦ by ext i; by_cases hi : i ∈ J <;> simp [hi, mulVec_add]
        map_smul' := fun r u ↦ by ext i; by_cases hi : i ∈ J <;> simp [hi, mulVec_smul] }
    let cJ : ι → ℝ := fun i ↦ if i ∈ J then 0 else q i
    let BJ : (ι → ℝ) →ₗ[ℝ] (ι → ℝ) →ₗ[ℝ] ℝ :=
      LinearMap.mk₂ ℝ (fun u v ↦ (1 / 2 : ℝ) * ∑ i : ι, LJ u i * LJ v i)
        (fun u w v ↦ by simp only [map_add, Pi.add_apply, add_mul, Finset.sum_add_distrib, mul_add])
        (fun r u v ↦ by
          simp only [map_smul, Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum]; ring)
        (fun u v₁ v₂ ↦ by simp only [map_add, Pi.add_apply, mul_add, Finset.sum_add_distrib])
        (fun r u v ↦ by
          simp only [map_smul, Pi.smul_apply, smul_eq_mul]
          calc (1 / 2 : ℝ) * ∑ i : ι, LJ u i * (r * LJ v i)
              = (1 / 2 : ℝ) * ∑ i : ι, r * (LJ u i * LJ v i) := by
                congr 1; exact Finset.sum_congr rfl fun _ _ ↦ by ring
            _ = r * ((1 / 2 : ℝ) * ∑ i : ι, LJ u i * LJ v i) := by rw [← Finset.mul_sum]; ring)
    let ℓJ : (ι → ℝ) →ₗ[ℝ] ℝ :=
      { toFun := fun u ↦ ∑ i : ι, cJ i * LJ u i
        map_add' := fun u w ↦ by simp only [map_add, Pi.add_apply, mul_add, Finset.sum_add_distrib]
        map_smul' := fun r u ↦ by
          simp only [map_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_left_comm _ r,
            ← Finset.mul_sum] }
    let c0J : ℝ := (1 / 2 : ℝ) * ∑ i : ι, (cJ i) ^ 2
    have hquad_eq (x : ι → ℝ) :
        BJ x x + ℓJ x + c0J = (1 / 2 : ℝ) * ∑ i : ι, (LJ x i + cJ i) ^ 2 := by
      simp only [BJ, LinearMap.mk₂_apply, ℓJ, c0J, LinearMap.coe_mk, AddHom.coe_mk]
      have hsum : (∑ i : ι, (LJ x i + cJ i) ^ 2) =
          (∑ i : ι, LJ x i * LJ x i) + 2 * (∑ i : ι, cJ i * LJ x i) + ∑ i : ι, (cJ i) ^ 2 := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ ↦ by ring
      rw [hsum]; ring
    have hφ_on {x : ι → ℝ} (hx : x ∈ piece J) : φ x = BJ x x + ℓJ x + c0J := by
      rw [hquad_eq]; dsimp only [φ, natResidualSq]; congr 1
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hineq := hx.2 i
      by_cases hi : i ∈ J
      · simp only [ineqAff, hi, ↓reduceIte, ContinuousAffineMap.sub_apply, projAff,
          ContinuousLinearMap.coe_toContinuousAffineMap, ContinuousLinearMap.proj_apply,
          hrowAff] at hineq
        change (min (x i) ((M *ᵥ x + q) i)) ^ 2 = (LJ x i + cJ i) ^ 2
        rw [min_eq_left (by linarith)]; simp [LJ, cJ, hi]
      · simp only [ineqAff, hi, ↓reduceIte, ContinuousAffineMap.sub_apply, projAff,
          ContinuousLinearMap.coe_toContinuousAffineMap, ContinuousLinearMap.proj_apply,
          hrowAff] at hineq
        change (min (x i) ((M *ᵥ x + q) i)) ^ 2 = (LJ x i + cJ i) ^ 2
        rw [min_eq_right (by linarith)]; simp [LJ, cJ, hi, Pi.add_apply]
    have hbdd : BddBelow ((fun x ↦ BJ x x + ℓJ x + c0J) '' piece J) := by
      refine ⟨0, ?_⟩; rintro _ ⟨x, -, rfl⟩; dsimp only; rw [hquad_eq]
      exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    obtain ⟨xJ, hxJ, hminJ⟩ :=
      Optimization.exists_isMinOn_quad_of_isConvexPolyhedron (hpiece_poly J) hJ BJ ℓJ c0J hbdd
    refine ⟨xJ, hxJ, fun y hy ↦ ?_⟩
    change φ xJ ≤ φ y; rw [hφ_on hxJ, hφ_on hy]; exact hminJ hy
  let activePieces : Finset (Finset ι) := Finset.univ.filter fun J ↦ (piece J).Nonempty
  obtain ⟨x₀, hx₀⟩ := hne
  have hex_cand : ∀ J : activePieces, ∃ xJ ∈ piece J.val, IsMinOn φ (piece J.val) xJ :=
    fun J ↦ hpiece_min J.val (Finset.mem_filter.mp J.property).2
  choose xCand hxCand_mem hxCand_min using hex_cand
  obtain ⟨JStar, _, hJStar_min⟩ :=
    Finset.exists_min_image Finset.univ (fun J : activePieces ↦ φ (xCand J))
      ⟨⟨sel x₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨x₀, hsel_mem hx₀⟩⟩⟩,
        Finset.mem_univ _⟩
  refine ⟨xCand JStar, (hxCand_mem JStar).1, fun y hy ↦ ?_⟩
  let Jy : activePieces :=
    ⟨sel y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨y, hsel_mem hy⟩⟩⟩
  exact (hJStar_min Jy (Finset.mem_univ Jy)).trans (hxCand_min Jy (hsel_mem hy))

/-- Nonnegative-orthant specialization of
`Complementarity.exists_isMinOn_natResidualSq_affine_of_isConvexPolyhedron`: for every `M` and `q`,
`natResidualSq (fun x ↦ M *ᵥ x + q)` attains a global minimum on `{x : ι → ℝ | ∀ i, 0 ≤ x i}`. -/
theorem exists_isMinOn_natResidualSq_affine_nonnegOrthant
    {ι : Type*} [Fintype ι] (M : Matrix ι ι ℝ) (q : ι → ℝ) :
    ∃ xStar ∈ {x : ι → ℝ | ∀ i, 0 ≤ x i},
      IsMinOn (natResidualSq (fun x ↦ M *ᵥ x + q)) {x : ι → ℝ | ∀ i, 0 ≤ x i} xStar :=
  exists_isMinOn_natResidualSq_affine_of_isConvexPolyhedron M q
    (isConvexPolyhedron_nonnegOrthant ι) ⟨0, fun _ ↦ le_rfl⟩

/-- Euclidean-space corollary of
`Complementarity.exists_isMinOn_natResidualSq_affine_of_isConvexPolyhedron` for any nonempty
`TauCeti.IsConvexPolyhedron` in `EuclideanSpace ℝ ι`. -/
theorem exists_isMinOn_natResidualSq_affine_euclidean_of_isConvexPolyhedron
    {ι : Type*} [Fintype ι] (M : Matrix ι ι ℝ) (q : ι → ℝ)
    {P : Set (EuclideanSpace ℝ ι)} (hP : TauCeti.IsConvexPolyhedron P) (hne : P.Nonempty) :
    ∃ xStar ∈ P,
      IsMinOn (fun x : EuclideanSpace ℝ ι ↦ natResidualSq (fun v ↦ M *ᵥ v + q) x.ofLp) P xStar := by
  let A : (ι → ℝ) →ᴬ[ℝ] EuclideanSpace ℝ ι :=
    (EuclideanSpace.equiv ι ℝ).symm.toContinuousLinearMap.toContinuousAffineMap
  have hA_apply (v : ι → ℝ) : A v = WithLp.toLp 2 v := rfl
  obtain ⟨x₀, hx₀⟩ := hne
  have hpre_ne : (A ⁻¹' P).Nonempty := ⟨x₀.ofLp, by simpa [hA_apply] using hx₀⟩
  obtain ⟨vStar, hvStar, hmin⟩ :=
    exists_isMinOn_natResidualSq_affine_of_isConvexPolyhedron M q (hP.preimage A) hpre_ne
  refine ⟨WithLp.toLp 2 vStar, hvStar, fun y hy ↦ ?_⟩
  have hy_pre : y.ofLp ∈ A ⁻¹' P := by simpa [hA_apply] using hy
  exact hmin hy_pre

end NatResidual

/-! ### Two-dimensional separation and sharpness witnesses -/

section Witnesses

/-- Concrete `Fin 2` separation witness (`M = 0`, `q = ![-1, -1]` on `ℝ₊²`):
1. `LCP(M, q)` has no solution;
2. `natResidualSq` attains its strictly positive global minimum `1` on `ℝ₊²` at `![1, 1]`;
3. `fischerBurmeisterMerit` strictly decreases along `x ↦ ![x 0 + 1, x 1 + 1]` on `ℝ₊²` and
   attains no minimum on `ℝ₊²`. -/
theorem exists_inconsistent_lcp_natResidualSq_fin_two :
    let M : Matrix (Fin 2) (Fin 2) ℝ := 0
    let q : Fin 2 → ℝ := ![-1, -1]
    let P : Set (Fin 2 → ℝ) := {x | ∀ i, 0 ≤ x i}
    (¬ ∃ x : Fin 2 → ℝ, IsLCPSolution M q x) ∧
    ![(1 : ℝ), 1] ∈ P ∧
    natResidualSq (fun v ↦ M *ᵥ v + q) ![(1 : ℝ), 1] = 1 ∧
    IsMinOn (natResidualSq (fun v ↦ M *ᵥ v + q)) P ![(1 : ℝ), 1] ∧
    (∀ x ∈ P,
      fischerBurmeisterMerit (fun v ↦ M *ᵥ v + q) ![x 0 + 1, x 1 + 1] <
        fischerBurmeisterMerit (fun v ↦ M *ᵥ v + q) x) ∧
    ¬ ∃ yStar ∈ P, IsMinOn (fischerBurmeisterMerit (fun v ↦ M *ᵥ v + q)) P yStar := by
  intro M q P
  have hno_sol : ¬ ∃ x : Fin 2 → ℝ, IsLCPSolution M q x := by
    rintro ⟨x, hx⟩
    rw [isLCPSolution_iff] at hx
    have h0 := hx.2.1 0
    simp [M, q] at h0
    linarith
  have hmem11 : ![(1 : ℝ), 1] ∈ P := fun i ↦ by fin_cases i <;> norm_num
  have hnat_on {y : Fin 2 → ℝ} (hy : y ∈ P) :
      natResidualSq (fun v ↦ M *ᵥ v + q) y = 1 := by
    have h0 : min (y 0) (-1 : ℝ) = -1 := min_eq_right (by linarith [hy 0])
    have h1 : min (y 1) (-1 : ℝ) = -1 := min_eq_right (by linarith [hy 1])
    simp [natResidualSq_def, M, q, Fin.sum_univ_two, h0, h1]
    norm_num
  have hval11 : natResidualSq (fun v ↦ M *ᵥ v + q) ![(1 : ℝ), 1] = 1 := hnat_on hmem11
  have hmin_nat : IsMinOn (natResidualSq (fun v ↦ M *ᵥ v + q)) P ![(1 : ℝ), 1] :=
    fun y hy ↦ by change _ ≤ _; rw [hval11, hnat_on hy]
  have hprod (s : ℝ) : (√(s ^ 2 + 1) - s) * (√(s ^ 2 + 1) + s) = 1 := by
    calc (√(s ^ 2 + 1) - s) * (√(s ^ 2 + 1) + s)
        = √(s ^ 2 + 1) ^ 2 - s ^ 2 := by ring
      _ = (s ^ 2 + 1) - s ^ 2 := by rw [Real.sq_sqrt (by positivity)]
      _ = 1 := by ring
  have hfb_step {a : ℝ} (ha : 0 ≤ a) :
      (fischerBurmeister (a + 1) (-1)) ^ 2 < (fischerBurmeister a (-1)) ^ 2 := by
    have hden1_pos : 0 < √(a ^ 2 + 1) + a := by
      linarith [Real.sqrt_pos.mpr (by positivity : (0 : ℝ) < a ^ 2 + 1)]
    have hden2_gt : √(a ^ 2 + 1) + a < √((a + 1) ^ 2 + 1) + (a + 1) := by
      linarith [Real.sqrt_lt_sqrt (by positivity : (0 : ℝ) ≤ a ^ 2 + 1)
        (by nlinarith : a ^ 2 + 1 < (a + 1) ^ 2 + 1)]
    have hu_pos : 0 < √((a + 1) ^ 2 + 1) - (a + 1) := by
      by_contra hle; push Not at hle
      linarith [mul_nonpos_of_nonpos_of_nonneg hle (by linarith : 0 ≤ √((a + 1) ^ 2 + 1) + (a + 1)),
        hprod (a + 1)]
    have hlt_diff : √((a + 1) ^ 2 + 1) - (a + 1) < √(a ^ 2 + 1) - a := by
      refine lt_of_mul_lt_mul_right ?_ hden1_pos.le
      calc (√((a + 1) ^ 2 + 1) - (a + 1)) * (√(a ^ 2 + 1) + a)
          < (√((a + 1) ^ 2 + 1) - (a + 1)) * (√((a + 1) ^ 2 + 1) + (a + 1)) :=
            mul_lt_mul_of_pos_left hden2_gt hu_pos
        _ = (√(a ^ 2 + 1) - a) * (√(a ^ 2 + 1) + a) := by rw [hprod, hprod]
    have hfb1 : fischerBurmeister (a + 1) (-1) = 1 + (√((a + 1) ^ 2 + 1) - (a + 1)) := by
      rw [fischerBurmeister_def]; norm_num; ring
    have hfb0 : fischerBurmeister a (-1) = 1 + (√(a ^ 2 + 1) - a) := by
      rw [fischerBurmeister_def]; norm_num; ring
    rw [hfb1, hfb0]; nlinarith
  have hstrict : ∀ x ∈ P,
      fischerBurmeisterMerit (fun v ↦ M *ᵥ v + q) ![x 0 + 1, x 1 + 1] <
        fischerBurmeisterMerit (fun v ↦ M *ᵥ v + q) x := fun x hx ↦ by
    simp only [fischerBurmeisterMerit_def, M, q, zero_mulVec, zero_add, Fin.sum_univ_two,
      Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one]
    linarith [hfb_step (hx 0), hfb_step (hx 1)]
  have hno_min_fb : ¬ ∃ yStar ∈ P,
      IsMinOn (fischerBurmeisterMerit (fun v ↦ M *ᵥ v + q)) P yStar := by
    rintro ⟨yStar, hyStar, hmin⟩
    have hshift_mem : ![yStar 0 + 1, yStar 1 + 1] ∈ P := fun i ↦ by
      fin_cases i <;> simp <;> linarith [hyStar 0, hyStar 1]
    exact (hstrict yStar hyStar).not_ge (hmin hshift_mem)
  exact ⟨hno_sol, hmem11, hval11, hmin_nat, hstrict, hno_min_fb⟩

/-- Nonlinear sharpness witness for
`Complementarity.exists_isMinOn_natResidualSq_affine_of_isConvexPolyhedron`: for the smooth
rational map `f(x₀, x₁) = (-(1 + x₀²)⁻¹, -(1 + x₁²)⁻¹)` on `ℝ₊²`, `NCP(f)` has no solution and
`natResidualSq f` attains no minimum on `ℝ₊²`. -/
theorem not_exists_isMinOn_natResidualSq_nonlinear_fin_two :
    let f : (Fin 2 → ℝ) → (Fin 2 → ℝ) :=
      fun x ↦ ![-(1 + (x 0) ^ 2)⁻¹, -(1 + (x 1) ^ 2)⁻¹]
    let P : Set (Fin 2 → ℝ) := {x | ∀ i, 0 ≤ x i}
    (¬ ∃ x : Fin 2 → ℝ, IsNCPSolution f x) ∧
    ¬ ∃ xStar ∈ P, IsMinOn (natResidualSq f) P xStar := by
  intro f P
  have hno_sol : ¬ ∃ x : Fin 2 → ℝ, IsNCPSolution f x := by
    rintro ⟨x, hx⟩
    rw [isNCPSolution_iff] at hx
    linarith [show 0 ≤ -(1 + (x 0) ^ 2)⁻¹ by simpa [f] using hx.2.1 0,
      inv_pos.mpr (by positivity : (0 : ℝ) < 1 + (x 0) ^ 2)]
  have hmin_coord {t : ℝ} (ht : 0 ≤ t) : min t (-(1 + t ^ 2)⁻¹) = -(1 + t ^ 2)⁻¹ :=
    min_eq_right (by linarith [neg_neg_of_pos (inv_pos.mpr (by positivity : (0 : ℝ) < 1 + t ^ 2))])
  have hval {x : Fin 2 → ℝ} (hx : x ∈ P) :
      natResidualSq f x =
        (1 / 2 : ℝ) * (((1 + (x 0) ^ 2)⁻¹) ^ 2 + ((1 + (x 1) ^ 2)⁻¹) ^ 2) := by
    simp only [natResidualSq_def, f, Fin.sum_univ_two, Fin.isValue, Matrix.cons_val_zero,
      Matrix.cons_val_one, hmin_coord (hx 0), hmin_coord (hx 1), neg_sq]
  have hcoord_lt {a : ℝ} (ha : 0 ≤ a) :
      ((1 + (a + 1) ^ 2)⁻¹) ^ 2 < ((1 + a ^ 2)⁻¹) ^ 2 := by
    nlinarith [inv_strictAnti₀ (by positivity : (0 : ℝ) < 1 + a ^ 2)
      (by nlinarith : 1 + a ^ 2 < 1 + (a + 1) ^ 2),
      inv_pos.mpr (by positivity : (0 : ℝ) < 1 + (a + 1) ^ 2)]
  refine ⟨hno_sol, ?_⟩
  rintro ⟨xStar, hxStar, hmin⟩
  let y : Fin 2 → ℝ := ![xStar 0 + 1, xStar 1 + 1]
  have hy : y ∈ P := fun i ↦ by fin_cases i <;> simp [y] <;> linarith [hxStar 0, hxStar 1]
  have hle : natResidualSq f xStar ≤ natResidualSq f y := hmin hy
  rw [hval hxStar, hval hy] at hle
  simp only [y, Matrix.cons_val_zero, Matrix.cons_val_one] at hle
  linarith [hcoord_lt (hxStar 0), hcoord_lt (hxStar 1)]

/-- Concrete mixed complementarity witness on `WithLp 2 (ℝ × EuclideanSpace ℝ (Fin 2))` exhibiting
simultaneous active equality (`G₁(p*) = 0`), active primal coordinate (`x₀ = 1 > 0`,
`G₂(p*)₀ = 0`), and inactive primal coordinate (`x₁ = 0`, `G₂(p*)₁ = 1 > 0`). -/
theorem exists_isVariationalInequalitySol_mixedOrthantCone_fin_two :
    ∃ (G : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin 2)) → WithLp 2 (ℝ × EuclideanSpace ℝ (Fin 2)))
      (pStar : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin 2))),
      GameTheory.IsVariationalInequalitySol (mixedOrthantCone ℝ (Fin 2)) G pStar ∧
      (WithLp.ofLp (G pStar)).1 = 0 ∧
      0 < (WithLp.ofLp pStar).2 0 ∧
      (WithLp.ofLp (G pStar)).2 0 = 0 ∧
      (WithLp.ofLp pStar).2 1 = 0 ∧
      0 < (WithLp.ofLp (G pStar)).2 1 := by
  let G : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin 2)) → WithLp 2 (ℝ × EuclideanSpace ℝ (Fin 2)) :=
    fun p ↦
      let ux := WithLp.ofLp p
      WithLp.toLp 2 (ux.2 0 + ux.2 1 - 1,
        WithLp.toLp 2 ![ux.2 0 - ux.1, ux.2 1 - ux.1 + 2])
  let pStar : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin 2)) :=
    WithLp.toLp 2 (1, WithLp.toLp 2 ![1, 0])
  refine ⟨G, pStar, ?_, by norm_num [G, pStar], by norm_num [pStar], by norm_num [G, pStar],
    by norm_num [pStar], by norm_num [G, pStar]⟩
  rw [isVariationalInequalitySol_mixedOrthantCone_iff]
  refine ⟨by norm_num [G, pStar], fun i ↦ by fin_cases i <;> norm_num [pStar],
    fun i ↦ by fin_cases i <;> norm_num [G, pStar],
    fun i ↦ by fin_cases i <;> norm_num [G, pStar]⟩

end Witnesses

end Complementarity
