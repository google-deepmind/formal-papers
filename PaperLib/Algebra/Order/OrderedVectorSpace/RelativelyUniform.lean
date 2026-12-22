/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Algebra.VectorLattice.OrderConvergence
public import PaperLib.Algebra.VectorLattice.OrderBounded
public import PaperLib.Analysis.Normed.BanachLattice.OrderedCone

/-!
# Relatively Uniform Convergence and Order-Bounded Operators on Ordered Vector Spaces

This module develops relatively uniform (`ru`-) convergence on real ordered vector spaces,
building on `PaperLib.Algebra.VectorLattice.OrderConvergence`,
`PaperLib.Algebra.VectorLattice.OrderBounded`, and
`PaperLib.Analysis.Normed.BanachLattice.OrderedCone`. All results are proved unconditionally
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Relatively uniform convergence (`RuTendstoWith`, `RuTendsto`)**: regulator-explicit and
   `ε > 0` / `n > 0` characterizations, linearity, squeezing, eventual order boundedness,
   uniqueness in almost Archimedean ordered vector spaces, implication of `OrderTendsto` in
   Archimedean spaces and norm convergence under `IsNormalCone`, preservation under positive
   linear maps, and the sharpness counterexample on `Order.WithCone almostArchCone`.
2. **Cauchy nets, closedness, density, and sequential reduction**: `IsRuCauchyWith`, `IsRuCauchy`,
   `IsRuClosed`, `IsRuDense`, `IsRuComplete`, and their sequential equivalences.
3. **Preservation under order-bounded linear maps**: uniform `ru`-convergence under families of
   linear maps uniformly order-bounded on `[-u, u]` and preservation of `ru`-convergence under
   order-bounded linear maps into directed ordered vector spaces.

## Main definitions

- `OrderedVectorSpace.RuTendstoWith`, `OrderedVectorSpace.RuTendsto`: regulator-explicit and
  existential relatively uniform convergence of nets.
- `OrderedVectorSpace.IsRuCauchyWith`, `OrderedVectorSpace.IsRuCauchy`: regulator-explicit and
  existential `ru`-Cauchy nets.
- `OrderedVectorSpace.IsRuClosed`, `OrderedVectorSpace.IsRuDense`,
  `OrderedVectorSpace.IsRuComplete`: `ru`-closed, `ru`-dense, and `ru`-complete subsets.
- `OrderedVectorSpace.AlmostArchNorm.instNormedAddCommGroupAlmostArchCone`,
  `OrderedVectorSpace.AlmostArchNorm.instNormedSpaceAlmostArchCone`: scoped supremum norm on
  `Order.WithCone almostArchCone`.

## Main results

- `OrderedVectorSpace.ruTendstoWith_iff_forall_pos`,
  `OrderedVectorSpace.ruTendstoWith_iff_forall_nat`: `ε > 0` and positive-integer
  characterizations of `RuTendstoWith`.
- `OrderedVectorSpace.RuTendstoWith.unique_of_isAlmostArchimedeanOVS`,
  `OrderedVectorSpace.RuTendsto.unique_of_isAlmostArchimedeanOVS`: uniqueness of `ru`-limits in
  almost Archimedean ordered vector spaces.
- `OrderedVectorSpace.RuTendstoWith.orderTendsto_of_isArchimedeanOVS`,
  `OrderedVectorSpace.RuTendstoWith.tendsto_of_isNormalCone`: implication of order convergence in
  Archimedean spaces and norm convergence under cone normality.
- `OrderedVectorSpace.isNormalCone_almostArchCone`,
  `OrderedVectorSpace.ruTendstoWith_inv_succ_almostArchCone`,
  `OrderedVectorSpace.not_orderTendsto_inv_succ_almostArchCone`: sharpness of the Archimedean
  hypothesis showing `ru`-convergence does not imply order convergence in a normal-cone almost
  Archimedean space.
- `OrderedVectorSpace.isRuCauchyWith_iff`, `OrderedVectorSpace.isRuClosed_iff_seq`,
  `OrderedVectorSpace.isRuDense_iff_seq`, `OrderedVectorSpace.isRuComplete_iff_seq`,
  `OrderedVectorSpace.IsRuComplete.isRuClosed`: sequential reductions for `ru`-Cauchyness,
  `ru`-closedness, `ru`-density, and `ru`-completeness.
- `OrderedVectorSpace.RuTendstoWith.comp_uniform_order_bounds`,
  `OrderedVectorSpace.RuTendstoWith.comp_linearMap_of_bdd_Icc`,
  `LinearMap.IsOrderBounded.ruTendstoWith`, `LinearMap.IsOrderBounded.ruTendsto`: preservation of
  `ru`-convergence under order-bounded linear maps.

## References

- C. D. Aliprantis and R. Tourky, *Cones and Duality*, American Mathematical Society, Providence,
  RI, 2007 (`doi:10.1090/gsm/084`).
- C. D. Aliprantis and O. Burkinshaw, *Positive Operators*, Springer, Dordrecht, 2006
  (`doi:10.1007/978-1-4020-5008-4`).
- A. Kalauch and O. van Gaans, *Pre-Riesz Spaces*, De Gruyter, Berlin, 2018
  (`doi:10.1515/9783110476293`).
- D. H. Fremlin, *Topological Riesz Spaces and Measure Theory*, Cambridge University Press, 1974
  (`doi:10.1017/cbo9780511897207`).
* Eduard Emelyanov, Nazife Erkursun-Ozcan, Svetlana Gorokhova, *Relatively uniformly continuous
  semigroups on ordered vector spaces*, arXiv:2412.21074 (2024) (source licensed under CC BY
  4.0).

## Tags

ordered vector space, relatively uniform convergence, ru-completeness, normal cone,
order-bounded operator
-/

public section

namespace OrderedVectorSpace

open PaperLib.OrderedVectorSpace

private lemma fact_isPointed_almostArchCone_ru : Fact almostArchCone.IsPointed :=
  ⟨isPointed_almostArchCone⟩

attribute [local instance] fact_isPointed_almostArchCone_ru

private lemma smul_le_smul_right_of_nonneg' {X : Type*} [AddCommGroup X] [Preorder X]
    [IsOrderedAddMonoid X] [Module ℝ X] [PosSMulMono ℝ X] {r s : ℝ} {u : X}
    (hrs : r ≤ s) (hu : 0 ≤ u) : r • u ≤ s • u :=
  sub_nonneg.mp (by rw [← sub_smul]; exact smul_nonneg (sub_nonneg.mpr hrs) hu)

private lemma nat_inv_add_one_le {n m : ℕ} (h : m ≤ n) :
    ((n + 1 : ℕ) : ℝ)⁻¹ ≤ ((m + 1 : ℕ) : ℝ)⁻¹ :=
  (inv_le_inv₀ (Nat.cast_pos.mpr (Nat.succ_pos n))
    (Nat.cast_pos.mpr (Nat.succ_pos m))).mpr (Nat.cast_le.mpr (Nat.add_le_add_right h 1))

private lemma two_mul_nat_add_one_inv (n : ℕ) :
    2 * (((2 * n + 1 + 1 : ℕ) : ℝ)⁻¹) = ((n + 1 : ℕ) : ℝ)⁻¹ := by
  have h : ((2 * n + 1 + 1 : ℕ) : ℝ) = 2 * ((n + 1 : ℕ) : ℝ) := by push_cast; ring
  rw [h, mul_inv, ← mul_assoc, mul_inv_cancel₀ two_ne_zero, one_mul]

private lemma exists_monotone_ge_pair {Γ : Type*} [Preorder Γ] [IsDirectedOrder Γ]
    (α₀ β₀ : ℕ → Γ) :
    ∃ γ₀ : ℕ → Γ, Monotone γ₀ ∧ ∀ n : ℕ, α₀ n ≤ γ₀ n ∧ β₀ n ≤ γ₀ n := by
  let step : ℕ → Γ → Γ := fun n prev ↦
    (exists_ge_ge prev (exists_ge_ge (α₀ (n + 1)) (β₀ (n + 1))).choose).choose
  let γ₀ : ℕ → Γ := Nat.rec (exists_ge_ge (α₀ 0) (β₀ 0)).choose step
  have hstep : ∀ n prev, prev ≤ step n prev ∧ α₀ (n + 1) ≤ step n prev ∧
      β₀ (n + 1) ≤ step n prev := fun n prev ↦ by
    have h1 := (exists_ge_ge prev (exists_ge_ge (α₀ (n + 1)) (β₀ (n + 1))).choose).choose_spec
    have h2 := (exists_ge_ge (α₀ (n + 1)) (β₀ (n + 1))).choose_spec
    exact ⟨h1.1, h2.1.trans h1.2, h2.2.trans h1.2⟩
  refine ⟨γ₀, monotone_nat_of_le_succ fun n ↦ (hstep n (γ₀ n)).1, fun n ↦ ?_⟩
  cases n with
  | zero => exact (exists_ge_ge (α₀ 0) (β₀ 0)).choose_spec
  | succ k => exact ⟨(hstep k (γ₀ k)).2.1, (hstep k (γ₀ k)).2.2⟩

private lemma exists_monotone_ge {Γ : Type*} [Preorder Γ] [IsDirectedOrder Γ] (β : ℕ → Γ) :
    ∃ α₀ : ℕ → Γ, Monotone α₀ ∧ ∀ n : ℕ, β n ≤ α₀ n :=
  let ⟨α₀, hm, h⟩ := exists_monotone_ge_pair β β
  ⟨α₀, hm, fun n ↦ (h n).1⟩

/-- Bridge between order-theoretic directedness and `IsGeneratingCone` on ordered abelian groups.
-/
theorem isDirectedOrder_iff_isGeneratingCone {X : Type*} [AddCommGroup X] [Preorder X]
    [IsOrderedAddMonoid X] :
    IsDirectedOrder X ↔ IsGeneratingCone X :=
  isDirectedOrder_iff_sub_nonneg.trans (isGeneratingCone_iff X).symm

/-! ### Relatively Uniform Convergence -/

section RuTendsto

/-- Regulator-explicit relatively uniform convergence of a net `x : Γ → X` to `a` with regulator
`u`: there exists a monotone sequence `α₀ : ℕ → Γ` such that
`-(((n + 1 : ℕ) : ℝ)⁻¹ • u) ≤ x α - a ≤ ((n + 1 : ℕ) : ℝ)⁻¹ • u` for all `α ≥ α₀ n`. -/
@[expose] def RuTendstoWith {Γ X : Type*} [Preorder Γ] [AddCommGroup X] [PartialOrder X]
    [Module ℝ X] (x : Γ → X) (a u : X) : Prop :=
  ∃ α₀ : ℕ → Γ, Monotone α₀ ∧
    ∀ n : ℕ, ∀ α ≥ α₀ n,
      -(((n + 1 : ℕ) : ℝ)⁻¹ • u) ≤ x α - a ∧ x α - a ≤ ((n + 1 : ℕ) : ℝ)⁻¹ • u

/-- Definitional unfolding of `OrderedVectorSpace.RuTendstoWith`. -/
lemma ruTendstoWith_def {Γ X : Type*} [Preorder Γ] [AddCommGroup X] [PartialOrder X]
    [Module ℝ X] (x : Γ → X) (a u : X) :
    RuTendstoWith x a u =
      (∃ α₀ : ℕ → Γ, Monotone α₀ ∧
        ∀ n : ℕ, ∀ α ≥ α₀ n,
          -(((n + 1 : ℕ) : ℝ)⁻¹ • u) ≤ x α - a ∧ x α - a ≤ ((n + 1 : ℕ) : ℝ)⁻¹ • u) := rfl

/-- Unfolding characterization of `OrderedVectorSpace.RuTendstoWith`. -/
lemma ruTendstoWith_iff {Γ X : Type*} [Preorder Γ] [AddCommGroup X] [PartialOrder X]
    [Module ℝ X] {x : Γ → X} {a u : X} :
    RuTendstoWith x a u ↔
      ∃ α₀ : ℕ → Γ, Monotone α₀ ∧
        ∀ n : ℕ, ∀ α ≥ α₀ n,
          -(((n + 1 : ℕ) : ℝ)⁻¹ • u) ≤ x α - a ∧ x α - a ≤ ((n + 1 : ℕ) : ℝ)⁻¹ • u := Iff.rfl

/-- Relatively uniform convergence of a net `x : Γ → X` to `a` (`x_α →^{ru} a`): there exists
some regulator `u : X` with `RuTendstoWith x a u`. -/
@[expose] def RuTendsto {Γ X : Type*} [Preorder Γ] [AddCommGroup X] [PartialOrder X] [Module ℝ X]
    (x : Γ → X) (a : X) : Prop :=
  ∃ u : X, RuTendstoWith x a u

/-- Definitional unfolding of `OrderedVectorSpace.RuTendsto`. -/
lemma ruTendsto_def {Γ X : Type*} [Preorder Γ] [AddCommGroup X] [PartialOrder X] [Module ℝ X]
    (x : Γ → X) (a : X) :
    RuTendsto x a = ∃ u : X, RuTendstoWith x a u := rfl

/-- Unfolding characterization of `OrderedVectorSpace.RuTendsto`. -/
lemma ruTendsto_iff {Γ X : Type*} [Preorder Γ] [AddCommGroup X] [PartialOrder X] [Module ℝ X]
    {x : Γ → X} {a : X} :
    RuTendsto x a ↔ ∃ u : X, RuTendstoWith x a u := Iff.rfl

private lemma nonneg_of_neg_le_self {X : Type*} [AddCommGroup X] [PartialOrder X]
    [IsOrderedAddMonoid X] [Module ℝ X] [PosSMulMono ℝ X] {u : X} (h : -u ≤ u) : 0 ≤ u := by
  have h2 : 0 ≤ (2 : ℝ) • u := by
    rw [show (2 : ℝ) = 1 + 1 by norm_num, add_smul, one_smul]
    exact (neg_add_cancel u).symm.trans_le (add_le_add h le_rfl)
  simpa [smul_smul] using smul_le_smul_of_nonneg_left h2 (by norm_num : (0 : ℝ) ≤ (2 : ℝ)⁻¹)

/-- Every regulator `u` witnessing `RuTendstoWith x a u` is automatically nonnegative. -/
theorem RuTendstoWith.nonneg {Γ X : Type*} [Preorder Γ] [AddCommGroup X] [PartialOrder X]
    [IsOrderedAddMonoid X] [Module ℝ X] [PosSMulMono ℝ X] {x : Γ → X} {a u : X}
    (h : RuTendstoWith x a u) : 0 ≤ u := by
  obtain ⟨α₀, _, hα₀⟩ := h
  obtain ⟨hlo, hhi⟩ := hα₀ 0 (α₀ 0) le_rfl
  simp only [zero_add, Nat.cast_one, inv_one, one_smul] at hlo hhi
  exact nonneg_of_neg_le_self (hlo.trans hhi)

/-- Forgetting the explicit regulator turns `RuTendstoWith x a u` into `RuTendsto x a`. -/
theorem RuTendstoWith.ruTendsto {Γ X : Type*} [Preorder Γ] [AddCommGroup X] [PartialOrder X]
    [Module ℝ X] {x : Γ → X} {a u : X} (h : RuTendstoWith x a u) : RuTendsto x a :=
  ⟨u, h⟩

/-- Real-`ε` characterization of `RuTendstoWith x a u` on a directed index set. -/
theorem ruTendstoWith_iff_forall_pos {Γ X : Type*} [Preorder Γ] [IsDirectedOrder Γ]
    [AddCommGroup X] [PartialOrder X] [IsOrderedAddMonoid X] [Module ℝ X] [PosSMulMono ℝ X]
    {x : Γ → X} {a u : X} :
    RuTendstoWith x a u ↔
      0 ≤ u ∧ ∀ ε : ℝ, 0 < ε → ∃ α₀ : Γ, ∀ α ≥ α₀, -(ε • u) ≤ x α - a ∧ x α - a ≤ ε • u := by
  refine ⟨fun h ↦ ⟨h.nonneg, fun ε hε ↦ ?_⟩, fun ⟨_, h⟩ ↦ ?_⟩
  · have hu : 0 ≤ u := h.nonneg
    obtain ⟨α₀, _, hα₀⟩ := h
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
    have hle : ((n + 1 : ℕ) : ℝ)⁻¹ ≤ ε := by simpa [one_div] using hn.le
    refine ⟨α₀ n, fun α hα ↦ ?_⟩
    have hsmul : ((n + 1 : ℕ) : ℝ)⁻¹ • u ≤ ε • u := smul_le_smul_right_of_nonneg' hle hu
    obtain ⟨hlo, hhi⟩ := hα₀ n α hα
    exact ⟨(neg_le_neg hsmul).trans hlo, hhi.trans hsmul⟩
  · choose β hβ using fun n : ℕ ↦ h ((n + 1 : ℕ) : ℝ)⁻¹ (inv_pos.mpr (Nat.cast_pos.mpr
      (Nat.succ_pos n)))
    obtain ⟨α₀, hmono, hge⟩ := exists_monotone_ge β
    exact ⟨α₀, hmono, fun n α hα ↦ hβ n α ((hge n).trans hα)⟩

/-- Positive-integer characterization of `RuTendstoWith x a u` on a directed index set. -/
theorem ruTendstoWith_iff_forall_nat {Γ X : Type*} [Preorder Γ] [IsDirectedOrder Γ]
    [AddCommGroup X] [PartialOrder X] [IsOrderedAddMonoid X] [Module ℝ X] [PosSMulMono ℝ X]
    {x : Γ → X} {a u : X} :
    RuTendstoWith x a u ↔
      0 ≤ u ∧ ∀ n : ℕ, 0 < n → ∃ α₀ : Γ, ∀ α ≥ α₀,
        -((n : ℝ)⁻¹ • u) ≤ x α - a ∧ x α - a ≤ (n : ℝ)⁻¹ • u := by
  rw [ruTendstoWith_iff_forall_pos]
  refine and_congr_right fun hu ↦ ⟨fun h n hn ↦ h (n : ℝ)⁻¹ (inv_pos.mpr (Nat.cast_pos.mpr hn)),
    fun h ε hε ↦ ?_⟩
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
  obtain ⟨α₀, hα₀⟩ := h (n + 1) (Nat.succ_pos n)
  have hle : ((n + 1 : ℕ) : ℝ)⁻¹ ≤ ε := by simpa [one_div] using hn.le
  have hsmul : ((n + 1 : ℕ) : ℝ)⁻¹ • u ≤ ε • u := smul_le_smul_right_of_nonneg' hle hu
  refine ⟨α₀, fun α hα ↦ ?_⟩
  have hbd := hα₀ α hα
  exact ⟨(neg_le_neg hsmul).trans hbd.1, hbd.2.trans hsmul⟩

section RuCalculus

variable {Γ X : Type*} [Preorder Γ] [AddCommGroup X] [PartialOrder X] [Module ℝ X]

/-- Monotonicity of `RuTendstoWith` in the regulator `u ≤ v`. -/
theorem RuTendstoWith.mono_regulator [IsOrderedAddMonoid X] [PosSMulMono ℝ X] {x : Γ → X}
    {a u v : X} (huv : u ≤ v) (h : RuTendstoWith x a u) : RuTendstoWith x a v := by
  obtain ⟨α₀, hmono, hα₀⟩ := h
  refine ⟨α₀, hmono, fun n α hα ↦ ?_⟩
  have hsmul : ((n + 1 : ℕ) : ℝ)⁻¹ • u ≤ ((n + 1 : ℕ) : ℝ)⁻¹ • v :=
    smul_le_smul_of_nonneg_left huv (inv_nonneg.mpr (Nat.cast_nonneg (n + 1)))
  exact ⟨(neg_le_neg hsmul).trans (hα₀ n α hα).1, (hα₀ n α hα).2.trans hsmul⟩

/-- Every constant net `ru`-converges to its value with any nonnegative regulator `u ≥ 0`. -/
theorem ruTendstoWith_const [Nonempty Γ] [IsOrderedAddMonoid X] [PosSMulMono ℝ X] (a : X)
    {u : X} (hu : 0 ≤ u) : RuTendstoWith (fun _ : Γ ↦ a) a u := by
  refine ⟨fun _ ↦ Classical.arbitrary Γ, fun _ _ _ ↦ le_rfl, fun n _ _ ↦ ?_⟩
  have hnn : 0 ≤ ((n + 1 : ℕ) : ℝ)⁻¹ • u :=
    smul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg (n + 1))) hu
  simpa using And.intro (neg_nonpos.mpr hnn) hnn

/-- Every constant net `ru`-converges to its value. -/
theorem ruTendsto_const [Nonempty Γ] [IsOrderedAddMonoid X] [PosSMulMono ℝ X] (a : X) :
    RuTendsto (fun _ : Γ ↦ a) a :=
  ⟨0, ruTendstoWith_const a le_rfl⟩

/-- Negation preserves `RuTendstoWith` with the same regulator. -/
theorem RuTendstoWith.neg [IsOrderedAddMonoid X] {x : Γ → X} {a u : X} (h : RuTendstoWith x a u) :
    RuTendstoWith (fun α ↦ -x α) (-a) u := by
  obtain ⟨α₀, hmono, hα₀⟩ := h
  refine ⟨α₀, hmono, fun n α hα ↦ ?_⟩
  have hEq : -x α - -a = -(x α - a) := by abel
  rw [hEq]
  exact ⟨neg_le_neg (hα₀ n α hα).2, neg_le.mp (hα₀ n α hα).1⟩

/-- Negation preserves `RuTendsto`. -/
theorem RuTendsto.neg [IsOrderedAddMonoid X] {x : Γ → X} {a : X} (h : RuTendsto x a) :
    RuTendsto (fun α ↦ -x α) (-a) :=
  let ⟨u, hu⟩ := h
  ⟨u, hu.neg⟩

/-- Addition of `ru`-convergent nets on a directed index set adds their regulators. -/
theorem RuTendstoWith.add [IsDirectedOrder Γ] [IsOrderedAddMonoid X] [PosSMulMono ℝ X]
    {x y : Γ → X} {a b u v : X} (hx : RuTendstoWith x a u) (hy : RuTendstoWith y b v) :
    RuTendstoWith (fun α ↦ x α + y α) (a + b) (u + v) := by
  have hu : 0 ≤ u := hx.nonneg
  have hv : 0 ≤ v := hy.nonneg
  obtain ⟨α₀, _, hα₀⟩ := hx
  obtain ⟨β₀, _, hβ₀⟩ := hy
  obtain ⟨γ₀, hmono, hge⟩ := exists_monotone_ge_pair (fun n ↦ α₀ (2 * n + 1))
    (fun n ↦ β₀ (2 * n + 1))
  refine ⟨γ₀, hmono, fun n α hα ↦ ?_⟩
  obtain ⟨hx1, hx2⟩ := hα₀ (2 * n + 1) α ((hge n).1.trans hα)
  obtain ⟨hy1, hy2⟩ := hβ₀ (2 * n + 1) α ((hge n).2.trans hα)
  have hsmul : ((2 * n + 1 + 1 : ℕ) : ℝ)⁻¹ • (u + v) ≤ ((n + 1 : ℕ) : ℝ)⁻¹ • (u + v) :=
    smul_le_smul_right_of_nonneg' (nat_inv_add_one_le (by omega)) (add_nonneg hu hv)
  rw [show x α + y α - (a + b) = (x α - a) + (y α - b) by abel]
  refine ⟨(neg_le_neg hsmul).trans ?_, ?_⟩
  · rw [smul_add, neg_add]
    exact add_le_add hx1 hy1
  · calc (x α - a) + (y α - b)
        ≤ ((2 * n + 1 + 1 : ℕ) : ℝ)⁻¹ • u + ((2 * n + 1 + 1 : ℕ) : ℝ)⁻¹ • v :=
          add_le_add hx2 hy2
      _ = ((2 * n + 1 + 1 : ℕ) : ℝ)⁻¹ • (u + v) := (smul_add _ _ _).symm
      _ ≤ ((n + 1 : ℕ) : ℝ)⁻¹ • (u + v) := hsmul

/-- Addition preserves `RuTendsto` on directed index sets. -/
theorem RuTendsto.add [IsDirectedOrder Γ] [IsOrderedAddMonoid X] [PosSMulMono ℝ X]
    {x y : Γ → X} {a b : X} (hx : RuTendsto x a) (hy : RuTendsto y b) :
    RuTendsto (fun α ↦ x α + y α) (a + b) :=
  let ⟨u, hu⟩ := hx
  let ⟨v, hv⟩ := hy
  ⟨u + v, hu.add hv⟩

/-- Subtraction of `ru`-convergent nets on a directed index set adds their regulators. -/
theorem RuTendstoWith.sub [IsDirectedOrder Γ] [IsOrderedAddMonoid X] [PosSMulMono ℝ X]
    {x y : Γ → X} {a b u v : X} (hx : RuTendstoWith x a u) (hy : RuTendstoWith y b v) :
    RuTendstoWith (fun α ↦ x α - y α) (a - b) (u + v) := by
  simpa only [sub_eq_add_neg] using hx.add hy.neg

/-- Subtraction preserves `RuTendsto` on directed index sets. -/
theorem RuTendsto.sub [IsDirectedOrder Γ] [IsOrderedAddMonoid X] [PosSMulMono ℝ X]
    {x y : Γ → X} {a b : X} (hx : RuTendsto x a) (hy : RuTendsto y b) :
    RuTendsto (fun α ↦ x α - y α) (a - b) :=
  let ⟨u, hu⟩ := hx
  let ⟨v, hv⟩ := hy
  ⟨u + v, hu.sub hv⟩

/-- Scalar multiplication by `c : ℝ` scales the regulator by `|c|`. -/
theorem RuTendstoWith.smul [IsOrderedAddMonoid X] [PosSMulMono ℝ X] {x : Γ → X} {a u : X}
    (hx : RuTendstoWith x a u) (c : ℝ) :
    RuTendstoWith (fun α ↦ c • x α) (c • a) (|c| • u) := by
  obtain ⟨α₀, hmono, hα₀⟩ := hx
  refine ⟨α₀, hmono, fun n α hα ↦ ?_⟩
  rw [← smul_sub]
  obtain ⟨hlo, hhi⟩ := hα₀ n α hα
  rcases le_total 0 c with hc | hc
  · rw [abs_of_nonneg hc, smul_smul, mul_comm _ c, ← smul_smul]
    have h1 := smul_le_smul_of_nonneg_left hlo hc
    rw [smul_neg] at h1
    exact ⟨h1, smul_le_smul_of_nonneg_left hhi hc⟩
  · have hnc : 0 ≤ -c := neg_nonneg.mpr hc
    rw [abs_of_nonpos hc, smul_smul, mul_comm _ (-c), ← smul_smul]
    have h1 := smul_le_smul_of_nonneg_left (neg_le_neg hhi) hnc
    have h2 := smul_le_smul_of_nonneg_left (neg_le.mp hlo) hnc
    refine ⟨?_, ?_⟩
    · calc -((-c) • (((n + 1 : ℕ) : ℝ)⁻¹ • u)) =
            (-c) • -(((n + 1 : ℕ) : ℝ)⁻¹ • u) := (smul_neg _ _).symm
        _ ≤ (-c) • -(x α - a) := h1
        _ = c • (x α - a) := by rw [smul_neg, neg_smul, neg_neg]
    · calc c • (x α - a) = (-c) • -(x α - a) := by rw [smul_neg, neg_smul, neg_neg]
        _ ≤ (-c) • (((n + 1 : ℕ) : ℝ)⁻¹ • u) := h2

/-- Scalar multiplication by `c : ℝ` preserves `RuTendsto`. -/
theorem RuTendsto.smul [IsOrderedAddMonoid X] [PosSMulMono ℝ X] {x : Γ → X} {a : X}
    (hx : RuTendsto x a) (c : ℝ) :
    RuTendsto (fun α ↦ c • x α) (c • a) :=
  let ⟨u, hu⟩ := hx
  ⟨|c| • u, hu.smul c⟩

/-- Every `ru`-convergent net is eventually order bounded around its limit by its regulator. -/
theorem RuTendstoWith.eventually_bdd {x : Γ → X} {a u : X} (h : RuTendstoWith x a u) :
    ∃ α₀ : Γ, ∀ α ≥ α₀, -u ≤ x α - a ∧ x α - a ≤ u := by
  obtain ⟨α₀, _, hα₀⟩ := h
  exact ⟨α₀ 0, fun α hα ↦ by simpa using hα₀ 0 α hα⟩

/-- In a directed OVS, every `ru`-convergent net is eventually order bounded symmetrically around
`0`. -/
theorem RuTendsto.eventually_bdd_origin [IsDirectedOrder X] [IsOrderedAddMonoid X]
    [PosSMulMono ℝ X] {x : Γ → X} {a : X} (h : RuTendsto x a) :
    ∃ α₀ : Γ, ∃ v : X, 0 ≤ v ∧ ∀ α ≥ α₀, -v ≤ x α ∧ x α ≤ v := by
  obtain ⟨u, hu⟩ := h
  obtain ⟨α₀, hα₀⟩ := hu.eventually_bdd
  obtain ⟨v, hv, hav_lo, hav_hi⟩ := exists_nonneg_neg_le_le a
  refine ⟨α₀, u + v, add_nonneg hu.nonneg hv, fun α hα ↦ ?_⟩
  obtain ⟨h1, h2⟩ := hα₀ α hα
  refine ⟨?_, ?_⟩
  · calc -(u + v) = -u + -v := neg_add u v
      _ ≤ (x α - a) + a := add_le_add h1 hav_lo
      _ = x α := sub_add_cancel (x α) a
  · calc x α = (x α - a) + a := (sub_add_cancel (x α) a).symm
      _ ≤ u + v := add_le_add h2 hav_hi

/-- Squeeze theorem for `RuTendstoWith`. -/
theorem RuTendstoWith.squeeze_eventually [IsDirectedOrder Γ] [IsOrderedAddMonoid X]
    [PosSMulMono ℝ X] {a_net b_net x : Γ → X} {c u v : X}
    (ha : RuTendstoWith a_net c u) (hb : RuTendstoWith b_net c v)
    (hle : ∃ α₁ : Γ, ∀ α ≥ α₁, a_net α ≤ x α ∧ x α ≤ b_net α) :
    RuTendstoWith x c (u + v) := by
  have hu : 0 ≤ u := ha.nonneg
  have hv : 0 ≤ v := hb.nonneg
  obtain ⟨α₁, hα₁⟩ := hle
  obtain ⟨α₀, _, hα₀⟩ := ha
  obtain ⟨β₀, _, hβ₀⟩ := hb
  obtain ⟨δ₀, _, hδ⟩ := exists_monotone_ge_pair α₀ β₀
  obtain ⟨γ₀, hmono, hγ⟩ := exists_monotone_ge_pair (fun _ ↦ α₁) δ₀
  have hr_nn : ∀ n : ℕ, 0 ≤ ((n + 1 : ℕ) : ℝ)⁻¹ :=
    fun n ↦ inv_nonneg.mpr (Nat.cast_nonneg (n + 1))
  refine ⟨γ₀, hmono, fun n α hα ↦ ?_⟩
  have hax := hα₁ α ((hγ n).1.trans hα)
  have ha_bd := (hα₀ n α ((hδ n).1.trans ((hγ n).2.trans hα))).1
  have hb_bd := (hβ₀ n α ((hδ n).2.trans ((hγ n).2.trans hα))).2
  refine ⟨?_, ?_⟩
  · calc -(((n + 1 : ℕ) : ℝ)⁻¹ • (u + v))
        = -(((n + 1 : ℕ) : ℝ)⁻¹ • u) + -(((n + 1 : ℕ) : ℝ)⁻¹ • v) := by
          rw [smul_add, neg_add]
      _ ≤ -(((n + 1 : ℕ) : ℝ)⁻¹ • u) + 0 :=
          add_le_add le_rfl (neg_nonpos.mpr (smul_nonneg (hr_nn n) hv))
      _ = -(((n + 1 : ℕ) : ℝ)⁻¹ • u) := add_zero _
      _ ≤ a_net α - c := ha_bd
      _ ≤ x α - c := sub_le_sub_right hax.1 c
  · calc x α - c ≤ b_net α - c := sub_le_sub_right hax.2 c
      _ ≤ ((n + 1 : ℕ) : ℝ)⁻¹ • v := hb_bd
      _ = 0 + ((n + 1 : ℕ) : ℝ)⁻¹ • v := (zero_add _).symm
      _ ≤ ((n + 1 : ℕ) : ℝ)⁻¹ • u + ((n + 1 : ℕ) : ℝ)⁻¹ • v :=
          add_le_add (smul_nonneg (hr_nn n) hu) le_rfl
      _ = ((n + 1 : ℕ) : ℝ)⁻¹ • (u + v) := (smul_add _ _ _).symm

/-- Squeeze theorem for `RuTendsto`. -/
theorem RuTendsto.squeeze_eventually [IsDirectedOrder Γ] [IsOrderedAddMonoid X]
    [PosSMulMono ℝ X] {a_net b_net x : Γ → X} {c : X}
    (ha : RuTendsto a_net c) (hb : RuTendsto b_net c)
    (hle : ∃ α₁ : Γ, ∀ α ≥ α₁, a_net α ≤ x α ∧ x α ≤ b_net α) :
    RuTendsto x c :=
  let ⟨u, hu⟩ := ha
  let ⟨v, hv⟩ := hb
  ⟨u + v, hu.squeeze_eventually hv hle⟩

/-- Uniqueness of regulator-explicit `ru`-limits on directed index sets in an almost Archimedean
OVS. -/
theorem RuTendstoWith.unique_of_isAlmostArchimedeanOVS [IsDirectedOrder Γ]
    [IsOrderedAddMonoid X] [PosSMulMono ℝ X] [IsAlmostArchimedeanOVS X]
    {x : Γ → X} {a b u v : X} (ha : RuTendstoWith x a u) (hb : RuTendstoWith x b v) :
    a = b := by
  have huv : 0 ≤ u + v := add_nonneg ha.nonneg hb.nonneg
  obtain ⟨α₀, _, hα₀⟩ := ha
  obtain ⟨β₀, _, hβ₀⟩ := hb
  refine IsAlmostArchimedeanOVS.eq_of_neg_le_and_le_forall_pos_smul huv fun ε hε ↦ ?_
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
  obtain ⟨α, h₁, h₂⟩ := exists_ge_ge (α₀ n) (β₀ n)
  obtain ⟨ha1, ha2⟩ := hα₀ n α h₁
  obtain ⟨hb1, hb2⟩ := hβ₀ n α h₂
  have hle_eps : ((n + 1 : ℕ) : ℝ)⁻¹ ≤ ε := by simpa [one_div] using hn.le
  have hsmul : ((n + 1 : ℕ) : ℝ)⁻¹ • (u + v) ≤ ε • (u + v) :=
    smul_le_smul_right_of_nonneg' hle_eps huv
  refine ⟨(neg_le_neg hsmul).trans ?_, ?_⟩
  · calc -(((n + 1 : ℕ) : ℝ)⁻¹ • (u + v))
        = -(((n + 1 : ℕ) : ℝ)⁻¹ • u) + -(((n + 1 : ℕ) : ℝ)⁻¹ • v) := by rw [smul_add, neg_add]
      _ ≤ -(x α - a) + (x α - b) := add_le_add (neg_le_neg ha2) hb1
      _ = a - b := by abel
  · calc a - b = -(x α - a) + (x α - b) := by abel
      _ ≤ ((n + 1 : ℕ) : ℝ)⁻¹ • u + ((n + 1 : ℕ) : ℝ)⁻¹ • v :=
        add_le_add (neg_le.mp ha1) hb2
      _ = ((n + 1 : ℕ) : ℝ)⁻¹ • (u + v) := (smul_add _ _ _).symm
      _ ≤ ε • (u + v) := hsmul

/-- Uniqueness of `ru`-limits on directed index sets in an almost Archimedean OVS. -/
theorem RuTendsto.unique_of_isAlmostArchimedeanOVS [IsDirectedOrder Γ] [IsOrderedAddMonoid X]
    [PosSMulMono ℝ X] [IsAlmostArchimedeanOVS X] {x : Γ → X} {a b : X}
    (ha : RuTendsto x a) (hb : RuTendsto x b) : a = b :=
  let ⟨_, hu⟩ := ha
  let ⟨_, hv⟩ := hb
  hu.unique_of_isAlmostArchimedeanOVS hv

/-- In an Archimedean OVS, regulator-explicit `ru`-convergence implies order convergence. -/
theorem RuTendstoWith.orderTendsto_of_isArchimedeanOVS [IsOrderedAddMonoid X] [PosSMulMono ℝ X]
    [IsArchimedeanOVS X] {x : Γ → X} {a u : X} (h : RuTendstoWith x a u) :
    OrderTendsto x a := by
  have hu : 0 ≤ u := h.nonneg
  obtain ⟨α₀, _, hα₀⟩ := h
  refine OrderTendsto.of_forall_pos_nat_inv_smul hu fun n hn ↦ ?_
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  exact ⟨α₀ k, hα₀ k⟩

/-- In an Archimedean OVS, `ru`-convergence implies order convergence. -/
theorem RuTendsto.orderTendsto_of_isArchimedeanOVS [IsOrderedAddMonoid X] [PosSMulMono ℝ X]
    [IsArchimedeanOVS X] {x : Γ → X} {a : X} (h : RuTendsto x a) : OrderTendsto x a :=
  let ⟨_, hu⟩ := h
  hu.orderTendsto_of_isArchimedeanOVS

/-- Positive linear maps preserve `RuTendstoWith`, mapping the regulator via `T`. -/
theorem ruTendstoWith_of_isPositiveLinearMap [IsOrderedAddMonoid X] {F Y : Type*}
    [AddCommGroup Y] [PartialOrder Y] [IsOrderedAddMonoid Y] [Module ℝ Y]
    [FunLike F X Y] [LinearMapClass F ℝ X Y]
    {T : F} (hT : IsPositiveLinearMap T) {x : Γ → X} {a u : X} (hx : RuTendstoWith x a u) :
    RuTendstoWith (fun α ↦ T (x α)) (T a) (T u) := by
  obtain ⟨α₀, hmono, hα₀⟩ := hx
  refine ⟨α₀, hmono, fun n α hα ↦ ?_⟩
  obtain ⟨hlo, hhi⟩ := hα₀ n α hα
  have hmonoT := hT.monotone
  have h1 := hmonoT hlo
  have h2 := hmonoT hhi
  rw [map_neg, map_smul, map_sub] at h1
  rw [map_smul, map_sub] at h2
  exact ⟨h1, h2⟩

end RuCalculus

section NormalConeConvergence

/-- In a seminormed ordered space with a normal cone, `ru`-convergence implies norm convergence
`Filter.Tendsto x Filter.atTop (nhds a)`. -/
theorem RuTendstoWith.tendsto_of_isNormalCone {Γ X : Type*} [Preorder Γ]
    [SeminormedAddCommGroup X] [NormedSpace ℝ X] [PartialOrder X] [IsOrderedAddMonoid X]
    (hnorm : IsNormalCone X) {x : Γ → X} {a u : X} (h : RuTendstoWith x a u) :
    Filter.Tendsto x Filter.atTop (nhds a) := by
  obtain ⟨M, hM, hbound⟩ := hnorm.norm_le_of_le_of_le
  obtain ⟨α₀, _, hα₀⟩ := h
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt (div_pos hε (by positivity : 0 < 2 * M * (‖u‖ + 1)))
  refine Filter.eventually_of_mem (Filter.Ici_mem_atTop (α₀ n)) fun α hα ↦ ?_
  obtain ⟨hlo, hhi⟩ := hα₀ n α hα
  have hnorm_le := hbound _ (x α - a) _ hlo hhi
  have hsc : ‖-(((n + 1 : ℕ) : ℝ)⁻¹ • u)‖ + ‖((n + 1 : ℕ) : ℝ)⁻¹ • u‖ =
      2 * ((n + 1 : ℕ) : ℝ)⁻¹ * ‖u‖ := by
    rw [norm_neg, norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr
      (Nat.cast_nonneg (n + 1)))]
    ring
  rw [hsc] at hnorm_le
  rw [dist_eq_norm]
  have hn_lt : ((n + 1 : ℕ) : ℝ)⁻¹ < ε / (2 * M * (‖u‖ + 1)) := by
    simpa [one_div] using hn
  have hcalc : M * (2 * ((n + 1 : ℕ) : ℝ)⁻¹ * ‖u‖) ≤
      ((n + 1 : ℕ) : ℝ)⁻¹ * (2 * M * (‖u‖ + 1)) := by
    have hr : 0 ≤ ((n + 1 : ℕ) : ℝ)⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg (n + 1))
    nlinarith [norm_nonneg u]
  have hmul : ((n + 1 : ℕ) : ℝ)⁻¹ * (2 * M * (‖u‖ + 1)) < ε :=
    (lt_div_iff₀ (by positivity : 0 < 2 * M * (‖u‖ + 1))).mp hn_lt
  exact hnorm_le.trans_lt (hcalc.trans_lt hmul)

/-- In a seminormed ordered space with a normal cone, `RuTendsto x a` implies norm convergence
`Filter.Tendsto x Filter.atTop (nhds a)`. -/
theorem RuTendsto.tendsto_of_isNormalCone {Γ X : Type*} [Preorder Γ]
    [SeminormedAddCommGroup X] [NormedSpace ℝ X] [PartialOrder X] [IsOrderedAddMonoid X]
    (hnorm : IsNormalCone X) {x : Γ → X} {a : X} (h : RuTendsto x a) :
    Filter.Tendsto x Filter.atTop (nhds a) :=
  let ⟨_, hu⟩ := h
  hu.tendsto_of_isNormalCone hnorm

end NormalConeConvergence

section AlmostArchNormWitness

/-- The sequence `n ↦ ((n + 1 : ℕ) : ℝ)⁻¹ • toCone almostArchCone (0, 1)` `ru`-converges to `0`
in `Order.WithCone almostArchCone`. -/
theorem ruTendstoWith_inv_succ_almostArchCone :
    RuTendstoWith
      (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ)⁻¹ • Order.WithCone.toCone almostArchCone (0, 1))
      0 (Order.WithCone.toCone almostArchCone (0, 1)) := by
  have hu0 : (0 : Order.WithCone almostArchCone) ≤ Order.WithCone.toCone almostArchCone (0, 1) := by
    rw [Order.WithCone.nonneg_iff_mem, Order.WithCone.ofCone_toCone, mem_almostArchCone_iff]
    exact Or.inl ⟨le_rfl, zero_lt_one⟩
  refine ⟨id, monotone_id, fun n m hmn ↦ ?_⟩
  have hle : ((m + 1 : ℕ) : ℝ)⁻¹ ≤ ((n + 1 : ℕ) : ℝ)⁻¹ := nat_inv_add_one_le hmn
  have hnn : 0 ≤ ((m + 1 : ℕ) : ℝ)⁻¹ • Order.WithCone.toCone almostArchCone (0, 1) :=
    smul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg (m + 1))) hu0
  have hnn' : 0 ≤ ((n + 1 : ℕ) : ℝ)⁻¹ • Order.WithCone.toCone almostArchCone (0, 1) :=
    smul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg (n + 1))) hu0
  rw [sub_zero]
  exact ⟨(neg_nonpos.mpr hnn').trans hnn, smul_le_smul_right_of_nonneg' hle hu0⟩

/-- **Sharpness witness**: `n ↦ ((n + 1 : ℕ) : ℝ)⁻¹ • (0, 1)` `ru`-converges to `0` in the
generating, normal-cone, almost Archimedean space `Order.WithCone almostArchCone`, yet does NOT
order-converge to `0` (refuting the claim that `ru`-convergence implies order convergence in an
almost Archimedean OVS). -/
theorem not_orderTendsto_inv_succ_almostArchCone :
    ¬ OrderTendsto
      (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ)⁻¹ • Order.WithCone.toCone almostArchCone (0, 1)) 0 := by
  refine not_orderTendsto_zero_of_cofinal_ne_zero_almostArchCone (fun n ↦ ?_) (fun n₀ ↦ ?_)
  · rw [Order.WithCone.nonneg_iff_mem, ofCone_smul_almostArchCone, Order.WithCone.ofCone_toCone,
      mem_almostArchCone_iff]
    left
    refine ⟨by simp, ?_⟩
    change 0 < ((n + 1 : ℕ) : ℝ)⁻¹ * (1 : ℝ)
    rw [mul_one]
    exact inv_pos.mpr (Nat.cast_pos.mpr (Nat.succ_pos n))
  · refine ⟨n₀, le_rfl, fun h0 ↦ ?_⟩
    have hsnd := congrArg (fun z ↦ (Order.WithCone.ofCone almostArchCone z).2) h0
    simp only [ofCone_smul_almostArchCone, Order.WithCone.ofCone_toCone, map_zero,
      Prod.smul_snd, Prod.snd_zero, smul_eq_mul, mul_one] at hsnd
    exact (inv_pos.mpr (Nat.cast_pos.mpr (Nat.succ_pos n₀))).ne' hsnd

namespace AlmostArchNorm

/-- Induced `NormedAddCommGroup` on `Order.WithCone OrderedVectorSpace.almostArchCone` via the
sup-norm on `ℝ × ℝ`, scoped to avoid `AddCommGroup` diamonds with `PosSMulMono`. -/
noncomputable scoped instance instNormedAddCommGroupAlmostArchCone :
    NormedAddCommGroup (Order.WithCone almostArchCone) :=
  { MetricSpace.induced (Order.WithCone.ofCone almostArchCone)
      (Order.WithCone.ofCone almostArchCone).injective inferInstance with
    norm := fun x ↦ ‖Order.WithCone.ofCone almostArchCone x‖
    dist_eq := fun x y ↦ by
      change dist (Order.WithCone.ofCone almostArchCone x)
          (Order.WithCone.ofCone almostArchCone y) =
        ‖Order.WithCone.ofCone almostArchCone (-x + y)‖
      rw [map_add, map_neg, dist_eq_norm_neg_add] }

/-- Scoped real normed space structure on `Order.WithCone OrderedVectorSpace.almostArchCone`. -/
noncomputable scoped instance instNormedSpaceAlmostArchCone :
    NormedSpace ℝ (Order.WithCone almostArchCone) where
  norm_smul_le r x := norm_smul_le r (Order.WithCone.ofCone almostArchCone x)

end AlmostArchNorm

section
open scoped AlmostArchNorm

/-- `Order.WithCone OrderedVectorSpace.almostArchCone` has a normal positive cone with normality
constant `1`. -/
theorem isNormalCone_almostArchCone : IsNormalCone (Order.WithCone almostArchCone) := by
  refine ⟨1, zero_lt_one, fun x y hx hxy ↦ ?_⟩
  rw [one_mul]
  change ‖Order.WithCone.ofCone almostArchCone x‖ ≤ ‖Order.WithCone.ofCone almostArchCone y‖
  rw [Order.WithCone.nonneg_iff_mem] at hx
  rw [Order.WithCone.le_iff_sub_mem] at hxy
  rcases mem_almostArchCone_iff.mp hx with ⟨hx1, hx2⟩ | hx0
  · rcases mem_almostArchCone_iff.mp hxy with ⟨hxy1, hxy2⟩ | hxy0
    · have hy1 : (Order.WithCone.ofCone almostArchCone x).1 ≤
          (Order.WithCone.ofCone almostArchCone y).1 := sub_nonneg.mp hxy1
      have hy2 : (Order.WithCone.ofCone almostArchCone x).2 <
          (Order.WithCone.ofCone almostArchCone y).2 := sub_pos.mp hxy2
      rw [Prod.norm_def, Prod.norm_def]
      exact max_le_max
        (by simpa [Real.norm_eq_abs, abs_of_nonneg hx1, abs_of_nonneg (hx1.trans hy1)] using hy1)
        (by simpa [Real.norm_eq_abs, abs_of_pos hx2, abs_of_pos (hx2.trans hy2)] using hy2.le)
    · have hEq : Order.WithCone.ofCone almostArchCone x =
          Order.WithCone.ofCone almostArchCone y := (sub_eq_zero.mp hxy0).symm
      rw [hEq]
  · rw [hx0, norm_zero]
    exact norm_nonneg _

end

end AlmostArchNormWitness

end RuTendsto

/-! ### Ru-Cauchy Nets, Ru-Closedness, Ru-Density, Ru-Completeness, and Sequential Reduction -/

section RuTopologicalProperties

universe u

private lemma isDirectedOrder_ulift_nat : IsDirectedOrder (ULift.{u} ℕ) :=
  ⟨fun m₁ m₂ ↦ ⟨ULift.up (max m₁.down m₂.down), le_max_left _ _, le_max_right _ _⟩⟩

private lemma ruTendstoWith_ulift {X : Type u} [AddCommGroup X] [PartialOrder X] [Module ℝ X]
    {x : ℕ → X} {a u : X} (h : RuTendstoWith x a u) :
    RuTendstoWith (fun m : ULift.{u} ℕ ↦ x m.down) a u := by
  obtain ⟨α₀, hmono, hα₀⟩ := h
  exact ⟨fun n ↦ ULift.up (α₀ n), fun _ _ hmn ↦ hmono hmn, fun n m hm ↦ hα₀ n m.down hm⟩

private lemma RuTendstoWith.exists_subseq {Γ X : Type*} [Preorder Γ] [AddCommGroup X]
    [PartialOrder X] [Module ℝ X] {x : Γ → X} {a u : X} (h : RuTendstoWith x a u) :
    ∃ α₀ : ℕ → Γ, RuTendstoWith (fun n ↦ x (α₀ n)) a u :=
  let ⟨α₀, hmono, hα₀⟩ := h
  ⟨α₀, id, monotone_id, fun n m hm ↦ hα₀ n (α₀ m) (hmono hm)⟩

/-- Regulator-explicit `ru`-Cauchy condition for a net `x : Γ → X` with regulator `u`: the
double net `(α, β) ↦ x α - x β` `ru`-converges to `0` with regulator `u`. -/
@[expose] def IsRuCauchyWith {Γ X : Type*} [Preorder Γ] [AddCommGroup X] [PartialOrder X]
    [Module ℝ X] (x : Γ → X) (u : X) : Prop :=
  RuTendstoWith (fun p : Γ × Γ ↦ x p.1 - x p.2) 0 u

/-- Definitional unfolding of `OrderedVectorSpace.IsRuCauchyWith`. -/
lemma isRuCauchyWith_def {Γ X : Type*} [Preorder Γ] [AddCommGroup X] [PartialOrder X]
    [Module ℝ X] (x : Γ → X) (u : X) :
    IsRuCauchyWith x u = RuTendstoWith (fun p : Γ × Γ ↦ x p.1 - x p.2) 0 u := rfl

/-- Unfolding characterization of `OrderedVectorSpace.IsRuCauchyWith`. -/
lemma isRuCauchyWith_iff_ruTendstoWith {Γ X : Type*} [Preorder Γ] [AddCommGroup X]
    [PartialOrder X] [Module ℝ X] {x : Γ → X} {u : X} :
    IsRuCauchyWith x u ↔ RuTendstoWith (fun p : Γ × Γ ↦ x p.1 - x p.2) 0 u := Iff.rfl

/-- Symmetric tail characterization of `IsRuCauchyWith` on directed index sets. -/
theorem isRuCauchyWith_iff {Γ X : Type*} [Preorder Γ] [IsDirectedOrder Γ] [AddCommGroup X]
    [PartialOrder X] [Module ℝ X] {x : Γ → X} {u : X} :
    IsRuCauchyWith x u ↔
      ∃ α₀ : ℕ → Γ, Monotone α₀ ∧
        ∀ n : ℕ, ∀ α ≥ α₀ n, ∀ β ≥ α₀ n,
          -(((n + 1 : ℕ) : ℝ)⁻¹ • u) ≤ x α - x β ∧ x α - x β ≤ ((n + 1 : ℕ) : ℝ)⁻¹ • u := by
  rw [isRuCauchyWith_iff_ruTendstoWith, ruTendstoWith_iff]
  refine ⟨fun ⟨p₀, _, hp₀⟩ ↦ ?_, fun ⟨α₀, hmono, hα₀⟩ ↦ ?_⟩
  · obtain ⟨γ₀, hmono, hγ⟩ := exists_monotone_ge_pair (fun n ↦ (p₀ n).1) (fun n ↦ (p₀ n).2)
    refine ⟨γ₀, hmono, fun n α hα β hβ ↦ ?_⟩
    simpa [sub_zero] using hp₀ n (α, β) ⟨(hγ n).1.trans hα, (hγ n).2.trans hβ⟩
  · refine ⟨fun n ↦ (α₀ n, α₀ n), fun _ _ hmn ↦ ⟨hmono hmn, hmono hmn⟩, fun n p hp ↦ ?_⟩
    simpa [sub_zero] using hα₀ n p.1 hp.1 p.2 hp.2

/-- A net `x : Γ → X` is `ru`-Cauchy if there exists a regulator `u : X` with
`IsRuCauchyWith x u`. -/
@[expose] def IsRuCauchy {Γ X : Type*} [Preorder Γ] [AddCommGroup X] [PartialOrder X] [Module ℝ X]
    (x : Γ → X) : Prop :=
  ∃ u : X, IsRuCauchyWith x u

/-- Definitional unfolding of `OrderedVectorSpace.IsRuCauchy`. -/
lemma isRuCauchy_def {Γ X : Type*} [Preorder Γ] [AddCommGroup X] [PartialOrder X] [Module ℝ X]
    (x : Γ → X) :
    IsRuCauchy x = ∃ u : X, IsRuCauchyWith x u := rfl

/-- Unfolding characterization of `OrderedVectorSpace.IsRuCauchy`. -/
lemma isRuCauchy_iff {Γ X : Type*} [Preorder Γ] [AddCommGroup X] [PartialOrder X] [Module ℝ X]
    {x : Γ → X} :
    IsRuCauchy x ↔ ∃ u : X, IsRuCauchyWith x u := Iff.rfl

/-- Every `ru`-convergent net is `ru`-Cauchy with the same regulator. -/
theorem RuTendstoWith.isRuCauchyWith {Γ X : Type*} [Preorder Γ] [AddCommGroup X] [PartialOrder X]
    [IsOrderedAddMonoid X] [Module ℝ X] {x : Γ → X} {a u : X}
    (h : RuTendstoWith x a u) : IsRuCauchyWith x u := by
  obtain ⟨α₀, hmono, hα₀⟩ := h
  refine ⟨fun n ↦ (α₀ (2 * n + 1), α₀ (2 * n + 1)), fun _ _ hmn ↦
    ⟨hmono (by omega), hmono (by omega)⟩, fun n p hp ↦ ?_⟩
  obtain ⟨h1a, h1b⟩ := hα₀ (2 * n + 1) p.1 hp.1
  obtain ⟨h2a, h2b⟩ := hα₀ (2 * n + 1) p.2 hp.2
  have hsc : ((2 * n + 1 + 1 : ℕ) : ℝ)⁻¹ • u + ((2 * n + 1 + 1 : ℕ) : ℝ)⁻¹ • u =
      ((n + 1 : ℕ) : ℝ)⁻¹ • u := by rw [← add_smul, ← two_mul, two_mul_nat_add_one_inv]
  rw [show x p.1 - x p.2 - 0 = (x p.1 - a) + -(x p.2 - a) by abel]
  refine ⟨?_, ?_⟩
  · rw [← hsc, neg_add]; exact add_le_add h1a (neg_le_neg h2b)
  · rw [← hsc]; exact add_le_add h1b (neg_le.mp h2a)

/-- Every `ru`-convergent net is `ru`-Cauchy. -/
theorem RuTendsto.isRuCauchy {Γ X : Type*} [Preorder Γ] [AddCommGroup X] [PartialOrder X]
    [IsOrderedAddMonoid X] [Module ℝ X] {x : Γ → X} {a : X}
    (h : RuTendsto x a) : IsRuCauchy x :=
  let ⟨u, hu⟩ := h
  ⟨u, hu.isRuCauchyWith⟩

/-- A subset `C ⊆ X` is *`ru`-closed* if it is closed under `ru`-limits of nets in `C`. -/
@[expose] def IsRuClosed {X : Type u} [AddCommGroup X] [PartialOrder X] [Module ℝ X] (C : Set X) :
    Prop :=
  ∀ ⦃Γ : Type u⦄ [Preorder Γ] [Nonempty Γ] [IsDirectedOrder Γ] (x : Γ → X) (a : X),
    (∀ α, x α ∈ C) → RuTendsto x a → a ∈ C

/-- Definitional unfolding of `OrderedVectorSpace.IsRuClosed`. -/
lemma isRuClosed_def {X : Type u} [AddCommGroup X] [PartialOrder X] [Module ℝ X] (C : Set X) :
    IsRuClosed C =
      (∀ ⦃Γ : Type u⦄ [Preorder Γ] [Nonempty Γ] [IsDirectedOrder Γ] (x : Γ → X) (a : X),
        (∀ α, x α ∈ C) → RuTendsto x a → a ∈ C) := rfl

/-- Unfolding characterization of `OrderedVectorSpace.IsRuClosed`. -/
lemma isRuClosed_iff {X : Type u} [AddCommGroup X] [PartialOrder X] [Module ℝ X] {C : Set X} :
    IsRuClosed C ↔
      ∀ ⦃Γ : Type u⦄ [Preorder Γ] [Nonempty Γ] [IsDirectedOrder Γ] (x : Γ → X) (a : X),
        (∀ α, x α ∈ C) → RuTendsto x a → a ∈ C := Iff.rfl

/-- Sequential reduction for `IsRuClosed`: net `ru`-closedness is equivalent to sequential
`ru`-closedness. -/
theorem isRuClosed_iff_seq {X : Type u} [AddCommGroup X] [PartialOrder X] [Module ℝ X]
    {C : Set X} :
    IsRuClosed C ↔
      ∀ (x : ℕ → X) (a : X), (∀ n, x n ∈ C) → RuTendsto x a → a ∈ C := by
  refine ⟨fun h x a hx ⟨u, hu⟩ ↦ ?_, fun h Γ _ _ _ x a hx ⟨u, hu⟩ ↦ ?_⟩
  · have := isDirectedOrder_ulift_nat.{u}
    exact h (fun m : ULift.{u} ℕ ↦ x m.down) a (fun m ↦ hx m.down) ⟨u, ruTendstoWith_ulift hu⟩
  · obtain ⟨α₀, hseq⟩ := hu.exists_subseq
    exact h (fun n ↦ x (α₀ n)) a (fun n ↦ hx (α₀ n)) ⟨u, hseq⟩

/-- An `ru`-closed set contains the `ru`-limit of any net in it, indexed in any universe. -/
theorem IsRuClosed.mem_of_ruTendsto.{u', w} {X : Type u'} {Γ : Type w} [Preorder Γ]
    [AddCommGroup X] [PartialOrder X] [Module ℝ X] {C : Set X} (hC : IsRuClosed C)
    {x : Γ → X} {a : X} (hx : ∀ α, x α ∈ C) (hconv : RuTendsto x a) : a ∈ C := by
  obtain ⟨u, hu⟩ := hconv
  obtain ⟨α₀, hseq⟩ := hu.exists_subseq
  exact isRuClosed_iff_seq.mp hC (fun n ↦ x (α₀ n)) a (fun n ↦ hx (α₀ n)) ⟨u, hseq⟩

/-- A subset `D ⊆ X` is *`ru`-dense* if every `x : X` is the `ru`-limit of a net in `D`. -/
@[expose] def IsRuDense {X : Type u} [AddCommGroup X] [PartialOrder X] [Module ℝ X] (D : Set X) :
    Prop :=
  ∀ x : X, ∃ (Γ : Type u) (_ : Preorder Γ) (_ : Nonempty Γ) (_ : IsDirectedOrder Γ)
    (y : Γ → X), (∀ α, y α ∈ D) ∧ RuTendsto y x

/-- Definitional unfolding of `OrderedVectorSpace.IsRuDense`. -/
lemma isRuDense_def {X : Type u} [AddCommGroup X] [PartialOrder X] [Module ℝ X] (D : Set X) :
    IsRuDense D =
      (∀ x : X, ∃ (Γ : Type u) (_ : Preorder Γ) (_ : Nonempty Γ) (_ : IsDirectedOrder Γ)
        (y : Γ → X), (∀ α, y α ∈ D) ∧ RuTendsto y x) := rfl

/-- Unfolding characterization of `OrderedVectorSpace.IsRuDense`. -/
lemma isRuDense_iff {X : Type u} [AddCommGroup X] [PartialOrder X] [Module ℝ X] {D : Set X} :
    IsRuDense D ↔
      ∀ x : X, ∃ (Γ : Type u) (_ : Preorder Γ) (_ : Nonempty Γ) (_ : IsDirectedOrder Γ)
        (y : Γ → X), (∀ α, y α ∈ D) ∧ RuTendsto y x := Iff.rfl

/-- Sequential reduction for `IsRuDense`: `D` is `ru`-dense if and only if every element is the
`ru`-limit of a sequence in `D`. -/
theorem isRuDense_iff_seq {X : Type u} [AddCommGroup X] [PartialOrder X] [Module ℝ X]
    {D : Set X} :
    IsRuDense D ↔ ∀ x : X, ∃ y : ℕ → X, (∀ n, y n ∈ D) ∧ RuTendsto y x := by
  refine ⟨fun h x ↦ ?_, fun h x ↦ ?_⟩
  · obtain ⟨Γ, _, _, _, y, hy, ⟨u, hu⟩⟩ := h x
    obtain ⟨α₀, hseq⟩ := hu.exists_subseq
    exact ⟨fun n ↦ y (α₀ n), fun n ↦ hy (α₀ n), ⟨u, hseq⟩⟩
  · obtain ⟨y, hy, ⟨u, hu⟩⟩ := h x
    exact ⟨ULift.{u} ℕ, inferInstance, ⟨ULift.up 0⟩, isDirectedOrder_ulift_nat.{u},
      fun m ↦ y m.down, fun m ↦ hy m.down, ⟨u, ruTendstoWith_ulift hu⟩⟩

/-- Every element of a space with an `ru`-dense subset `D` is the `ru`-limit of a sequence in `D`.
-/
theorem IsRuDense.exists_seq_ruTendsto {X : Type u} [AddCommGroup X] [PartialOrder X] [Module ℝ X]
    {D : Set X} (hD : IsRuDense D) (x : X) :
    ∃ y : ℕ → X, (∀ n, y n ∈ D) ∧ RuTendsto y x :=
  isRuDense_iff_seq.mp hD x

/-- A subset `C ⊆ X` is *`ru`-complete* if every `ru`-Cauchy net in `C` `ru`-converges to a
point of `C`. -/
@[expose] def IsRuComplete {X : Type u} [AddCommGroup X] [PartialOrder X] [Module ℝ X]
    (C : Set X) : Prop :=
  ∀ ⦃Γ : Type u⦄ [Preorder Γ] [Nonempty Γ] [IsDirectedOrder Γ] (x : Γ → X) (u : X),
    (∀ α, x α ∈ C) → IsRuCauchyWith x u → ∃ a ∈ C, ∃ w : X, RuTendstoWith x a w

/-- Definitional unfolding of `OrderedVectorSpace.IsRuComplete`. -/
lemma isRuComplete_def {X : Type u} [AddCommGroup X] [PartialOrder X] [Module ℝ X] (C : Set X) :
    IsRuComplete C =
      (∀ ⦃Γ : Type u⦄ [Preorder Γ] [Nonempty Γ] [IsDirectedOrder Γ] (x : Γ → X) (u : X),
        (∀ α, x α ∈ C) → IsRuCauchyWith x u → ∃ a ∈ C, ∃ w : X, RuTendstoWith x a w) := rfl

/-- Unfolding characterization of `OrderedVectorSpace.IsRuComplete`. -/
lemma isRuComplete_iff {X : Type u} [AddCommGroup X] [PartialOrder X] [Module ℝ X] {C : Set X} :
    IsRuComplete C ↔
      ∀ ⦃Γ : Type u⦄ [Preorder Γ] [Nonempty Γ] [IsDirectedOrder Γ] (x : Γ → X) (u : X),
        (∀ α, x α ∈ C) → IsRuCauchyWith x u → ∃ a ∈ C, ∃ w : X, RuTendstoWith x a w := Iff.rfl

private lemma ruTendstoWith_of_seq_cauchy_subseq {Γ X : Type*} [Preorder Γ]
    [AddCommGroup X] [PartialOrder X] [IsOrderedAddMonoid X] [Module ℝ X] [PosSMulMono ℝ X]
    {x : Γ → X} {a u w : X} {α₀ : ℕ → Γ} (hmono_α : Monotone α₀)
    (hcau : ∀ n : ℕ, ∀ α ≥ α₀ n, ∀ β ≥ α₀ n,
      -(((n + 1 : ℕ) : ℝ)⁻¹ • u) ≤ x α - x β ∧ x α - x β ≤ ((n + 1 : ℕ) : ℝ)⁻¹ • u)
    (hu0 : 0 ≤ u) (hw : RuTendstoWith (fun n ↦ x (α₀ n)) a w) :
    RuTendstoWith x a (u + w) := by
  have hw0 : 0 ≤ w := RuTendstoWith.nonneg hw
  obtain ⟨N, hmono_N, hN⟩ := hw
  let k : ℕ → ℕ := fun n ↦ max (2 * n + 1) (N (2 * n + 1))
  have hk_mono : Monotone k := fun m n hmn ↦
    max_le_max (by omega) (hmono_N (by omega))
  refine ⟨fun n ↦ α₀ (k n), hmono_α.comp hk_mono, fun n α hα ↦ ?_⟩
  have h1 := hcau (2 * n + 1) α ((hmono_α (le_max_left _ _)).trans hα) (α₀ (k n))
    (hmono_α (le_max_left _ _))
  have h2 := hN (2 * n + 1) (k n) (le_max_right _ _)
  have hsc : ((2 * n + 1 + 1 : ℕ) : ℝ)⁻¹ • u + ((2 * n + 1 + 1 : ℕ) : ℝ)⁻¹ • w ≤
      ((n + 1 : ℕ) : ℝ)⁻¹ • (u + w) := by
    rw [← smul_add]
    exact smul_le_smul_right_of_nonneg' (nat_inv_add_one_le (by omega)) (add_nonneg hu0 hw0)
  rw [show x α - a = (x α - x (α₀ (k n))) + (x (α₀ (k n)) - a) by abel]
  refine ⟨(neg_le_neg hsc).trans ?_, (add_le_add h1.2 h2.2).trans hsc⟩
  rw [neg_add]
  exact add_le_add h1.1 h2.1

private lemma exists_ruTendsto_of_seq_complete {Γ X : Type*} [Preorder Γ] [IsDirectedOrder Γ]
    [AddCommGroup X] [PartialOrder X] [IsOrderedAddMonoid X] [Module ℝ X] [PosSMulMono ℝ X]
    {C : Set X}
    (hseq_comp : ∀ (y : ℕ → X) (u : X), (∀ n, y n ∈ C) → IsRuCauchyWith y u →
      ∃ a ∈ C, ∃ w : X, RuTendstoWith y a w)
    {x : Γ → X} {u : X} (hx : ∀ α, x α ∈ C) (hcau : IsRuCauchyWith x u) :
    ∃ a ∈ C, ∃ w : X, RuTendstoWith x a w := by
  have hu0 : 0 ≤ u := hcau.nonneg
  obtain ⟨α₀, hmono, hα₀⟩ := isRuCauchyWith_iff.mp hcau
  have hseq : IsRuCauchyWith (fun n ↦ x (α₀ n)) u :=
    isRuCauchyWith_iff.mpr ⟨id, monotone_id, fun n k hk l hl ↦
      hα₀ n (α₀ k) (hmono hk) (α₀ l) (hmono hl)⟩
  obtain ⟨a, haC, w, hw⟩ := hseq_comp (fun n ↦ x (α₀ n)) u (fun n ↦ hx (α₀ n)) hseq
  exact ⟨a, haC, u + w, ruTendstoWith_of_seq_cauchy_subseq hmono hα₀ hu0 hw⟩

/-- Sequential reduction for `IsRuComplete`: net `ru`-completeness is equivalent to sequential
`ru`-completeness. -/
theorem isRuComplete_iff_seq {X : Type u} [AddCommGroup X] [PartialOrder X]
    [IsOrderedAddMonoid X] [Module ℝ X] [PosSMulMono ℝ X] {C : Set X} :
    IsRuComplete C ↔
      ∀ (x : ℕ → X) (u : X), (∀ n, x n ∈ C) → IsRuCauchyWith x u →
        ∃ a ∈ C, ∃ w : X, RuTendstoWith x a w := by
  refine ⟨fun h x u hx hcau ↦ ?_,
    fun h Γ _ _ _ x u hx hcau ↦ exists_ruTendsto_of_seq_complete h hx hcau⟩
  have := isDirectedOrder_ulift_nat.{u}
  obtain ⟨α₀, hmono, hα₀⟩ := isRuCauchyWith_iff.mp hcau
  have hcau' : IsRuCauchyWith (fun m : ULift.{u} ℕ ↦ x m.down) u :=
    isRuCauchyWith_iff.mpr ⟨fun n ↦ ULift.up (α₀ n), fun _ _ hmn ↦ hmono hmn,
      fun n m₁ hm₁ m₂ hm₂ ↦ hα₀ n m₁.down hm₁ m₂.down hm₂⟩
  obtain ⟨a, haC, w, β₀, hmono_β, hβ₀⟩ := h (fun m : ULift.{u} ℕ ↦ x m.down) u
    (fun m ↦ hx m.down) hcau'
  exact ⟨a, haC, w, fun n ↦ (β₀ n).down, fun _ _ hmn ↦ hmono_β hmn,
    fun n m hm ↦ hβ₀ n (ULift.up m) hm⟩

/-- An `ru`-complete set `C` converges every `ru`-Cauchy net in `C` indexed in any universe `w`.
-/
theorem IsRuComplete.exists_ruTendsto_of_isRuCauchyWith.{u', w} {X : Type u'} {Γ : Type w}
    [Preorder Γ] [IsDirectedOrder Γ] [AddCommGroup X] [PartialOrder X] [IsOrderedAddMonoid X]
    [Module ℝ X] [PosSMulMono ℝ X] {C : Set X} (hC : IsRuComplete C) {x : Γ → X} {u : X}
    (hx : ∀ α, x α ∈ C) (hcau : IsRuCauchyWith x u) :
    ∃ a ∈ C, ∃ w : X, RuTendstoWith x a w :=
  exists_ruTendsto_of_seq_complete (isRuComplete_iff_seq.mp hC) hx hcau

/-- In an almost Archimedean OVS, every `ru`-complete subset is `ru`-closed. -/
theorem IsRuComplete.isRuClosed {X : Type u} [AddCommGroup X] [PartialOrder X]
    [IsOrderedAddMonoid X] [Module ℝ X] [PosSMulMono ℝ X] [IsAlmostArchimedeanOVS X]
    {C : Set X} (hC : IsRuComplete C) : IsRuClosed C := by
  intro Γ _ _ _ x a hx ⟨u, hu⟩
  obtain ⟨b, hbC, _, hconv⟩ := hC x u hx hu.isRuCauchyWith
  rwa [hu.unique_of_isAlmostArchimedeanOVS hconv]

end RuTopologicalProperties

/-! ### Order-Bounded Linear Maps Preserving Relative-Uniform Convergence -/

section OrderBoundedRu

/-- If a family of `ℝ`-linear maps `T : κ → X →ₗ[ℝ] Y` maps the symmetric order interval `[-u, u]`
uniformly into `[-v, v]`, and `x : Γ → X` `ru`-converges to `a` with regulator `u`, then
`(T k (x α))` converges uniformly in `k` to `T k a` with regulator `v` and the same tail indices
`α₀`. -/
theorem RuTendstoWith.comp_uniform_order_bounds {κ Γ X Y : Type*} [Preorder Γ]
    [AddCommGroup X] [PartialOrder X] [Module ℝ X] [PosSMulMono ℝ X]
    [AddCommGroup Y] [PartialOrder Y] [Module ℝ Y] [PosSMulMono ℝ Y]
    {T : κ → X →ₗ[ℝ] Y} {x : Γ → X} {a u : X} {v : Y}
    (hbd : ∀ (k : κ) (y : X), -u ≤ y → y ≤ u → -v ≤ T k y ∧ T k y ≤ v)
    (hx : RuTendstoWith x a u) :
    ∃ α₀ : ℕ → Γ, Monotone α₀ ∧
      ∀ (k : κ) (n : ℕ) (α : Γ), α₀ n ≤ α →
        -(((n + 1 : ℕ) : ℝ)⁻¹ • v) ≤ T k (x α) - T k a ∧
          T k (x α) - T k a ≤ ((n + 1 : ℕ) : ℝ)⁻¹ • v := by
  obtain ⟨α₀, hmono, hα₀⟩ := hx
  refine ⟨α₀, hmono, fun k n α hα ↦ ?_⟩
  obtain ⟨hlo, hhi⟩ := hα₀ n α hα
  have hn_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos n)
  have hinv_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ)⁻¹ := inv_pos.mpr hn_pos
  have hscaled_lo : -u ≤ ((n + 1 : ℕ) : ℝ) • (x α - a) := by
    have h1 := smul_le_smul_of_nonneg_left hlo hn_pos.le
    rw [smul_neg, smul_smul, mul_inv_cancel₀ hn_pos.ne', one_smul] at h1
    exact h1
  have hscaled_hi : ((n + 1 : ℕ) : ℝ) • (x α - a) ≤ u := by
    have h2 := smul_le_smul_of_nonneg_left hhi hn_pos.le
    rw [smul_smul, mul_inv_cancel₀ hn_pos.ne', one_smul] at h2
    exact h2
  obtain ⟨hTlo, hThi⟩ := hbd k (((n + 1 : ℕ) : ℝ) • (x α - a)) hscaled_lo hscaled_hi
  rw [map_smul, map_sub] at hTlo hThi
  have h1 := smul_le_smul_of_nonneg_left hTlo hinv_pos.le
  have h2 := smul_le_smul_of_nonneg_left hThi hinv_pos.le
  rw [smul_neg, smul_smul, inv_mul_cancel₀ hn_pos.ne', one_smul] at h1
  rw [smul_smul, inv_mul_cancel₀ hn_pos.ne', one_smul] at h2
  exact ⟨h1, h2⟩

/-- When `Y` is a directed OVS and `(T k)_{k : κ}` maps `[-u, u]` into an order-bounded subset of
`Y`, every net `RuTendstoWith x a u` maps uniformly across `κ` to
`RuTendstoWith (T k ∘ x) (T k a) v` with a common regulator `v ≥ 0` and monotone index sequence. -/
theorem RuTendstoWith.comp_linearMap_of_bdd_Icc {κ Γ X Y : Type*} [Preorder Γ]
    [AddCommGroup X] [PartialOrder X] [Module ℝ X] [PosSMulMono ℝ X]
    [AddCommGroup Y] [PartialOrder Y] [IsOrderedAddMonoid Y] [IsDirectedOrder Y]
    [Module ℝ Y] [PosSMulMono ℝ Y]
    {T : κ → X →ₗ[ℝ] Y} {x : Γ → X} {a u : X}
    (hbdd : BddBelow (⋃ k : κ, (T k) '' Set.Icc (-u) u) ∧
      BddAbove (⋃ k : κ, (T k) '' Set.Icc (-u) u))
    (hx : RuTendstoWith x a u) :
    ∃ v : Y, 0 ≤ v ∧ ∃ α₀ : ℕ → Γ, Monotone α₀ ∧
      ∀ (k : κ) (n : ℕ) (α : Γ), α₀ n ≤ α →
        -(((n + 1 : ℕ) : ℝ)⁻¹ • v) ≤ T k (x α) - T k a ∧
          T k (x α) - T k a ≤ ((n + 1 : ℕ) : ℝ)⁻¹ • v := by
  obtain ⟨⟨l, hl⟩, ⟨r, hr⟩⟩ := hbdd
  obtain ⟨w₁, hw₁, hw₁l, _⟩ := exists_nonneg_neg_le_le l
  obtain ⟨w₂, hw₂, _, hw₂r⟩ := exists_nonneg_neg_le_le r
  refine ⟨w₁ + w₂, add_nonneg hw₁ hw₂, hx.comp_uniform_order_bounds (fun k y hyl hyr ↦ ?_)⟩
  have hmem : T k y ∈ ⋃ j : κ, (T j) '' Set.Icc (-u) u :=
    Set.mem_iUnion.mpr ⟨k, y, ⟨hyl, hyr⟩, rfl⟩
  refine ⟨(neg_le_neg (le_add_of_nonneg_right hw₂)).trans (hw₁l.trans (hl hmem)),
    (hr hmem).trans (hw₂r.trans (le_add_of_nonneg_left hw₁))⟩

end OrderBoundedRu

end OrderedVectorSpace

namespace LinearMap

/-- Every order-bounded `ℝ`-linear map into a directed OVS preserves `RuTendstoWith` (transforming
`u` to some regulator `v ≥ 0`). -/
theorem IsOrderBounded.ruTendstoWith {Γ X Y : Type*} [Preorder Γ]
    [AddCommGroup X] [PartialOrder X] [IsOrderedAddMonoid X] [Module ℝ X] [PosSMulMono ℝ X]
    [AddCommGroup Y] [PartialOrder Y] [IsOrderedAddMonoid Y] [IsDirectedOrder Y]
    [Module ℝ Y] [PosSMulMono ℝ Y]
    {T : X →ₗ[ℝ] Y} (hT : PaperLib.LinearMap.IsOrderBounded T) {x : Γ → X} {a u : X}
    (hx : OrderedVectorSpace.RuTendstoWith x a u) :
    ∃ v : Y, 0 ≤ v ∧ OrderedVectorSpace.RuTendstoWith (fun α ↦ T (x α)) (T a) v := by
  have hu0 : 0 ≤ u := hx.nonneg
  have hsym : -u ≤ u := (neg_nonpos.mpr hu0).trans hu0
  have hbdd : BddBelow (⋃ _ : Unit, T '' Set.Icc (-u) u) ∧
      BddAbove (⋃ _ : Unit, T '' Set.Icc (-u) u) := by
    simpa only [Set.iUnion_const] using PaperLib.LinearMap.isOrderBounded_iff.mp hT hsym
  obtain ⟨v, hv0, α₀, hmono, hbd⟩ :=
    hx.comp_linearMap_of_bdd_Icc (T := fun _ : Unit ↦ T) hbdd
  exact ⟨v, hv0, α₀, hmono, fun n α hα ↦ hbd () n α hα⟩

/-- Every order-bounded `ℝ`-linear map into a directed OVS preserves `RuTendsto`. -/
theorem IsOrderBounded.ruTendsto {Γ X Y : Type*} [Preorder Γ]
    [AddCommGroup X] [PartialOrder X] [IsOrderedAddMonoid X] [Module ℝ X] [PosSMulMono ℝ X]
    [AddCommGroup Y] [PartialOrder Y] [IsOrderedAddMonoid Y] [IsDirectedOrder Y]
    [Module ℝ Y] [PosSMulMono ℝ Y]
    {T : X →ₗ[ℝ] Y} (hT : PaperLib.LinearMap.IsOrderBounded T) {x : Γ → X} {a : X}
    (hx : OrderedVectorSpace.RuTendsto x a) :
    OrderedVectorSpace.RuTendsto (fun α ↦ T (x α)) (T a) :=
  let ⟨_, hu⟩ := hx
  let ⟨v, _, hv⟩ := IsOrderBounded.ruTendstoWith hT hu
  ⟨v, hv⟩

end LinearMap
