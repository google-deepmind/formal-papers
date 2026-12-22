module

public import PaperLib.Analysis.Normed.BanachLattice.Operators.Defs
public import TauCeti.Analysis.Normed.Operator.WeaklyCompact.Basic
public import TauCeti.Topology.ContinuousMap.ZeroAtInfty.Discrete

import PaperLib.Analysis.Normed.BanachLattice.Operators.GelfandPhillips
import PaperLib.Analysis.Normed.BanachLattice.WeakCompactness
import Mathlib.Analysis.Normed.Module.Completion
import Mathlib.Analysis.Normed.Operator.Extend
import TauCeti.Analysis.Normed.Lp.Schur
import TauCeti.Analysis.Normed.Module.WeakSpace.SeqCompact
import TauCeti.Topology.Algebra.Module.WeakSpace.Basic
import TauCeti.Topology.Algebra.Module.WeakSpace.DiagonalNet
import TauCeti.Topology.Algebra.Module.WeakSpace.GammaConvergence
import TauCeti.Topology.Algebra.Module.WeakSpace.Semicontinuity
import TauCeti.Topology.ContinuousMap.ZeroAtInfty.Dual

/-!
# Series Operators Out of $c_0$ and Dodds–Fremlin Characterization and Factorization

This module constructs continuous linear series operators out of `C₀(ℕ, ℝ)` for weakly
unconditionally Cauchy sequences, establishes the Dodds–Fremlin disjoint-sequence characterization
and order-continuous Banach-lattice factorization of order-weakly compact operators, and deduces
AM-compactness under limited order intervals, under standard Lean axioms:

1. **Series operators out of $c_0$ and disjoint interval bounds**:
   - `BanachLattice.summable_c0_smul`, `BanachLattice.c0SeriesCLM`,
     `BanachLattice.c0SeriesCLM_apply`, `BanachLattice.c0SeriesCLM_single`,
     `BanachLattice.norm_c0SeriesCLM_le`, and
     `BanachLattice.abs_sum_smul_le_of_disjoint_Icc`.
2. **Dodds–Fremlin characterization and factorization**:
   - `ContinuousLinearMap.IsWeaklyCompact.isOrderWeaklyCompactOperator`: every weakly compact
     operator out of a normed Riesz space is order-weakly compact.
   - `ContinuousLinearMap.IsOrderWeaklyCompactOperator.tendsto_disjoint_Icc_zero`,
     `ContinuousLinearMap.isOrderWeaklyCompactOperator_iff_disjoint_Icc_tendsto_zero`,
     `ContinuousLinearMap.isOrderWeaklyCompactOperator_iff_disjoint_nonneg_tendsto_zero`,
     `ContinuousLinearMap.tfae_isOrderWeaklyCompactOperator`: equivalence of order-weak
     compactness of `T : E →L[ℝ] Y` with norm-nullity of `T` along order-bounded disjoint
     sequences in `E`.
   - `ContinuousLinearMap.IsOrderWeaklyCompactOperator.exists_factorization_hasOrderContinuousNorm`:
     factorization `T = S.comp Q` through a Banach lattice `G` with `HasOrderContinuousNorm G` via
     a continuous lattice homomorphism `Q : E →L[ℝ] G` with dense range and `‖S‖ ≤ 1`.
   - `ContinuousLinearMap.IsOrderWeaklyCompactOperator`
     `.isAMCompactOperator_of_hasLimitedOrderIntervals` and
     `ContinuousLinearMap.IsWeaklyCompact.isAMCompactOperator_of_hasLimitedOrderIntervals`:
     when `E` has limited order intervals, every order-weakly compact (and hence every weakly
     compact) operator `T : E →L[ℝ] Y` is AM-compact.

## Main declarations

- `BanachLattice.summable_c0_smul`, `BanachLattice.c0SeriesCLM`,
  `BanachLattice.c0SeriesCLM_apply`, `BanachLattice.c0SeriesCLM_single`,
  `BanachLattice.norm_c0SeriesCLM_le`, `BanachLattice.abs_sum_smul_le_of_disjoint_Icc`
- `ContinuousLinearMap.IsWeaklyCompact.isOrderWeaklyCompactOperator`
- `ContinuousLinearMap.IsOrderWeaklyCompactOperator.tendsto_disjoint_Icc_zero`
- `ContinuousLinearMap.IsOrderWeaklyCompactOperator.exists_factorization_hasOrderContinuousNorm`
- `ContinuousLinearMap.isOrderWeaklyCompactOperator_iff_disjoint_Icc_tendsto_zero`
- `ContinuousLinearMap.isOrderWeaklyCompactOperator_iff_disjoint_nonneg_tendsto_zero`
- `ContinuousLinearMap.tfae_isOrderWeaklyCompactOperator`
- `ContinuousLinearMap.IsOrderWeaklyCompactOperator`
  `.isAMCompactOperator_of_hasLimitedOrderIntervals`
- `ContinuousLinearMap.IsWeaklyCompact.isAMCompactOperator_of_hasLimitedOrderIntervals`

## References

* Safak Alpay, Svetlana Gorokhova, *On limited and almost limited operators between Banach
  lattices*, arXiv:2402.09123 (2024) (source licensed under CC BY 4.0).
-/

public section

open Bornology Filter Function Metric Set Topology
open scoped ENNReal Pointwise ZeroAtInfty

/-! ### 1. Series Operators Out of $c_0$ and Lattice Inequalities -/

namespace BanachLattice

section C0SeriesHelpers

private lemma sub_posPart_sub_eq_inf {L : Type*} [AddCommGroup L] [Lattice L]
    [IsOrderedAddMonoid L] (a b : L) : a - (a - b)⁺ = a ⊓ b := by
  rw [posPart_def, sub_eq_add_neg, neg_sup, neg_sub, neg_zero, add_inf, add_zero,
    show a + (b - a) = b by abel, inf_comm]

private lemma abs_sup_sub_sup_le {L : Type*} [AddCommGroup L] [Lattice L] [IsOrderedAddMonoid L]
    (a₁ b₁ a₂ b₂ : L) : |(a₁ ⊔ b₁) - (a₂ ⊔ b₂)| ≤ |a₁ - a₂| + |b₁ - b₂| := by
  have hbound (x₁ y₁ x₂ y₂ : L) :
      (x₁ ⊔ y₁) - (x₂ ⊔ y₂) ≤ |x₁ - x₂| + |y₁ - y₂| := by
    rw [sub_le_iff_le_add]
    refine sup_le ?_ ?_
    · calc x₁ = (x₁ - x₂) + x₂ := (sub_add_cancel x₁ x₂).symm
        _ ≤ |x₁ - x₂| + (x₂ ⊔ y₂) := add_le_add (le_abs_self _) le_sup_left
        _ ≤ (|x₁ - x₂| + |y₁ - y₂|) + (x₂ ⊔ y₂) := by
          gcongr; exact le_add_of_nonneg_right (abs_nonneg _)
    · calc y₁ = (y₁ - y₂) + y₂ := (sub_add_cancel y₁ y₂).symm
        _ ≤ |y₁ - y₂| + (x₂ ⊔ y₂) := add_le_add (le_abs_self _) le_sup_right
        _ ≤ (|x₁ - x₂| + |y₁ - y₂|) + (x₂ ⊔ y₂) := by
          gcongr; exact le_add_of_nonneg_left (abs_nonneg _)
  refine sup_le (hbound a₁ b₁ a₂ b₂) ?_
  rw [neg_sub]
  simpa only [abs_sub_comm a₂ a₁, abs_sub_comm b₂ b₁] using hbound a₂ b₂ a₁ b₁

private lemma abs_inf_sub_inf_le {L : Type*} [AddCommGroup L] [Lattice L] [IsOrderedAddMonoid L]
    (a₁ b₁ a₂ b₂ : L) : |(a₁ ⊓ b₁) - (a₂ ⊓ b₂)| ≤ |a₁ - a₂| + |b₁ - b₂| := by
  have heq : (a₁ ⊓ b₁) - (a₂ ⊓ b₂) = -(((-a₁) ⊔ (-b₁)) - ((-a₂) ⊔ (-b₂))) := by
    rw [← neg_neg (a₁ ⊓ b₁), ← neg_neg (a₂ ⊓ b₂), neg_inf, neg_inf]
    abel
  rw [heq, abs_neg]
  refine (abs_sup_sub_sup_le (-a₁) (-b₁) (-a₂) (-b₂)).trans_eq ?_
  have h1 : |-a₁ - -a₂| = |a₁ - a₂| := by
    have : -a₁ - -a₂ = -(a₁ - a₂) := by abel
    rw [this, abs_neg]
  have h2 : |-b₁ - -b₂| = |b₁ - b₂| := by
    have : -b₁ - -b₂ = -(b₁ - b₂) := by abel
    rw [this, abs_neg]
  rw [h1, h2]

private lemma isClosed_nonneg_cone {L : Type*} [NormedAddCommGroup L] [Lattice L]
    [IsOrderedAddMonoid L] [HasSolidNorm L] : IsClosed {x : L | 0 ≤ x} := by
  have hcont_sup_zero : Continuous (fun z : L ↦ z ⊔ 0) := by
    refine Metric.continuous_iff.mpr fun x ε hε ↦ ⟨ε, hε, fun y hxy ↦ ?_⟩
    rw [dist_eq_norm] at hxy ⊢
    have hle : |(y ⊔ 0) - (x ⊔ 0)| ≤ |y - x| := by
      simpa using abs_sup_sub_sup_le y 0 x 0
    exact (HasSolidNorm.solid hle).trans_lt hxy
  have heq : {x : L | 0 ≤ x} = {x : L | (-x) ⊔ 0 = 0} := by
    ext x; simp [sup_eq_right]
  rw [heq]
  exact isClosed_eq (hcont_sup_zero.comp continuous_neg) continuous_const

private lemma isClosed_Icc_banachLattice {L : Type*} [NormedAddCommGroup L] [Lattice L]
    [IsOrderedAddMonoid L] [HasSolidNorm L] (a b : L) : IsClosed (Set.Icc a b) := by
  have h1 : IsClosed {x : L | a ≤ x} := by
    have heq : {x : L | a ≤ x} = (fun x ↦ x - a) ⁻¹' {z : L | 0 ≤ z} := by
      ext x; simp [sub_nonneg]
    rw [heq]
    exact isClosed_nonneg_cone.preimage (continuous_id.sub continuous_const)
  have h2 : IsClosed {x : L | x ≤ b} := by
    have heq : {x : L | x ≤ b} = (fun x ↦ b - x) ⁻¹' {z : L | 0 ≤ z} := by
      ext x; simp [sub_nonneg]
    rw [heq]
    exact isClosed_nonneg_cone.preimage (continuous_const.sub continuous_id)
  exact h1.inter h2

/-- If finite linear combinations `∑ k ∈ s, c k • z k` are bounded in norm by `C * B` whenever
`∀ k ∈ s, |c k| ≤ B`, then `fun k ↦ ξ k • z k` is summable in `Z` for every `ξ : C₀(ℕ, ℝ)`. -/
theorem summable_c0_smul {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    [CompleteSpace Z] {z : ℕ → Z} {C : ℝ} (hC : 0 ≤ C)
    (hbdd : ∀ (s : Finset ℕ) (c : ℕ → ℝ) (B : ℝ), 0 ≤ B → (∀ k ∈ s, |c k| ≤ B) →
      ‖∑ k ∈ s, c k • z k‖ ≤ C * B)
    (ξ : C₀(ℕ, ℝ)) : Summable (fun k : ℕ ↦ ξ k • z k) := by
  rw [summable_iff_vanishing_norm]
  intro ε hε
  let δ : ℝ := ε / (C + 1)
  have hδ : 0 < δ := div_pos hε (by positivity)
  have hfin : {k : ℕ | δ ≤ |ξ k|}.Finite := by
    refine (eventually_cofinite.mp (Metric.tendsto_nhds.mp ξ.tendsto_cofinite δ hδ)).subset
      fun k hk ↦ ?_
    simpa only [mem_ofPred_eq, Real.dist_eq, sub_zero, not_lt] using hk
  refine ⟨hfin.toFinset, fun t hdisj ↦ ?_⟩
  have ht_le : ∀ k ∈ t, |ξ k| ≤ δ := fun k hkt ↦ by
    by_contra hgt
    exact Finset.disjoint_left.mp hdisj hkt (hfin.mem_toFinset.mpr (not_le.mp hgt).le)
  calc ‖∑ k ∈ t, ξ k • z k‖ ≤ C * δ := hbdd t ξ δ hδ.le ht_le
    _ = C * ε / (C + 1) := mul_div_assoc' C ε (C + 1)
    _ < ε := (div_lt_iff₀ (by positivity)).mpr (by nlinarith)

/-- Continuous linear operator `C₀(ℕ, ℝ) →L[ℝ] Z` sending `ξ` to `∑' k : ℕ, ξ k • z k`
for a sequence `z : ℕ → Z` whose finite `ℓ^∞`-weighted sums are bounded by `C`. -/
noncomputable def c0SeriesCLM {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    [CompleteSpace Z] (z : ℕ → Z) {C : ℝ} (hC : 0 ≤ C)
    (hbdd : ∀ (s : Finset ℕ) (c : ℕ → ℝ) (B : ℝ), 0 ≤ B → (∀ k ∈ s, |c k| ≤ B) →
      ‖∑ k ∈ s, c k • z k‖ ≤ C * B) : C₀(ℕ, ℝ) →L[ℝ] Z :=
  LinearMap.mkContinuous
    { toFun := fun ξ ↦ ∑' k : ℕ, ξ k • z k
      map_add' := fun ξ ζ ↦ by
        simp only [FunLike.coe_add, Pi.add_apply, add_smul]
        exact (summable_c0_smul hC hbdd ξ).tsum_add (summable_c0_smul hC hbdd ζ)
      map_smul' := fun r ξ ↦ by
        simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, mul_smul, RingHom.id_apply]
        exact (summable_c0_smul hC hbdd ξ).tsum_const_smul r }
    C fun ξ ↦ by
      have hlim := ((summable_c0_smul hC hbdd ξ).hasSum.tendsto_sum_nat).norm
      refine le_of_tendsto hlim (Eventually.of_forall fun N ↦ ?_)
      exact hbdd (Finset.range N) ξ ‖ξ‖ (norm_nonneg ξ) fun k _ ↦
        (Real.norm_eq_abs (ξ k)).symm.trans_le (ξ.norm_coe_le_norm k)

/-- Explicit series formula for `c0SeriesCLM`. -/
theorem c0SeriesCLM_apply {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    [CompleteSpace Z] (z : ℕ → Z) {C : ℝ} (hC : 0 ≤ C)
    (hbdd : ∀ (s : Finset ℕ) (c : ℕ → ℝ) (B : ℝ), 0 ≤ B → (∀ k ∈ s, |c k| ≤ B) →
      ‖∑ k ∈ s, c k • z k‖ ≤ C * B) (ξ : C₀(ℕ, ℝ)) :
    c0SeriesCLM z hC hbdd ξ = ∑' k : ℕ, ξ k • z k := by rfl

/-- Evaluation of `c0SeriesCLM` on a coordinate basis vector `ZeroAtInftyContinuousMap.single`. -/
@[simp]
theorem c0SeriesCLM_single {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    [CompleteSpace Z] (z : ℕ → Z) {C : ℝ} (hC : 0 ≤ C)
    (hbdd : ∀ (s : Finset ℕ) (c : ℕ → ℝ) (B : ℝ), 0 ≤ B → (∀ k ∈ s, |c k| ≤ B) →
      ‖∑ k ∈ s, c k • z k‖ ≤ C * B) (k : ℕ) (r : ℝ) :
    c0SeriesCLM z hC hbdd (ZeroAtInftyContinuousMap.single k r) = r • z k := by
  rw [c0SeriesCLM_apply, tsum_eq_single k fun j hjk ↦ by
    rw [ZeroAtInftyContinuousMap.single_eq_of_ne hjk, zero_smul]]
  rw [ZeroAtInftyContinuousMap.single_eq_same]

/-- Operator-norm bound `‖c0SeriesCLM z hC hbdd‖ ≤ C`. -/
theorem norm_c0SeriesCLM_le {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    [CompleteSpace Z] (z : ℕ → Z) {C : ℝ} (hC : 0 ≤ C)
    (hbdd : ∀ (s : Finset ℕ) (c : ℕ → ℝ) (B : ℝ), 0 ≤ B → (∀ k ∈ s, |c k| ≤ B) →
      ‖∑ k ∈ s, c k • z k‖ ≤ C * B) :
    ‖c0SeriesCLM z hC hbdd‖ ≤ C :=
  LinearMap.mkContinuous_norm_le _ hC _

/-- Order bound `|∑ k ∈ s, c k • d k| ≤ B • u` for finite linear combinations of a disjoint
sequence `d` inside the symmetric order interval `Set.Icc (-u) u` (`0 ≤ u`). -/
theorem abs_sum_smul_le_of_disjoint_Icc {E : Type*} [AddCommGroup E] [Module ℝ E]
    [Lattice E] [IsOrderedAddMonoid E] [PosSMulMono ℝ E] {u : E} (hu : 0 ≤ u) {d : ℕ → E}
    (hd_Icc : ∀ n, d n ∈ Set.Icc (-u) u) (hd_disj : IsDisjointSeq d)
    (s : Finset ℕ) (c : ℕ → ℝ) {B : ℝ} (hB : 0 ≤ B) (hc : ∀ k ∈ s, |c k| ≤ B) :
    |∑ k ∈ s, c k • d k| ≤ B • u := by
  rw [abs_sum_smul_of_isDisjointSeq hd_disj c s]
  rcases s.eq_empty_or_nonempty with rfl | hne
  · simp [smul_nonneg hB hu]
  · calc ∑ k ∈ s, |c k| • |d k|
        ≤ ∑ k ∈ s, B • |d k| := Finset.sum_le_sum fun k hk ↦
          smul_le_smul_of_nonneg_right (hc k hk) (abs_nonneg _)
      _ = B • ∑ k ∈ s, |d k| := Finset.smul_sum.symm
      _ = B • s.sup' hne (fun k ↦ |d k|) := by
          rw [sum_eq_sup'_of_isDisjointSeq hd_disj.abs (fun _ ↦ abs_nonneg _) hne]
      _ ≤ B • u := smul_le_smul_of_nonneg_left
          (Finset.sup'_le hne _ fun k _ ↦ sup_le (hd_Icc k).2 (neg_le.mp (hd_Icc k).1)) hB

end C0SeriesHelpers

end BanachLattice

/-! ### 2. Dodds–Fremlin Characterization and Factorization -/

namespace ContinuousLinearMap

open BanachLattice

section WeaklyCompactToOWC

/-- Every weakly compact operator out of a normed Riesz space is order-weakly compact. -/
theorem IsWeaklyCompact.isOrderWeaklyCompactOperator {E Y : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [Lattice E] [IsOrderedAddMonoid E]
    [HasSolidNorm E] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {T : E →L[ℝ] Y} (hT : T.IsWeaklyCompact) : T.IsOrderWeaklyCompactOperator := by
  rw [isOrderWeaklyCompactOperator_iff_symm]
  intro u _
  refine hT.isCompact_closure_image (isBounded_iff_forall_norm_le.mpr ⟨‖u‖, fun x hx ↦ ?_⟩)
  exact HasSolidNorm.solid ((sup_le hx.2 (neg_le.mp hx.1)).trans (le_abs_self u))

end WeaklyCompactToOWC

section DoddsFremlinForward

/-- Forward Dodds–Fremlin implication: if `T : E →L[ℝ] Y` is order-weakly compact, then `T` maps
every disjoint sequence in an order interval `Set.Icc (-u) u` (`0 ≤ u`) to a norm-null sequence
(proved via Gantmacher's theorem on `T ∘ J : C₀(ℕ, ℝ) →L[ℝ] Y` and Schur's property of `ℓ¹(ℕ)`). -/
theorem IsOrderWeaklyCompactOperator.tendsto_disjoint_Icc_zero {E Y : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [Lattice E] [IsOrderedAddMonoid E]
    [PosSMulMono ℝ E] [HasSolidNorm E] [CompleteSpace E]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {T : E →L[ℝ] Y} (hT : T.IsOrderWeaklyCompactOperator) {u : E} (hu : 0 ≤ u)
    {d : ℕ → E} (hd_Icc : ∀ n, d n ∈ Set.Icc (-u) u) (hd_disj : IsDisjointSeq d) :
    Tendsto (fun n ↦ T (d n)) atTop (𝓝 0) := by
  have hbdd : ∀ (s : Finset ℕ) (c : ℕ → ℝ) (B : ℝ), 0 ≤ B → (∀ k ∈ s, |c k| ≤ B) →
      ‖∑ k ∈ s, c k • d k‖ ≤ ‖u‖ * B := fun s c B hB hc ↦ by
    have habs := abs_sum_smul_le_of_disjoint_Icc hu hd_Icc hd_disj s c hB hc
    exact (HasSolidNorm.solid (habs.trans (le_abs_self _))).trans_eq
      (by rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hB, mul_comm])
  let J : C₀(ℕ, ℝ) →L[ℝ] E := c0SeriesCLM d (norm_nonneg u) hbdd
  have hJ_ball : ∀ ξ ∈ Metric.closedBall (0 : C₀(ℕ, ℝ)) 1, J ξ ∈ Set.Icc (-u) u := by
    intro ξ hξ
    have hξ1 : ‖ξ‖ ≤ 1 := mem_closedBall_zero_iff.mp hξ
    have hlim : Tendsto (fun N ↦ ∑ k ∈ Finset.range N, ξ k • d k) atTop (𝓝 (J ξ)) :=
      (summable_c0_smul (norm_nonneg u) hbdd ξ).hasSum.tendsto_sum_nat
    refine (isClosed_Icc_banachLattice (-u) u).mem_of_tendsto hlim
      (Eventually.of_forall fun N ↦ ?_)
    have habs : |∑ k ∈ Finset.range N, ξ k • d k| ≤ (1 : ℝ) • u :=
      abs_sum_smul_le_of_disjoint_Icc hu hd_Icc hd_disj (Finset.range N) ξ zero_le_one fun k _ ↦
        ((Real.norm_eq_abs (ξ k)).symm.trans_le (ξ.norm_coe_le_norm k)).trans hξ1
    rw [one_smul] at habs
    exact ⟨neg_le.mp (le_sup_right.trans habs), le_sup_left.trans habs⟩
  let L : C₀(ℕ, ℝ) →L[ℝ] Y := T.comp J
  have hL_wc : L.IsWeaklyCompact := by
    rw [isWeaklyCompact_def]
    refine (hT (-u) u).of_isClosed_subset isClosed_closure (closure_mono (image_mono ?_))
    rintro _ ⟨ξ, hξ, rfl⟩
    exact ⟨J ξ, hJ_ball ξ hξ, rfl⟩
  let eDual : StrongDual ℝ C₀(ℕ, ℝ) →L[ℝ] lp (fun _ : ℕ ↦ ℝ) 1 :=
    (ZeroAtInftyContinuousMap.dualEquiv ℝ ℕ).symm.toContinuousLinearEquiv.toContinuousLinearMap
  let R : StrongDual ℝ Y →L[ℝ] lp (fun _ : ℕ ↦ ℝ) 1 :=
    eDual.comp (ContinuousLinearMap.precomp ℝ L)
  have hR_wc : R.IsWeaklyCompact := hL_wc.precomp.clm_comp eDual
  have hR_eval (g : StrongDual ℝ Y) (n : ℕ) : R g n = g (T (d n)) := by
    change (ZeroAtInftyContinuousMap.dualEquiv ℝ ℕ).symm (g.comp L) n = g (T (d n))
    rw [ZeroAtInftyContinuousMap.dualEquiv_symm_apply]
    simp only [comp_apply, L, J, c0SeriesCLM_single, one_smul]
  by_contra hnot
  obtain ⟨U, hU, hfreq⟩ := not_tendsto_iff_exists_frequently_notMem.mp hnot
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hU
  have hfreq_ε : ∃ᶠ n in atTop, ε ≤ ‖T (d n)‖ :=
    hfreq.mono fun n hn ↦ not_lt.mp fun hlt ↦ hn (hball (by simpa [dist_eq_norm] using hlt))
  obtain ⟨φ, hφ_mono, hφ_ge⟩ := extraction_of_frequently_atTop hfreq_ε
  have hne (k : ℕ) : ‖T (d (φ k))‖ ≠ 0 := (hε.trans_le (hφ_ge k)).ne'
  choose g hg_norm hg_eval using fun k ↦ exists_dual_vector ℝ (T (d (φ k))) (hne k)
  have hK : IsCompact (closure (toWeakSpace ℝ (lp (fun _ : ℕ ↦ ℝ) 1) ''
      (R '' Metric.closedBall 0 1))) := isWeaklyCompact_def.mp hR_wc
  have hg_mem (k : ℕ) : R (g k) ∈ R '' Metric.closedBall 0 1 :=
    ⟨g k, mem_closedBall_zero_iff.mpr (hg_norm k).le, rfl⟩
  obtain ⟨a, ψ, hψ_mono, hweak⟩ :=
    TauCeti.tendsto_subseq_toWeakSpace_of_isCompact_closure hK hg_mem
  have hnorm_lim : Tendsto (fun m ↦ R (g (ψ m))) atTop (𝓝 a) :=
    lp.tendsto_of_tendsto_toWeakSpace_one hweak
  have hdiff_zero : Tendsto (fun m ↦ ‖R (g (ψ m)) - a‖) atTop (𝓝 0) :=
    tendsto_iff_norm_sub_tendsto_zero.mp hnorm_lim
  have ha_summable : Summable (fun n : ℕ ↦ ‖a n‖) := by
    have hmem := lp.memℓp a
    rw [memℓp_gen_iff zero_lt_one] at hmem
    simpa using hmem
  have ha_sub : Tendsto (fun m ↦ ‖a (φ (ψ m))‖) atTop (𝓝 0) :=
    ha_summable.tendsto_atTop_zero.comp (hφ_mono.comp hψ_mono).tendsto_atTop
  have hcoord_lim : Tendsto (fun m ↦ |R (g (ψ m)) (φ (ψ m))|) atTop (𝓝 0) := by
    refine squeeze_zero (fun _ ↦ abs_nonneg _) (fun m ↦ ?_)
      (by simpa using hdiff_zero.add ha_sub)
    have htri : |R (g (ψ m)) (φ (ψ m))| ≤
        |(R (g (ψ m)) - a) (φ (ψ m))| + |a (φ (ψ m))| := by
      simpa only [FunLike.coe_sub, Pi.sub_apply, sub_add_cancel] using
        abs_add_le ((R (g (ψ m)) - a) (φ (ψ m))) (a (φ (ψ m)))
    refine htri.trans (add_le_add ?_ (Real.norm_eq_abs _).symm.le)
    exact (Real.norm_eq_abs _).symm.trans_le (lp.norm_apply_le_norm one_ne_zero _ _)
  have hcoord_ge (m : ℕ) : ε ≤ |R (g (ψ m)) (φ (ψ m))| := by
    simpa [hR_eval, hg_eval] using hφ_ge (ψ m)
  exact not_le_of_gt hε (ge_of_tendsto' hcoord_lim hcoord_ge)

end DoddsFremlinForward

/-! ### 3. Solid Seminorm Completion for Dodds–Fremlin Factorization -/

section DoddsFremlinCompletion

universe u v

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [Lattice E]
  [IsOrderedAddMonoid E] [PosSMulMono ℝ E] [HasSolidNorm E]
  {Y : Type v} [NormedAddCommGroup Y] [NormedSpace ℝ Y]

private noncomputable def dfVal (T : E →L[ℝ] Y) (x : E) : ℝ :=
  sSup ((fun y : E ↦ ‖T y‖) '' Set.Icc (-|x|) |x|)

omit [PosSMulMono ℝ E] in
private lemma dfVal_bddAbove (T : E →L[ℝ] Y) (x : E) :
    BddAbove ((fun y : E ↦ ‖T y‖) '' Set.Icc (-|x|) |x|) :=
  ⟨‖T‖ * ‖x‖, by
    rintro _ ⟨y, hy, rfl⟩
    exact (T.le_opNorm y).trans <| mul_le_mul_of_nonneg_left
      (HasSolidNorm.solid (sup_le hy.2 (neg_le.mp hy.1))) (norm_nonneg T)⟩

omit [NormedSpace ℝ E] [PosSMulMono ℝ E] [HasSolidNorm E] in
private lemma dfVal_nonempty (x : E) : (Set.Icc (-|x|) |x|).Nonempty :=
  ⟨0, neg_nonpos.mpr (abs_nonneg x), abs_nonneg x⟩

omit [PosSMulMono ℝ E] [HasSolidNorm E] in
private lemma dfVal_zero (T : E →L[ℝ] Y) : dfVal T 0 = 0 := by
  dsimp [dfVal]
  have hIcc : Set.Icc (-|(0 : E)|) |(0 : E)| = {0} := by simp
  rw [hIcc, image_singleton, map_zero, norm_zero, csSup_singleton]

omit [PosSMulMono ℝ E] in
private lemma norm_apply_le_dfVal (T : E →L[ℝ] Y) (x : E) : ‖T x‖ ≤ dfVal T x :=
  le_csSup (dfVal_bddAbove T x) ⟨x, ⟨neg_le.mp (neg_le_abs x), le_abs_self x⟩, rfl⟩

omit [PosSMulMono ℝ E] in
private lemma dfVal_le_opNorm_mul (T : E →L[ℝ] Y) (x : E) : dfVal T x ≤ ‖T‖ * ‖x‖ :=
  csSup_le ((dfVal_nonempty x).image _) <| by
    rintro _ ⟨y, hy, rfl⟩
    exact (T.le_opNorm y).trans <| mul_le_mul_of_nonneg_left
      (HasSolidNorm.solid (sup_le hy.2 (neg_le.mp hy.1))) (norm_nonneg T)

omit [PosSMulMono ℝ E] in
private lemma dfVal_solid (T : E →L[ℝ] Y) {x z : E} (h : |x| ≤ |z|) :
    dfVal T x ≤ dfVal T z :=
  csSup_le_csSup (dfVal_bddAbove T z) ((dfVal_nonempty x).image _) <|
    image_mono fun _ hy ↦ ⟨(neg_le_neg h).trans hy.1, hy.2.trans h⟩

omit [PosSMulMono ℝ E] in
private lemma dfVal_add_le (T : E →L[ℝ] Y) (x z : E) :
    dfVal T (x + z) ≤ dfVal T x + dfVal T z := by
  refine csSup_le ((dfVal_nonempty (x + z)).image _) ?_
  rintro _ ⟨w, hw, rfl⟩
  have hw_le : |w| ≤ |x| + |z| := (sup_le hw.2 (neg_le.mp hw.1)).trans (abs_add_le x z)
  have hw1 : -(|x| + |z|) ≤ w := neg_le.mp (le_sup_right.trans hw_le)
  have hw2 : w ≤ |x| + |z| := le_sup_left.trans hw_le
  let w₁ : E := (w ⊓ |x|) ⊔ (-|x|)
  have hw₁_mem : w₁ ∈ Set.Icc (-|x|) |x| :=
    ⟨le_sup_right, sup_le inf_le_right (neg_le_self (abs_nonneg x))⟩
  have hw₂_mem : w - w₁ ∈ Set.Icc (-|z|) |z| := by
    refine ⟨neg_le_sub_iff_le_add'.mpr ?_, sub_le_iff_le_add.mpr ?_⟩
    · refine sup_le (inf_le_left.trans (le_add_of_nonneg_left (abs_nonneg z))) ?_
      exact neg_le_iff_add_nonneg'.mpr (by
        have := sub_nonneg.mpr hw1
        rwa [sub_neg_eq_add, add_comm w, add_assoc] at this)
    · rw [add_comm]
      have hsub : w - |z| ≤ w ⊓ |x| :=
        le_inf (sub_le_self w (abs_nonneg z)) (sub_le_iff_le_add.mpr hw2)
      exact sub_le_iff_le_add.mp (hsub.trans le_sup_left)
  calc ‖T w‖ = ‖T w₁ + T (w - w₁)‖ := by rw [← map_add, add_sub_cancel]
    _ ≤ ‖T w₁‖ + ‖T (w - w₁)‖ := norm_add_le _ _
    _ ≤ dfVal T x + dfVal T z := add_le_add
        (le_csSup (dfVal_bddAbove T x) ⟨w₁, hw₁_mem, rfl⟩)
        (le_csSup (dfVal_bddAbove T z) ⟨w - w₁, hw₂_mem, rfl⟩)

private lemma dfVal_smul_le (T : E →L[ℝ] Y) (r : ℝ) (x : E) :
    dfVal T (r • x) ≤ ‖r‖ * dfVal T x := by
  rw [Real.norm_eq_abs]
  rcases eq_or_ne r 0 with rfl | hr0
  · rw [zero_smul, abs_zero, zero_mul, dfVal_zero]
  · have hrpos : 0 < |r| := abs_pos.mpr hr0
    refine csSup_le ((dfVal_nonempty (r • x)).image _) ?_
    rintro _ ⟨y, hy, rfl⟩
    have hy_abs : |y| ≤ |r| • |x| :=
      (sup_le hy.2 (neg_le.mp hy.1)).trans_eq (abs_smul_real r x)
    let y' : E := |r|⁻¹ • y
    have hy'_mem : y' ∈ Set.Icc (-|x|) |x| := by
      have hle : |y'| ≤ |x| := by
        dsimp [y']
        rw [abs_smul_real, abs_of_pos (inv_pos.mpr hrpos)]
        have hstep := smul_le_smul_of_nonneg_left hy_abs (inv_nonneg.mpr hrpos.le)
        rwa [inv_smul_smul₀ hrpos.ne'] at hstep
      exact ⟨neg_le.mp (le_sup_right.trans hle), le_sup_left.trans hle⟩
    have hy_eq : y = |r| • y' := (smul_inv_smul₀ hrpos.ne' y).symm
    calc ‖T y‖ = |r| * ‖T y'‖ := by
          conv_lhs => rw [hy_eq]
          rw [map_smul, norm_smul, Real.norm_eq_abs, abs_of_pos hrpos]
      _ ≤ |r| * dfVal T x := mul_le_mul_of_nonneg_left
          (le_csSup (dfVal_bddAbove T x) ⟨y', hy'_mem, rfl⟩) hrpos.le

private noncomputable def dfSeminorm (T : E →L[ℝ] Y) : Seminorm ℝ E :=
  Seminorm.ofSMulLE (dfVal T) (dfVal_zero T) (dfVal_add_le T) (dfVal_smul_le T)

private def DFPreLattice (_T : E →L[ℝ] Y) : Type u := E

private def toDFPre (T : E →L[ℝ] Y) : E ≃ DFPreLattice T := Equiv.refl E

private def ofDFPre {T : E →L[ℝ] Y} : DFPreLattice T ≃ E := Equiv.refl E

private noncomputable instance instSeminormedAddCommGroupDFPre (T : E →L[ℝ] Y) :
    SeminormedAddCommGroup (DFPreLattice T) :=
  @AddGroupSeminorm.toSeminormedAddCommGroup E _ (dfSeminorm T).toAddGroupSeminorm

private instance instModuleDFPre (T : E →L[ℝ] Y) : Module ℝ (DFPreLattice T) :=
  inferInstanceAs (Module ℝ E)

private instance instNormedSpaceDFPre (T : E →L[ℝ] Y) : NormedSpace ℝ (DFPreLattice T) where
  __ : Module ℝ (DFPreLattice T) := inferInstance
  norm_smul_le r x := dfVal_smul_le T r (ofDFPre x)

private def dfSupPre (T : E →L[ℝ] Y) (a b : DFPreLattice T) : DFPreLattice T :=
  toDFPre T (ofDFPre a ⊔ ofDFPre b)

private def dfInfPre (T : E →L[ℝ] Y) (a b : DFPreLattice T) : DFPreLattice T :=
  toDFPre T (ofDFPre a ⊓ ofDFPre b)

private lemma uniformContinuous₂_dfSupPre (T : E →L[ℝ] Y) :
    UniformContinuous₂ (dfSupPre T) := by
  refine (LipschitzWith.of_dist_le_mul (K := 2) fun p q ↦ ?_).uniformContinuous
  simp only [NNReal.coe_ofNat, uncurry, dist_eq_norm, Prod.norm_def]
  let d₁ : E := ofDFPre p.1 - ofDFPre q.1
  let d₂ : E := ofDFPre p.2 - ofDFPre q.2
  change dfVal T ((ofDFPre p.1 ⊔ ofDFPre p.2) - (ofDFPre q.1 ⊔ ofDFPre q.2)) ≤
    2 * max (dfVal T d₁) (dfVal T d₂)
  have h1 : dfVal T ((ofDFPre p.1 ⊔ ofDFPre p.2) - (ofDFPre q.1 ⊔ ofDFPre q.2)) ≤
      dfVal T (|d₁| + |d₂|) :=
    dfVal_solid T ((abs_sup_sub_sup_le _ _ _ _).trans (le_abs_self _))
  have h2 : dfVal T (|d₁| + |d₂|) ≤ dfVal T d₁ + dfVal T d₂ :=
    (dfVal_add_le T |d₁| |d₂|).trans (add_le_add
      (dfVal_solid T (abs_abs d₁).le) (dfVal_solid T (abs_abs d₂).le))
  linarith [le_max_left (dfVal T d₁) (dfVal T d₂), le_max_right (dfVal T d₁) (dfVal T d₂)]

private lemma uniformContinuous₂_dfInfPre (T : E →L[ℝ] Y) :
    UniformContinuous₂ (dfInfPre T) := by
  refine (LipschitzWith.of_dist_le_mul (K := 2) fun p q ↦ ?_).uniformContinuous
  simp only [NNReal.coe_ofNat, uncurry, dist_eq_norm, Prod.norm_def]
  let d₁ : E := ofDFPre p.1 - ofDFPre q.1
  let d₂ : E := ofDFPre p.2 - ofDFPre q.2
  change dfVal T ((ofDFPre p.1 ⊓ ofDFPre p.2) - (ofDFPre q.1 ⊓ ofDFPre q.2)) ≤
    2 * max (dfVal T d₁) (dfVal T d₂)
  have h1 : dfVal T ((ofDFPre p.1 ⊓ ofDFPre p.2) - (ofDFPre q.1 ⊓ ofDFPre q.2)) ≤
      dfVal T (|d₁| + |d₂|) :=
    dfVal_solid T ((abs_inf_sub_inf_le _ _ _ _).trans (le_abs_self _))
  have h2 : dfVal T (|d₁| + |d₂|) ≤ dfVal T d₁ + dfVal T d₂ :=
    (dfVal_add_le T |d₁| |d₂|).trans (add_le_add
      (dfVal_solid T (abs_abs d₁).le) (dfVal_solid T (abs_abs d₂).le))
  linarith [le_max_left (dfVal T d₁) (dfVal T d₂), le_max_right (dfVal T d₁) (dfVal T d₂)]

private abbrev DFLattice (T : E →L[ℝ] Y) : Type u := UniformSpace.Completion (DFPreLattice T)

private noncomputable instance instMaxDFLattice (T : E →L[ℝ] Y) : Max (DFLattice T) where
  max := UniformSpace.Completion.map₂ (dfSupPre T)

private noncomputable instance instMinDFLattice (T : E →L[ℝ] Y) : Min (DFLattice T) where
  min := UniformSpace.Completion.map₂ (dfInfPre T)

private lemma cont_sup_dfLattice (T : E →L[ℝ] Y) {α : Type*} [TopologicalSpace α]
    {f g : α → DFLattice T} (hf : Continuous f) (hg : Continuous g) :
    Continuous (fun a ↦ f a ⊔ g a) :=
  UniformSpace.Completion.continuous_map₂ hf hg

private lemma cont_inf_dfLattice (T : E →L[ℝ] Y) {α : Type*} [TopologicalSpace α]
    {f g : α → DFLattice T} (hf : Continuous f) (hg : Continuous g) :
    Continuous (fun a ↦ f a ⊓ g a) :=
  UniformSpace.Completion.continuous_map₂ hf hg

private lemma coe_sup_dfLattice (T : E →L[ℝ] Y) (x y : DFPreLattice T) :
    (x : DFLattice T) ⊔ (y : DFLattice T) = (dfSupPre T x y : DFLattice T) :=
  UniformSpace.Completion.map₂_coe_coe x y (dfSupPre T) (uniformContinuous₂_dfSupPre T)

private lemma coe_inf_dfLattice (T : E →L[ℝ] Y) (x y : DFPreLattice T) :
    (x : DFLattice T) ⊓ (y : DFLattice T) = (dfInfPre T x y : DFLattice T) :=
  UniformSpace.Completion.map₂_coe_coe x y (dfInfPre T) (uniformContinuous₂_dfInfPre T)

private noncomputable instance instLatticeDFLattice (T : E →L[ℝ] Y) : Lattice (DFLattice T) :=
  Lattice.mk'
    (fun a b ↦ UniformSpace.Completion.induction_on₂ a b
      (isClosed_eq (cont_sup_dfLattice T continuous_fst continuous_snd)
        (cont_sup_dfLattice T continuous_snd continuous_fst))
      fun x y ↦ by
        rw [coe_sup_dfLattice, coe_sup_dfLattice]
        exact congrArg (fun z : E ↦ (toDFPre T z : DFLattice T)) (sup_comm _ _))
    (fun a b c ↦ UniformSpace.Completion.induction_on₃ a b c
      (isClosed_eq
        (cont_sup_dfLattice T
          (cont_sup_dfLattice T continuous_fst (continuous_fst.comp continuous_snd))
          (continuous_snd.comp continuous_snd))
        (cont_sup_dfLattice T continuous_fst
          (cont_sup_dfLattice T (continuous_fst.comp continuous_snd)
            (continuous_snd.comp continuous_snd))))
      fun x y z ↦ by
        rw [coe_sup_dfLattice, coe_sup_dfLattice, coe_sup_dfLattice, coe_sup_dfLattice]
        exact congrArg (fun w : E ↦ (toDFPre T w : DFLattice T)) (sup_assoc _ _ _))
    (fun a b ↦ UniformSpace.Completion.induction_on₂ a b
      (isClosed_eq (cont_inf_dfLattice T continuous_fst continuous_snd)
        (cont_inf_dfLattice T continuous_snd continuous_fst))
      fun x y ↦ by
        rw [coe_inf_dfLattice, coe_inf_dfLattice]
        exact congrArg (fun z : E ↦ (toDFPre T z : DFLattice T)) (inf_comm _ _))
    (fun a b c ↦ UniformSpace.Completion.induction_on₃ a b c
      (isClosed_eq
        (cont_inf_dfLattice T
          (cont_inf_dfLattice T continuous_fst (continuous_fst.comp continuous_snd))
          (continuous_snd.comp continuous_snd))
        (cont_inf_dfLattice T continuous_fst
          (cont_inf_dfLattice T (continuous_fst.comp continuous_snd)
            (continuous_snd.comp continuous_snd))))
      fun x y z ↦ by
        rw [coe_inf_dfLattice, coe_inf_dfLattice, coe_inf_dfLattice, coe_inf_dfLattice]
        exact congrArg (fun w : E ↦ (toDFPre T w : DFLattice T)) (inf_assoc _ _ _))
    (fun a b ↦ UniformSpace.Completion.induction_on₂ a b
      (isClosed_eq
        (cont_sup_dfLattice T continuous_fst
          (cont_inf_dfLattice T continuous_fst continuous_snd))
        continuous_fst)
      fun x y ↦ by
        rw [coe_inf_dfLattice, coe_sup_dfLattice]
        exact congrArg (fun z : E ↦ (toDFPre T z : DFLattice T)) sup_inf_self)
    (fun a b ↦ UniformSpace.Completion.induction_on₂ a b
      (isClosed_eq
        (cont_inf_dfLattice T continuous_fst
          (cont_sup_dfLattice T continuous_fst continuous_snd))
        continuous_fst)
      fun x y ↦ by
        rw [coe_sup_dfLattice, coe_inf_dfLattice]
        exact congrArg (fun z : E ↦ (toDFPre T z : DFLattice T)) inf_sup_self)

private instance instIsOrderedAddMonoidDFLattice (T : E →L[ℝ] Y) :
    IsOrderedAddMonoid (DFLattice T) where
  add_le_add_left a b hab c := by
    rw [← sup_eq_right] at hab ⊢
    have hadd : (a + c) ⊔ (b + c) = (a ⊔ b) + c :=
      UniformSpace.Completion.induction_on₃ a b c
        (isClosed_eq
          (cont_sup_dfLattice T
            (continuous_fst.add (continuous_snd.comp continuous_snd))
            ((continuous_fst.comp continuous_snd).add (continuous_snd.comp continuous_snd)))
          ((cont_sup_dfLattice T continuous_fst (continuous_fst.comp continuous_snd)).add
            (continuous_snd.comp continuous_snd)))
        fun x y z ↦ by
          rw [← UniformSpace.Completion.coe_add, ← UniformSpace.Completion.coe_add,
            coe_sup_dfLattice, coe_sup_dfLattice, ← UniformSpace.Completion.coe_add]
          have hEq : dfSupPre T (x + z) (y + z) = dfSupPre T x y + z := by
            change toDFPre T ((ofDFPre x + ofDFPre z) ⊔ (ofDFPre y + ofDFPre z)) =
              toDFPre T ((ofDFPre x ⊔ ofDFPre y) + ofDFPre z)
            exact congrArg (toDFPre T) (sup_add _ _ _).symm
          exact congrArg ((↑) : DFPreLattice T → DFLattice T) hEq
    rw [hadd, hab]

private instance instPosSMulMonoDFLattice (T : E →L[ℝ] Y) :
    PosSMulMono ℝ (DFLattice T) where
  smul_le_smul_of_nonneg_left r hr a b hab := by
    rw [← sup_eq_right] at hab ⊢
    have hsmul : (r • a) ⊔ (r • b) = r • (a ⊔ b) :=
      UniformSpace.Completion.induction_on₂ a b
        (isClosed_eq
          (cont_sup_dfLattice T ((continuous_const_smul r).comp continuous_fst)
            ((continuous_const_smul r).comp continuous_snd))
          ((continuous_const_smul r).comp (cont_sup_dfLattice T continuous_fst continuous_snd)))
        fun x y ↦ by
          rw [← UniformSpace.Completion.coe_smul, ← UniformSpace.Completion.coe_smul,
            coe_sup_dfLattice, coe_sup_dfLattice, ← UniformSpace.Completion.coe_smul]
          have hEq : dfSupPre T (r • x) (r • y) = r • dfSupPre T x y := by
            rcases eq_or_lt_of_le hr with rfl | hrpos
            · change toDFPre T (((0 : ℝ) • ofDFPre x) ⊔ ((0 : ℝ) • ofDFPre y)) =
                toDFPre T ((0 : ℝ) • (ofDFPre x ⊔ ofDFPre y))
              simp [zero_smul]
            · change toDFPre T ((r • ofDFPre x) ⊔ (r • ofDFPre y)) =
                toDFPre T (r • (ofDFPre x ⊔ ofDFPre y))
              exact congrArg (toDFPre T)
                (((OrderIso.smulRight (β := E) hrpos).map_sup _ _).symm)
          exact congrArg ((↑) : DFPreLattice T → DFLattice T) hEq
    rw [hsmul, hab]

private instance instHasSolidNormDFLattice (T : E →L[ℝ] Y) :
    HasSolidNorm (DFLattice T) where
  solid a b hab := by
    have hcont_abs : Continuous (fun z : DFLattice T ↦ |z|) :=
      cont_sup_dfLattice T continuous_id continuous_neg
    have hcoe_abs (x : DFPreLattice T) :
        |(x : DFLattice T)| = (toDFPre T |ofDFPre x| : DFLattice T) := by
      change (x : DFLattice T) ⊔ -(x : DFLattice T) = _
      rw [← UniformSpace.Completion.coe_neg, coe_sup_dfLattice]
      rfl
    have hnorm_abs (z : DFLattice T) : ‖|z|‖ = ‖z‖ :=
      UniformSpace.Completion.induction_on z
        (isClosed_eq (continuous_norm.comp hcont_abs) continuous_norm)
        fun x ↦ by
          rw [hcoe_abs, UniformSpace.Completion.norm_coe, UniformSpace.Completion.norm_coe]
          exact le_antisymm (dfVal_solid T (abs_abs _).le) (dfVal_solid T (abs_abs _).ge)
    have hinf_le (u w : DFLattice T) : ‖|u| ⊓ |w|‖ ≤ ‖w‖ :=
      UniformSpace.Completion.induction_on₂ u w
        (isClosed_le
          (continuous_norm.comp (cont_inf_dfLattice T (hcont_abs.comp continuous_fst)
            (hcont_abs.comp continuous_snd)))
          (continuous_norm.comp continuous_snd))
        fun x y ↦ by
          rw [hcoe_abs, hcoe_abs, coe_inf_dfLattice,
            UniformSpace.Completion.norm_coe, UniformSpace.Completion.norm_coe]
          exact dfVal_solid T ((abs_of_nonneg (le_inf (abs_nonneg _) (abs_nonneg _))).trans_le
            inf_le_right)
    rw [← hnorm_abs a, ← inf_eq_left.mpr hab]
    exact hinf_le a b

private noncomputable def dfQuotCLM (T : E →L[ℝ] Y) : E →L[ℝ] DFLattice T :=
  (UniformSpace.Completion.toComplL : DFPreLattice T →L[ℝ] DFLattice T).comp <|
    LinearMap.mkContinuous
      ({ toFun := toDFPre T
         map_add' := fun _ _ ↦ rfl
         map_smul' := fun _ _ ↦ rfl } : E →ₗ[ℝ] DFPreLattice T)
      ‖T‖ fun x ↦ by
        change dfVal T (ofDFPre (toDFPre T x)) ≤ ‖T‖ * ‖x‖
        exact dfVal_le_opNorm_mul T x

private lemma dfQuotCLM_apply (T : E →L[ℝ] Y) (x : E) :
    dfQuotCLM T x = (toDFPre T x : DFLattice T) := by
  change (UniformSpace.Completion.toComplL : DFPreLattice T →L[ℝ] DFLattice T) (toDFPre T x) = _
  rw [UniformSpace.Completion.coe_toComplL]

private lemma norm_dfQuotCLM (T : E →L[ℝ] Y) (x : E) : ‖dfQuotCLM T x‖ = dfVal T x := by
  rw [dfQuotCLM_apply, UniformSpace.Completion.norm_coe]
  rfl

private lemma dfQuotCLM_sup (T : E →L[ℝ] Y) (x y : E) :
    dfQuotCLM T (x ⊔ y) = dfQuotCLM T x ⊔ dfQuotCLM T y := by
  rw [dfQuotCLM_apply, dfQuotCLM_apply, dfQuotCLM_apply, coe_sup_dfLattice]
  rfl

private lemma dfQuotCLM_inf (T : E →L[ℝ] Y) (x y : E) :
    dfQuotCLM T (x ⊓ y) = dfQuotCLM T x ⊓ dfQuotCLM T y := by
  rw [dfQuotCLM_apply, dfQuotCLM_apply, dfQuotCLM_apply, coe_inf_dfLattice]
  rfl

private lemma denseRange_dfQuotCLM (T : E →L[ℝ] Y) : DenseRange (dfQuotCLM T) := by
  have hfun : (dfQuotCLM T : E → DFLattice T) = ((↑) : DFPreLattice T → DFLattice T) ∘ toDFPre T :=
    funext (dfQuotCLM_apply T)
  rw [DenseRange, hfun]
  exact (UniformSpace.Completion.denseRange_coe (α := DFPreLattice T)).comp
    (toDFPre T).surjective.denseRange
    (UniformSpace.Completion.continuous_coe (DFPreLattice T))

private noncomputable def dfPreToY (T : E →L[ℝ] Y) : DFPreLattice T →L[ℝ] Y :=
  LinearMap.mkContinuous
    ({ toFun := fun x : DFPreLattice T ↦ T (ofDFPre x)
       map_add' := fun x y ↦ T.map_add (ofDFPre x) (ofDFPre y)
       map_smul' := fun r x ↦ T.map_smul r (ofDFPre x) } : DFPreLattice T →ₗ[ℝ] Y)
    1 fun x ↦ by
      change ‖T (ofDFPre x)‖ ≤ 1 * dfVal T (ofDFPre x)
      rw [one_mul]
      exact norm_apply_le_dfVal T (ofDFPre x)

private noncomputable def dfFactorCLM [CompleteSpace Y] (T : E →L[ℝ] Y) :
    DFLattice T →L[ℝ] Y :=
  (dfPreToY T).fromCompletion

private lemma dfFactorCLM_comp_dfQuotCLM [CompleteSpace Y] (T : E →L[ℝ] Y) :
    (dfFactorCLM T).comp (dfQuotCLM T) = T := by
  ext x
  rw [ContinuousLinearMap.comp_apply, dfQuotCLM_apply, dfFactorCLM,
    ContinuousLinearMap.fromCompletion_apply_coe]
  rfl

private lemma norm_dfFactorCLM_le_one [CompleteSpace Y] (T : E →L[ℝ] Y) :
    ‖dfFactorCLM T‖ ≤ 1 := by
  refine opNorm_le_bound _ zero_le_one fun g ↦ ?_
  induction g using UniformSpace.Completion.induction_on with
  | hp => exact isClosed_le (by fun_prop) (by fun_prop)
  | ih x =>
    rw [dfFactorCLM, ContinuousLinearMap.fromCompletion_apply_coe,
      UniformSpace.Completion.norm_coe, one_mul]
    change ‖T (ofDFPre x)‖ ≤ dfVal T (ofDFPre x)
    exact norm_apply_le_dfVal T (ofDFPre x)

omit [PosSMulMono ℝ E] in
private lemma tendsto_dfVal_zero_of_disjoint_Icc {T : E →L[ℝ] Y}
    (hdisj_T : ∀ ⦃u : E⦄, 0 ≤ u → ∀ ⦃d : ℕ → E⦄, (∀ n, d n ∈ Set.Icc (-u) u) →
      IsDisjointSeq d → Tendsto (fun n ↦ T (d n)) atTop (𝓝 0))
    {v : E} (hv : 0 ≤ v) {d : ℕ → E} (hd_Icc : ∀ n, d n ∈ Set.Icc (-v) v)
    (hd_disj : IsDisjointSeq d) : Tendsto (fun n ↦ dfVal T (d n)) atTop (𝓝 0) := by
  by_contra hnot
  obtain ⟨U, hU, hfreq⟩ := not_tendsto_iff_exists_frequently_notMem.mp hnot
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hU
  have hfreq_ε : ∃ᶠ n in atTop, ε ≤ dfVal T (d n) :=
    hfreq.mono fun n hn ↦ not_lt.mp fun hlt ↦ hn <| hball <| by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero,
        abs_of_nonneg ((norm_nonneg _).trans (norm_apply_le_dfVal T (d n)))]
      exact hlt
  obtain ⟨φ, hφ_mono, hφ_ge⟩ := extraction_of_frequently_atTop hfreq_ε
  have hex (k : ℕ) : ∃ y ∈ Set.Icc (-|d (φ k)|) |d (φ k)|, ε / 2 < ‖T y‖ := by
    have hlt : ε / 2 < dfVal T (d (φ k)) := (half_lt_self hε).trans_le (hφ_ge k)
    obtain ⟨_, ⟨y, hy, rfl⟩, hy_gt⟩ :=
      exists_lt_of_lt_csSup ((dfVal_nonempty (d (φ k))).image _) hlt
    exact ⟨y, hy, hy_gt⟩
  choose y hy_mem hy_gt using hex
  have hy_v (k : ℕ) : y k ∈ Set.Icc (-v) v := by
    have hd_abs : |d (φ k)| ≤ v := sup_le (hd_Icc (φ k)).2 (neg_le.mp (hd_Icc (φ k)).1)
    exact ⟨(neg_le_neg hd_abs).trans (hy_mem k).1, (hy_mem k).2.trans hd_abs⟩
  have hy_disj : IsDisjointSeq y :=
    (hd_disj.subseq hφ_mono.injective).mono_abs fun k ↦
      sup_le (hy_mem k).2 (neg_le.mp (hy_mem k).1)
  have hlim := tendsto_zero_iff_norm_tendsto_zero.mp (hdisj_T hv hy_v hy_disj)
  exact not_le_of_gt (half_pos hε) (ge_of_tendsto' hlim fun k ↦ (hy_gt k).le)

private lemma no_tuple_inf_zero_dfVal [CompleteSpace E] {T : E →L[ℝ] Y}
    (hdisj_T : ∀ ⦃u : E⦄, 0 ≤ u → ∀ ⦃d : ℕ → E⦄, (∀ n, d n ∈ Set.Icc (-u) u) →
      IsDisjointSeq d → Tendsto (fun n ↦ T (d n)) atTop (𝓝 0))
    {v : E} (hv : 0 ≤ v) :
    ∀ (k : ℕ) (hk : 1 ≤ k) (z : ℕ → E) {δ : ℝ}, 0 < δ → (∀ q, z q ∈ Set.Icc 0 v) →
      (∀ q, δ ≤ dfVal T (z q)) →
      ¬ (∀ φ : ℕ → ℕ, StrictMonoOn φ (Set.Iio k) →
        (Finset.range k).inf' (Finset.nonempty_range_iff.mpr (Nat.ne_of_gt hk)) (z ∘ φ) = 0) := by
  intro k hk
  induction k, hk using Nat.le_induction with
  | base =>
    intro z δ hδ _ hz_ge hinf
    have h0 : z 0 = 0 := by
      simpa using hinf (fun _ ↦ 0) (fun _ ha _ hb hab ↦ by
        have : False := by simp at ha hb; omega
        exact this.elim)
    linarith [hz_ge 0, h0 ▸ dfVal_zero T]
  | succ k hk1 ih =>
    intro z δ hδ hz_Icc hz_ge hinf
    by_cases hlim_all : ∀ n : ℕ, Tendsto (fun q ↦ dfVal T (z q ⊓ z n)) atTop (𝓝 0)
    · have hA_bdd : Bornology.IsBounded (range z) :=
        isBounded_iff_forall_norm_le.mpr ⟨‖v‖, by
          rintro _ ⟨q, rfl⟩
          exact HasSolidNorm.solid ((abs_of_nonneg (hz_Icc q).1).trans_le
            ((hz_Icc q).2.trans (le_abs_self v)))⟩
      have hdisj_A : ∀ d : ℕ → E, (∀ n, d n ∈ solidHull (range z)) → IsDisjointSeq d →
          Tendsto (fun n ↦ dfVal T (d n)) atTop (𝓝 0) := fun d hd hdisj ↦ by
        refine tendsto_dfVal_zero_of_disjoint_Icc hdisj_T hv (fun n ↦ ?_) hdisj
        obtain ⟨_, ⟨q, rfl⟩, hle⟩ := hd n
        have hdv : |d n| ≤ v :=
          hle.trans ((abs_of_nonneg (hz_Icc q).1).trans_le (hz_Icc q).2)
        exact ⟨neg_le.mp (le_sup_right.trans hdv), le_sup_left.trans hdv⟩
      obtain ⟨r, x, hx_mem, happrox⟩ := exists_le_solidSeminorm_sub_posPart hA_bdd
        (dfVal_add_le T) (fun _ _ h ↦ dfVal_solid T h)
        ⟨‖T‖, norm_nonneg T, dfVal_le_opNorm_mul T⟩ hdisj_A (by positivity : 0 < δ / 3)
      choose idx hidx using hx_mem
      let U : E := (4 : ℝ) ^ r • ∑ j : Fin r, z (idx j)
      have hfin_lim : ∀ s : Finset (Fin r),
          Tendsto (fun q ↦ ∑ j ∈ s, dfVal T (z q ⊓ z (idx j))) atTop (𝓝 0) := by
        intro s
        induction s using Finset.induction_on with
        | empty => simp
        | insert a t hat iht =>
          simpa only [Finset.sum_insert hat, add_zero] using (hlim_all (idx a)).add iht
      have hinf_lim : Tendsto (fun q ↦ dfVal T (z q ⊓ U)) atTop (𝓝 0) := by
        have hsum_lim : Tendsto (fun q ↦ (4 : ℝ) ^ r *
            ∑ j : Fin r, dfVal T (z q ⊓ z (idx j))) atTop (𝓝 0) := by
          simpa using (hfin_lim Finset.univ).const_mul ((4 : ℝ) ^ r)
        refine squeeze_zero (fun q ↦ (norm_nonneg _).trans (norm_apply_le_dfVal T _))
          (fun q ↦ ?_) hsum_lim
        let C : ℝ := (4 : ℝ) ^ r
        have hC1 : 1 ≤ C := one_le_pow₀ (by norm_num)
        have hC_pos : 0 < C := by positivity
        have hle1 : z q ⊓ U ≤ C • ∑ j : Fin r, (z q ⊓ z (idx j)) := calc
          z q ⊓ U ≤ (C • z q) ⊓ (C • ∑ j : Fin r, z (idx j)) :=
            inf_le_inf (by simpa using smul_le_smul_of_nonneg_right hC1 (hz_Icc q).1) le_rfl
          _ = C • (z q ⊓ ∑ j : Fin r, z (idx j)) :=
            ((OrderIso.smulRight (β := E) hC_pos).map_inf _ _).symm
          _ ≤ C • ∑ j : Fin r, (z q ⊓ z (idx j)) := smul_le_smul_of_nonneg_left
            (inf_finset_sum_le_sum_inf_of_nonneg Finset.univ (hz_Icc q).1
              fun j _ ↦ (hz_Icc (idx j)).1) hC_pos.le
        have hU0 : 0 ≤ U :=
          smul_nonneg hC_pos.le (Finset.sum_nonneg fun j _ ↦ (hz_Icc (idx j)).1)
        have hsolid := dfVal_solid T (x := z q ⊓ U)
          (z := C • ∑ j : Fin r, (z q ⊓ z (idx j))) <| by
            rw [abs_of_nonneg (le_inf (hz_Icc q).1 hU0),
              abs_of_nonneg (smul_nonneg hC_pos.le
                (Finset.sum_nonneg fun j _ ↦ le_inf (hz_Icc q).1 (hz_Icc (idx j)).1))]
            exact hle1
        refine hsolid.trans ((dfVal_smul_le T C _).trans ?_)
        rw [Real.norm_eq_abs, abs_of_pos hC_pos]
        refine mul_le_mul_of_nonneg_left ?_ hC_pos.le
        have hind : ∀ s : Finset (Fin r),
            dfVal T (∑ j ∈ s, (z q ⊓ z (idx j))) ≤ ∑ j ∈ s, dfVal T (z q ⊓ z (idx j)) := by
          intro s
          induction s using Finset.induction_on with
          | empty => simp [dfVal_zero]
          | insert a t hat iht =>
            rw [Finset.sum_insert hat, Finset.sum_insert hat]
            exact (dfVal_add_le T _ _).trans (by linarith)
        exact hind Finset.univ
      obtain ⟨q, hq⟩ := (((Metric.tendsto_nhds.mp hinf_lim) (δ / 3) (by positivity)).mono
        fun q hq ↦ by
          rw [Real.dist_eq, sub_zero,
            abs_of_nonneg ((norm_nonneg _).trans (norm_apply_le_dfVal T _))] at hq
          exact hq).exists
      have hap : dfVal T ((|z q| - U)⁺) ≤ δ / 3 := by
        have hU_eq : U = (4 : ℝ) ^ r • ∑ j : Fin r, |x j| := by
          dsimp [U]; congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [← hidx j, abs_of_nonneg (hz_Icc (idx j)).1]
        rw [hU_eq]
        exact happrox (z q) ⟨q, rfl⟩
      have hzq_split : z q = (|z q| - U)⁺ + (z q ⊓ U) := by
        rw [abs_of_nonneg (hz_Icc q).1, ← sub_posPart_sub_eq_inf (z q) U, add_sub_cancel]
      have htot : dfVal T (z q) ≤ dfVal T ((|z q| - U)⁺) + dfVal T (z q ⊓ U) := by
        conv_lhs => rw [hzq_split]
        exact dfVal_add_le T _ _
      linarith [hz_ge q]
    · push Not at hlim_all
      obtain ⟨n, hn_not⟩ := hlim_all
      obtain ⟨V, hV, hfreq⟩ := not_tendsto_iff_exists_frequently_notMem.mp hn_not
      obtain ⟨η, hη, hball⟩ := Metric.mem_nhds_iff.mp hV
      have hfreq_η : ∃ᶠ q in atTop, η ≤ dfVal T (z q ⊓ z n) ∧ n < q :=
        (hfreq.and_eventually (eventually_gt_atTop n)).mono fun q ⟨hq, hnq⟩ ↦
          ⟨not_lt.mp fun hlt ↦ hq <| hball <| by
            rw [Metric.mem_ball, Real.dist_eq, sub_zero,
              abs_of_nonneg ((norm_nonneg _).trans (norm_apply_le_dfVal T _))]
            exact hlt, hnq⟩
      obtain ⟨ψ, hψ_mono, hψ_est⟩ := extraction_of_frequently_atTop hfreq_η
      let z' : ℕ → E := fun j ↦ z (ψ j) ⊓ z n
      refine ih z' hη (fun j ↦ ⟨le_inf (hz_Icc _).1 (hz_Icc n).1,
        inf_le_left.trans (hz_Icc _).2⟩) (fun j ↦ (hψ_est j).1) fun φ hφ ↦ ?_
      let Φ : ℕ → ℕ := fun j ↦ if j = 0 then n else ψ (φ (j - 1))
      have hΦ : StrictMonoOn Φ (Set.Iio (k + 1)) := fun a ha b hb hab ↦ by
        have hb' : b < k + 1 := hb
        rcases eq_or_ne a 0 with rfl | ha0
        · have hb0 : b ≠ 0 := by omega
          simp only [Φ, ↓reduceIte, hb0]
          exact (hψ_est (φ (b - 1))).2
        · have hb0 : b ≠ 0 := by omega
          simp only [Φ, ha0, hb0, ↓reduceIte]
          exact hψ_mono (hφ (show a - 1 < k by omega) (show b - 1 < k by omega) (by omega))
      have heq : (Finset.range k).inf' (Finset.nonempty_range_iff.mpr (Nat.ne_of_gt hk1))
          (z' ∘ φ) =
          (Finset.range (k + 1)).inf' (Finset.nonempty_range_iff.mpr (Nat.succ_ne_zero k))
            (z ∘ Φ) := by
        refine le_antisymm (Finset.le_inf' _ _ fun j hj ↦ ?_) (Finset.le_inf' _ _ fun r hr ↦ ?_)
        · have hj_lt : j < k + 1 := Finset.mem_range.mp hj
          rcases eq_or_ne j 0 with rfl | hj0
          · exact (Finset.inf'_le (s := Finset.range k) (f := z' ∘ φ)
              (Finset.mem_range.mpr (by omega : 0 < k))).trans inf_le_right
          · have hle := (Finset.inf'_le (s := Finset.range k) (f := z' ∘ φ)
              (Finset.mem_range.mpr (by omega : j - 1 < k))).trans inf_le_left
            have hΦj : (z ∘ Φ) j = z (ψ (φ (j - 1))) := by simp [Φ, hj0]
            exact hΦj ▸ hle
        · have hr_lt : r < k := Finset.mem_range.mp hr
          have hle1 : (Finset.range (k + 1)).inf'
              (Finset.nonempty_range_iff.mpr (Nat.succ_ne_zero k)) (z ∘ Φ) ≤ z (ψ (φ r)) :=
            (Finset.inf'_le (s := Finset.range (k + 1)) (f := z ∘ Φ)
              (Finset.mem_range.mpr (by omega : r + 1 < k + 1))).trans_eq (by simp [Φ])
          have hle0 : (Finset.range (k + 1)).inf'
              (Finset.nonempty_range_iff.mpr (Nat.succ_ne_zero k)) (z ∘ Φ) ≤ z n :=
            (Finset.inf'_le (s := Finset.range (k + 1)) (f := z ∘ Φ)
              (Finset.mem_range.mpr (by omega : 0 < k + 1))).trans_eq (by simp [Φ])
          exact le_inf hle1 hle0
      exact heq.trans (hinf Φ hΦ)

private lemma cauchySeq_dfQuotCLM_of_antitone [CompleteSpace E] {T : E →L[ℝ] Y}
    (hdisj_T : ∀ ⦃u : E⦄, 0 ≤ u → ∀ ⦃d : ℕ → E⦄, (∀ n, d n ∈ Set.Icc (-u) u) →
      IsDisjointSeq d → Tendsto (fun n ↦ T (d n)) atTop (𝓝 0))
    {v : E} (hv : 0 ≤ v) {y : ℕ → E} (hy_anti : Antitone y) (hy0 : ∀ n, 0 ≤ y n)
    (hyv : y 0 ≤ v) : CauchySeq (fun n ↦ dfQuotCLM T (y n)) := by
  by_contra hnc
  rw [Metric.cauchySeq_iff] at hnc; push Not at hnc
  obtain ⟨ε, hε, hjump⟩ := hnc
  have hstep (n : ℕ) : ∃ m ≥ n, ε / 2 ≤ dfVal T (y n - y m) := by
    obtain ⟨p, hpn, q, hqn, hpq⟩ := hjump n
    rw [dist_eq_norm, ← map_sub, norm_dfQuotCLM] at hpq
    have htri : ε ≤ dfVal T (y n - y p) + dfVal T (y n - y q) := by
      have hsub : y p - y q = (y n - y q) + (-(y n - y p)) := by abel
      calc ε ≤ dfVal T (y p - y q) := hpq
        _ ≤ dfVal T (y n - y q) + dfVal T (-(y n - y p)) := hsub ▸ dfVal_add_le T _ _
        _ = dfVal T (y n - y p) + dfVal T (y n - y q) := by
          rw [add_comm]; congr 1
          exact le_antisymm (dfVal_solid T (abs_neg _).le) (dfVal_solid T (abs_neg _).ge)
    by_cases hp : ε / 2 ≤ dfVal T (y n - y p)
    · exact ⟨p, hpn, hp⟩
    · exact ⟨q, hqn, by linarith⟩
  choose nxt hnxt_ge hnxt_est using hstep
  let ψ : ℕ → ℕ := Nat.rec 0 fun _ m ↦ nxt m
  have hψ_mono : Monotone ψ := monotone_nat_of_le_succ fun k ↦ hnxt_ge (ψ k)
  let w : ℕ → E := fun k ↦ y (ψ k)
  have hw_anti : Antitone w := hy_anti.comp_monotone hψ_mono
  have hw_jump (k : ℕ) : ε / 2 ≤ dfVal T (w k - w (k + 1)) := hnxt_est (ψ k)
  have hw0 (k : ℕ) : 0 ≤ w k := hy0 (ψ k)
  have hwv (k : ℕ) : w k ≤ v := (hy_anti (Nat.zero_le _)).trans hyv
  obtain ⟨M, hM⟩ := exists_nat_gt (4 * dfVal T v / ε)
  let m : ℕ := max (M + 1) 2
  have hm2 : 2 ≤ m := le_max_right _ _
  let z : ℕ → E := fun k ↦ (w k - w (k + 1) - (1 / (m : ℝ)) • w 0)⁺
  have hz_Icc (k : ℕ) : z k ∈ Set.Icc 0 v := ⟨posPart_nonneg _,
    sup_le ((sub_le_self _ (smul_nonneg (by positivity) (hw0 0))).trans
      ((sub_le_self _ (hw0 (k + 1))).trans (hwv k))) hv⟩
  have hz_ge (k : ℕ) : ε / 4 ≤ dfVal T (z k) := by
    have hm_pos : (0 : ℝ) < m := by positivity
    have hsmall : dfVal T ((1 / (m : ℝ)) • w 0) ≤ ε / 4 := by
      refine (dfVal_smul_le T _ _).trans ?_
      rw [Real.norm_eq_abs, abs_of_pos (one_div_pos.mpr hm_pos), one_div, inv_mul_le_iff₀ hm_pos]
      have hw0_le : dfVal T (w 0) ≤ dfVal T v :=
        dfVal_solid T ((abs_of_nonneg (hw0 0)).trans_le ((hwv 0).trans (le_abs_self v)))
      have h1 : 4 * dfVal T v < (M : ℝ) * ε := (div_lt_iff₀ hε).mp hM
      have h2 : (M : ℝ) + 1 ≤ m := by exact_mod_cast le_max_left (M + 1) 2
      nlinarith
    have hle : w k - w (k + 1) ≤ z k + (1 / (m : ℝ)) • w 0 :=
      sub_le_iff_le_add.mp (le_posPart _)
    have hsolid : dfVal T (w k - w (k + 1)) ≤ dfVal T (z k) + dfVal T ((1 / (m : ℝ)) • w 0) := by
      refine (dfVal_solid T ?_).trans (dfVal_add_le T _ _)
      rw [abs_of_nonneg (sub_nonneg.mpr (hw_anti (Nat.le_succ k))),
        abs_of_nonneg (add_nonneg (posPart_nonneg _) (smul_nonneg (by positivity) (hw0 0)))]
      exact hle
    linarith [hw_jump k]
  refine no_tuple_inf_zero_dfVal hdisj_T hv m (by omega) z (by positivity) hz_Icc hz_ge
    fun φ hφ ↦ ?_
  let a : ℕ → E := fun i ↦ w (φ i) - w (φ i + 1) - (1 / (m : ℝ)) • w 0
  let g := (Finset.range m).inf' (Finset.nonempty_range_iff.mpr (by omega)) (z ∘ φ)
  have hg_le_zi {i : ℕ} (hi : i ∈ Finset.range m) : g ≤ z (φ i) :=
    Finset.inf'_le (s := Finset.range m) (f := z ∘ φ) hi
  have hg0 : 0 ≤ g := Finset.le_inf' _ _ fun r _ ↦ (hz_Icc _).1
  have hdisj_neg {i : ℕ} (hi : i ∈ Finset.range m) : g ⊓ (a i)⁻ = 0 :=
    le_antisymm ((inf_le_inf_right _ (hg_le_zi hi)).trans_eq
      (BanachLattice.posPart_inf_negPart_eq_zero (a i))) (le_inf hg0 (negPart_nonneg _))
  have htel : ∑ i ∈ Finset.range m, (w (φ i) - w (φ i + 1)) ≤ w 0 := by
    have hsub : ∀ k ≤ m, ∑ i ∈ Finset.range k, (w (φ i) - w (φ i + 1)) ≤
        w 0 - w (if k = 0 then 0 else φ (k - 1) + 1) := by
      intro k hkm
      induction k with
      | zero => simp
      | succ k ih =>
        rw [Finset.sum_range_succ]
        have ih' := ih (Nat.le_of_succ_le hkm)
        rcases eq_or_ne k 0 with rfl | hk0
        · simp only [Finset.range_zero, Finset.sum_empty, zero_add, ↓reduceIte,
            Nat.one_ne_zero, Nat.sub_self]
          exact sub_le_sub_right (hw_anti (Nat.zero_le _)) _
        · simp only [hk0, ↓reduceIte, Nat.succ_ne_zero, Nat.add_sub_cancel] at ih' ⊢
          have hstep_le : w (φ k) ≤ w (φ (k - 1) + 1) :=
            hw_anti (Nat.succ_le_of_lt
              (hφ (show k - 1 < m by omega) (show k < m by omega) (by omega)))
          calc (∑ i ∈ Finset.range k, _) + (w (φ k) - w (φ k + 1))
              ≤ (w 0 - w (φ (k - 1) + 1)) + (w (φ (k - 1) + 1) - w (φ k + 1)) :=
                add_le_add ih' (sub_le_sub_right hstep_le _)
            _ = w 0 - w (φ k + 1) := sub_add_sub_cancel _ _ _
    exact (hsub m le_rfl).trans (sub_le_self _ (hw0 _))
  have hsum_ai : ∑ i ∈ Finset.range m, a i ≤ 0 := by
    dsimp [a]
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range,
      ← Nat.cast_smul_eq_nsmul ℝ, smul_smul,
      mul_one_div_cancel (by positivity : (m : ℝ) ≠ 0), one_smul]
    exact sub_nonpos.mpr htel
  have hg_le_neg : g ≤ ∑ i ∈ Finset.range m, (a i)⁻ := by
    have hg_le_mg : g ≤ m • g := by simpa using nsmul_le_nsmul_left hg0 (by omega : 1 ≤ m)
    have hgm : m • g ≤ ∑ i ∈ Finset.range m, (a i)⁺ := by
      have h1 := Finset.sum_le_sum (s := Finset.range m)
        fun i hi ↦ (hg_le_zi hi : g ≤ (a i)⁺)
      simpa [Finset.sum_const, Finset.card_range] using h1
    have hp_le_n : ∑ i ∈ Finset.range m, (a i)⁺ ≤ ∑ i ∈ Finset.range m, (a i)⁻ := by
      have heq : (∑ i ∈ Finset.range m, (a i)⁺) - (∑ i ∈ Finset.range m, (a i)⁻) =
          ∑ i ∈ Finset.range m, a i := by
        rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun i _ ↦ posPart_sub_negPart (a i)
      exact sub_nonpos.mp (heq.trans_le hsum_ai)
    exact hg_le_mg.trans (hgm.trans hp_le_n)
  exact le_antisymm ((le_inf le_rfl hg_le_neg).trans_eq
    (inf_finset_sum_eq_zero_of_disj (Finset.range m) hg0 (fun _ _ ↦ negPart_nonneg _)
      (fun i hi ↦ hdisj_neg hi))) hg0

private lemma hasOrderContinuousNorm_dfLattice [CompleteSpace E] {T : E →L[ℝ] Y}
    (hdisj_T : ∀ ⦃u : E⦄, 0 ≤ u → ∀ ⦃d : ℕ → E⦄, (∀ n, d n ∈ Set.Icc (-u) u) →
      IsDisjointSeq d → Tendsto (fun n ↦ T (d n)) atTop (𝓝 0)) :
    HasOrderContinuousNorm (DFLattice T) := by
  let G := DFLattice T
  let Q := dfQuotCLM T
  suffices hmem : ∀ ⦃v : E⦄, 0 ≤ v → Q v ∈ orderContinuousPart G by
    rw [← orderContinuousPart_eq_top_iff, Submodule.eq_top_iff']
    have hrange : range Q ⊆ (orderContinuousPart G : Set G) := by
      rintro _ ⟨x, rfl⟩
      have hsplit : Q x = Q x⁺ - Q x⁻ := by rw [← map_sub, posPart_sub_negPart]
      rw [hsplit]
      exact (orderContinuousPart G).sub_mem (hmem (posPart_nonneg x)) (hmem (negPart_nonneg x))
    intro g
    exact closure_minimal hrange isClosed_orderContinuousPart (denseRange_dfQuotCLM T g)
  intro v hv
  rw [mem_orderContinuousPart_iff]
  intro z hz_anti hz0 hzv
  suffices hc : CauchySeq z from CompleteSpace.complete hc
  by_contra hnc
  rw [Metric.cauchySeq_iff] at hnc; push Not at hnc
  obtain ⟨ε, hε, hjump⟩ := hnc
  have hstep (n : ℕ) : ∃ m ≥ n, ε / 2 ≤ ‖z n - z m‖ := by
    obtain ⟨p, hpn, q, hqn, hpq⟩ := hjump n
    rw [dist_eq_norm] at hpq
    have htri : ε ≤ ‖z n - z p‖ + ‖z n - z q‖ := calc
      ε ≤ ‖z p - z q‖ := hpq
      _ = ‖(z n - z q) - (z n - z p)‖ := by abel_nf
      _ ≤ ‖z n - z q‖ + ‖z n - z p‖ := norm_sub_le _ _
      _ = ‖z n - z p‖ + ‖z n - z q‖ := add_comm _ _
    by_cases hp : ε / 2 ≤ ‖z n - z p‖
    · exact ⟨p, hpn, hp⟩
    · exact ⟨q, hqn, by linarith⟩
  choose nxt hnxt_ge hnxt_norm using hstep
  let ψ : ℕ → ℕ := Nat.rec 0 fun _ m ↦ nxt m
  have hψ_mono : Monotone ψ := monotone_nat_of_le_succ fun k ↦ hnxt_ge (ψ k)
  let z' : ℕ → G := fun k ↦ z (ψ k)
  have hz'_anti : Antitone z' := hz_anti.comp_monotone hψ_mono
  have hz'_jump (k : ℕ) : ε / 2 ≤ ‖z' k - z' (k + 1)‖ := hnxt_norm (ψ k)
  have hQv0 : 0 ≤ Q v := by
    have : Q v = Q (v ⊔ 0) := by rw [sup_eq_left.mpr hv]
    rw [this, dfQuotCLM_sup, map_zero]; exact le_sup_right
  have hz'_Icc (k : ℕ) : z' k ∈ Set.Icc 0 (Q v) :=
    ⟨hz0 (ψ k), (hz_anti (Nat.zero_le _)).trans (hzv.trans_eq (abs_of_nonneg hQv0))⟩
  have hex_b (k : ℕ) : ∃ b ∈ Set.Icc 0 v, ‖Q b - z' k‖ < ε / (16 * (2 : ℝ) ^ k) := by
    obtain ⟨_, ⟨a, rfl⟩, ha⟩ := Metric.mem_closure_iff.mp (denseRange_dfQuotCLM T (z' k))
      (ε / (16 * (2 : ℝ) ^ k)) (by positivity)
    let b : E := (a ⊓ v) ⊔ 0
    have hb_Icc : b ∈ Set.Icc 0 v := ⟨le_sup_right, sup_le inf_le_right hv⟩
    have hQb : Q b = (Q a ⊓ Q v) ⊔ 0 := by
      dsimp [b]; rw [dfQuotCLM_sup, dfQuotCLM_inf, map_zero]
    have hz'k : z' k = (z' k ⊓ Q v) ⊔ 0 := by
      have h1 : z' k ⊓ Q v = z' k := inf_eq_left.mpr (hz'_Icc k).2
      rw [h1, sup_eq_left.mpr (hz'_Icc k).1]
    have hclamp : |Q b - z' k| ≤ |Q a - z' k| := by
      rw [hQb]; conv_lhs => rw [hz'k]
      calc |((Q a ⊓ Q v) ⊔ 0) - ((z' k ⊓ Q v) ⊔ 0)|
          ≤ |(Q a ⊓ Q v) - (z' k ⊓ Q v)| + |(0 : G) - 0| := abs_sup_sub_sup_le _ _ _ _
        _ ≤ (|Q a - z' k| + |Q v - Q v|) + 0 :=
          add_le_add (abs_inf_sub_inf_le _ _ _ _) (by simp)
        _ = |Q a - z' k| := by simp
    refine ⟨b, hb_Icc, ?_⟩
    exact (HasSolidNorm.solid hclamp).trans_lt
      (by simpa [Q, dist_eq_norm, norm_sub_rev] using ha)
  choose b hb_Icc hb_est using hex_b
  have hne (k : ℕ) : (Finset.range (k + 1)).Nonempty :=
    Finset.nonempty_range_iff.mpr (Nat.succ_ne_zero k)
  let y : ℕ → E := fun k ↦ (Finset.range (k + 1)).inf' (hne k) b
  have hy_anti : Antitone y := antitone_nat_of_succ_le fun k ↦
    Finset.le_inf' (hne k) b fun j hj ↦
      Finset.inf'_le b (Finset.mem_range.mpr (Nat.lt_succ_of_lt (Finset.mem_range.mp hj)))
  have hy_Icc (k : ℕ) : y k ∈ Set.Icc 0 v :=
    ⟨Finset.le_inf' (hne k) b fun j _ ↦ (hb_Icc j).1,
      (Finset.inf'_le b (Finset.mem_range.mpr (Nat.zero_lt_succ k))).trans (hb_Icc 0).2⟩
  have hQy_est (k : ℕ) : ‖Q (y k) - z' k‖ ≤ ∑ j ∈ Finset.range (k + 1), ‖Q (b j) - z' j‖ := by
    induction k with
    | zero =>
      have hy0 : y 0 = b 0 := by simp [y]
      simp [hy0]
    | succ k ih =>
      have hy_succ : y (k + 1) = y k ⊓ b (k + 1) := by
        dsimp [y]
        refine le_antisymm (le_inf (Finset.le_inf' _ _ fun j hj ↦ Finset.inf'_le _
          (Finset.mem_range.mpr (Nat.lt_succ_of_lt (Finset.mem_range.mp hj))))
          (Finset.inf'_le _ (Finset.mem_range.mpr (Nat.lt_succ_self _))))
          (Finset.le_inf' _ _ fun j hj ↦ ?_)
        rcases Nat.lt_succ_iff_lt_or_eq.mp (Finset.mem_range.mp hj) with hlt | rfl
        · exact inf_le_left.trans (Finset.inf'_le _ (Finset.mem_range.mpr hlt))
        · exact inf_le_right
      have hz'_succ : z' (k + 1) = z' k ⊓ z' (k + 1) :=
        (inf_eq_right.mpr (hz'_anti (Nat.le_succ k))).symm
      rw [hy_succ, dfQuotCLM_inf, Finset.sum_range_succ]
      conv_lhs => rw [hz'_succ]
      have habs := abs_inf_sub_inf_le (Q (y k)) (Q (b (k + 1))) (z' k) (z' (k + 1))
      have hnorm : ‖(Q (y k) ⊓ Q (b (k + 1))) - (z' k ⊓ z' (k + 1))‖ ≤
          ‖Q (y k) - z' k‖ + ‖Q (b (k + 1)) - z' (k + 1)‖ :=
        ((HasSolidNorm.solid (habs.trans (le_abs_self _))).trans (norm_add_le _ _)).trans_eq
          (by rw [norm_abs_eq_norm, norm_abs_eq_norm])
      linarith
  have hQy_lt (k : ℕ) : ‖Q (y k) - z' k‖ < ε / 8 := by
    calc ‖Q (y k) - z' k‖ ≤ ∑ j ∈ Finset.range (k + 1), ‖Q (b j) - z' j‖ := hQy_est k
      _ < ∑ j ∈ Finset.range (k + 1), (ε / 16) * (1 / 2 : ℝ) ^ j :=
        Finset.sum_lt_sum_of_nonempty (hne k) fun j _ ↦ (hb_est j).trans_eq (by
          rw [one_div, inv_pow]; ring)
      _ = (ε / 16) * ∑ j ∈ Finset.range (k + 1), (1 / 2 : ℝ) ^ j := (Finset.mul_sum ..).symm
      _ ≤ (ε / 16) * 2 := mul_le_mul_of_nonneg_left
          ((sum_geometric_two_le (k + 1)).trans_eq (by norm_num)) (by positivity)
      _ = ε / 8 := by ring
  have hcauchy := cauchySeq_dfQuotCLM_of_antitone hdisj_T hv hy_anti
    (fun k ↦ (hy_Icc k).1) (hy_Icc 0).2
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hcauchy (ε / 4) (by positivity)
  have hsmall := hN N le_rfl (N + 1) (Nat.le_succ N)
  rw [dist_eq_norm] at hsmall
  have htri : ‖z' N - z' (N + 1)‖ ≤
      ‖Q (y N) - z' N‖ + ‖Q (y N) - Q (y (N + 1))‖ + ‖Q (y (N + 1)) - z' (N + 1)‖ := by
    have heq : z' N - z' (N + 1) =
        -(Q (y N) - z' N) + ((Q (y N) - Q (y (N + 1))) + (Q (y (N + 1)) - z' (N + 1))) := by abel
    rw [heq]
    exact (norm_add_le _ _).trans (by rw [norm_neg, add_assoc]; gcongr; exact norm_add_le _ _)
  linarith [hz'_jump N, hQy_lt N, hQy_lt (N + 1)]

end DoddsFremlinCompletion

section DoddsFremlinTheorems

universe u v

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [Lattice E]
  [IsOrderedAddMonoid E] [PosSMulMono ℝ E] [HasSolidNorm E] [CompleteSpace E]
  {Y : Type v} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]

private lemma factor_through_orderContinuousNorm_of_disjoint {T : E →L[ℝ] Y}
    (hdisj_T : ∀ ⦃u : E⦄, 0 ≤ u → ∀ ⦃d : ℕ → E⦄, (∀ n, d n ∈ Set.Icc (-u) u) →
      IsDisjointSeq d → Tendsto (fun n ↦ T (d n)) atTop (𝓝 0)) :
    ∃ (G : Type u) (_ : NormedAddCommGroup G) (_ : NormedSpace ℝ G) (_ : Lattice G)
      (_ : IsOrderedAddMonoid G) (_ : PosSMulMono ℝ G) (_ : HasSolidNorm G)
      (_ : CompleteSpace G) (_ : HasOrderContinuousNorm G)
      (Q : E →L[ℝ] G) (S : G →L[ℝ] Y),
      (∀ x y : E, Q (x ⊔ y) = Q x ⊔ Q y) ∧
      (∀ x y : E, Q (x ⊓ y) = Q x ⊓ Q y) ∧
      DenseRange Q ∧ ‖S‖ ≤ 1 ∧ T = S.comp Q :=
  ⟨DFLattice T, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, hasOrderContinuousNorm_dfLattice hdisj_T,
    dfQuotCLM T, dfFactorCLM T, dfQuotCLM_sup T, dfQuotCLM_inf T,
    denseRange_dfQuotCLM T, norm_dfFactorCLM_le_one T, (dfFactorCLM_comp_dfQuotCLM T).symm⟩

/-- **Dodds–Fremlin factorization theorem**: every order-weakly compact operator `T : E →L[ℝ] Y`
from a real Banach lattice `E` into a real Banach space `Y` factors as `T = S.comp Q` through a
real Banach lattice `G` with order-continuous norm via a continuous lattice homomorphism
`Q : E →L[ℝ] G` with dense range and a contractive operator `S : G →L[ℝ] Y` (`‖S‖ ≤ 1`). -/
theorem IsOrderWeaklyCompactOperator.exists_factorization_hasOrderContinuousNorm
    {T : E →L[ℝ] Y} (hT : T.IsOrderWeaklyCompactOperator) :
    ∃ (G : Type u) (_ : NormedAddCommGroup G) (_ : NormedSpace ℝ G) (_ : Lattice G)
      (_ : IsOrderedAddMonoid G) (_ : PosSMulMono ℝ G) (_ : HasSolidNorm G)
      (_ : CompleteSpace G) (_ : HasOrderContinuousNorm G)
      (Q : E →L[ℝ] G) (S : G →L[ℝ] Y),
      (∀ x y : E, Q (x ⊔ y) = Q x ⊔ Q y) ∧
      (∀ x y : E, Q (x ⊓ y) = Q x ⊓ Q y) ∧
      DenseRange Q ∧ ‖S‖ ≤ 1 ∧ T = S.comp Q :=
  factor_through_orderContinuousNorm_of_disjoint
    fun _ hu _ hd_Icc hd_disj ↦ hT.tendsto_disjoint_Icc_zero hu hd_Icc hd_disj

/-- **Dodds–Fremlin characterization (symmetric interval form)**: a bounded linear operator
`T : E →L[ℝ] Y` from a real Banach lattice `E` into a real Banach space `Y` is order-weakly
compact if and only if `T (d n) → 0` in norm for every `u ≥ 0` and every disjoint sequence `d` in
`Set.Icc (-u) u`. -/
theorem isOrderWeaklyCompactOperator_iff_disjoint_Icc_tendsto_zero {T : E →L[ℝ] Y} :
    T.IsOrderWeaklyCompactOperator ↔
      ∀ ⦃u : E⦄, 0 ≤ u → ∀ ⦃d : ℕ → E⦄, (∀ n, d n ∈ Set.Icc (-u) u) →
        IsDisjointSeq d → Tendsto (fun n ↦ T (d n)) atTop (𝓝 0) := by
  refine ⟨fun hT u hu d hd_Icc hd_disj ↦ hT.tendsto_disjoint_Icc_zero hu hd_Icc hd_disj,
    fun hdisj ↦ ?_⟩
  obtain ⟨G, _, _, _, _, _, _, _, _, Q, S, hQ_sup, _, _, _, hTSQ⟩ :=
    factor_through_orderContinuousNorm_of_disjoint hdisj
  rw [isOrderWeaklyCompactOperator_iff_symm]
  intro u _
  have hQ_mono : Monotone Q := fun a b hab ↦ by
    rw [← sup_eq_right] at hab ⊢
    rw [← hQ_sup, hab]
  have hKG : IsCompact (toWeakSpace ℝ G '' Set.Icc (-Q u) (Q u)) :=
    isCompact_toWeakSpace_Icc_of_hasOrderContinuousNorm (-Q u) (Q u)
  have hKY : IsCompact (WeakSpace.map S '' (toWeakSpace ℝ G '' Set.Icc (-Q u) (Q u))) :=
    hKG.image (WeakSpace.map S).continuous
  refine hKY.of_isClosed_subset isClosed_closure (closure_minimal ?_ hKY.isClosed)
  rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
  rw [hTSQ, comp_apply]
  exact ⟨toWeakSpace ℝ G (Q x),
    ⟨Q x, ⟨by simpa using hQ_mono hx.1, hQ_mono hx.2⟩, rfl⟩, rfl⟩

/-- **Dodds–Fremlin characterization (positive interval form)**: `T : E →L[ℝ] Y` is order-weakly
compact if and only if `T (d n) → 0` in norm for every `u ≥ 0` and every disjoint sequence `d` in
`Set.Icc 0 u`. -/
theorem isOrderWeaklyCompactOperator_iff_disjoint_nonneg_tendsto_zero {T : E →L[ℝ] Y} :
    T.IsOrderWeaklyCompactOperator ↔
      ∀ ⦃u : E⦄, 0 ≤ u → ∀ ⦃d : ℕ → E⦄, (∀ n, d n ∈ Set.Icc 0 u) →
        IsDisjointSeq d → Tendsto (fun n ↦ T (d n)) atTop (𝓝 0) := by
  rw [isOrderWeaklyCompactOperator_iff_disjoint_Icc_tendsto_zero]
  refine ⟨fun h u hu d hd hd_disj ↦ h hu (fun n ↦ ⟨(neg_nonpos.mpr hu).trans (hd n).1,
    (hd n).2⟩) hd_disj, fun h u hu d hd hd_disj ↦ ?_⟩
  have hp_Icc (n : ℕ) : (d n)⁺ ∈ Set.Icc 0 u := ⟨posPart_nonneg _, sup_le (hd n).2 hu⟩
  have hn_Icc (n : ℕ) : (d n)⁻ ∈ Set.Icc 0 u :=
    ⟨negPart_nonneg _, sup_le (neg_le.mp (hd n).1) hu⟩
  have hp_disj : IsDisjointSeq (fun n ↦ (d n)⁺) := hd_disj.mono_abs fun n ↦ by
    rw [abs_of_nonneg (posPart_nonneg _)]
    exact sup_le (le_abs_self _) (abs_nonneg _)
  have hn_disj : IsDisjointSeq (fun n ↦ (d n)⁻) := hd_disj.mono_abs fun n ↦ by
    rw [abs_of_nonneg (negPart_nonneg _)]
    exact sup_le (neg_le_abs _) (abs_nonneg _)
  have hsub := (h hu hp_Icc hp_disj).sub (h hu hn_Icc hn_disj)
  simpa only [sub_self, ← map_sub, posPart_sub_negPart] using hsub

/-- Three-way `List.TFAE` equivalence for `IsOrderWeaklyCompactOperator` on real Banach lattices. -/
theorem tfae_isOrderWeaklyCompactOperator (T : E →L[ℝ] Y) :
    List.TFAE [
      T.IsOrderWeaklyCompactOperator,
      ∀ ⦃u : E⦄, 0 ≤ u → ∀ ⦃d : ℕ → E⦄, (∀ n, d n ∈ Set.Icc (-u) u) →
        IsDisjointSeq d → Tendsto (fun n ↦ T (d n)) atTop (𝓝 0),
      ∀ ⦃u : E⦄, 0 ≤ u → ∀ ⦃d : ℕ → E⦄, (∀ n, d n ∈ Set.Icc 0 u) →
        IsDisjointSeq d → Tendsto (fun n ↦ T (d n)) atTop (𝓝 0)] := by
  tfae_have 1 ↔ 2 := isOrderWeaklyCompactOperator_iff_disjoint_Icc_tendsto_zero
  tfae_have 1 ↔ 3 := isOrderWeaklyCompactOperator_iff_disjoint_nonneg_tendsto_zero
  tfae_finish

/-- If a real Banach lattice `E` has limited order intervals, then every order-weakly compact
operator `T : E →L[ℝ] Y` into a real Banach space `Y` is AM-compact (proved by factoring `T`
through a Banach lattice `G` with order-continuous norm and applying Buhvalov's Gelfand–Phillips
theorem on `G`). -/
theorem IsOrderWeaklyCompactOperator.isAMCompactOperator_of_hasLimitedOrderIntervals
    [HasLimitedOrderIntervals E] {T : E →L[ℝ] Y} (hT : T.IsOrderWeaklyCompactOperator) :
    T.IsAMCompactOperator := by
  obtain ⟨G, _, _, _, _, _, _, _, _, Q, S, _, _, _, _, hTSQ⟩ :=
    hT.exists_factorization_hasOrderContinuousNorm
  intro a b
  have hQ_lim : IsLimitedSet (Q '' Set.Icc a b) :=
    (HasLimitedOrderIntervals.isLimitedSet_Icc a b).image Q
  have hQ_cpt : IsCompact (closure (Q '' Set.Icc a b)) := hQ_lim.isCompact_closure
  have hS_cpt : IsCompact (S '' closure (Q '' Set.Icc a b)) := hQ_cpt.image S.continuous
  refine hS_cpt.of_isClosed_subset isClosed_closure (closure_minimal ?_ hS_cpt.isClosed)
  rintro _ ⟨x, hx, rfl⟩
  rw [hTSQ, comp_apply]
  exact ⟨Q x, subset_closure ⟨x, hx, rfl⟩, rfl⟩

/-- If a real Banach lattice `E` has limited order intervals, then every weakly compact operator
`T : E →L[ℝ] Y` into a real Banach space `Y` is AM-compact. -/
theorem IsWeaklyCompact.isAMCompactOperator_of_hasLimitedOrderIntervals
    [HasLimitedOrderIntervals E] {T : E →L[ℝ] Y} (hT : T.IsWeaklyCompact) :
    T.IsAMCompactOperator :=
  hT.isOrderWeaklyCompactOperator.isAMCompactOperator_of_hasLimitedOrderIntervals

end DoddsFremlinTheorems

end ContinuousLinearMap
