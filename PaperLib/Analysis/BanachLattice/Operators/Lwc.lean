module

public import PaperLib.Algebra.VectorLattice.Band
public import PaperLib.Analysis.BanachLattice.Operators.PhillipsLemma
public import PaperLib.Analysis.Normed.BanachLattice.OrderedDual

import Mathlib.Algebra.Order.Monoid.Prod
import PaperLib.Analysis.Normed.BanachLattice.BandProjection
import PaperLib.Analysis.Normed.BanachLattice.WeakCompactness
import Mathlib.Analysis.Normed.Group.InfiniteSum
import TauCeti.Analysis.Normed.Module.WeakSpace.Approximation

/-!
# L-Weakly Compact Sets and Order-Continuous Ideals in Real Banach Lattices

This module develops L-weakly compact (`Lwc`) subsets and operators on real Banach lattices,
the disjoint-sequence characterization of order-continuous norms, the order-continuous ideal $F^a$,
and Meyer-Nieberg's weak compactness theorem for bounded L-weakly compact sets. Burkinshaw–Dodds
duality is developed in `PaperLib.Analysis.BanachLattice.Operators.BurkinshawDodds`.

## Main declarations

- **L-weakly compact sets and operators**:
  - `PaperLib.NormedSpace.IsLwcSet`, `PaperLib.NormedSpace.isLwcSet_def`,
    `PaperLib.NormedSpace.isLwcSet_iff`, `PaperLib.NormedSpace.isLwcSet_iff_nonneg`,
    `PaperLib.NormedSpace.IsLwcSet.subset`, `PaperLib.NormedSpace.isLwcSet_empty`,
    `PaperLib.NormedSpace.isLwcSet_singleton_zero`, `PaperLib.NormedSpace.IsLwcSet.solidClosure`,
    `PaperLib.NormedSpace.IsLwcSet.neg`, `PaperLib.NormedSpace.IsLwcSet.smul`,
    `PaperLib.NormedSpace.IsLwcSet.add`, `PaperLib.NormedSpace.IsLwcSet.union`,
    `PaperLib.NormedSpace.IsLwcSet.closure`.
  - `PaperLib.ContinuousLinearMap.IsLwcOp`, `PaperLib.ContinuousLinearMap.isLwcOp_def`,
    `PaperLib.ContinuousLinearMap.isLwcOp_iff`,
    `PaperLib.ContinuousLinearMap.IsLwcOp.image_isBounded`,
    `PaperLib.ContinuousLinearMap.isLwcOp_zero`, `PaperLib.ContinuousLinearMap.IsLwcOp.add`,
    `PaperLib.ContinuousLinearMap.IsLwcOp.smul`, `PaperLib.ContinuousLinearMap.IsLwcOp.neg`,
    `PaperLib.ContinuousLinearMap.IsLwcOp.comp_right`.
- **Disjoint-sequence characterization of order continuity and $F^a$**:
  - `PaperLib.exists_disjointify_seq`,
    `PaperLib.tendsto_norm_of_pairwise_disjoint_bddAbove_of_hasOrderContinuousNorm`,
    `PaperLib.hasOrderContinuousNorm_iff_forall_disjoint_bddAbove`,
    `PaperLib.NormedSpace.isLwcSet_of_isCompact_closure_of_hasOrderContinuousNorm`,
    `PaperLib.NormedSpace.isLwcSet_singleton_of_hasOrderContinuousNorm`,
    `PaperLib.NormedSpace.isLwcSet_Icc_of_hasOrderContinuousNorm`.
  - `PaperLib.NormedSpace.orderContinuousPart`,
    `PaperLib.NormedSpace.mem_orderContinuousPart_iff`,
    `PaperLib.NormedSpace.isLwcSet_singleton_iff_mem_orderContinuousPart`,
    `PaperLib.NormedSpace.IsLwcSet.subset_orderContinuousPart`,
    `PaperLib.NormedSpace.isOrderIdeal_orderContinuousPart`,
    `PaperLib.NormedSpace.isClosed_orderContinuousPart`,
    `PaperLib.NormedSpace.instCompleteSpaceOrderContinuousPart`,
    `PaperLib.NormedSpace.instLatticeOrderContinuousPart`,
    `PaperLib.NormedSpace.instPosSMulMonoOrderContinuousPart`,
    `PaperLib.NormedSpace.instHasSolidNormOrderContinuousPart`,
    `PaperLib.NormedSpace.hasOrderContinuousNorm_orderContinuousPart`,
    `PaperLib.NormedSpace.mem_orderContinuousPart_iff_forall_monotone`,
    `PaperLib.NormedSpace.mem_orderContinuousPart_iff_forall_antitone`,
    `PaperLib.NormedSpace.tendsto_norm_of_mem_orderContinuousPart_of_antitone_isGLB`,
    `PaperLib.NormedSpace.mem_orderContinuousPart_iff_antitone_isGLB`.
- **Meyer-Nieberg weak compactness and Banach-lattice products**:
  - `PaperLib.NormedSpace.IsLwcSet.isCompact_closure_toWeakSpace_of_isBounded`,
    `PaperLib.ContinuousLinearMap.IsLwcOp.isCompact_closure_toWeakSpace_image_of_isBounded`,
    `PaperLib.Prod.instHasSolidNorm`.

## References

* Safak Alpay, Svetlana Gorokhova, Eduard Emelyanov, *Limitedly L-weakly compact operators*,
  arXiv:2306.16338 (2023) (source licensed under CC BY 4.0).
-/

public section

open Bornology Filter Function LatticeOrderedAddCommGroup Metric Set Topology
open scoped ENNReal Pointwise

namespace PaperLib

/-! ### Internal Lattice and Disjointification Helpers -/

section InternalHelpers

private lemma abs_eq_zero_of_ordered {G : Type*} [AddCommGroup G] [Lattice G]
    [IsOrderedAddMonoid G] {x : G} : |x| = 0 ↔ x = 0 :=
  ⟨fun h ↦ le_antisymm ((le_abs_self x).trans_eq h)
    (neg_nonpos.mp ((neg_le_abs x).trans_eq h)), by rintro rfl; exact abs_zero⟩

private lemma posPart_smul_of_nonneg {E : Type*} [AddCommGroup E] [Lattice E]
    [Module ℝ E] [PosSMulMono ℝ E] {c : ℝ} (hc : 0 ≤ c) (x : E) :
    (c • x)⁺ = c • x⁺ := by
  rcases hc.eq_or_lt with rfl | hcpos
  · simp
  · simpa only [posPart_def, OrderIso.smulRight_apply, smul_zero] using
      ((OrderIso.smulRight (β := E) hcpos).map_sup x 0).symm

private lemma riesz_split_le_add {G : Type*} [AddCommGroup G] [Lattice G] [IsOrderedAddMonoid G]
    {d a b : G} (hd : 0 ≤ d) (ha : 0 ≤ a) (hb : 0 ≤ b) (hle : d ≤ a + b) :
    0 ≤ d ⊓ a ∧ d ⊓ a ≤ a ∧ 0 ≤ d - d ⊓ a ∧ d - d ⊓ a ≤ b ∧ d = (d ⊓ a) + (d - d ⊓ a) := by
  refine ⟨le_inf hd ha, inf_le_right, sub_nonneg.mpr inf_le_left, ?_, (add_sub_cancel _ _).symm⟩
  rw [sub_eq_add_neg, neg_inf, add_sup, add_neg_cancel, ← sub_eq_add_neg]
  exact sup_le hb (sub_le_iff_le_add'.mpr hle)

private lemma disjoint_posPart_sub_inv_smul {E : Type*} [AddCommGroup E] [Lattice E]
    [IsOrderedAddMonoid E] [Module ℝ E] [PosSMulMono ℝ E]
    {u v : E} (hv : 0 ≤ v) {α β : ℝ} (hα : 0 < α) (hαβ : α⁻¹ ≤ β) :
    VectorLattice.Disjoint (u - β • v)⁺ (v - α • u)⁺ := by
  let w : E := u - α⁻¹ • v
  have h1 : (u - β • v)⁺ ≤ w⁺ :=
    sup_le_sup_right (sub_le_sub_left (smul_le_smul_of_nonneg_right hαβ hv) u) 0
  have h2 : (v - α • u)⁺ = α • w⁻ := by
    have heq : v - α • u = α • (-w) := by
      dsimp [w]; rw [neg_sub, smul_sub, smul_inv_smul₀ hα.ne']
    rw [heq, posPart_smul_of_nonneg hα.le, posPart_neg]
  have hdisj : VectorLattice.Disjoint w⁺ (α • w⁻) :=
    VectorLattice.disjoint_smul_right α (VectorLattice.disjoint_posPart_negPart w)
  refine VectorLattice.disjoint_of_abs_le_left ?_ (h2 ▸ hdisj)
  rwa [abs_of_nonneg (posPart_nonneg _), abs_of_nonneg (posPart_nonneg _)]

/-- **Fremlin–Meyer-Nieberg Disjointification Lemma**. -/
lemma exists_disjointify_seq {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [Lattice F] [IsOrderedAddMonoid F] [PosSMulMono ℝ F] [HasSolidNorm F] [CompleteSpace F]
    {y : ℕ → F} (hy0 : ∀ n, 0 ≤ y n) {M : ℝ} (hM0 : 0 ≤ M) (hyM : ∀ n, ‖y n‖ ≤ M)
    {δ : ℝ} (hδ : 0 < δ) {C : ℕ → ℝ} (hCpos : ∀ n, 0 < C n)
    (hCge : ∀ n, δ⁻¹ * (2 : ℝ) ^ n ≤ C n) :
    let t : ℕ → F := fun n ↦ ∑' k : ℕ, ((1 / 2 : ℝ) ^ (n + 1 + k)) • y (n + 1 + k)
    let d : ℕ → F := fun n ↦ (y n - C n • (∑ j ∈ Finset.range n, y j) - δ • t n)⁺
    (∀ n, 0 ≤ t n ∧ ‖t n‖ ≤ M) ∧
      (∀ n, 0 ≤ d n ∧ d n ≤ y n) ∧
      (∀ m n, m ≠ n → VectorLattice.Disjoint (d m) (d n)) ∧
      (∀ n, y n - C n • (∑ j ∈ Finset.range n, y j) - δ • t n ≤ d n) ∧
      (∀ n, (y n - C n • (∑ j ∈ Finset.range n, y j))⁺ ≤ d n + δ • t n) := by
  intro t d
  have hsum_real (n : ℕ) : Summable (fun k : ℕ ↦ ((1 / 2 : ℝ) ^ (n + 1 + k)) * M) := by
    have h1 : (fun k : ℕ ↦ ((1 / 2 : ℝ) ^ (n + 1 + k)) * M) =
        fun k : ℕ ↦ (((1 / 2 : ℝ) ^ (n + 1) * M) * (1 / 2 : ℝ) ^ k) := by
      ext k; rw [pow_add]; ring
    rw [h1]
    exact summable_geometric_two.mul_left _
  have hsum_vec (n : ℕ) :
      Summable (fun k : ℕ ↦ ((1 / 2 : ℝ) ^ (n + 1 + k)) • y (n + 1 + k)) := by
    refine .of_norm_bounded (hsum_real n) fun k ↦ ?_
    rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_left (hyM _) (by positivity)
  have ht_nonneg (n : ℕ) : 0 ≤ t n := tsum_nonneg fun k ↦ smul_nonneg (by positivity) (hy0 _)
  have ht_norm (n : ℕ) : ‖t n‖ ≤ M := by
    have hsum_norm : Summable (fun k : ℕ ↦ ‖((1 / 2 : ℝ) ^ (n + 1 + k)) • y (n + 1 + k)‖) :=
      .of_nonneg_of_le (fun _ ↦ norm_nonneg _)
        (fun k ↦ by
          rw [norm_smul, Real.norm_of_nonneg (by positivity)]
          exact mul_le_mul_of_nonneg_left (hyM _) (by positivity))
        (hsum_real n)
    calc ‖t n‖ ≤ ∑' k : ℕ, ‖((1 / 2 : ℝ) ^ (n + 1 + k)) • y (n + 1 + k)‖ :=
          norm_tsum_le_tsum_norm hsum_norm
      _ ≤ ∑' k : ℕ, ((1 / 2 : ℝ) ^ (n + 1 + k)) * M :=
          hsum_norm.tsum_le_tsum
            (fun k ↦ by
              rw [norm_smul, Real.norm_of_nonneg (by positivity)]
              exact mul_le_mul_of_nonneg_left (hyM _) (by positivity))
            (hsum_real n)
      _ = ((1 / 2 : ℝ) ^ (n + 1) * M) * ∑' k : ℕ, (1 / 2 : ℝ) ^ k := by
          have h1 : (fun k : ℕ ↦ ((1 / 2 : ℝ) ^ (n + 1 + k)) * M) =
              fun k : ℕ ↦ (((1 / 2 : ℝ) ^ (n + 1) * M) * (1 / 2 : ℝ) ^ k) := by
            ext k; rw [pow_add]; ring
          rw [h1, tsum_mul_left]
      _ = (1 / 2 : ℝ) ^ n * M := by rw [tsum_geometric_two, pow_succ]; ring
      _ ≤ 1 * M := mul_le_mul_of_nonneg_right (pow_le_one₀ (by positivity) (by norm_num)) hM0
      _ = M := one_mul M
  have ht_term_le {n m : ℕ} (hnm : n < m) : ((1 / 2 : ℝ) ^ m) • y m ≤ t n := by
    let k₀ : ℕ := m - (n + 1)
    have hm_eq : n + 1 + k₀ = m := by omega
    have hle := Summable.le_tsum (hsum_vec n) k₀ fun k _ ↦ smul_nonneg (by positivity) (hy0 _)
    dsimp only [t]; rwa [← hm_eq]
  have hd_bounds (n : ℕ) : 0 ≤ d n ∧ d n ≤ y n := by
    refine ⟨posPart_nonneg _, sup_le ?_ (hy0 n)⟩
    have h1 : 0 ≤ C n • (∑ j ∈ Finset.range n, y j) :=
      smul_nonneg (hCpos n).le (Finset.sum_nonneg fun j _ ↦ hy0 j)
    have h2 : 0 ≤ δ • t n := smul_nonneg hδ.le (ht_nonneg n)
    exact (sub_le_self _ h2).trans (sub_le_self (y n) h1)
  have hd_lt {n m : ℕ} (hnm : n < m) : VectorLattice.Disjoint (d n) (d m) := by
    have hdn : d n ≤ (y n - (δ * (1 / 2 : ℝ) ^ m) • y m)⁺ := by
      refine sup_le_sup_right ?_ 0
      have hsub1 : y n - C n • (∑ j ∈ Finset.range n, y j) ≤ y n :=
        sub_le_self _ (smul_nonneg (hCpos n).le (Finset.sum_nonneg fun j _ ↦ hy0 j))
      have hsub2 : (δ * (1 / 2 : ℝ) ^ m) • y m ≤ δ • t n := by
        rw [mul_smul]; exact smul_le_smul_of_nonneg_left (ht_term_le hnm) hδ.le
      exact sub_le_sub hsub1 hsub2
    have hdm : d m ≤ (y m - C m • y n)⁺ := by
      refine sup_le_sup_right ?_ 0
      have hyn : y n ≤ ∑ j ∈ Finset.range m, y j :=
        Finset.single_le_sum (fun j _ ↦ hy0 j) (Finset.mem_range.mpr hnm)
      have h1 : y m - C m • (∑ j ∈ Finset.range m, y j) - δ • t m ≤
          y m - C m • (∑ j ∈ Finset.range m, y j) :=
        sub_le_self _ (smul_nonneg hδ.le (ht_nonneg m))
      exact h1.trans (sub_le_sub_left (smul_le_smul_of_nonneg_left hyn (hCpos m).le) (y m))
    have hαβ : (C m)⁻¹ ≤ δ * (1 / 2 : ℝ) ^ m := by
      have hpos_rhs : 0 < δ * (1 / 2 : ℝ) ^ m := by positivity
      rw [inv_le_iff_one_le_mul₀ (hCpos m)]
      have hge := hCge m
      have h2 : (δ⁻¹ * (2 : ℝ) ^ m) * (δ * (1 / 2 : ℝ) ^ m) = 1 := by
        rw [one_div, inv_pow]; field_simp [hδ.ne']
      nlinarith [mul_le_mul_of_nonneg_right hge hpos_rhs.le]
    have hdisj := disjoint_posPart_sub_inv_smul (u := y n) (v := y m) (hy0 m) (hCpos m) hαβ
    exact VectorLattice.disjoint_of_abs_le_left
      (by rwa [abs_of_nonneg (hd_bounds n).1, abs_of_nonneg (posPart_nonneg _)])
      (VectorLattice.disjoint_of_abs_le_right
        (by rwa [abs_of_nonneg (hd_bounds m).1, abs_of_nonneg (posPart_nonneg _)]) hdisj)
  refine ⟨fun n ↦ ⟨ht_nonneg n, ht_norm n⟩, hd_bounds, fun m n hmn ↦ ?_,
    fun n ↦ le_posPart _, fun n ↦ ?_⟩
  · rcases lt_or_gt_of_ne hmn with hlt | hgt
    · exact hd_lt hlt
    · exact (hd_lt hgt).symm
  · refine sup_le ?_ (add_nonneg (hd_bounds n).1 (smul_nonneg hδ.le (ht_nonneg n)))
    exact sub_le_iff_le_add.mp (le_posPart _)

private lemma sum_eq_le_of_pairwise_disjoint_nonneg {G : Type*} [AddCommGroup G] [Lattice G]
    [IsOrderedAddMonoid G] {d : ℕ → G} {u : G} (hu : 0 ≤ u)
    (hd : ∀ n, 0 ≤ d n ∧ d n ≤ u)
    (hdisj : ∀ m n, m ≠ n → VectorLattice.Disjoint (d m) (d n)) :
    ∀ n : ℕ, 0 ≤ ∑ k ∈ Finset.range n, d k ∧
      (∀ m ≥ n, VectorLattice.Disjoint (∑ k ∈ Finset.range n, d k) (d m)) ∧
      ∑ k ∈ Finset.range n, d k ≤ u := fun n ↦ by
  induction n with
  | zero => exact ⟨le_rfl, fun m _ ↦ by simp, by simpa using hu⟩
  | succ n ih =>
    rw [Finset.sum_range_succ]
    have hsum0 : 0 ≤ (∑ k ∈ Finset.range n, d k) + d n := add_nonneg ih.1 (hd n).1
    have hdisj_step : ∀ m ≥ n + 1,
        VectorLattice.Disjoint ((∑ k ∈ Finset.range n, d k) + d n) (d m) := fun m hm ↦
      VectorLattice.disjoint_add_left (ih.2.1 m (by omega)) (hdisj n m (by omega))
    have hsup : (∑ k ∈ Finset.range n, d k) + d n = (∑ k ∈ Finset.range n, d k) ⊔ d n :=
      VectorLattice.add_eq_sup_of_disjoint_of_nonneg ih.1 (hd n).1 (ih.2.1 n le_rfl)
    exact ⟨hsum0, hdisj_step, hsup ▸ sup_le ih.2.2 (hd n).2⟩

end InternalHelpers

/-! ### Section 1: L-Weakly Compact Sets and Operators -/

namespace NormedSpace
open _root_.NormedSpace

section LwcSet

variable {F : Type*} [SeminormedAddCommGroup F] [Lattice F]

/-- A subset `A` of a seminormed lattice `F` is an *`Lwc`-set* (L-weakly compact set) if every
pairwise disjoint sequence `(a_n)` in `LatticeOrderedAddCommGroup.solidClosure A` satisfies
`‖a_n‖ → 0`. -/
@[expose]
def IsLwcSet (A : Set F) : Prop :=
  ∀ a : ℕ → F, (∀ n, a n ∈ LatticeOrderedAddCommGroup.solidClosure A) →
    (∀ m n, m ≠ n → VectorLattice.Disjoint (a m) (a n)) →
      Tendsto (fun n ↦ ‖a n‖) atTop (𝓝 0)

/-- Definitional unfolding of `PaperLib.NormedSpace.IsLwcSet`. -/
theorem isLwcSet_def (A : Set F) :
    IsLwcSet A =
      (∀ a : ℕ → F, (∀ n, a n ∈ LatticeOrderedAddCommGroup.solidClosure A) →
        (∀ m n, m ≠ n → VectorLattice.Disjoint (a m) (a n)) →
          Tendsto (fun n ↦ ‖a n‖) atTop (𝓝 0)) :=
  rfl

/-- Characterization of `PaperLib.NormedSpace.IsLwcSet`. -/
@[grind =]
theorem isLwcSet_iff {A : Set F} :
    IsLwcSet A ↔
      ∀ a : ℕ → F, (∀ n, a n ∈ LatticeOrderedAddCommGroup.solidClosure A) →
        (∀ m n, m ≠ n → VectorLattice.Disjoint (a m) (a n)) →
          Tendsto (fun n ↦ ‖a n‖) atTop (𝓝 0) :=
  Iff.rfl

/-- Every subset of an `Lwc`-set is an `Lwc`-set. -/
theorem IsLwcSet.subset {A B : Set F} (hA : IsLwcSet A) (hBA : B ⊆ A) : IsLwcSet B :=
  fun a ha hdisj ↦ hA a (fun n ↦ let ⟨x, hx, hle⟩ := ha n; ⟨x, hBA hx, hle⟩) hdisj

/-- The empty set is an `Lwc`-set. -/
theorem isLwcSet_empty : IsLwcSet (∅ : Set F) :=
  fun _ ha _ ↦ (let ⟨_, hx, _⟩ := ha 0; hx.elim)

/-- The negation `-A` of an `Lwc`-set `A` is an `Lwc`-set. -/
theorem IsLwcSet.neg {A : Set F} (hA : IsLwcSet A) : IsLwcSet (-A) := by
  refine fun a ha hdisj ↦ hA a (fun n ↦ ?_) hdisj
  obtain ⟨x, hx, hle⟩ := ha n
  exact ⟨-x, Set.mem_neg.mp hx, by simpa only [abs_neg] using hle⟩

end LwcSet

section LwcSetSolidNorm

variable {F : Type*} [NormedAddCommGroup F] [Lattice F] [IsOrderedAddMonoid F] [HasSolidNorm F]

/-- Nonnegative disjoint-sequence characterization of `PaperLib.NormedSpace.IsLwcSet`. -/
theorem isLwcSet_iff_nonneg {A : Set F} :
    IsLwcSet A ↔
      ∀ d : ℕ → F, (∀ n, 0 ≤ d n) →
        (∀ n, d n ∈ LatticeOrderedAddCommGroup.solidClosure A) →
        (∀ m n, m ≠ n → VectorLattice.Disjoint (d m) (d n)) →
          Tendsto (fun n ↦ ‖d n‖) atTop (𝓝 0) := by
  refine ⟨fun hA d _ hd hdisj ↦ hA d hd hdisj, fun h a ha hdisj ↦ ?_⟩
  have hnorm : (fun n ↦ ‖a n‖) = fun n ↦ ‖|a n|‖ := funext fun n ↦ (norm_abs_eq_norm (a n)).symm
  rw [hnorm]
  refine h (fun n ↦ |a n|) (fun n ↦ abs_nonneg (a n)) (fun n ↦ ?_) fun m n hmn ↦ ?_
  · obtain ⟨x, hx, hle⟩ := ha n
    exact ⟨x, hx, by simpa only [abs_abs] using hle⟩
  · exact VectorLattice.disjoint_abs_left.mpr
      (VectorLattice.disjoint_abs_right.mpr (hdisj m n hmn))

omit [HasSolidNorm F] in
/-- The singleton `{0}` is an `Lwc`-set. -/
theorem isLwcSet_singleton_zero : IsLwcSet ({0} : Set F) := by
  refine fun a ha _ ↦ tendsto_const_nhds.congr' <| Eventually.of_forall fun n ↦ ?_
  obtain ⟨x, rfl, hle⟩ := ha n
  rw [abs_zero] at hle
  have ha0 : a n = 0 := abs_eq_zero_of_ordered.mp (le_antisymm hle (abs_nonneg (a n)))
  simp [ha0]

omit [IsOrderedAddMonoid F] [HasSolidNorm F] in
/-- The solid hull `LatticeOrderedAddCommGroup.solidClosure A` of an `Lwc`-set `A` is an
`Lwc`-set. -/
theorem IsLwcSet.solidClosure {A : Set F} (hA : IsLwcSet A) :
    IsLwcSet (LatticeOrderedAddCommGroup.solidClosure A) := by
  refine fun a ha hdisj ↦ hA a (fun n ↦ ?_) hdisj
  obtain ⟨y, ⟨x, hx, hyx⟩, hay⟩ := ha n
  exact ⟨x, hx, hay.trans hyx⟩

/-- The Minkowski sum `A + B` of two `Lwc`-sets is an `Lwc`-set. -/
theorem IsLwcSet.add {A B : Set F} (hA : IsLwcSet A) (hB : IsLwcSet B) : IsLwcSet (A + B) := by
  rw [isLwcSet_iff_nonneg]
  intro d hd0 hd hdisj
  have hdecomp : ∀ n, ∃ u v : F, 0 ≤ u ∧ u ∈ LatticeOrderedAddCommGroup.solidClosure A ∧ u ≤ d n ∧
      0 ≤ v ∧ v ∈ LatticeOrderedAddCommGroup.solidClosure B ∧ v ≤ d n ∧ d n = u + v := fun n ↦ by
    obtain ⟨_, ⟨x, hx, y, hy, rfl⟩, hle⟩ := hd n
    have hxy : d n ≤ |x| + |y| := (abs_of_nonneg (hd0 n)).symm.trans_le (hle.trans (abs_add_le x y))
    obtain ⟨hu0, hux, hv0, hvy, hsum⟩ :=
      riesz_split_le_add (hd0 n) (abs_nonneg x) (abs_nonneg y) hxy
    refine ⟨d n ⊓ |x|, d n - d n ⊓ |x|, hu0, ⟨x, hx, (abs_of_nonneg hu0).trans_le hux⟩,
      inf_le_left, hv0, ⟨y, hy, (abs_of_nonneg hv0).trans_le hvy⟩, sub_le_self (d n) hu0, hsum⟩
  choose u v hu0 huA hud hv0 hvB hvd hsum using hdecomp
  have hu_disj : ∀ m n, m ≠ n → VectorLattice.Disjoint (u m) (u n) := fun m n hmn ↦
    VectorLattice.disjoint_of_abs_le_left
      ((abs_of_nonneg (hu0 m)).trans_le ((hud m).trans (le_abs_self (d m))))
      (VectorLattice.disjoint_of_abs_le_right
        ((abs_of_nonneg (hu0 n)).trans_le ((hud n).trans (le_abs_self (d n)))) (hdisj m n hmn))
  have hv_disj : ∀ m n, m ≠ n → VectorLattice.Disjoint (v m) (v n) := fun m n hmn ↦
    VectorLattice.disjoint_of_abs_le_left
      ((abs_of_nonneg (hv0 m)).trans_le ((hvd m).trans (le_abs_self (d m))))
      (VectorLattice.disjoint_of_abs_le_right
        ((abs_of_nonneg (hv0 n)).trans_le ((hvd n).trans (le_abs_self (d n)))) (hdisj m n hmn))
  refine squeeze_zero (fun n ↦ norm_nonneg (d n))
    (fun n ↦ (hsum n).symm ▸ norm_add_le (u n) (v n)) ?_
  simpa using (hA u huA hu_disj).add (hB v hvB hv_disj)

/-- The union `A ∪ B` of two `Lwc`-sets is an `Lwc`-set. -/
theorem IsLwcSet.union {A B : Set F} (hA : IsLwcSet A) (hB : IsLwcSet B) :
    IsLwcSet (A ∪ B) := by
  rcases A.eq_empty_or_nonempty with rfl | ⟨a₀, ha₀⟩
  · simpa using hB
  rcases B.eq_empty_or_nonempty with rfl | ⟨b₀, hb₀⟩
  · simpa using hA
  rw [isLwcSet_iff_nonneg]
  intro d hd0 hd hdisj
  classical
  let u : ℕ → F := fun n ↦ if d n ∈ LatticeOrderedAddCommGroup.solidClosure A then d n else 0
  let v : ℕ → F := fun n ↦ if d n ∈ LatticeOrderedAddCommGroup.solidClosure A then 0 else d n
  have huA : ∀ n, u n ∈ LatticeOrderedAddCommGroup.solidClosure A := fun n ↦ by
    dsimp [u]; split_ifs with h
    · exact h
    · exact ⟨a₀, ha₀, by simp⟩
  have hvB : ∀ n, v n ∈ LatticeOrderedAddCommGroup.solidClosure B := fun n ↦ by
    dsimp [v]; split_ifs with h
    · exact ⟨b₀, hb₀, by simp⟩
    · obtain ⟨x, hx | hx, hle⟩ := hd n
      · exact (h ⟨x, hx, hle⟩).elim
      · exact ⟨x, hx, hle⟩
  have hud : ∀ n, |u n| ≤ |d n| := fun n ↦ by dsimp [u]; split_ifs <;> simp
  have hvd : ∀ n, |v n| ≤ |d n| := fun n ↦ by dsimp [v]; split_ifs <;> simp
  have hulim := hA u huA fun m n hmn ↦
    VectorLattice.disjoint_of_abs_le_left (hud m)
      (VectorLattice.disjoint_of_abs_le_right (hud n) (hdisj m n hmn))
  have hvlim := hB v hvB fun m n hmn ↦
    VectorLattice.disjoint_of_abs_le_left (hvd m)
      (VectorLattice.disjoint_of_abs_le_right (hvd n) (hdisj m n hmn))
  have hsum : ∀ n, d n = u n + v n := fun n ↦ by dsimp [u, v]; split_ifs <;> simp
  refine squeeze_zero (fun n ↦ norm_nonneg (d n))
    (fun n ↦ (hsum n).symm ▸ norm_add_le (u n) (v n)) ?_
  simpa using hulim.add hvlim

/-- The norm closure of an `Lwc`-set is an `Lwc`-set. -/
theorem IsLwcSet.closure {A : Set F} (hA : IsLwcSet A) : IsLwcSet (_root_.closure A) := by
  rw [isLwcSet_iff_nonneg]
  intro d hd0 hd hdisj
  rw [Metric.tendsto_nhds]
  intro ε hε
  have happrox : ∀ n, ∃ x ∈ A, d n ≤ |x| + |x - Classical.choose (hd n)| ∧
      ‖x - Classical.choose (hd n)‖ < ε / 2 := fun n ↦ by
    let y := Classical.choose (hd n)
    have hy : y ∈ _root_.closure A ∧ |d n| ≤ |y| := Classical.choose_spec (hd n)
    obtain ⟨x, hxA, hxy⟩ := Metric.mem_closure_iff.mp hy.1 (ε / 2) (half_pos hε)
    rw [dist_eq_norm, norm_sub_rev] at hxy
    have hdle : d n ≤ |y| := (abs_of_nonneg (hd0 n)).symm.trans_le hy.2
    have hy_le : |y| ≤ |x| + |x - y| := by
      have h1 := abs_add_le x (y - x)
      have h2 : |y - x| = |x - y| := by rw [← neg_sub x y, abs_neg]
      rwa [add_sub_cancel, h2] at h1
    exact ⟨x, hxA, hdle.trans hy_le, hxy⟩
  choose x hxA hdle hxnorm using happrox
  let u : ℕ → F := fun n ↦ d n ⊓ |x n|
  let v : ℕ → F := fun n ↦ d n - u n
  have hsplit := fun n ↦ riesz_split_le_add (hd0 n) (abs_nonneg (x n)) (abs_nonneg _) (hdle n)
  have huA : ∀ n, u n ∈ LatticeOrderedAddCommGroup.solidClosure A := fun n ↦
    ⟨x n, hxA n, (abs_of_nonneg (hsplit n).1).trans_le (hsplit n).2.1⟩
  have hu_disj : ∀ m n, m ≠ n → VectorLattice.Disjoint (u m) (u n) := fun m n hmn ↦
    VectorLattice.disjoint_of_abs_le_left
      ((abs_of_nonneg (hsplit m).1).trans_le (inf_le_left.trans (le_abs_self _)))
      (VectorLattice.disjoint_of_abs_le_right
        ((abs_of_nonneg (hsplit n).1).trans_le (inf_le_left.trans (le_abs_self _))) (hdisj m n hmn))
  have hulim := Metric.tendsto_nhds.mp (hA u huA hu_disj) (ε / 2) (half_pos hε)
  refine hulim.mono fun n hn ↦ ?_
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] at hn ⊢
  have hvn : ‖v n‖ < ε / 2 :=
    ((norm_le_norm_of_nonneg_of_le (hsplit n).2.2.1 (hsplit n).2.2.2.1).trans_eq
      (norm_abs_eq_norm _)).trans_lt (hxnorm n)
  calc ‖d n‖ = ‖u n + v n‖ := congrArg norm (hsplit n).2.2.2.2
    _ ≤ ‖u n‖ + ‖v n‖ := norm_add_le _ _
    _ < ε / 2 + ε / 2 := add_lt_add hn hvn
    _ = ε := add_halves ε

omit [HasSolidNorm F] in
/-- Scalar multiples `c • A` of an `Lwc`-set `A` in a normed Riesz space are `Lwc`-sets. -/
theorem IsLwcSet.smul [NormedSpace ℝ F] [PosSMulMono ℝ F] {A : Set F} (hA : IsLwcSet A)
    (c : ℝ) : IsLwcSet (c • A) := by
  rcases eq_or_ne c 0 with rfl | hc0
  · refine isLwcSet_singleton_zero.subset ?_
    rintro _ ⟨x, _, rfl⟩; simp
  · intro a ha hdisj
    have hcpos : 0 < |c| := abs_pos.mpr hc0
    let b : ℕ → F := fun n ↦ |c|⁻¹ • a n
    have habs_pos : ∀ {r : ℝ} (hr : 0 ≤ r) (z : F), |r • z| = r • |z| := fun {r} hr z ↦ by
      rcases hr.eq_or_lt with rfl | hrpos
      · simp
      · refine le_antisymm ?_ ?_
        · refine sup_le (smul_le_smul_of_nonneg_left (le_abs_self z) hr) ?_
          rw [← smul_neg]; exact smul_le_smul_of_nonneg_left (neg_le_abs z) hr
        · have hinv : |r⁻¹ • (r • z)| ≤ r⁻¹ • |r • z| := by
            refine sup_le (smul_le_smul_of_nonneg_left (le_abs_self _) (inv_nonneg.mpr hr)) ?_
            rw [← smul_neg]
            exact smul_le_smul_of_nonneg_left (neg_le_abs _) (inv_nonneg.mpr hr)
          rw [inv_smul_smul₀ hrpos.ne'] at hinv
          simpa [smul_inv_smul₀ hrpos.ne'] using smul_le_smul_of_nonneg_left hinv hr
    have habs_smul : ∀ (r : ℝ) (z : F), |r • z| = |r| • |z| := fun r z ↦ by
      rcases le_total 0 r with hr | hr
      · rw [abs_of_nonneg hr, habs_pos hr z]
      · have heq : r • z = (-r) • (-z) := by simp
        rw [heq, habs_pos (neg_nonneg.mpr hr) (-z), abs_neg z, abs_of_nonpos hr]
    have hbA : ∀ n, b n ∈ LatticeOrderedAddCommGroup.solidClosure A := fun n ↦ by
      obtain ⟨_, ⟨x, hxA, rfl⟩, hle⟩ := ha n
      refine ⟨x, hxA, ?_⟩
      dsimp [b]
      rw [habs_smul (|c|⁻¹) (a n), abs_of_pos (inv_pos.mpr hcpos)]
      change |a n| ≤ |c • x| at hle
      rw [habs_smul c x] at hle
      simpa [inv_smul_smul₀ hcpos.ne'] using
        smul_le_smul_of_nonneg_left hle (inv_nonneg.mpr hcpos.le)
    have hb_disj : ∀ m n, m ≠ n → VectorLattice.Disjoint (b m) (b n) := fun m n hmn ↦
      VectorLattice.disjoint_smul_left _ (VectorLattice.disjoint_smul_right _ (hdisj m n hmn))
    have hblim := (hA b hbA hb_disj).const_mul |c|
    rw [mul_zero] at hblim
    refine hblim.congr fun n ↦ ?_
    dsimp [b]
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hcpos.le), mul_inv_cancel_left₀ hcpos.ne']

end LwcSetSolidNorm

end NormedSpace

namespace ContinuousLinearMap
open _root_.ContinuousLinearMap

section LwcOp

variable {X Y : Type*}
  [SeminormedAddCommGroup X] [NormedSpace ℝ X]
  [SeminormedAddCommGroup Y] [NormedSpace ℝ Y]

section SeminormedCodomain

variable {F : Type*} [SeminormedAddCommGroup F] [NormedSpace ℝ F] [Lattice F]

/-- A continuous linear operator `T : X →L[ℝ] F` into a seminormed lattice `F` is an
*`Lwc`-operator* (L-weakly compact operator) if `T '' Metric.closedBall 0 1` is an `Lwc`-set. -/
@[expose]
def IsLwcOp (T : X →L[ℝ] F) : Prop :=
  NormedSpace.IsLwcSet (T '' Metric.closedBall 0 1)

/-- Definitional unfolding of `PaperLib.ContinuousLinearMap.IsLwcOp`. -/
theorem isLwcOp_def (T : X →L[ℝ] F) :
    IsLwcOp T = NormedSpace.IsLwcSet (T '' Metric.closedBall 0 1) :=
  rfl

/-- Characterization of `PaperLib.ContinuousLinearMap.IsLwcOp`. -/
@[grind =]
theorem isLwcOp_iff {T : X →L[ℝ] F} :
    IsLwcOp T ↔ NormedSpace.IsLwcSet (T '' Metric.closedBall 0 1) :=
  Iff.rfl

/-- Negation preserves `Lwc`-operators. -/
theorem IsLwcOp.neg {T : X →L[ℝ] F} (hT : IsLwcOp T) : IsLwcOp (-T) := by
  refine (NormedSpace.IsLwcSet.neg hT).subset ?_
  rintro _ ⟨x, hx, rfl⟩
  exact Set.mem_neg.mpr ⟨x, hx, by simp⟩

/-- Named negation stability lemma for `PaperLib.ContinuousLinearMap.IsLwcOp`. -/
theorem isLwcOp_neg {T : X →L[ℝ] F} (hT : IsLwcOp T) : IsLwcOp (-T) :=
  hT.neg

end SeminormedCodomain

section SolidCodomain

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [Lattice F] [IsOrderedAddMonoid F]
  [HasSolidNorm F]

omit [HasSolidNorm F] in
/-- The zero operator is an `Lwc`-operator. -/
theorem isLwcOp_zero : IsLwcOp (0 : X →L[ℝ] F) := by
  refine NormedSpace.isLwcSet_singleton_zero.subset ?_
  rintro _ ⟨_, _, rfl⟩; simp

/-- Addition preserves `Lwc`-operators. -/
theorem IsLwcOp.add {T S : X →L[ℝ] F} (hT : IsLwcOp T) (hS : IsLwcOp S) : IsLwcOp (T + S) := by
  refine (NormedSpace.IsLwcSet.add hT hS).subset ?_
  rintro _ ⟨x, hx, rfl⟩
  exact Set.mem_add.mpr ⟨T x, ⟨x, hx, rfl⟩, S x, ⟨x, hx, rfl⟩, rfl⟩

/-- Named addition stability lemma for `PaperLib.ContinuousLinearMap.IsLwcOp`. -/
theorem isLwcOp_add {T S : X →L[ℝ] F} (hT : IsLwcOp T) (hS : IsLwcOp S) : IsLwcOp (T + S) :=
  hT.add hS

end SolidCodomain

section PosSMul

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [Lattice F]
  [IsOrderedAddMonoid F] [PosSMulMono ℝ F]

/-- Scalar multiplication preserves `Lwc`-operators. -/
theorem IsLwcOp.smul {T : X →L[ℝ] F} (hT : IsLwcOp T) (c : ℝ) : IsLwcOp (c • T) := by
  refine (NormedSpace.IsLwcSet.smul hT c).subset ?_
  rintro _ ⟨x, hx, rfl⟩
  exact Set.mem_smul_set.mpr ⟨T x, ⟨x, hx, rfl⟩, rfl⟩

/-- Named scalar-multiplication stability lemma for `PaperLib.ContinuousLinearMap.IsLwcOp`. -/
theorem isLwcOp_smul {T : X →L[ℝ] F} (hT : IsLwcOp T) (c : ℝ) : IsLwcOp (c • T) :=
  hT.smul c

/-- An `Lwc`-operator maps every bounded subset to an `Lwc`-set. -/
theorem IsLwcOp.image_isBounded {T : X →L[ℝ] F} (hT : IsLwcOp T) {S : Set X}
    (hS : Bornology.IsBounded S) : NormedSpace.IsLwcSet (T '' S) := by
  obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.mp hS
  let R : ℝ := max C 0 + 1
  have hR : 0 < R := by positivity
  refine (NormedSpace.IsLwcSet.smul hT R).subset ?_
  rintro _ ⟨x, hxS, rfl⟩
  refine Set.mem_smul_set.mpr ⟨T (R⁻¹ • x), ⟨R⁻¹ • x, ?_, rfl⟩, ?_⟩
  · rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hR.le),
      inv_mul_le_iff₀ hR, mul_one]
    have hxC : ‖x‖ ≤ max C 0 := (hC x hxS).trans (le_max_left C 0)
    dsimp [R]; linarith
  · rw [map_smul, smul_smul, mul_inv_cancel₀ hR.ne', one_smul]

/-- Right-composition stability (right-ideal property): if `T : X →L[ℝ] F` is an `Lwc`-operator and
`S : Y →L[ℝ] X` is any continuous linear map, then `T.comp S` is an `Lwc`-operator. -/
theorem IsLwcOp.comp_right {T : X →L[ℝ] F} (hT : IsLwcOp T) (S : Y →L[ℝ] X) :
    IsLwcOp (T.comp S) := by
  rw [isLwcOp_iff, coe_comp, Set.image_comp]
  exact hT.image_isBounded (S.lipschitzWith.isBounded_image isBounded_closedBall)

/-- Named right-composition stability lemma for `PaperLib.ContinuousLinearMap.IsLwcOp`. -/
theorem isLwcOp_comp_right {T : X →L[ℝ] F} (hT : IsLwcOp T) (S : Y →L[ℝ] X) :
    IsLwcOp (T.comp S) :=
  hT.comp_right S

end PosSMul

end LwcOp

end ContinuousLinearMap

/-! ### Section 2: Disjoint-Sequence Characterization of Order Continuity and $F^a$ -/

section DisjointOrderContinuity

private lemma posPart_sub_smul_inf_le {E : Type*} [AddCommGroup E] [Lattice E]
    [IsOrderedAddMonoid E] [Module ℝ E] [PosSMulMono ℝ E]
    {a b : E} (ha : 0 ≤ a) (_hb : 0 ≤ b) {α : ℝ} (hα : 0 < α) :
    (a - α • b)⁺ ⊓ b ≤ α⁻¹ • a := by
  let w : E := α⁻¹ • a - b
  have h1 : (a - α • b)⁺ = α • w⁺ := by
    have heq : a - α • b = α • w := by dsimp [w]; rw [smul_sub, smul_inv_smul₀ hα.ne']
    rw [heq, posPart_smul_of_nonneg hα.le]
  have h2 : b ≤ α⁻¹ • a + w⁻ := by
    have hw : w = w⁺ - w⁻ := (posPart_sub_negPart w).symm
    have hbw : b + w⁺ = α⁻¹ • a + w⁻ := by
      calc b + w⁺ = b + (w⁺ - w⁻) + w⁻ := by abel
        _ = b + w + w⁻ := by rw [← hw]
        _ = α⁻¹ • a + w⁻ := by dsimp [w]; abel
    exact (le_add_of_nonneg_right (posPart_nonneg w)).trans_eq hbw
  have hdisj : (α • w⁺) ⊓ w⁻ = 0 :=
    (VectorLattice.disjoint_iff_of_nonneg (smul_nonneg hα.le (posPart_nonneg w))
      (negPart_nonneg w)).mp
      (VectorLattice.disjoint_smul_left α (VectorLattice.disjoint_posPart_negPart w))
  rw [h1]
  calc (α • w⁺) ⊓ b ≤ (α • w⁺) ⊓ (α⁻¹ • a + w⁻) := inf_le_inf_left _ h2
    _ ≤ (α • w⁺) ⊓ (α⁻¹ • a) + (α • w⁺) ⊓ w⁻ :=
        BanachLattice.inf_add_le_add_inf (smul_nonneg hα.le (posPart_nonneg w))
          (smul_nonneg (inv_nonneg.mpr hα.le) ha) (negPart_nonneg w)
    _ = (α • w⁺) ⊓ (α⁻¹ • a) := by rw [hdisj, add_zero]
    _ ≤ α⁻¹ • a := inf_le_right

private def tupleInf {E : Type*} [Lattice E] (f : ℕ → E) : ∀ m : ℕ, (Fin (m + 1) → ℕ) → E
  | 0, k => f (k 0)
  | m + 1, k => f (k 0) ⊓ tupleInf f m (fun i ↦ k i.succ)

private lemma tupleInf_posPart_sub {E : Type*} [AddCommGroup E] [Lattice E]
    [IsOrderedAddMonoid E] (f : ℕ → E) (d : E) :
    ∀ (m : ℕ) (k : Fin (m + 1) → ℕ),
      tupleInf (fun n ↦ (f n - d)⁺) m k = (tupleInf f m k - d)⁺
  | 0, _ => rfl
  | m + 1, k => by
    let _ : DistribLattice E := AddGroup.toDistribLattice E
    dsimp [tupleInf]
    rw [tupleInf_posPart_sub f d m (fun i ↦ k i.succ), posPart_def, posPart_def, posPart_def]
    have hsub : (f (k 0) - d) ⊓ (tupleInf f m (fun i ↦ k i.succ) - d) =
        (f (k 0) ⊓ tupleInf f m (fun i ↦ k i.succ)) - d :=
      le_antisymm
        (le_sub_iff_add_le.mpr (le_inf
          ((add_le_add_left (inf_le_left : (f (k 0) - d) ⊓
            (tupleInf f m (fun i ↦ k i.succ) - d) ≤ f (k 0) - d) d).trans_eq
              (sub_add_cancel _ d))
          ((add_le_add_left (inf_le_right : (f (k 0) - d) ⊓
            (tupleInf f m (fun i ↦ k i.succ) - d) ≤ tupleInf f m (fun i ↦ k i.succ) - d)
              d).trans_eq (sub_add_cancel _ d))))
        (le_inf (sub_le_sub_right inf_le_left d) (sub_le_sub_right inf_le_right d))
    rw [← hsub]
    exact (sup_inf_right (f (k 0) - d) (tupleInf f m (fun i ↦ k i.succ) - d) 0).symm

private lemma tupleInf_comp {E : Type*} [Lattice E] (g : ℕ → E) (ψ : ℕ → ℕ) :
    ∀ (m : ℕ) (k : Fin (m + 1) → ℕ),
      tupleInf (fun r ↦ g (ψ r)) m k = tupleInf g m (fun i ↦ ψ (k i))
  | 0, _ => rfl
  | m + 1, k => by dsimp [tupleInf]; rw [tupleInf_comp g ψ m (fun i ↦ k i.succ)]

private lemma inf_tupleInf_eq {E : Type*} [Lattice E] (a : E) (g : ℕ → E) :
    ∀ (m : ℕ) (k : Fin (m + 1) → ℕ),
      a ⊓ tupleInf g m k = tupleInf (fun r ↦ a ⊓ g r) m k
  | 0, _ => rfl
  | m + 1, k => by
    dsimp [tupleInf]
    rw [← inf_tupleInf_eq a g m (fun i ↦ k i.succ)]
    exact le_antisymm
      (le_inf (le_inf inf_le_left (inf_le_right.trans inf_le_left))
        (le_inf inf_le_left (inf_le_right.trans inf_le_right)))
      (le_inf (inf_le_left.trans inf_le_left)
        (le_inf (inf_le_left.trans inf_le_right) (inf_le_right.trans inf_le_right)))

private lemma inf_finset_sum_le {E : Type*} [AddCommGroup E] [Lattice E] [IsOrderedAddMonoid E]
    {x : E} (hx : 0 ≤ x) {s : Finset ℕ} {f : ℕ → E} (hf : ∀ j ∈ s, 0 ≤ f j) :
    x ⊓ ∑ j ∈ s, f j ≤ ∑ j ∈ s, x ⊓ f j := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [inf_eq_right.mpr hx]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    have hs0 : 0 ≤ ∑ j ∈ s, f j := Finset.sum_nonneg fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)
    exact (BanachLattice.inf_add_le_add_inf hx (hf a (Finset.mem_insert_self a s)) hs0).trans
      (add_le_add_right (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)) _)

private lemma inf_nsmul_le_nsmul_inf {E : Type*} [AddCommGroup E] [Lattice E]
    [IsOrderedAddMonoid E] {x y : E} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    ∀ c : ℕ, x ⊓ (c • y) ≤ c • (x ⊓ y)
  | 0 => by simp [inf_eq_right.mpr hx]
  | c + 1 => by
    rw [succ_nsmul, succ_nsmul]
    exact (BanachLattice.inf_add_le_add_inf hx (nsmul_nonneg hy c) hy).trans
      (add_le_add_left (inf_nsmul_le_nsmul_inf hx hy c) _)

/-- In a normed ordered lattice group with order-continuous norm, every order-bounded pairwise
disjoint sequence in the positive cone converges in norm to `0`. -/
theorem tendsto_norm_of_pairwise_disjoint_bddAbove_of_hasOrderContinuousNorm
    {F : Type*} [NormedAddCommGroup F] [Lattice F] [IsOrderedAddMonoid F]
    [HasOrderContinuousNorm F] {d : ℕ → F}
    (hdisj : ∀ m n, m ≠ n → VectorLattice.Disjoint (d m) (d n))
    (hbdd : ∃ u : F, ∀ n, 0 ≤ d n ∧ d n ≤ u) :
    Tendsto (fun n ↦ ‖d n‖) atTop (𝓝 0) := by
  obtain ⟨u, hdu⟩ := hbdd
  have hu0 : 0 ≤ u := (hdu 0).1.trans (hdu 0).2
  let s : ℕ → F := fun n ↦ ∑ k ∈ Finset.range n, d k
  have hs_props := sum_eq_le_of_pairwise_disjoint_nonneg hu0 hdu hdisj
  have hs_mono : Monotone s := monotone_nat_of_le_succ fun n ↦ by
    dsimp [s]; rw [Finset.sum_range_succ]; exact le_add_of_nonneg_right (hdu n).1
  have hs_bdd : BddAbove (range s) := ⟨u, by rintro _ ⟨n, rfl⟩; exact (hs_props n).2.2⟩
  obtain ⟨v, hv⟩ := tendsto_of_monotone_bddAbove_of_hasOrderContinuousNorm hs_mono hs_bdd
  have hdiff : Tendsto (fun n ↦ ‖s (n + 1) - s n‖) atTop (𝓝 0) := by
    simpa [sub_self] using ((hv.comp (tendsto_add_atTop_nat 1)).sub hv).norm
  refine hdiff.congr fun n ↦ ?_
  dsimp [s]; rw [Finset.sum_range_succ, add_sub_cancel_left]

/-- **Disjoint-sequence characterization of order-continuous norm**: a real Banach lattice `F` has
order-continuous norm if and only if every order-bounded pairwise disjoint sequence in the positive
cone of `F` is norm-null. -/
theorem hasOrderContinuousNorm_iff_forall_disjoint_bddAbove
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [Lattice F]
    [IsOrderedAddMonoid F] [PosSMulMono ℝ F] [HasSolidNorm F] [CompleteSpace F] :
    HasOrderContinuousNorm F ↔
      ∀ d : ℕ → F, (∀ m n, m ≠ n → VectorLattice.Disjoint (d m) (d n)) →
        (∃ u : F, ∀ n, 0 ≤ d n ∧ d n ≤ u) → Tendsto (fun n ↦ ‖d n‖) atTop (𝓝 0) := by
  refine ⟨fun _ d hdisj hbdd ↦
    tendsto_norm_of_pairwise_disjoint_bddAbove_of_hasOrderContinuousNorm hdisj hbdd, fun hdisj ↦ ?_⟩
  refine hasOrderContinuousNorm_of_forall_monotone_bddAbove fun x hx_mono hx0 hx_bdd ↦ ?_
  obtain ⟨u, hu_mem⟩ := hx_bdd
  have hxu : ∀ n, x n ≤ u := fun n ↦ hu_mem ⟨n, rfl⟩
  have hu0 : 0 ≤ u := (hx0 0).trans (hxu 0)
  suffices hcauchy : CauchySeq x from CompleteSpace.complete hcauchy
  by_contra hnc
  rw [Metric.cauchySeq_iff] at hnc
  push Not at hnc
  obtain ⟨ε, hε, hjump_raw⟩ := hnc
  have hstep : ∀ N : ℕ, ∃ M > N, ε / 2 ≤ ‖x M - x N‖ := fun N ↦ by
    obtain ⟨a, haN, b, hbN, hab⟩ := hjump_raw N
    rw [dist_eq_norm] at hab
    have htri : ε ≤ ‖x a - x N‖ + ‖x b - x N‖ := calc
      ε ≤ ‖x a - x b‖ := hab
      _ = ‖(x a - x N) - (x b - x N)‖ := by rw [sub_sub_sub_cancel_right]
      _ ≤ ‖x a - x N‖ + ‖x b - x N‖ := norm_sub_le _ _
    by_cases ha_big : ε / 2 ≤ ‖x a - x N‖
    · refine ⟨a + 1, by omega, ha_big.trans ?_⟩
      exact norm_le_norm_of_nonneg_of_le (sub_nonneg.mpr (hx_mono haN))
        (sub_le_sub_right (hx_mono (Nat.le_succ a)) (x N))
    · refine ⟨b + 1, by omega, (by linarith : ε / 2 ≤ ‖x b - x N‖).trans ?_⟩
      exact norm_le_norm_of_nonneg_of_le (sub_nonneg.mpr (hx_mono hbN))
        (sub_le_sub_right (hx_mono (Nat.le_succ b)) (x N))
  choose nxt hnxt_gt hnxt_norm using hstep
  let φ : ℕ → ℕ := Nat.rec 0 fun _ prev ↦ nxt prev
  let ε₀ : ℝ := ε / 2
  have hε₀ : 0 < ε₀ := half_pos hε
  let z : ℕ → F := fun n ↦ u - x (φ n)
  have hz0 : ∀ n, 0 ≤ z n := fun n ↦ sub_nonneg.mpr (hxu (φ n))
  have hzu : ∀ n, z n ≤ u := fun n ↦ sub_le_self u (hx0 (φ n))
  have hz_anti : Antitone z := antitone_nat_of_succ_le fun n ↦
    sub_le_sub_left (hx_mono (hnxt_gt (φ n)).le) u
  have hz_jump : ∀ n, ε₀ ≤ ‖z n - z (n + 1)‖ := fun n ↦ by
    have heq : z n - z (n + 1) = x (nxt (φ n)) - x (φ n) := by dsimp [z, φ]; abel
    rw [heq]; exact hnxt_norm (φ n)
  let γ : ℝ := ε₀ / (2 * ‖u‖ + 2)
  have hγ : 0 < γ := div_pos hε₀ (by positivity)
  have hγu : γ * ‖u‖ < ε₀ / 2 := by
    dsimp [γ]
    rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity : (0 : ℝ) < 2 * ‖u‖ + 2)]
    nlinarith [norm_nonneg u]
  let v : ℕ → F := fun n ↦ (z n - (1 + γ) • z (n + 1))⁺
  have hv_bounds : ∀ n, 0 ≤ v n ∧ v n ≤ u := fun n ↦
    ⟨posPart_nonneg _, sup_le ((sub_le_self (z n)
      (smul_nonneg (by positivity) (hz0 (n + 1)))).trans (hzu n)) hu0⟩
  have hv_norm : ∀ n, ε₀ / 2 ≤ ‖v n‖ := fun n ↦ by
    have hle : z n - z (n + 1) ≤ v n + γ • u := by
      have h1 : z n - z (n + 1) = (z n - (1 + γ) • z (n + 1)) + γ • z (n + 1) := by
        rw [add_smul, one_smul]; abel
      rw [h1]; exact add_le_add (le_posPart _) (smul_le_smul_of_nonneg_left (hzu (n + 1)) hγ.le)
    have hnorm := norm_le_norm_of_nonneg_of_le (sub_nonneg.mpr (hz_anti (Nat.le_succ n))) hle
    have htri : ‖v n + γ • u‖ ≤ ‖v n‖ + γ * ‖u‖ :=
      (norm_add_le _ _).trans_eq (by rw [norm_smul, Real.norm_of_nonneg hγ.le])
    linarith [hz_jump n]
  have hv_tuple : ∀ (m : ℕ) (k : Fin (m + 1) → ℕ), StrictMono k →
      tupleInf v m k ≤ ((1 + γ)⁻¹ ^ m) • z (k 0) := by
    intro m
    induction m with
    | zero =>
      intro k _; dsimp [tupleInf]; rw [pow_zero, one_smul]
      exact sup_le (sub_le_self (z (k 0)) (smul_nonneg (by positivity) (hz0 (k 0 + 1)))) (hz0 (k 0))
    | succ m ih =>
      intro k hk; dsimp [tupleInf]
      let k' : Fin (m + 1) → ℕ := fun i ↦ k i.succ
      have hk' : StrictMono k' := fun i j hij ↦ hk (Fin.succ_lt_succ_iff.mpr hij)
      have h01 : k 0 + 1 ≤ k 1 := hk (Fin.zero_lt_one)
      have htail : tupleInf v m k' ≤ ((1 + γ)⁻¹ ^ m) • z (k 0 + 1) :=
        (ih k' hk').trans (smul_le_smul_of_nonneg_left (hz_anti h01) (by positivity))
      let b' : F := ((1 + γ)⁻¹ ^ m) • z (k 0 + 1)
      have hb'0 : 0 ≤ b' := smul_nonneg (by positivity) (hz0 (k 0 + 1))
      have hv0_eq : v (k 0) = (z (k 0) - ((1 + γ) ^ (m + 1)) • b')⁺ := by
        dsimp [v, b']
        rw [smul_smul, pow_succ', mul_assoc, ← mul_pow,
          mul_inv_cancel₀ (by positivity : 1 + γ ≠ 0), one_pow, mul_one]
      calc v (k 0) ⊓ tupleInf v m k' ≤ v (k 0) ⊓ b' := inf_le_inf_left _ htail
        _ = (z (k 0) - ((1 + γ) ^ (m + 1)) • b')⁺ ⊓ b' := by rw [hv0_eq]
        _ ≤ (((1 + γ) ^ (m + 1))⁻¹) • z (k 0) :=
            posPart_sub_smul_inf_le (hz0 (k 0)) hb'0 (by positivity)
        _ = ((1 + γ)⁻¹ ^ (m + 1)) • z (k 0) := by rw [inv_pow]
  have hpow_lim : Tendsto (fun m : ℕ ↦ ((1 + γ)⁻¹ ^ m) * ‖u‖) atTop (𝓝 0) := by
    have hlt1 : (1 + γ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith)
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) hlt1).mul_const ‖u‖
  obtain ⟨m₀, hm₀'⟩ := eventually_atTop.mp ((tendsto_order.mp hpow_lim).2 (ε₀ / 4) (by positivity))
  have hm₀ : ((1 + γ)⁻¹ ^ m₀) * ‖u‖ < ε₀ / 4 := hm₀' m₀ le_rfl
  let c₀ : ℝ := (1 + γ)⁻¹ ^ m₀
  let w₀ : ℕ → F := fun n ↦ (v n - c₀ • u)⁺
  have hw₀_bounds : ∀ n, 0 ≤ w₀ n ∧ w₀ n ≤ u := fun n ↦
    ⟨posPart_nonneg _, sup_le ((sub_le_self _ (smul_nonneg (by positivity) hu0)).trans
      (hv_bounds n).2) hu0⟩
  have hw₀_norm : ∀ n, ε₀ / 4 ≤ ‖w₀ n‖ := fun n ↦ by
    have hle : v n ≤ w₀ n + c₀ • u := sub_le_iff_le_add.mp (le_posPart _)
    have hnorm := norm_le_norm_of_nonneg_of_le (hv_bounds n).1 hle
    have htri : ‖w₀ n + c₀ • u‖ ≤ ‖w₀ n‖ + c₀ * ‖u‖ :=
      (norm_add_le _ _).trans_eq (by rw [norm_smul, Real.norm_of_nonneg (by positivity)])
    linarith [hv_norm n, hm₀]
  have hw₀_tuple : ∀ k : Fin (m₀ + 1) → ℕ, StrictMono k → tupleInf w₀ m₀ k = 0 := fun k hk ↦ by
    rw [tupleInf_posPart_sub v (c₀ • u) m₀ k]
    have hle : tupleInf v m₀ k ≤ c₀ • u :=
      (hv_tuple m₀ k hk).trans (smul_le_smul_of_nonneg_left (hzu (k 0)) (by positivity))
    exact posPart_eq_zero.mpr (sub_nonpos.mpr hle)
  have hind : ∀ (m : ℕ) (η : ℝ), 0 < η → ∀ w : ℕ → F,
      (∀ n, 0 ≤ w n ∧ w n ≤ u) → (∀ n, η ≤ ‖w n‖) →
      (∀ k : Fin (m + 1) → ℕ, StrictMono k → tupleInf w m k = 0) → False := by
    intro m
    induction m with
    | zero =>
      intro η hη w _ hwnorm hwtup
      have h0 : w 0 = 0 := hwtup (fun _ ↦ 0) fun i j hij ↦ (lt_irrefl 0 (by omega)).elim
      have hn : η ≤ 0 := by simpa [h0] using hwnorm 0
      linarith
    | succ m ih =>
      intro η hη w hw_bounds hw_norm hw_tup
      by_cases hall_null : ∀ j : ℕ, Tendsto (fun n ↦ ‖w j ⊓ w n‖) atTop (𝓝 0)
      · let δ : ℝ := η / (4 * (‖u‖ + 1))
        have hδ : 0 < δ := div_pos hη (by positivity)
        let Cnat : ℕ → ℕ := fun k ↦ Nat.ceil (δ⁻¹ * (2 : ℝ) ^ k) + 1
        let C : ℕ → ℝ := fun k ↦ (Cnat k : ℝ)
        have hCpos : ∀ k, 0 < C k := fun k ↦ by dsimp [C, Cnat]; positivity
        have hCge : ∀ k, δ⁻¹ * (2 : ℝ) ^ k ≤ C k := fun k ↦ by
          dsimp [C, Cnat]; push_cast; linarith [Nat.le_ceil (δ⁻¹ * (2 : ℝ) ^ k)]
        have hpick : ∀ (k : ℕ) (s : Finset ℕ), ∃ N : ℕ, (∀ j ∈ s, j < N) ∧
            C k * (∑ j ∈ s, ‖w j ⊓ w N‖) < η / 4 := fun k s ↦ by
          have hlim : Tendsto (fun N ↦ C k * (∑ j ∈ s, ‖w j ⊓ w N‖)) atTop (𝓝 0) := by
            have hsum : Tendsto (fun N ↦ ∑ j ∈ s, ‖w j ⊓ w N‖) atTop (𝓝 0) := by
              classical
              induction s using Finset.induction_on with
              | empty => simp
              | insert a s ha ihs =>
                simp_rw [Finset.sum_insert ha]
                simpa using (hall_null a).add ihs
            simpa using hsum.const_mul (C k)
          obtain ⟨N₁, hN₁⟩ :=
            eventually_atTop.mp ((tendsto_order.mp hlim).2 (η / 4) (by positivity))
          let N₀ : ℕ := s.sup id + 1
          refine ⟨max N₁ N₀, fun j hj ↦ ?_, hN₁ (max N₁ N₀) (le_max_left _ _)⟩
          have hle : j ≤ s.sup id := Finset.le_sup (f := id) hj
          exact lt_of_lt_of_le (by dsimp [N₀]; omega) (le_max_right N₁ N₀)
        let stepPair : ℕ → ℕ × Finset ℕ :=
          Nat.rec (0, ∅) fun k prev ↦
            (Classical.choose (hpick (k + 1) (insert prev.1 prev.2)), insert prev.1 prev.2)
        let idx : ℕ → ℕ := fun k ↦ (stepPair k).1
        have hpair_set : ∀ k, (stepPair k).2 = Finset.image idx (Finset.range k) := fun k ↦ by
          induction k with
          | zero => rfl
          | succ k ihk =>
            change insert (idx k) (stepPair k).2 = Finset.image idx (Finset.range (k + 1))
            rw [ihk, Finset.range_add_one, Finset.image_insert]
        have hidx_strict : StrictMono idx := strictMono_nat_of_lt_succ fun k ↦ by
          have hspec := (Classical.choose_spec (hpick (k + 1) (insert (idx k) (stepPair k).2))).1
          exact hspec (idx k) (Finset.mem_insert_self _ _)
        have hidx_small : ∀ k, C k * (∑ j ∈ Finset.range k, ‖w (idx j) ⊓ w (idx k)‖) < η / 4 := by
          intro k; rcases k with _ | k
          · simp only [Finset.range_zero, Finset.sum_empty, mul_zero]; positivity
          · have hspec := (Classical.choose_spec (hpick (k + 1) (insert (idx k) (stepPair k).2))).2
            have heq_set : insert (idx k) (stepPair k).2 =
                Finset.image idx (Finset.range (k + 1)) := by
              rw [hpair_set k, Finset.range_add_one, Finset.image_insert]
            have hidx_succ : idx (k + 1) =
                Classical.choose (hpick (k + 1) (insert (idx k) (stepPair k).2)) := rfl
            rw [← hidx_succ] at hspec
            rw [heq_set, Finset.sum_image (fun a _ b _ hab ↦ hidx_strict.injective hab)] at hspec
            exact hspec
        let y : ℕ → F := fun k ↦ w (idx k)
        have hy0 : ∀ k, 0 ≤ y k := fun k ↦ (hw_bounds (idx k)).1
        have hyM : ∀ k, ‖y k‖ ≤ ‖u‖ := fun k ↦
          norm_le_norm_of_nonneg_of_le (hy0 k) (hw_bounds (idx k)).2
        obtain ⟨ht, hd_bounds, hd_disj, _, hd_upper⟩ :=
          exists_disjointify_seq hy0 (norm_nonneg u) hyM hδ hCpos hCge
        let t : ℕ → F := fun n ↦ ∑' k : ℕ, ((1 / 2 : ℝ) ^ (n + 1 + k)) • y (n + 1 + k)
        let d : ℕ → F := fun k ↦ (y k - C k • (∑ j ∈ Finset.range k, y j) - δ • t k)⁺
        have hd_norm : ∀ k, η / 2 ≤ ‖d k‖ := fun k ↦ by
          let A : F := C k • (∑ j ∈ Finset.range k, y j)
          have hA0 : 0 ≤ A := smul_nonneg (hCpos k).le (Finset.sum_nonneg fun j _ ↦ hy0 j)
          have hy_split : y k = (y k - A)⁺ + (y k ⊓ A) := by
            have h1 : y k - (y k ⊓ A) = (y k - A)⁺ := by
              rw [sub_inf, sub_self, sup_comm, posPart_def]
            rw [← h1, sub_add_cancel]
          have hinf_le : y k ⊓ A ≤ C k • ∑ j ∈ Finset.range k, (y k ⊓ y j) := by
            dsimp [A, C]; rw [Nat.cast_smul_eq_nsmul, Nat.cast_smul_eq_nsmul]
            exact (inf_nsmul_le_nsmul_inf (hy0 k)
              (Finset.sum_nonneg fun j _ ↦ hy0 j) (Cnat k)).trans
              (nsmul_le_nsmul_right (inf_finset_sum_le (hy0 k) fun j _ ↦ hy0 j) (Cnat k))
          have hinf_norm : ‖y k ⊓ A‖ < η / 4 := by
            have h1 : ‖y k ⊓ A‖ ≤ ‖C k • ∑ j ∈ Finset.range k, (y k ⊓ y j)‖ :=
              norm_le_norm_of_nonneg_of_le (le_inf (hy0 k) hA0) hinf_le
            have h2 : ‖C k • ∑ j ∈ Finset.range k, (y k ⊓ y j)‖ ≤
                C k * ∑ j ∈ Finset.range k, ‖y j ⊓ y k‖ := by
              rw [norm_smul, Real.norm_of_nonneg (hCpos k).le]
              refine mul_le_mul_of_nonneg_left ?_ (hCpos k).le
              exact (norm_sum_le _ _).trans_eq
                (Finset.sum_congr rfl fun j _ ↦ by rw [inf_comm])
            exact (h1.trans h2).trans_lt (hidx_small k)
          have hpos_norm : 3 * η / 4 ≤ ‖(y k - A)⁺‖ := by
            have htri : ‖y k‖ ≤ ‖(y k - A)⁺‖ + ‖y k ⊓ A‖ := by
              conv_lhs => rw [hy_split]
              exact norm_add_le _ _
            linarith [hw_norm (idx k)]
          have htail_norm : ‖δ • t k‖ < η / 4 := by
            rw [norm_smul, Real.norm_of_nonneg hδ.le]
            have h1 : δ * ‖t k‖ ≤ δ * ‖u‖ := mul_le_mul_of_nonneg_left (ht k).2 hδ.le
            have h2 : δ * ‖u‖ < η / 4 := by
              dsimp [δ]
              rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity : (0 : ℝ) < 4 * (‖u‖ + 1))]
              nlinarith [norm_nonneg u]
            exact h1.trans_lt h2
          have hup : ‖(y k - A)⁺‖ ≤ ‖d k‖ + ‖δ • t k‖ :=
            (norm_le_norm_of_nonneg_of_le (posPart_nonneg _) (hd_upper k)).trans (norm_add_le _ _)
          linarith
        have hd_null := hdisj d hd_disj
          ⟨u, fun k ↦ ⟨(hd_bounds k).1, (hd_bounds k).2.trans (hw_bounds (idx k)).2⟩⟩
        have hge : η / 2 ≤ 0 := ge_of_tendsto' hd_null hd_norm
        linarith
      · push Not at hall_null
        obtain ⟨n₀, hn₀⟩ := hall_null
        rw [Metric.tendsto_nhds] at hn₀
        push Not at hn₀
        obtain ⟨η', hη', hfreq⟩ := hn₀
        have hfreq' : ∃ᶠ M in atTop, η' ≤ ‖w n₀ ⊓ w M‖ := by
          rw [Filter.Frequently]
          intro hev
          refine hfreq (hev.mono fun M hM ↦ ?_)
          change ¬ η' ≤ dist ‖w n₀ ⊓ w M‖ 0
          rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)]
          exact hM
        have hstep_sub : ∀ N : ℕ, ∃ M > max N n₀, η' ≤ ‖w n₀ ⊓ w M‖ := fun N ↦ by
          obtain ⟨M, hM, hdist⟩ := Filter.frequently_atTop.mp hfreq' (max N n₀ + 1)
          exact ⟨M, by omega, hdist⟩
        choose nxtM hnxtM_gt hnxtM_norm using hstep_sub
        let ψ : ℕ → ℕ := Nat.rec (nxtM 0) fun _ prev ↦ nxtM prev
        have hψ_gt_n₀ : ∀ r, n₀ < ψ r := fun r ↦ by
          cases r with
          | zero => exact lt_of_le_of_lt (le_max_right 0 n₀) (hnxtM_gt 0)
          | succ r => exact lt_of_le_of_lt (le_max_right (ψ r) n₀) (hnxtM_gt (ψ r))
        have hψ_strict : StrictMono ψ := strictMono_nat_of_lt_succ fun r ↦
          lt_of_le_of_lt (le_max_left (ψ r) n₀) (hnxtM_gt (ψ r))
        have hψ_norm : ∀ r, η' ≤ ‖w n₀ ⊓ w (ψ r)‖ := fun r ↦ by
          cases r with
          | zero => exact hnxtM_norm 0
          | succ r => exact hnxtM_norm (ψ r)
        let w' : ℕ → F := fun r ↦ w n₀ ⊓ w (ψ r)
        refine ih η' hη' w'
          (fun r ↦ ⟨le_inf (hw_bounds n₀).1 (hw_bounds (ψ r)).1,
            inf_le_left.trans (hw_bounds n₀).2⟩)
          hψ_norm fun k hk ↦ ?_
        rw [← inf_tupleInf_eq (w n₀) (fun r ↦ w (ψ r)) m k]
        let k_ext : Fin (m + 2) → ℕ := Fin.cons n₀ (fun i ↦ ψ (k i))
        have hk_ext : StrictMono k_ext := by
          intro i j hij
          induction i using Fin.cases with
          | zero =>
            induction j using Fin.cases with
            | zero => exact (lt_irrefl 0 hij).elim
            | succ j' => exact hψ_gt_n₀ (k j')
          | succ i' =>
            induction j using Fin.cases with
            | zero => exact (Fin.not_lt_zero i'.succ hij).elim
            | succ j' => exact hψ_strict (hk (Fin.succ_lt_succ_iff.mp hij))
        have htup0 := hw_tup k_ext hk_ext
        rw [tupleInf_comp w ψ m k]
        simpa [tupleInf, k_ext] using htup0
  exact hind m₀ (ε₀ / 4) (by positivity) w₀ hw₀_bounds hw₀_norm hw₀_tuple

end DisjointOrderContinuity

namespace NormedSpace
open _root_.NormedSpace

section OrderContinuousLwc

variable {F : Type*} [NormedAddCommGroup F] [Lattice F] [IsOrderedAddMonoid F] [HasSolidNorm F]

/-- In a normed lattice with order-continuous norm, every order interval `Set.Icc a b` is an
`Lwc`-set. -/
theorem isLwcSet_Icc_of_hasOrderContinuousNorm [HasOrderContinuousNorm F] (a b : F) :
    IsLwcSet (Icc a b) := by
  rw [isLwcSet_iff_nonneg]
  intro d hd0 hd hdisj
  refine tendsto_norm_of_pairwise_disjoint_bddAbove_of_hasOrderContinuousNorm hdisj
    ⟨|a| + |b|, fun n ↦ ⟨hd0 n, ?_⟩⟩
  obtain ⟨x, ⟨hax, hxb⟩, hdx⟩ := hd n
  have hxabs : |x| ≤ |a| + |b| := sup_le
    (hxb.trans ((le_abs_self b).trans (le_add_of_nonneg_left (abs_nonneg a))))
    ((neg_le_neg hax).trans ((le_abs_self (-a)).trans
      ((abs_neg a).le.trans (le_add_of_nonneg_right (abs_nonneg b)))))
  exact (abs_of_nonneg (hd0 n)).symm.trans_le (hdx.trans hxabs)

/-- In a normed lattice with order-continuous norm, every relatively norm-compact subset is an
`Lwc`-set. -/
theorem isLwcSet_of_isCompact_closure_of_hasOrderContinuousNorm [HasOrderContinuousNorm F]
    {A : Set F} (hA : IsCompact (_root_.closure A)) : IsLwcSet A := by
  rcases A.eq_empty_or_nonempty with rfl | hAne
  · exact isLwcSet_empty
  rw [isLwcSet_iff_nonneg]
  intro d hd0 hd hdisj
  rw [Metric.tendsto_nhds]
  intro ε hε
  have htb : TotallyBounded A := hA.totallyBounded.subset subset_closure
  obtain ⟨t, ht_cov⟩ : ∃ t : Finset F, A ⊆ ⋃ z ∈ t, Metric.ball z (ε / 2) := by
    classical
    obtain ⟨s, hsfin, hcov⟩ := Metric.totallyBounded_iff.mp htb (ε / 2) (half_pos hε)
    exact ⟨hsfin.toFinset, by simpa using hcov⟩
  let u : F := ∑ z ∈ t, |z|
  have hu0 : 0 ≤ u := Finset.sum_nonneg fun z _ ↦ abs_nonneg z
  have hbound : ∀ n, ∃ r : F, 0 ≤ r ∧ ‖r‖ < ε / 2 ∧ d n ≤ u + r := fun n ↦ by
    obtain ⟨x, hxA, hdx⟩ := hd n
    obtain ⟨z, hzt, hxz⟩ := mem_iUnion₂.mp (ht_cov hxA)
    rw [mem_ball, dist_eq_norm] at hxz
    have hzu : |z| ≤ u := Finset.single_le_sum (fun w _ ↦ abs_nonneg w) hzt
    have hx_le : |x| ≤ u + |x - z| := by
      have h1 := abs_add_le z (x - z)
      rw [add_sub_cancel] at h1
      exact h1.trans (add_le_add_left hzu _)
    exact ⟨|x - z|, abs_nonneg _, (norm_abs_eq_norm _).trans_lt hxz,
      (abs_of_nonneg (hd0 n)).symm.trans_le (hdx.trans hx_le)⟩
  choose r hr0 hrnorm hdle using hbound
  let c : ℕ → F := fun n ↦ d n ⊓ u
  have hsplit := fun n ↦ riesz_split_le_add (hd0 n) hu0 (hr0 n) (hdle n)
  have hc_disj : ∀ m n, m ≠ n → VectorLattice.Disjoint (c m) (c n) := fun m n hmn ↦
    VectorLattice.disjoint_of_abs_le_left
      ((abs_of_nonneg (hsplit m).1).trans_le (inf_le_left.trans (le_abs_self _)))
      (VectorLattice.disjoint_of_abs_le_right
        ((abs_of_nonneg (hsplit n).1).trans_le (inf_le_left.trans (le_abs_self _))) (hdisj m n hmn))
  have hclim := Metric.tendsto_nhds.mp
    (tendsto_norm_of_pairwise_disjoint_bddAbove_of_hasOrderContinuousNorm hc_disj
      ⟨u, fun n ↦ ⟨(hsplit n).1, (hsplit n).2.1⟩⟩)
    (ε / 2) (half_pos hε)
  refine hclim.mono fun n hn ↦ ?_
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] at hn ⊢
  have vrem : ‖d n - c n‖ < ε / 2 :=
    (norm_le_norm_of_nonneg_of_le (hsplit n).2.2.1 (hsplit n).2.2.2.1).trans_lt (hrnorm n)
  calc ‖d n‖ = ‖c n + (d n - c n)‖ := congrArg norm (hsplit n).2.2.2.2
    _ ≤ ‖c n‖ + ‖d n - c n‖ := norm_add_le _ _
    _ < ε / 2 + ε / 2 := add_lt_add hn vrem
    _ = ε := add_halves ε

/-- In a normed lattice with order-continuous norm, every singleton `{x}` is an `Lwc`-set. -/
theorem isLwcSet_singleton_of_hasOrderContinuousNorm [HasOrderContinuousNorm F] (x : F) :
    IsLwcSet ({x} : Set F) :=
  (isLwcSet_Icc_of_hasOrderContinuousNorm x x).subset (singleton_subset_iff.mpr ⟨le_rfl, le_rfl⟩)

end OrderContinuousLwc

/-! ### The Order-Continuous Ideal $F^a$ (`PaperLib.NormedSpace.orderContinuousPart`) -/

section OrderContinuousPart

variable (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F] [Lattice F]
  [IsOrderedAddMonoid F] [PosSMulMono ℝ F] [HasSolidNorm F]

omit [NormedSpace ℝ F] [IsOrderedAddMonoid F] [PosSMulMono ℝ F] [HasSolidNorm F] in
private lemma singleton_lwc_iff {x : F} :
    IsLwcSet ({x} : Set F) ↔
      ∀ d : ℕ → F, (∀ m n, m ≠ n → VectorLattice.Disjoint (d m) (d n)) →
        (∀ n, |d n| ≤ |x|) → Tendsto (fun n ↦ ‖d n‖) atTop (𝓝 0) := by
  constructor
  · intro hx d hdisj hdle; exact hx d (fun n ↦ ⟨x, rfl, hdle n⟩) hdisj
  · intro hx d hd hdisj
    refine hx d hdisj fun n ↦ ?_
    obtain ⟨_, rfl, hle⟩ := hd n; exact hle

/-- The *order-continuous part* $F^a$ of a normed Riesz space `F`: the closed order ideal of all
elements `x : F` such that every pairwise disjoint sequence `(d_n)` with `|d_n| ≤ |x|` is
norm-null. -/
@[expose]
def orderContinuousPart : Submodule ℝ F where
  carrier := {x : F | ∀ d : ℕ → F, (∀ m n, m ≠ n → VectorLattice.Disjoint (d m) (d n)) →
    (∀ n, |d n| ≤ |x|) → Tendsto (fun n ↦ ‖d n‖) atTop (𝓝 0)}
  zero_mem' := fun d hdisj hd ↦ isLwcSet_singleton_zero d (fun n ↦ ⟨0, rfl, hd n⟩) hdisj
  add_mem' {x y} hx hy := by
    have hx' : IsLwcSet ({x} : Set F) := fun d hd hdisj ↦ hx d hdisj fun n ↦ by
      obtain ⟨_, rfl, hle⟩ := hd n; exact hle
    have hy' : IsLwcSet ({y} : Set F) := fun d hd hdisj ↦ hy d hdisj fun n ↦ by
      obtain ⟨_, rfl, hle⟩ := hd n; exact hle
    have hxy := (hx'.add hy').subset
      (singleton_subset_iff.mpr (Set.mem_add.mpr ⟨x, rfl, y, rfl, rfl⟩))
    exact fun d hdisj hd ↦ hxy d (fun n ↦ ⟨x + y, rfl, hd n⟩) hdisj
  smul_mem' c {x} hx := by
    have hx' : IsLwcSet ({x} : Set F) := fun d hd hdisj ↦ hx d hdisj fun n ↦ by
      obtain ⟨_, rfl, hle⟩ := hd n; exact hle
    have hcx := (hx'.smul c).subset
      (singleton_subset_iff.mpr (Set.mem_smul_set.mpr ⟨x, rfl, rfl⟩))
    exact fun d hdisj hd ↦ hcx d (fun n ↦ ⟨c • x, rfl, hd n⟩) hdisj

variable {F}

/-- Characterization of membership in `PaperLib.NormedSpace.orderContinuousPart F`. -/
@[grind =]
theorem mem_orderContinuousPart_iff {x : F} :
    x ∈ orderContinuousPart F ↔
      ∀ d : ℕ → F, (∀ m n, m ≠ n → VectorLattice.Disjoint (d m) (d n)) →
        (∀ n, |d n| ≤ |x|) → Tendsto (fun n ↦ ‖d n‖) atTop (𝓝 0) :=
  Iff.rfl

/-- A singleton `{x}` is an `Lwc`-set if and only if `x ∈ orderContinuousPart F`. -/
theorem isLwcSet_singleton_iff_mem_orderContinuousPart {x : F} :
    IsLwcSet ({x} : Set F) ↔ x ∈ orderContinuousPart F :=
  singleton_lwc_iff F

/-- Every `Lwc`-set is contained in `orderContinuousPart F`. -/
theorem IsLwcSet.subset_orderContinuousPart {A : Set F} (hA : IsLwcSet A) :
    A ⊆ (orderContinuousPart F : Set F) := fun _ hx ↦
  isLwcSet_singleton_iff_mem_orderContinuousPart.mp (hA.subset (singleton_subset_iff.mpr hx))

/-- `orderContinuousPart F` is an order ideal (`VectorLattice.IsOrderIdeal`). -/
theorem isOrderIdeal_orderContinuousPart :
    VectorLattice.IsOrderIdeal (orderContinuousPart F) :=
  fun _ _ hxy hy d hdisj hd ↦ hy d hdisj fun n ↦ (hd n).trans hxy

/-- `orderContinuousPart F` is norm-closed in `F`. -/
theorem isClosed_orderContinuousPart : IsClosed (orderContinuousPart F : Set F) := by
  rw [← closure_subset_iff_isClosed]
  intro x hx d hdisj hd
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨y, hy, hxy⟩ := Metric.mem_closure_iff.mp hx (ε / 2) (half_pos hε)
  rw [dist_eq_norm] at hxy
  have hx_le : |x| ≤ |y| + |x - y| := by
    have h1 := abs_add_le y (x - y)
    rwa [add_sub_cancel] at h1
  let u : ℕ → F := fun n ↦ |d n| ⊓ |y|
  have hsplit := fun n ↦ riesz_split_le_add (abs_nonneg (d n)) (abs_nonneg y)
    (abs_nonneg (x - y)) ((hd n).trans hx_le)
  have hu_disj : ∀ m n, m ≠ n → VectorLattice.Disjoint (u m) (u n) := fun m n hmn ↦
    VectorLattice.disjoint_of_abs_le_left ((abs_of_nonneg (hsplit m).1).trans_le inf_le_left)
      (VectorLattice.disjoint_of_abs_le_right ((abs_of_nonneg (hsplit n).1).trans_le inf_le_left)
        (hdisj m n hmn))
  have hulim := Metric.tendsto_nhds.mp
    (hy u hu_disj fun n ↦ (abs_of_nonneg (hsplit n).1).trans_le (hsplit n).2.1)
    (ε / 2) (half_pos hε)
  refine hulim.mono fun n hn ↦ ?_
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] at hn ⊢
  have vrem : ‖|d n| - u n‖ < ε / 2 :=
    ((norm_le_norm_of_nonneg_of_le (hsplit n).2.2.1 (hsplit n).2.2.2.1).trans_eq
      (norm_abs_eq_norm _)).trans_lt hxy
  calc ‖d n‖ = ‖|d n|‖ := (norm_abs_eq_norm (d n)).symm
    _ = ‖u n + (|d n| - u n)‖ := congrArg norm (hsplit n).2.2.2.2
    _ ≤ ‖u n‖ + ‖|d n| - u n‖ := norm_add_le _ _
    _ < ε / 2 + ε / 2 := add_lt_add hn vrem
    _ = ε := add_halves ε

/-- Completeness instance on `orderContinuousPart F` inherited as a closed subspace of `F`. -/
instance instCompleteSpaceOrderContinuousPart [CompleteSpace F] :
    CompleteSpace (orderContinuousPart F) :=
  isClosed_orderContinuousPart.completeSpace_coe

/-- Sublattice `Lattice` structure on `orderContinuousPart F`. -/
@[expose, instance_reducible]
def latticeOrderContinuousPart : Lattice (orderContinuousPart F) :=
  Subtype.lattice
    (fun _ _ hx hy ↦ isOrderIdeal_orderContinuousPart.sup_mem hx hy)
    (fun _ _ hx hy ↦ isOrderIdeal_orderContinuousPart.inf_mem hx hy)

/-- Canonical `Lattice` instance on `orderContinuousPart F`. -/
instance instLatticeOrderContinuousPart : Lattice (orderContinuousPart F) :=
  latticeOrderContinuousPart

/-- Nonnegative scalar monotonicity on `orderContinuousPart F`. -/
instance instPosSMulMonoOrderContinuousPart : PosSMulMono ℝ (orderContinuousPart F) :=
  PosSMulMono.lift Subtype.val .rfl (fun _ _ ↦ rfl)

/-- Solid-norm instance on `orderContinuousPart F`. -/
instance instHasSolidNormOrderContinuousPart : HasSolidNorm (orderContinuousPart F) where
  solid x y h := by
    change ‖x.val‖ ≤ ‖y.val‖
    refine HasSolidNorm.solid ?_
    have hcoe (z : orderContinuousPart F) : |z.val| = (|z| : orderContinuousPart F).val := rfl
    rw [hcoe x, hcoe y]
    exact h

/-- `orderContinuousPart F` of a real Banach lattice `F` is a Banach lattice with order-continuous
norm. -/
theorem hasOrderContinuousNorm_orderContinuousPart [CompleteSpace F] :
    HasOrderContinuousNorm (orderContinuousPart F) := by
  rw [hasOrderContinuousNorm_iff_forall_disjoint_bddAbove]
  intro d hdisj ⟨u, hdu⟩
  have hdF_disj : ∀ m n, m ≠ n → VectorLattice.Disjoint (d m).val (d n).val := fun m n hmn ↦
    congrArg Subtype.val (hdisj m n hmn)
  have hdF_le : ∀ n, |(d n).val| ≤ |u.val| := fun n ↦ by
    have h1 : (d n).val ≤ u.val := (hdu n).2
    have h0 : 0 ≤ (d n).val := (hdu n).1
    exact (abs_of_nonneg h0).trans_le (h1.trans (le_abs_self u.val))
  exact u.property (fun n ↦ (d n).val) hdF_disj hdF_le

/-- Canonical `HasOrderContinuousNorm` instance on `orderContinuousPart F`. -/
instance instHasOrderContinuousNormOrderContinuousPart [CompleteSpace F] :
    HasOrderContinuousNorm (orderContinuousPart F) :=
  hasOrderContinuousNorm_orderContinuousPart

/-- Monotone-sequence characterization of membership in `orderContinuousPart F`. -/
theorem mem_orderContinuousPart_iff_forall_monotone [CompleteSpace F] {x : F} :
    x ∈ orderContinuousPart F ↔
      ∀ y : ℕ → F, Monotone y → (∀ n, 0 ≤ y n ∧ y n ≤ |x|) →
        ∃ u : F, Tendsto y atTop (𝓝 u) := by
  constructor
  · intro hx y hy_mono hy_bounds
    have hx_abs : |x| ∈ orderContinuousPart F := isOrderIdeal_orderContinuousPart.abs_mem hx
    let y' : ℕ → orderContinuousPart F := fun n ↦
      ⟨y n, isOrderIdeal_orderContinuousPart.mem_of_nonneg_of_le (hy_bounds n).1
        (hy_bounds n).2 hx_abs⟩
    have hy'_mono : Monotone y' := fun m n hmn ↦ hy_mono hmn
    have hy'_bdd : BddAbove (range y') :=
      ⟨⟨|x|, hx_abs⟩, by rintro _ ⟨n, rfl⟩; exact (hy_bounds n).2⟩
    obtain ⟨u', hu'⟩ := tendsto_of_monotone_bddAbove_of_hasOrderContinuousNorm hy'_mono hy'_bdd
    exact ⟨u'.val, (continuous_subtypeVal.tendsto u').comp hu'⟩
  · intro hmono d hdisj hd
    have hnorm : (fun n ↦ ‖d n‖) = fun n ↦ ‖|d n|‖ := funext fun n ↦ (norm_abs_eq_norm (d n)).symm
    rw [hnorm]
    let a : ℕ → F := fun n ↦ |d n|
    have ha_disj : ∀ m n, m ≠ n → VectorLattice.Disjoint (a m) (a n) := fun m n hmn ↦
      VectorLattice.disjoint_abs_left.mpr (VectorLattice.disjoint_abs_right.mpr (hdisj m n hmn))
    have hs_props := sum_eq_le_of_pairwise_disjoint_nonneg (abs_nonneg x)
      (fun n ↦ ⟨abs_nonneg (d n), hd n⟩) ha_disj
    let s : ℕ → F := fun n ↦ ∑ k ∈ Finset.range n, a k
    have hs_mono : Monotone s := monotone_nat_of_le_succ fun n ↦ by
      dsimp [s]; rw [Finset.sum_range_succ]; exact le_add_of_nonneg_right (abs_nonneg _)
    obtain ⟨u, hu⟩ := hmono s hs_mono fun n ↦ ⟨(hs_props n).1, (hs_props n).2.2⟩
    have hdiff : Tendsto (fun n ↦ ‖s (n + 1) - s n‖) atTop (𝓝 0) := by
      simpa [sub_self] using ((hu.comp (tendsto_add_atTop_nat 1)).sub hu).norm
    refine hdiff.congr fun n ↦ ?_
    dsimp [s]; rw [Finset.sum_range_succ, add_sub_cancel_left]

/-- Antitone-sequence norm-convergence characterization of membership in
`orderContinuousPart F`. -/
theorem mem_orderContinuousPart_iff_forall_antitone [CompleteSpace F] {x : F} :
    x ∈ orderContinuousPart F ↔
      ∀ y : ℕ → F, Antitone y → (∀ n, 0 ≤ y n ∧ y n ≤ |x|) →
        ∃ u : F, Tendsto y atTop (𝓝 u) := by
  rw [mem_orderContinuousPart_iff_forall_monotone]
  constructor
  · intro hmono y hy_anti hy_bounds
    obtain ⟨v, hv⟩ := hmono (fun n ↦ |x| - y n)
      (fun m n hmn ↦ sub_le_sub_left (hy_anti hmn) |x|)
      (fun n ↦ ⟨sub_nonneg.mpr (hy_bounds n).2, sub_le_self |x| (hy_bounds n).1⟩)
    exact ⟨|x| - v, (tendsto_const_nhds.sub hv).congr fun n ↦ sub_sub_cancel |x| (y n)⟩
  · intro hanti y hy_mono hy_bounds
    obtain ⟨v, hv⟩ := hanti (fun n ↦ |x| - y n)
      (fun m n hmn ↦ sub_le_sub_left (hy_mono hmn) |x|)
      (fun n ↦ ⟨sub_nonneg.mpr (hy_bounds n).2, sub_le_self |x| (hy_bounds n).1⟩)
    exact ⟨|x| - v, (tendsto_const_nhds.sub hv).congr fun n ↦ sub_sub_cancel |x| (y n)⟩

/-- For any `x ∈ orderContinuousPart F` in a real Banach lattice `F`, every antitone sequence
`y : ℕ → F` with `y_n ≤ |x|` and `IsGLB (Set.range y) 0` converges in norm to `0`. -/
theorem tendsto_norm_of_mem_orderContinuousPart_of_antitone_isGLB [CompleteSpace F]
    {x : F} (hx : x ∈ orderContinuousPart F) {y : ℕ → F} (hy_anti : Antitone y)
    (hy_le : ∀ n, y n ≤ |x|) (hglb : IsGLB (range y) 0) :
    Tendsto (fun n ↦ ‖y n‖) atTop (𝓝 0) := by
  have hy0 : ∀ n, 0 ≤ y n := fun n ↦ hglb.1 ⟨n, rfl⟩
  obtain ⟨u, hu⟩ := mem_orderContinuousPart_iff_forall_antitone.mp hx y hy_anti
    fun n ↦ ⟨hy0 n, hy_le n⟩
  have hulim_glb : IsGLB (range y) u := isGLB_of_tendsto_atTop hy_anti hu
  obtain rfl : u = 0 := hulim_glb.unique hglb
  simpa using hu.norm

/-- In a Dedekind complete real Banach lattice `F`, `x ∈ orderContinuousPart F` if and only if
every antitone sequence `y : ℕ → F` with `y_n ≤ |x|` and `IsGLB (Set.range y) 0` is norm-null. -/
theorem mem_orderContinuousPart_iff_antitone_isGLB
    {F' : Type*} [NormedAddCommGroup F'] [NormedSpace ℝ F'] [ConditionallyCompleteLattice F']
    [IsOrderedAddMonoid F'] [PosSMulMono ℝ F'] [HasSolidNorm F'] [CompleteSpace F'] {x : F'} :
    x ∈ orderContinuousPart F' ↔
      ∀ y : ℕ → F', Antitone y → (∀ n, y n ≤ |x|) → IsGLB (range y) 0 →
        Tendsto (fun n ↦ ‖y n‖) atTop (𝓝 0) := by
  refine ⟨fun hx y hy_anti hy_le hglb ↦
      tendsto_norm_of_mem_orderContinuousPart_of_antitone_isGLB hx hy_anti hy_le hglb,
    fun hglb_null ↦ ?_⟩
  intro d hdisj hd
  have hnorm : (fun n ↦ ‖d n‖) = fun n ↦ ‖|d n|‖ := funext fun n ↦ (norm_abs_eq_norm (d n)).symm
  rw [hnorm]
  let a : ℕ → F' := fun n ↦ |d n|
  have ha_disj : ∀ m n, m ≠ n → VectorLattice.Disjoint (a m) (a n) := fun m n hmn ↦
    VectorLattice.disjoint_abs_left.mpr (VectorLattice.disjoint_abs_right.mpr (hdisj m n hmn))
  have hs_props := sum_eq_le_of_pairwise_disjoint_nonneg (abs_nonneg x)
    (fun n ↦ ⟨abs_nonneg (d n), hd n⟩) ha_disj
  let S : Set F' := range fun n : ℕ ↦ ∑ k ∈ Finset.range n, a k
  have hSne : S.Nonempty := range_nonempty _
  have hSbdd : BddAbove S := ⟨|x|, by rintro _ ⟨n, rfl⟩; exact (hs_props n).2.2⟩
  have hlub : IsLUB S (sSup S) := isLUB_csSup hSne hSbdd
  let y : ℕ → F' := fun n ↦ sSup S - ∑ k ∈ Finset.range n, a k
  have hy_anti : Antitone y := antitone_nat_of_succ_le fun n ↦ by
    dsimp [y]; rw [Finset.sum_range_succ]
    exact sub_le_sub_left (le_add_of_nonneg_right (abs_nonneg _)) (sSup S)
  have hy_le : ∀ n, y n ≤ |x| := fun n ↦
    (sub_le_self (sSup S) (hs_props n).1).trans (hlub.2 fun _ ⟨m, hm⟩ ↦ hm ▸ (hs_props m).2.2)
  have hy_glb : IsGLB (range y) 0 := by
    refine ⟨by rintro _ ⟨n, rfl⟩; exact sub_nonneg.mpr (hlub.1 ⟨n, rfl⟩), fun b hb ↦ ?_⟩
    have hsup_le : sSup S ≤ sSup S - b := hlub.2 <| by
      rintro _ ⟨n, rfl⟩
      have hbn : b ≤ sSup S - ∑ k ∈ Finset.range n, a k := hb ⟨n, rfl⟩
      exact le_sub_comm.mp hbn
    exact sub_nonpos.mp (by simpa using sub_le_sub_left hsup_le (sSup S))
  have hylim := hglb_null y hy_anti hy_le hy_glb
  refine squeeze_zero (fun n ↦ norm_nonneg _) (fun n ↦ ?_) hylim
  have han_le : a n ≤ y n := by
    have hsucc : (∑ k ∈ Finset.range n, a k) + a n ≤ sSup S := by
      rw [← Finset.sum_range_succ]; exact hlub.1 ⟨n + 1, rfl⟩
    exact le_sub_iff_add_le'.mpr hsucc
  exact norm_le_norm_of_nonneg_of_le (abs_nonneg _) han_le

end OrderContinuousPart

/-! ### Section 3: Meyer-Nieberg Weak Compactness of Bounded Lwc-Sets -/

section MeyerNieberg

private lemma abs_sub_inf_sup_neg_le_posPart {G : Type*} [AddCommGroup G] [Lattice G]
    [IsOrderedAddMonoid G] (x u : G) : |x - ((x ⊓ u) ⊔ (-u))| ≤ (|x| - u)⁺ := by
  refine sup_le ?_ ?_
  · calc x - ((x ⊓ u) ⊔ (-u)) ≤ x - (x ⊓ u) := sub_le_sub_left le_sup_left x
      _ = (x - u)⁺ := by rw [sub_inf, sub_self, sup_comm, posPart_def]
      _ ≤ (|x| - u)⁺ := sup_le_sup_right (sub_le_sub_right (le_abs_self x) u) 0
  · rw [neg_sub]
    calc ((x ⊓ u) ⊔ (-u)) - x ≤ (x ⊔ (-u)) - x :=
          sub_le_sub_right (sup_le_sup_right inf_le_left (-u)) x
      _ ≤ (-x - u)⁺ := sub_le_iff_le_add.mpr (sup_le
          (le_add_of_nonneg_left (posPart_nonneg _))
          (by
            have h1 : -x - u ≤ (-x - u)⁺ := le_posPart _
            calc -u = (-x - u) + x := by abel
              _ ≤ (-x - u)⁺ + x := add_le_add_left h1 x))
      _ ≤ (|x| - u)⁺ := sup_le_sup_right (sub_le_sub_right (neg_le_abs x) u) 0

/-- **Meyer-Nieberg's Theorem**: every norm-bounded `Lwc`-subset `A` of a real Banach lattice `F`
has weakly compact closure (`IsCompact (closure (toWeakSpace ℝ F '' A))`). -/
theorem IsLwcSet.isCompact_closure_toWeakSpace_of_isBounded
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [Lattice F]
    [IsOrderedAddMonoid F] [PosSMulMono ℝ F] [HasSolidNorm F] [CompleteSpace F]
    {A : Set F} (hA : IsLwcSet A) (hbdd : Bornology.IsBounded A) :
    IsCompact (_root_.closure (toWeakSpace ℝ F '' A)) := by
  rcases A.eq_empty_or_nonempty with rfl | _
  · simp
  obtain ⟨M₀, hM₀⟩ := isBounded_iff_forall_norm_le.mp hbdd
  let M : ℝ := max M₀ 0
  have hM : 0 ≤ M := le_max_right M₀ 0
  have hAM : ∀ x ∈ A, ‖x‖ ≤ M := fun x hx ↦ (hM₀ x hx).trans (le_max_left M₀ 0)
  let E := orderContinuousPart F
  have hAE : A ⊆ (E : Set F) := hA.subset_orderContinuousPart
  have hex_u : ∀ ε > 0, ∃ u : E, 0 ≤ u ∧ ∀ x ∈ A, ‖(|x| - u.val)⁺‖ ≤ ε := by
    intro ε hε
    by_contra hno
    push Not at hno
    let δ : ℝ := ε / (2 * M + 2)
    have hδ : 0 < δ := div_pos hε (by positivity)
    let C : ℕ → ℝ := fun n ↦ (Nat.ceil (δ⁻¹ * (2 : ℝ) ^ n) : ℝ) + 1
    have hCpos : ∀ n, 0 < C n := fun n ↦ by dsimp [C]; positivity
    have hCge : ∀ n, δ⁻¹ * (2 : ℝ) ^ n ≤ C n := fun n ↦ by
      dsimp [C]; linarith [Nat.le_ceil (δ⁻¹ * (2 : ℝ) ^ n)]
    have hstep : ∀ (n : ℕ) (s : {s : E // 0 ≤ s}), ∃ x ∈ A, ε < ‖(|x| - (C n • s.val).val)⁺‖ :=
      fun n s ↦ hno (C n • s.val) (smul_nonneg (hCpos n).le s.property)
    let nxt : ∀ (n : ℕ) (s : {s : E // 0 ≤ s}), F := fun n s ↦ Classical.choose (hstep n s)
    have hnxt_mem : ∀ n s, nxt n s ∈ A := fun n s ↦ (Classical.choose_spec (hstep n s)).1
    have hnxt_norm : ∀ n s, ε < ‖(|nxt n s| - (C n • s.val).val)⁺‖ :=
      fun n s ↦ (Classical.choose_spec (hstep n s)).2
    let state : ℕ → {s : E // 0 ≤ s} := Nat.rec ⟨0, le_rfl⟩ fun n prev ↦
      ⟨prev.val + ⟨|nxt n prev|, isOrderIdeal_orderContinuousPart.abs_mem
        (hAE (hnxt_mem n prev))⟩, add_nonneg prev.property (abs_nonneg _)⟩
    let x : ℕ → F := fun n ↦ nxt n (state n)
    have hstate_sum : ∀ n, ((state n).val : F) = ∑ j ∈ Finset.range n, |x j| := fun n ↦ by
      induction n with
      | zero => simp [state]
      | succ n ih =>
        change ((state n).val : F) + |x n| = _
        rw [ih, Finset.sum_range_succ]
    let y : ℕ → F := fun n ↦ |x n|
    have hy0 : ∀ n, 0 ≤ y n := fun n ↦ abs_nonneg (x n)
    have hyM : ∀ n, ‖y n‖ ≤ M := fun n ↦ (norm_abs_eq_norm _).trans_le (hAM _ (hnxt_mem n _))
    obtain ⟨ht, hd_bounds, hd_disj, _, hd_upper⟩ :=
      exists_disjointify_seq hy0 hM hyM hδ hCpos hCge
    let t : ℕ → F := fun n ↦ ∑' k : ℕ, ((1 / 2 : ℝ) ^ (n + 1 + k)) • y (n + 1 + k)
    let d : ℕ → F := fun n ↦ (y n - C n • (∑ j ∈ Finset.range n, y j) - δ • t n)⁺
    have hdA : ∀ n, d n ∈ LatticeOrderedAddCommGroup.solidClosure A := fun n ↦
      ⟨x n, hnxt_mem n _, (abs_of_nonneg (hd_bounds n).1).trans_le (hd_bounds n).2⟩
    have hd_big : ∀ n, ε / 2 ≤ ‖d n‖ := fun n ↦ by
      have h1 : ε < ‖(y n - C n • (∑ j ∈ Finset.range n, y j))⁺‖ := by
        simpa [y, x, hstate_sum n] using hnxt_norm n (state n)
      have h2 : ‖(y n - C n • (∑ j ∈ Finset.range n, y j))⁺‖ ≤ ‖d n‖ + δ * M := by
        have hu := (norm_le_norm_of_nonneg_of_le (posPart_nonneg _) (hd_upper n)).trans
          (norm_add_le _ _)
        rw [norm_smul, Real.norm_of_nonneg hδ.le] at hu
        exact hu.trans (add_le_add_right (mul_le_mul_of_nonneg_left (ht n).2 hδ.le) _)
      have hδM : δ * M < ε / 2 := by
        dsimp [δ]
        rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity : (0 : ℝ) < 2 * M + 2)]
        linarith
      linarith
    have hge : ε / 2 ≤ 0 := ge_of_tendsto' (hA d hdA hd_disj) hd_big
    linarith
  refine TauCeti.isCompact_closure_toWeakSpace_of_forall_exists_isCompact fun ε hε ↦ ?_
  obtain ⟨u, hu0, hu_approx⟩ := hex_u ε hε
  let K : Set F := Subtype.val '' (Icc (-u) u : Set E)
  have hK_cpt : IsCompact (toWeakSpace ℝ F '' K) := by
    have himg : toWeakSpace ℝ F '' K =
        WeakSpace.map E.subtypeL '' (toWeakSpace ℝ E '' Icc (-u) u) := by
      ext w; simp only [K, mem_image]
      constructor
      · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩; exact ⟨toWeakSpace ℝ E z, ⟨z, hz, rfl⟩, rfl⟩
      · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩; exact ⟨z.val, ⟨z, hz, rfl⟩, rfl⟩
    rw [himg]
    exact (isCompact_toWeakSpace_Icc_of_hasOrderContinuousNorm (-u) u).image
      (WeakSpace.map E.subtypeL).continuous
  refine ⟨K, hK_cpt, fun x hxA ↦ ?_⟩
  let xE : E := ⟨x, hAE hxA⟩
  let yE : E := (xE ⊓ u) ⊔ (-u)
  have hyE_mem : yE ∈ Icc (-u) u := ⟨le_sup_right, sup_le inf_le_right (neg_le_self hu0)⟩
  refine ⟨yE.val, ⟨yE, hyE_mem, rfl⟩, ?_⟩
  have hy_val : yE.val = (x ⊓ u.val) ⊔ (-u.val) := rfl
  rw [hy_val, ← norm_abs_eq_norm]
  exact (norm_le_norm_of_nonneg_of_le (abs_nonneg _)
    (abs_sub_inf_sup_neg_le_posPart x u.val)).trans (hu_approx x hxA)

end MeyerNieberg

end NormedSpace

namespace ContinuousLinearMap
open _root_.ContinuousLinearMap

/-- Every `Lwc`-operator into a real Banach lattice is weakly compact (maps bounded sets to
relatively weakly compact sets). -/
theorem IsLwcOp.isCompact_closure_toWeakSpace_image_of_isBounded
    {X F : Type*} [SeminormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [Lattice F]
    [IsOrderedAddMonoid F] [PosSMulMono ℝ F] [HasSolidNorm F] [CompleteSpace F]
    {T : X →L[ℝ] F} (hT : IsLwcOp T) {S : Set X} (hS : Bornology.IsBounded S) :
    IsCompact (_root_.closure (toWeakSpace ℝ F '' (T '' S))) :=
  (hT.image_isBounded hS).isCompact_closure_toWeakSpace_of_isBounded
    (T.lipschitzWith.isBounded_image hS)

end ContinuousLinearMap

namespace Prod
open _root_.Prod

/-- Scoped direct-product solid-norm instance on `E × F` (`‖(x, y)‖ = max ‖x‖ ‖y‖`; activate via
`open scoped PaperLib.Prod`). -/
scoped instance instHasSolidNorm {E F : Type*} [NormedAddCommGroup E] [Lattice E] [HasSolidNorm E]
    [NormedAddCommGroup F] [Lattice F] [HasSolidNorm F] : HasSolidNorm (E × F) where
  solid x y h := by
    change max ‖x.1‖ ‖x.2‖ ≤ max ‖y.1‖ ‖y.2‖
    exact max_le_max (HasSolidNorm.solid h.1) (HasSolidNorm.solid h.2)

end Prod

end PaperLib

end
