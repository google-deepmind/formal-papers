module

public import Mathlib.Probability.Distributions.Bernoulli
public import Mathlib.Probability.Moments.Variance

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Probability.Independence.Basic
import TauCeti.Probability.Concentration.EfronStein

/-!
# Discrete Strict-Grid Burke Stationarity and Efron–Stein Variance Bound

Standard Lean axioms formalization of the discrete strict binary-weight grid longest increasing
subsequence (`ProbabilityTheory.gridLIS`, `ProbabilityTheory.boxGridLIS`), the exact 8-state
Burke stationarity property for strict diagonal-step growth (`ProbabilityTheory.burkeBoolCell`,
`ProbabilityTheory.burkeBoolRow`, `ProbabilityTheory.statGridAux`), its stationary expectation
formula, the discrete exit-point upper bound (`ProbabilityTheory.statGridAux_coarsened_exit_le`),
the weight-difference Lipschitz bound, and the Efron–Stein variance inequality `Var ≤ E` on
independent binary grids (`ProbabilityTheory.variance_boxGridLIS_bool_le`,
`ProbabilityTheory.variance_boxGridLIS_iIndepFun_le`).

## Main declarations

- `ProbabilityTheory.IsGridChain`, `ProbabilityTheory.gridLIS`, `ProbabilityTheory.boxGridLIS`,
  `ProbabilityTheory.boxGridLIS_eq_sup_chain`,
  `ProbabilityTheory.exists_isGridChain_boxGridLIS_of_le_one`,
  `ProbabilityTheory.boxGridLIS_le_add_sum_sub`,
  `ProbabilityTheory.boxGridLIS_le_add_one_of_update`,
  `ProbabilityTheory.burkeBoolCell`, `ProbabilityTheory.measurePreserving_burkeBoolCell`,
  `ProbabilityTheory.burkeEdgeProb`, `ProbabilityTheory.burkeWeightProb`,
  `ProbabilityTheory.burkeProb_balance`, `ProbabilityTheory.burkeBoolRow`,
  `ProbabilityTheory.measurePreserving_burkeBoolRow`, `ProbabilityTheory.statGridAux`,
  `ProbabilityTheory.topHorEdge`, `ProbabilityTheory.hasLaw_topHorEdge_statGridAux`,
  `ProbabilityTheory.integral_statGridAux_eq`, `ProbabilityTheory.integral_statGridAux_burke_eq`,
  `ProbabilityTheory.statGridAux_exit_le`, `ProbabilityTheory.statGridAux_coarsened_exit_le`,
  `ProbabilityTheory.variance_boxGridLIS_bool_le`,
  `ProbabilityTheory.variance_boxGridLIS_iIndepFun_le`.
-/

public section

open MeasureTheory ProbabilityTheory

open scoped unitInterval NNReal

namespace ProbabilityTheory

/-! ### Strict Grid Chains and Dynamic Programming LIS -/

section GridLIS

/-- A finite subset `S : Finset (ℕ × ℕ)` is a strict grid chain if every two distinct points of
`S` are strictly ordered in both coordinates simultaneously. -/
def IsGridChain (S : Finset (ℕ × ℕ)) : Prop :=
  ∀ p ∈ S, ∀ q ∈ S, p ≠ q → (p.1 < q.1 ∧ p.2 < q.2) ∨ (q.1 < p.1 ∧ q.2 < p.2)

/-- Unapplied definitional equality for `IsGridChain`. -/
theorem isGridChain_def :
    IsGridChain = fun S : Finset (ℕ × ℕ) ↦
      ∀ p ∈ S, ∀ q ∈ S, p ≠ q → (p.1 < q.1 ∧ p.2 < q.2) ∨ (q.1 < p.1 ∧ q.2 < p.2) := by
  funext S; exact IsGridChain.eq_def S

/-- Characterization of `IsGridChain S` by strict coordinatewise comparability. -/
theorem isGridChain_iff (S : Finset (ℕ × ℕ)) :
    IsGridChain S ↔
      ∀ p ∈ S, ∀ q ∈ S, p ≠ q → (p.1 < q.1 ∧ p.2 < q.2) ∨ (q.1 < p.1 ∧ q.2 < p.2) := by
  rw [IsGridChain.eq_def]

/-- Decidability of `IsGridChain` on finite subsets of `ℕ × ℕ`. -/
instance instDecidablePredIsGridChain : DecidablePred IsGridChain := fun S ↦
  decidable_of_iff
    (∀ p ∈ S, ∀ q ∈ S, p ≠ q → (p.1 < q.1 ∧ p.2 < q.2) ∨ (q.1 < p.1 ∧ q.2 < p.2))
    (isGridChain_iff S).symm

/-- The empty finset is a strict grid chain. -/
@[simp]
theorem isGridChain_empty : IsGridChain ∅ := by rw [isGridChain_iff]; intro _ hp; simp at hp

/-- Any singleton finset is a strict grid chain. -/
@[simp]
theorem isGridChain_singleton (p : ℕ × ℕ) : IsGridChain {p} := by
  rw [isGridChain_iff]; intro a ha b hb hab
  simp only [Finset.mem_singleton] at ha hb; exact (hab (ha.trans hb.symm)).elim

/-- Subsets of a strict grid chain are strict grid chains. -/
theorem IsGridChain.subset {S T : Finset (ℕ × ℕ)} (hST : S ⊆ T) (hT : IsGridChain T) :
    IsGridChain S := by
  rw [isGridChain_iff] at hT ⊢; exact fun _ hp _ hq hpq ↦ hT _ (hST hp) _ (hST hq) hpq

/-- Adjoining a point strictly above every point of a strict grid chain preserves `IsGridChain`. -/
theorem isGridChain_insert_of_lt {S : Finset (ℕ × ℕ)} {p : ℕ × ℕ} (hS : IsGridChain S)
    (hp : ∀ q ∈ S, q.1 < p.1 ∧ q.2 < p.2) : IsGridChain (insert p S) := by
  rw [isGridChain_iff] at hS ⊢; intro a ha b hb hab
  rcases Finset.mem_insert.mp ha with rfl | haS <;>
    rcases Finset.mem_insert.mp hb with rfl | hbS
  · exact (hab rfl).elim
  · exact Or.inr (hp b hbS)
  · exact Or.inl (hp a haS)
  · exact hS a haS b hbS hab

private lemma isGridChain_image_add {S : Finset (ℕ × ℕ)} (i₀ j₀ : ℕ) :
    IsGridChain (S.image fun p : ℕ × ℕ ↦ (i₀ + p.1, j₀ + p.2)) ↔ IsGridChain S := by
  simp only [isGridChain_iff, Finset.mem_image, forall_exists_index, and_imp,
    forall_apply_eq_imp_iff₂, ne_eq, Prod.mk.injEq]
  constructor <;> intro h p hp q hq hpq
  · have hne : ¬(i₀ + p.1 = i₀ + q.1 ∧ j₀ + p.2 = j₀ + q.2) := fun ⟨h1, h2⟩ ↦
      hpq (Prod.ext (by omega) (by omega))
    rcases h p hp q hq hne with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> [left; right] <;> omega
  · rcases h p hp q hq (fun heq ↦ hpq ⟨by rw [heq], by rw [heq]⟩) with
      ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> [left; right] <;> omega

/-- Dynamic-programming maximum weight of a strict grid chain on `[0, m) × [0, n)` with site
weights `W`. -/
def gridLIS (W : ℕ → ℕ → ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | _, 0 => 0
  | i + 1, j + 1 =>
      max (gridLIS W i (j + 1)) (max (gridLIS W (i + 1) j) (gridLIS W i j + W i j))

/-- Base equation for `gridLIS` when the first dimension is zero. -/
@[simp]
theorem gridLIS_zero_left (W : ℕ → ℕ → ℕ) (n : ℕ) : gridLIS W 0 n = 0 := by rw [gridLIS.eq_1]

/-- Base equation for `gridLIS` when the second dimension is zero. -/
@[simp]
theorem gridLIS_zero_right (W : ℕ → ℕ → ℕ) (m : ℕ) : gridLIS W m 0 = 0 := by
  cases m with
  | zero => rw [gridLIS.eq_1]
  | succ k => rw [gridLIS.eq_2 _ _ k.succ_ne_zero]

/-- Dynamic-programming recurrence for `gridLIS` on positive dimensions. -/
@[simp]
theorem gridLIS_succ_succ (W : ℕ → ℕ → ℕ) (i j : ℕ) :
    gridLIS W (i + 1) (j + 1) =
      max (gridLIS W i (j + 1)) (max (gridLIS W (i + 1) j) (gridLIS W i j + W i j)) := by
  rw [gridLIS.eq_3]

private def chainSup (W : ℕ → ℕ → ℕ) (A B : Finset ℕ) : ℕ :=
  ((A ×ˢ B).powerset.filter IsGridChain).sup (fun S ↦ ∑ p ∈ S, W p.1 p.2)

private lemma chainSup_le_iff {W : ℕ → ℕ → ℕ} {A B : Finset ℕ} {k : ℕ} :
    chainSup W A B ≤ k ↔ ∀ S ⊆ A ×ˢ B, IsGridChain S → ∑ p ∈ S, W p.1 p.2 ≤ k := by
  simp only [chainSup, Finset.sup_le_iff, Finset.mem_filter, Finset.mem_powerset, and_imp]

private lemma le_chainSup {W : ℕ → ℕ → ℕ} {A B : Finset ℕ} {S : Finset (ℕ × ℕ)}
    (hS : S ⊆ A ×ˢ B) (hc : IsGridChain S) : ∑ p ∈ S, W p.1 p.2 ≤ chainSup W A B :=
  Finset.le_sup (f := fun T : Finset (ℕ × ℕ) ↦ ∑ p ∈ T, W p.1 p.2)
    (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hS, hc⟩)

/-- Equivalence between the DP `gridLIS` and the supremum over strict grid chains on
`[0, m) × [0, n)`. -/
theorem gridLIS_eq_sup_chain (W : ℕ → ℕ → ℕ) (m n : ℕ) :
    gridLIS W m n =
      ((Finset.range m ×ˢ Finset.range n).powerset.filter IsGridChain).sup
        (fun S ↦ ∑ p ∈ S, W p.1 p.2) := by
  change gridLIS W m n = chainSup W (Finset.range m) (Finset.range n)
  induction m generalizing n with
  | zero =>
    rw [gridLIS_zero_left]
    exact (Nat.le_zero.mp (chainSup_le_iff.mpr fun S hS _ ↦ by
      simp [Finset.subset_empty.mp (by simpa using hS)])).symm
  | succ i ih_i => induction n with
    | zero =>
      rw [gridLIS_zero_right]
      exact (Nat.le_zero.mp (chainSup_le_iff.mpr fun S hS _ ↦ by
        simp [Finset.subset_empty.mp (by simpa using hS)])).symm
    | succ j ih_j =>
      rw [gridLIS_succ_succ, ih_i (j + 1), ih_j, ih_i j]
      refine le_antisymm ?_ ?_
      · refine max_le (chainSup_le_iff.mpr fun S hS hc ↦ le_chainSup (hS.trans
            (Finset.product_subset_product_left (Finset.range_mono (Nat.le_succ i)))) hc)
          (max_le (chainSup_le_iff.mpr fun S hS hc ↦ le_chainSup (hS.trans
            (Finset.product_subset_product_right (Finset.range_mono (Nat.le_succ j)))) hc) ?_)
        obtain ⟨S, hSm, hsup⟩ := Finset.exists_mem_eq_sup
          ((Finset.range i ×ˢ Finset.range j).powerset.filter IsGridChain)
          ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.empty_subset _),
            isGridChain_empty⟩⟩ (fun S ↦ ∑ p ∈ S, W p.1 p.2)
        simp only [Finset.mem_filter, Finset.mem_powerset] at hSm
        have hsub : insert (i, j) S ⊆ Finset.range (i + 1) ×ˢ Finset.range (j + 1) :=
          Finset.insert_subset_iff.mpr ⟨by simp, hSm.1.trans (Finset.product_subset_product
            (Finset.range_mono (Nat.le_succ i)) (Finset.range_mono (Nat.le_succ j)))⟩
        have hc' : IsGridChain (insert (i, j) S) := isGridChain_insert_of_lt hSm.2 fun q hq ↦ by
          simpa [Finset.mem_product, Finset.mem_range] using hSm.1 hq
        have hnot : (i, j) ∉ S := fun hm ↦ by
          have := hSm.1 hm; simp [Finset.mem_product, Finset.mem_range] at this
        calc chainSup W (Finset.range i) (Finset.range j) + W i j
            = ∑ p ∈ S, W p.1 p.2 + W i j := by rw [← hsup]; rfl
          _ = ∑ p ∈ insert (i, j) S, W p.1 p.2 := by rw [Finset.sum_insert hnot, add_comm]
          _ ≤ chainSup W (Finset.range (i + 1)) (Finset.range (j + 1)) := le_chainSup hsub hc'
      · rw [chainSup_le_iff]; intro S hS hc
        by_cases hij : (i, j) ∈ S
        · have hS' : S.erase (i, j) ⊆ Finset.range i ×ˢ Finset.range j := fun q hq ↦ by
            have hqS := Finset.erase_subset _ _ hq
            have hbd := Finset.mem_product.mp (hS hqS); simp only [Finset.mem_range] at hbd
            rw [isGridChain_iff] at hc
            rcases hc q hqS (i, j) hij (Finset.mem_erase.mp hq).1 with ⟨h1, h2⟩ | ⟨_, _⟩
            · exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr h1, Finset.mem_range.mpr h2⟩
            · omega
          rw [show ∑ p ∈ S, W p.1 p.2 = ∑ p ∈ S.erase (i, j), W p.1 p.2 + W i j by
            rw [add_comm, Finset.add_sum_erase S (fun p ↦ W p.1 p.2) hij]]
          exact le_max_of_le_right (le_max_of_le_right
            (Nat.add_le_add_right (le_chainSup hS' (hc.subset (Finset.erase_subset _ _))) _))
        · by_cases hrow : ∃ y, (i, y) ∈ S
          · rcases hrow with ⟨y, hy⟩
            have hybd : y < j := by
              have hbd := Finset.mem_product.mp (hS hy); simp only [Finset.mem_range] at hbd
              have hyn : y ≠ j := fun heq ↦ hij (heq ▸ hy); omega
            have hSsub : S ⊆ Finset.range (i + 1) ×ˢ Finset.range j := fun p hp ↦ by
              have hpbd := Finset.mem_product.mp (hS hp); simp only [Finset.mem_range] at hpbd
              by_cases hpi : p = (i, y)
              · subst hpi; simp [hpbd.1, hybd]
              · rw [isGridChain_iff] at hc
                rcases hc p hp (i, y) hy hpi with ⟨_, h2⟩ | ⟨_, _⟩
                · simp [hpbd.1, h2.trans hybd]
                · omega
            exact le_max_of_le_right (le_max_of_le_left (le_chainSup hSsub hc))
          · have hSsub : S ⊆ Finset.range i ×ˢ Finset.range (j + 1) := fun p hp ↦ by
              have hpbd := Finset.mem_product.mp (hS hp); simp only [Finset.mem_range] at hpbd
              have hp1 : p.1 ≠ i := fun heq ↦ hrow ⟨p.2, heq ▸ hp⟩
              exact Finset.mem_product.mpr
                ⟨Finset.mem_range.mpr (by omega), Finset.mem_range.mpr hpbd.2⟩
            exact le_max_of_le_left (le_chainSup hSsub hc)

/-- Box-restricted longest strict chain weight on `[i₀, m) × [j₀, n)`. -/
def boxGridLIS (W : ℕ → ℕ → ℕ) (i₀ m j₀ n : ℕ) : ℕ :=
  gridLIS (fun i j ↦ W (i₀ + i) (j₀ + j)) (m - i₀) (n - j₀)

/-- Definitional expansion of `boxGridLIS`. -/
theorem boxGridLIS_def (W : ℕ → ℕ → ℕ) (i₀ m j₀ n : ℕ) :
    boxGridLIS W i₀ m j₀ n = gridLIS (fun i j ↦ W (i₀ + i) (j₀ + j)) (m - i₀) (n - j₀) := by
  rw [boxGridLIS.eq_1]

/-- `boxGridLIS` vanishes when `m ≤ i₀`. -/
@[simp]
theorem boxGridLIS_eq_zero_of_le_fst {W : ℕ → ℕ → ℕ} {i₀ m j₀ n : ℕ} (hm : m ≤ i₀) :
    boxGridLIS W i₀ m j₀ n = 0 := by
  rw [boxGridLIS_def, Nat.sub_eq_zero_of_le hm, gridLIS_zero_left]

/-- `boxGridLIS` vanishes when `n ≤ j₀`. -/
@[simp]
theorem boxGridLIS_eq_zero_of_le_snd {W : ℕ → ℕ → ℕ} {i₀ m j₀ n : ℕ} (hn : n ≤ j₀) :
    boxGridLIS W i₀ m j₀ n = 0 := by
  rw [boxGridLIS_def, Nat.sub_eq_zero_of_le hn, gridLIS_zero_right]

/-- Equivalence between `boxGridLIS` and the supremum of chain weights over
`Finset.Ico i₀ m ×ˢ Finset.Ico j₀ n`. -/
theorem boxGridLIS_eq_sup_chain (W : ℕ → ℕ → ℕ) (i₀ m j₀ n : ℕ) :
    boxGridLIS W i₀ m j₀ n =
      ((Finset.Ico i₀ m ×ˢ Finset.Ico j₀ n).powerset.filter IsGridChain).sup
        (fun S ↦ ∑ p ∈ S, W p.1 p.2) := by
  by_cases hm : m ≤ i₀
  · rw [boxGridLIS_eq_zero_of_le_fst hm, Finset.Ico_eq_empty_of_le hm]
    exact (Nat.le_zero.mp (Finset.sup_le fun S hS ↦ by
      simp only [Finset.mem_filter, Finset.mem_powerset, Finset.empty_product] at hS
      simp [Finset.subset_empty.mp hS.1])).symm
  by_cases hn : n ≤ j₀
  · rw [boxGridLIS_eq_zero_of_le_snd hn, Finset.Ico_eq_empty_of_le hn]
    exact (Nat.le_zero.mp (Finset.sup_le fun S hS ↦ by
      simp only [Finset.mem_filter, Finset.mem_powerset, Finset.product_empty] at hS
      simp [Finset.subset_empty.mp hS.1])).symm
  rw [boxGridLIS_def, gridLIS_eq_sup_chain]
  refine le_antisymm (Finset.sup_le fun S hS ↦ ?_) (Finset.sup_le fun T hT ↦ ?_)
  · simp only [Finset.mem_filter, Finset.mem_powerset] at hS
    let T := S.image fun p : ℕ × ℕ ↦ (i₀ + p.1, j₀ + p.2)
    have hTsub : T ⊆ Finset.Ico i₀ m ×ˢ Finset.Ico j₀ n := fun q hq ↦ by
      rcases Finset.mem_image.mp hq with ⟨p, hp, rfl⟩
      have hbd := Finset.mem_product.mp (hS.1 hp); simp only [Finset.mem_range] at hbd
      exact Finset.mem_product.mpr
        ⟨Finset.mem_Ico.mpr ⟨by omega, by omega⟩, Finset.mem_Ico.mpr ⟨by omega, by omega⟩⟩
    have hsum : ∑ p ∈ S, W (i₀ + p.1) (j₀ + p.2) = ∑ q ∈ T, W q.1 q.2 := by
      dsimp only [T]
      rw [Finset.sum_image fun a _ b _ hab ↦ by
        rcases Prod.mk.injEq .. |>.mp hab with ⟨_, _⟩; exact Prod.ext (by omega) (by omega)]
    rw [hsum]
    exact Finset.le_sup (f := fun U ↦ ∑ p ∈ U, W p.1 p.2)
      (Finset.mem_filter.mpr
        ⟨Finset.mem_powerset.mpr hTsub, (isGridChain_image_add i₀ j₀).mpr hS.2⟩)
  · simp only [Finset.mem_filter, Finset.mem_powerset] at hT
    let S := T.image fun q : ℕ × ℕ ↦ (q.1 - i₀, q.2 - j₀)
    have hSsub : S ⊆ Finset.range (m - i₀) ×ˢ Finset.range (n - j₀) := fun p hp ↦ by
      rcases Finset.mem_image.mp hp with ⟨q, hq, rfl⟩
      have hbd := Finset.mem_product.mp (hT.1 hq); simp only [Finset.mem_Ico] at hbd
      exact Finset.mem_product.mpr
        ⟨Finset.mem_range.mpr (by omega), Finset.mem_range.mpr (by omega)⟩
    have himg : S.image (fun p : ℕ × ℕ ↦ (i₀ + p.1, j₀ + p.2)) = T := by
      ext q; simp only [S, Finset.mem_image]; constructor
      · rintro ⟨p, ⟨r, hr, rfl⟩, rfl⟩
        have hbd := Finset.mem_product.mp (hT.1 hr); simp only [Finset.mem_Ico] at hbd
        rwa [show (i₀ + (r.1 - i₀), j₀ + (r.2 - j₀)) = r by ext <;> omega]
      · intro hq; have hbd := Finset.mem_product.mp (hT.1 hq); simp only [Finset.mem_Ico] at hbd
        exact ⟨(q.1 - i₀, q.2 - j₀), ⟨q, hq, rfl⟩, by ext <;> omega⟩
    have hSc : IsGridChain S := (isGridChain_image_add i₀ j₀).mp (by rw [himg]; exact hT.2)
    have hsum : ∑ p ∈ S, W (i₀ + p.1) (j₀ + p.2) = ∑ q ∈ T, W q.1 q.2 := by
      rw [Finset.sum_image fun a ha b hb hab ↦ by
        have ha' := Finset.mem_product.mp (hT.1 ha); have hb' := Finset.mem_product.mp (hT.1 hb)
        simp only [Finset.mem_Ico] at ha' hb'
        rcases Prod.mk.injEq .. |>.mp hab with ⟨_, _⟩; exact Prod.ext (by omega) (by omega)]
      refine Finset.sum_congr rfl fun q hq ↦ ?_
      have hbd := Finset.mem_product.mp (hT.1 hq); simp only [Finset.mem_Ico] at hbd
      rw [Nat.add_sub_of_le hbd.1.1, Nat.add_sub_of_le hbd.2.1]
    rw [← hsum]; exact Finset.le_sup (f := fun U ↦ ∑ p ∈ U, W (i₀ + p.1) (j₀ + p.2))
      (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hSsub, hSc⟩)

/-- Box monotonicity of `boxGridLIS`: enlarging the rectangle never decreases `boxGridLIS`. -/
theorem boxGridLIS_mono_box (W : ℕ → ℕ → ℕ) {i₀ i₀' m m' j₀ j₀' n n' : ℕ}
    (hi₀ : i₀' ≤ i₀) (hm : m ≤ m') (hj₀ : j₀' ≤ j₀) (hn : n ≤ n') :
    boxGridLIS W i₀ m j₀ n ≤ boxGridLIS W i₀' m' j₀' n' := by
  rw [boxGridLIS_eq_sup_chain, boxGridLIS_eq_sup_chain]
  refine Finset.sup_mono fun S hS ↦ ?_
  simp only [Finset.mem_filter, Finset.mem_powerset] at hS ⊢
  exact ⟨hS.1.trans (Finset.product_subset_product
    (Finset.Ico_subset_Ico hi₀ hm) (Finset.Ico_subset_Ico hj₀ hn)), hS.2⟩

/-- Diagonal extension inequality for `boxGridLIS`. -/
theorem boxGridLIS_add_step (W : ℕ → ℕ → ℕ) {i₀ i j₀ j : ℕ} (hi : i₀ ≤ i) (hj : j₀ ≤ j) :
    boxGridLIS W i₀ i j₀ j + W i j ≤ boxGridLIS W i₀ (i + 1) j₀ (j + 1) := by
  rw [boxGridLIS_def, boxGridLIS_def, show i + 1 - i₀ = (i - i₀) + 1 by omega,
    show j + 1 - j₀ = (j - j₀) + 1 by omega, gridLIS_succ_succ,
    Nat.add_sub_of_le hi, Nat.add_sub_of_le hj]
  exact le_max_of_le_right (le_max_of_le_right le_rfl)

/-- When all site weights lie in `{0, 1}`, there exists a strict grid chain of unit-weight sites
inside `[i₀, m) × [j₀, n)` whose cardinality equals `boxGridLIS W i₀ m j₀ n`. -/
theorem exists_isGridChain_boxGridLIS_of_le_one {W : ℕ → ℕ → ℕ} (hW : ∀ i j, W i j ≤ 1)
    (i₀ m j₀ n : ℕ) :
    ∃ S ⊆ Finset.Ico i₀ m ×ˢ Finset.Ico j₀ n,
      IsGridChain S ∧ (∀ p ∈ S, W p.1 p.2 = 1) ∧ S.card = boxGridLIS W i₀ m j₀ n := by
  let F := (Finset.Ico i₀ m ×ˢ Finset.Ico j₀ n).powerset.filter IsGridChain
  obtain ⟨S, hS, hsup⟩ := Finset.exists_mem_eq_sup F
    ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.empty_subset _), isGridChain_empty⟩⟩
    (fun T ↦ ∑ p ∈ T, W p.1 p.2)
  simp only [F, Finset.mem_filter, Finset.mem_powerset] at hS
  let S' := S.filter (fun p ↦ W p.1 p.2 = 1)
  have hsum : ∑ p ∈ S, W p.1 p.2 = S'.card := by
    rw [Finset.card_eq_sum_ones]; dsimp only [S']; rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun p _ ↦ ?_; have hle := hW p.1 p.2; split_ifs <;> omega
  refine ⟨S', (Finset.filter_subset _ _).trans hS.1, hS.2.subset (Finset.filter_subset _ _),
    fun p hp ↦ (Finset.mem_filter.mp hp).2, ?_⟩
  rw [← hsum, ← hsup, boxGridLIS_eq_sup_chain]

/-- Pointwise monotonicity of `boxGridLIS` in the weight matrix `W`. -/
theorem boxGridLIS_mono_weights {W₁ W₂ : ℕ → ℕ → ℕ} (hW : ∀ i j, W₁ i j ≤ W₂ i j)
    (i₀ m j₀ n : ℕ) :
    boxGridLIS W₁ i₀ m j₀ n ≤ boxGridLIS W₂ i₀ m j₀ n := by
  rw [boxGridLIS_eq_sup_chain, boxGridLIS_eq_sup_chain]
  exact Finset.sup_le fun S hS ↦ (Finset.sum_le_sum fun p _ ↦ hW p.1 p.2).trans
    (Finset.le_sup (f := fun T ↦ ∑ p ∈ T, W₂ p.1 p.2) hS)

/-- Weight-difference Lipschitz bound for `boxGridLIS` in `ℕ`. -/
theorem boxGridLIS_le_add_sum_sub (W₁ W₂ : ℕ → ℕ → ℕ) (i₀ m j₀ n : ℕ) :
    boxGridLIS W₁ i₀ m j₀ n ≤
      boxGridLIS W₂ i₀ m j₀ n +
        ∑ i ∈ Finset.Ico i₀ m, ∑ j ∈ Finset.Ico j₀ n, (W₁ i j - W₂ i j) := by
  rw [boxGridLIS_eq_sup_chain, boxGridLIS_eq_sup_chain, ← Finset.sum_product']
  refine Finset.sup_le fun S hS ↦ ?_
  have hSsub := Finset.mem_powerset.mp (Finset.mem_filter.mp hS).1
  calc ∑ p ∈ S, W₁ p.1 p.2
      ≤ ∑ p ∈ S, (W₂ p.1 p.2 + (W₁ p.1 p.2 - W₂ p.1 p.2)) :=
        Finset.sum_le_sum fun p _ ↦ by omega
    _ = ∑ p ∈ S, W₂ p.1 p.2 + ∑ p ∈ S, (W₁ p.1 p.2 - W₂ p.1 p.2) := Finset.sum_add_distrib
    _ ≤ ((Finset.Ico i₀ m ×ˢ Finset.Ico j₀ n).powerset.filter IsGridChain).sup
          (fun T ↦ ∑ p ∈ T, W₂ p.1 p.2) +
          ∑ p ∈ Finset.Ico i₀ m ×ˢ Finset.Ico j₀ n, (W₁ p.1 p.2 - W₂ p.1 p.2) :=
        Nat.add_le_add (Finset.le_sup (f := fun T ↦ ∑ p ∈ T, W₂ p.1 p.2) hS)
          (Finset.sum_le_sum_of_subset hSsub)

/-- Changing the weight at a single site `(a, b)` by at most `1` increases `boxGridLIS` by at most
`1`. -/
theorem boxGridLIS_le_add_one_of_update {W₁ W₂ : ℕ → ℕ → ℕ} {a b : ℕ}
    (h_eq : ∀ i j, (i, j) ≠ (a, b) → W₁ i j = W₂ i j) (h_le : W₁ a b ≤ W₂ a b + 1)
    (i₀ m j₀ n : ℕ) :
    boxGridLIS W₁ i₀ m j₀ n ≤ boxGridLIS W₂ i₀ m j₀ n + 1 := by
  refine (boxGridLIS_le_add_sum_sub W₁ W₂ i₀ m j₀ n).trans (Nat.add_le_add_left ?_ _)
  calc ∑ i ∈ Finset.Ico i₀ m, ∑ j ∈ Finset.Ico j₀ n, (W₁ i j - W₂ i j)
      ≤ ∑ i ∈ Finset.Ico i₀ m, ∑ j ∈ Finset.Ico j₀ n,
          (if i = a then if j = b then 1 else 0 else 0) :=
        Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ by
          split_ifs with hi hj
          · rw [hi, hj]; omega
          · rw [h_eq i j fun h ↦ hj (congrArg Prod.snd h), Nat.sub_self]
          · rw [h_eq i j fun h ↦ hi (congrArg Prod.fst h), Nat.sub_self]
    _ ≤ 1 := by
        by_cases ha : a ∈ Finset.Ico i₀ m <;> by_cases hb : b ∈ Finset.Ico j₀ n <;> simp [ha, hb]

/-- Trivial upper bound on `boxGridLIS` by the sum of all site weights in the rectangle. -/
theorem boxGridLIS_le_sum (W : ℕ → ℕ → ℕ) (i₀ m j₀ n : ℕ) :
    boxGridLIS W i₀ m j₀ n ≤ ∑ i ∈ Finset.Ico i₀ m, ∑ j ∈ Finset.Ico j₀ n, W i j := by
  have h := boxGridLIS_le_add_sum_sub W (fun _ _ ↦ 0) i₀ m j₀ n
  have h0 : boxGridLIS (fun _ _ ↦ 0) i₀ m j₀ n = 0 := by
    rw [boxGridLIS_eq_sup_chain]; exact Nat.le_zero.mp (Finset.sup_le fun _ _ ↦ by simp)
  simpa [h0] using h

end GridLIS

/-! ### Exact 8-State Burke Cell and Row Stationary Markov Kernel -/

section BurkeKernel

private lemma measurePreserving_of_equiv {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [Countable β] [MeasurableSingletonClass β]
    (e : α ≃ β) (μ : Measure α) (ν : Measure β) (hm : Measurable e)
    (h : ∀ a : α, μ {a} = ν {e a}) : MeasurePreserving e μ ν := by
  refine ⟨hm, ?_⟩; rw [Measure.ext_iff_singleton]; intro b
  have hpre : e ⁻¹' {b} = {e.symm b} := by ext a; simp [Equiv.eq_symm_apply]
  rw [Measure.map_apply hm (MeasurableSet.singleton b), hpre, h (e.symm b), e.apply_symm_apply]

/-- Single-cell 8-state Burke transition mapping bottom edge `x.1`, left edge `x.2.1`, and
interior site weight `x.2.2` to `(top edge, right edge)`. -/
def burkeBoolCell (x : Bool × Bool × Bool) : Bool × Bool :=
  (xor (x.1 || x.2.1 || x.2.2) x.2.1, xor (x.1 || x.2.1 || x.2.2) x.1)

/-- Definitional equality for `burkeBoolCell`. -/
theorem burkeBoolCell_def :
    burkeBoolCell = fun x : Bool × Bool × Bool ↦
      (xor (x.1 || x.2.1 || x.2.2) x.2.1, xor (x.1 || x.2.1 || x.2.2) x.1) := by
  funext x; exact burkeBoolCell.eq_1 x

/-- Pointwise evaluation rule for `burkeBoolCell`. -/
@[simp]
theorem burkeBoolCell_apply (x : Bool × Bool × Bool) :
    burkeBoolCell x = (xor (x.1 || x.2.1 || x.2.2) x.2.1, xor (x.1 || x.2.1 || x.2.2) x.1) := by
  rw [burkeBoolCell.eq_1]

private lemma bernoulliMeasure_real_singleton (q : I) (b : Bool) :
    (bernoulliMeasure true false q).real {b} = if b then (q : ℝ) else 1 - (q : ℝ) := by
  cases b <;> simp

/-- Exact 8-state Burke stationarity for a single cell under the balance condition
`(1 - α) * (1 - β) * p = α * β`. -/
theorem measurePreserving_burkeBoolCell (α β p : I)
    (hp : (1 - (α : ℝ)) * (1 - (β : ℝ)) * (p : ℝ) = (α : ℝ) * (β : ℝ)) :
    MeasurePreserving burkeBoolCell
      ((bernoulliMeasure true false α).prod
        ((bernoulliMeasure true false β).prod (bernoulliMeasure true false p)))
      ((bernoulliMeasure true false α).prod (bernoulliMeasure true false β)) := by
  let μIn := (bernoulliMeasure true false α).prod
    ((bernoulliMeasure true false β).prod (bernoulliMeasure true false p))
  let μOut := (bernoulliMeasure true false α).prod (bernoulliMeasure true false β)
  have hm : Measurable burkeBoolCell := measurable_of_finite burkeBoolCell
  refine ⟨hm, ?_⟩; rw [Measure.ext_iff_singleton]; intro y
  have hreal : (μIn.map burkeBoolCell).real {y} = μOut.real {y} := by
    rw [Measure.real, Measure.map_apply hm (MeasurableSet.singleton y), ← Measure.real]
    have hset : burkeBoolCell ⁻¹' {y} = ((Finset.univ.filter fun x ↦ burkeBoolCell x = y :
        Finset (Bool × Bool × Bool)) : Set (Bool × Bool × Bool)) := by ext x; simp
    rw [hset, ← sum_measureReal_singleton, Finset.sum_filter]
    have hμIn : ∀ x : Bool × Bool × Bool, μIn.real {x} =
        (bernoulliMeasure true false α).real {x.1} * ((bernoulliMeasure true false β).real {x.2.1} *
          (bernoulliMeasure true false p).real {x.2.2}) := fun x ↦ by
      rw [← Set.singleton_prod_singleton, ← Set.singleton_prod_singleton,
        measureReal_prod_prod, measureReal_prod_prod]
    have hμOut : μOut.real {y} = (bernoulliMeasure true false α).real {y.1} *
        (bernoulliMeasure true false β).real {y.2} := by
      rw [← Set.singleton_prod_singleton, measureReal_prod_prod]
    simp_rw [hμIn, hμOut, bernoulliMeasure_real_singleton]
    rcases y with ⟨a₀, b₀⟩
    cases a₀ <;> cases b₀ <;>
      (simp [Fintype.sum_prod_type]; ring_nf at hp ⊢) <;> linarith
  rw [← ENNReal.ofReal_toReal (measure_ne_top (μIn.map burkeBoolCell) {y}),
    ← ENNReal.ofReal_toReal (measure_ne_top μOut {y}), ← Measure.real, ← Measure.real, hreal]

/-- Stationary edge probability `δ / (1 + δ) ∈ [0, 1]` attached to `δ : ℝ≥0`. -/
noncomputable def burkeEdgeProb (δ : ℝ≥0) : I :=
  ⟨(δ : ℝ) / (1 + (δ : ℝ)),
    div_nonneg δ.coe_nonneg (by linarith [δ.coe_nonneg]),
    (div_le_one (by linarith [δ.coe_nonneg])).mpr (by linarith [δ.coe_nonneg])⟩

/-- Definitional equality for `burkeEdgeProb`. -/
theorem burkeEdgeProb_def :
    burkeEdgeProb = fun δ : ℝ≥0 ↦
      (⟨(δ : ℝ) / (1 + (δ : ℝ)), div_nonneg δ.coe_nonneg (by linarith [δ.coe_nonneg]),
        (div_le_one (by linarith [δ.coe_nonneg])).mpr (by linarith [δ.coe_nonneg])⟩ : I) := by
  funext δ; exact burkeEdgeProb.eq_1 δ

/-- Real coercion of `burkeEdgeProb δ`. -/
@[simp]
theorem coe_burkeEdgeProb (δ : ℝ≥0) : (burkeEdgeProb δ : ℝ) = (δ : ℝ) / (1 + (δ : ℝ)) := by
  rw [burkeEdgeProb.eq_1]

/-- Stationary interior site probability `δ^2 ∈ [0, 1]` for `δ ∈ [0, 1]`. -/
noncomputable def burkeWeightProb (δ : I) : I :=
  ⟨(δ : ℝ) ^ 2, sq_nonneg _, (sq_le_one_iff₀ (unitInterval.nonneg δ)).mpr (unitInterval.le_one δ)⟩

/-- Definitional equality for `burkeWeightProb`. -/
theorem burkeWeightProb_def :
    burkeWeightProb = fun δ : I ↦
      (⟨(δ : ℝ) ^ 2, sq_nonneg _,
        (sq_le_one_iff₀ (unitInterval.nonneg δ)).mpr (unitInterval.le_one δ)⟩ : I) := by
  funext δ; exact burkeWeightProb.eq_1 δ

/-- Real coercion of `burkeWeightProb δ`. -/
@[simp]
theorem coe_burkeWeightProb (δ : I) : (burkeWeightProb δ : ℝ) = (δ : ℝ) ^ 2 := by
  rw [burkeWeightProb.eq_1]

/-- Burke balance identity for `burkeEdgeProb (unitInterval.toNNReal δ)` and
`burkeWeightProb δ`. -/
theorem burkeProb_balance (δ : I) :
    (1 - (burkeEdgeProb (unitInterval.toNNReal δ) : ℝ)) *
        (1 - (burkeEdgeProb (unitInterval.toNNReal δ) : ℝ)) * (burkeWeightProb δ : ℝ) =
      (burkeEdgeProb (unitInterval.toNNReal δ) : ℝ) *
        (burkeEdgeProb (unitInterval.toNNReal δ) : ℝ) := by
  simp only [coe_burkeEdgeProb, coe_burkeWeightProb, unitInterval.coe_toNNReal]
  have hpos : (0 : ℝ) < 1 + (δ : ℝ) := by linarith [unitInterval.nonneg δ]
  field_simp; ring

/-- Row-wise Burke transition over `m` horizontal cells, updating the bottom boundary bits and
threading the vertical edge bit left-to-right. -/
def burkeBoolRow : (m : ℕ) → (Fin m → Bool) × Bool × (Fin m → Bool) → (Fin m → Bool) × Bool
  | 0, (_, b, _) => (Fin.elim0, b)
  | m + 1, (a, b, w) =>
      let c := burkeBoolCell (a 0, b, w 0)
      let r := burkeBoolRow m (Fin.tail a, c.2, Fin.tail w)
      (Fin.cons c.1 r.1, r.2)

/-- Base equation for `burkeBoolRow` on `0` columns. -/
@[simp]
theorem burkeBoolRow_zero (x : (Fin 0 → Bool) × Bool × (Fin 0 → Bool)) :
    burkeBoolRow 0 x = (Fin.elim0, x.2.1) := by
  rcases x with ⟨_, _, _⟩; rw [burkeBoolRow.eq_1]

/-- Inductive step equation for `burkeBoolRow` on `m + 1` columns. -/
@[simp]
theorem burkeBoolRow_succ (m : ℕ) (a : Fin (m + 1) → Bool) (b : Bool) (w : Fin (m + 1) → Bool) :
    burkeBoolRow (m + 1) (a, b, w) =
      let c := burkeBoolCell (a 0, b, w 0)
      let r := burkeBoolRow m (Fin.tail a, c.2, Fin.tail w)
      (Fin.cons c.1 r.1, r.2) := by
  rw [burkeBoolRow.eq_2]

private lemma measurePreserving_burkeRowSplit (m : ℕ) (α β p : I) :
    MeasurePreserving
      (fun x : (Fin (m + 1) → Bool) × Bool × (Fin (m + 1) → Bool) ↦
        ((x.1 0, x.2.1, x.2.2 0), (Fin.tail x.1, Fin.tail x.2.2)))
      ((Measure.pi fun _ : Fin (m + 1) ↦ bernoulliMeasure true false α).prod
        ((bernoulliMeasure true false β).prod
          (Measure.pi fun _ : Fin (m + 1) ↦ bernoulliMeasure true false p)))
      (((bernoulliMeasure true false α).prod
          ((bernoulliMeasure true false β).prod (bernoulliMeasure true false p))).prod
        ((Measure.pi fun _ : Fin m ↦ bernoulliMeasure true false α).prod
          (Measure.pi fun _ : Fin m ↦ bernoulliMeasure true false p))) := by
  let e : ((Fin (m + 1) → Bool) × Bool × (Fin (m + 1) → Bool)) ≃
      ((Bool × Bool × Bool) × ((Fin m → Bool) × (Fin m → Bool))) :=
    { toFun := fun x ↦ ((x.1 0, x.2.1, x.2.2 0), (Fin.tail x.1, Fin.tail x.2.2))
      invFun := fun y ↦ (Fin.cons y.1.1 y.2.1, y.1.2.1, Fin.cons y.1.2.2 y.2.2)
      left_inv := fun ⟨_, _, _⟩ ↦ by simp [Fin.cons_self_tail]
      right_inv := fun ⟨⟨_, _, _⟩, ⟨_, _⟩⟩ ↦ by simp [Fin.tail_cons] }
  refine measurePreserving_of_equiv e _ _ (measurable_of_finite _) fun ⟨_, _, _⟩ ↦ ?_
  dsimp only [e, Equiv.coe_fn_mk]
  simp only [← Set.singleton_prod_singleton, Measure.prod_prod, Measure.pi_singleton,
    Fin.prod_univ_succ]; dsimp only [Fin.tail]; ac_rfl

private lemma measurePreserving_burkeRowMiddle (m : ℕ) (α β p : I) :
    MeasurePreserving
      (fun x : (Bool × Bool) × ((Fin m → Bool) × (Fin m → Bool)) ↦ (x.1.1, (x.2.1, x.1.2, x.2.2)))
      (((bernoulliMeasure true false α).prod (bernoulliMeasure true false β)).prod
        ((Measure.pi fun _ : Fin m ↦ bernoulliMeasure true false α).prod
          (Measure.pi fun _ : Fin m ↦ bernoulliMeasure true false p)))
      ((bernoulliMeasure true false α).prod
        ((Measure.pi fun _ : Fin m ↦ bernoulliMeasure true false α).prod
          ((bernoulliMeasure true false β).prod
            (Measure.pi fun _ : Fin m ↦ bernoulliMeasure true false p)))) := by
  let e : ((Bool × Bool) × ((Fin m → Bool) × (Fin m → Bool))) ≃
      (Bool × ((Fin m → Bool) × Bool × (Fin m → Bool))) :=
    { toFun := fun x ↦ (x.1.1, (x.2.1, x.1.2, x.2.2))
      invFun := fun y ↦ ((y.1, y.2.2.1), (y.2.1, y.2.2.2))
      left_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ ↦ rfl
      right_inv := fun ⟨_, ⟨_, _, _⟩⟩ ↦ rfl }
  refine measurePreserving_of_equiv e _ _ (measurable_of_finite _) fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ ↦ ?_
  dsimp only [e, Equiv.coe_fn_mk]
  simp only [← Set.singleton_prod_singleton, Measure.prod_prod]; ac_rfl

private lemma measurePreserving_burkeRowJoin (m : ℕ) (α β : I) :
    MeasurePreserving (fun x : Bool × ((Fin m → Bool) × Bool) ↦ (Fin.cons x.1 x.2.1, x.2.2))
      ((bernoulliMeasure true false α).prod
        ((Measure.pi fun _ : Fin m ↦ bernoulliMeasure true false α).prod
          (bernoulliMeasure true false β)))
      ((Measure.pi fun _ : Fin (m + 1) ↦ bernoulliMeasure true false α).prod
        (bernoulliMeasure true false β)) := by
  let e : (Bool × ((Fin m → Bool) × Bool)) ≃ ((Fin (m + 1) → Bool) × Bool) :=
    { toFun := fun x ↦ (Fin.cons x.1 x.2.1, x.2.2)
      invFun := fun y ↦ (y.1 0, (Fin.tail y.1, y.2))
      left_inv := fun ⟨_, ⟨_, _⟩⟩ ↦ by simp [Fin.tail_cons]
      right_inv := fun ⟨_, _⟩ ↦ by simp [Fin.cons_self_tail] }
  refine measurePreserving_of_equiv e _ _ (measurable_of_finite _) fun ⟨_, ⟨_, _⟩⟩ ↦ ?_
  dsimp only [e, Equiv.coe_fn_mk]
  simp only [← Set.singleton_prod_singleton, Measure.prod_prod, Measure.pi_singleton,
    Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ]; ac_rfl

/-- Stationarity of the row-wise Burke kernel `burkeBoolRow m` under the balance hypothesis
`(1 - α) * (1 - β) * p = α * β`. -/
theorem measurePreserving_burkeBoolRow (m : ℕ) (α β p : I)
    (hp : (1 - (α : ℝ)) * (1 - (β : ℝ)) * (p : ℝ) = (α : ℝ) * (β : ℝ)) :
    MeasurePreserving (burkeBoolRow m)
      ((Measure.pi fun _ : Fin m ↦ bernoulliMeasure true false α).prod
        ((bernoulliMeasure true false β).prod
          (Measure.pi fun _ : Fin m ↦ bernoulliMeasure true false p)))
      ((Measure.pi fun _ : Fin m ↦ bernoulliMeasure true false α).prod
        (bernoulliMeasure true false β)) := by
  induction m with
  | zero =>
    have hm : Measurable (burkeBoolRow 0) := measurable_of_finite _
    refine ⟨hm, ?_⟩; rw [Measure.ext_iff_singleton]; intro ⟨a, b⟩
    have hpre : burkeBoolRow 0 ⁻¹' {(a, b)} = Set.univ ×ˢ ({b} ×ˢ Set.univ) := by
      ext ⟨u, v, w⟩; simp only [Set.mem_preimage, Set.mem_singleton_iff, burkeBoolRow_zero,
        Prod.mk.injEq, Set.mem_prod, Set.mem_univ, true_and, and_true]
      exact ⟨fun ⟨_, hv⟩ ↦ hv, fun hv ↦ ⟨Subsingleton.elim _ _, hv⟩⟩
    rw [Measure.map_apply hm (MeasurableSet.singleton _), hpre, Measure.prod_prod,
      Measure.prod_prod, Measure.pi_univ, Measure.pi_univ]
    simp [← Set.singleton_prod_singleton, Measure.prod_prod, Measure.pi_singleton]
  | succ m ih =>
    have h1 := measurePreserving_burkeRowSplit m α β p
    have h2 := (measurePreserving_burkeBoolCell α β p hp).prod
      (MeasurePreserving.id ((Measure.pi fun _ : Fin m ↦ bernoulliMeasure true false α).prod
        (Measure.pi fun _ : Fin m ↦ bernoulliMeasure true false p)))
    have h3 := measurePreserving_burkeRowMiddle m α β p
    have h4 := (MeasurePreserving.id (bernoulliMeasure true false α)).prod ih
    have h5 := measurePreserving_burkeRowJoin m α β
    convert h5.comp (h4.comp (h3.comp (h2.comp h1))) using 1
    funext ⟨a, b, w⟩; simp [burkeBoolRow_succ]

end BurkeKernel

/-! ### Stationary Grid Growth, Expectation, and Exit Bound -/

section StationaryGrid

/-- Auxiliary stationary grid growth process on `ℕ × ℕ` driven by bottom boundary bits `A0`,
left boundary bits `B0`, and interior binary weights `W`. -/
def statGridAux (A0 B0 : ℕ → Bool) (W : ℕ → ℕ → Bool) : ℕ → ℕ → ℕ
  | 0, 0 => 0
  | i + 1, 0 => statGridAux A0 B0 W i 0 + (A0 i).toNat
  | 0, j + 1 => statGridAux A0 B0 W 0 j + (B0 j).toNat
  | i + 1, j + 1 =>
      max (statGridAux A0 B0 W i (j + 1))
        (max (statGridAux A0 B0 W (i + 1) j) (statGridAux A0 B0 W i j + (W i j).toNat))

/-- Origin value of `statGridAux`. -/
@[simp]
theorem statGridAux_zero_zero (A0 B0 : ℕ → Bool) (W : ℕ → ℕ → Bool) :
    statGridAux A0 B0 W 0 0 = 0 := by rw [statGridAux.eq_1]

/-- Bottom-axis recurrence of `statGridAux`. -/
@[simp]
theorem statGridAux_succ_zero (A0 B0 : ℕ → Bool) (W : ℕ → ℕ → Bool) (i : ℕ) :
    statGridAux A0 B0 W (i + 1) 0 = statGridAux A0 B0 W i 0 + (A0 i).toNat := by
  rw [statGridAux.eq_2]

/-- Left-axis recurrence of `statGridAux`. -/
@[simp]
theorem statGridAux_zero_succ (A0 B0 : ℕ → Bool) (W : ℕ → ℕ → Bool) (j : ℕ) :
    statGridAux A0 B0 W 0 (j + 1) = statGridAux A0 B0 W 0 j + (B0 j).toNat := by
  rw [statGridAux.eq_3]

/-- Interior recurrence of `statGridAux`. -/
@[simp]
theorem statGridAux_succ_succ (A0 B0 : ℕ → Bool) (W : ℕ → ℕ → Bool) (i j : ℕ) :
    statGridAux A0 B0 W (i + 1) (j + 1) =
      max (statGridAux A0 B0 W i (j + 1))
        (max (statGridAux A0 B0 W (i + 1) j) (statGridAux A0 B0 W i j + (W i j).toNat)) := by
  rw [statGridAux.eq_4]

/-- Every horizontal and vertical step of `statGridAux` increases by either `0` or `1`. -/
theorem statGridAux_step_bounds (A0 B0 : ℕ → Bool) (W : ℕ → ℕ → Bool) :
    ∀ i j : ℕ,
      (statGridAux A0 B0 W i j ≤ statGridAux A0 B0 W (i + 1) j ∧
        statGridAux A0 B0 W (i + 1) j ≤ statGridAux A0 B0 W i j + 1) ∧
      (statGridAux A0 B0 W i j ≤ statGridAux A0 B0 W i (j + 1) ∧
        statGridAux A0 B0 W i (j + 1) ≤ statGridAux A0 B0 W i j + 1)
  | 0, 0 => by
    have := Bool.toNat_le (A0 0); have := Bool.toNat_le (B0 0)
    simp only [statGridAux_zero_zero, statGridAux_succ_zero, statGridAux_zero_succ]; omega
  | i + 1, 0 => by
    have := statGridAux_step_bounds A0 B0 W i 0
    have := Bool.toNat_le (A0 i); have := Bool.toNat_le (A0 (i + 1))
    have := Bool.toNat_le (W i 0); simp only [statGridAux_succ_zero, statGridAux_succ_succ]; omega
  | 0, j + 1 => by
    have := statGridAux_step_bounds A0 B0 W 0 j
    have := Bool.toNat_le (B0 j); have := Bool.toNat_le (B0 (j + 1))
    have := Bool.toNat_le (W 0 j); simp only [statGridAux_zero_succ, statGridAux_succ_succ]; omega
  | i + 1, j + 1 => by
    have ih1 := statGridAux_step_bounds A0 B0 W i (j + 1)
    have ih2 := statGridAux_step_bounds A0 B0 W (i + 1) j
    have ih3 := statGridAux_step_bounds A0 B0 W i j
    have := Bool.toNat_le (W (i + 1) j); have := Bool.toNat_le (W i (j + 1))
    have := Bool.toNat_le (W i j); simp only [statGridAux_succ_succ] at ih1 ih2 ih3 ⊢; omega

/-- Top horizontal increment indicator bit along height `n` at column `i : Fin m`. -/
def topHorEdge (A0 B0 : ℕ → Bool) (W : ℕ → ℕ → Bool) (m n : ℕ) (i : Fin m) : Bool :=
  decide (statGridAux A0 B0 W (i.val + 1) n ≠ statGridAux A0 B0 W i.val n)

/-- Definitional equality for `topHorEdge`. -/
theorem topHorEdge_def (A0 B0 : ℕ → Bool) (W : ℕ → ℕ → Bool) (m n : ℕ) (i : Fin m) :
    topHorEdge A0 B0 W m n i =
      decide (statGridAux A0 B0 W (i.val + 1) n ≠ statGridAux A0 B0 W i.val n) := by
  rw [topHorEdge.eq_1]

/-- Pointwise evaluation of `topHorEdge`. -/
@[simp]
theorem topHorEdge_apply (A0 B0 : ℕ → Bool) (W : ℕ → ℕ → Bool) (m n : ℕ) (i : Fin m) :
    topHorEdge A0 B0 W m n i =
      decide (statGridAux A0 B0 W (i.val + 1) n ≠ statGridAux A0 B0 W i.val n) := by
  rw [topHorEdge.eq_1]

private lemma statGridAux_zero_eq_sum (A0 B0 : ℕ → Bool) (W : ℕ → ℕ → Bool) :
    ∀ n : ℕ, statGridAux A0 B0 W 0 n = ∑ j ∈ Finset.range n, (B0 j).toNat
  | 0 => by simp
  | n + 1 => by rw [statGridAux_zero_succ, statGridAux_zero_eq_sum, Finset.sum_range_succ]

private lemma statGridAux_eq_zero_sum (A0 B0 : ℕ → Bool) (W : ℕ → ℕ → Bool) :
    ∀ m : ℕ, statGridAux A0 B0 W m 0 = ∑ i ∈ Finset.range m, (A0 i).toNat
  | 0 => by simp
  | m + 1 => by rw [statGridAux_succ_zero, statGridAux_eq_zero_sum, Finset.sum_range_succ]

private lemma statGridAux_hor_succ_eq (A0 B0 : ℕ → Bool) (W : ℕ → ℕ → Bool) (m n : ℕ)
    (i : Fin m) :
    statGridAux A0 B0 W (i.val + 1) n =
      statGridAux A0 B0 W i.val n + (topHorEdge A0 B0 W m n i).toNat := by
  have hbd := (statGridAux_step_bounds A0 B0 W i.val n).1
  rw [topHorEdge_apply]
  by_cases h : statGridAux A0 B0 W (i.val + 1) n = statGridAux A0 B0 W i.val n <;> simp [h]; omega

/-- Decomposition of `statGridAux A0 B0 W m n` into the left boundary sum plus the top
horizontal edge sum. -/
theorem statGridAux_eq_left_add_sum_top (A0 B0 : ℕ → Bool) (W : ℕ → ℕ → Bool) (m n : ℕ) :
    statGridAux A0 B0 W m n =
      (∑ j ∈ Finset.range n, (B0 j).toNat) + ∑ i : Fin m, (topHorEdge A0 B0 W m n i).toNat := by
  induction m with
  | zero => simpa using statGridAux_zero_eq_sum A0 B0 W n
  | succ m ih =>
    have hstep := statGridAux_hor_succ_eq A0 B0 W (m + 1) n (Fin.last m)
    rw [Fin.val_last] at hstep; rw [Fin.sum_univ_castSucc, hstep, ih]
    have hprev : ∀ i : Fin m,
        topHorEdge A0 B0 W (m + 1) n i.castSucc = topHorEdge A0 B0 W m n i := fun i ↦ by
      simp [topHorEdge_apply]
    simp_rw [hprev]; ring

private lemma cell_recurrence_eq_burke (a b w : Bool) (g00 g10 g01 g11 : ℕ)
    (hg10 : g10 = g00 + a.toNat) (hg01 : g01 = g00 + b.toNat)
    (hg11 : g11 = max g01 (max g10 (g00 + w.toNat))) :
    g11 = g01 + (burkeBoolCell (a, b, w)).1.toNat ∧
      g11 = g10 + (burkeBoolCell (a, b, w)).2.toNat := by
  cases a <;> cases b <;> cases w <;> simp_all [burkeBoolCell_apply]

private lemma burkeBoolRow_eq_of_gridRec :
    ∀ (m : ℕ) (g : ℕ → ℕ → ℕ) (a : Fin m → Bool) (b : Bool) (w : Fin m → Bool),
      (∀ i : Fin m, g (i.val + 1) 0 = g i.val 0 + (a i).toNat) →
      g 0 1 = g 0 0 + b.toNat →
      (∀ i : Fin m, g (i.val + 1) 1 =
        max (g i.val 1) (max (g (i.val + 1) 0) (g i.val 0 + (w i).toNat))) →
      (∀ i : Fin m, g (i.val + 1) 1 = g i.val 1 + ((burkeBoolRow m (a, b, w)).1 i).toNat) ∧
        g m 1 = g m 0 + (burkeBoolRow m (a, b, w)).2.toNat
  | 0, _, _, _, _, _, hb, _ => ⟨fun i ↦ Fin.elim0 i, by simpa [burkeBoolRow_zero] using hb⟩
  | m + 1, g, a, b, w, ha, hb, hrec => by
    have hc := cell_recurrence_eq_burke (a 0) b (w 0) (g 0 0) (g 1 0) (g 0 1) (g 1 1)
      (ha 0) hb (hrec 0)
    have ih := burkeBoolRow_eq_of_gridRec m (fun i j ↦ g (i + 1) j) (Fin.tail a)
      (burkeBoolCell (a 0, b, w 0)).2 (Fin.tail w) (fun i ↦ ha i.succ) hc.2 (fun i ↦ hrec i.succ)
    rw [burkeBoolRow_succ]
    exact ⟨Fin.cases (by simpa using hc.1) (fun j ↦ by simpa [Fin.cons_succ] using ih.1 j), ih.2⟩

private lemma statGridAux_topHorEdge_succ (A0 B0 : ℕ → Bool) (W : ℕ → ℕ → Bool) (m n : ℕ) :
    topHorEdge A0 B0 W m (n + 1) =
      (burkeBoolRow m (topHorEdge A0 B0 W m n, B0 n, fun i : Fin m ↦ W i.val n)).1 := by
  have hgrid := burkeBoolRow_eq_of_gridRec m (fun i k ↦ statGridAux A0 B0 W i (n + k))
    (topHorEdge A0 B0 W m n) (B0 n) (fun i : Fin m ↦ W i.val n)
    (fun i ↦ statGridAux_hor_succ_eq A0 B0 W m n i)
    (statGridAux_zero_succ A0 B0 W n) (fun i ↦ statGridAux_succ_succ A0 B0 W i.val n)
  funext i; rw [topHorEdge_apply, hgrid.1 i]
  cases (burkeBoolRow m (topHorEdge A0 B0 W m n, B0 n, fun i : Fin m ↦ W i.val n)).1 i <;> simp

private lemma statGridAux_congr_of_lt (A0 A0' B0 B0' : ℕ → Bool) (W W' : ℕ → ℕ → Bool)
    {m n : ℕ} (hA : ∀ i < m, A0 i = A0' i) (hB : ∀ j < n, B0 j = B0' j)
    (hW : ∀ i < m, ∀ j < n, W i j = W' i j) :
    ∀ i ≤ m, ∀ j ≤ n, statGridAux A0 B0 W i j = statGridAux A0' B0' W' i j := by
  intro i hi j hj; induction i generalizing j with
  | zero => induction j with
    | zero => simp
    | succ j ihj => rw [statGridAux_zero_succ, statGridAux_zero_succ, ihj (by omega), hB j hj]
  | succ i ihi => induction j with
    | zero =>
      rw [statGridAux_succ_zero, statGridAux_succ_zero, ihi (by omega) 0 (by omega), hA i hi]
    | succ j ihj =>
      rw [statGridAux_succ_succ, statGridAux_succ_succ, ihi (by omega) (j + 1) hj,
        ihj (by omega), ihi (by omega) j (by omega), hW i hi j hj]

private def canonicalTopEdge (m : ℕ) :
    (n : ℕ) → (Fin m → Bool) × (Fin n → Bool) × (Fin n → Fin m → Bool) → Fin m → Bool
  | 0, (a, _, _) => a
  | n + 1, (a, b, w) =>
      (burkeBoolRow m
        (canonicalTopEdge m n (a, Fin.init b, Fin.init w), b (Fin.last n), w (Fin.last n))).1

private lemma canonicalTopEdge_eq_topHorEdge (m n : ℕ)
    (a : Fin m → Bool) (b : Fin n → Bool) (w : Fin n → Fin m → Bool) :
    canonicalTopEdge m n (a, b, w) =
      topHorEdge (fun i ↦ if h : i < m then a ⟨i, h⟩ else false)
        (fun j ↦ if h : j < n then b ⟨j, h⟩ else false)
        (fun i j ↦ if h : i < m ∧ j < n then w ⟨j, h.2⟩ ⟨i, h.1⟩ else false) m n := by
  induction n with
  | zero => funext i; simp [canonicalTopEdge, topHorEdge_apply, statGridAux_eq_zero_sum, i.isLt]
  | succ n ih =>
    have hcongr := statGridAux_congr_of_lt (m := m) (n := n)
      (fun i ↦ if h : i < m then a ⟨i, h⟩ else false)
      (fun i ↦ if h : i < m then a ⟨i, h⟩ else false)
      (fun j ↦ if h : j < n + 1 then b ⟨j, h⟩ else false)
      (fun j ↦ if h : j < n then Fin.init b ⟨j, h⟩ else false)
      (fun i j ↦ if h : i < m ∧ j < n + 1 then w ⟨j, h.2⟩ ⟨i, h.1⟩ else false)
      (fun i j ↦ if h : i < m ∧ j < n then Fin.init w ⟨j, h.2⟩ ⟨i, h.1⟩ else false)
      (fun _ _ ↦ rfl) (fun _ _ ↦ by split_ifs <;> first | rfl | omega)
      (fun _ _ _ _ ↦ by split_ifs <;> first | rfl | omega)
    have htop : topHorEdge (fun i ↦ if h : i < m then a ⟨i, h⟩ else false)
        (fun j ↦ if h : j < n + 1 then b ⟨j, h⟩ else false)
        (fun i j ↦ if h : i < m ∧ j < n + 1 then w ⟨j, h.2⟩ ⟨i, h.1⟩ else false) m n =
        topHorEdge (fun i ↦ if h : i < m then a ⟨i, h⟩ else false)
        (fun j ↦ if h : j < n then Fin.init b ⟨j, h⟩ else false)
        (fun i j ↦ if h : i < m ∧ j < n then Fin.init w ⟨j, h.2⟩ ⟨i, h.1⟩ else false) m n := by
      funext i; simp only [topHorEdge_apply]
      rw [hcongr (i.val + 1) i.isLt n le_rfl, hcongr i.val (Nat.le_of_lt i.isLt) n le_rfl]
    rw [canonicalTopEdge, ih, ← htop, statGridAux_topHorEdge_succ]
    refine congrArg (fun x ↦ (burkeBoolRow m x).1) (Prod.ext rfl (Prod.ext ?_ ?_))
    · simp [Fin.last]
    · funext i; simp [i.isLt, Fin.last]

private lemma measurePreserving_canonicalTopEdge (m n : ℕ) (α β p : I)
    (hp : (1 - (α : ℝ)) * (1 - (β : ℝ)) * (p : ℝ) = (α : ℝ) * (β : ℝ)) :
    MeasurePreserving (canonicalTopEdge m n)
      ((Measure.pi fun _ : Fin m ↦ bernoulliMeasure true false α).prod
        ((Measure.pi fun _ : Fin n ↦ bernoulliMeasure true false β).prod
          (Measure.pi fun _ : Fin n ↦
            Measure.pi fun _ : Fin m ↦ bernoulliMeasure true false p)))
      (Measure.pi fun _ : Fin m ↦ bernoulliMeasure true false α) := by
  let μA := Measure.pi fun _ : Fin m ↦ bernoulliMeasure true false α
  let μWrow := Measure.pi fun _ : Fin m ↦ bernoulliMeasure true false p
  induction n with
  | zero => exact measurePreserving_fst
  | succ n ih =>
    let split : ((Fin m → Bool) × (Fin (n + 1) → Bool) × (Fin (n + 1) → Fin m → Bool)) ≃
        (((Fin m → Bool) × (Fin n → Bool) × (Fin n → Fin m → Bool)) ×
          (Bool × (Fin m → Bool))) :=
      { toFun := fun x ↦
          ((x.1, Fin.init x.2.1, Fin.init x.2.2), (x.2.1 (Fin.last n), x.2.2 (Fin.last n)))
        invFun := fun y ↦ (y.1.1, Fin.snoc y.1.2.1 y.2.1, Fin.snoc y.1.2.2 y.2.2)
        left_inv := fun ⟨a, b, w⟩ ↦ by simp [Fin.snoc_init_self]
        right_inv := fun ⟨⟨_, _, _⟩, ⟨_, _⟩⟩ ↦ by simp [Fin.init_snoc, Fin.snoc_last] }
    have hsplit : MeasurePreserving split
        (μA.prod ((Measure.pi fun _ : Fin (n + 1) ↦ bernoulliMeasure true false β).prod
          (Measure.pi fun _ : Fin (n + 1) ↦ μWrow)))
        ((μA.prod ((Measure.pi fun _ : Fin n ↦ bernoulliMeasure true false β).prod
          (Measure.pi fun _ : Fin n ↦ μWrow))).prod
          ((bernoulliMeasure true false β).prod μWrow)) := by
      refine measurePreserving_of_equiv split _ _ (measurable_of_finite _) fun ⟨_, _, _⟩ ↦ ?_
      dsimp only [split, Equiv.coe_fn_mk]
      simp only [← Set.singleton_prod_singleton, Measure.prod_prod, Measure.pi_singleton,
        Fin.prod_univ_castSucc]
      dsimp only [Fin.init]; ac_rfl
    have h1 := ih.prod (MeasurePreserving.id ((bernoulliMeasure true false β).prod μWrow))
    exact (measurePreserving_fst (μ := μA) (ν := bernoulliMeasure true false β)).comp
      ((measurePreserving_burkeBoolRow m α β p hp).comp (h1.comp hsplit))

private lemma hasLaw_gridInputs {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {m n : ℕ} {α β p : I}
    (A0 : Fin m → Ω → Bool) (B0 : Fin n → Ω → Bool) (W : Fin m → Fin n → Ω → Bool)
    (hA0 : ∀ i, HasLaw (A0 i) (bernoulliMeasure true false α) P)
    (hB0 : ∀ j, HasLaw (B0 j) (bernoulliMeasure true false β) P)
    (hW : ∀ i j, HasLaw (W i j) (bernoulliMeasure true false p) P)
    (hInd : iIndepFun (Sum.elim A0 (Sum.elim B0 (fun q : Fin m × Fin n ↦ W q.1 q.2))) P) :
    HasLaw (fun ω ↦ (fun i ↦ A0 i ω, fun j ↦ B0 j ω, fun j i ↦ W i j ω))
      ((Measure.pi fun _ : Fin m ↦ bernoulliMeasure true false α).prod
        ((Measure.pi fun _ : Fin n ↦ bernoulliMeasure true false β).prod
          (Measure.pi fun _ : Fin n ↦
            Measure.pi fun _ : Fin m ↦ bernoulliMeasure true false p))) P := by
  let μSum : Fin m ⊕ Fin n ⊕ (Fin m × Fin n) → Measure Bool :=
    Sum.elim (fun _ ↦ bernoulliMeasure true false α)
      (Sum.elim (fun _ ↦ bernoulliMeasure true false β) (fun _ ↦ bernoulliMeasure true false p))
  have hPi := hInd.hasLaw_pi (μ := μSum)
    (by rintro (i | j | ⟨i, j⟩) <;> [exact hA0 i; exact hB0 j; exact hW i j])
  let unpack : (Fin m ⊕ Fin n ⊕ (Fin m × Fin n) → Bool) ≃
      ((Fin m → Bool) × (Fin n → Bool) × (Fin n → Fin m → Bool)) :=
    { toFun := fun f ↦
        (fun i ↦ f (.inl i), fun j ↦ f (.inr (.inl j)), fun j i ↦ f (.inr (.inr (i, j))))
      invFun := fun x ↦ Sum.elim x.1 (Sum.elim x.2.1 fun q : Fin m × Fin n ↦ x.2.2 q.2 q.1)
      left_inv := fun f ↦ by funext s; rcases s with i | j | ⟨i, j⟩ <;> rfl
      right_inv := fun ⟨_, _, _⟩ ↦ rfl }
  have hmp : MeasurePreserving unpack (Measure.pi μSum)
      ((Measure.pi fun _ : Fin m ↦ bernoulliMeasure true false α).prod
        ((Measure.pi fun _ : Fin n ↦ bernoulliMeasure true false β).prod
          (Measure.pi fun _ : Fin n ↦
            Measure.pi fun _ : Fin m ↦ bernoulliMeasure true false p))) := by
    have : ∀ s, IsProbabilityMeasure (μSum s) := fun s ↦ by
      rcases s with i | j | ⟨i, j⟩ <;> dsimp [μSum] <;> infer_instance
    refine measurePreserving_of_equiv unpack _ _ (measurable_of_finite _) fun f ↦ ?_
    dsimp only [unpack, Equiv.coe_fn_mk]
    simp only [← Set.singleton_prod_singleton, Measure.prod_prod, Measure.pi_singleton,
      Fintype.prod_sum_type, Fintype.prod_prod_type_right]; rfl
  exact hmp.comp_hasLaw hPi

/-- **Exact 8-state Burke stationarity for `statGridAux`**: for mutually independent binary
boundary and bulk variables with `Ber(α)`, `Ber(β)`, `Ber(p)` satisfying
`(1 - α)(1 - β)p = αβ`, the top horizontal edge process at height `n` has product law
`Ber(α)^⊗m`. -/
theorem hasLaw_topHorEdge_statGridAux {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {m n : ℕ} {α β p : I}
    (hp : (1 - (α : ℝ)) * (1 - (β : ℝ)) * (p : ℝ) = (α : ℝ) * (β : ℝ))
    (A0 : Fin m → Ω → Bool) (B0 : Fin n → Ω → Bool) (W : Fin m → Fin n → Ω → Bool)
    (hA0 : ∀ i, HasLaw (A0 i) (bernoulliMeasure true false α) P)
    (hB0 : ∀ j, HasLaw (B0 j) (bernoulliMeasure true false β) P)
    (hW : ∀ i j, HasLaw (W i j) (bernoulliMeasure true false p) P)
    (hInd : iIndepFun (Sum.elim A0 (Sum.elim B0 (fun q : Fin m × Fin n ↦ W q.1 q.2))) P) :
    HasLaw
      (fun ω ↦ topHorEdge
        (fun i ↦ if h : i < m then A0 ⟨i, h⟩ ω else false)
        (fun j ↦ if h : j < n then B0 ⟨j, h⟩ ω else false)
        (fun i j ↦ if h : i < m ∧ j < n then W ⟨i, h.1⟩ ⟨j, h.2⟩ ω else false) m n)
      (Measure.pi fun _ : Fin m ↦ bernoulliMeasure true false α) P := by
  have heq : (fun ω ↦ topHorEdge
      (fun i ↦ if h : i < m then A0 ⟨i, h⟩ ω else false)
      (fun j ↦ if h : j < n then B0 ⟨j, h⟩ ω else false)
      (fun i j ↦ if h : i < m ∧ j < n then W ⟨i, h.1⟩ ⟨j, h.2⟩ ω else false) m n) =
      canonicalTopEdge m n ∘ (fun ω ↦ (fun i ↦ A0 i ω, fun j ↦ B0 j ω, fun j i ↦ W i j ω)) := by
    funext ω
    exact (canonicalTopEdge_eq_topHorEdge m n
      (fun i ↦ A0 i ω) (fun j ↦ B0 j ω) (fun j i ↦ W i j ω)).symm
  rw [heq]; exact (measurePreserving_canonicalTopEdge m n α β p hp).comp_hasLaw
    (hasLaw_gridInputs A0 B0 W hA0 hB0 hW hInd)

/-- Stationary expectation identity for `statGridAux`:
`E[statGridAux m n] = m * α + n * β`. -/
theorem integral_statGridAux_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {m n : ℕ} {α β p : I}
    (hp : (1 - (α : ℝ)) * (1 - (β : ℝ)) * (p : ℝ) = (α : ℝ) * (β : ℝ))
    (A0 : Fin m → Ω → Bool) (B0 : Fin n → Ω → Bool) (W : Fin m → Fin n → Ω → Bool)
    (hA0 : ∀ i, HasLaw (A0 i) (bernoulliMeasure true false α) P)
    (hB0 : ∀ j, HasLaw (B0 j) (bernoulliMeasure true false β) P)
    (hW : ∀ i j, HasLaw (W i j) (bernoulliMeasure true false p) P)
    (hInd : iIndepFun (Sum.elim A0 (Sum.elim B0 (fun q : Fin m × Fin n ↦ W q.1 q.2))) P) :
    ∫ ω, (statGridAux
      (fun i ↦ if h : i < m then A0 ⟨i, h⟩ ω else false)
      (fun j ↦ if h : j < n then B0 ⟨j, h⟩ ω else false)
      (fun i j ↦ if h : i < m ∧ j < n then W ⟨i, h.1⟩ ⟨j, h.2⟩ ω else false) m n : ℝ) ∂P =
      (m : ℝ) * (α : ℝ) + (n : ℝ) * (β : ℝ) := by
  have hTop := hasLaw_topHorEdge_statGridAux hp A0 B0 W hA0 hB0 hW hInd
  let bFun : Ω → ℝ := fun ω ↦ ∑ j : Fin n, ((B0 j ω).toNat : ℝ)
  let tFun : Ω → ℝ := fun ω ↦ ∑ i : Fin m, ((topHorEdge
      (fun i ↦ if h : i < m then A0 ⟨i, h⟩ ω else false)
      (fun j ↦ if h : j < n then B0 ⟨j, h⟩ ω else false)
      (fun i j ↦ if h : i < m ∧ j < n then W ⟨i, h.1⟩ ⟨j, h.2⟩ ω else false) m n i).toNat : ℝ)
  have hpt : (fun ω ↦ (statGridAux
      (fun i ↦ if h : i < m then A0 ⟨i, h⟩ ω else false)
      (fun j ↦ if h : j < n then B0 ⟨j, h⟩ ω else false)
      (fun i j ↦ if h : i < m ∧ j < n then W ⟨i, h.1⟩ ⟨j, h.2⟩ ω else false) m n : ℝ)) =
      fun ω ↦ bFun ω + tFun ω := by
    funext ω; rw [statGridAux_eq_left_add_sum_top]; push_cast; congr 1
    rw [← Fin.sum_univ_eq_sum_range]; exact Finset.sum_congr rfl fun j _ ↦ by simp [j.isLt]
  have hb_int : ∀ j : Fin n, Integrable (fun ω ↦ ((B0 j ω).toNat : ℝ)) P := fun j ↦
    (hB0 j).integrable_comp (Integrable.of_finite (f := fun z : Bool ↦ (z.toNat : ℝ)))
  have hb_eval : ∀ j : Fin n, ∫ ω, ((B0 j ω).toNat : ℝ) ∂P = (β : ℝ) := fun j ↦ by
    have hc := (hB0 j).integral_comp
      (measurable_of_finite (fun z : Bool ↦ (z.toNat : ℝ))).aestronglyMeasurable
    change ∫ ω, ((B0 j ω).toNat : ℝ) ∂P =
      ∫ z : Bool, (z.toNat : ℝ) ∂bernoulliMeasure true false β at hc
    rw [hc, integral_bernoulliMeasure]; simp
  have ht_int : Integrable tFun P := hTop.integrable_comp (Integrable.of_finite
    (f := fun x : Fin m → Bool ↦ ∑ i : Fin m, ((x i).toNat : ℝ))
    (μ := Measure.pi fun _ : Fin m ↦ bernoulliMeasure true false α))
  have ht_eval : ∫ ω, tFun ω ∂P = (m : ℝ) * (α : ℝ) := by
    have hcomp := hTop.integral_comp (measurable_of_finite
      (fun x : Fin m → Bool ↦ ∑ i : Fin m, ((x i).toNat : ℝ))).aestronglyMeasurable
    change ∫ ω, tFun ω ∂P = ∫ x : Fin m → Bool, ∑ i : Fin m, ((x i).toNat : ℝ)
      ∂(Measure.pi fun _ : Fin m ↦ bernoulliMeasure true false α) at hcomp
    rw [hcomp, integral_finsetSum _ (fun _ _ ↦ Integrable.of_finite)]
    have hcoord : ∀ i : Fin m, ∫ x : Fin m → Bool, ((x i).toNat : ℝ)
        ∂(Measure.pi fun _ : Fin m ↦ bernoulliMeasure true false α) = (α : ℝ) := fun i ↦ by
      have hc := (measurePreserving_eval
          (fun _ : Fin m ↦ bernoulliMeasure true false α) i).hasLaw.integral_comp
        (measurable_of_finite (fun z : Bool ↦ (z.toNat : ℝ))).aestronglyMeasurable
      change ∫ x : Fin m → Bool, ((x i).toNat : ℝ)
        ∂(Measure.pi fun _ : Fin m ↦ bernoulliMeasure true false α) =
        ∫ z : Bool, (z.toNat : ℝ) ∂bernoulliMeasure true false α at hc
      rw [hc, integral_bernoulliMeasure]; simp
    simp [hcoord]
  rw [hpt, integral_add (integrable_finsetSum _ fun j _ ↦ hb_int j) ht_int,
    integral_finsetSum _ fun j _ ↦ hb_int j, ht_eval]
  simp [hb_eval, add_comm]

/-- Stationary Burke expectation formula `2 * N * δ / (1 + δ)` on an `N × N` square grid. -/
theorem integral_statGridAux_burke_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (N : ℕ) (δ : I)
    (A0 : Fin N → Ω → Bool) (B0 : Fin N → Ω → Bool) (W : Fin N → Fin N → Ω → Bool)
    (hA0 : ∀ i, HasLaw (A0 i)
      (bernoulliMeasure true false (burkeEdgeProb (unitInterval.toNNReal δ))) P)
    (hB0 : ∀ j, HasLaw (B0 j)
      (bernoulliMeasure true false (burkeEdgeProb (unitInterval.toNNReal δ))) P)
    (hW : ∀ i j, HasLaw (W i j) (bernoulliMeasure true false (burkeWeightProb δ)) P)
    (hInd : iIndepFun (Sum.elim A0 (Sum.elim B0 (fun q : Fin N × Fin N ↦ W q.1 q.2))) P) :
    ∫ ω, (statGridAux
      (fun i ↦ if h : i < N then A0 ⟨i, h⟩ ω else false)
      (fun j ↦ if h : j < N then B0 ⟨j, h⟩ ω else false)
      (fun i j ↦ if h : i < N ∧ j < N then W ⟨i, h.1⟩ ⟨j, h.2⟩ ω else false) N N : ℝ) ∂P =
      2 * (N : ℝ) * (δ : ℝ) / (1 + (δ : ℝ)) := by
  rw [integral_statGridAux_eq (burkeProb_balance δ) A0 B0 W hA0 hB0 hW hInd]
  simp only [coe_burkeEdgeProb, unitInterval.coe_toNNReal]; ring

/-- The unperturbed interior box LIS is bounded above by the stationary grid process
`statGridAux`. -/
theorem boxGridLIS_le_statGridAux (A0 B0 : ℕ → Bool) (W : ℕ → ℕ → Bool) (m n : ℕ) :
    boxGridLIS (fun i j ↦ (W i j).toNat) 0 m 0 n ≤ statGridAux A0 B0 W m n := by
  rw [boxGridLIS_def, Nat.sub_zero, Nat.sub_zero]; simp only [Nat.zero_add]
  induction m generalizing n with
  | zero => simp
  | succ i ih_i => induction n with
    | zero => simp
    | succ j ih_j =>
      rw [gridLIS_succ_succ, statGridAux_succ_succ]
      exact max_le_max (ih_i (j + 1)) (max_le_max ih_j (Nat.add_le_add_right (ih_i j) _))

/-- Exact exit-point decomposition upper bound for `statGridAux`. -/
theorem statGridAux_exit_le (A0 B0 : ℕ → Bool) (W : ℕ → ℕ → Bool) :
    ∀ m n : ℕ,
      (∃ r ≤ m, statGridAux A0 B0 W m n ≤
        (∑ k ∈ Finset.range r, (A0 k).toNat) + boxGridLIS (fun i j ↦ (W i j).toNat) r m 0 n) ∨
      (∃ s ≤ n, statGridAux A0 B0 W m n ≤
        (∑ l ∈ Finset.range s, (B0 l).toNat) + boxGridLIS (fun i j ↦ (W i j).toNat) 0 m s n)
  | 0, n => Or.inr ⟨n, le_rfl, by simp [statGridAux_zero_eq_sum]⟩
  | m + 1, 0 => Or.inl ⟨m + 1, le_rfl, by
      rw [statGridAux_eq_zero_sum, boxGridLIS_eq_zero_of_le_fst le_rfl, add_zero]⟩
  | i + 1, j + 1 => by
    rw [statGridAux_succ_succ]
    rcases le_total
      (max (statGridAux A0 B0 W (i + 1) j) (statGridAux A0 B0 W i j + (W i j).toNat))
      (statGridAux A0 B0 W i (j + 1)) with h1 | h1
    · rw [max_eq_left h1]
      rcases statGridAux_exit_le A0 B0 W i (j + 1) with ⟨r, hr, hle⟩ | ⟨s, hs, hle⟩
      · exact Or.inl ⟨r, hr.trans (Nat.le_succ i), hle.trans (Nat.add_le_add_left
          (boxGridLIS_mono_box _ le_rfl (Nat.le_succ i) le_rfl le_rfl) _)⟩
      · exact Or.inr ⟨s, hs, hle.trans (Nat.add_le_add_left
          (boxGridLIS_mono_box _ le_rfl (Nat.le_succ i) le_rfl le_rfl) _)⟩
    · rw [max_eq_right h1]
      rcases le_total (statGridAux A0 B0 W i j + (W i j).toNat) (statGridAux A0 B0 W (i + 1) j)
        with h2 | h2
      · rw [max_eq_left h2]
        rcases statGridAux_exit_le A0 B0 W (i + 1) j with ⟨r, hr, hle⟩ | ⟨s, hs, hle⟩
        · exact Or.inl ⟨r, hr, hle.trans (Nat.add_le_add_left
            (boxGridLIS_mono_box _ le_rfl le_rfl le_rfl (Nat.le_succ j)) _)⟩
        · exact Or.inr ⟨s, hs.trans (Nat.le_succ j), hle.trans (Nat.add_le_add_left
            (boxGridLIS_mono_box _ le_rfl le_rfl le_rfl (Nat.le_succ j)) _)⟩
      · rw [max_eq_right h2]
        rcases statGridAux_exit_le A0 B0 W i j with ⟨r, hr, hle⟩ | ⟨s, hs, hle⟩
        · exact Or.inl ⟨r, hr.trans (Nat.le_succ i), (Nat.add_le_add_right hle _).trans
            (by rw [add_assoc]; exact Nat.add_le_add_left (boxGridLIS_add_step _ hr (by omega)) _)⟩
        · exact Or.inr ⟨s, hs.trans (Nat.le_succ j), (Nat.add_le_add_right hle _).trans
            (by rw [add_assoc]; exact Nat.add_le_add_left (boxGridLIS_add_step _ (by omega) hs) _)⟩

private lemma exists_exitBlock {K M N r : ℕ} (hK : 1 ≤ K) (hM : 1 ≤ M) (hN : N = K * M)
    (hr : r ≤ N) : ∃ q : Fin K, q.val * M ≤ r ∧ r ≤ (q.val + 1) * M := by
  rcases lt_or_eq_of_le hr with hlt | rfl
  · refine ⟨⟨r / M, (Nat.div_lt_iff_lt_mul hM).mpr (hN ▸ hlt)⟩, Nat.div_mul_le_self r M, ?_⟩
    rw [Nat.add_one_mul]; exact Nat.le_of_lt (Nat.lt_div_mul_add hM)
  · exact ⟨⟨K - 1, by omega⟩, by rw [hN]; exact Nat.mul_le_mul_right M (Nat.sub_le K 1),
      by rw [Nat.sub_add_cancel hK, hN]⟩

/-- Coarsened block exit-point upper bound for `statGridAux` on an `N × N` grid with
`N = K * M`. -/
theorem statGridAux_coarsened_exit_le (A0 B0 : ℕ → Bool) (W : ℕ → ℕ → Bool) {K M N : ℕ}
    (hK : 1 ≤ K) (hM : 1 ≤ M) (hN : N = K * M) :
    statGridAux A0 B0 W N N ≤
      max
        (Finset.univ.sup fun q : Fin K ↦
          (∑ k ∈ Finset.range ((q.val + 1) * M), (A0 k).toNat) +
            boxGridLIS (fun i j ↦ (W i j).toNat) (q.val * M) N 0 N)
        (Finset.univ.sup fun q : Fin K ↦
          (∑ l ∈ Finset.range ((q.val + 1) * M), (B0 l).toNat) +
            boxGridLIS (fun i j ↦ (W i j).toNat) 0 N (q.val * M) N) := by
  rcases statGridAux_exit_le A0 B0 W N N with ⟨r, hr, hle⟩ | ⟨s, hs, hle⟩
  · obtain ⟨q, hq1, hq2⟩ := exists_exitBlock hK hM hN hr
    exact le_max_of_le_left (hle.trans ((Nat.add_le_add
      (Finset.sum_le_sum_of_subset (Finset.range_mono hq2))
      (boxGridLIS_mono_box _ hq1 le_rfl le_rfl le_rfl)).trans (Finset.le_sup (f := fun q : Fin K ↦
        (∑ k ∈ Finset.range ((q.val + 1) * M), (A0 k).toNat) +
          boxGridLIS (fun i j ↦ (W i j).toNat) (q.val * M) N 0 N) (Finset.mem_univ q))))
  · obtain ⟨q, hq1, hq2⟩ := exists_exitBlock hK hM hN hs
    exact le_max_of_le_right (hle.trans ((Nat.add_le_add
      (Finset.sum_le_sum_of_subset (Finset.range_mono hq2))
      (boxGridLIS_mono_box _ le_rfl le_rfl hq1 le_rfl)).trans (Finset.le_sup (f := fun q : Fin K ↦
        (∑ l ∈ Finset.range ((q.val + 1) * M), (B0 l).toNat) +
          boxGridLIS (fun i j ↦ (W i j).toNat) 0 N (q.val * M) N) (Finset.mem_univ q))))

end StationaryGrid

/-! ### Efron–Stein Variance Bound on Independent Binary Grids -/

section EfronSteinVariance

private def gridWeightOfFun {m n : ℕ} (Z : Fin m × Fin n → Bool) : ℕ → ℕ → ℕ :=
  fun i j ↦ if h : i < m ∧ j < n then (Z (⟨i, h.1⟩, ⟨j, h.2⟩)).toNat else 0

private lemma gridWeightOfFun_le_one {m n : ℕ} (Z : Fin m × Fin n → Bool) (i j : ℕ) :
    gridWeightOfFun Z i j ≤ 1 := by
  dsimp [gridWeightOfFun]; split_ifs <;> [exact Bool.toNat_le _; exact Nat.zero_le _]

private lemma gridWeightOfFun_update_eq {m n : ℕ} (Z : Fin m × Fin n → Bool)
    (p : Fin m × Fin n) (b₁ b₂ : Bool) (i j : ℕ) (hij : (i, j) ≠ (p.1.val, p.2.val)) :
    gridWeightOfFun (Function.update Z p b₁) i j =
      gridWeightOfFun (Function.update Z p b₂) i j := by
  dsimp [gridWeightOfFun]; split_ifs with h
  · have hne : (⟨i, h.1⟩, ⟨j, h.2⟩) ≠ p := fun heq ↦
      hij (Prod.ext (congrArg (fun x : Fin m × Fin n ↦ x.1.val) heq)
        (congrArg (fun x : Fin m × Fin n ↦ x.2.val) heq))
    rw [Function.update_of_ne hne, Function.update_of_ne hne]
  · rfl

private lemma boxGridLIS_gridWeightOfFun_le {m n : ℕ} (Z : Fin m × Fin n → Bool) :
    boxGridLIS (gridWeightOfFun Z) 0 m 0 n ≤ m * n :=
  (boxGridLIS_le_sum _ 0 m 0 n).trans ((Finset.sum_le_sum fun i _ ↦
    Finset.sum_le_sum fun j _ ↦ gridWeightOfFun_le_one Z i j).trans (by simp))

private lemma boxGridLIS_gridWeightOfFun_update_mono {m n : ℕ} (Z : Fin m × Fin n → Bool)
    (p : Fin m × Fin n) :
    boxGridLIS (gridWeightOfFun (Function.update Z p false)) 0 m 0 n ≤
      boxGridLIS (gridWeightOfFun (Function.update Z p true)) 0 m 0 n :=
  boxGridLIS_mono_weights (fun i j ↦ by
    by_cases hij : (i, j) = (p.1.val, p.2.val)
    · rcases hij with ⟨rfl, rfl⟩; simp [gridWeightOfFun, p.1.isLt, p.2.isLt]
    · exact (gridWeightOfFun_update_eq Z p false true i j hij).le) 0 m 0 n

/-- Measurability of the `boxGridLIS` functional on `Fin m × Fin n → Bool`. -/
theorem measurable_boxGridLIS_bool (m n : ℕ) :
    Measurable (fun Z : Fin m × Fin n → Bool ↦
      (boxGridLIS (fun i j ↦
        if h : i < m ∧ j < n then (Z (⟨i, h.1⟩, ⟨j, h.2⟩)).toNat else 0) 0 m 0 n : ℝ)) :=
  measurable_of_finite _

/-- Square-integrability of the `boxGridLIS` functional on `Fin m × Fin n → Bool` under any
finite measure. -/
theorem memLp_boxGridLIS_bool (m n : ℕ) (P : Measure (Fin m × Fin n → Bool))
    [IsFiniteMeasure P] :
    MemLp (fun Z : Fin m × Fin n → Bool ↦
      (boxGridLIS (fun i j ↦
        if h : i < m ∧ j < n then (Z (⟨i, h.1⟩, ⟨j, h.2⟩)).toNat else 0) 0 m 0 n : ℝ)) 2 P := by
  refine MemLp.of_bound (measurable_boxGridLIS_bool m n).aestronglyMeasurable ((m * n : ℕ) : ℝ)
    (Filter.Eventually.of_forall fun Z ↦ ?_)
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _)]
  exact Nat.cast_le.mpr (boxGridLIS_gridWeightOfFun_le Z)

private lemma evariance_bernoulli_update_le {m n : ℕ} (q : Fin m × Fin n → I)
    (Z : Fin m × Fin n → Bool) (p : Fin m × Fin n) :
    let f : (Fin m × Fin n → Bool) → ℝ := fun X ↦ (boxGridLIS (gridWeightOfFun X) 0 m 0 n : ℝ)
    evariance (fun y ↦ f (Function.update Z p y)) (bernoulliMeasure true false (q p)) ≤
      ENNReal.ofReal ((q p : ℝ) * (1 - (q p : ℝ)) *
        (f (Function.update Z p true) - f (Function.update Z p false))) := by
  intro f
  let Z₀ := Function.update Z p false; let Z₁ := Function.update Z p true
  let μp := bernoulliMeasure true false (q p)
  have hle01 : boxGridLIS (gridWeightOfFun Z₀) 0 m 0 n ≤
      boxGridLIS (gridWeightOfFun Z₁) 0 m 0 n := boxGridLIS_gridWeightOfFun_update_mono Z p
  have hle10 : boxGridLIS (gridWeightOfFun Z₁) 0 m 0 n ≤
      boxGridLIS (gridWeightOfFun Z₀) 0 m 0 n + 1 :=
    boxGridLIS_le_add_one_of_update (fun i j hij ↦ gridWeightOfFun_update_eq Z p true false i j hij)
      (by simp [gridWeightOfFun, p.1.isLt, p.2.isLt]) 0 m 0 n
  have hmem : MemLp (fun y ↦ f (Function.update Z p y)) 2 μp := MemLp.of_discrete
  rw [← ofReal_variance hmem]; refine ENNReal.ofReal_le_ofReal ?_; rw [variance_eq_sub hmem]
  have h1 : ∫ y, f (Function.update Z p y) ∂μp = (q p : ℝ) * f Z₁ + (1 - (q p : ℝ)) * f Z₀ := by
    rw [integral_bernoulliMeasure]; rfl
  have h2 : ∫ y, (f (Function.update Z p y)) ^ 2 ∂μp =
      (q p : ℝ) * (f Z₁) ^ 2 + (1 - (q p : ℝ)) * (f Z₀) ^ 2 := by
    rw [integral_bernoulliMeasure]; rfl
  change (∫ y, (f (Function.update Z p y)) ^ 2 ∂μp) - (∫ y, f (Function.update Z p y) ∂μp) ^ 2 ≤ _
  rw [h1, h2]
  rcases Nat.eq_or_lt_of_le hle01 with heq | hlt
  · have hf : f Z₁ = f Z₀ := by simp [f, heq]
    rw [hf]; exact le_of_eq (by ring)
  · have hsucc : boxGridLIS (gridWeightOfFun Z₁) 0 m 0 n =
        boxGridLIS (gridWeightOfFun Z₀) 0 m 0 n + 1 := by omega
    have hf : f Z₁ = f Z₀ + 1 := by dsimp only [f]; exact_mod_cast hsucc
    rw [hf]; exact le_of_eq (by ring)

private lemma sum_univ_update_bool {α : Type*} [Fintype α] [DecidableEq α]
    (p : α) (g : (α → Bool) → ℝ) :
    ∑ Z : α → Bool, g Z =
      ∑ Z ∈ Finset.univ.filter (fun X : α → Bool ↦ X p = false),
        (g Z + g (Function.update Z p true)) := by
  let Fset := Finset.univ.filter (fun X : α → Bool ↦ X p = false)
  let Tset := Finset.univ.filter (fun X : α → Bool ↦ X p = true)
  have hpart : (Finset.univ : Finset (α → Bool)) = Fset ∪ Tset := by
    ext Z; simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_filter, true_and, Fset, Tset]
    cases Z p <;> simp
  have hdisj : Disjoint Fset Tset := Finset.disjoint_filter.mpr fun Z _ h1 h2 ↦ by simp [h1] at h2
  rw [show (∑ Z : α → Bool, g Z) = ∑ Z ∈ Fset ∪ Tset, g Z by rw [← hpart],
    Finset.sum_union hdisj, Finset.sum_add_distrib]
  congr 1; change ∑ Z ∈ Tset, g Z = ∑ Z ∈ Fset, g (Function.update Z p true); symm
  refine Finset.sum_bij (fun Z _ ↦ Function.update Z p true) (fun Z _ ↦ by simp [Tset])
    (fun Z₁ hZ₁ Z₂ hZ₂ heq ↦ by
      funext r; by_cases hr : r = p
      · rw [hr, (Finset.mem_filter.mp hZ₁).2, (Finset.mem_filter.mp hZ₂).2]
      · simpa [Function.update_of_ne hr] using congrFun heq r)
    (fun Z hZ ↦ ⟨Function.update Z p false, by simp [Fset], by
      funext r; by_cases hr : r = p
      · rw [hr, Function.update_self, (Finset.mem_filter.mp hZ).2]
      · rw [Function.update_of_ne hr, Function.update_of_ne hr]⟩) (fun _ _ ↦ rfl)

private lemma coord_evariance_le_indicator {m n : ℕ} (q : Fin m → Fin n → I)
    (T : (Fin m × Fin n → Bool) → Finset (ℕ × ℕ))
    (hTsub : ∀ Z, T Z ⊆ Finset.Ico 0 m ×ˢ Finset.Ico 0 n) (hTc : ∀ Z, IsGridChain (T Z))
    (hTone : ∀ Z, ∀ r ∈ T Z, gridWeightOfFun Z r.1 r.2 = 1)
    (hTcard : ∀ Z, (T Z).card = boxGridLIS (gridWeightOfFun Z) 0 m 0 n) (p : Fin m × Fin n) :
    let μ : Fin m × Fin n → Measure Bool := fun r ↦ bernoulliMeasure true false (q r.1 r.2)
    let P := Measure.pi μ
    let f : (Fin m × Fin n → Bool) → ℝ := fun Z ↦ (boxGridLIS (gridWeightOfFun Z) 0 m 0 n : ℝ)
    (∫⁻ Z, evariance (fun y ↦ f (Function.update Z p y)) (μ p) ∂P).toReal ≤
      ∫ Z, (if (p.1.val, p.2.val) ∈ T Z then (1 : ℝ) else 0) ∂P := by
  intro μ P f
  have hlin_toReal :
      (∫⁻ Z, evariance (fun y ↦ f (Function.update Z p y)) (μ p) ∂P).toReal =
        ∑ Z : Fin m × Fin n → Bool,
          P.real {Z} * (evariance (fun y ↦ f (Function.update Z p y)) (μ p)).toReal := by
    rw [lintegral_fintype, ENNReal.toReal_sum fun Z _ ↦
      ENNReal.mul_ne_top (evariance_ne_top MemLp.of_discrete) (measure_ne_top _ _)]
    refine Finset.sum_congr rfl fun Z _ ↦ ?_; rw [ENNReal.toReal_mul, mul_comm, Measure.real]
  rw [hlin_toReal]
  have hpoint : ∀ Z : Fin m × Fin n → Bool,
      (evariance (fun y ↦ f (Function.update Z p y)) (μ p)).toReal ≤
        (q p.1 p.2 : ℝ) * (1 - (q p.1 p.2 : ℝ)) *
          (f (Function.update Z p true) - f (Function.update Z p false)) := fun Z ↦
    ENNReal.toReal_le_of_le_ofReal
      (mul_nonneg (mul_nonneg (unitInterval.nonneg _) (unitInterval.one_sub_nonneg _))
        (sub_nonneg.mpr (Nat.cast_le.mpr (boxGridLIS_gridWeightOfFun_update_mono Z p))))
      (evariance_bernoulli_update_le (fun r : Fin m × Fin n ↦ q r.1 r.2) Z p)
  refine (Finset.sum_le_sum fun Z _ ↦
    mul_le_mul_of_nonneg_left (hpoint Z) measureReal_nonneg).trans ?_
  rw [sum_univ_update_bool p]
  have hpair : ∀ Z ∈ Finset.univ.filter (fun X : Fin m × Fin n → Bool ↦ X p = false),
      P.real {Z} * ((q p.1 p.2 : ℝ) * (1 - (q p.1 p.2 : ℝ)) *
          (f (Function.update Z p true) - f (Function.update Z p false))) +
        P.real {Function.update Z p true} * ((q p.1 p.2 : ℝ) * (1 - (q p.1 p.2 : ℝ)) *
            (f (Function.update (Function.update Z p true) p true) -
              f (Function.update (Function.update Z p true) p false))) ≤
        P.real {Function.update Z p true} *
          (if (p.1.val, p.2.val) ∈ T (Function.update Z p true) then (1 : ℝ) else 0) := by
    intro Z hZ
    have hZp : Z p = false := (Finset.mem_filter.mp hZ).2
    have hZ0 : Function.update Z p false = Z := Function.update_eq_self_iff.mpr hZp.symm
    have hupd1 : Function.update (Function.update Z p true) p true = Function.update Z p true := by
      simp [Function.update_idem]
    have hupd0 : Function.update (Function.update Z p true) p false = Z := by
      rw [Function.update_idem, hZ0]
    rw [hZ0, hupd1, hupd0]; let Z₁ := Function.update Z p true
    have hPupd (b : Bool) : P.real {Function.update Z p b} =
        (if b then (q p.1 p.2 : ℝ) else 1 - (q p.1 p.2 : ℝ)) *
          ∏ r ∈ Finset.univ.erase p, (μ r).real {Z r} := by
      change (Measure.pi μ).real {Function.update Z p b} = _
      rw [Measure.real, Measure.pi_singleton, ENNReal.toReal_prod,
        ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ p)]
      congr 1
      · rw [← Measure.real, bernoulliMeasure_real_singleton (q p.1 p.2)]; simp
      · exact Finset.prod_congr rfl fun r hr ↦ by
          simp [Measure.real, Function.update_of_ne (Finset.mem_erase.mp hr).1]
    have hP0 : P.real {Z} =
        (1 - (q p.1 p.2 : ℝ)) * ∏ r ∈ Finset.univ.erase p, (μ r).real {Z r} := by
      simpa [hZ0] using hPupd false
    have hP1 : P.real {Z₁} = (q p.1 p.2 : ℝ) * ∏ r ∈ Finset.univ.erase p, (μ r).real {Z r} := by
      simpa [Z₁] using hPupd true
    have halg : P.real {Z} * ((q p.1 p.2 : ℝ) * (1 - (q p.1 p.2 : ℝ)) * (f Z₁ - f Z)) +
        P.real {Z₁} * ((q p.1 p.2 : ℝ) * (1 - (q p.1 p.2 : ℝ)) * (f Z₁ - f Z)) =
        (1 - (q p.1 p.2 : ℝ)) * P.real {Z₁} * (f Z₁ - f Z) := by rw [hP0, hP1]; ring
    rw [halg]
    have hdiff_le : f Z₁ - f Z ≤ if (p.1.val, p.2.val) ∈ T Z₁ then (1 : ℝ) else 0 := by
      by_cases hpT : (p.1.val, p.2.val) ∈ T Z₁
      · simp only [hpT, ↓reduceIte]
        have hle10 : boxGridLIS (gridWeightOfFun Z₁) 0 m 0 n ≤
            boxGridLIS (gridWeightOfFun Z) 0 m 0 n + 1 := by
          rw [← hZ0]; exact boxGridLIS_le_add_one_of_update
            (fun i j hij ↦ gridWeightOfFun_update_eq Z p true false i j hij)
            (by simp [gridWeightOfFun, p.1.isLt, p.2.isLt]) 0 m 0 n
        have : f Z₁ ≤ f Z + 1 := by dsimp only [f]; exact_mod_cast hle10
        linarith
      · simp only [hpT, ↓reduceIte]
        have hsumZ : ∑ r ∈ T Z₁, gridWeightOfFun Z r.1 r.2 = (T Z₁).card := by
          rw [Finset.card_eq_sum_ones]; refine Finset.sum_congr rfl fun r hr ↦ ?_
          have hne : (r.1, r.2) ≠ (p.1.val, p.2.val) := fun heq ↦ hpT (heq ▸ hr)
          rw [← hZ0, gridWeightOfFun_update_eq Z p false true r.1 r.2 hne]; exact hTone Z₁ r hr
        have hsupZ : ∑ r ∈ T Z₁, gridWeightOfFun Z r.1 r.2 ≤
            boxGridLIS (gridWeightOfFun Z) 0 m 0 n := by
          rw [boxGridLIS_eq_sup_chain]
          exact Finset.le_sup (f := fun U ↦ ∑ r ∈ U, gridWeightOfFun Z r.1 r.2)
            (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (hTsub Z₁), hTc Z₁⟩)
        have : f Z₁ ≤ f Z := by
          dsimp only [f]
          exact_mod_cast (show boxGridLIS (gridWeightOfFun Z₁) 0 m 0 n ≤
            boxGridLIS (gridWeightOfFun Z) 0 m 0 n by rw [← hTcard Z₁, ← hsumZ]; exact hsupZ)
        linarith
    have hnonneg : 0 ≤ f Z₁ - f Z := by
      have : f Z ≤ f Z₁ := by
        dsimp only [f]
        exact_mod_cast (show boxGridLIS (gridWeightOfFun Z) 0 m 0 n ≤
          boxGridLIS (gridWeightOfFun Z₁) 0 m 0 n by
            rw [← hZ0]; exact boxGridLIS_gridWeightOfFun_update_mono Z p)
      linarith
    have h1q : 1 - (q p.1 p.2 : ℝ) ≤ 1 := by linarith [unitInterval.nonneg (q p.1 p.2)]
    calc (1 - (q p.1 p.2 : ℝ)) * P.real {Z₁} * (f Z₁ - f Z)
        ≤ 1 * P.real {Z₁} * (f Z₁ - f Z) := by gcongr
      _ = P.real {Z₁} * (f Z₁ - f Z) := by rw [one_mul]
      _ ≤ P.real {Z₁} * (if (p.1.val, p.2.val) ∈ T Z₁ then (1 : ℝ) else 0) :=
          mul_le_mul_of_nonneg_left hdiff_le measureReal_nonneg
  refine (Finset.sum_le_sum hpair).trans ?_
  rw [integral_fintype Integrable.of_finite, sum_univ_update_bool p]
  refine Finset.sum_le_sum fun Z _ ↦ ?_
  simp only [smul_eq_mul, le_add_iff_nonneg_left]
  exact mul_nonneg measureReal_nonneg (by split_ifs <;> norm_num)

/-- Efron–Stein variance bound `Var[boxGridLIS] ≤ E[boxGridLIS]` on the canonical product of
independent Bernoulli entries on `Fin m × Fin n → Bool`. -/
theorem variance_boxGridLIS_bool_le (m n : ℕ) (q : Fin m → Fin n → I) :
    let P : Measure (Fin m × Fin n → Bool) :=
      Measure.pi fun p : Fin m × Fin n ↦ bernoulliMeasure true false (q p.1 p.2)
    let f : (Fin m × Fin n → Bool) → ℝ := fun Z ↦
      (boxGridLIS (fun i j ↦
        if h : i < m ∧ j < n then (Z (⟨i, h.1⟩, ⟨j, h.2⟩)).toNat else 0) 0 m 0 n : ℝ)
    variance f P ≤ ∫ Z, f Z ∂P := by
  intro P f
  let μ : Fin m × Fin n → Measure Bool := fun p ↦ bernoulliMeasure true false (q p.1 p.2)
  have hf_meas := measurable_boxGridLIS_bool m n; have hf_lp := memLp_boxGridLIS_bool m n P
  have hofReal : ENNReal.ofReal (variance f P) ≤
      ∑ p : Fin m × Fin n, ∫⁻ Z, evariance (fun y ↦ f (Function.update Z p y)) (μ p) ∂P := by
    rw [ofReal_variance hf_lp]; exact TauCeti.Probability.efronStein μ hf_meas hf_lp
  choose T hTsub hTc hTone hTcard using fun Z : Fin m × Fin n → Bool ↦
    exists_isGridChain_boxGridLIS_of_le_one (gridWeightOfFun_le_one Z) 0 m 0 n
  have hLInt_ne_top : ∀ p : Fin m × Fin n,
      (∫⁻ Z, evariance (fun y ↦ f (Function.update Z p y)) (μ p) ∂P) ≠ ⊤ := fun p ↦ by
    rw [lintegral_fintype]; exact ENNReal.sum_ne_top.mpr fun _ _ ↦
      ENNReal.mul_ne_top (evariance_ne_top MemLp.of_discrete) (measure_ne_top _ _)
  have hvar_toReal : variance f P ≤ ∑ p : Fin m × Fin n,
      (∫⁻ Z, evariance (fun y ↦ f (Function.update Z p y)) (μ p) ∂P).toReal := by
    have hle := ENNReal.toReal_mono (ENNReal.sum_ne_top.mpr fun p _ ↦ hLInt_ne_top p) hofReal
    rwa [ENNReal.toReal_ofReal (variance_nonneg f P),
      ENNReal.toReal_sum fun p _ ↦ hLInt_ne_top p] at hle
  calc variance f P
      ≤ ∑ p : Fin m × Fin n,
          (∫⁻ Z, evariance (fun y ↦ f (Function.update Z p y)) (μ p) ∂P).toReal := hvar_toReal
    _ ≤ ∑ p : Fin m × Fin n, ∫ Z, (if (p.1.val, p.2.val) ∈ T Z then (1 : ℝ) else 0) ∂P :=
        Finset.sum_le_sum fun p _ ↦ coord_evariance_le_indicator q T hTsub hTc hTone hTcard p
    _ = ∫ Z, (∑ p : Fin m × Fin n, if (p.1.val, p.2.val) ∈ T Z then (1 : ℝ) else 0) ∂P :=
        (integral_finsetSum _ fun _ _ ↦ Integrable.of_finite).symm
    _ = ∫ Z, f Z ∂P := by
        refine integral_congr_ae (Filter.Eventually.of_forall fun Z ↦ ?_)
        change (∑ p : Fin m × Fin n, if (p.1.val, p.2.val) ∈ T Z then (1 : ℝ) else 0) =
          ((boxGridLIS (gridWeightOfFun Z) 0 m 0 n : ℕ) : ℝ)
        rw [← hTcard Z, Finset.sum_boole]; congr 1
        let Q := Finset.univ.filter (fun p : Fin m × Fin n ↦ (p.1.val, p.2.val) ∈ T Z)
        have himg : Q.image (fun p : Fin m × Fin n ↦ (p.1.val, p.2.val)) = T Z := by
          ext r; simp only [Q, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
          refine ⟨fun ⟨p, hp, heq⟩ ↦ heq ▸ hp, fun hr ↦ ?_⟩
          have hbd := Finset.mem_product.mp (hTsub Z hr); simp only [Finset.mem_Ico] at hbd
          exact ⟨(⟨r.1, hbd.1.2⟩, ⟨r.2, hbd.2.2⟩), hr, rfl⟩
        have hinj : Function.Injective (fun p : Fin m × Fin n ↦ (p.1.val, p.2.val)) := by
          intro _ _ h; rcases Prod.mk.injEq .. |>.mp h with ⟨h1, h2⟩
          exact Prod.ext (Fin.ext h1) (Fin.ext h2)
        exact (Finset.card_image_of_injective Q hinj).symm.trans (congrArg Finset.card himg)

/-- Measurability of the `boxGridLIS` functional evaluated on a measurable binary grid
`Z : Fin m → Fin n → Ω → Bool`. -/
theorem measurable_boxGridLIS_iIndepFun {Ω : Type*} [MeasurableSpace Ω] {m n : ℕ}
    (Z : Fin m → Fin n → Ω → Bool) (hZ_meas : ∀ i j, Measurable (Z i j)) :
    Measurable (fun ω ↦
      (boxGridLIS (fun i j ↦
        if h : i < m ∧ j < n then (Z ⟨i, h.1⟩ ⟨j, h.2⟩ ω).toNat else 0) 0 m 0 n : ℝ)) :=
  (measurable_boxGridLIS_bool m n).comp (Measurable.of_eval fun p ↦ hZ_meas p.1 p.2)

/-- Square-integrability of the `boxGridLIS` functional evaluated on a measurable binary grid
`Z : Fin m → Fin n → Ω → Bool` under any finite measure. -/
theorem memLp_boxGridLIS_iIndepFun {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {m n : ℕ} (Z : Fin m → Fin n → Ω → Bool)
    (hZ_meas : ∀ i j, Measurable (Z i j)) :
    MemLp (fun ω ↦
      (boxGridLIS (fun i j ↦
        if h : i < m ∧ j < n then (Z ⟨i, h.1⟩ ⟨j, h.2⟩ ω).toNat else 0) 0 m 0 n : ℝ)) 2 P := by
  refine MemLp.of_bound (measurable_boxGridLIS_iIndepFun Z hZ_meas).aestronglyMeasurable
    ((m * n : ℕ) : ℝ) (Filter.Eventually.of_forall fun ω ↦ ?_)
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _)]
  exact Nat.cast_le.mpr (boxGridLIS_gridWeightOfFun_le fun p : Fin m × Fin n ↦ Z p.1 p.2 ω)

/-- Efron–Stein variance bound `Var[boxGridLIS] ≤ E[boxGridLIS]` for any mutually independent
family of binary grid random variables `Z : Fin m → Fin n → Ω → Bool`. -/
theorem variance_boxGridLIS_iIndepFun_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {m n : ℕ} (Z : Fin m → Fin n → Ω → Bool)
    (hZ_meas : ∀ i j, Measurable (Z i j))
    (hZ_ind : iIndepFun (fun p : Fin m × Fin n ↦ Z p.1 p.2) P) :
    variance (fun ω ↦
      (boxGridLIS (fun i j ↦
        if h : i < m ∧ j < n then (Z ⟨i, h.1⟩ ⟨j, h.2⟩ ω).toNat else 0) 0 m 0 n : ℝ)) P ≤
      ∫ ω, (boxGridLIS (fun i j ↦
        if h : i < m ∧ j < n then (Z ⟨i, h.1⟩ ⟨j, h.2⟩ ω).toNat else 0) 0 m 0 n : ℝ) ∂P := by
  let q : Fin m → Fin n → I := fun i j ↦
    ⟨P.real {ω | Z i j ω = true}, measureReal_nonneg, measureReal_le_one⟩
  have hLaw : ∀ p : Fin m × Fin n,
      HasLaw (Z p.1 p.2) (bernoulliMeasure true false (q p.1 p.2)) P := fun ⟨i, j⟩ ↦ by
    refine ⟨(hZ_meas i j).aemeasurable, ?_⟩
    rw [Measure.ext_iff_singleton]; intro b
    have hreal : (P.map (Z i j)).real {b} = (bernoulliMeasure true false (q i j)).real {b} := by
      rw [Measure.real, Measure.map_apply (hZ_meas i j) (MeasurableSet.singleton b), ← Measure.real,
        bernoulliMeasure_real_singleton]
      cases b
      · have hcompl : Z i j ⁻¹' {false} = (Z i j ⁻¹' {true})ᶜ := by ext ω; cases Z i j ω <;> simp
        rw [hcompl, measureReal_compl (hZ_meas i j (MeasurableSet.singleton true))]
        simp [q, Measure.real]; rfl
      · simp [q]; rfl
    rw [← ENNReal.ofReal_toReal (measure_ne_top (P.map (Z i j)) {b}),
      ← ENNReal.ofReal_toReal (measure_ne_top (bernoulliMeasure true false (q i j)) {b}),
      ← Measure.real, ← Measure.real, hreal]
  let Φ : Ω → (Fin m × Fin n → Bool) := fun ω p ↦ Z p.1 p.2 ω
  have hPi := hZ_ind.hasLaw_pi hLaw
  have hmp := hPi.measurePreserving (Measurable.of_eval fun p ↦ hZ_meas p.1 p.2)
  let f : (Fin m × Fin n → Bool) → ℝ := fun X ↦
    (boxGridLIS (fun i j ↦
      if h : i < m ∧ j < n then (X (⟨i, h.1⟩, ⟨j, h.2⟩)).toNat else 0) 0 m 0 n : ℝ)
  have hvar : variance (fun ω ↦ f (Φ ω)) P =
      variance f (Measure.pi fun p : Fin m × Fin n ↦ bernoulliMeasure true false (q p.1 p.2)) :=
    hmp.variance_fun_comp (measurable_boxGridLIS_bool m n).aemeasurable
  have hint : ∫ ω, f (Φ ω) ∂P =
      ∫ X, f X ∂(Measure.pi fun p : Fin m × Fin n ↦ bernoulliMeasure true false (q p.1 p.2)) :=
    hPi.integral_comp (measurable_boxGridLIS_bool m n).aestronglyMeasurable
  change variance (fun ω ↦ f (Φ ω)) P ≤ ∫ ω, f (Φ ω) ∂P
  rw [hvar, hint]; exact variance_boxGridLIS_bool_le m n q

end EfronSteinVariance

end ProbabilityTheory
