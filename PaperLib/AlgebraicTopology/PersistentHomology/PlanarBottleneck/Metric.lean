module

public import PaperLib.AlgebraicTopology.PersistentHomology.PlanarBottleneck.Basic
public import Mathlib.SetTheory.Cardinal.Finite

import Mathlib.Combinatorics.Hall.Finite

/-!
# Pseudometric Laws, Diagonal Invariance, Hall Bounds, and Sorted $y$-Axis Formulas

This module proves the pseudometric laws and scalar homogeneity of `planarBottleneckDist`,
$2$-equivalence with $L^\infty$ diagonal-padded bottleneck matching, reindexing and diagonal /
zero-padding invariance, the sorted $y$-axis $\ell_\infty$ formula, Hall marriage feasible-region
bijection bounds with a `Fin 1` diagonal-padded counterexample, lifespan projection contraction,
and disjoint-sum subadditivity.

## Main declarations

- `AlgebraicTopology.planarBottleneckDist_nonneg`, `AlgebraicTopology.planarBottleneckDist_self`,
  `AlgebraicTopology.planarBottleneckDist_comm`,
  `AlgebraicTopology.planarBottleneckDist_triangle`,
  `AlgebraicTopology.planarBottleneckDist_smul_of_nonneg`: pseudometric and homogeneity laws.
- `AlgebraicTopology.IsDiagBottleneckMatched.planarBottleneckDist_le_two_mul`,
  `AlgebraicTopology.isDiagBottleneckMatched_of_planarBottleneckDist_le`: $2$-equivalence with
  $L^\infty$ diagonal-padded bottleneck matching.
- `AlgebraicTopology.planarBottleneckDist_comp_equiv`,
  `AlgebraicTopology.planarBottleneckDist_sumElim_diagonal_right`,
  `AlgebraicTopology.planarBottleneckDist_sumElim_yAxisPoint_zero_left`: reindexing, diagonal,
  and zero-padding invariance.
- `AlgebraicTopology.planarBottleneckDist_yAxisPoint_eq_seqSupDist`,
  `AlgebraicTopology.exists_equiv_yAxisFeasibleRegion_and_le_bijectionBottleneckDist`,
  `AlgebraicTopology.exists_fin_one_yAxisFeasibleRegion_planarBottleneckDist_lt`: sorted $y$-axis
  formula, Hall marriage bijection lower bound, and diagonal-padded counterexample on `Fin 1`.
- `AlgebraicTopology.planarBottleneckDist_persistenceLifespan_le`,
  `AlgebraicTopology.planarBottleneckDist_sumElim_le_max`: lifespan projection contraction and
  disjoint-sum subadditivity.
-/

@[expose] public section

namespace AlgebraicTopology

/-! ### Pseudometric laws, diagonal invariance, sorted $y$-axis formula, and Hall bounds -/

section BottleneckProperties

variable {ι ι₁ ι₂ ι₃ κ κ₁ κ₂ ν : Type*}

/-- Nonnegativity of `planarBottleneckDist`. -/
theorem planarBottleneckDist_nonneg [Fintype ι₁] [Fintype ι₂]
    (D₁ : ι₁ → ℝ × ℝ) (D₂ : ι₂ → ℝ × ℝ) : 0 ≤ planarBottleneckDist D₁ D₂ :=
  (le_planarBottleneckDist_iff D₁ D₂ 0).mpr (planarMatchingCost_nonneg D₁ D₂)

/-- Reflexivity of `planarBottleneckDist`: $d_B(D, D) = 0$. -/
@[simp, grind =]
theorem planarBottleneckDist_self [Fintype ι] (D : ι → ℝ × ℝ) :
    planarBottleneckDist D D = 0 := by
  refine le_antisymm ?_ (planarBottleneckDist_nonneg D D)
  refine (planarBottleneckDist_le_planarMatchingCost D D (PEquiv.refl ι)).trans ?_
  exact planarMatchingCost_le_of_bounds le_rfl (by rintro i _ ⟨rfl⟩; simp) (by simp) (by simp)

/-- Symmetry of `planarBottleneckDist` across arbitrary finite index types. -/
theorem planarBottleneckDist_comm [Fintype ι₁] [Fintype ι₂]
    (D₁ : ι₁ → ℝ × ℝ) (D₂ : ι₂ → ℝ × ℝ) :
    planarBottleneckDist D₁ D₂ = planarBottleneckDist D₂ D₁ := by
  apply le_antisymm
  · obtain ⟨m, hm⟩ := exists_pequiv_planarMatchingCost_eq D₂ D₁
    rw [← hm, ← planarMatchingCost_symm]
    exact planarBottleneckDist_le_planarMatchingCost D₁ D₂ m.symm
  · obtain ⟨m, hm⟩ := exists_pequiv_planarMatchingCost_eq D₁ D₂
    rw [← hm, ← planarMatchingCost_symm]
    exact planarBottleneckDist_le_planarMatchingCost D₂ D₁ m.symm

/-- Triangle inequality for `planarBottleneckDist` across finite index types
$\iota_1, \iota_2, \iota_3$. -/
theorem planarBottleneckDist_triangle [Fintype ι₁] [Fintype ι₂] [Fintype ι₃]
    (D₁ : ι₁ → ℝ × ℝ) (D₂ : ι₂ → ℝ × ℝ) (D₃ : ι₃ → ℝ × ℝ) :
    planarBottleneckDist D₁ D₃ ≤
      planarBottleneckDist D₁ D₂ + planarBottleneckDist D₂ D₃ := by
  obtain ⟨m₁₂, hm₁₂⟩ := exists_pequiv_planarMatchingCost_eq D₁ D₂
  obtain ⟨m₂₃, hm₂₃⟩ := exists_pequiv_planarMatchingCost_eq D₂ D₃
  rw [← hm₁₂, ← hm₂₃]
  refine (planarBottleneckDist_le_planarMatchingCost D₁ D₃ (m₁₂.trans m₂₃)).trans ?_
  refine planarMatchingCost_le_of_bounds
    (add_nonneg (planarMatchingCost_nonneg D₁ D₂ m₁₂) (planarMatchingCost_nonneg D₂ D₃ m₂₃))
    (fun i k hik ↦ ?_) (fun i hi ↦ ?_) (fun k hk ↦ ?_)
  · rcases (PEquiv.trans_eq_some m₁₂ m₂₃ i k).mp hik with ⟨j, hij, hjk⟩
    have h1 := planarMatchingLeftCost_le_planarMatchingCost D₁ D₂ m₁₂ i
    have h2 := planarMatchingLeftCost_le_planarMatchingCost D₂ D₃ m₂₃ j
    rw [planarMatchingLeftCost_of_eq_some _ _ _ hij] at h1
    rw [planarMatchingLeftCost_of_eq_some _ _ _ hjk] at h2
    linarith [planarL1Dist_triangle (D₁ i) (D₂ j) (D₃ k)]
  · rcases h₁₂ : m₁₂ i with _ | j
    · have h1 := planarMatchingLeftCost_le_planarMatchingCost D₁ D₂ m₁₂ i
      rw [planarMatchingLeftCost_of_eq_none _ _ _ h₁₂] at h1
      linarith [planarMatchingCost_nonneg D₂ D₃ m₂₃]
    · have hjnone : m₂₃ j = none := by
        rcases h₂₃ : m₂₃ j with _ | k
        · rfl
        · exact absurd ((PEquiv.trans_eq_some m₁₂ m₂₃ i k).mpr ⟨j, h₁₂, h₂₃⟩) (by simp [hi])
      have h1 := planarMatchingLeftCost_le_planarMatchingCost D₁ D₂ m₁₂ i
      have h2 := planarMatchingLeftCost_le_planarMatchingCost D₂ D₃ m₂₃ j
      rw [planarMatchingLeftCost_of_eq_some _ _ _ h₁₂] at h1
      rw [planarMatchingLeftCost_of_eq_none _ _ _ hjnone] at h2
      linarith [(le_abs_self _).trans (abs_planarDiagL1Dist_sub_le (D₁ i) (D₂ j))]
  · rw [PEquiv.symm_trans_rev] at hk
    rcases h₂₃ : m₂₃.symm k with _ | j
    · have h2 := planarMatchingRightCost_le_planarMatchingCost D₂ D₃ m₂₃ k
      rw [planarMatchingRightCost_of_symm_eq_none _ _ _ h₂₃] at h2
      linarith [planarMatchingCost_nonneg D₁ D₂ m₁₂]
    · have hjnone : m₁₂.symm j = none := by
        rcases h₁₂ : m₁₂.symm j with _ | i
        · rfl
        · exact absurd ((PEquiv.trans_eq_some m₂₃.symm m₁₂.symm k i).mpr ⟨j, h₂₃, h₁₂⟩)
            (by simp [hk])
      have h1 := planarMatchingRightCost_le_planarMatchingCost D₁ D₂ m₁₂ j
      have h2 := planarMatchingRightCost_le_planarMatchingCost D₂ D₃ m₂₃ k
      rw [planarMatchingRightCost_of_symm_eq_none _ _ _ hjnone] at h1
      rw [planarMatchingRightCost_of_symm_eq_some _ _ _ h₂₃] at h2
      linarith [(le_abs_self _).trans (abs_planarDiagL1Dist_sub_le (D₃ k) (D₂ j)),
        planarL1Dist_comm (D₂ j) (D₃ k)]

private lemma planarMatchingLeftCost_smul_of_nonneg {c : ℝ} (hc : 0 ≤ c)
    (D₁ : ι₁ → ℝ × ℝ) (D₂ : ι₂ → ℝ × ℝ) (m : ι₁ ≃. ι₂) (i : ι₁) :
    planarMatchingLeftCost (c • D₁) (c • D₂) m i = c * planarMatchingLeftCost D₁ D₂ m i := by
  rcases h : m i with _ | j
  · rw [planarMatchingLeftCost_of_eq_none _ _ _ h, planarMatchingLeftCost_of_eq_none _ _ _ h]
    exact planarDiagL1Dist_smul_of_nonneg hc (D₁ i)
  · rw [planarMatchingLeftCost_of_eq_some _ _ _ h, planarMatchingLeftCost_of_eq_some _ _ _ h]
    exact planarL1Dist_smul_of_nonneg hc (D₁ i) (D₂ j)

private lemma planarMatchingRightCost_smul_of_nonneg {c : ℝ} (hc : 0 ≤ c)
    (D₁ : ι₁ → ℝ × ℝ) (D₂ : ι₂ → ℝ × ℝ) (m : ι₁ ≃. ι₂) (j : ι₂) :
    planarMatchingRightCost (c • D₁) (c • D₂) m j = c * planarMatchingRightCost D₁ D₂ m j := by
  rw [planarMatchingRightCost_eq_leftCost_symm, planarMatchingRightCost_eq_leftCost_symm]
  exact planarMatchingLeftCost_smul_of_nonneg hc D₂ D₁ m.symm j

private lemma planarMatchingCost_smul_of_nonneg [Fintype ι₁] [Fintype ι₂] {c : ℝ} (hc : 0 ≤ c)
    (D₁ : ι₁ → ℝ × ℝ) (D₂ : ι₂ → ℝ × ℝ) (m : ι₁ ≃. ι₂) :
    planarMatchingCost (c • D₁) (c • D₂) m = c * planarMatchingCost D₁ D₂ m := by
  apply le_antisymm
  · rw [planarMatchingCost_le_iff]
    refine ⟨mul_nonneg hc (planarMatchingCost_nonneg D₁ D₂ m), fun i ↦ ?_, fun j ↦ ?_⟩
    · rw [planarMatchingLeftCost_smul_of_nonneg hc]
      exact mul_le_mul_of_nonneg_left
        (planarMatchingLeftCost_le_planarMatchingCost D₁ D₂ m i) hc
    · rw [planarMatchingRightCost_smul_of_nonneg hc]
      exact mul_le_mul_of_nonneg_left
        (planarMatchingRightCost_le_planarMatchingCost D₁ D₂ m j) hc
  · rw [planarMatchingCost_def (D₁ := D₁) (D₂ := D₂), mul_max_of_nonneg _ _ hc, max_le_iff]
    constructor
    · split_ifs with h₁
      · obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_sup' h₁ (planarMatchingLeftCost D₁ D₂ m)
        rw [hi, ← planarMatchingLeftCost_smul_of_nonneg hc]
        exact planarMatchingLeftCost_le_planarMatchingCost (c • D₁) (c • D₂) m i
      · rw [mul_zero]; exact planarMatchingCost_nonneg _ _ _
    · split_ifs with h₂
      · obtain ⟨j, -, hj⟩ := Finset.exists_mem_eq_sup' h₂ (planarMatchingRightCost D₁ D₂ m)
        rw [hj, ← planarMatchingRightCost_smul_of_nonneg hc]
        exact planarMatchingRightCost_le_planarMatchingCost (c • D₁) (c • D₂) m j
      · rw [mul_zero]; exact planarMatchingCost_nonneg _ _ _

/-- Nonnegative scalar homogeneity $d_B(c \cdot D_1, c \cdot D_2) = c \, d_B(D_1, D_2)$ for
$c \ge 0$. -/
theorem planarBottleneckDist_smul_of_nonneg [Fintype ι₁] [Fintype ι₂] {c : ℝ} (hc : 0 ≤ c)
    (D₁ : ι₁ → ℝ × ℝ) (D₂ : ι₂ → ℝ × ℝ) :
    planarBottleneckDist (c • D₁) (c • D₂) = c * planarBottleneckDist D₁ D₂ := by
  apply le_antisymm
  · obtain ⟨m, hm⟩ := exists_pequiv_planarMatchingCost_eq D₁ D₂
    rw [← hm, ← planarMatchingCost_smul_of_nonneg hc]
    exact planarBottleneckDist_le_planarMatchingCost (c • D₁) (c • D₂) m
  · obtain ⟨m, hm⟩ := exists_pequiv_planarMatchingCost_eq (c • D₁) (c • D₂)
    rw [← hm, planarMatchingCost_smul_of_nonneg hc]
    exact mul_le_mul_of_nonneg_left (planarBottleneckDist_le_planarMatchingCost D₁ D₂ m) hc

/-- Every diagonal-padded $L^\infty$ bottleneck $\delta$-matching bounds `planarBottleneckDist`
above by $2\delta$. -/
theorem IsDiagBottleneckMatched.planarBottleneckDist_le_two_mul [Fintype ι₁] [Fintype ι₂]
    {D₁ : ι₁ → ℝ × ℝ} {D₂ : ι₂ → ℝ × ℝ} {δ : ℝ} (h : IsDiagBottleneckMatched D₁ D₂ δ) :
    planarBottleneckDist D₁ D₂ ≤ 2 * δ := by
  rcases (isDiagBottleneckMatched_iff D₁ D₂ δ).mp h with ⟨hδ, m, hpair, hleft, hright⟩
  refine (planarBottleneckDist_le_planarMatchingCost D₁ D₂ m).trans ?_
  refine planarMatchingCost_le_of_bounds (by linarith)
    (fun i j hij ↦ (planarL1Dist_le_two_mul_dist (D₁ i) (D₂ j)).trans (by linarith [hpair i j hij]))
    (fun i hi ↦ ?_) (fun j hj ↦ ?_)
  · rw [planarDiagL1Dist_eq_two_mul_dist_diagonalProj]; linarith [hleft i hi]
  · rw [planarDiagL1Dist_eq_two_mul_dist_diagonalProj]; linarith [hright j hj]

/-- Upper bound `planarBottleneckDist D₁ D₂ ≤ δ` implies `IsDiagBottleneckMatched D₁ D₂ δ`. -/
theorem isDiagBottleneckMatched_of_planarBottleneckDist_le [Fintype ι₁] [Fintype ι₂]
    {D₁ : ι₁ → ℝ × ℝ} {D₂ : ι₂ → ℝ × ℝ} {δ : ℝ} (h : planarBottleneckDist D₁ D₂ ≤ δ) :
    IsDiagBottleneckMatched D₁ D₂ δ := by
  obtain ⟨m, hm⟩ := exists_pequiv_planarMatchingCost_eq D₁ D₂
  have hmδ : planarMatchingCost D₁ D₂ m ≤ δ := hm.trans_le h
  rcases (planarMatchingCost_le_iff D₁ D₂ m δ).mp hmδ with ⟨hδ, hL, hR⟩
  rw [isDiagBottleneckMatched_iff]
  refine ⟨hδ, m, fun i j hij ↦ ?_, fun i hi ↦ ?_, fun j hj ↦ ?_⟩
  · exact (dist_le_planarL1Dist (D₁ i) (D₂ j)).trans
      ((planarMatchingLeftCost_of_eq_some D₁ D₂ m hij).symm ▸ hL i)
  · have hLi := planarMatchingLeftCost_of_eq_none D₁ D₂ m hi ▸ hL i
    rw [planarDiagL1Dist_eq_two_mul_dist_diagonalProj] at hLi
    linarith [(dist_nonneg : 0 ≤ dist (D₁ i) (diagonalProj (D₁ i)))]
  · have hRj := planarMatchingRightCost_of_symm_eq_none D₁ D₂ m hj ▸ hR j
    rw [planarDiagL1Dist_eq_two_mul_dist_diagonalProj] at hRj
    linarith [(dist_nonneg : 0 ≤ dist (D₂ j) (diagonalProj (D₂ j)))]

private lemma planarBottleneckDist_comp_equiv_le [Fintype ι₁] [Fintype ι₂] [Fintype κ₁]
    [Fintype κ₂] (D₁ : ι₁ → ℝ × ℝ) (D₂ : ι₂ → ℝ × ℝ) (e₁ : κ₁ ≃ ι₁) (e₂ : κ₂ ≃ ι₂) :
    planarBottleneckDist (D₁ ∘ e₁) (D₂ ∘ e₂) ≤ planarBottleneckDist D₁ D₂ := by
  obtain ⟨m, hm⟩ := exists_pequiv_planarMatchingCost_eq D₁ D₂
  rw [← hm]
  let m' : κ₁ ≃. κ₂ := e₁.toPEquiv.trans (m.trans e₂.symm.toPEquiv)
  refine (planarBottleneckDist_le_planarMatchingCost (D₁ ∘ e₁) (D₂ ∘ e₂) m').trans ?_
  refine planarMatchingCost_le_of_bounds (planarMatchingCost_nonneg D₁ D₂ m)
    (fun k₁ k₂ hk ↦ ?_) (fun k₁ hk ↦ ?_) (fun k₂ hk ↦ ?_)
  · rcases (PEquiv.trans_eq_some _ _ k₁ k₂).mp hk with ⟨i₁, hi₁, hm₂⟩
    simp only [Equiv.toPEquiv_apply, Option.some.injEq] at hi₁; subst hi₁
    rcases (PEquiv.trans_eq_some _ _ (e₁ k₁) k₂).mp hm₂ with ⟨i₂, hmi, hi₂⟩
    simp only [Equiv.toPEquiv_apply, Option.some.injEq] at hi₂; subst hi₂
    have hL := planarMatchingLeftCost_le_planarMatchingCost D₁ D₂ m (e₁ k₁)
    rw [planarMatchingLeftCost_of_eq_some _ _ _ hmi] at hL
    simpa [Function.comp_apply, Equiv.apply_symm_apply] using hL
  · have hnone : m (e₁ k₁) = none := by
      rcases hopt : m (e₁ k₁) with _ | i₂
      · rfl
      · have hsome : m' k₁ = some (e₂.symm i₂) :=
          (PEquiv.trans_eq_some _ _ _ _).mpr ⟨e₁ k₁, rfl,
            (PEquiv.trans_eq_some _ _ _ _).mpr ⟨i₂, hopt, rfl⟩⟩
        exact absurd hsome (by simp [hk])
    simpa [hnone] using planarMatchingLeftCost_le_planarMatchingCost D₁ D₂ m (e₁ k₁)
  · have hnone : m.symm (e₂ k₂) = none := by
      rcases hopt : m.symm (e₂ k₂) with _ | i₁
      · rfl
      · have hsome : m'.symm k₂ = some (e₁.symm i₁) := by
          rw [PEquiv.eq_some_iff]
          exact (PEquiv.trans_eq_some _ _ _ _).mpr ⟨i₁, by simp,
            (PEquiv.trans_eq_some _ _ _ _).mpr ⟨e₂ k₂, (m.eq_some_iff).mp hopt, by simp⟩⟩
        exact absurd hsome (by simp [hk])
    simpa [hnone] using planarMatchingRightCost_le_planarMatchingCost D₁ D₂ m (e₂ k₂)

/-- Bijective reindexing invariance of `planarBottleneckDist` along $e_1 : \kappa_1 \simeq \iota_1$
and $e_2 : \kappa_2 \simeq \iota_2$. -/
theorem planarBottleneckDist_comp_equiv [Fintype ι₁] [Fintype ι₂] [Fintype κ₁] [Fintype κ₂]
    (D₁ : ι₁ → ℝ × ℝ) (D₂ : ι₂ → ℝ × ℝ) (e₁ : κ₁ ≃ ι₁) (e₂ : κ₂ ≃ ι₂) :
    planarBottleneckDist (D₁ ∘ e₁) (D₂ ∘ e₂) = planarBottleneckDist D₁ D₂ := by
  refine le_antisymm (planarBottleneckDist_comp_equiv_le D₁ D₂ e₁ e₂) ?_
  have heq₁ : (D₁ ∘ e₁) ∘ e₁.symm = D₁ := funext fun _ ↦ by simp
  have heq₂ : (D₂ ∘ e₂) ∘ e₂.symm = D₂ := funext fun _ ↦ by simp
  simpa [heq₁, heq₂] using planarBottleneckDist_comp_equiv_le (D₁ ∘ e₁) (D₂ ∘ e₂) e₁.symm e₂.symm

/-- Left reindexing invariance of `planarBottleneckDist`. -/
theorem planarBottleneckDist_comp_equiv_left [Fintype ι₁] [Fintype ι₂] [Fintype κ₁]
    (D₁ : ι₁ → ℝ × ℝ) (D₂ : ι₂ → ℝ × ℝ) (e₁ : κ₁ ≃ ι₁) :
    planarBottleneckDist (D₁ ∘ e₁) D₂ = planarBottleneckDist D₁ D₂ :=
  planarBottleneckDist_comp_equiv D₁ D₂ e₁ (Equiv.refl ι₂)

/-- Right reindexing invariance of `planarBottleneckDist`. -/
theorem planarBottleneckDist_comp_equiv_right [Fintype ι₁] [Fintype ι₂] [Fintype κ₂]
    (D₁ : ι₁ → ℝ × ℝ) (D₂ : ι₂ → ℝ × ℝ) (e₂ : κ₂ ≃ ι₂) :
    planarBottleneckDist D₁ (D₂ ∘ e₂) = planarBottleneckDist D₁ D₂ :=
  planarBottleneckDist_comp_equiv D₁ D₂ (Equiv.refl ι₁) e₂

/-- Right diagonal disjoint-union invariance: $d_B(D_1, D_2 \sqcup \Delta_K) = d_B(D_1, D_2)$
whenever every $\Delta_K(k)$ lies on `Set.diagonal ℝ`. -/
theorem planarBottleneckDist_sumElim_diagonal_right [Fintype ι₁] [Fintype ι₂] [Fintype κ]
    (D₁ : ι₁ → ℝ × ℝ) (D₂ : ι₂ → ℝ × ℝ) {ΔK : κ → ℝ × ℝ}
    (hΔ : ∀ k : κ, ΔK k ∈ Set.diagonal ℝ) :
    planarBottleneckDist D₁ (Sum.elim D₂ ΔK) = planarBottleneckDist D₁ D₂ := by
  apply le_antisymm
  · obtain ⟨m, hm⟩ := exists_pequiv_planarMatchingCost_eq D₁ D₂
    rw [← hm]
    let m' : ι₁ ≃. (ι₂ ⊕ κ) :=
      { toFun := fun i ↦ (m i).map Sum.inl
        invFun := Sum.elim m.symm fun _ ↦ none
        inv := fun i x ↦ by
          rcases x with j | k
          · rcases h : m i with _ | j' <;> simp [h, m.eq_some_iff]
          · rcases h : m i with _ | j' <;> simp }
    refine (planarBottleneckDist_le_planarMatchingCost D₁ (Sum.elim D₂ ΔK) m').trans ?_
    refine planarMatchingCost_le_of_bounds (planarMatchingCost_nonneg D₁ D₂ m)
      (fun i x hx ↦ ?_) (fun i hi ↦ ?_) (fun x hx ↦ ?_)
    · change (m i).map Sum.inl = some x at hx
      rw [Option.map_eq_some_iff] at hx
      rcases hx with ⟨j, h, rfl⟩
      have hL := planarMatchingLeftCost_le_planarMatchingCost D₁ D₂ m i
      rwa [planarMatchingLeftCost_of_eq_some _ _ _ h] at hL
    · change (m i).map Sum.inl = none at hi
      rw [Option.map_eq_none_iff] at hi
      simpa [hi] using planarMatchingLeftCost_le_planarMatchingCost D₁ D₂ m i
    · rcases x with j | k
      · have hj : m.symm j = none := hx
        simpa [hj] using planarMatchingRightCost_le_planarMatchingCost D₁ D₂ m j
      · dsimp only [Sum.elim_inr]
        rw [planarDiagL1Dist_of_mem_diagonal (hΔ k)]
        exact planarMatchingCost_nonneg D₁ D₂ m
  · obtain ⟨m', hm'⟩ := exists_pequiv_planarMatchingCost_eq D₁ (Sum.elim D₂ ΔK)
    rw [← hm']
    let m : ι₁ ≃. ι₂ :=
      { toFun := fun i ↦ match m' i with
          | some (Sum.inl j) => some j
          | _ => none
        invFun := fun j ↦ m'.symm (Sum.inl j)
        inv := fun i j ↦ by
          rw [m'.eq_some_iff]
          rcases h : m' i with _ | (j' | k) <;> simp }
    refine (planarBottleneckDist_le_planarMatchingCost D₁ D₂ m).trans ?_
    refine planarMatchingCost_le_of_bounds (planarMatchingCost_nonneg D₁ (Sum.elim D₂ ΔK) m')
      (fun i j hij ↦ ?_) (fun i hi ↦ ?_) (fun j hj ↦ ?_)
    · rcases h : m' i with _ | (j' | k)
      · simp [m, h] at hij
      · have hjj : j' = j := Option.some.inj (by simpa [m, h] using hij)
        subst hjj
        have hL := planarMatchingLeftCost_le_planarMatchingCost D₁ (Sum.elim D₂ ΔK) m' i
        rwa [planarMatchingLeftCost_of_eq_some _ _ _ h] at hL
      · simp [m, h] at hij
    · rcases h : m' i with _ | (j' | k)
      · simpa [h] using planarMatchingLeftCost_le_planarMatchingCost D₁ (Sum.elim D₂ ΔK) m' i
      · simp [m, h] at hi
      · have hcost := planarMatchingLeftCost_le_planarMatchingCost D₁ (Sum.elim D₂ ΔK) m' i
        rw [planarMatchingLeftCost_of_eq_some _ _ _ h] at hcost
        exact (planarDiagL1Dist_le_planarL1Dist_of_mem_diagonal (D₁ i) (hΔ k)).trans hcost
    · have hj' : m'.symm (Sum.inl j) = none := hj
      simpa [hj'] using
        planarMatchingRightCost_le_planarMatchingCost D₁ (Sum.elim D₂ ΔK) m' (Sum.inl j)

/-- Left diagonal disjoint-union invariance: $d_B(\Delta_K \sqcup D_1, D_2) = d_B(D_1, D_2)$
whenever every $\Delta_K(k)$ lies on `Set.diagonal ℝ`. -/
theorem planarBottleneckDist_sumElim_diagonal_left [Fintype ι₁] [Fintype ι₂] [Fintype κ]
    (D₁ : ι₁ → ℝ × ℝ) (D₂ : ι₂ → ℝ × ℝ) {ΔK : κ → ℝ × ℝ}
    (hΔ : ∀ k : κ, ΔK k ∈ Set.diagonal ℝ) :
    planarBottleneckDist (Sum.elim ΔK D₁) D₂ = planarBottleneckDist D₁ D₂ := by
  have hswap : Sum.elim ΔK D₁ = Sum.elim D₁ ΔK ∘ Equiv.sumComm κ ι₁ :=
    funext fun x ↦ by rcases x with k | i <;> rfl
  rw [hswap, planarBottleneckDist_comp_equiv_left, planarBottleneckDist_comm,
    planarBottleneckDist_sumElim_diagonal_right D₂ D₁ hΔ, planarBottleneckDist_comm]

/-- Invariance of `planarBottleneckDist` under left zero-padding of a $y$-axis sequence. -/
theorem planarBottleneckDist_sumElim_yAxisPoint_zero_left [Fintype ι₁] [Fintype ι₂] [Fintype κ]
    (a : ι₁ → ℝ) (D₂ : ι₂ → ℝ × ℝ) :
    planarBottleneckDist (Sum.elim (fun _ : κ ↦ yAxisPoint 0) (yAxisPoint ∘ a)) D₂ =
      planarBottleneckDist (yAxisPoint ∘ a) D₂ :=
  planarBottleneckDist_sumElim_diagonal_left (yAxisPoint ∘ a) D₂
    fun _ ↦ yAxisPoint_zero_mem_diagonal

/-- On a shared finite index type $\iota$, `planarBottleneckDist` is bounded above by
`planarBijectionBottleneckDist`. -/
theorem planarBottleneckDist_le_planarBijectionBottleneckDist [Fintype ι]
    (D₁ D₂ : ι → ℝ × ℝ) :
    planarBottleneckDist D₁ D₂ ≤ planarBijectionBottleneckDist D₁ D₂ := by
  obtain ⟨σ, hσ⟩ := exists_perm_bijectionMatchingCost_eq planarL1Dist D₁ D₂
  rw [planarBijectionBottleneckDist_def, ← hσ]
  refine (planarBottleneckDist_le_planarMatchingCost D₁ D₂ σ.toPEquiv).trans ?_
  refine planarMatchingCost_le_of_bounds
    (bijectionMatchingCost_nonneg (fun _ _ ↦ planarL1Dist_nonneg _ _) σ)
    (fun i j hij ↦ ?_) (by simp) (fun j hj ↦ by rw [← Equiv.toPEquiv_symm] at hj; simp at hj)
  simp only [Equiv.toPEquiv_apply, Option.some.injEq] at hij; subst hij
  exact apply_le_bijectionMatchingCost planarL1Dist D₁ D₂ σ i

/-- For nonnegative $y$-axis sequences $a, b : \iota \to \mathbb{R}_{\ge 0}$, diagonal-padded
`planarBottleneckDist` coincides with `planarBijectionBottleneckDist`. -/
theorem planarBottleneckDist_yAxisPoint_eq_bijection [Fintype ι] {a b : ι → ℝ}
    (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i) :
    planarBottleneckDist (yAxisPoint ∘ a) (yAxisPoint ∘ b) =
      planarBijectionBottleneckDist (yAxisPoint ∘ a) (yAxisPoint ∘ b) := by
  refine le_antisymm (planarBottleneckDist_le_planarBijectionBottleneckDist _ _) ?_
  classical
  obtain ⟨m, hm⟩ := exists_pequiv_planarMatchingCost_eq (yAxisPoint ∘ a) (yAxisPoint ∘ b)
  rw [← hm, planarBijectionBottleneckDist_def]
  let eSome : {i : ι // (m i).isSome} ≃ {j : ι // (m.symm j).isSome} :=
    { toFun := fun ⟨i, hi⟩ ↦ ⟨Option.get (m i) hi, m.isSome_symm_get hi⟩
      invFun := fun ⟨j, hj⟩ ↦ ⟨Option.get (m.symm j) hj, m.symm.isSome_symm_get hj⟩
      left_inv := fun ⟨i, hi⟩ ↦ by
        apply Subtype.ext
        have hsome : m i = some (Option.get (m i) hi) := (Option.some_get hi).symm
        have hsymm : m.symm (Option.get (m i) hi) = some i := (m.eq_some_iff).mpr hsome
        simp [hsymm]
      right_inv := fun ⟨j, hj⟩ ↦ by
        apply Subtype.ext
        have hsome : m.symm j = some (Option.get (m.symm j) hj) := (Option.some_get hj).symm
        have hfwd : m (Option.get (m.symm j) hj) = some j := (m.eq_some_iff).mp hsome
        simp [hfwd] }
  have hcard : Fintype.card {i : ι // ¬(m i).isSome} =
      Fintype.card {j : ι // ¬(m.symm j).isSome} :=
    Fintype.card_compl_eq_card_compl (fun i : ι ↦ (m i).isSome) (fun j : ι ↦ (m.symm j).isSome)
      (Fintype.card_congr eSome)
  let eNone : {i : ι // ¬(m i).isSome} ≃ {j : ι // ¬(m.symm j).isSome} :=
    Fintype.equivOfCardEq hcard
  let σ : Equiv.Perm ι :=
    { toFun := fun i ↦ if hi : (m i).isSome then (eSome ⟨i, hi⟩).val else (eNone ⟨i, hi⟩).val
      invFun := fun j ↦
        if hj : (m.symm j).isSome then (eSome.symm ⟨j, hj⟩).val else (eNone.symm ⟨j, hj⟩).val
      left_inv := fun i ↦ by
        by_cases hi : (m i).isSome
        · have hj : (m.symm (eSome ⟨i, hi⟩).val).isSome := (eSome ⟨i, hi⟩).property
          simp [hi, hj]
        · have hj : ¬(m.symm (eNone ⟨i, hi⟩).val).isSome := (eNone ⟨i, hi⟩).property
          simp [hi, hj]
      right_inv := fun j ↦ by
        by_cases hj : (m.symm j).isSome
        · have hi : (m (eSome.symm ⟨j, hj⟩).val).isSome := (eSome.symm ⟨j, hj⟩).property
          simp [hj, hi]
        · have hi : ¬(m (eNone.symm ⟨j, hj⟩).val).isSome := (eNone.symm ⟨j, hj⟩).property
          simp [hj, hi] }
  refine (bijectionBottleneckDist_le_bijectionMatchingCost _ _ _ σ).trans ?_
  refine bijectionMatchingCost_le (planarMatchingCost_nonneg _ _ m) fun i ↦ ?_
  by_cases hi : (m i).isSome
  · have hσ : σ i = Option.get (m i) hi := dite_eq_left hi
    have hmi : m i = some (σ i) := by rw [hσ]; exact (Option.some_get hi).symm
    have hL := planarMatchingLeftCost_le_planarMatchingCost (yAxisPoint ∘ a) (yAxisPoint ∘ b) m i
    rwa [planarMatchingLeftCost_of_eq_some _ _ _ hmi] at hL
  · have hσ : σ i = (eNone ⟨i, hi⟩).val := dite_eq_right hi
    have hmi : m i = none := by rcases h : m i with _ | j <;> [rfl; exact absurd (by simp [h]) hi]
    have hmj_not : ¬(m.symm (σ i)).isSome := hσ ▸ (eNone ⟨i, hi⟩).property
    have hmj : m.symm (σ i) = none := by
      rcases h : m.symm (σ i) with _ | i' <;> [rfl; exact absurd (by simp [h]) hmj_not]
    have hL := planarMatchingLeftCost_le_planarMatchingCost (yAxisPoint ∘ a) (yAxisPoint ∘ b) m i
    have hR :=
      planarMatchingRightCost_le_planarMatchingCost (yAxisPoint ∘ a) (yAxisPoint ∘ b) m (σ i)
    simp only [Function.comp_apply, hmi, planarMatchingLeftCost_of_eq_none,
      planarDiagL1Dist_yAxisPoint, abs_of_nonneg (ha i)] at hL
    simp only [Function.comp_apply, hmj, planarMatchingRightCost_of_symm_eq_none,
      planarDiagL1Dist_yAxisPoint, abs_of_nonneg (hb (σ i))] at hR
    simp only [Function.comp_apply, planarL1Dist_yAxisPoint, abs_sub_le_iff]
    exact ⟨by linarith [ha i, hb (σ i)], by linarith [ha i, hb (σ i)]⟩

private lemma exists_le_and_perm_ge [Finite ι] [LinearOrder ι] (σ : Equiv.Perm ι) (k : ι) :
    ∃ i : ι, i ≤ k ∧ k ≤ σ i := by
  classical
  cases nonempty_fintype ι
  let L : Finset ι := Finset.univ.filter (· ≤ k)
  let R : Finset ι := Finset.univ.filter (k ≤ ·)
  have hLR_univ : L ∪ R = Finset.univ := by
    ext x
    simp only [L, R, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    exact le_total x k
  have hkLR : k ∈ L ∩ R := by simp [L, R]
  have hpos_LR : 0 < (L ∩ R).card := Finset.card_pos.mpr ⟨k, hkLR⟩
  have hsum_LR : L.card + R.card = Fintype.card ι + (L ∩ R).card := by
    have h := (Finset.card_union_add_card_inter L R).symm
    rwa [hLR_univ, Finset.card_univ] at h
  let L' : Finset ι := L.map σ.toEmbedding
  have hcard_L' : L'.card = L.card := Finset.card_map _
  have hle_univ : (L' ∪ R).card ≤ Fintype.card ι := Finset.card_le_univ _
  have hsum_L'R := Finset.card_union_add_card_inter L' R
  have hpos_inter : 0 < (L' ∩ R).card := by omega
  obtain ⟨j, hj⟩ := Finset.card_pos.mp hpos_inter
  rcases Finset.mem_inter.mp hj with ⟨hjL', hjR⟩
  rcases Finset.mem_map.mp hjL' with ⟨i, hiL, hij⟩
  exact ⟨i, (Finset.mem_filter.mp hiL).2, hij ▸ (Finset.mem_filter.mp hjR).2⟩

/-- Sorted $y$-axis bottleneck formula: on a finite linearly ordered index type $\iota$, for
monotone sequences $a, b : \iota \to \mathbb{R}$,
$d_{B, \mathrm{bij}}^{\ell_1}(\overline{a}, \overline{b}) = \|a - b\|_\infty$. -/
theorem planarBijectionBottleneckDist_yAxisPoint_eq_seqSupDist [Fintype ι] [LinearOrder ι]
    {a b : ι → ℝ} (ha : Monotone a) (hb : Monotone b) :
    planarBijectionBottleneckDist (yAxisPoint ∘ a) (yAxisPoint ∘ b) = seqSupDist a b := by
  rw [planarBijectionBottleneckDist_def]
  apply le_antisymm
  · refine (bijectionBottleneckDist_le_bijectionMatchingCost _ _ _ (Equiv.refl ι)).trans ?_
    refine bijectionMatchingCost_le (seqSupDist_nonneg a b) fun i ↦ ?_
    simpa using abs_sub_le_seqSupDist a b i
  · rw [le_bijectionBottleneckDist_iff]
    intro σ
    rw [seqSupDist_le_iff]
    refine ⟨bijectionMatchingCost_nonneg (fun _ _ ↦ planarL1Dist_nonneg _ _) σ, fun k ↦ ?_⟩
    have hc0 : 0 ≤ bijectionMatchingCost planarL1Dist (yAxisPoint ∘ a) (yAxisPoint ∘ b) σ :=
      bijectionMatchingCost_nonneg (fun _ _ ↦ planarL1Dist_nonneg _ _) σ
    rcases le_total (a k) (b k) with hle | hge
    · obtain ⟨i, hik, hkσ⟩ := exists_le_and_perm_ge σ k
      have hcost := apply_le_bijectionMatchingCost planarL1Dist (yAxisPoint ∘ a) (yAxisPoint ∘ b)
        σ i
      simp only [Function.comp_apply, planarL1Dist_yAxisPoint] at hcost
      have habs : b (σ i) - a i ≤ |a i - b (σ i)| := by
        rw [abs_sub_comm]; exact le_abs_self _
      rw [abs_sub_le_iff]
      exact ⟨by linarith, by linarith [ha hik, hb hkσ]⟩
    · obtain ⟨j, hjk, hkσ⟩ := exists_le_and_perm_ge σ.symm k
      let i : ι := σ.symm j
      have hσi : σ i = j := Equiv.apply_symm_apply σ j
      have hcost := apply_le_bijectionMatchingCost planarL1Dist (yAxisPoint ∘ a) (yAxisPoint ∘ b)
        σ i
      simp only [Function.comp_apply, planarL1Dist_yAxisPoint] at hcost
      have hbi : b (σ i) ≤ b k := hσi ▸ hb hjk
      rw [abs_sub_le_iff]
      exact ⟨by linarith [ha hkσ, le_abs_self (a i - b (σ i))], by linarith⟩

/-- Sorted nonnegative $y$-axis formula for diagonal-padded `planarBottleneckDist`. -/
theorem planarBottleneckDist_yAxisPoint_eq_seqSupDist [Fintype ι] [LinearOrder ι]
    {a b : ι → ℝ} (ha : Monotone a) (hb : Monotone b) (ha0 : ∀ i, 0 ≤ a i) (hb0 : ∀ i, 0 ≤ b i) :
    planarBottleneckDist (yAxisPoint ∘ a) (yAxisPoint ∘ b) = seqSupDist a b := by
  rw [planarBottleneckDist_yAxisPoint_eq_bijection ha0 hb0,
    planarBijectionBottleneckDist_yAxisPoint_eq_seqSupDist ha hb]

/-- Hall marriage feasible-region bijection bound: if $|\kappa| = |\nu|$ and every subset
$S \subseteq \kappa$ has at least $|S|$ feasible targets in $\nu$, there exists $e : \kappa \simeq
\nu$ with $D_2(e(k)) \in F_{\overline{s(k)}}$ and
$d_{B, \mathrm{bij}}^{\ell_1}(\overline{t}, \overline{s}) \le
d_{B, \mathrm{bij}}^{\ell_1}(\overline{t}, D_2 \circ e)$. -/
theorem exists_equiv_yAxisFeasibleRegion_and_le_bijectionBottleneckDist
    [Fintype κ] [Fintype ν] {D₂ : ν → ℝ × ℝ} {s t : κ → ℝ}
    (hcard : Fintype.card κ = Fintype.card ν)
    (hhall : ∀ S : Finset κ,
      S.card ≤ Nat.card {v : ν // ∃ k ∈ S, D₂ v ∈ yAxisFeasibleRegion (s k)}) :
    ∃ e : κ ≃ ν, (∀ k : κ, D₂ (e k) ∈ yAxisFeasibleRegion (s k)) ∧
      planarBijectionBottleneckDist (yAxisPoint ∘ t) (yAxisPoint ∘ s) ≤
        planarBijectionBottleneckDist (yAxisPoint ∘ t) (D₂ ∘ e) := by
  classical
  let N : κ → Finset ν := fun k ↦ Finset.univ.filter fun v ↦ D₂ v ∈ yAxisFeasibleRegion (s k)
  have hcond : ∀ S : Finset κ, S.card ≤ (S.biUnion N).card := fun S ↦ by
    have heq : Nat.card {v : ν // ∃ k ∈ S, D₂ v ∈ yAxisFeasibleRegion (s k)} =
        (S.biUnion N).card :=
      Nat.subtype_card (S.biUnion N) fun v ↦ by simp [N, Finset.mem_biUnion]
    exact heq ▸ hhall S
  obtain ⟨f, hfinj, hfmem⟩ := (Finset.all_card_le_biUnion_card_iff_existsInjective' N).mp hcond
  have hfbij : Function.Bijective f :=
    (Fintype.bijective_iff_injective_and_card f).mpr ⟨hfinj, hcard⟩
  let e : κ ≃ ν := Equiv.ofBijective f hfbij
  have he : ∀ k : κ, D₂ (e k) ∈ yAxisFeasibleRegion (s k) := fun k ↦
    (Finset.mem_filter.mp (hfmem k)).2
  refine ⟨e, he, ?_⟩
  obtain ⟨σ, hσ⟩ := exists_perm_bijectionMatchingCost_eq planarL1Dist (yAxisPoint ∘ t) (D₂ ∘ e)
  rw [planarBijectionBottleneckDist_def, planarBijectionBottleneckDist_def, ← hσ]
  refine (bijectionBottleneckDist_le_bijectionMatchingCost _ _ _ σ).trans ?_
  refine bijectionMatchingCost_le
    (bijectionMatchingCost_nonneg (fun _ _ ↦ planarL1Dist_nonneg _ _) σ) fun i ↦ ?_
  have hpt : planarL1Dist (yAxisPoint (t i)) (yAxisPoint (s (σ i))) ≤
      planarL1Dist (yAxisPoint (t i)) (D₂ (e (σ i))) := by
    rw [planarL1Dist_comm (yAxisPoint (t i)) (yAxisPoint (s (σ i))),
      planarL1Dist_comm (yAxisPoint (t i)) (D₂ (e (σ i)))]
    exact planarL1Dist_yAxisPoint_le_of_mem_yAxisFeasibleRegion (he (σ i)) (t i)
  exact hpt.trans (apply_le_bijectionMatchingCost planarL1Dist (yAxisPoint ∘ t) (D₂ ∘ e) σ i)

/-- Concrete counterexample on `Fin 1` showing that diagonal-padded `planarBottleneckDist` can fail
the feasible-region lower bound: $D(0) = (2, 3) \in F_{\overline{2}}$ and $t_0 = 0$ satisfy
$d_B(\overline{t}, D) = 1 < 2 = d_B(\overline{t}, \overline{s})$. -/
theorem exists_fin_one_yAxisFeasibleRegion_planarBottleneckDist_lt :
    let D : Fin 1 → ℝ × ℝ := fun _ ↦ (2, 3)
    let s : Fin 1 → ℝ := fun _ ↦ 2
    let t : Fin 1 → ℝ := fun _ ↦ 0
    (∀ i : Fin 1, D i ∈ yAxisFeasibleRegion (s i)) ∧
      planarBottleneckDist (yAxisPoint ∘ t) D = 1 ∧
      planarBottleneckDist (yAxisPoint ∘ t) (yAxisPoint ∘ s) = 2 ∧
      planarBottleneckDist (yAxisPoint ∘ t) D <
        planarBottleneckDist (yAxisPoint ∘ t) (yAxisPoint ∘ s) := by
  intro D s t
  have hmem : ∀ i : Fin 1, D i ∈ yAxisFeasibleRegion (s i) := fun _ ↦ by
    simp [D, s]; norm_num
  have hd1 : planarBottleneckDist (yAxisPoint ∘ t) D = 1 := by
    apply le_antisymm
    · refine (planarBottleneckDist_le_planarMatchingCost _ _ ⊥).trans ?_
      refine planarMatchingCost_le_of_bounds (by norm_num) (by simp) (fun _ _ ↦ by simp [t])
        fun _ _ ↦ by rw [planarDiagL1Dist_def]; norm_num [D]
    · rw [le_planarBottleneckDist_iff]
      intro m
      rcases h : m.symm 0 with _ | i
      · have hR := planarMatchingRightCost_le_planarMatchingCost (yAxisPoint ∘ t) D m 0
        rw [planarMatchingRightCost_of_symm_eq_none _ _ _ h] at hR
        have hval : (1 : ℝ) ≤ planarDiagL1Dist (D 0) := by
          rw [planarDiagL1Dist_def]; norm_num [D]
        exact hval.trans hR
      · have hi0 : i = 0 := Subsingleton.elim i 0; subst hi0
        have hR := planarMatchingRightCost_le_planarMatchingCost (yAxisPoint ∘ t) D m 0
        rw [planarMatchingRightCost_of_symm_eq_some _ _ _ h] at hR
        have hval : (1 : ℝ) ≤ planarL1Dist ((yAxisPoint ∘ t) 0) (D 0) := by
          rw [planarL1Dist_def]; norm_num [t, D, yAxisPoint_def]
        exact hval.trans hR
  have hd2 : planarBottleneckDist (yAxisPoint ∘ t) (yAxisPoint ∘ s) = 2 := by
    apply le_antisymm
    · refine (planarBottleneckDist_le_planarMatchingCost _ _ ⊥).trans ?_
      refine planarMatchingCost_le_of_bounds (by norm_num) (by simp) (fun _ _ ↦ by simp [t])
        fun _ _ ↦ by simp [s]
    · rw [le_planarBottleneckDist_iff]
      intro m
      rcases h : m.symm 0 with _ | i
      · have hR :=
          planarMatchingRightCost_le_planarMatchingCost (yAxisPoint ∘ t) (yAxisPoint ∘ s) m 0
        rw [planarMatchingRightCost_of_symm_eq_none _ _ _ h] at hR
        have hval : (2 : ℝ) ≤ planarDiagL1Dist ((yAxisPoint ∘ s) 0) := by simp [s]
        exact hval.trans hR
      · have hi0 : i = 0 := Subsingleton.elim i 0; subst hi0
        have hR :=
          planarMatchingRightCost_le_planarMatchingCost (yAxisPoint ∘ t) (yAxisPoint ∘ s) m 0
        rw [planarMatchingRightCost_of_symm_eq_some _ _ _ h] at hR
        have hval : (2 : ℝ) ≤ planarL1Dist ((yAxisPoint ∘ t) 0) ((yAxisPoint ∘ s) 0) := by
          simp [t, s]
        exact hval.trans hR
  exact ⟨hmem, hd1, hd2, by linarith⟩

/-- Lifespan projection contracts `planarBottleneckDist`:
$d_B(\overline{F \circ D_1}, \overline{F \circ D_2}) \le d_B(D_1, D_2)$. -/
theorem planarBottleneckDist_persistenceLifespan_le [Fintype ι₁] [Fintype ι₂]
    (D₁ : ι₁ → ℝ × ℝ) (D₂ : ι₂ → ℝ × ℝ) :
    planarBottleneckDist (yAxisPoint ∘ persistenceLifespan ∘ D₁)
      (yAxisPoint ∘ persistenceLifespan ∘ D₂) ≤ planarBottleneckDist D₁ D₂ := by
  obtain ⟨m, hm⟩ := exists_pequiv_planarMatchingCost_eq D₁ D₂
  rw [← hm]
  refine (planarBottleneckDist_le_planarMatchingCost _ _ m).trans ?_
  refine planarMatchingCost_le_of_bounds (planarMatchingCost_nonneg D₁ D₂ m)
    (fun i j hij ↦ ?_) (fun i hi ↦ ?_) (fun j hj ↦ ?_)
  · have hsub : persistenceLifespan (D₁ i) - persistenceLifespan (D₂ j) =
        ((D₁ i).2 - (D₂ j).2) - ((D₁ i).1 - (D₂ j).1) := by
      rw [persistenceLifespan_apply, persistenceLifespan_apply]; ring
    have hle : |persistenceLifespan (D₁ i) - persistenceLifespan (D₂ j)| ≤
        planarL1Dist (D₁ i) (D₂ j) := by
      rw [hsub, planarL1Dist_def]
      linarith [abs_sub ((D₁ i).2 - (D₂ j).2) ((D₁ i).1 - (D₂ j).1)]
    have hL := planarMatchingLeftCost_le_planarMatchingCost D₁ D₂ m i
    rw [planarMatchingLeftCost_of_eq_some _ _ _ hij] at hL
    simpa using hle.trans hL
  · have hL := planarMatchingLeftCost_le_planarMatchingCost D₁ D₂ m i
    rw [planarMatchingLeftCost_of_eq_none _ _ _ hi,
      planarDiagL1Dist_eq_abs_persistenceLifespan] at hL
    simpa using hL
  · have hR := planarMatchingRightCost_le_planarMatchingCost D₁ D₂ m j
    rw [planarMatchingRightCost_of_symm_eq_none _ _ _ hj,
      planarDiagL1Dist_eq_abs_persistenceLifespan] at hR
    simpa using hR

/-- Disjoint-sum subadditivity under `max`:
$d_B(D_1 \sqcup D'_1, D_2 \sqcup D'_2) \le \max(d_B(D_1, D_2), d_B(D'_1, D'_2))$. -/
theorem planarBottleneckDist_sumElim_le_max [Fintype ι₁] [Fintype ι₂] [Fintype κ₁] [Fintype κ₂]
    (D₁ : ι₁ → ℝ × ℝ) (D₁' : κ₁ → ℝ × ℝ) (D₂ : ι₂ → ℝ × ℝ) (D₂' : κ₂ → ℝ × ℝ) :
    planarBottleneckDist (Sum.elim D₁ D₁') (Sum.elim D₂ D₂') ≤
      max (planarBottleneckDist D₁ D₂) (planarBottleneckDist D₁' D₂') := by
  obtain ⟨m, hm⟩ := exists_pequiv_planarMatchingCost_eq D₁ D₂
  obtain ⟨m', hm'⟩ := exists_pequiv_planarMatchingCost_eq D₁' D₂'
  rw [← hm, ← hm']
  let mSum : (ι₁ ⊕ κ₁) ≃. (ι₂ ⊕ κ₂) :=
    { toFun := Sum.elim (fun i ↦ (m i).map Sum.inl) (fun k ↦ (m' k).map Sum.inr)
      invFun := Sum.elim (fun j ↦ (m.symm j).map Sum.inl) (fun l ↦ (m'.symm l).map Sum.inr)
      inv := by
        rintro (i | k) (j | l)
        · change ((m.symm j).map Sum.inl = some (Sum.inl i)) ↔
            ((m i).map Sum.inl = some (Sum.inl j))
          simp [Option.map_eq_some_iff, m.eq_some_iff]
        · simp [Option.map_eq_some_iff]
        · simp [Option.map_eq_some_iff]
        · change ((m'.symm l).map Sum.inr = some (Sum.inr k)) ↔
            ((m' k).map Sum.inr = some (Sum.inr l))
          simp [Option.map_eq_some_iff, m'.eq_some_iff] }
  refine (planarBottleneckDist_le_planarMatchingCost _ _ mSum).trans ?_
  refine planarMatchingCost_le_of_bounds
    ((planarMatchingCost_nonneg D₁ D₂ m).trans (le_max_left _ _))
    (fun x y hxy ↦ ?_) (fun x hx ↦ ?_) (fun y hy ↦ ?_)
  · rcases x with i | k <;> rcases y with j | l
    · change (m i).map Sum.inl = some (Sum.inl j) at hxy
      rw [Option.map_eq_some_iff] at hxy
      rcases hxy with ⟨j', h, hj'⟩
      cases Sum.inl.inj hj'
      exact ((planarMatchingLeftCost_of_eq_some D₁ D₂ m h).symm ▸
        planarMatchingLeftCost_le_planarMatchingCost D₁ D₂ m i).trans (le_max_left _ _)
    · change (m i).map Sum.inl = some (Sum.inr l) at hxy
      simp [Option.map_eq_some_iff] at hxy
    · change (m' k).map Sum.inr = some (Sum.inl j) at hxy
      simp [Option.map_eq_some_iff] at hxy
    · change (m' k).map Sum.inr = some (Sum.inr l) at hxy
      rw [Option.map_eq_some_iff] at hxy
      rcases hxy with ⟨l', h, hl'⟩
      cases Sum.inr.inj hl'
      exact ((planarMatchingLeftCost_of_eq_some D₁' D₂' m' h).symm ▸
        planarMatchingLeftCost_le_planarMatchingCost D₁' D₂' m' k).trans (le_max_right _ _)
  · rcases x with i | k
    · change (m i).map Sum.inl = none at hx
      rw [Option.map_eq_none_iff] at hx
      exact ((planarMatchingLeftCost_of_eq_none D₁ D₂ m hx).symm ▸
        planarMatchingLeftCost_le_planarMatchingCost D₁ D₂ m i).trans (le_max_left _ _)
    · change (m' k).map Sum.inr = none at hx
      rw [Option.map_eq_none_iff] at hx
      exact ((planarMatchingLeftCost_of_eq_none D₁' D₂' m' hx).symm ▸
        planarMatchingLeftCost_le_planarMatchingCost D₁' D₂' m' k).trans (le_max_right _ _)
  · rcases y with j | l
    · change (m.symm j).map Sum.inl = none at hy
      rw [Option.map_eq_none_iff] at hy
      exact ((planarMatchingRightCost_of_symm_eq_none D₁ D₂ m hy).symm ▸
        planarMatchingRightCost_le_planarMatchingCost D₁ D₂ m j).trans (le_max_left _ _)
    · change (m'.symm l).map Sum.inr = none at hy
      rw [Option.map_eq_none_iff] at hy
      exact ((planarMatchingRightCost_of_symm_eq_none D₁' D₂' m' hy).symm ▸
        planarMatchingRightCost_le_planarMatchingCost D₁' D₂' m' l).trans (le_max_right _ _)

end BottleneckProperties

end AlgebraicTopology
