module

public import PaperLib.Analysis.LocallyConvex.MixedTopology

/-!
# Submixed Topology on Saks Spaces

For a normed space `(X, ‖·‖)` over `𝕜` (`[RCLike 𝕜]`) equipped with a norm-bounded seminorm
system `Γ`, we formalize the countable-supremum submixed seminorms `⨆ n, a n * p n x` with
`0 ≤ a n → 0`, the unit-weight submixed seminorms (`0 ≤ a n ≤ 1`), and the induced submixed
topology `γ_s[‖·‖, Γ]`. On a Saks space `S = (X, ‖·‖, τ)` with norming system `Γ` generating `τ`,
we establish:

* the topology sandwich `S.mixedTopology ≤ S.submixedTopologyOf hΓ ≤ S.coarseTopology`;
* equivalence of von Neumann boundedness, bounded-set subspace topologies, and sequential
  convergence between `S.submixedTopologyOf hΓ` and `S.mixedTopology`; and
* Cooper–Wiweger sufficient criteria for `S.submixedTopologyOf hΓ = S.mixedTopology` under
  seminorm kernel-norm decomposition and under `τ`-compactness of the closed unit ball.

Under Mathlib's `TopologicalSpace X` order, `t₁ ≤ t₂` means `t₁` is **finer** than `t₂`. All
results are proved under standard Lean axioms.

## Main declarations

* `LocallyConvex.SubmixedSeqIndex`, `LocallyConvex.SubmixedUnitSeqIndex`,
  `LocallyConvex.submixedSeminorm`, `LocallyConvex.submixedSeminorms`,
  `LocallyConvex.submixedUnitSeminorms`, `LocallyConvex.submixedTopology`.
* `LocallyConvex.isNormingSeminormSystem_submixedUnitSeminorms`,
  `LocallyConvex.continuous_seminorm_submixedTopology_iff`,
  `LocallyConvex.continuous_seminorm_submixedTopology_unit_iff`.
* `LocallyConvex.SaksSpace.submixedTopologyOf`, `LocallyConvex.SaksSpace.submixedTopology`,
  `LocallyConvex.SaksSpace.mixed_le_submixedOf`, `LocallyConvex.SaksSpace.submixedOf_le_coarse`,
  `LocallyConvex.SaksSpace.isVonNBounded_submixedOf_iff_isBounded`,
  `LocallyConvex.SaksSpace.tendsto_submixedTopologyOf_iff`,
  `LocallyConvex.SaksSpace.toSubmixedSaksOf`, `LocallyConvex.SaksSpace.toSubmixedSaks`.
* `LocallyConvex.SaksSpace.submixedTopologyOf_eq_mixedTopology_of_decompose`,
  `LocallyConvex.SaksSpace.submixedTopologyOf_eq_mixedTopology_of_isCompact_closedBall`.

## References

* Karsten Kruse, Christian Seifert, *A note on the Lumer--Phillips theorem for bi-continuous
  semigroups*, arXiv:2206.00887 (2022) (source licensed under CC BY 4.0).
-/

public section
noncomputable section

open Filter Function Set Topology
open scoped ComplexOrder ENNReal NNReal Pointwise Uniformity

namespace LocallyConvex

universe u v

/-! ### 1. Submixed Seminorm Index Sets, Seminorms, and Topologies -/

section SubmixedDefs

/-- An index pair `(p, a)` for a countable-supremum submixed seminorm over `Γ`, consisting of a
sequence `seminormSeq : ℕ → Γ` and nonnegative weights `weight : ℕ → ℝ` tending to `0`. -/
@[ext]
structure SubmixedSeqIndex (𝕜 : Type u) [NormedField 𝕜] (X : Type v) [AddCommGroup X]
    [Module 𝕜 X] (Γ : Set (Seminorm 𝕜 X)) where
  /-- Sequence of seminorms drawn from `Γ`. -/
  seminormSeq : ℕ → Γ
  /-- Scalar weights multiplying each seminorm in the supremum. -/
  weight : ℕ → ℝ
  /-- All weights are nonnegative. -/
  weight_nonneg : ∀ n : ℕ, 0 ≤ weight n
  /-- The weights converge to `0`. -/
  tendsto_weight : Tendsto weight atTop (𝓝 0)

/-- An index pair `(p, a)` for a unit-bounded submixed seminorm over `Γ`, with `0 ≤ a n ≤ 1`
and `a n → 0`. -/
@[ext]
structure SubmixedUnitSeqIndex (𝕜 : Type u) [NormedField 𝕜] (X : Type v) [AddCommGroup X]
    [Module 𝕜 X] (Γ : Set (Seminorm 𝕜 X)) extends SubmixedSeqIndex 𝕜 X Γ where
  /-- All weights are at most `1`. -/
  weight_le_one : ∀ n : ℕ, weight n ≤ 1

private lemma exists_bound_submixedWeight {𝕜 : Type u} [NormedField 𝕜] {X : Type v}
    [AddCommGroup X] [Module 𝕜 X] {Γ : Set (Seminorm 𝕜 X)} (idx : SubmixedSeqIndex 𝕜 X Γ) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, idx.weight n ≤ C := by
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp idx.tendsto_weight 1 one_pos
  have hsum : 0 ≤ ∑ k ∈ Finset.range N, idx.weight k :=
    Finset.sum_nonneg fun k _ ↦ idx.weight_nonneg k
  refine ⟨1 + ∑ k ∈ Finset.range N, idx.weight k, by linarith, fun n ↦ ?_⟩
  by_cases hn : n < N
  · exact le_add_of_nonneg_of_le zero_le_one
      (Finset.single_le_sum (fun k _ ↦ idx.weight_nonneg k) (Finset.mem_range.mpr hn))
  · push Not at hn
    have h1 : idx.weight n < 1 := by
      simpa [Real.dist_eq, abs_of_nonneg (idx.weight_nonneg n)] using hN n hn
    linarith

/-- Boundedness of the weighted terms `idx.weight n * (idx.seminormSeq n).1 x` whenever `Γ` is
pointwise bounded by the ambient norm `‖·‖`. -/
theorem bddAbove_submixedTerm {𝕜 : Type u} [NormedField 𝕜] {X : Type v} [NormedAddCommGroup X]
    [NormedSpace 𝕜 X] {Γ : Set (Seminorm 𝕜 X)} (hΓ_le : ∀ p ∈ Γ, ∀ x : X, p x ≤ ‖x‖)
    (idx : SubmixedSeqIndex 𝕜 X Γ) (x : X) :
    BddAbove (Set.range fun n : ℕ ↦ idx.weight n * (idx.seminormSeq n).val x) := by
  obtain ⟨C, hC_pos, hC⟩ := exists_bound_submixedWeight idx
  refine ⟨C * ‖x‖, ?_⟩
  rintro _ ⟨n, rfl⟩
  exact mul_le_mul (hC n) (hΓ_le _ (idx.seminormSeq n).property x) (apply_nonneg _ _) hC_pos.le

/-- The countable-supremum submixed seminorm `x ↦ ⨆ n, idx.weight n * (idx.seminormSeq n).1 x`
associated to `idx : SubmixedSeqIndex 𝕜 X Γ`. -/
def submixedSeminorm {𝕜 : Type u} [NormedField 𝕜] {X : Type v} [NormedAddCommGroup X]
    [NormedSpace 𝕜 X] {Γ : Set (Seminorm 𝕜 X)} (hΓ_le : ∀ p ∈ Γ, ∀ x : X, p x ≤ ‖x‖)
    (idx : SubmixedSeqIndex 𝕜 X Γ) : Seminorm 𝕜 X :=
  Seminorm.ofSMulLE (𝕜 := 𝕜) (fun x ↦ ⨆ n : ℕ, idx.weight n * (idx.seminormSeq n).val x)
    (by simp)
    (fun x y ↦ ciSup_le fun n ↦ by
      have hadd := mul_le_mul_of_nonneg_left (map_add_le_add (idx.seminormSeq n).val x y)
        (idx.weight_nonneg n)
      rw [mul_add] at hadd
      exact hadd.trans (add_le_add
        (le_ciSup (bddAbove_submixedTerm hΓ_le idx x) n)
        (le_ciSup (bddAbove_submixedTerm hΓ_le idx y) n)))
    (fun c x ↦ ciSup_le fun n ↦ by
      rw [map_smul_eq_mul, ← mul_assoc, mul_comm _ ‖c‖, mul_assoc]
      exact mul_le_mul_of_nonneg_left (le_ciSup (bddAbove_submixedTerm hΓ_le idx x) n)
        (norm_nonneg c))

theorem submixedSeminorm_def {𝕜 : Type u} [NormedField 𝕜] {X : Type v} [NormedAddCommGroup X]
    [NormedSpace 𝕜 X] {Γ : Set (Seminorm 𝕜 X)} (hΓ_le : ∀ p ∈ Γ, ∀ x : X, p x ≤ ‖x‖)
    (idx : SubmixedSeqIndex 𝕜 X Γ) :
    ⇑(submixedSeminorm hΓ_le idx) =
      fun x ↦ ⨆ n : ℕ, idx.weight n * (idx.seminormSeq n).val x := by rfl

@[simp, grind =]
theorem submixedSeminorm_apply {𝕜 : Type u} [NormedField 𝕜] {X : Type v} [NormedAddCommGroup X]
    [NormedSpace 𝕜 X] {Γ : Set (Seminorm 𝕜 X)} (hΓ_le : ∀ p ∈ Γ, ∀ x : X, p x ≤ ‖x‖)
    (idx : SubmixedSeqIndex 𝕜 X Γ) (x : X) :
    submixedSeminorm hΓ_le idx x = ⨆ n : ℕ, idx.weight n * (idx.seminormSeq n).val x := by rfl

/-- Each weighted term `idx.weight n * (idx.seminormSeq n).1 x` is bounded above by
`submixedSeminorm hΓ_le idx x`. -/
theorem le_submixedSeminorm {𝕜 : Type u} [NormedField 𝕜] {X : Type v} [NormedAddCommGroup X]
    [NormedSpace 𝕜 X] {Γ : Set (Seminorm 𝕜 X)} (hΓ_le : ∀ p ∈ Γ, ∀ x : X, p x ≤ ‖x‖)
    (idx : SubmixedSeqIndex 𝕜 X Γ) (n : ℕ) (x : X) :
    idx.weight n * (idx.seminormSeq n).val x ≤ submixedSeminorm hΓ_le idx x :=
  le_ciSup (bddAbove_submixedTerm hΓ_le idx x) n

/-- Every unit-weight submixed seminorm is bounded pointwise by `‖·‖`. -/
theorem submixedSeminorm_le_norm {𝕜 : Type u} [NormedField 𝕜] {X : Type v} [NormedAddCommGroup X]
    [NormedSpace 𝕜 X] {Γ : Set (Seminorm 𝕜 X)} (hΓ_le : ∀ p ∈ Γ, ∀ x : X, p x ≤ ‖x‖)
    (idx : SubmixedUnitSeqIndex 𝕜 X Γ) (x : X) :
    submixedSeminorm hΓ_le idx.toSubmixedSeqIndex x ≤ ‖x‖ :=
  ciSup_le fun n ↦ (mul_le_mul (idx.weight_le_one n) (hΓ_le _ (idx.seminormSeq n).property x)
    (apply_nonneg _ _) zero_le_one).trans_eq (one_mul ‖x‖)

/-- The set of all countable-supremum submixed seminorms over `Γ`. -/
def submixedSeminorms (𝕜 : Type u) [NormedField 𝕜] {X : Type v} [NormedAddCommGroup X]
    [NormedSpace 𝕜 X] {Γ : Set (Seminorm 𝕜 X)} (hΓ_le : ∀ p ∈ Γ, ∀ x : X, p x ≤ ‖x‖) :
    Set (Seminorm 𝕜 X) :=
  Set.range fun idx : SubmixedSeqIndex 𝕜 X Γ ↦ submixedSeminorm hΓ_le idx

theorem submixedSeminorms_def (𝕜 : Type u) [NormedField 𝕜] {X : Type v} [NormedAddCommGroup X]
    [NormedSpace 𝕜 X] {Γ : Set (Seminorm 𝕜 X)} (hΓ_le : ∀ p ∈ Γ, ∀ x : X, p x ≤ ‖x‖) :
    submixedSeminorms 𝕜 hΓ_le =
      Set.range fun idx : SubmixedSeqIndex 𝕜 X Γ ↦ submixedSeminorm hΓ_le idx := by rfl

@[simp, grind =]
theorem mem_submixedSeminorms_iff {𝕜 : Type u} [NormedField 𝕜] {X : Type v} [NormedAddCommGroup X]
    [NormedSpace 𝕜 X] {Γ : Set (Seminorm 𝕜 X)} (hΓ_le : ∀ p ∈ Γ, ∀ x : X, p x ≤ ‖x‖)
    {q : Seminorm 𝕜 X} :
    q ∈ submixedSeminorms 𝕜 hΓ_le ↔
      ∃ idx : SubmixedSeqIndex 𝕜 X Γ, submixedSeminorm hΓ_le idx = q := by rfl

/-- The set of unit-weight submixed seminorms over `Γ`. -/
def submixedUnitSeminorms (𝕜 : Type u) [NormedField 𝕜] {X : Type v} [NormedAddCommGroup X]
    [NormedSpace 𝕜 X] {Γ : Set (Seminorm 𝕜 X)} (hΓ_le : ∀ p ∈ Γ, ∀ x : X, p x ≤ ‖x‖) :
    Set (Seminorm 𝕜 X) :=
  Set.range fun idx : SubmixedUnitSeqIndex 𝕜 X Γ ↦ submixedSeminorm hΓ_le idx.toSubmixedSeqIndex

theorem submixedUnitSeminorms_def (𝕜 : Type u) [NormedField 𝕜] {X : Type v} [NormedAddCommGroup X]
    [NormedSpace 𝕜 X] {Γ : Set (Seminorm 𝕜 X)} (hΓ_le : ∀ p ∈ Γ, ∀ x : X, p x ≤ ‖x‖) :
    submixedUnitSeminorms 𝕜 hΓ_le =
      Set.range fun idx : SubmixedUnitSeqIndex 𝕜 X Γ ↦
        submixedSeminorm hΓ_le idx.toSubmixedSeqIndex := by rfl

@[simp, grind =]
theorem mem_submixedUnitSeminorms_iff {𝕜 : Type u} [NormedField 𝕜] {X : Type v}
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] {Γ : Set (Seminorm 𝕜 X)}
    (hΓ_le : ∀ p ∈ Γ, ∀ x : X, p x ≤ ‖x‖) {q : Seminorm 𝕜 X} :
    q ∈ submixedUnitSeminorms 𝕜 hΓ_le ↔
      ∃ idx : SubmixedUnitSeqIndex 𝕜 X Γ, submixedSeminorm hΓ_le idx.toSubmixedSeqIndex = q := by
  rfl

/-- Every unit-weight submixed seminorm belongs to `submixedSeminorms`. -/
theorem submixedUnitSeminorms_subset_submixedSeminorms {𝕜 : Type u} [NormedField 𝕜] {X : Type v}
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] {Γ : Set (Seminorm 𝕜 X)}
    (hΓ_le : ∀ p ∈ Γ, ∀ x : X, p x ≤ ‖x‖) :
    submixedUnitSeminorms 𝕜 hΓ_le ⊆ submixedSeminorms 𝕜 hΓ_le := by
  rintro _ ⟨idx, rfl⟩; exact ⟨idx.toSubmixedSeqIndex, rfl⟩

/-- Every seminorm `p ∈ Γ` belongs to `submixedUnitSeminorms`. -/
theorem mem_submixedUnitSeminorms_of_mem {𝕜 : Type u} [NormedField 𝕜] {X : Type v}
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] {Γ : Set (Seminorm 𝕜 X)}
    (hΓ_le : ∀ p ∈ Γ, ∀ x : X, p x ≤ ‖x‖) {p : Seminorm 𝕜 X} (hp : p ∈ Γ) :
    p ∈ submixedUnitSeminorms 𝕜 hΓ_le := by
  let idx : SubmixedUnitSeqIndex 𝕜 X Γ :=
    { seminormSeq := fun _ ↦ ⟨p, hp⟩, weight := fun n ↦ (n + 1 : ℝ)⁻¹
      weight_nonneg := fun _ ↦ by positivity
      weight_le_one := fun n ↦ inv_le_one_of_one_le₀ (by exact_mod_cast Nat.succ_le_succ n.zero_le)
      tendsto_weight := tendsto_inv_atTop_zero.comp
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds) }
  refine ⟨idx, ?_⟩; ext x; rw [submixedSeminorm_apply]
  refine le_antisymm (ciSup_le fun n ↦ (mul_le_mul_of_nonneg_right (idx.weight_le_one n)
    (apply_nonneg p x)).trans_eq (one_mul _)) ?_
  simpa [idx] using le_ciSup (bddAbove_submixedTerm hΓ_le idx.toSubmixedSeqIndex x) 0

private def interleaveIndex {𝕜 : Type u} [NormedField 𝕜] {X : Type v} [AddCommGroup X]
    [Module 𝕜 X] {Γ : Set (Seminorm 𝕜 X)} (idx₁ idx₂ : SubmixedSeqIndex 𝕜 X Γ) :
    SubmixedSeqIndex 𝕜 X Γ where
  seminormSeq n := if Even n then idx₁.seminormSeq (n / 2) else idx₂.seminormSeq (n / 2)
  weight n := if Even n then idx₁.weight (n / 2) else idx₂.weight (n / 2)
  weight_nonneg n := by split_ifs <;> [exact idx₁.weight_nonneg _; exact idx₂.weight_nonneg _]
  tendsto_weight := by
    refine Metric.tendsto_atTop.mpr fun ε hε ↦ ?_
    obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp idx₁.tendsto_weight ε hε
    obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.mp idx₂.tendsto_weight ε hε
    refine ⟨2 * max N₁ N₂, fun n hn ↦ ?_⟩
    have hdiv : max N₁ N₂ ≤ n / 2 := (Nat.le_div_iff_mul_le zero_lt_two).mpr (by linarith)
    split_ifs
    · exact hN₁ (n / 2) ((le_max_left N₁ N₂).trans hdiv)
    · exact hN₂ (n / 2) ((le_max_right N₁ N₂).trans hdiv)

private lemma submixedSeminorm_interleave {𝕜 : Type u} [NormedField 𝕜] {X : Type v}
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] {Γ : Set (Seminorm 𝕜 X)}
    (hΓ_le : ∀ p ∈ Γ, ∀ x : X, p x ≤ ‖x‖) (idx₁ idx₂ : SubmixedSeqIndex 𝕜 X Γ) :
    submixedSeminorm hΓ_le idx₁ ⊔ submixedSeminorm hΓ_le idx₂ =
      submixedSeminorm hΓ_le (interleaveIndex idx₁ idx₂) := by
  ext x; simp only [Seminorm.sup_apply, submixedSeminorm_apply]
  refine le_antisymm (max_le (ciSup_le fun k ↦ ?_) (ciSup_le fun k ↦ ?_)) (ciSup_le fun n ↦ ?_)
  · refine le_trans ?_ (le_ciSup (bddAbove_submixedTerm hΓ_le _ x) (2 * k))
    simp [interleaveIndex, even_two_mul k]
  · refine le_trans ?_ (le_ciSup (bddAbove_submixedTerm hΓ_le _ x) (2 * k + 1))
    simp [interleaveIndex, show (2 * k + 1) / 2 = k by omega]
  · dsimp [interleaveIndex]; split_ifs
    · exact (le_ciSup (bddAbove_submixedTerm hΓ_le idx₁ x) (n / 2)).trans (le_max_left _ _)
    · exact (le_ciSup (bddAbove_submixedTerm hΓ_le idx₂ x) (n / 2)).trans (le_max_right _ _)

private lemma directedOn_submixedSeminorms {𝕜 : Type u} [NormedField 𝕜] {X : Type v}
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] {Γ : Set (Seminorm 𝕜 X)}
    (hΓ_le : ∀ p ∈ Γ, ∀ x : X, p x ≤ ‖x‖) :
    DirectedOn (· ≤ ·) (submixedSeminorms 𝕜 hΓ_le) := by
  rintro _ ⟨idx₁, rfl⟩ _ ⟨idx₂, rfl⟩
  refine ⟨submixedSeminorm hΓ_le (interleaveIndex idx₁ idx₂), ⟨_, rfl⟩, ?_, ?_⟩
  · rw [← submixedSeminorm_interleave]; exact le_sup_left
  · rw [← submixedSeminorm_interleave]; exact le_sup_right

private lemma directedOn_submixedUnitSeminorms {𝕜 : Type u} [NormedField 𝕜] {X : Type v}
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] {Γ : Set (Seminorm 𝕜 X)}
    (hΓ_le : ∀ p ∈ Γ, ∀ x : X, p x ≤ ‖x‖) :
    DirectedOn (· ≤ ·) (submixedUnitSeminorms 𝕜 hΓ_le) := by
  rintro _ ⟨idx₁, rfl⟩ _ ⟨idx₂, rfl⟩
  let idx : SubmixedUnitSeqIndex 𝕜 X Γ :=
    { toSubmixedSeqIndex := interleaveIndex idx₁.toSubmixedSeqIndex idx₂.toSubmixedSeqIndex
      weight_le_one := fun n ↦ by
        dsimp [interleaveIndex]; split_ifs
        · exact idx₁.weight_le_one _
        · exact idx₂.weight_le_one _ }
  refine ⟨submixedSeminorm hΓ_le idx.toSubmixedSeqIndex, ⟨idx, rfl⟩, ?_, ?_⟩
  · change submixedSeminorm hΓ_le idx₁.toSubmixedSeqIndex ≤
      submixedSeminorm hΓ_le (interleaveIndex idx₁.toSubmixedSeqIndex idx₂.toSubmixedSeqIndex)
    rw [← submixedSeminorm_interleave]; exact le_sup_left
  · change submixedSeminorm hΓ_le idx₂.toSubmixedSeqIndex ≤
      submixedSeminorm hΓ_le (interleaveIndex idx₁.toSubmixedSeqIndex idx₂.toSubmixedSeqIndex)
    rw [← submixedSeminorm_interleave]; exact le_sup_right

/-- The **submixed topology** `γ_s[‖·‖, Γ]` induced by `submixedSeminorms 𝕜 hΓ_le`. -/
@[instance_reducible]
def submixedTopology (𝕜 : Type u) [RCLike 𝕜] {X : Type v} [NormedAddCommGroup X]
    [NormedSpace 𝕜 X] {Γ : Set (Seminorm 𝕜 X)} (hΓ_le : ∀ p ∈ Γ, ∀ x : X, p x ≤ ‖x‖) :
    TopologicalSpace X :=
  (SeminormFamily.moduleFilterBasis (𝕜 := 𝕜)
    (Subtype.val : submixedSeminorms 𝕜 hΓ_le → Seminorm 𝕜 X)).topology

theorem submixedTopology_def (𝕜 : Type u) [RCLike 𝕜] {X : Type v} [NormedAddCommGroup X]
    [NormedSpace 𝕜 X] {Γ : Set (Seminorm 𝕜 X)} (hΓ_le : ∀ p ∈ Γ, ∀ x : X, p x ≤ ‖x‖) :
    submixedTopology 𝕜 hΓ_le = (SeminormFamily.moduleFilterBasis (𝕜 := 𝕜)
      (Subtype.val : submixedSeminorms 𝕜 hΓ_le → Seminorm 𝕜 X)).topology := by rfl

private lemma withSeminorms_submixedSeminorms {𝕜 : Type u} [RCLike 𝕜] {X : Type v}
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] {Γ : Set (Seminorm 𝕜 X)}
    (hΓ_le : ∀ p ∈ Γ, ∀ x : X, p x ≤ ‖x‖) :
    WithSeminorms (fun q : submixedSeminorms 𝕜 hΓ_le ↦
      q.val.comp (toWithLinTop 𝕜 (submixedTopology 𝕜 hΓ_le)).symm.toLinearMap) :=
  WithSeminorms.mk rfl

/-- Topological additive group structure on `WithLinTop (submixedTopology 𝕜 hΓ_le)`. -/
instance instIsTopologicalAddGroupSubmixed {𝕜 : Type u} [RCLike 𝕜] {X : Type v}
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] {Γ : Set (Seminorm 𝕜 X)}
    (hΓ_le : ∀ p ∈ Γ, ∀ x : X, p x ≤ ‖x‖) :
    IsTopologicalAddGroup (WithLinTop (submixedTopology 𝕜 hΓ_le)) :=
  (withSeminorms_submixedSeminorms hΓ_le).isTopologicalAddGroup

/-- Continuous `𝕜`-scalar action on `WithLinTop (submixedTopology 𝕜 hΓ_le)`. -/
instance instContinuousSMulSubmixed {𝕜 : Type u} [RCLike 𝕜] {X : Type v} [NormedAddCommGroup X]
    [NormedSpace 𝕜 X] {Γ : Set (Seminorm 𝕜 X)} (hΓ_le : ∀ p ∈ Γ, ∀ x : X, p x ≤ ‖x‖) :
    ContinuousSMul 𝕜 (WithLinTop (submixedTopology 𝕜 hΓ_le)) :=
  (withSeminorms_submixedSeminorms hΓ_le).continuousSMul

/-- Polynormability on `WithLinTop (submixedTopology 𝕜 hΓ_le)`. -/
instance instPolynormableSpaceSubmixed {𝕜 : Type u} [RCLike 𝕜] {X : Type v} [NormedAddCommGroup X]
    [NormedSpace 𝕜 X] {Γ : Set (Seminorm 𝕜 X)} (hΓ_le : ∀ p ∈ Γ, ∀ x : X, p x ≤ ‖x‖) :
    PolynormableSpace 𝕜 (WithLinTop (submixedTopology 𝕜 hΓ_le)) :=
  (withSeminorms_submixedSeminorms hΓ_le).toPolynormableSpace

private lemma withSeminorms_submixedUnitSeminorms {𝕜 : Type u} [RCLike 𝕜] {X : Type v}
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] {Γ : Set (Seminorm 𝕜 X)}
    (hΓ_le : ∀ p ∈ Γ, ∀ x : X, p x ≤ ‖x‖) :
    WithSeminorms (fun q : submixedUnitSeminorms 𝕜 hΓ_le ↦
      q.val.comp (toWithLinTop 𝕜 (submixedTopology 𝕜 hΓ_le)).symm.toLinearMap) := by
  refine (withSeminorms_submixedSeminorms hΓ_le).congr
    (fun q ↦ ⟨{⟨q.val, submixedUnitSeminorms_subset_submixedSeminorms hΓ_le q.property⟩}, 1,
      fun _ ↦ by simp⟩)
    (fun q ↦ ?_)
  rcases q.property with ⟨idx, hq⟩
  obtain ⟨C, hC_pos, hC⟩ := exists_bound_submixedWeight idx
  let idx_u : SubmixedUnitSeqIndex 𝕜 X Γ :=
    { seminormSeq := idx.seminormSeq, weight := fun n ↦ C⁻¹ * idx.weight n
      weight_nonneg := fun n ↦ mul_nonneg (inv_nonneg.mpr hC_pos.le) (idx.weight_nonneg n)
      weight_le_one := fun n ↦ (mul_le_mul_of_nonneg_left (hC n)
        (inv_nonneg.mpr hC_pos.le)).trans_eq (inv_mul_cancel₀ hC_pos.ne')
      tendsto_weight := by simpa using idx.tendsto_weight.const_mul C⁻¹ }
  refine ⟨{⟨submixedSeminorm hΓ_le idx_u.toSubmixedSeqIndex, ⟨idx_u, rfl⟩⟩}, C.toNNReal,
    fun x ↦ ?_⟩
  simp only [Finset.sup_singleton, smul_apply, NNReal.smul_def, smul_eq_mul,
    Real.coe_toNNReal _ hC_pos.le]
  change q.val ((toWithLinTop 𝕜 (submixedTopology 𝕜 hΓ_le)).symm x) ≤
    C * submixedSeminorm hΓ_le idx_u.toSubmixedSeqIndex
      ((toWithLinTop 𝕜 (submixedTopology 𝕜 hΓ_le)).symm x)
  rw [← hq, submixedSeminorm_apply]
  refine ciSup_le fun n ↦ ?_
  have heq : idx.weight n * (idx.seminormSeq n).val
      ((toWithLinTop 𝕜 (submixedTopology 𝕜 hΓ_le)).symm x) =
      C * (idx_u.weight n * (idx_u.seminormSeq n).val
        ((toWithLinTop 𝕜 (submixedTopology 𝕜 hΓ_le)).symm x)) := by
    dsimp [idx_u]; rw [← mul_assoc, ← mul_assoc, mul_inv_cancel₀ hC_pos.ne', one_mul]
  exact heq.symm ▸ mul_le_mul_of_nonneg_left
    (le_submixedSeminorm hΓ_le idx_u.toSubmixedSeqIndex n _) hC_pos.le

/-- Whenever `Γ` is nonempty, `submixedSeminorms 𝕜 hΓ_le` is a generating seminorm system for
`submixedTopology 𝕜 hΓ_le`. -/
theorem isSeminormSystem_submixedSeminorms {𝕜 : Type u} [RCLike 𝕜] {X : Type v}
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] {Γ : Set (Seminorm 𝕜 X)} (hΓ_ne : Γ.Nonempty)
    (hΓ_le : ∀ p ∈ Γ, ∀ x : X, p x ≤ ‖x‖) :
    IsSeminormSystem 𝕜 (submixedTopology 𝕜 hΓ_le) (submixedSeminorms 𝕜 hΓ_le) := by
  obtain ⟨p₀, hp₀⟩ := hΓ_ne
  exact isSeminormSystem_iff.mpr ⟨⟨_, ⟨⟨fun _ ↦ ⟨p₀, hp₀⟩, fun _ ↦ 0, fun _ ↦ le_rfl,
    tendsto_const_nhds⟩, rfl⟩⟩, directedOn_submixedSeminorms hΓ_le,
    withSeminorms_submixedSeminorms hΓ_le⟩

/-- Whenever `Γ` is nonempty, `submixedUnitSeminorms 𝕜 hΓ_le` is a generating seminorm system for
`submixedTopology 𝕜 hΓ_le`. -/
theorem isSeminormSystem_submixedUnitSeminorms {𝕜 : Type u} [RCLike 𝕜] {X : Type v}
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] {Γ : Set (Seminorm 𝕜 X)} (hΓ_ne : Γ.Nonempty)
    (hΓ_le : ∀ p ∈ Γ, ∀ x : X, p x ≤ ‖x‖) :
    IsSeminormSystem 𝕜 (submixedTopology 𝕜 hΓ_le) (submixedUnitSeminorms 𝕜 hΓ_le) := by
  obtain ⟨p₀, hp₀⟩ := hΓ_ne
  exact isSeminormSystem_iff.mpr ⟨⟨p₀, mem_submixedUnitSeminorms_of_mem hΓ_le hp₀⟩,
    directedOn_submixedUnitSeminorms hΓ_le, withSeminorms_submixedUnitSeminorms hΓ_le⟩

/-- If `Γ` is a norming seminorm system for `τ`, then `submixedUnitSeminorms` for `Γ` is a
norming seminorm system for `submixedTopology`. -/
theorem isNormingSeminormSystem_submixedUnitSeminorms {𝕜 : Type u} [RCLike 𝕜] {X : Type v}
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] {τ : TopologicalSpace X} {Γ : Set (Seminorm 𝕜 X)}
    (hΓ : IsNormingSeminormSystem 𝕜 τ Γ) :
    IsNormingSeminormSystem 𝕜 (submixedTopology 𝕜 (fun _ hp ↦ hΓ.le_norm_of_mem hp))
      (submixedUnitSeminorms 𝕜 (fun _ hp ↦ hΓ.le_norm_of_mem hp)) := by
  have hΓ_le : ∀ p ∈ Γ, ∀ x : X, p x ≤ ‖x‖ := fun _ hp ↦ hΓ.le_norm_of_mem hp
  have hsys := isSeminormSystem_submixedUnitSeminorms hΓ.isSeminormSystem.nonempty hΓ_le
  have hle : ∀ q ∈ submixedUnitSeminorms 𝕜 hΓ_le, ∀ x : X, q x ≤ ‖x‖ := by
    rintro _ ⟨idx, rfl⟩ x; exact submixedSeminorm_le_norm hΓ_le idx x
  refine isNormingSeminormSystem_iff.mpr ⟨hsys, hle, fun x ↦ le_antisymm
    (csSup_le (hsys.nonempty.image _) <| by rintro _ ⟨q, hq, rfl⟩; exact hle q hq x) ?_⟩
  rw [← (isNormingSeminormSystem_iff.mp hΓ).2.2 x]
  exact csSup_le_csSup ⟨‖x‖, by rintro _ ⟨q, hq, rfl⟩; exact hle q hq x⟩
    (hΓ.isSeminormSystem.nonempty.image _)
    (image_mono fun p hp ↦ mem_submixedUnitSeminorms_of_mem hΓ_le hp)

/-- A seminorm `q` is `submixedTopology 𝕜 hΓ_le`-continuous iff it is dominated pointwise by some
`submixedSeminorm hΓ_le idx`. -/
theorem continuous_seminorm_submixedTopology_iff {𝕜 : Type u} [RCLike 𝕜] {X : Type v}
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] {Γ : Set (Seminorm 𝕜 X)} (hΓ_ne : Γ.Nonempty)
    (hΓ_le : ∀ p ∈ Γ, ∀ x : X, p x ≤ ‖x‖) {q : Seminorm 𝕜 X} :
    @Continuous X ℝ (submixedTopology 𝕜 hΓ_le) _ q ↔
      ∃ idx : SubmixedSeqIndex 𝕜 X Γ, q ≤ submixedSeminorm hΓ_le idx := by
  rw [(isSeminormSystem_submixedSeminorms hΓ_ne hΓ_le).continuous_seminorm_iff]
  refine ⟨fun ⟨_, ⟨idx, rfl⟩, C, hle⟩ ↦ ?_,
    fun ⟨idx, hle⟩ ↦ ⟨submixedSeminorm hΓ_le idx, ⟨idx, rfl⟩, 1, fun x ↦ by simpa using hle x⟩⟩
  let idxC : SubmixedSeqIndex 𝕜 X Γ :=
    { seminormSeq := idx.seminormSeq, weight := fun n ↦ (C : ℝ) * idx.weight n
      weight_nonneg := fun n ↦ mul_nonneg C.coe_nonneg (idx.weight_nonneg n)
      tendsto_weight := by simpa using idx.tendsto_weight.const_mul (C : ℝ) }
  refine ⟨idxC, fun x ↦ (hle x).trans ?_⟩
  rw [smul_apply, NNReal.smul_def, smul_eq_mul, submixedSeminorm_apply, submixedSeminorm_apply]
  by_cases hC : (C : ℝ) = 0
  · simp only [hC, zero_mul]
    exact (le_ciSup (bddAbove_submixedTerm hΓ_le idxC x) 0).trans'
      (mul_nonneg (idxC.weight_nonneg 0) (apply_nonneg _ _))
  · have hC_pos : 0 < (C : ℝ) := lt_of_le_of_ne C.coe_nonneg (Ne.symm hC)
    refine (mul_le_mul_of_nonneg_left (ciSup_le fun n ↦ ?_) hC_pos.le).trans_eq
      (mul_div_cancel₀ _ hC_pos.ne')
    exact (le_div_iff₀' hC_pos).mpr
      (by simpa [idxC, mul_assoc] using le_ciSup (bddAbove_submixedTerm hΓ_le idxC x) n)

/-- A seminorm `q` is `submixedTopology 𝕜 hΓ_le`-continuous iff it is bounded by a nonnegative
multiple of a unit-weight submixed seminorm. -/
theorem continuous_seminorm_submixedTopology_unit_iff {𝕜 : Type u} [RCLike 𝕜] {X : Type v}
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] {Γ : Set (Seminorm 𝕜 X)} (hΓ_ne : Γ.Nonempty)
    (hΓ_le : ∀ p ∈ Γ, ∀ x : X, p x ≤ ‖x‖) {q : Seminorm 𝕜 X} :
    @Continuous X ℝ (submixedTopology 𝕜 hΓ_le) _ q ↔
      ∃ idx : SubmixedUnitSeqIndex 𝕜 X Γ,
        ∃ C : ℝ≥0, q ≤ C • submixedSeminorm hΓ_le idx.toSubmixedSeqIndex := by
  rw [(isSeminormSystem_submixedUnitSeminorms hΓ_ne hΓ_le).continuous_seminorm_iff]
  exact ⟨fun ⟨_, ⟨idx, rfl⟩, C, hle⟩ ↦ ⟨idx, C, hle⟩,
    fun ⟨idx, C, hle⟩ ↦ ⟨_, ⟨idx, rfl⟩, C, hle⟩⟩

/-- Enlarging the seminorm system `Γ₁ ⊆ Γ₂` refines the submixed topology. -/
theorem submixedTopology_le_of_subset {𝕜 : Type u} [RCLike 𝕜] {X : Type v} [NormedAddCommGroup X]
    [NormedSpace 𝕜 X] {Γ₁ Γ₂ : Set (Seminorm 𝕜 X)}
    (hΓ₁_le : ∀ p ∈ Γ₁, ∀ x : X, p x ≤ ‖x‖) (hΓ₂_le : ∀ p ∈ Γ₂, ∀ x : X, p x ≤ ‖x‖)
    (hsub : Γ₁ ⊆ Γ₂) :
    submixedTopology 𝕜 hΓ₂_le ≤ submixedTopology 𝕜 hΓ₁_le := by
  refine (@continuous_id_iff_le X (submixedTopology 𝕜 hΓ₂_le)
    (submixedTopology 𝕜 hΓ₁_le)).mp <|
    (withSeminorms_submixedSeminorms hΓ₂_le).continuous_of_isBounded
      (withSeminorms_submixedSeminorms hΓ₁_le)
      ((toWithLinTop 𝕜 (submixedTopology 𝕜 hΓ₁_le)).toLinearMap.comp
        (toWithLinTop 𝕜 (submixedTopology 𝕜 hΓ₂_le)).symm.toLinearMap) fun q ↦ ?_
  rcases q.property with ⟨idx, hq⟩
  let idx' : SubmixedSeqIndex 𝕜 X Γ₂ :=
    { seminormSeq := fun n ↦ ⟨(idx.seminormSeq n).val, hsub (idx.seminormSeq n).property⟩
      weight := idx.weight, weight_nonneg := idx.weight_nonneg,
      tendsto_weight := idx.tendsto_weight }
  refine ⟨{⟨submixedSeminorm hΓ₂_le idx', ⟨idx', rfl⟩⟩}, 1, fun x ↦ ?_⟩
  simp [← hq, idx']

/-- For any norming seminorm system `Γ` generating `τ`, `submixedTopology` is finer than `τ`. -/
theorem submixedTopology_le_coarse_of_isNorming {𝕜 : Type u} [RCLike 𝕜] {X : Type v}
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] {τ : TopologicalSpace X} {Γ : Set (Seminorm 𝕜 X)}
    (hΓ : IsNormingSeminormSystem 𝕜 τ Γ) :
    submixedTopology 𝕜 (fun _ hp ↦ hΓ.le_norm_of_mem hp) ≤ τ := by
  have hΓ_le : ∀ p ∈ Γ, ∀ x : X, p x ≤ ‖x‖ := fun _ hp ↦ hΓ.le_norm_of_mem hp
  have hsys := isSeminormSystem_submixedUnitSeminorms hΓ.isSeminormSystem.nonempty hΓ_le
  refine (@continuous_id_iff_le X (submixedTopology 𝕜 hΓ_le) τ).mp <|
    hsys.withSeminorms.continuous_of_isBounded hΓ.isSeminormSystem.withSeminorms
      ((toWithLinTop 𝕜 τ).toLinearMap.comp
        (toWithLinTop 𝕜 (submixedTopology 𝕜 hΓ_le)).symm.toLinearMap) fun p ↦
    ⟨{⟨p.val, mem_submixedUnitSeminorms_of_mem hΓ_le p.property⟩}, 1, fun _ ↦ by simp⟩

end SubmixedDefs

/-! ### 2. `SaksSpace` Submixed Topology, Sandwich, and Sequential Equivalence -/

namespace SaksSpace

section SaksSubmixed

variable {𝕜 : Type u} [RCLike 𝕜] {X : Type v} [NormedAddCommGroup X] [NormedSpace 𝕜 X]
  [CompleteSpace X] (S : SaksSpace 𝕜 X)

/-- The submixed topology `γ_s[‖·‖, Γ]` on `S` induced by a norming system `Γ` for
`S.coarseTopology`. -/
@[expose, instance_reducible]
def submixedTopologyOf {Γ : Set (Seminorm 𝕜 X)}
    (hΓ : IsNormingSeminormSystem 𝕜 S.coarseTopology Γ) : TopologicalSpace X :=
  LocallyConvex.submixedTopology 𝕜 (fun _ hp ↦ hΓ.le_norm_of_mem hp)

theorem submixedTopologyOf_def {Γ : Set (Seminorm 𝕜 X)}
    (hΓ : IsNormingSeminormSystem 𝕜 S.coarseTopology Γ) :
    S.submixedTopologyOf hΓ =
      LocallyConvex.submixedTopology 𝕜 (fun _ hp ↦ hΓ.le_norm_of_mem hp) := rfl

/-- The underlying vector space `X` equipped with `S.submixedTopologyOf hΓ`. -/
abbrev SubmixedOf {Γ : Set (Seminorm 𝕜 X)}
    (hΓ : IsNormingSeminormSystem 𝕜 S.coarseTopology Γ) : Type v :=
  WithLinTop (S.submixedTopologyOf hΓ)

/-- The canonical submixed topology `γ_s[‖·‖, S.canonicalSeminorms]` on `S`. -/
@[expose, instance_reducible]
def submixedTopology : TopologicalSpace X :=
  S.submixedTopologyOf S.isNormingSeminormSystem_canonicalSeminorms

theorem submixedTopology_def :
    S.submixedTopology =
      S.submixedTopologyOf S.isNormingSeminormSystem_canonicalSeminorms := rfl

/-- The underlying vector space `X` equipped with `S.submixedTopology`. -/
abbrev Submixed : Type v := WithLinTop S.submixedTopology

/-- Topological additive group structure on `S.SubmixedOf hΓ`. -/
instance instIsTopologicalAddGroupSaksSubmixedOf {Γ : Set (Seminorm 𝕜 X)}
    (hΓ : IsNormingSeminormSystem 𝕜 S.coarseTopology Γ) :
    IsTopologicalAddGroup (S.SubmixedOf hΓ) :=
  instIsTopologicalAddGroupSubmixed (fun _ hp ↦ hΓ.le_norm_of_mem hp)

/-- Continuous `𝕜`-scalar action on `S.SubmixedOf hΓ`. -/
instance instContinuousSMulSaksSubmixedOf {Γ : Set (Seminorm 𝕜 X)}
    (hΓ : IsNormingSeminormSystem 𝕜 S.coarseTopology Γ) :
    ContinuousSMul 𝕜 (S.SubmixedOf hΓ) :=
  instContinuousSMulSubmixed (fun _ hp ↦ hΓ.le_norm_of_mem hp)

/-- Polynormability over `𝕜` on `S.SubmixedOf hΓ`. -/
instance instPolynormableSpaceSaksSubmixedOf {Γ : Set (Seminorm 𝕜 X)}
    (hΓ : IsNormingSeminormSystem 𝕜 S.coarseTopology Γ) :
    PolynormableSpace 𝕜 (S.SubmixedOf hΓ) :=
  instPolynormableSpaceSubmixed (fun _ hp ↦ hΓ.le_norm_of_mem hp)

/-- Every submixed seminorm over `Γ` belongs to `mixedSeminorms 𝕜 S.coarseTopology`. -/
theorem mem_mixedSeminorms_of_submixedSeminorm {Γ : Set (Seminorm 𝕜 X)}
    (hΓ : IsNormingSeminormSystem 𝕜 S.coarseTopology Γ) (idx : SubmixedSeqIndex 𝕜 X Γ) :
    submixedSeminorm (fun _ hp ↦ hΓ.le_norm_of_mem hp) idx ∈
      mixedSeminorms 𝕜 S.coarseTopology := by
  rw [mem_mixedSeminorms_iff]
  intro ε hε
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp idx.tendsto_weight ε hε
  let p : Seminorm 𝕜 X :=
    (Finset.range N).sup fun n ↦ (idx.weight n).toNNReal • (idx.seminormSeq n).val
  have hp_cont : @Continuous X ℝ S.coarseTopology _ p := by
    let _ : TopologicalSpace X := S.coarseTopology
    have _ : IsTopologicalAddGroup X := S.isHausdorffLCS_coarse.toIsTopologicalAddGroup
    exact Seminorm.continuous_finsetSup fun n _ ↦
      (hΓ.isSeminormSystem.continuous_of_mem (idx.seminormSeq n).property).const_smul
        (idx.weight n).toNNReal
  refine ⟨p, hp_cont, fun x ↦ ciSup_le fun n ↦ ?_⟩
  by_cases hn : n < N
  · have h1 : ((idx.weight n).toNNReal • (idx.seminormSeq n).val) x ≤ p x :=
      Seminorm.le_finset_sup_apply
        (p := fun k ↦ (idx.weight k).toNNReal • (idx.seminormSeq k).val) (Finset.mem_range.mpr hn)
    have hle : idx.weight n * (idx.seminormSeq n).val x ≤ p x := by
      simpa [smul_apply, NNReal.smul_def, smul_eq_mul,
        Real.coe_toNNReal _ (idx.weight_nonneg n)] using h1
    exact hle.trans (le_add_of_nonneg_right (mul_nonneg hε.le (norm_nonneg x)))
  · push Not at hn
    have hwn : idx.weight n ≤ ε := by
      simpa [Real.dist_eq, abs_of_nonneg (idx.weight_nonneg n)] using (hN n hn).le
    exact (mul_le_mul hwn (hΓ.le_norm_of_mem (idx.seminormSeq n).property x)
      (apply_nonneg _ _) hε.le).trans (le_add_of_nonneg_left (apply_nonneg p x))

/-- `S.mixedTopology` is finer than `S.submixedTopologyOf hΓ`. -/
theorem mixed_le_submixedOf {Γ : Set (Seminorm 𝕜 X)}
    (hΓ : IsNormingSeminormSystem 𝕜 S.coarseTopology Γ) :
    S.mixedTopology ≤ S.submixedTopologyOf hΓ := by
  rw [S.mixedTopology_def, S.submixedTopologyOf_def]
  have hΓ_le : ∀ p ∈ Γ, ∀ x : X, p x ≤ ‖x‖ := fun _ hp ↦ hΓ.le_norm_of_mem hp
  refine (@continuous_id_iff_le X (LocallyConvex.mixedTopology 𝕜 S.coarseTopology)
    (LocallyConvex.submixedTopology 𝕜 hΓ_le)).mp <|
    (isSeminormSystem_mixedSeminorms 𝕜 S.coarseTopology).withSeminorms.continuous_of_isBounded
      (isSeminormSystem_submixedSeminorms hΓ.isSeminormSystem.nonempty hΓ_le).withSeminorms
      ((toWithLinTop 𝕜 (LocallyConvex.submixedTopology 𝕜 hΓ_le)).toLinearMap.comp
        (toWithLinTop 𝕜 (LocallyConvex.mixedTopology 𝕜 S.coarseTopology)).symm.toLinearMap)
      fun q ↦ by
    rcases q.property with ⟨idx, hq⟩
    exact ⟨{⟨submixedSeminorm hΓ_le idx, S.mem_mixedSeminorms_of_submixedSeminorm hΓ idx⟩},
      1, fun x ↦ by simp [← hq]⟩

/-- `S.submixedTopologyOf hΓ` is finer than `S.coarseTopology`. -/
theorem submixedOf_le_coarse {Γ : Set (Seminorm 𝕜 X)}
    (hΓ : IsNormingSeminormSystem 𝕜 S.coarseTopology Γ) :
    S.submixedTopologyOf hΓ ≤ S.coarseTopology :=
  submixedTopology_le_coarse_of_isNorming hΓ

/-- The Banach norm topology on `X` is finer than `S.submixedTopologyOf hΓ`. -/
theorem norm_le_submixedOf {Γ : Set (Seminorm 𝕜 X)}
    (hΓ : IsNormingSeminormSystem 𝕜 S.coarseTopology Γ) :
    (UniformSpace.toTopologicalSpace : TopologicalSpace X) ≤ S.submixedTopologyOf hΓ :=
  S.norm_le_mixed.trans (S.mixed_le_submixedOf hΓ)

/-- `S.submixedTopologyOf hΓ` makes `X` a Hausdorff locally convex TVS over `𝕜`. -/
instance isHausdorffLCS_submixedOf {Γ : Set (Seminorm 𝕜 X)}
    (hΓ : IsNormingSeminormSystem 𝕜 S.coarseTopology Γ) :
    IsHausdorffLCS 𝕜 (S.submixedTopologyOf hΓ) :=
  ⟨S.instIsTopologicalAddGroupSaksSubmixedOf hΓ, S.instContinuousSMulSaksSubmixedOf hΓ,
    S.instPolynormableSpaceSaksSubmixedOf hΓ,
    t2Space_antitone (S.submixedOf_le_coarse hΓ) S.isHausdorffLCS_coarse.toT2Space⟩

/-- Hausdorff separation on `S.SubmixedOf hΓ`. -/
instance instT2SpaceSaksSubmixedOf {Γ : Set (Seminorm 𝕜 X)}
    (hΓ : IsNormingSeminormSystem 𝕜 S.coarseTopology Γ) : T2Space (S.SubmixedOf hΓ) :=
  (S.isHausdorffLCS_submixedOf hΓ).toT2Space

/-- Real scalar continuity on `S.SubmixedOf hΓ`. -/
instance instContinuousSMulRealSaksSubmixedOf [Module ℝ X] [IsScalarTower ℝ 𝕜 X]
    {Γ : Set (Seminorm 𝕜 X)} (hΓ : IsNormingSeminormSystem 𝕜 S.coarseTopology Γ) :
    ContinuousSMul ℝ (S.SubmixedOf hΓ) :=
  (S.isHausdorffLCS_submixedOf hΓ).toReal.toContinuousSMul

/-- Real local convexity on `S.SubmixedOf hΓ`. -/
instance instLocallyConvexSpaceRealSaksSubmixedOf [Module ℝ X] [IsScalarTower ℝ 𝕜 X]
    {Γ : Set (Seminorm 𝕜 X)} (hΓ : IsNormingSeminormSystem 𝕜 S.coarseTopology Γ) :
    LocallyConvexSpace ℝ (S.SubmixedOf hΓ) :=
  (PolynormableSpace.withSeminorms 𝕜 (S.SubmixedOf hΓ)).toLocallyConvexSpace

/-- The canonical submixed topology `S.submixedTopology` is finer than `S.submixedTopologyOf hΓ`
for any norming system `Γ` generating `S.coarseTopology`. -/
theorem submixed_le_submixedOf {Γ : Set (Seminorm 𝕜 X)}
    (hΓ : IsNormingSeminormSystem 𝕜 S.coarseTopology Γ) :
    S.submixedTopology ≤ S.submixedTopologyOf hΓ :=
  submixedTopology_le_of_subset (fun _ hp ↦ hΓ.le_norm_of_mem hp)
    (fun _ hp ↦ S.isNormingSeminormSystem_canonicalSeminorms.le_norm_of_mem hp)
    fun _ hp ↦ S.mem_canonicalSeminorms_iff.mpr
      ⟨hΓ.isSeminormSystem.continuous_of_mem hp, fun x ↦ hΓ.le_norm_of_mem hp x⟩

/-- `S.mixedTopology` is finer than `S.submixedTopology`. -/
theorem mixed_le_submixed : S.mixedTopology ≤ S.submixedTopology :=
  S.mixed_le_submixedOf S.isNormingSeminormSystem_canonicalSeminorms

/-- `S.submixedTopology` is finer than `S.coarseTopology`. -/
theorem submixed_le_coarse : S.submixedTopology ≤ S.coarseTopology :=
  S.submixedOf_le_coarse S.isNormingSeminormSystem_canonicalSeminorms

/-- The Banach norm topology on `X` is finer than `S.submixedTopology`. -/
theorem norm_le_submixed :
    (UniformSpace.toTopologicalSpace : TopologicalSpace X) ≤ S.submixedTopology :=
  S.norm_le_submixedOf S.isNormingSeminormSystem_canonicalSeminorms

/-- `S.submixedTopologyOf hΓ` and `S.coarseTopology` agree on every norm-bounded set `B`. -/
theorem induced_submixedTopologyOf_eq_coarse_of_isBounded {Γ : Set (Seminorm 𝕜 X)}
    (hΓ : IsNormingSeminormSystem 𝕜 S.coarseTopology Γ) {B : Set X}
    (hB : Bornology.IsBounded B) :
    TopologicalSpace.induced (Subtype.val : B → X) (S.submixedTopologyOf hΓ) =
      TopologicalSpace.induced (Subtype.val : B → X) S.coarseTopology := by
  refine le_antisymm (induced_mono (S.submixedOf_le_coarse hΓ)) ?_
  rw [← S.induced_mixedTopology_eq_coarse_of_isBounded hB]
  exact induced_mono (S.mixed_le_submixedOf hΓ)

/-- `S.submixedTopology` and `S.coarseTopology` agree on every norm-bounded set `B`. -/
theorem induced_submixedTopology_eq_coarse_of_isBounded {B : Set X} (hB : Bornology.IsBounded B) :
    TopologicalSpace.induced (Subtype.val : B → X) S.submixedTopology =
      TopologicalSpace.induced (Subtype.val : B → X) S.coarseTopology :=
  S.induced_submixedTopologyOf_eq_coarse_of_isBounded
    S.isNormingSeminormSystem_canonicalSeminorms hB

/-- `B ⊆ X` is von Neumann bounded in `S.SubmixedOf hΓ` iff it is norm-bounded. -/
theorem isVonNBounded_submixedOf_iff_isBounded {Γ : Set (Seminorm 𝕜 X)}
    (hΓ : IsNormingSeminormSystem 𝕜 S.coarseTopology Γ) {B : Set X} :
    Bornology.IsVonNBounded 𝕜 (toWithLinTop 𝕜 (S.submixedTopologyOf hΓ) '' B) ↔
      Bornology.IsBounded B := by
  have hΓ_le : ∀ p ∈ Γ, ∀ x : X, p x ≤ ‖x‖ := fun _ hp ↦ hΓ.le_norm_of_mem hp
  have hws := (isSeminormSystem_submixedUnitSeminorms hΓ.isSeminormSystem.nonempty
    hΓ_le).withSeminorms
  constructor
  · intro hvon; by_contra hnot_bdd
    have hunbdd (R : ℝ) : ∃ x ∈ B, R < ‖x‖ := by
      by_contra hR; push Not at hR
      exact hnot_bdd ((NormedSpace.isVonNBounded_iff 𝕜).mp
        ((NormedSpace.isVonNBounded_iff' 𝕜).mpr ⟨R, hR⟩))
    choose x hxB hx_gt using fun n : ℕ ↦ hunbdd ((n + 1 : ℝ) ^ 2)
    choose p hp_mem hp_gt using fun n : ℕ ↦ hΓ.exists_lt_of_lt_norm (hx_gt n)
    let idx : SubmixedUnitSeqIndex 𝕜 X Γ :=
      { seminormSeq := fun n ↦ ⟨p n, hp_mem n⟩
        weight := fun n ↦ (n + 1 : ℝ)⁻¹
        weight_nonneg := fun _ ↦ by positivity
        weight_le_one := fun n ↦
          inv_le_one_of_one_le₀ (by exact_mod_cast Nat.succ_le_succ n.zero_le)
        tendsto_weight := tendsto_inv_atTop_zero.comp
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds) }
    let q := submixedSeminorm hΓ_le idx.toSubmixedSeqIndex
    obtain ⟨r, _, hr_bdd⟩ :=
      (hws.isVonNBounded_iff_finset_seminorm_bounded.mp hvon) {⟨q, ⟨idx, rfl⟩⟩}
    obtain ⟨n, hn⟩ := exists_nat_gt r
    have hpos : (0 : ℝ) < n + 1 := by positivity
    have hqx : (n + 1 : ℝ) < q (x n) :=
      ((lt_inv_mul_iff₀ hpos).mpr ((sq (n + 1 : ℝ)).symm ▸ hp_gt n)).trans_le
        (le_submixedSeminorm hΓ_le idx.toSubmixedSeqIndex n (x n))
    have hlt_r : q (x n) < r := by
      dsimp only [SaksSpace.submixedTopologyOf] at hr_bdd
      simpa using hr_bdd (toWithLinTop 𝕜 (LocallyConvex.submixedTopology 𝕜 hΓ_le) (x n))
        (mem_image_of_mem _ (hxB n))
    linarith
  · intro hB
    let L : X →L[𝕜] S.SubmixedOf hΓ :=
      ⟨(toWithLinTop 𝕜 (S.submixedTopologyOf hΓ)).toLinearMap,
        (@continuous_id_iff_le X UniformSpace.toTopologicalSpace
          (S.submixedTopologyOf hΓ)).mpr (S.norm_le_submixedOf hΓ)⟩
    exact ((NormedSpace.isVonNBounded_iff 𝕜).mpr hB).image L

/-- `B ⊆ X` is von Neumann bounded in `S.Submixed` iff it is norm-bounded. -/
theorem isVonNBounded_submixed_iff_isBounded {B : Set X} :
    Bornology.IsVonNBounded 𝕜 (toWithLinTop 𝕜 S.submixedTopology '' B) ↔ Bornology.IsBounded B :=
  S.isVonNBounded_submixedOf_iff_isBounded S.isNormingSeminormSystem_canonicalSeminorms

/-- A sequence `u : ℕ → X` converges to `x` in `S.submixedTopologyOf hΓ` iff it converges to
`x` in `S.mixedTopology`. -/
theorem tendsto_submixedTopologyOf_iff {Γ : Set (Seminorm 𝕜 X)}
    (hΓ : IsNormingSeminormSystem 𝕜 S.coarseTopology Γ) {u : ℕ → X} {x : X} :
    Tendsto u atTop (@nhds X (S.submixedTopologyOf hΓ) x) ↔
      Tendsto u atTop (@nhds X S.mixedTopology x) := by
  rw [S.tendsto_mixedTopology_iff]
  constructor
  · intro hu
    have hvon := (show Tendsto (toWithLinTop 𝕜 (S.submixedTopologyOf hΓ) ∘ u) atTop
      (𝓝 (toWithLinTop 𝕜 (S.submixedTopologyOf hΓ) x)) from hu).isVonNBounded_range 𝕜
    rw [Set.range_comp] at hvon
    exact ⟨(S.isVonNBounded_submixedOf_iff_isBounded hΓ).mp hvon,
      hu.mono_right (nhds_mono (S.submixedOf_le_coarse hΓ))⟩
  · rintro ⟨hbdd, hu_coarse⟩
    exact (S.tendsto_mixedTopology_iff.mpr ⟨hbdd, hu_coarse⟩).mono_right
      (nhds_mono (S.mixed_le_submixedOf hΓ))

/-- A sequence `u : ℕ → X` converges to `x` in `S.submixedTopologyOf hΓ` iff its range is
norm-bounded and it converges to `x` in `S.coarseTopology`. -/
theorem tendsto_submixedTopologyOf_iff_isBounded_and_coarse {Γ : Set (Seminorm 𝕜 X)}
    (hΓ : IsNormingSeminormSystem 𝕜 S.coarseTopology Γ) {u : ℕ → X} {x : X} :
    Tendsto u atTop (@nhds X (S.submixedTopologyOf hΓ) x) ↔
      Bornology.IsBounded (Set.range u) ∧ Tendsto u atTop (@nhds X S.coarseTopology x) :=
  (S.tendsto_submixedTopologyOf_iff hΓ).trans S.tendsto_mixedTopology_iff

/-- A sequence `u : ℕ → X` converges to `x` in `S.submixedTopology` iff it converges to `x` in
`S.mixedTopology`. -/
theorem tendsto_submixedTopology_iff {u : ℕ → X} {x : X} :
    Tendsto u atTop (@nhds X S.submixedTopology x) ↔
      Tendsto u atTop (@nhds X S.mixedTopology x) :=
  S.tendsto_submixedTopologyOf_iff S.isNormingSeminormSystem_canonicalSeminorms

/-- `(X, ‖·‖, S.submixedTopologyOf hΓ)` is itself a Saks space. -/
def toSubmixedSaksOf {Γ : Set (Seminorm 𝕜 X)}
    (hΓ : IsNormingSeminormSystem 𝕜 S.coarseTopology Γ) : SaksSpace 𝕜 X :=
  ⟨S.submixedTopologyOf hΓ, S.isHausdorffLCS_submixedOf hΓ, S.norm_le_submixedOf hΓ,
    ⟨submixedUnitSeminorms 𝕜 (fun _ hp ↦ hΓ.le_norm_of_mem hp),
      isNormingSeminormSystem_submixedUnitSeminorms hΓ⟩⟩

@[simp] theorem toSubmixedSaksOf_coarseTopology {Γ : Set (Seminorm 𝕜 X)}
    (hΓ : IsNormingSeminormSystem 𝕜 S.coarseTopology Γ) :
    (S.toSubmixedSaksOf hΓ).coarseTopology = S.submixedTopologyOf hΓ := by rfl

/-- `(X, ‖·‖, S.submixedTopology)` is itself a Saks space. -/
def toSubmixedSaks : SaksSpace 𝕜 X :=
  S.toSubmixedSaksOf S.isNormingSeminormSystem_canonicalSeminorms

@[simp] theorem toSubmixedSaks_coarseTopology :
    S.toSubmixedSaks.coarseTopology = S.submixedTopology := by rfl

end SaksSubmixed

/-! ### 3. Sufficient Conditions for `γ_s = γ` -/

private lemma exists_mem_ge_finset_sup' {𝕜 : Type u} [NormedField 𝕜] {X : Type v}
    [AddCommGroup X] [Module 𝕜 X] {Γ : Set (Seminorm 𝕜 X)} (hne : Γ.Nonempty)
    (hdir : DirectedOn (· ≤ ·) Γ) (s : Finset Γ) : ∃ p ∈ Γ, s.sup Subtype.val ≤ p := by
  induction s using Finset.cons_induction with
  | empty => obtain ⟨p₀, hp₀⟩ := hne; exact ⟨p₀, hp₀, by simp⟩
  | cons a s _ ih =>
    obtain ⟨p₁, hp₁, hsp₁⟩ := ih; obtain ⟨p₂, hp₂, hap₂, hp₁p₂⟩ := hdir a.val a.property p₁ hp₁
    exact ⟨p₂, hp₂, by rw [Finset.sup_cons]; exact sup_le hap₂ (hsp₁.trans hp₁p₂)⟩

private lemma seminorm_finset_sum_le {𝕜 : Type u} [NormedField 𝕜] {X : Type v}
    [AddCommGroup X] [Module 𝕜 X] (p : Seminorm 𝕜 X) {α : Type*} (s : Finset α)
    (f : α → X) : p (∑ i ∈ s, f i) ≤ ∑ i ∈ s, p (f i) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (map_add_le_add p _ _).trans (add_le_add_right ih _)

private lemma seminorm_sub_le {𝕜 : Type u} [NormedField 𝕜] {X : Type v} [AddCommGroup X]
    [Module 𝕜 X] (p : Seminorm 𝕜 X) (x y : X) : p (x - y) ≤ p x + p y := by
  simpa [sub_eq_add_neg, map_neg_eq_map] using map_add_le_add p x (-y)

section SectionThree

variable {𝕜 : Type u} [RCLike 𝕜] {X : Type v} [NormedAddCommGroup X] [NormedSpace 𝕜 X]
  [CompleteSpace X] (S : SaksSpace 𝕜 X)

/-- **Cooper–Wiweger Decomposition Criterion**: if every `x : X` can be decomposed relative to any
`p ∈ Γ` and `ε > 0` as `x = y + z` with `p z = 0` and `‖y‖ ≤ p x + ε`, then
`S.submixedTopologyOf hΓ = S.mixedTopology`. -/
theorem submixedTopologyOf_eq_mixedTopology_of_decompose {Γ : Set (Seminorm 𝕜 X)}
    (hΓ : IsNormingSeminormSystem 𝕜 S.coarseTopology Γ)
    (hdec : ∀ (x : X) (ε : ℝ), 0 < ε → ∀ p ∈ Γ,
      ∃ y z : X, x = y + z ∧ p z = 0 ∧ ‖y‖ ≤ p x + ε) :
    S.submixedTopologyOf hΓ = S.mixedTopology := by
  refine le_antisymm ?_ (S.mixed_le_submixedOf hΓ)
  have hΓ_le : ∀ p ∈ Γ, ∀ x : X, p x ≤ ‖x‖ := fun _ hp ↦ hΓ.le_norm_of_mem hp
  have hws_m := (isSeminormSystem_mixedSeminorms 𝕜 S.coarseTopology).withSeminorms
  have hws_s :=
    (isSeminormSystem_submixedSeminorms hΓ.isSeminormSystem.nonempty hΓ_le).withSeminorms
  refine (@continuous_id_iff_le X (S.submixedTopologyOf hΓ) S.mixedTopology).mp <|
    hws_s.continuous_of_isBounded hws_m
      ((toWithLinTop 𝕜 S.mixedTopology).toLinearMap.comp
        (toWithLinTop 𝕜 (S.submixedTopologyOf hΓ)).symm.toLinearMap) fun q ↦ ?_
  have hq_cont : @Continuous X ℝ S.mixedTopology _ q.val :=
    (continuous_seminorm_mixedTopology_iff (τ := S.coarseTopology)).mpr q.property
  have hq_norm_cont : @Continuous X ℝ UniformSpace.toTopologicalSpace _ q.val :=
    @Continuous.comp X S.Mixed ℝ UniformSpace.toTopologicalSpace S.mixedTopology _ _ _ hq_cont
      ((@continuous_id_iff_le X UniformSpace.toTopologicalSpace S.mixedTopology).mpr
        S.norm_le_mixed)
  obtain ⟨M, hM_pos, hM⟩ := Seminorm.bound_of_continuous_normedSpace q.val hq_norm_cont
  choose p₀ hp₀ C₀ hle₀ using fun n : ℕ ↦
    (S.continuous_seminorm_mixedTopology_iff_forall_le hΓ.isSeminormSystem).mp hq_cont
      ((8⁻¹ : ℝ) ^ (n + 1)) (by positivity)
  have hex (n : ℕ) (prev : Γ) : ∃ next : Γ, prev.val ≤ next.val ∧
      ∀ w : X, q.val w ≤ C₀ n * next.val w + ((8⁻¹ : ℝ) ^ (n + 1)) * ‖w‖ := by
    obtain ⟨next, hnext_mem, hprev_le, hp₀_le⟩ :=
      hΓ.isSeminormSystem.directedOn prev.val prev.property (p₀ n) (hp₀ n)
    exact ⟨⟨next, hnext_mem⟩, hprev_le, fun w ↦ (hle₀ n w).trans
      (add_le_add_left (mul_le_mul_of_nonneg_left (hp₀_le w) (C₀ n).coe_nonneg) _)⟩
  let build : ℕ → Γ := Nat.rec ⟨p₀ 0, hp₀ 0⟩ fun n prev ↦ Classical.choose (hex (n + 1) prev)
  have hp_mono (n : ℕ) : (build n).val ≤ (build (n + 1)).val :=
    (Classical.choose_spec (hex (n + 1) (build n))).1
  have hq_bound (n : ℕ) (w : X) :
      q.val w ≤ C₀ n * (build n).val w + ((8⁻¹ : ℝ) ^ (n + 1)) * ‖w‖ := by
    cases n with
    | zero => exact hle₀ 0 w
    | succ m => exact (Classical.choose_spec (hex (m + 1) (build m))).2 w
  let idx : SubmixedSeqIndex 𝕜 X Γ :=
    { seminormSeq := build, weight := fun n ↦ (2⁻¹ : ℝ) ^ n, weight_nonneg := fun _ ↦ by positivity
      tendsto_weight := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num) }
  let s := submixedSeminorm hΓ_le idx
  have hs_le : ∀ x : X, q.val x ≤ (M + 1) * s x := fun x ↦ by
    refine le_of_forall_pos_le_add fun η hη ↦ ?_
    let η' : ℝ := η / (M + 2)
    have hη'_pos : 0 < η' := div_pos hη (by linarith)
    have hdec_step (n : ℕ) (z : X) : ∃ yz : X × X,
        z = yz.1 + yz.2 ∧ (build n).val yz.2 = 0 ∧ ‖yz.1‖ ≤ (build n).val z + η' := by
      obtain ⟨y, z', h1, h2, h3⟩ := hdec z η' hη'_pos (build n).val (build n).property
      exact ⟨(y, z'), h1, h2, h3⟩
    let yzSeq : ℕ → X × X := Nat.rec (Classical.choose (hdec_step 0 x))
      fun n prev ↦ Classical.choose (hdec_step (n + 1) prev.2)
    let y : ℕ → X := fun n ↦ (yzSeq n).1
    let z : ℕ → X := fun n ↦ (yzSeq n).2
    have hspec0 : x = y 0 + z 0 ∧ (build 0).val (z 0) = 0 ∧ ‖y 0‖ ≤ (build 0).val x + η' :=
      Classical.choose_spec (hdec_step 0 x)
    have hspecS (n : ℕ) : z n = y (n + 1) + z (n + 1) ∧ (build (n + 1)).val (z (n + 1)) = 0 ∧
        ‖y (n + 1)‖ ≤ (build (n + 1)).val (z n) + η' :=
      Classical.choose_spec (hdec_step (n + 1) (z n))
    have hpz_zero (n : ℕ) : (build n).val (z n) = 0 := by
      cases n with | zero => exact hspec0.2.1 | succ m => exact (hspecS m).2.1
    have hx_split (N : ℕ) : x = (∑ k ∈ Finset.range (N + 1), y k) + z N := by
      induction N with
      | zero => simp [hspec0.1]
      | succ N ih => rw [Finset.sum_range_succ, add_assoc]; conv_lhs => rw [ih, (hspecS N).1]
    have hp_sum_bd (m : ℕ) : (build (m + 1)).val (z m) ≤
        (build (m + 1)).val x + ∑ j ∈ Finset.range (m + 1), ‖y j‖ := by
      rw [eq_sub_iff_add_eq'.mpr (hx_split m).symm]
      refine (seminorm_sub_le _ _ _).trans (add_le_add_right ?_ _)
      exact (seminorm_finset_sum_le (build (m + 1)).val _ _).trans
        (Finset.sum_le_sum fun j _ ↦ hΓ.le_norm_of_mem (build (m + 1)).property (y j))
    have hS_bound : ∀ m : ℕ, ∑ k ∈ Finset.range m, ‖y k‖ ≤
        ((2 : ℝ) ^ m - 1) * ((build m).val x + η') := by
      intro m; induction m with
      | zero => simp
      | succ m ih =>
        rw [Finset.sum_range_succ]
        have hym : ‖y m‖ ≤ (build m).val x + (∑ k ∈ Finset.range m, ‖y k‖) + η' := by
          cases m with
          | zero => simpa using hspec0.2.2
          | succ k => linarith [hp_sum_bd k, (hspecS k).2.2]
        have hstep1 : ∑ k ∈ Finset.range m, ‖y k‖ + ‖y m‖ ≤
            ((2 : ℝ) ^ (m + 1) - 1) * ((build m).val x + η') := by
          rw [show (2 : ℝ) ^ (m + 1) - 1 = 2 * ((2 : ℝ) ^ m - 1) + 1 by ring]; nlinarith
        exact hstep1.trans (mul_le_mul_of_nonneg_left (add_le_add_left (hp_mono m x) η')
          (by linarith [show (1 : ℝ) ≤ (2 : ℝ) ^ (m + 1) from one_le_pow₀ (by norm_num)]))
    have hy_norm_le (n : ℕ) : ‖y n‖ ≤ (2 : ℝ) ^ n * ((build n).val x + η') := by
      cases n with
      | zero => simpa using hspec0.2.2
      | succ m => linarith [hp_sum_bd m, (hspecS m).2.2, hS_bound (m + 1)]
    have hp_y_zero (m : ℕ) : (build m).val (y (m + 1)) = 0 := by
      have h1 : (build m).val (z (m + 1)) = 0 :=
        le_antisymm ((hp_mono m (z (m + 1))).trans_eq (hpz_zero (m + 1))) (apply_nonneg _ _)
      rw [show y (m + 1) = z m - z (m + 1) from eq_sub_iff_add_eq.mpr (hspecS m).1.symm]
      have h3 := seminorm_sub_le (build m).val (z m) (z (m + 1))
      rw [hpz_zero m, h1, add_zero] at h3; exact le_antisymm h3 (apply_nonneg _ _)
    have hq_y0 : q.val (y 0) ≤ M * s x + M * η' := by
      have hs0 : (build 0).val x ≤ s x := by simpa [s, idx] using le_submixedSeminorm hΓ_le idx 0 x
      nlinarith [hM (y 0), hy_norm_le 0, hM_pos]
    have hq_y_succ (m : ℕ) :
        q.val (y (m + 1)) ≤ (2⁻¹ : ℝ) ^ (m + 1) * s x + (4⁻¹ : ℝ) ^ (m + 1) * η' := by
      have hqb := hq_bound m (y (m + 1))
      rw [hp_y_zero m, mul_zero, zero_add] at hqb
      have hsm := le_submixedSeminorm hΓ_le idx (m + 1) x
      have hmul := hqb.trans (mul_le_mul_of_nonneg_left (hy_norm_le (m + 1)) (by positivity))
      have hid1 : (8⁻¹ : ℝ) ^ (m + 1) * ((2 : ℝ) ^ (m + 1) * ((build (m + 1)).val x + η')) =
          (2⁻¹ : ℝ) ^ (m + 1) * ((2⁻¹ : ℝ) ^ (m + 1) * (build (m + 1)).val x) +
            (4⁻¹ : ℝ) ^ (m + 1) * η' := by
        have h1 : (8⁻¹ : ℝ) ^ (m + 1) * (2 : ℝ) ^ (m + 1) = (4⁻¹ : ℝ) ^ (m + 1) := by
          rw [← mul_pow]; norm_num
        have h2 : (4⁻¹ : ℝ) ^ (m + 1) = (2⁻¹ : ℝ) ^ (m + 1) * (2⁻¹ : ℝ) ^ (m + 1) := by
          rw [← mul_pow]; norm_num
        rw [← mul_assoc, h1, mul_add]; congr 1; rw [h2, mul_assoc]
      rw [hid1] at hmul
      exact hmul.trans (add_le_add_left (mul_le_mul_of_nonneg_left hsm (by positivity)) _)
    have hq_N (N : ℕ) :
        q.val x ≤ (M + 1) * s x + (M + 1) * η' + (4⁻¹ : ℝ) ^ (N + 1) * (‖x‖ + η') := by
      have hsplit : q.val x ≤
          q.val (y 0) + (∑ k ∈ Finset.range N, q.val (y (k + 1))) + q.val (z N) := by
        calc q.val x = q.val ((∑ k ∈ Finset.range (N + 1), y k) + z N) := by rw [← hx_split N]
          _ ≤ (∑ k ∈ Finset.range (N + 1), q.val (y k)) + q.val (z N) :=
              (map_add_le_add q.val _ _).trans (add_le_add_left
                  (seminorm_finset_sum_le q.val _ _) _)
          _ = q.val (y 0) + (∑ k ∈ Finset.range N, q.val (y (k + 1))) + q.val (z N) := by
              rw [Finset.sum_range_succ', add_comm (∑ k ∈ Finset.range N, q.val (y (k + 1)))]
      have hsum2 : ∑ k ∈ Finset.range N, (2⁻¹ : ℝ) ^ (k + 1) ≤ 1 := by
        have h := geom_sum_mul_neg (2⁻¹ : ℝ) N
        have h1 : (∑ i ∈ Finset.range N, (2⁻¹ : ℝ) ^ i) ≤ 2 := by
          nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 2⁻¹) N]
        have h2 : ∑ k ∈ Finset.range N, (2⁻¹ : ℝ) ^ (k + 1) =
            (2⁻¹ : ℝ) * ∑ k ∈ Finset.range N, (2⁻¹ : ℝ) ^ k := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_; ring
        nlinarith
      have hsum4 : ∑ k ∈ Finset.range N, (4⁻¹ : ℝ) ^ (k + 1) ≤ 1 :=
        (Finset.sum_le_sum fun k _ ↦ pow_le_pow_left₀ (by norm_num) (by norm_num) _).trans hsum2
      have hsum_y : ∑ k ∈ Finset.range N, q.val (y (k + 1)) ≤ s x + η' := by
        calc ∑ k ∈ Finset.range N, q.val (y (k + 1))
            ≤ ∑ k ∈ Finset.range N, ((2⁻¹ : ℝ) ^ (k + 1) * s x + (4⁻¹ : ℝ) ^ (k + 1) * η') :=
              Finset.sum_le_sum fun k _ ↦ hq_y_succ k
          _ = (∑ k ∈ Finset.range N, (2⁻¹ : ℝ) ^ (k + 1)) * s x +
                (∑ k ∈ Finset.range N, (4⁻¹ : ℝ) ^ (k + 1)) * η' := by
              rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul]
          _ ≤ s x + η' := by nlinarith [apply_nonneg s x]
      have hz_norm : ‖z N‖ ≤ (2 : ℝ) ^ (N + 1) * (‖x‖ + η') := by
        rw [eq_sub_iff_add_eq'.mpr (hx_split N).symm]
        have h1 : ‖x - ∑ k ∈ Finset.range (N + 1), y k‖ ≤
            ‖x‖ + ∑ k ∈ Finset.range (N + 1), ‖y k‖ :=
          (norm_sub_le _ _).trans (add_le_add_right (norm_sum_le _ _) _)
        have h2 : ∑ k ∈ Finset.range (N + 1), ‖y k‖ ≤
            ∑ k ∈ Finset.range (N + 1), (2 : ℝ) ^ k * (‖x‖ + η') :=
          Finset.sum_le_sum fun k _ ↦ (hy_norm_le k).trans
            (mul_le_mul_of_nonneg_left (add_le_add_left (hΓ.le_norm_of_mem (build k).property x) η')
              (by positivity))
        have h3 : ∑ k ∈ Finset.range (N + 1), (2 : ℝ) ^ k * (‖x‖ + η') =
            ((2 : ℝ) ^ (N + 1) - 1) * (‖x‖ + η') := by
          rw [← Finset.sum_mul, geom_sum_eq (by norm_num : (2 : ℝ) ≠ 1)]; norm_num
        linarith
      have hq_zN : q.val (z N) ≤ (4⁻¹ : ℝ) ^ (N + 1) * (‖x‖ + η') := by
        have hqb := hq_bound N (z N); rw [hpz_zero N, mul_zero, zero_add] at hqb
        have h1 := hqb.trans (mul_le_mul_of_nonneg_left hz_norm (by positivity))
        rwa [← mul_assoc, ← mul_pow, show (8⁻¹ : ℝ) * 2 = 4⁻¹ by norm_num] at h1
      linarith
    have hlim : Tendsto (fun N : ℕ ↦ (M + 1) * s x + (M + 1) * η' +
        (4⁻¹ : ℝ) ^ (N + 1) * (‖x‖ + η')) atTop (𝓝 ((M + 1) * s x + (M + 1) * η')) := by
      have hpow4 : Tendsto (fun N : ℕ ↦ (4⁻¹ : ℝ) ^ (N + 1)) atTop (𝓝 0) :=
        (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).comp
          (tendsto_add_atTop_nat 1)
      simpa using tendsto_const_nhds.add (hpow4.mul_const (‖x‖ + η'))
    have hle_eta := ge_of_tendsto hlim (Eventually.of_forall hq_N)
    have hM1 : (M + 1) * η' ≤ η := by
      dsimp [η']; rw [mul_div_assoc', div_le_iff₀ (by linarith)]; nlinarith
    linarith
  refine ⟨{⟨s, ⟨idx, rfl⟩⟩}, (M + 1).toNNReal, fun x ↦ ?_⟩
  simp only [Finset.sup_singleton, Seminorm.comp_apply, smul_apply, NNReal.smul_def,
    smul_eq_mul, LinearMap.coe_comp, LinearEquiv.coe_toLinearMap, Function.comp_apply]
  rw [Real.coe_toNNReal _ (by positivity)]
  change q.val ((toWithLinTop 𝕜 (S.submixedTopologyOf hΓ)).symm x) ≤
    (M + 1) * s ((toWithLinTop 𝕜 (S.submixedTopologyOf hΓ)).symm x)
  exact hs_le _

/-- Specialization of `submixedTopologyOf_eq_mixedTopology_of_decompose` to
`S.canonicalSeminorms`. -/
theorem submixedTopology_eq_mixedTopology_of_decompose
    (hdec : ∀ (x : X) (ε : ℝ), 0 < ε → ∀ p ∈ S.canonicalSeminorms,
      ∃ y z : X, x = y + z ∧ p z = 0 ∧ ‖y‖ ≤ p x + ε) :
    S.submixedTopology = S.mixedTopology :=
  S.submixedTopologyOf_eq_mixedTopology_of_decompose
    S.isNormingSeminormSystem_canonicalSeminorms hdec

/-- If the closed unit ball of `X` is `S.coarseTopology`-compact, then every closed norm ball is
`S.coarseTopology`-compact. -/
theorem isCompact_closedBall_coarse_of_unit
    (hcpt : @IsCompact X S.coarseTopology (Metric.closedBall (0 : X) 1)) (r : ℝ) :
    @IsCompact X S.coarseTopology (Metric.closedBall (0 : X) r) := by
  rcases lt_trichotomy r 0 with hr | rfl | hr
  · rw [Metric.closedBall_eq_empty.mpr hr]; exact @isCompact_empty X S.coarseTopology
  · rw [Metric.closedBall_zero]; exact @isCompact_singleton X S.coarseTopology 0
  · have hr_ne : (r : 𝕜) ≠ 0 := RCLike.ofReal_ne_zero.mpr hr.ne'
    have heq : Metric.closedBall (0 : X) r = (r : 𝕜) • Metric.closedBall (0 : X) 1 := by
      ext x; simp only [Metric.mem_closedBall, dist_zero_right,
        mem_smul_set_iff_inv_smul_mem₀ hr_ne, norm_smul, norm_inv, RCLike.norm_ofReal,
        abs_of_pos hr, inv_mul_le_one₀ hr]
    rw [heq]
    let _ : TopologicalSpace X := S.coarseTopology
    have _ : ContinuousConstSMul 𝕜 X := S.isHausdorffLCS_coarse.toContinuousSMul.continuousConstSMul
    exact hcpt.smul (r : 𝕜)

/-- **Cooper–Wiweger Compactness Criterion**: if `Metric.closedBall (0 : X) 1` is compact in
`S.coarseTopology`, then `S.submixedTopologyOf hΓ = S.mixedTopology` for every norming seminorm
system `Γ` generating `S.coarseTopology`. -/
theorem submixedTopologyOf_eq_mixedTopology_of_isCompact_closedBall {Γ : Set (Seminorm 𝕜 X)}
    (hΓ : IsNormingSeminormSystem 𝕜 S.coarseTopology Γ)
    (hcpt : @IsCompact X S.coarseTopology (Metric.closedBall (0 : X) 1)) :
    S.submixedTopologyOf hΓ = S.mixedTopology := by
  classical
  refine le_antisymm ?_ (S.mixed_le_submixedOf hΓ)
  have hΓ_le : ∀ p ∈ Γ, ∀ x : X, p x ≤ ‖x‖ := fun _ hp ↦ hΓ.le_norm_of_mem hp
  have hws_m := (isSeminormSystem_mixedSeminorms 𝕜 S.coarseTopology).withSeminorms
  have hws_s :=
    (isSeminormSystem_submixedSeminorms hΓ.isSeminormSystem.nonempty hΓ_le).withSeminorms
  refine (@continuous_id_iff_le X (S.submixedTopologyOf hΓ) S.mixedTopology).mp <|
    hws_s.continuous_of_isBounded hws_m
      ((toWithLinTop 𝕜 S.mixedTopology).toLinearMap.comp
        (toWithLinTop 𝕜 (S.submixedTopologyOf hΓ)).symm.toLinearMap) fun q ↦ ?_
  have hq_cont : @Continuous X ℝ S.mixedTopology _ q.val :=
    (continuous_seminorm_mixedTopology_iff (τ := S.coarseTopology)).mpr q.property
  have hpre := (S.continuous_seminorm_mixedTopology_iff_continuousAt_zero_closedBall.mp hq_cont)
    (Iio_mem_nhds (by simp : q.val 0 < 1))
  rw [@nhds_induced X (Metric.closedBall (0 : X) 1) S.coarseTopology Subtype.val
    ⟨0, Metric.mem_closedBall_self zero_le_one⟩] at hpre
  obtain ⟨U, hU_nhds, hU_sub⟩ := mem_comap.mp hpre
  obtain ⟨s₀, δ, hδ_pos, hs₀U⟩ := (hΓ.isSeminormSystem.withSeminorms.mem_nhds_iff 0 U).mp hU_nhds
  obtain ⟨p₀, hp₀_mem, hsp₀⟩ := exists_mem_ge_finset_sup' hΓ.isSeminormSystem.nonempty
    hΓ.isSeminormSystem.directedOn s₀
  let R₀ : ℝ := δ / 2
  have hR₀_pos : 0 < R₀ := half_pos hδ_pos
  have hP0 : ∀ x ∈ Metric.closedBall (0 : X) 1, p₀ x ≤ R₀ → q.val x < 1 := fun x hx hpx ↦
    hU_sub (a := ⟨x, hx⟩) (hs₀U ((Seminorm.mem_ball_zero _).mpr
      ((hsp₀ x).trans_lt (hpx.trans_lt (half_lt_self hδ_pos)))))
  have hstep : ∀ (k : ℕ) (pfin : ∀ j ≤ k, Γ),
      (∀ x ∈ Metric.closedBall (0 : X) (k + 1 : ℝ), (pfin 0 (Nat.zero_le k)).val x ≤ R₀ →
        (∀ j (hj : j ∈ Finset.Ico 1 (k + 1)),
          (pfin j (Nat.le_of_lt_succ (Finset.mem_Ico.mp hj).2)).val x ≤ (j : ℝ)) → q.val x < 1) →
      ∃ pnext : Γ, ∀ x ∈ Metric.closedBall (0 : X) (k + 2 : ℝ),
        (pfin 0 (Nat.zero_le k)).val x ≤ R₀ →
        (∀ j (hj : j ∈ Finset.Ico 1 (k + 1)),
          (pfin j (Nat.le_of_lt_succ (Finset.mem_Ico.mp hj).2)).val x ≤ (j : ℝ)) →
        pnext.val x ≤ (k + 1 : ℝ) → q.val x < 1 := by
    intro k pfin hPk
    let _ : TopologicalSpace X := S.coarseTopology
    let B : Set X := Metric.closedBall (0 : X) (k + 2 : ℝ)
    let C : Set X := {x : X | x ∈ B ∧ (pfin 0 (Nat.zero_le k)).val x ≤ R₀ ∧
      (∀ j (hj : j ∈ Finset.Ico 1 (k + 1)),
        (pfin j (Nat.le_of_lt_succ (Finset.mem_Ico.mp hj).2)).val x ≤ (j : ℝ)) ∧ 1 ≤ q.val x}
    have hq_B_cont : Continuous (fun x : B ↦ q.val x.val) := by
      change @Continuous B ℝ (TopologicalSpace.induced Subtype.val S.coarseTopology) _ _
      rw [← S.induced_mixedTopology_eq_coarse_of_isBounded Metric.isBounded_closedBall]
      exact @Continuous.comp B S.Mixed ℝ (TopologicalSpace.induced Subtype.val S.mixedTopology)
        S.mixedTopology _ _ _ hq_cont continuous_subtypeVal
    have hC_sub_closed : IsClosed (Subtype.val ⁻¹' C : Set B) := by
      have h0cl : IsClosed ((fun x : B ↦ (pfin 0 (Nat.zero_le k)).val x.val) ⁻¹' Iic R₀) :=
        isClosed_Iic.preimage ((hΓ.isSeminormSystem.continuous_of_mem
          (pfin 0 (Nat.zero_le k)).property).comp continuous_subtypeVal)
      have hjcl : IsClosed (⋂ j : Finset.Ico 1 (k + 1),
          ((fun x : B ↦ (pfin j.val (Nat.le_of_lt_succ
              (Finset.mem_Ico.mp j.property).2)).val x.val) ⁻¹'
            Iic (j.val : ℝ))) :=
        isClosed_iInter fun j ↦ isClosed_Iic.preimage ((hΓ.isSeminormSystem.continuous_of_mem
          (pfin j.val (Nat.le_of_lt_succ
              (Finset.mem_Ico.mp j.property).2)).property).comp continuous_subtypeVal)
      have heq : (Subtype.val ⁻¹' C : Set B) =
          ((fun x : B ↦ (pfin 0 (Nat.zero_le k)).val x.val) ⁻¹' Iic R₀) ∩
          (⋂ j : Finset.Ico 1 (k + 1),
            ((fun x : B ↦ (pfin j.val (Nat.le_of_lt_succ
                (Finset.mem_Ico.mp j.property).2)).val x.val) ⁻¹'
              Iic (j.val : ℝ))) ∩ ((fun x : B ↦ q.val x.val) ⁻¹' Ici (1 : ℝ)) := by
        ext x; simp only [C, B, mem_preimage, mem_ofPred_eq, mem_inter_iff, mem_Iic, mem_iInter,
          mem_Ici, Subtype.forall]
        exact ⟨fun ⟨_, h0, hj, hq1⟩ ↦ ⟨⟨h0, fun j hj1 ↦ hj j hj1⟩, hq1⟩,
          fun ⟨⟨h0, hj⟩, hq1⟩ ↦ ⟨x.property, h0, fun j hj1 ↦ hj j hj1, hq1⟩⟩
      rw [heq]; exact (h0cl.inter hjcl).inter (isClosed_Ici.preimage hq_B_cont)
    have hC_cpt : IsCompact C := by
      have himg : (Subtype.val : B → X) '' (Subtype.val ⁻¹' C : Set B) = C := by
        rw [Subtype.image_preimage_coe]; exact Set.inter_eq_right.mpr fun _ hx ↦ hx.1
      rw [← himg]
      exact (Topology.IsInducing.subtypeVal.isCompact_iff).mp
        ((isCompact_iff_isCompact_univ.mp
          (S.isCompact_closedBall_coarse_of_unit hcpt (k + 2 : ℝ))).of_isClosed_subset
            hC_sub_closed (subset_univ _))
    have hcov : ∀ x ∈ C, ∃ p ∈ Γ, (k + 1 : ℝ) < p x := fun x hx ↦
      hΓ.exists_lt_of_lt_norm <| by
        by_contra hle; push Not at hle
        exact (not_lt_of_ge hx.2.2.2) (hPk x (Metric.mem_closedBall.mpr
          (by simpa [dist_zero_right] using hle)) hx.2.1 hx.2.2.1)
    choose p_of hp_of_mem hp_of_gt using hcov
    let U_of (x : C) : Set X := {y : X | (k + 1 : ℝ) < p_of x.val x.property y}
    obtain ⟨t, ht_cov⟩ := hC_cpt.elim_finite_subcover U_of
      (fun x ↦ isOpen_lt continuous_const
        (hΓ.isSeminormSystem.continuous_of_mem (hp_of_mem x.val x.property)))
      fun x hx ↦ mem_iUnion.mpr ⟨⟨x, hx⟩, hp_of_gt x hx⟩
    let s_t : Finset Γ := t.image fun x : ↑C ↦ ⟨p_of x.val x.property, hp_of_mem x.val x.property⟩
    have ⟨pnext, hpnext_mem, hpnext_ge⟩ := exists_mem_ge_finset_sup' hΓ.isSeminormSystem.nonempty
      hΓ.isSeminormSystem.directedOn s_t
    refine ⟨⟨pnext, hpnext_mem⟩, fun x hxB hx0 hxj hxnext ↦ ?_⟩
    by_contra hnot; push Not at hnot
    obtain ⟨y, hy_t, hy_mem⟩ := mem_iUnion₂.mp (ht_cov ⟨hxB, hx0, hxj, hnot⟩)
    have hle_sup := Finset.le_sup (f := Subtype.val)
      (Finset.mem_image_of_mem (fun x : ↑C ↦
          (⟨p_of x.val x.property, hp_of_mem x.val x.property⟩ : Γ)) hy_t)
    have hlt : (k + 1 : ℝ) < pnext x :=
      (hy_mem : (k + 1 : ℝ) < p_of y.val y.property x).trans_le ((hle_sup x).trans (hpnext_ge x))
    linarith
  let P (k : ℕ) (p : Fin (k + 1) → Γ) : Prop :=
    ∀ x ∈ Metric.closedBall (0 : X) (k + 1 : ℝ),
      (p ⟨0, Nat.zero_lt_succ k⟩).val x ≤ R₀ →
      (∀ j : Fin (k + 1), 1 ≤ (j : ℕ) → (p j).val x ≤ (j : ℝ)) → q.val x < 1
  let step (k : ℕ) (prev : { p : Fin (k + 1) → Γ // P k p }) :
      { p : Fin (k + 2) → Γ // P (k + 1) p } :=
    let pfin : ∀ j ≤ k, Γ := fun j hj ↦ prev.val ⟨j, Nat.lt_succ_of_le hj⟩
    have hPk : ∀ x ∈ Metric.closedBall (0 : X) (k + 1 : ℝ),
        (pfin 0 (Nat.zero_le k)).val x ≤ R₀ →
        (∀ j (hj : j ∈ Finset.Ico 1 (k + 1)),
          (pfin j (Nat.le_of_lt_succ (Finset.mem_Ico.mp hj).2)).val x ≤ (j : ℝ)) →
        q.val x < 1 := fun x hx h0 hj ↦
      prev.property x hx h0 fun j hj1 ↦ hj j.val (Finset.mem_Ico.mpr ⟨hj1, j.isLt⟩)
    let pnext := Classical.choose (hstep k pfin hPk)
    let p' : Fin (k + 2) → Γ := fun j ↦
      if hj : (j : ℕ) < k + 1 then prev.val ⟨j.val, hj⟩ else pnext
    ⟨p', fun x hx h0 hj ↦ by
      have h0' : (pfin 0 (Nat.zero_le k)).val x ≤ R₀ := by simpa [pfin, p'] using h0
      have hj' : ∀ j (hj_mem : j ∈ Finset.Ico 1 (k + 1)),
          (pfin j (Nat.le_of_lt_succ (Finset.mem_Ico.mp hj_mem).2)).val x ≤ (j : ℝ) := by
        intro j hj_mem
        have hjlt : j < k + 1 := (Finset.mem_Ico.mp hj_mem).2
        have hjj := hj ⟨j, hjlt.trans (Nat.lt_succ_self _)⟩ (Finset.mem_Ico.mp hj_mem).1
        simp only [p', hjlt, ↓reduceDIte] at hjj
        exact hjj
      have hlast : pnext.val x ≤ (k + 1 : ℝ) := by
        have hjj := hj ⟨k + 1, Nat.lt_succ_self _⟩ (Nat.succ_le_succ (Nat.zero_le k))
        simp only [p', Nat.lt_irrefl, ↓reduceDIte] at hjj
        exact_mod_cast hjj
      have hx' : x ∈ Metric.closedBall (0 : X) ((k : ℝ) + 2) := by
        simpa [Nat.cast_add, add_assoc, one_add_one_eq_two] using hx
      exact Classical.choose_spec (hstep k pfin hPk) x hx' h0' hj' hlast⟩
  let build : ∀ k : ℕ, { p : Fin (k + 1) → Γ // P k p } :=
    Nat.rec ⟨fun _ ↦ ⟨p₀, hp₀_mem⟩, fun x hx h0 _ ↦ hP0 x (by simpa using hx) h0⟩ step
  let pseq : ℕ → Γ := fun k ↦ (build k).val ⟨k, Nat.lt_succ_self k⟩
  have hpseq_eq : ∀ (k : ℕ) (j : Fin (k + 1)), (build k).val j = pseq j.val := by
    intro k; induction k with
    | zero =>
      intro j; obtain rfl : j = ⟨0, Nat.zero_lt_succ 0⟩ :=
        Fin.ext (Nat.eq_zero_of_le_zero (Nat.lt_succ_iff.mp j.isLt)); rfl
    | succ k ih =>
      intro j; dsimp only [build, step]; split_ifs with hj
      · exact ih ⟨j.val, hj⟩
      · have hj_eq : j.val = k + 1 := Nat.le_antisymm (Nat.lt_succ_iff.mp j.isLt) (Nat.not_lt.mp hj)
        have hstep_eq : (build (k + 1)).val ⟨k + 1, Nat.lt_succ_self (k + 1)⟩ =
            (step k (build k)).val ⟨k + 1, Nat.lt_succ_self (k + 1)⟩ := rfl
        simp only [pseq, hj_eq, hstep_eq, step, Nat.lt_irrefl, ↓reduceDIte]
  let idx : SubmixedSeqIndex 𝕜 X Γ :=
    { seminormSeq := pseq, weight := fun k ↦ if k = 0 then R₀⁻¹ else (k : ℝ)⁻¹
      weight_nonneg := fun k ↦ by split_ifs <;> positivity
      tendsto_weight := by
        refine Metric.tendsto_atTop.mpr fun ε hε ↦ ?_
        obtain ⟨N, hN⟩ := exists_nat_gt ε⁻¹; refine ⟨max N 1, fun k hk ↦ ?_⟩
        have hk0 : k ≠ 0 := by have := (le_max_right N 1).trans hk; omega
        have hk_gt : ε⁻¹ < (k : ℝ) := hN.trans_le (by exact_mod_cast (le_max_left N 1).trans hk)
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h hk0, Real.dist_eq, sub_zero,
          abs_of_nonneg (by positivity)]
        exact (inv_lt_comm₀ hε (by positivity)).mp hk_gt }
  let s := submixedSeminorm hΓ_le idx
  have hs_unit_lt : ∀ x : X, s x ≤ 1 → q.val x < 1 := fun x hsx ↦ by
    obtain ⟨m, hm⟩ := exists_nat_ge ‖x‖
    have hxB : x ∈ Metric.closedBall (0 : X) (m + 1 : ℝ) := by
      rw [Metric.mem_closedBall, dist_zero_right]; linarith
    have h0 : ((build m).val ⟨0, Nat.zero_lt_succ m⟩).val x ≤ R₀ := by
      rw [hpseq_eq m ⟨0, Nat.zero_lt_succ m⟩]
      exact (inv_mul_le_one₀ hR₀_pos).mp ((le_submixedSeminorm hΓ_le idx 0 x).trans hsx)
    have hj : ∀ j : Fin (m + 1), 1 ≤ (j : ℕ) → ((build m).val j).val x ≤ (j : ℝ) := fun j hj1 ↦ by
      rw [hpseq_eq m j]
      have hj0 : j.val ≠ 0 := by omega
      have hterm := (le_submixedSeminorm hΓ_le idx j.val x).trans hsx
      change (if j.val = 0 then R₀⁻¹ else (j.val : ℝ)⁻¹) * (pseq j.val).val x ≤ 1 at hterm
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hj0] at hterm
      exact (inv_mul_le_one₀ (by exact_mod_cast hj1)).mp hterm
    exact (build m).property x hxB h0 hj
  have hs_le : ∀ x : X, q.val x ≤ s x := fun x ↦ by
    by_cases hsx : s x = 0
    · by_contra hgt; push Not at hgt
      have hqx_pos : 0 < q.val x := by linarith
      have hqt := hs_unit_lt (((1 / q.val x : ℝ) : 𝕜) • x) <| by
        rw [map_smul_eq_mul, hsx, mul_zero]; exact zero_le_one
      rw [map_smul_eq_mul, RCLike.norm_ofReal, abs_of_pos (one_div_pos.mpr hqx_pos),
        one_div_mul_cancel hqx_pos.ne'] at hqt
      exact lt_irrefl 1 hqt
    · have hsx_pos : 0 < s x := lt_of_le_of_ne (apply_nonneg s x) (Ne.symm hsx)
      have hq_lt := hs_unit_lt (((s x : ℝ) : 𝕜)⁻¹ • x) <| by
        rw [map_smul_eq_mul, norm_inv, RCLike.norm_ofReal, abs_of_pos hsx_pos,
          inv_mul_cancel₀ hsx_pos.ne']
      rw [map_smul_eq_mul, norm_inv, RCLike.norm_ofReal, abs_of_pos hsx_pos] at hq_lt
      exact ((inv_mul_lt_iff₀ hsx_pos).mp hq_lt).le.trans_eq (mul_one _)
  refine ⟨{⟨s, ⟨idx, rfl⟩⟩}, 1, fun x ↦ ?_⟩
  simp only [Finset.sup_singleton, one_smul, Seminorm.comp_apply, LinearMap.coe_comp,
    LinearEquiv.coe_toLinearMap, Function.comp_apply]
  change q.val ((toWithLinTop 𝕜 (S.submixedTopologyOf hΓ)).symm x) ≤
    s ((toWithLinTop 𝕜 (S.submixedTopologyOf hΓ)).symm x)
  exact hs_le _

/-- Specialization of `submixedTopologyOf_eq_mixedTopology_of_isCompact_closedBall` to
`S.canonicalSeminorms`. -/
theorem submixedTopology_eq_mixedTopology_of_isCompact_closedBall
    (hcpt : @IsCompact X S.coarseTopology (Metric.closedBall (0 : X) 1)) :
    S.submixedTopology = S.mixedTopology :=
  S.submixedTopologyOf_eq_mixedTopology_of_isCompact_closedBall
    S.isNormingSeminormSystem_canonicalSeminorms hcpt

end SectionThree
end SaksSpace

end LocallyConvex
