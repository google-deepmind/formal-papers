module

public import PaperLib.Analysis.OperatorSpace.HaagerupTensor.DiscreteSchurStability
public import PaperLib.Analysis.OperatorSpace.HaagerupTensor.PisierFactorization
public import PaperLib.Analysis.OperatorSpace.HaagerupTensor.WeakContinuous
public import Mathlib.Analysis.Complex.Circle
public import Mathlib.Topology.ContinuousMap.Bounded.Basic
public import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.MetricSpace.ProperSpace

/-!
# Haagerup Tensor Products of Function Spaces and Discrete Schur Multipliers

Develops the Haagerup tensor product $X \otimes_{\mathrm{h}} Y$ of subspaces `X : Set (α → ℂ)` and
`Y : Set (β → ℂ)` and its isometric connection with discrete Schur multipliers
(Aleksandrov--Peller, *Operator Lipschitz functions*, Russian Math. Surveys 71 (2016), Theorem
2.2.3; Pisier, *Similarity Problems and Completely Bounded Maps*, LNM 1618, 2001).

## References

* Aleksei Aleksandrov, Vladimir Peller, *Analytic Schur multipliers*, arXiv:2506.15173 (2025)
  (source licensed under CC0 1.0).
-/

public section

open Filter Set SchurMultiplier Topology
open scoped BoundedContinuousFunction ComplexConjugate ENNReal InnerProductSpace

namespace HaagerupTensor
universe u v w

/-! ### 1. Square-Bounded Sequences and the Sequence Square Norm -/
section SquareBounded
variable {α : Type u} {β : Type v}

/-- Pointwise `ℓ²`-row bound `M` (`0 ≤ M`, `∑' n, ‖φ n x‖ ^ 2 ≤ M ^ 2` summable at every `x`). -/
def IsRowSquareBounded (φ : ℕ → α → ℂ) (M : ℝ) : Prop :=
  0 ≤ M ∧ ∀ x : α, Summable (fun n ↦ ‖φ n x‖ ^ 2) ∧ (∑' n, ‖φ n x‖ ^ 2) ≤ M ^ 2

/-- Definitional expansion of `HaagerupTensor.IsRowSquareBounded`. -/
theorem isRowSquareBounded_def (φ : ℕ → α → ℂ) (M : ℝ) : IsRowSquareBounded φ M ↔
    0 ≤ M ∧ ∀ x : α, Summable (fun n ↦ ‖φ n x‖ ^ 2) ∧ (∑' n, ‖φ n x‖ ^ 2) ≤ M ^ 2 := by rfl

/-- Predicate asserting that `φ : ℕ → α → ℂ` satisfies `∑_{n ≥ 0} |φ_n|^2 ∈ ℓ^∞(α)`. -/
def IsSquareBoundedSeq (φ : ℕ → α → ℂ) : Prop :=
  (∀ x : α, Summable fun n ↦ ‖φ n x‖ ^ 2) ∧ ∃ M : ℝ, 0 ≤ M ∧ ∀ x : α, (∑' n, ‖φ n x‖ ^ 2) ≤ M ^ 2

/-- Definitional expansion of `HaagerupTensor.IsSquareBoundedSeq`. -/
theorem isSquareBoundedSeq_def (φ : ℕ → α → ℂ) : IsSquareBoundedSeq φ ↔
    (∀ x : α, Summable fun n ↦ ‖φ n x‖ ^ 2) ∧
      ∃ M : ℝ, 0 ≤ M ∧ ∀ x : α, (∑' n, ‖φ n x‖ ^ 2) ≤ M ^ 2 := by rfl

/-- `IsSquareBoundedSeq φ` holds iff `IsRowSquareBounded φ M` holds for some `M`. -/
theorem isSquareBoundedSeq_iff_exists_isRowSquareBounded (φ : ℕ → α → ℂ) :
    IsSquareBoundedSeq φ ↔ ∃ M : ℝ, IsRowSquareBounded φ M :=
  ⟨fun ⟨hs, M, hM, hle⟩ ↦ ⟨M, hM, fun x ↦ ⟨hs x, hle x⟩⟩,
    fun ⟨M, hM, hx⟩ ↦ ⟨fun x ↦ (hx x).1, M, hM, fun x ↦ (hx x).2⟩⟩

/-- Any explicit bound `IsRowSquareBounded φ M` witnesses `IsSquareBoundedSeq φ`. -/
theorem IsRowSquareBounded.isSquareBoundedSeq {φ : ℕ → α → ℂ} {M : ℝ}
    (h : IsRowSquareBounded φ M) : IsSquareBoundedSeq φ :=
  ⟨fun x ↦ (h.2 x).1, M, h.1, fun x ↦ (h.2 x).2⟩

/-- The `L^∞(ℓ²)` norm `‖(∑_{n ≥ 0} |φ_n|^2)^{1/2}‖_{L^∞}` of `φ : ℕ → α → ℂ`. -/
noncomputable def seqSquareNorm (φ : ℕ → α → ℂ) : ℝ := sInf { M : ℝ | IsRowSquareBounded φ M }

/-- Definitional expansion of `HaagerupTensor.seqSquareNorm`. -/
theorem seqSquareNorm_def (φ : ℕ → α → ℂ) :
    seqSquareNorm φ = sInf { M : ℝ | IsRowSquareBounded φ M } := by rfl

/-- `seqSquareNorm` is always nonnegative. -/
theorem seqSquareNorm_nonneg (φ : ℕ → α → ℂ) : 0 ≤ seqSquareNorm φ := by
  by_cases hne : ({ M : ℝ | IsRowSquareBounded φ M }).Nonempty
  · exact le_csInf hne fun _ hM ↦ hM.1
  · rw [seqSquareNorm, Set.not_nonempty_iff_eq_empty.mp hne, Real.sInf_empty]

/-- If `¬ IsSquareBoundedSeq φ`, `seqSquareNorm φ` defaults to `0`. -/
theorem seqSquareNorm_of_not_isSquareBoundedSeq {φ : ℕ → α → ℂ} (h : ¬ IsSquareBoundedSeq φ) :
    seqSquareNorm φ = 0 := by
  have hemp : { M : ℝ | IsRowSquareBounded φ M } = ∅ :=
    Set.eq_empty_iff_forall_notMem.mpr fun _ hM ↦ h hM.isSquareBoundedSeq
  rw [seqSquareNorm, hemp, Real.sInf_empty]

/-- Any `M` satisfying `IsRowSquareBounded φ M` upper-bounds `seqSquareNorm φ`. -/
theorem IsRowSquareBounded.seqSquareNorm_le {φ : ℕ → α → ℂ} {M : ℝ}
    (h : IsRowSquareBounded φ M) : seqSquareNorm φ ≤ M := csInf_le ⟨0, fun _ hM ↦ hM.1⟩ h

/-- The infimum defining `seqSquareNorm φ` is attained whenever `IsSquareBoundedSeq φ`. -/
theorem IsSquareBoundedSeq.isRowSquareBounded_seqSquareNorm {φ : ℕ → α → ℂ}
    (hφ : IsSquareBoundedSeq φ) : IsRowSquareBounded φ (seqSquareNorm φ) := by
  obtain ⟨M₀, hM₀⟩ := (isSquareBoundedSeq_iff_exists_isRowSquareBounded φ).mp hφ
  refine ⟨seqSquareNorm_nonneg φ, fun x ↦ ⟨hφ.1 x, ?_⟩⟩
  have hle : √(∑' n, ‖φ n x‖ ^ 2) ≤ seqSquareNorm φ :=
    le_csInf ⟨M₀, hM₀⟩ fun M hM ↦ Real.sqrt_le_iff.mpr ⟨hM.1, (hM.2 x).2⟩
  exact (Real.sq_sqrt (tsum_nonneg fun _ ↦ sq_nonneg _)).symm.trans_le
    (pow_le_pow_left₀ (Real.sqrt_nonneg _) hle 2)

/-- Pointwise square-sum bound `(∑' n, ‖φ n x‖ ^ 2) ≤ seqSquareNorm φ ^ 2`. -/
theorem IsSquareBoundedSeq.tsum_norm_sq_le_seqSquareNorm_sq {φ : ℕ → α → ℂ}
    (hφ : IsSquareBoundedSeq φ) (x : α) : (∑' n, ‖φ n x‖ ^ 2) ≤ (seqSquareNorm φ) ^ 2 :=
  (hφ.isRowSquareBounded_seqSquareNorm.2 x).2

/-- Pointwise norm bound `‖φ n x‖ ≤ seqSquareNorm φ` for a square-bounded sequence. -/
theorem IsSquareBoundedSeq.norm_apply_le_seqSquareNorm {φ : ℕ → α → ℂ}
    (hφ : IsSquareBoundedSeq φ) (n : ℕ) (x : α) : ‖φ n x‖ ≤ seqSquareNorm φ :=
  (sq_le_sq₀ (norm_nonneg _) (seqSquareNorm_nonneg φ)).mp <|
    ((hφ.1 x).le_tsum n fun _ _ ↦ sq_nonneg _).trans (hφ.tsum_norm_sq_le_seqSquareNorm_sq x)

/-- Threshold characterization of `seqSquareNorm φ ≤ M` for `0 ≤ M`. -/
theorem IsSquareBoundedSeq.seqSquareNorm_le_iff {φ : ℕ → α → ℂ} (hφ : IsSquareBoundedSeq φ)
    {M : ℝ} (hM : 0 ≤ M) : seqSquareNorm φ ≤ M ↔ ∀ x : α, (∑' n, ‖φ n x‖ ^ 2) ≤ M ^ 2 :=
  ⟨fun hle x ↦ (hφ.tsum_norm_sq_le_seqSquareNorm_sq x).trans
      (pow_le_pow_left₀ (seqSquareNorm_nonneg φ) hle 2),
    fun hx ↦ IsRowSquareBounded.seqSquareNorm_le ⟨hM, fun x ↦ ⟨hφ.1 x, hx x⟩⟩⟩

/-- On nonempty `α`, `seqSquareNorm φ = ⨆ x : α, √(∑' n, ‖φ n x‖ ^ 2)` for square-bounded `φ`. -/
theorem IsSquareBoundedSeq.seqSquareNorm_eq_iSup_sqrt [Nonempty α] {φ : ℕ → α → ℂ}
    (hφ : IsSquareBoundedSeq φ) : seqSquareNorm φ = ⨆ x : α, √(∑' n, ‖φ n x‖ ^ 2) := by
  have hbdd : BddAbove (Set.range fun x : α ↦ √(∑' n, ‖φ n x‖ ^ 2)) :=
    ⟨seqSquareNorm φ, fun _ ⟨x, hx⟩ ↦ hx ▸ Real.sqrt_le_iff.mpr
      ⟨seqSquareNorm_nonneg φ, hφ.tsum_norm_sq_le_seqSquareNorm_sq x⟩⟩
  refine le_antisymm ?_ (ciSup_le fun x ↦ Real.sqrt_le_iff.mpr
    ⟨seqSquareNorm_nonneg φ, hφ.tsum_norm_sq_le_seqSquareNorm_sq x⟩)
  obtain ⟨x₀⟩ := ‹Nonempty α›
  exact (hφ.seqSquareNorm_le_iff ((Real.sqrt_nonneg _).trans (le_ciSup hbdd x₀))).mpr fun x ↦
    (Real.sq_sqrt (tsum_nonneg fun _ ↦ sq_nonneg _)).symm.trans_le
      (pow_le_pow_left₀ (Real.sqrt_nonneg _) (le_ciSup hbdd x) 2)

/-- On an empty domain `α`, `seqSquareNorm φ` vanishes. -/
@[simp] theorem seqSquareNorm_of_isEmpty [IsEmpty α] (φ : ℕ → α → ℂ) : seqSquareNorm φ = 0 :=
  le_antisymm (IsRowSquareBounded.seqSquareNorm_le ⟨le_rfl, fun x ↦ IsEmpty.elim ‹_› x⟩)
    (seqSquareNorm_nonneg φ)

/-- The zero sequence is square-bounded. -/
@[simp] theorem isSquareBoundedSeq_zero : IsSquareBoundedSeq (0 : ℕ → α → ℂ) :=
  IsRowSquareBounded.isSquareBoundedSeq ⟨le_rfl, fun _ ↦ ⟨by simp, by simp⟩⟩

/-- `seqSquareNorm` of the zero sequence is `0`. -/
@[simp] theorem seqSquareNorm_zero : seqSquareNorm (0 : ℕ → α → ℂ) = 0 :=
  le_antisymm (IsRowSquareBounded.seqSquareNorm_le ⟨le_rfl, fun _ ↦ ⟨by simp, by simp⟩⟩)
    (seqSquareNorm_nonneg _)

/-- Scalar multiplication scales `IsRowSquareBounded` bounds by `‖c‖`. -/
theorem IsRowSquareBounded.smul {φ : ℕ → α → ℂ} {M : ℝ} (h : IsRowSquareBounded φ M) (c : ℂ) :
    IsRowSquareBounded (c • φ) (‖c‖ * M) := by
  refine ⟨mul_nonneg (norm_nonneg c) h.1, fun x ↦ ?_⟩
  rw [show (fun n ↦ ‖(c • φ) n x‖ ^ 2) = fun n ↦ ‖c‖ ^ 2 * ‖φ n x‖ ^ 2 from
    funext fun n ↦ by simp [Pi.smul_apply, mul_pow]]
  exact ⟨(h.2 x).1.mul_left _, by
    rw [tsum_mul_left, mul_pow]; exact mul_le_mul_of_nonneg_left (h.2 x).2 (sq_nonneg ‖c‖)⟩

/-- Scalar multiplication preserves `IsSquareBoundedSeq`. -/
theorem IsSquareBoundedSeq.smul {φ : ℕ → α → ℂ} (h : IsSquareBoundedSeq φ) (c : ℂ) :
    IsSquareBoundedSeq (c • φ) := (h.isRowSquareBounded_seqSquareNorm.smul c).isSquareBoundedSeq

/-- Scalar homogeneity of `seqSquareNorm`. -/
@[simp] theorem seqSquareNorm_smul (c : ℂ) (φ : ℕ → α → ℂ) :
    seqSquareNorm (c • φ) = ‖c‖ * seqSquareNorm φ := by
  by_cases hc : c = 0
  · subst hc; rw [zero_smul, seqSquareNorm_zero, norm_zero, zero_mul]
  have hc_pos : 0 < ‖c‖ := norm_pos_iff.mpr hc
  by_cases hφ : IsSquareBoundedSeq φ
  · refine le_antisymm (hφ.isRowSquareBounded_seqSquareNorm.smul c).seqSquareNorm_le ?_
    have hinv := (hφ.smul c).isRowSquareBounded_seqSquareNorm.smul c⁻¹
    rw [inv_smul_smul₀ hc φ, norm_inv] at hinv
    exact (le_inv_mul_iff₀ hc_pos).mp hinv.seqSquareNorm_le
  · rw [seqSquareNorm_of_not_isSquareBoundedSeq hφ, seqSquareNorm_of_not_isSquareBoundedSeq
      (fun hs ↦ hφ (inv_smul_smul₀ hc φ ▸ hs.smul c⁻¹)), mul_zero]

/-- Pointwise `HasSum` square bounds `≤ C` (`0 ≤ C`) yield `IsRowSquareBounded φ √C`. -/
theorem isRowSquareBounded_sqrt_of_hasSum_le {φ : ℕ → α → ℂ} {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ x : α, ∃ s ≤ C, HasSum (fun n ↦ ‖φ n x‖ ^ 2) s) : IsRowSquareBounded φ √C :=
  ⟨Real.sqrt_nonneg C, fun x ↦ let ⟨_, hs_le, hs_sum⟩ := h x
    ⟨hs_sum.summable, hs_sum.tsum_eq.trans_le (hs_le.trans_eq (Real.sq_sqrt hC).symm)⟩⟩

end SquareBounded

/-! ### 2. Haagerup Representations, Uniform Slice Convergence, and Closed Subspaces -/
section HaagerupDefsAndConvergence
variable {α : Type u} {β : Type v} {X : Set (α → ℂ)} {Y : Set (β → ℂ)} {Φ : α → β → ℂ}

private lemma summable_and_tsum_mul_le_sqrt {a b : ℕ → ℝ} (ha0 : ∀ n, 0 ≤ a n)
    (hb0 : ∀ n, 0 ≤ b n) (ha : Summable fun n ↦ a n ^ 2) (hb : Summable fun n ↦ b n ^ 2) :
    Summable (fun n ↦ a n * b n) ∧ (∑' n, a n * b n) ≤ √(∑' n, a n ^ 2) * √(∑' n, b n ^ 2) := by
  have hfin (s : Finset ℕ) : ∑ n ∈ s, a n * b n ≤ √(∑' n, a n ^ 2) * √(∑' n, b n ^ 2) := by
    let u : EuclideanSpace ℝ s := WithLp.toLp 2 fun i : s ↦ a i.val
    let v : EuclideanSpace ℝ s := WithLp.toLp 2 fun i : s ↦ b i.val
    have hin : ⟪u, v⟫_ℝ = ∑ n ∈ s, a n * b n := by
      rw [PiLp.inner_apply, ← Finset.sum_coe_sort s fun n ↦ a n * b n]
      exact Finset.sum_congr rfl fun i _ ↦ mul_comm (b i.val) (a i.val)
    have hnorm {c : ℕ → ℝ} (hc : Summable fun n ↦ c n ^ 2) :
        ‖(WithLp.toLp 2 fun i : s ↦ c i.val : EuclideanSpace ℝ s)‖ ≤ √(∑' n, c n ^ 2) := by
      rw [EuclideanSpace.norm_eq, Finset.sum_coe_sort s fun n ↦ ‖c n‖ ^ 2]
      simpa only [Real.norm_eq_abs, sq_abs] using
        Real.sqrt_le_sqrt (hc.sum_le_tsum s fun _ _ ↦ sq_nonneg _)
    exact (hin ▸ real_inner_le_norm u v).trans
      (mul_le_mul (hnorm ha) (hnorm hb) (norm_nonneg v) (Real.sqrt_nonneg _))
  have hsum := summable_of_sum_le (fun n ↦ mul_nonneg (ha0 n) (hb0 n)) hfin
  exact ⟨hsum, hsum.tsum_le_of_sum_le hfin⟩

/-- Cauchy--Schwarz absolute summability of `fun n ↦ ‖φ n x * ψ n y‖`. -/
theorem IsSquareBoundedSeq.summable_norm_mul {φ : ℕ → α → ℂ} {ψ : ℕ → β → ℂ}
    (hφ : IsSquareBoundedSeq φ) (hψ : IsSquareBoundedSeq ψ) (x : α) (y : β) :
    Summable fun n ↦ ‖φ n x * ψ n y‖ := by
  simpa only [norm_mul] using (summable_and_tsum_mul_le_sqrt (fun n ↦ norm_nonneg (φ n x))
    (fun n ↦ norm_nonneg (ψ n y)) (hφ.1 x) (hψ.1 y)).1

/-- Pointwise summability of `fun n ↦ φ n x * ψ n y` for square-bounded `φ` and `ψ`. -/
theorem IsSquareBoundedSeq.summable_mul {φ : ℕ → α → ℂ} {ψ : ℕ → β → ℂ}
    (hφ : IsSquareBoundedSeq φ) (hψ : IsSquareBoundedSeq ψ) (x : α) (y : β) :
    Summable fun n ↦ φ n x * ψ n y := (hφ.summable_norm_mul hψ x y).of_norm

/-- **Uniform left-slice convergence** of partial sums on `α` for each fixed `y : β`. -/
theorem IsSquareBoundedSeq.tendstoUniformly_left {φ : ℕ → α → ℂ} {ψ : ℕ → β → ℂ}
    (hφ : IsSquareBoundedSeq φ) (hψ : IsSquareBoundedSeq ψ) (y : β) :
    TendstoUniformly (fun N x ↦ ∑ n ∈ Finset.range N, φ n x * ψ n y)
      (fun x ↦ ∑' n, φ n x * ψ n y) atTop := by
  rw [Metric.tendstoUniformly_iff]; intro ε hε
  have hsub := (tendsto_const_nhds (x := ∑' n, ‖ψ n y‖ ^ 2)).sub (hψ.1 y).hasSum.tendsto_sum_nat
  rw [sub_self] at hsub
  have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hsub; rw [Real.sqrt_zero] at hsqrt
  have htail := hsqrt.const_mul (seqSquareNorm φ); rw [mul_zero] at htail
  filter_upwards [htail.eventually (gt_mem_nhds hε)] with N hN x
  rw [dist_eq_norm, ← eq_sub_of_add_eq' ((hφ.summable_mul hψ x y).sum_add_tsum_nat_add N)]
  have hcs := summable_and_tsum_mul_le_sqrt (fun k ↦ norm_nonneg (φ (k + N) x))
    (fun k ↦ norm_nonneg (ψ (k + N) y)) ((hφ.1 x).comp_injective (add_left_injective N))
    ((hψ.1 y).comp_injective (add_left_injective N))
  have hφ_le : (∑' k, ‖φ (k + N) x‖ ^ 2) ≤ (seqSquareNorm φ) ^ 2 := by
    linarith [(hφ.1 x).sum_add_tsum_nat_add N, hφ.tsum_norm_sq_le_seqSquareNorm_sq x,
      Finset.sum_nonneg fun n (_ : n ∈ Finset.range N) ↦ sq_nonneg ‖φ n x‖]
  have hsum_norm : Summable fun k ↦ ‖φ (k + N) x * ψ (k + N) y‖ := by simpa [norm_mul] using hcs.1
  have hle₁ : ‖∑' k, φ (k + N) x * ψ (k + N) y‖ ≤ ∑' k, ‖φ (k + N) x‖ * ‖ψ (k + N) y‖ := by
    simpa only [norm_mul] using norm_tsum_le_tsum_norm hsum_norm
  refine (hle₁.trans (hcs.2.trans ?_)).trans_lt hN
  dsimp only [Function.comp_apply]; rw [← eq_sub_of_add_eq' ((hψ.1 y).sum_add_tsum_nat_add N)]
  exact mul_le_mul_of_nonneg_right (Real.sqrt_le_iff.mpr ⟨seqSquareNorm_nonneg φ, hφ_le⟩)
    (Real.sqrt_nonneg _)

/-- **Uniform right-slice convergence** of partial sums on `β` for each fixed `x : α`. -/
theorem IsSquareBoundedSeq.tendstoUniformly_right {φ : ℕ → α → ℂ} {ψ : ℕ → β → ℂ}
    (hφ : IsSquareBoundedSeq φ) (hψ : IsSquareBoundedSeq ψ) (x : α) :
    TendstoUniformly (fun N y ↦ ∑ n ∈ Finset.range N, φ n x * ψ n y)
      (fun y ↦ ∑' n, φ n x * ψ n y) atTop := by
  simpa only [mul_comm (ψ _ _) (φ _ x)] using hψ.tendstoUniformly_left hφ x

/-- Predicate asserting that `(φ, ψ)` is a *Haagerup tensor representation* of `Φ : α → β → ℂ`. -/
def IsHaagerupRepresentation (X : Set (α → ℂ)) (Y : Set (β → ℂ)) (Φ : α → β → ℂ)
    (φ : ℕ → α → ℂ) (ψ : ℕ → β → ℂ) : Prop :=
  (∀ n, φ n ∈ X) ∧ (∀ n, ψ n ∈ Y) ∧ IsSquareBoundedSeq φ ∧ IsSquareBoundedSeq ψ ∧
    ∀ x y, HasSum (fun n ↦ φ n x * ψ n y) (Φ x y)

/-- Definitional expansion of `HaagerupTensor.IsHaagerupRepresentation`. -/
theorem isHaagerupRepresentation_def (X : Set (α → ℂ)) (Y : Set (β → ℂ)) (Φ : α → β → ℂ)
    (φ : ℕ → α → ℂ) (ψ : ℕ → β → ℂ) : IsHaagerupRepresentation X Y Φ φ ψ ↔
      (∀ n, φ n ∈ X) ∧ (∀ n, ψ n ∈ Y) ∧ IsSquareBoundedSeq φ ∧ IsSquareBoundedSeq ψ ∧
        ∀ x y, HasSum (fun n ↦ φ n x * ψ n y) (Φ x y) := by rfl

/-- Equivalent `tsum` characterization of `IsHaagerupRepresentation`. -/
theorem isHaagerupRepresentation_iff_tsum (X : Set (α → ℂ)) (Y : Set (β → ℂ)) (Φ : α → β → ℂ)
    (φ : ℕ → α → ℂ) (ψ : ℕ → β → ℂ) : IsHaagerupRepresentation X Y Φ φ ψ ↔
      (∀ n, φ n ∈ X) ∧ (∀ n, ψ n ∈ Y) ∧ IsSquareBoundedSeq φ ∧ IsSquareBoundedSeq ψ ∧
        ∀ x y, Φ x y = ∑' n, φ n x * ψ n y := by
  rw [isHaagerupRepresentation_def]
  exact and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr_right fun hφ ↦
    and_congr_right fun hψ ↦ forall_congr' fun x ↦ forall_congr' fun y ↦
      ⟨fun h ↦ h.tsum_eq.symm, fun h ↦ h ▸ (hφ.summable_mul hψ x y).hasSum⟩

/-- Pointwise series formula `∑' n, φ n x * ψ n y = Φ x y` for a Haagerup representation. -/
theorem IsHaagerupRepresentation.tsum_eq {φ : ℕ → α → ℂ} {ψ : ℕ → β → ℂ}
    (h : IsHaagerupRepresentation X Y Φ φ ψ) (x : α) (y : β) :
    ∑' n, φ n x * ψ n y = Φ x y := (h.2.2.2.2 x y).tsum_eq

/-- Uniform convergence on `α` of partial sums of a Haagerup representation to `fun x ↦ Φ x y`. -/
theorem IsHaagerupRepresentation.tendstoUniformly_left {φ : ℕ → α → ℂ} {ψ : ℕ → β → ℂ}
    (h : IsHaagerupRepresentation X Y Φ φ ψ) (y : β) :
    TendstoUniformly (fun N x ↦ ∑ n ∈ Finset.range N, φ n x * ψ n y) (fun x ↦ Φ x y) atTop := by
  simpa only [h.tsum_eq] using h.2.2.1.tendstoUniformly_left h.2.2.2.1 y

/-- Uniform convergence on `β` of partial sums of a Haagerup representation to `fun y ↦ Φ x y`. -/
theorem IsHaagerupRepresentation.tendstoUniformly_right {φ : ℕ → α → ℂ} {ψ : ℕ → β → ℂ}
    (h : IsHaagerupRepresentation X Y Φ φ ψ) (x : α) :
    TendstoUniformly (fun N y ↦ ∑ n ∈ Finset.range N, φ n x * ψ n y) (fun y ↦ Φ x y) atTop := by
  simpa only [h.tsum_eq] using h.2.2.1.tendstoUniformly_right h.2.2.2.1 x

/-- Membership in the **Haagerup tensor product** $X \otimes_{\mathrm{h}} Y$. -/
def MemHaagerupTensor (X : Set (α → ℂ)) (Y : Set (β → ℂ)) (Φ : α → β → ℂ) : Prop :=
  ∃ φ ψ, IsHaagerupRepresentation X Y Φ φ ψ

/-- Definitional expansion of `HaagerupTensor.MemHaagerupTensor`. -/
theorem memHaagerupTensor_def (X : Set (α → ℂ)) (Y : Set (β → ℂ)) (Φ : α → β → ℂ) :
    MemHaagerupTensor X Y Φ ↔ ∃ φ ψ, IsHaagerupRepresentation X Y Φ φ ψ := by rfl

/-- Argument transposition preserves `MemHaagerupTensor`. -/
theorem MemHaagerupTensor.swap (h : MemHaagerupTensor X Y Φ) :
    MemHaagerupTensor Y X (fun y x ↦ Φ x y) :=
  let ⟨φ, ψ, hr⟩ := h; ⟨ψ, φ, hr.2.1, hr.1, hr.2.2.2.1, hr.2.2.1,
    fun y x ↦ by simpa only [mul_comm] using hr.2.2.2.2 x y⟩

/-- The **Haagerup tensor norm** $\|\Phi\|_{X \otimes_{\mathrm{h}} Y}$ (defaulting to `0`). -/
noncomputable def haagerupNorm (X : Set (α → ℂ)) (Y : Set (β → ℂ)) (Φ : α → β → ℂ) : ℝ :=
  sInf { r | ∃ φ ψ, IsHaagerupRepresentation X Y Φ φ ψ ∧ r = seqSquareNorm φ * seqSquareNorm ψ }

/-- Definitional expansion of `HaagerupTensor.haagerupNorm`. -/
theorem haagerupNorm_def (X : Set (α → ℂ)) (Y : Set (β → ℂ)) (Φ : α → β → ℂ) :
    haagerupNorm X Y Φ = sInf { r | ∃ φ ψ, IsHaagerupRepresentation X Y Φ φ ψ ∧
      r = seqSquareNorm φ * seqSquareNorm ψ } := by rfl

/-- Complex vector subspace of `α → ℂ` closed under sequential uniform convergence. -/
def IsUniformlyClosedSubspace (X : Set (α → ℂ)) : Prop :=
  (0 : α → ℂ) ∈ X ∧ (∀ f ∈ X, ∀ g ∈ X, f + g ∈ X) ∧ (∀ (c : ℂ) f, f ∈ X → c • f ∈ X) ∧
    ∀ (f : ℕ → α → ℂ) (g : α → ℂ), (∀ n, f n ∈ X) → TendstoUniformly f g atTop → g ∈ X

/-- Definitional expansion of `HaagerupTensor.IsUniformlyClosedSubspace`. -/
theorem isUniformlyClosedSubspace_def (X : Set (α → ℂ)) : IsUniformlyClosedSubspace X ↔
    (0 : α → ℂ) ∈ X ∧ (∀ f ∈ X, ∀ g ∈ X, f + g ∈ X) ∧ (∀ (c : ℂ) f, f ∈ X → c • f ∈ X) ∧
      ∀ (f : ℕ → α → ℂ) (g : α → ℂ), (∀ n, f n ∈ X) → TendstoUniformly f g atTop → g ∈ X := by rfl

/-- **Automatic left-slice membership** in uniformly closed vector subspaces. -/
theorem MemHaagerupTensor.slice_left_mem (hX : IsUniformlyClosedSubspace X)
    (hΦ : MemHaagerupTensor X Y Φ) (y : β) : (fun x ↦ Φ x y) ∈ X := by
  obtain ⟨φ, ψ, hrep⟩ := hΦ
  refine hX.2.2.2 _ _ (fun N ↦ ?_) (hrep.tendstoUniformly_left y)
  induction N with
  | zero => exact (show (fun x : α ↦ ∑ n ∈ Finset.range 0, φ n x * ψ n y) = 0 from
      funext fun _ ↦ Finset.sum_range_zero _) ▸ hX.1
  | succ N ih =>
    exact (show (fun x ↦ ∑ n ∈ Finset.range (N + 1), φ n x * ψ n y) =
        (fun x ↦ ∑ n ∈ Finset.range N, φ n x * ψ n y) + (ψ N y • φ N) from funext fun x ↦ by
      rw [Finset.sum_range_succ, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_comm]) ▸
      hX.2.1 _ ih _ (hX.2.2.1 (ψ N y) (φ N) (hrep.1 N))

/-- **Automatic right-slice membership** in uniformly closed vector subspaces. -/
theorem MemHaagerupTensor.slice_right_mem (hY : IsUniformlyClosedSubspace Y)
    (hΦ : MemHaagerupTensor X Y Φ) (x : α) : (fun y ↦ Φ x y) ∈ Y :=
  hΦ.swap.slice_left_mem hY x

end HaagerupDefsAndConvergence

/-! ### 3. Norm Bounds, Algebraic Operations, and Discrete Schur Embedding -/
section NormAndAlgebra
variable {α : Type u} {β : Type v} {X : Set (α → ℂ)} {Y : Set (β → ℂ)} {Φ : α → β → ℂ}

private lemma bddBelow_haagerupSet (X : Set (α → ℂ)) (Y : Set (β → ℂ)) (Φ : α → β → ℂ) :
    BddBelow { r | ∃ φ ψ, IsHaagerupRepresentation X Y Φ φ ψ ∧
      r = seqSquareNorm φ * seqSquareNorm ψ } :=
  ⟨0, fun _ ⟨φ, ψ, _, hr⟩ ↦ hr ▸ mul_nonneg (seqSquareNorm_nonneg φ) (seqSquareNorm_nonneg ψ)⟩

/-- `haagerupNorm` is always nonnegative. -/
theorem haagerupNorm_nonneg (X : Set (α → ℂ)) (Y : Set (β → ℂ)) (Φ : α → β → ℂ) :
    0 ≤ haagerupNorm X Y Φ := by
  by_cases hne : ({ r | ∃ φ ψ, IsHaagerupRepresentation X Y Φ φ ψ ∧
      r = seqSquareNorm φ * seqSquareNorm ψ }).Nonempty
  · exact le_csInf hne fun _ ⟨φ, ψ, _, hr⟩ ↦
      hr ▸ mul_nonneg (seqSquareNorm_nonneg φ) (seqSquareNorm_nonneg ψ)
  · rw [haagerupNorm, Set.not_nonempty_iff_eq_empty.mp hne, Real.sInf_empty]

/-- If `¬ MemHaagerupTensor X Y Φ`, `haagerupNorm X Y Φ` defaults to `0`. -/
theorem haagerupNorm_of_not_memHaagerupTensor (h : ¬ MemHaagerupTensor X Y Φ) :
    haagerupNorm X Y Φ = 0 := by
  have hemp : { r | ∃ φ ψ, IsHaagerupRepresentation X Y Φ φ ψ ∧
      r = seqSquareNorm φ * seqSquareNorm ψ } = ∅ :=
    Set.eq_empty_iff_forall_notMem.mpr fun _ ⟨φ, ψ, hr, _⟩ ↦ h ⟨φ, ψ, hr⟩
  rw [haagerupNorm, hemp, Real.sInf_empty]

/-- Any Haagerup representation gives `haagerupNorm X Y Φ ≤ seqSquareNorm φ * seqSquareNorm ψ`. -/
theorem IsHaagerupRepresentation.haagerupNorm_le {φ : ℕ → α → ℂ} {ψ : ℕ → β → ℂ}
    (h : IsHaagerupRepresentation X Y Φ φ ψ) :
    haagerupNorm X Y Φ ≤ seqSquareNorm φ * seqSquareNorm ψ :=
  csInf_le (bddBelow_haagerupSet X Y Φ) ⟨φ, ψ, h, rfl⟩

/-- Explicit row-square bounds `M₁` and `M₂` imply `haagerupNorm X Y Φ ≤ M₁ * M₂`. -/
theorem haagerupNorm_le_mul_of_isRowSquareBounded {φ : ℕ → α → ℂ} {ψ : ℕ → β → ℂ} {M₁ M₂ : ℝ}
    (h : IsHaagerupRepresentation X Y Φ φ ψ) (hφ : IsRowSquareBounded φ M₁)
    (hψ : IsRowSquareBounded ψ M₂) : haagerupNorm X Y Φ ≤ M₁ * M₂ :=
  h.haagerupNorm_le.trans <|
    mul_le_mul hφ.seqSquareNorm_le hψ.seqSquareNorm_le (seqSquareNorm_nonneg ψ) hφ.1

/-- Direct quadratic `HasSum` criterion yielding `haagerupNorm X Y Φ ≤ C` without `ε`-loss. -/
theorem isHaagerupRepresentation_and_haagerupNorm_le_of_hasSum_sq_le
    {φ : ℕ → α → ℂ} {ψ : ℕ → β → ℂ} {C : ℝ} (hC : 0 ≤ C) (hφX : ∀ n, φ n ∈ X)
    (hψY : ∀ n, ψ n ∈ Y) (hsum : ∀ x y, HasSum (fun n ↦ φ n x * ψ n y) (Φ x y))
    (hφ_sq : ∀ x, ∃ s₁ ≤ C, HasSum (fun n ↦ ‖φ n x‖ ^ 2) s₁)
    (hψ_sq : ∀ y, ∃ s₂ ≤ C, HasSum (fun n ↦ ‖ψ n y‖ ^ 2) s₂) :
    IsHaagerupRepresentation X Y Φ φ ψ ∧ haagerupNorm X Y Φ ≤ C := by
  have hφ_r := isRowSquareBounded_sqrt_of_hasSum_le hC hφ_sq
  have hψ_r := isRowSquareBounded_sqrt_of_hasSum_le hC hψ_sq
  have hrep : IsHaagerupRepresentation X Y Φ φ ψ :=
    ⟨hφX, hψY, hφ_r.isSquareBoundedSeq, hψ_r.isSquareBoundedSeq, hsum⟩
  exact ⟨hrep, by simpa only [Real.mul_self_sqrt hC] using
    haagerupNorm_le_mul_of_isRowSquareBounded hrep hφ_r hψ_r⟩

/-- Infimum characterization of `haagerupNorm X Y Φ ≤ C` for `Φ ∈ MemHaagerupTensor X Y`. -/
theorem haagerupNorm_le_iff (hΦ : MemHaagerupTensor X Y Φ) {C : ℝ} : haagerupNorm X Y Φ ≤ C ↔
    ∀ ε > 0, ∃ φ ψ, IsHaagerupRepresentation X Y Φ φ ψ ∧
      seqSquareNorm φ * seqSquareNorm ψ ≤ C + ε := by
  obtain ⟨φ₀, ψ₀, hrep₀⟩ := hΦ
  refine ⟨fun hle ε hε ↦ ?_, fun h ↦ le_of_forall_pos_le_add fun ε hε ↦ ?_⟩
  · by_contra! hgt
    have hge : C + ε ≤ haagerupNorm X Y Φ :=
      le_csInf ⟨_, φ₀, ψ₀, hrep₀, rfl⟩ fun _ ⟨φ, ψ, hr, h⟩ ↦ h ▸ (hgt φ ψ hr).le
    linarith
  · obtain ⟨φ, ψ, hrep, hle⟩ := h ε hε; exact hrep.haagerupNorm_le.trans hle

/-- Monotonicity of `MemHaagerupTensor` in `X` and `Y`. -/
theorem MemHaagerupTensor.mono {X₁ X₂ : Set (α → ℂ)} {Y₁ Y₂ : Set (β → ℂ)}
    (hX : X₁ ⊆ X₂) (hY : Y₁ ⊆ Y₂) (h : MemHaagerupTensor X₁ Y₁ Φ) : MemHaagerupTensor X₂ Y₂ Φ :=
  let ⟨φ, ψ, hr⟩ := h; ⟨φ, ψ, fun n ↦ hX (hr.1 n), fun n ↦ hY (hr.2.1 n), hr.2.2⟩

/-- Antitonicity of `haagerupNorm` when enlarging `X₁ ⊆ X₂` and `Y₁ ⊆ Y₂` on `X₁ ⊗_h Y₁`. -/
theorem haagerupNorm_anti {X₁ X₂ : Set (α → ℂ)} {Y₁ Y₂ : Set (β → ℂ)}
    (hX : X₁ ⊆ X₂) (hY : Y₁ ⊆ Y₂) (h : MemHaagerupTensor X₁ Y₁ Φ) :
    haagerupNorm X₂ Y₂ Φ ≤ haagerupNorm X₁ Y₁ Φ := by
  obtain ⟨φ₀, ψ₀, hrep₀⟩ := h
  exact le_csInf ⟨_, φ₀, ψ₀, hrep₀, rfl⟩ fun _ ⟨_, _, hr, h⟩ ↦ h ▸
    IsHaagerupRepresentation.haagerupNorm_le ⟨fun n ↦ hX (hr.1 n), fun n ↦ hY (hr.2.1 n), hr.2.2⟩

/-- Argument transposition preserves `haagerupNorm` isometrically. -/
theorem haagerupNorm_swap (X : Set (α → ℂ)) (Y : Set (β → ℂ)) (Φ : α → β → ℂ) :
    haagerupNorm Y X (fun y x ↦ Φ x y) = haagerupNorm X Y Φ := by
  rw [haagerupNorm, haagerupNorm]; congr 1; ext r
  exact ⟨fun ⟨ψ, φ, hr, h⟩ ↦ ⟨φ, ψ, ⟨hr.2.1, hr.1, hr.2.2.2.1, hr.2.2.1,
      fun x y ↦ by simpa only [mul_comm] using hr.2.2.2.2 y x⟩, h.trans (mul_comm _ _)⟩,
    fun ⟨φ, ψ, hr, h⟩ ↦ ⟨ψ, φ, ⟨hr.2.1, hr.1, hr.2.2.2.1, hr.2.2.1,
      fun y x ↦ by simpa only [mul_comm] using hr.2.2.2.2 x y⟩, h.trans (mul_comm _ _)⟩⟩

/-- Pullback stability and contraction for `MemHaagerupTensor` and `haagerupNorm`. -/
theorem memHaagerupTensor_and_norm_comp_le {α' β' : Type*} {X' : Set (α' → ℂ)} {Y' : Set (β' → ℂ)}
    (f : α' → α) (g : β' → β) (hf : ∀ u ∈ X, (u ∘ f) ∈ X') (hg : ∀ v ∈ Y, (v ∘ g) ∈ Y')
    (h : MemHaagerupTensor X Y Φ) : MemHaagerupTensor X' Y' (fun x' y' ↦ Φ (f x') (g y')) ∧
      haagerupNorm X' Y' (fun x' y' ↦ Φ (f x') (g y')) ≤ haagerupNorm X Y Φ := by
  have hc {φ ψ} (hr : IsHaagerupRepresentation X Y Φ φ ψ) :
      IsHaagerupRepresentation X' Y' (fun x' y' ↦ Φ (f x') (g y'))
        (fun n ↦ φ n ∘ f) (fun n ↦ ψ n ∘ g) ∧
      IsRowSquareBounded (fun n ↦ φ n ∘ f) (seqSquareNorm φ) ∧
      IsRowSquareBounded (fun n ↦ ψ n ∘ g) (seqSquareNorm ψ) :=
    let hφ' : IsRowSquareBounded (fun n ↦ φ n ∘ f) (seqSquareNorm φ) :=
      ⟨seqSquareNorm_nonneg φ, fun x' ↦ hr.2.2.1.isRowSquareBounded_seqSquareNorm.2 (f x')⟩
    let hψ' : IsRowSquareBounded (fun n ↦ ψ n ∘ g) (seqSquareNorm ψ) :=
      ⟨seqSquareNorm_nonneg ψ, fun y' ↦ hr.2.2.2.1.isRowSquareBounded_seqSquareNorm.2 (g y')⟩
    ⟨⟨fun n ↦ hf _ (hr.1 n), fun n ↦ hg _ (hr.2.1 n), hφ'.isSquareBoundedSeq,
      hψ'.isSquareBoundedSeq, fun x' y' ↦ hr.2.2.2.2 (f x') (g y')⟩, hφ', hψ'⟩
  obtain ⟨φ₀, ψ₀, hr₀⟩ := h
  exact ⟨⟨_, _, (hc hr₀).1⟩, le_csInf ⟨_, φ₀, ψ₀, hr₀, rfl⟩ fun _ ⟨_, _, hr, h⟩ ↦
    h ▸ haagerupNorm_le_mul_of_isRowSquareBounded (hc hr).1 (hc hr).2.1 (hc hr).2.2⟩

private lemma exists_lp_inner_of_isHaagerupRepresentation {φ : ℕ → α → ℂ} {ψ : ℕ → β → ℂ}
    (h : IsHaagerupRepresentation X Y Φ φ ψ) :
    ∃ (u : α → lp (fun _ : ℕ ↦ ℂ) 2) (v : β → lp (fun _ : ℕ ↦ ℂ) 2),
      (∀ x y, Φ x y = ⟪u x, v y⟫_ℂ) ∧
        (∀ x, ‖u x‖ ≤ seqSquareNorm φ) ∧ (∀ y, ‖v y‖ ≤ seqSquareNorm ψ) := by
  let u : α → lp (fun _ : ℕ ↦ ℂ) 2 := fun x ↦ ⟨fun n ↦ star (φ n x),
    memℓp_gen (by simpa only [ENNReal.toReal_ofNat, Real.rpow_two, norm_star] using h.2.2.1.1 x)⟩
  let v : β → lp (fun _ : ℕ ↦ ℂ) 2 := fun y ↦ ⟨fun n ↦ ψ n y,
    memℓp_gen (by simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using h.2.2.2.1.1 y)⟩
  have hnorm {w : lp (fun _ : ℕ ↦ ℂ) 2} {M : ℝ} (hM : 0 ≤ M)
      (hle : (∑' n : ℕ, ‖w n‖ ^ 2) ≤ M ^ 2) : ‖w‖ ≤ M := by
    have hsq : ‖w‖ ^ 2 = ∑' n : ℕ, ‖w n‖ ^ 2 := by
      simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using
        lp.norm_rpow_eq_tsum (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal) w
    exact (sq_le_sq₀ (norm_nonneg _) hM).mp (hsq ▸ hle)
  refine ⟨u, v, fun x y ↦ ?_, fun x ↦ hnorm (seqSquareNorm_nonneg φ)
    (by simpa only [u, lp.coe_mk, norm_star] using h.2.2.1.tsum_norm_sq_le_seqSquareNorm_sq x),
    fun y ↦ hnorm (seqSquareNorm_nonneg ψ) (h.2.2.2.1.tsum_norm_sq_le_seqSquareNorm_sq y)⟩
  rw [lp.inner_eq_tsum, show (fun n : ℕ ↦ ⟪(u x) n, (v y) n⟫_ℂ) = fun n ↦ φ n x * ψ n y from
    funext fun n ↦ by simp [u, v, mul_comm], h.tsum_eq x y]

/-- **Haagerup-to-Schur embedding**: every `Φ ∈ X ⊗_h Y` is a discrete Schur multiplier. -/
theorem isDiscreteSchurMultiplier_of_memHaagerupTensor (hΦ : MemHaagerupTensor X Y Φ) :
    IsDiscreteSchurMultiplier Φ := by
  obtain ⟨_, _, hrep⟩ := hΦ
  obtain ⟨u, v, h_eq, hu, hv⟩ := exists_lp_inner_of_isHaagerupRepresentation hrep
  exact isDiscreteSchurMultiplier_of_inner_eq h_eq hu hv

/-- **Discrete Schur norm vs. Haagerup norm**: `discreteSchurNorm Φ ≤ haagerupNorm X Y Φ`. -/
theorem discreteSchurNorm_le_haagerupNorm (hΦ : MemHaagerupTensor X Y Φ) :
    discreteSchurNorm Φ ≤ haagerupNorm X Y Φ := by
  obtain ⟨φ₀, ψ₀, hrep₀⟩ := hΦ
  refine le_csInf ⟨_, φ₀, ψ₀, hrep₀, rfl⟩ fun _ ⟨φ, ψ, hrep, hr⟩ ↦ hr ▸ ?_
  obtain ⟨u, v, h_eq, hu, hv⟩ := exists_lp_inner_of_isHaagerupRepresentation hrep
  exact discreteSchurNorm_le_of_inner_eq
    (seqSquareNorm_nonneg φ) (seqSquareNorm_nonneg ψ) h_eq hu hv

/-- Pointwise entry bound `‖Φ x y‖ ≤ haagerupNorm X Y Φ` for `Φ ∈ MemHaagerupTensor X Y`. -/
theorem norm_apply_le_haagerupNorm (hΦ : MemHaagerupTensor X Y Φ) (x : α) (y : β) :
    ‖Φ x y‖ ≤ haagerupNorm X Y Φ :=
  (norm_entry_le_discreteSchurNorm (isDiscreteSchurMultiplier_of_memHaagerupTensor hΦ) x y).trans
    (discreteSchurNorm_le_haagerupNorm hΦ)

/-- The zero kernel belongs to `X ⊗_h Y` with `haagerupNorm X Y 0 = 0` when `0 ∈ X`, `0 ∈ Y`. -/
theorem memHaagerupTensor_and_norm_zero (hX0 : (0 : α → ℂ) ∈ X) (hY0 : (0 : β → ℂ) ∈ Y) :
    MemHaagerupTensor X Y 0 ∧ haagerupNorm X Y 0 = 0 := by
  have hrep : IsHaagerupRepresentation X Y 0 0 0 :=
    ⟨fun _ ↦ hX0, fun _ ↦ hY0, isSquareBoundedSeq_zero, isSquareBoundedSeq_zero,
      fun _ _ ↦ by simp⟩
  exact ⟨⟨0, 0, hrep⟩, le_antisymm (by simpa using hrep.haagerupNorm_le)
    (haagerupNorm_nonneg X Y 0)⟩

/-- Definiteness `haagerupNorm X Y Φ = 0 ↔ Φ = 0` on `MemHaagerupTensor X Y`. -/
theorem haagerupNorm_eq_zero_iff (hX0 : (0 : α → ℂ) ∈ X) (hY0 : (0 : β → ℂ) ∈ Y)
    (hΦ : MemHaagerupTensor X Y Φ) : haagerupNorm X Y Φ = 0 ↔ Φ = 0 :=
  ⟨fun h0 ↦ funext fun x ↦ funext fun y ↦
      norm_le_zero_iff.mp (h0 ▸ norm_apply_le_haagerupNorm hΦ x y),
    fun h ↦ h ▸ (memHaagerupTensor_and_norm_zero hX0 hY0).2⟩

private lemma isRowSquareBounded_single {γ : Type*} {w : γ → ℂ} {M : ℝ} (hM : 0 ≤ M)
    (hw : ∀ z, ‖w z‖ ≤ M) : IsRowSquareBounded (fun n : ℕ ↦ if n = 0 then w else 0) M :=
  ⟨hM, fun z ↦ by
    have hs : HasSum (fun n : ℕ ↦ ‖(if n = 0 then w else 0) z‖ ^ 2) (‖w z‖ ^ 2) :=
      hasSum_single 0 fun n hn ↦ by simp [hn]
    exact ⟨hs.summable, hs.tsum_eq.trans_le (pow_le_pow_left₀ (norm_nonneg _) (hw z) 2)⟩⟩

/-- Rank-one outer tensor `fun x y ↦ f x * g y` belongs to `X ⊗_h Y` with norm `≤ M₁ * M₂`. -/
theorem memHaagerupTensor_and_norm_le_mul_outer {f : α → ℂ} {g : β → ℂ} {M₁ M₂ : ℝ}
    (hX0 : (0 : α → ℂ) ∈ X) (hY0 : (0 : β → ℂ) ∈ Y) (hfX : f ∈ X) (hgY : g ∈ Y)
    (hM₁ : 0 ≤ M₁) (hM₂ : 0 ≤ M₂) (hf : ∀ x, ‖f x‖ ≤ M₁) (hg : ∀ y, ‖g y‖ ≤ M₂) :
    MemHaagerupTensor X Y (fun x y ↦ f x * g y) ∧
      haagerupNorm X Y (fun x y ↦ f x * g y) ≤ M₁ * M₂ := by
  have hrep : IsHaagerupRepresentation X Y (fun x y ↦ f x * g y)
      (fun n ↦ if n = 0 then f else 0) (fun n ↦ if n = 0 then g else 0) :=
    ⟨fun n ↦ by dsimp; split_ifs <;> assumption, fun n ↦ by dsimp; split_ifs <;> assumption,
      (isRowSquareBounded_single hM₁ hf).isSquareBoundedSeq,
      (isRowSquareBounded_single hM₂ hg).isSquareBoundedSeq,
      fun x y ↦ hasSum_single 0 fun n hn ↦ by simp [hn]⟩
  exact ⟨⟨_, _, hrep⟩, haagerupNorm_le_mul_of_isRowSquareBounded hrep
    (isRowSquareBounded_single hM₁ hf) (isRowSquareBounded_single hM₂ hg)⟩

private lemma smul_rep {φ : ℕ → α → ℂ} {ψ : ℕ → β → ℂ} (hXsmul : ∀ (c : ℂ) f, f ∈ X → c • f ∈ X)
    (c : ℂ) (h : IsHaagerupRepresentation X Y Φ φ ψ) :
    IsHaagerupRepresentation X Y (c • Φ) (c • φ) ψ :=
  ⟨fun n ↦ hXsmul c (φ n) (h.1 n), h.2.1, h.2.2.1.smul c, h.2.2.2.1, fun x y ↦ by
    simpa only [Pi.smul_apply, smul_eq_mul, mul_assoc] using (h.2.2.2.2 x y).mul_left c⟩

/-- Scalar multiplication preserves `MemHaagerupTensor` when `X` is closed under `•`. -/
theorem MemHaagerupTensor.smul (hXsmul : ∀ (c : ℂ) f, f ∈ X → c • f ∈ X) (c : ℂ)
    (h : MemHaagerupTensor X Y Φ) : MemHaagerupTensor X Y (c • Φ) :=
  let ⟨φ, ψ, hr⟩ := h; ⟨c • φ, ψ, smul_rep hXsmul c hr⟩

/-- Scalar homogeneity of `haagerupNorm` when `0 ∈ X`, `0 ∈ Y`, and `X` is closed under `•`. -/
theorem haagerupNorm_smul (hX0 : (0 : α → ℂ) ∈ X) (hY0 : (0 : β → ℂ) ∈ Y)
    (hXsmul : ∀ (c : ℂ) f, f ∈ X → c • f ∈ X) (c : ℂ) (Φ : α → β → ℂ) :
    haagerupNorm X Y (c • Φ) = ‖c‖ * haagerupNorm X Y Φ := by
  by_cases hc : c = 0
  · subst hc; rw [zero_smul, (memHaagerupTensor_and_norm_zero hX0 hY0).2, norm_zero, zero_mul]
  have hc_pos : 0 < ‖c‖ := norm_pos_iff.mpr hc
  by_cases hΦ : MemHaagerupTensor X Y Φ
  · obtain ⟨φ₀, ψ₀, hrep₀⟩ := hΦ
    refine le_antisymm ((div_le_iff₀' hc_pos).mp (le_csInf ⟨_, φ₀, ψ₀, hrep₀, rfl⟩
      fun _ ⟨_, _, hrep, hr⟩ ↦ (div_le_iff₀' hc_pos).mpr <| by
        simpa only [hr, seqSquareNorm_smul, mul_assoc] using
          (smul_rep hXsmul c hrep).haagerupNorm_le))
      (le_csInf ⟨_, c • φ₀, ψ₀, smul_rep hXsmul c hrep₀, rfl⟩ fun _ ⟨_, _, hrep', hr⟩ ↦ ?_)
    have hle := inv_smul_smul₀ hc Φ ▸ (smul_rep hXsmul c⁻¹ hrep').haagerupNorm_le
    rw [seqSquareNorm_smul, norm_inv, mul_assoc, ← hr] at hle
    exact (le_inv_mul_iff₀ hc_pos).mp hle
  · rw [haagerupNorm_of_not_memHaagerupTensor hΦ, haagerupNorm_of_not_memHaagerupTensor
      (fun hs ↦ hΦ (inv_smul_smul₀ hc Φ ▸ hs.smul hXsmul c⁻¹)), mul_zero]

/-- **Balanced representation lemma**: rescaling yields quadratic bounds `≤ haagerupNorm + ε`. -/
theorem exists_balanced_isHaagerupRepresentation (hXsmul : ∀ (c : ℂ) f, f ∈ X → c • f ∈ X)
    (hYsmul : ∀ (c : ℂ) g, g ∈ Y → c • g ∈ Y) (hΦ : MemHaagerupTensor X Y Φ) {ε : ℝ}
    (hε : 0 < ε) : ∃ φ ψ, IsHaagerupRepresentation X Y Φ φ ψ ∧
      seqSquareNorm φ ^ 2 ≤ haagerupNorm X Y Φ + ε ∧
      seqSquareNorm ψ ^ 2 ≤ haagerupNorm X Y Φ + ε := by
  obtain ⟨φ, ψ, hrep, hprod⟩ := (haagerupNorm_le_iff hΦ).mp le_rfl ε hε
  have ha := seqSquareNorm_nonneg φ; have hb := seqSquareNorm_nonneg ψ
  have hN_nn : 0 ≤ haagerupNorm X Y Φ + ε := add_nonneg (haagerupNorm_nonneg X Y Φ) hε.le
  by_cases hab : seqSquareNorm φ = 0 ∨ seqSquareNorm ψ = 0
  · have hΦ0 : ∀ x y, Φ x y = 0 := fun x y ↦ norm_le_zero_iff.mp <|
      (norm_apply_le_haagerupNorm ⟨φ, ψ, hrep⟩ x y).trans
        (hrep.haagerupNorm_le.trans_eq (mul_eq_zero.mpr hab))
    exact ⟨(0 : ℂ) • φ, (0 : ℂ) • ψ, ⟨fun n ↦ hXsmul 0 (φ n) (hrep.1 n),
      fun n ↦ hYsmul 0 (ψ n) (hrep.2.1 n), by simp, by simp, fun x y ↦ by simp [hΦ0 x y]⟩,
      by simpa using hN_nn, by simpa using hN_nn⟩
  · obtain ⟨ha_ne, hb_ne⟩ := not_or.mp hab
    have ha_pos : 0 < seqSquareNorm φ := lt_of_le_of_ne ha (Ne.symm ha_ne)
    have hb_pos : 0 < seqSquareNorm ψ := lt_of_le_of_ne hb (Ne.symm hb_ne)
    let t : ℝ := √(seqSquareNorm ψ / seqSquareNorm φ)
    have ht_pos : 0 < t := Real.sqrt_pos.mpr (div_pos hb_pos ha_pos)
    refine ⟨(t : ℂ) • φ, ((t⁻¹ : ℝ) : ℂ) • ψ, ⟨fun n ↦ hXsmul (t : ℂ) (φ n) (hrep.1 n),
      fun n ↦ hYsmul ((t⁻¹ : ℝ) : ℂ) (ψ n) (hrep.2.1 n), hrep.2.2.1.smul (t : ℂ),
      hrep.2.2.2.1.smul ((t⁻¹ : ℝ) : ℂ), fun x y ↦ ?_⟩, ?_, ?_⟩
    · refine (show (fun n ↦ ((t : ℂ) • φ) n x * (((t⁻¹ : ℝ) : ℂ) • ψ) n y) =
          fun n ↦ φ n x * ψ n y from funext fun n ↦ ?_) ▸ hrep.2.2.2.2 x y
      simp only [Pi.smul_apply, smul_eq_mul]
      calc ((t : ℂ) * φ n x) * (((t⁻¹ : ℝ) : ℂ) * ψ n y)
          = (((t * t⁻¹ : ℝ) : ℂ)) * (φ n x * ψ n y) := by push_cast; ring
        _ = φ n x * ψ n y := by rw [mul_inv_cancel₀ ht_pos.ne', Complex.ofReal_one, one_mul]
    · rw [seqSquareNorm_smul, Complex.norm_real, Real.norm_of_nonneg ht_pos.le, mul_pow,
        Real.sq_sqrt (div_nonneg hb ha)]
      exact (show seqSquareNorm ψ / seqSquareNorm φ * seqSquareNorm φ ^ 2 =
        seqSquareNorm φ * seqSquareNorm ψ by field_simp [ha_pos.ne']) ▸ hprod
    · rw [seqSquareNorm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_pos.mpr ht_pos).le,
        mul_pow, inv_pow, Real.sq_sqrt (div_nonneg hb ha), inv_div]
      exact (show seqSquareNorm φ / seqSquareNorm ψ * seqSquareNorm ψ ^ 2 =
        seqSquareNorm φ * seqSquareNorm ψ by field_simp [hb_pos.ne']) ▸ hprod

private def interleave {γ : Type*} (f g : ℕ → γ) (n : ℕ) : γ :=
  if n % 2 = 0 then f (n / 2) else g (n / 2)

private lemma hasSum_interleave {M : Type*} [AddCommMonoid M] [TopologicalSpace M]
    [ContinuousAdd M] {a b : ℕ → M} {s₁ s₂ : M} (ha : HasSum a s₁) (hb : HasSum b s₂) :
    HasSum (interleave a b) (s₁ + s₂) := by
  let a' : ℕ → M := fun n ↦ if n % 2 = 0 then a (n / 2) else 0
  let b' : ℕ → M := fun n ↦ if n % 2 = 0 then 0 else b (n / 2)
  have hinj_e : Function.Injective (fun k : ℕ ↦ 2 * k) := fun x y h ↦ by dsimp at h; omega
  have hinj_o : Function.Injective (fun k : ℕ ↦ 2 * k + 1) := fun x y h ↦ by dsimp at h; omega
  have ha' : HasSum a' s₁ := (hinj_e.hasSum_iff (f := a') fun n hn ↦ by
    simp [a', show n % 2 ≠ 0 from fun h0 ↦ hn ⟨n / 2, by dsimp; omega⟩]).mp
      ((show a' ∘ (fun k : ℕ ↦ 2 * k) = a from funext fun k ↦ by simp [a']) ▸ ha)
  have hb' : HasSum b' s₂ := (hinj_o.hasSum_iff (f := b') fun n hn ↦ by
    simp [b', show n % 2 = 0 by by_contra h1; exact hn ⟨n / 2, by dsimp; omega⟩]).mp
      ((show b' ∘ (fun k : ℕ ↦ 2 * k + 1) = b from funext fun k ↦ by
        simp [b', show (2 * k + 1) / 2 = k by omega]) ▸ hb)
  exact (show interleave a b = fun n ↦ a' n + b' n from funext fun n ↦ by
    by_cases h : n % 2 = 0 <;> simp [interleave, a', b', h]) ▸ ha'.add hb'

private lemma isRowSquareBounded_interleave {γ : Type*} {f g : ℕ → γ → ℂ}
    (hf : IsSquareBoundedSeq f) (hg : IsSquareBoundedSeq g) :
    IsRowSquareBounded (interleave f g) √(seqSquareNorm f ^ 2 + seqSquareNorm g ^ 2) :=
  isRowSquareBounded_sqrt_of_hasSum_le (by positivity) fun z ↦
    ⟨(∑' k, ‖f k z‖ ^ 2) + ∑' k, ‖g k z‖ ^ 2,
      add_le_add (hf.tsum_norm_sq_le_seqSquareNorm_sq z) (hg.tsum_norm_sq_le_seqSquareNorm_sq z),
      (show (fun n ↦ ‖interleave f g n z‖ ^ 2) =
          interleave (fun k ↦ ‖f k z‖ ^ 2) (fun k ↦ ‖g k z‖ ^ 2) from
        funext fun n ↦ by by_cases hn : n % 2 = 0 <;> simp [interleave, hn]) ▸
        hasSum_interleave (hf.1 z).hasSum (hg.1 z).hasSum⟩

private lemma add_rep_row {Φ₁ Φ₂ : α → β → ℂ} {φ₁ φ₂ : ℕ → α → ℂ} {ψ₁ ψ₂ : ℕ → β → ℂ}
    (h₁ : IsHaagerupRepresentation X Y Φ₁ φ₁ ψ₁) (h₂ : IsHaagerupRepresentation X Y Φ₂ φ₂ ψ₂) :
    IsHaagerupRepresentation X Y (Φ₁ + Φ₂) (interleave φ₁ φ₂) (interleave ψ₁ ψ₂) ∧
      IsRowSquareBounded (interleave φ₁ φ₂) √(seqSquareNorm φ₁ ^ 2 + seqSquareNorm φ₂ ^ 2) ∧
      IsRowSquareBounded (interleave ψ₁ ψ₂) √(seqSquareNorm ψ₁ ^ 2 + seqSquareNorm ψ₂ ^ 2) := by
  have hφ_r := isRowSquareBounded_interleave h₁.2.2.1 h₂.2.2.1
  have hψ_r := isRowSquareBounded_interleave h₁.2.2.2.1 h₂.2.2.2.1
  refine ⟨⟨fun n ↦ by dsimp [interleave]; split_ifs; exacts [h₁.1 _, h₂.1 _],
    fun n ↦ by dsimp [interleave]; split_ifs; exacts [h₁.2.1 _, h₂.2.1 _],
    hφ_r.isSquareBoundedSeq, hψ_r.isSquareBoundedSeq, fun x y ↦ ?_⟩, hφ_r, hψ_r⟩
  exact (show (fun n ↦ interleave φ₁ φ₂ n x * interleave ψ₁ ψ₂ n y) =
      interleave (fun k ↦ φ₁ k x * ψ₁ k y) (fun k ↦ φ₂ k x * ψ₂ k y) from
    funext fun n ↦ by by_cases hn : n % 2 = 0 <;> simp [interleave, hn]) ▸
    hasSum_interleave (h₁.2.2.2.2 x y) (h₂.2.2.2.2 x y)

/-- Addition stability of `MemHaagerupTensor` via even/odd interleaving. -/
theorem MemHaagerupTensor.add {Φ₁ Φ₂ : α → β → ℂ}
    (h₁ : MemHaagerupTensor X Y Φ₁) (h₂ : MemHaagerupTensor X Y Φ₂) :
    MemHaagerupTensor X Y (Φ₁ + Φ₂) :=
  let ⟨_, _, hr₁⟩ := h₁; let ⟨_, _, hr₂⟩ := h₂; ⟨_, _, (add_rep_row hr₁ hr₂).1⟩

/-- **Triangle inequality for `haagerupNorm`** when `X` and `Y` are closed under `•`. -/
theorem haagerupNorm_add_le {Φ₁ Φ₂ : α → β → ℂ}
    (hXsmul : ∀ (c : ℂ) f, f ∈ X → c • f ∈ X) (hYsmul : ∀ (c : ℂ) g, g ∈ Y → c • g ∈ Y)
    (h₁ : MemHaagerupTensor X Y Φ₁) (h₂ : MemHaagerupTensor X Y Φ₂) :
    haagerupNorm X Y (Φ₁ + Φ₂) ≤ haagerupNorm X Y Φ₁ + haagerupNorm X Y Φ₂ := by
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  obtain ⟨_, _, hr₁, hφ₁, hψ₁⟩ :=
    exists_balanced_isHaagerupRepresentation hXsmul hYsmul h₁ (half_pos hε)
  obtain ⟨_, _, hr₂, hφ₂, hψ₂⟩ :=
    exists_balanced_isHaagerupRepresentation hXsmul hYsmul h₂ (half_pos hε)
  obtain ⟨hrep, hφ_r, hψ_r⟩ := add_rep_row hr₁ hr₂
  have hC : 0 ≤ haagerupNorm X Y Φ₁ + haagerupNorm X Y Φ₂ + ε := add_nonneg
    (add_nonneg (haagerupNorm_nonneg X Y Φ₁) (haagerupNorm_nonneg X Y Φ₂)) hε.le
  exact (haagerupNorm_le_mul_of_isRowSquareBounded hrep hφ_r hψ_r).trans
    ((mul_le_mul (Real.sqrt_le_sqrt (by linarith)) (Real.sqrt_le_sqrt (by linarith))
      (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)).trans_eq (Real.mul_self_sqrt hC))

end NormAndAlgebra

/-! ### 4. Separately Continuous Multipliers and Function-Space Specializations -/
section SeparatelyContinuous
variable {α : Type u} {β : Type v} [TopologicalSpace α] [TopologicalSpace β]

/-- **Aleksandrov--Peller Haagerup characterization (norm attainment)** on separable spaces. -/
theorem exists_isHaagerupRepresentation_norm_eq_of_separatelyContinuous
    (hsep : TopologicalSpace.SeparableSpace α ∨ TopologicalSpace.SeparableSpace β)
    {X : Set (α → ℂ)} {Y : Set (β → ℂ)} (hX : IsUniformlyClosedSubspace X)
    (hY : IsUniformlyClosedSubspace Y) {Φ : α → β → ℂ} (hΦ_mult : IsDiscreteSchurMultiplier Φ)
    (hΦ₁ : ∀ y, Continuous fun x ↦ Φ x y) (hΦ₂ : ∀ x, Continuous fun y ↦ Φ x y)
    (hΦX : ∀ y, (fun x ↦ Φ x y) ∈ X) (hΦY : ∀ x, (fun y ↦ Φ x y) ∈ Y) :
    ∃ φ ψ, IsHaagerupRepresentation X Y Φ φ ψ ∧
      seqSquareNorm φ ≤ √(discreteSchurNorm Φ) ∧ seqSquareNorm ψ ≤ √(discreteSchurNorm Φ) ∧
      seqSquareNorm φ * seqSquareNorm ψ = discreteSchurNorm Φ := by
  obtain ⟨H, instN, instI, instC, u, v, h_eq, hu, hv⟩ := exists_hilbert_inner_eq hΦ_mult
  obtain ⟨φ, ψ, hmem, hsum, hφ_sq, hψ_sq⟩ :=
    InnerProductSpace.exists_nat_series_of_separatelyContinuous_mem hsep hΦ₁ hΦ₂ h_eq hu hv
      hX.1 hX.2.1 hX.2.2.1 hX.2.2.2 hY.1 hY.2.1 hY.2.2.1 hY.2.2.2 hΦX hΦY
  have hC := discreteSchurNorm_nonneg Φ
  have hφ_r := isRowSquareBounded_sqrt_of_hasSum_le hC hφ_sq
  have hψ_r := isRowSquareBounded_sqrt_of_hasSum_le hC hψ_sq
  have hrep : IsHaagerupRepresentation X Y Φ φ ψ := ⟨fun n ↦ (hmem n).1, fun n ↦ (hmem n).2,
    hφ_r.isSquareBoundedSeq, hψ_r.isSquareBoundedSeq, hsum⟩
  exact ⟨φ, ψ, hrep, hφ_r.seqSquareNorm_le, hψ_r.seqSquareNorm_le, le_antisymm
    ((mul_le_mul hφ_r.seqSquareNorm_le hψ_r.seqSquareNorm_le (seqSquareNorm_nonneg ψ)
      (Real.sqrt_nonneg _)).trans_eq (Real.mul_self_sqrt hC))
    ((discreteSchurNorm_le_haagerupNorm ⟨φ, ψ, hrep⟩).trans hrep.haagerupNorm_le)⟩

/-- **Aleksandrov--Peller Haagerup membership theorem** for separately continuous multipliers. -/
theorem memHaagerupTensor_of_isDiscreteSchurMultiplier_of_separatelyContinuous
    (hsep : TopologicalSpace.SeparableSpace α ∨ TopologicalSpace.SeparableSpace β)
    {X : Set (α → ℂ)} {Y : Set (β → ℂ)} (hX : IsUniformlyClosedSubspace X)
    (hY : IsUniformlyClosedSubspace Y) {Φ : α → β → ℂ} (hΦ_mult : IsDiscreteSchurMultiplier Φ)
    (hΦ₁ : ∀ y, Continuous fun x ↦ Φ x y) (hΦ₂ : ∀ x, Continuous fun y ↦ Φ x y)
    (hΦX : ∀ y, (fun x ↦ Φ x y) ∈ X) (hΦY : ∀ x, (fun y ↦ Φ x y) ∈ Y) : MemHaagerupTensor X Y Φ :=
  let ⟨φ, ψ, hrep, _⟩ := exists_isHaagerupRepresentation_norm_eq_of_separatelyContinuous
    hsep hX hY hΦ_mult hΦ₁ hΦ₂ hΦX hΦY; ⟨φ, ψ, hrep⟩

/-- **Aleksandrov--Peller isometric norm identity** `haagerupNorm X Y Φ = discreteSchurNorm Φ`. -/
theorem haagerupNorm_eq_discreteSchurNorm_of_separatelyContinuous
    (hsep : TopologicalSpace.SeparableSpace α ∨ TopologicalSpace.SeparableSpace β)
    {X : Set (α → ℂ)} {Y : Set (β → ℂ)} (hX : IsUniformlyClosedSubspace X)
    (hY : IsUniformlyClosedSubspace Y) {Φ : α → β → ℂ} (hΦ_mult : IsDiscreteSchurMultiplier Φ)
    (hΦ₁ : ∀ y, Continuous fun x ↦ Φ x y) (hΦ₂ : ∀ x, Continuous fun y ↦ Φ x y)
    (hΦX : ∀ y, (fun x ↦ Φ x y) ∈ X) (hΦY : ∀ x, (fun y ↦ Φ x y) ∈ Y) :
    haagerupNorm X Y Φ = discreteSchurNorm Φ := by
  obtain ⟨φ, ψ, hr, -, -, heq⟩ := exists_isHaagerupRepresentation_norm_eq_of_separatelyContinuous
    hsep hX hY hΦ_mult hΦ₁ hΦ₂ hΦX hΦY
  exact le_antisymm (hr.haagerupNorm_le.trans_eq heq)
    (discreteSchurNorm_le_haagerupNorm ⟨φ, ψ, hr⟩)

/-- Two-way equivalence for uniformly closed subspaces `X ⊆ C(α, ℂ)` and `Y ⊆ C(β, ℂ)`. -/
theorem memHaagerupTensor_iff_isDiscreteSchurMultiplier_of_continuous
    (hsep : TopologicalSpace.SeparableSpace α ∨ TopologicalSpace.SeparableSpace β)
    {X : Set (α → ℂ)} {Y : Set (β → ℂ)} (hX : IsUniformlyClosedSubspace X)
    (hY : IsUniformlyClosedSubspace Y) (hX_cont : ∀ f ∈ X, Continuous f)
    (hY_cont : ∀ g ∈ Y, Continuous g) (Φ : α → β → ℂ) :
    MemHaagerupTensor X Y Φ ↔ IsDiscreteSchurMultiplier Φ ∧
      (∀ y, (fun x ↦ Φ x y) ∈ X) ∧ (∀ x, (fun y ↦ Φ x y) ∈ Y) :=
  ⟨fun h ↦ ⟨isDiscreteSchurMultiplier_of_memHaagerupTensor h,
      h.slice_left_mem hX, h.slice_right_mem hY⟩,
    fun ⟨hm, hx, hy⟩ ↦ memHaagerupTensor_of_isDiscreteSchurMultiplier_of_separatelyContinuous
      hsep hX hY hm (fun y ↦ hX_cont _ (hx y)) (fun x ↦ hY_cont _ (hy x)) hx hy⟩

/-- Isometric norm equality on uniformly closed subspaces of continuous functions. -/
theorem haagerupNorm_eq_discreteSchurNorm_of_continuous
    (hsep : TopologicalSpace.SeparableSpace α ∨ TopologicalSpace.SeparableSpace β)
    {X : Set (α → ℂ)} {Y : Set (β → ℂ)} (hX : IsUniformlyClosedSubspace X)
    (hY : IsUniformlyClosedSubspace Y) (hX_cont : ∀ f ∈ X, Continuous f)
    (hY_cont : ∀ g ∈ Y, Continuous g) {Φ : α → β → ℂ} (hΦ : MemHaagerupTensor X Y Φ) :
    haagerupNorm X Y Φ = discreteSchurNorm Φ :=
  haagerupNorm_eq_discreteSchurNorm_of_separatelyContinuous hsep hX hY
    (isDiscreteSchurMultiplier_of_memHaagerupTensor hΦ)
    (fun y ↦ hX_cont _ (hΦ.slice_left_mem hX y)) (fun x ↦ hY_cont _ (hΦ.slice_right_mem hY x))
    (hΦ.slice_left_mem hX) (hΦ.slice_right_mem hY)

/-- Every norm-closed `S : Submodule ℂ (α →ᵇ ℂ)` embeds as a uniformly closed subspace. -/
theorem isUniformlyClosedSubspace_image_closed_boundedContinuousFunction
    (S : Submodule ℂ (α →ᵇ ℂ)) (hS : IsClosed (S : Set (α →ᵇ ℂ))) :
    IsUniformlyClosedSubspace (DFunLike.coe '' (S : Set (α →ᵇ ℂ))) := by
  refine ⟨⟨0, S.zero_mem, rfl⟩, ?_, ?_, fun f g hf hunif ↦ ?_⟩
  · rintro _ ⟨f, hf, rfl⟩ _ ⟨g, hg, rfl⟩; exact ⟨f + g, S.add_mem hf hg, rfl⟩
  · rintro c _ ⟨f, hf, rfl⟩; exact ⟨c • f, S.smul_mem c hf, rfl⟩
  · choose F hFS hFeq using hf
    have hg_cont : Continuous g := hunif.continuous
      ((Eventually.of_forall fun n ↦ by rw [← hFeq n]; exact (F n).continuous).frequently)
    obtain ⟨N, hN⟩ := (Metric.tendstoUniformly_iff.mp hunif 1 one_pos).exists
    let G : α →ᵇ ℂ := BoundedContinuousFunction.ofNormedAddCommGroup g hg_cont (‖F N‖ + 1)
      fun x ↦ by
        have hd : ‖g x - F N x‖ < 1 := by simpa only [dist_eq_norm, ← hFeq N] using hN x
        linarith [norm_sub_norm_le (g x) (F N x), (F N).norm_coe_le_norm x]
    have hFG : Tendsto F atTop (𝓝 G) := Metric.tendsto_nhds.mpr fun ε hε ↦ by
      filter_upwards [Metric.tendstoUniformly_iff.mp hunif (ε / 2) (half_pos hε)] with n hn
      refine lt_of_le_of_lt ((BoundedContinuousFunction.dist_le (half_pos hε).le).mpr fun x ↦ ?_)
        (half_lt_self hε)
      have hnx : dist (g x) (F n x) < ε / 2 := by simpa only [← hFeq n] using hn x
      exact (dist_comm (F n x) (g x)).trans_le hnx.le
    exact ⟨G, hS.mem_of_tendsto hFG (Eventually.of_forall hFS), rfl⟩

/-- `Set.range (DFunLike.coe : (α →ᵇ ℂ) → α → ℂ)` is a uniformly closed subspace of `α → ℂ`. -/
theorem isUniformlyClosedSubspace_range_boundedContinuousFunction :
    IsUniformlyClosedSubspace (Set.range (DFunLike.coe : (α →ᵇ ℂ) → α → ℂ)) := by
  simpa only [Submodule.top_coe, Set.image_univ] using
    isUniformlyClosedSubspace_image_closed_boundedContinuousFunction (α := α) ⊤ isClosed_univ

/-- **Specialization to $C_b(\alpha) \otimes_{\mathrm{h}} C_b(\beta)$** on separable spaces. -/
theorem memHaagerupTensor_range_boundedContinuousFunction_iff
    (hsep : TopologicalSpace.SeparableSpace α ∨ TopologicalSpace.SeparableSpace β)
    (Φ : α → β → ℂ) : MemHaagerupTensor (Set.range (DFunLike.coe : (α →ᵇ ℂ) → α → ℂ))
      (Set.range (DFunLike.coe : (β →ᵇ ℂ) → β → ℂ)) Φ ↔ IsDiscreteSchurMultiplier Φ ∧
        (∀ y, Continuous fun x ↦ Φ x y) ∧ (∀ x, Continuous fun y ↦ Φ x y) := by
  rw [memHaagerupTensor_iff_isDiscreteSchurMultiplier_of_continuous hsep
    isUniformlyClosedSubspace_range_boundedContinuousFunction
    isUniformlyClosedSubspace_range_boundedContinuousFunction
    (fun _ ⟨f, hf⟩ ↦ hf ▸ f.continuous) (fun _ ⟨g, hg⟩ ↦ hg ▸ g.continuous)]
  exact ⟨fun ⟨hm, hx, hy⟩ ↦ ⟨hm, fun y ↦ let ⟨f, hf⟩ := hx y; hf ▸ f.continuous,
      fun x ↦ let ⟨g, hg⟩ := hy x; hg ▸ g.continuous⟩,
    fun ⟨hm, hx, hy⟩ ↦ ⟨hm,
      fun y ↦ ⟨BoundedContinuousFunction.ofNormedAddCommGroup _ (hx y) (discreteSchurNorm Φ)
        (fun x ↦ norm_entry_le_discreteSchurNorm hm x y), rfl⟩,
      fun x ↦ ⟨BoundedContinuousFunction.ofNormedAddCommGroup _ (hy x) (discreteSchurNorm Φ)
        (fun y ↦ norm_entry_le_discreteSchurNorm hm x y), rfl⟩⟩⟩

/-- Isometric norm equality on $C_b(\alpha) \otimes_{\mathrm{h}} C_b(\beta)$. -/
theorem haagerupNorm_range_boundedContinuousFunction_eq
    (hsep : TopologicalSpace.SeparableSpace α ∨ TopologicalSpace.SeparableSpace β) {Φ : α → β → ℂ}
    (hΦ : MemHaagerupTensor (Set.range (DFunLike.coe : (α →ᵇ ℂ) → α → ℂ))
      (Set.range (DFunLike.coe : (β →ᵇ ℂ) → β → ℂ)) Φ) :
    haagerupNorm (Set.range (DFunLike.coe : (α →ᵇ ℂ) → α → ℂ))
      (Set.range (DFunLike.coe : (β →ᵇ ℂ) → β → ℂ)) Φ = discreteSchurNorm Φ :=
  haagerupNorm_eq_discreteSchurNorm_of_continuous hsep
    isUniformlyClosedSubspace_range_boundedContinuousFunction
    isUniformlyClosedSubspace_range_boundedContinuousFunction
    (fun _ ⟨f, hf⟩ ↦ hf ▸ f.continuous) (fun _ ⟨g, hg⟩ ↦ hg ▸ g.continuous) hΦ

/-- Continuous `f : α → ℂ` admitting a finite limit along `l` form a uniformly closed subspace. -/
theorem isUniformlyClosedSubspace_continuous_tendsto (l : Filter α) :
    IsUniformlyClosedSubspace { f : α → ℂ | Continuous f ∧ ∃ L : ℂ, Tendsto f l (𝓝 L) } := by
  refine ⟨⟨continuous_const, 0, tendsto_const_nhds⟩,
    fun f ⟨hf, L₁, hL₁⟩ g ⟨hg, L₂, hL₂⟩ ↦ ⟨hf.add hg, L₁ + L₂, hL₁.add hL₂⟩,
    fun c f ⟨hf, L, hL⟩ ↦ ⟨continuous_const.smul hf, c • L, hL.const_smul c⟩, fun f g hf hu ↦ ?_⟩
  refine ⟨hu.continuous ((Eventually.of_forall fun n ↦ (hf n).1).frequently), ?_⟩
  rcases eq_or_neBot l with rfl | hl
  · exact ⟨0, tendsto_bot⟩
  · choose L hL using fun n ↦ (hf n).2
    obtain ⟨L₀, hL₀⟩ := cauchySeq_tendsto_of_complete (Metric.cauchySeq_iff.mpr fun ε hε ↦ by
      obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp
        (Metric.tendstoUniformly_iff.mp hu (ε / 3) (by positivity))
      exact ⟨N, fun m hm n hn ↦ by
        have hle : dist (L m) (L n) ≤ 2 * (ε / 3) := le_of_tendsto ((hL m).dist (hL n))
          (Eventually.of_forall fun x ↦ by
            have hm' := hN m hm x; rw [dist_comm] at hm'
            linarith [dist_triangle (f m x) (g x) (f n x), hN n hn x])
        linarith⟩)
    refine ⟨L₀, Metric.tendsto_nhds.mpr fun ε hε ↦ ?_⟩
    obtain ⟨M₁, hM₁⟩ := Filter.eventually_atTop.mp
      (Metric.tendstoUniformly_iff.mp hu (ε / 3) (by positivity))
    obtain ⟨M₂, hM₂⟩ := Metric.tendsto_atTop.mp hL₀ (ε / 3) (by positivity)
    filter_upwards [Metric.tendsto_nhds.mp (hL (max M₁ M₂)) (ε / 3) (by positivity)] with x hx
    linarith [dist_triangle4 (g x) (f (max M₁ M₂) x) (L (max M₁ M₂)) L₀,
      hM₁ (max M₁ M₂) (le_max_left _ _) x, hM₂ (max M₁ M₂) (le_max_right _ _)]
end SeparatelyContinuous

section Specializations
/-- **Specialization to $C_b(\mathbb{R}) \otimes_{\mathrm{h}} C_b(\mathbb{R})$**. -/
theorem memHaagerupTensor_boundedContinuousFunction_real_iff (Φ : ℝ → ℝ → ℂ) :
    MemHaagerupTensor (Set.range (DFunLike.coe : (ℝ →ᵇ ℂ) → ℝ → ℂ))
      (Set.range (DFunLike.coe : (ℝ →ᵇ ℂ) → ℝ → ℂ)) Φ ↔ IsDiscreteSchurMultiplier Φ ∧
        (∀ y, Continuous fun x ↦ Φ x y) ∧ (∀ x, Continuous fun y ↦ Φ x y) :=
  memHaagerupTensor_range_boundedContinuousFunction_iff (Or.inl inferInstance) Φ

/-- Isometric norm equality on $C_b(\mathbb{R}) \otimes_{\mathrm{h}} C_b(\mathbb{R})$. -/
theorem haagerupNorm_boundedContinuousFunction_real_eq {Φ : ℝ → ℝ → ℂ}
    (hΦ : MemHaagerupTensor (Set.range (DFunLike.coe : (ℝ →ᵇ ℂ) → ℝ → ℂ))
      (Set.range (DFunLike.coe : (ℝ →ᵇ ℂ) → ℝ → ℂ)) Φ) :
    haagerupNorm (Set.range (DFunLike.coe : (ℝ →ᵇ ℂ) → ℝ → ℂ))
      (Set.range (DFunLike.coe : (ℝ →ᵇ ℂ) → ℝ → ℂ)) Φ = discreteSchurNorm Φ :=
  haagerupNorm_range_boundedContinuousFunction_eq (Or.inl inferInstance) hΦ

/-- Identification of $C(\widehat{\mathbb{R}})$ with restrictions of `C(OnePoint ℝ, ℂ)`. -/
theorem continuous_tendsto_cobounded_real_eq_range_onePoint :
    { f : ℝ → ℂ | Continuous f ∧ ∃ L : ℂ, Tendsto f (Bornology.cobounded ℝ) (𝓝 L) } =
      Set.range (fun F : C(OnePoint ℝ, ℂ) ↦ fun x : ℝ ↦ F x) := by
  ext f; rw [Metric.cobounded_eq_cocompact, ← coclosedCompact_eq_cocompact]
  exact ⟨fun ⟨hf, L, hL⟩ ↦ ⟨OnePoint.continuousMapMk ⟨f, hf⟩ L hL, rfl⟩, fun ⟨F, hF⟩ ↦
    hF ▸ ⟨((OnePoint.continuous_iff F).mp F.continuous).2, F OnePoint.infty,
      ((OnePoint.continuous_iff F).mp F.continuous).1⟩⟩

/-- **Specialization to $C(\widehat{\mathbb{R}}) \otimes_{\mathrm{h}} C(\widehat{\mathbb{R}})$**
on `ℝ × ℝ`. -/
theorem memHaagerupTensor_continuous_cobounded_real_iff (Φ : ℝ → ℝ → ℂ) :
    MemHaagerupTensor
      { f : ℝ → ℂ | Continuous f ∧ ∃ L : ℂ, Tendsto f (Bornology.cobounded ℝ) (𝓝 L) }
      { g : ℝ → ℂ | Continuous g ∧ ∃ L : ℂ, Tendsto g (Bornology.cobounded ℝ) (𝓝 L) } Φ ↔
      IsDiscreteSchurMultiplier Φ ∧
        (∀ y, Continuous (fun x ↦ Φ x y) ∧
          ∃ L : ℂ, Tendsto (fun x ↦ Φ x y) (Bornology.cobounded ℝ) (𝓝 L)) ∧
        (∀ x, Continuous (fun y ↦ Φ x y) ∧
          ∃ L : ℂ, Tendsto (fun y ↦ Φ x y) (Bornology.cobounded ℝ) (𝓝 L)) :=
  memHaagerupTensor_iff_isDiscreteSchurMultiplier_of_continuous (Or.inl inferInstance)
    (isUniformlyClosedSubspace_continuous_tendsto _)
    (isUniformlyClosedSubspace_continuous_tendsto _) (fun _ hf ↦ hf.1) (fun _ hg ↦ hg.1) Φ

/-- Isometric norm equality on $C(\widehat{\mathbb{R}}) \otimes_{\mathrm{h}}
C(\widehat{\mathbb{R}})$. -/
theorem haagerupNorm_continuous_cobounded_real_eq {Φ : ℝ → ℝ → ℂ}
    (hΦ : MemHaagerupTensor
      { f : ℝ → ℂ | Continuous f ∧ ∃ L : ℂ, Tendsto f (Bornology.cobounded ℝ) (𝓝 L) }
      { g : ℝ → ℂ | Continuous g ∧ ∃ L : ℂ, Tendsto g (Bornology.cobounded ℝ) (𝓝 L) } Φ) :
    haagerupNorm { f : ℝ → ℂ | Continuous f ∧ ∃ L : ℂ, Tendsto f (Bornology.cobounded ℝ) (𝓝 L) }
      { g : ℝ → ℂ | Continuous g ∧ ∃ L : ℂ, Tendsto g (Bornology.cobounded ℝ) (𝓝 L) } Φ =
      discreteSchurNorm Φ :=
  haagerupNorm_eq_discreteSchurNorm_of_continuous (Or.inl inferInstance)
    (isUniformlyClosedSubspace_continuous_tendsto _)
    (isUniformlyClosedSubspace_continuous_tendsto _) (fun _ hf ↦ hf.1) (fun _ hg ↦ hg.1) hΦ

/-- Norm-closed `S : Submodule ℂ C(K, ℂ)` on compact `K` embeds as a uniformly closed subspace. -/
theorem isUniformlyClosedSubspace_image_closed_continuousMap {K : Type u} [TopologicalSpace K]
    [CompactSpace K] (S : Submodule ℂ C(K, ℂ)) (hS : IsClosed (S : Set C(K, ℂ))) :
    IsUniformlyClosedSubspace (DFunLike.coe '' (S : Set C(K, ℂ))) := by
  refine ⟨⟨0, S.zero_mem, rfl⟩, ?_, ?_, fun f g hf hunif ↦ ?_⟩
  · rintro _ ⟨f, hf, rfl⟩ _ ⟨g, hg, rfl⟩; exact ⟨f + g, S.add_mem hf hg, rfl⟩
  · rintro c _ ⟨f, hf, rfl⟩; exact ⟨c • f, S.smul_mem c hf, rfl⟩
  · choose F hFS hFeq using hf
    let G : C(K, ℂ) := ⟨g, hunif.continuous
      ((Eventually.of_forall fun n ↦ by rw [← hFeq n]; exact (F n).continuous).frequently)⟩
    have hFG : Tendsto F atTop (𝓝 G) := Metric.tendsto_nhds.mpr fun ε hε ↦ by
      filter_upwards [Metric.tendstoUniformly_iff.mp hunif (ε / 2) (half_pos hε)] with n hn
      refine lt_of_le_of_lt ((ContinuousMap.dist_le (half_pos hε).le).mpr fun x ↦ ?_)
        (half_lt_self hε)
      have hnx : dist (g x) (F n x) < ε / 2 := by simpa only [← hFeq n] using hn x
      exact (dist_comm (F n x) (g x)).trans_le hnx.le
    exact ⟨G, hS.mem_of_tendsto hFG (Eventually.of_forall hFS), rfl⟩
section CompactSubmodules
variable {K₁ : Type u} {K₂ : Type v} [TopologicalSpace K₁] [CompactSpace K₁]
  [TopologicalSpace K₂] [CompactSpace K₂]
/-- **Specialization to closed submodules of $C(K_1, \mathbb{C})$ and $C(K_2, \mathbb{C})$**. -/
theorem memHaagerupTensor_closedSubmodule_continuousMap_iff
    (hsep : TopologicalSpace.SeparableSpace K₁ ∨ TopologicalSpace.SeparableSpace K₂)
    (S₁ : Submodule ℂ C(K₁, ℂ)) (hS₁ : IsClosed (S₁ : Set C(K₁, ℂ)))
    (S₂ : Submodule ℂ C(K₂, ℂ)) (hS₂ : IsClosed (S₂ : Set C(K₂, ℂ))) (Φ : K₁ → K₂ → ℂ) :
    MemHaagerupTensor (DFunLike.coe '' (S₁ : Set C(K₁, ℂ)))
      (DFunLike.coe '' (S₂ : Set C(K₂, ℂ))) Φ ↔ IsDiscreteSchurMultiplier Φ ∧
        (∀ y, (fun x ↦ Φ x y) ∈ DFunLike.coe '' (S₁ : Set C(K₁, ℂ))) ∧
        (∀ x, (fun y ↦ Φ x y) ∈ DFunLike.coe '' (S₂ : Set C(K₂, ℂ))) :=
  memHaagerupTensor_iff_isDiscreteSchurMultiplier_of_continuous hsep
    (isUniformlyClosedSubspace_image_closed_continuousMap S₁ hS₁)
    (isUniformlyClosedSubspace_image_closed_continuousMap S₂ hS₂)
    (fun _ ⟨f, _, hf⟩ ↦ hf ▸ f.continuous) (fun _ ⟨g, _, hg⟩ ↦ hg ▸ g.continuous) Φ

/-- Isometric norm equality for closed submodules of $C(K_1, ℂ)$ and $C(K_2, ℂ)$. -/
theorem haagerupNorm_closedSubmodule_continuousMap_eq
    (hsep : TopologicalSpace.SeparableSpace K₁ ∨ TopologicalSpace.SeparableSpace K₂)
    (S₁ : Submodule ℂ C(K₁, ℂ)) (hS₁ : IsClosed (S₁ : Set C(K₁, ℂ)))
    (S₂ : Submodule ℂ C(K₂, ℂ)) (hS₂ : IsClosed (S₂ : Set C(K₂, ℂ))) {Φ : K₁ → K₂ → ℂ}
    (hΦ : MemHaagerupTensor (DFunLike.coe '' (S₁ : Set C(K₁, ℂ)))
      (DFunLike.coe '' (S₂ : Set C(K₂, ℂ))) Φ) :
    haagerupNorm (DFunLike.coe '' (S₁ : Set C(K₁, ℂ)))
      (DFunLike.coe '' (S₂ : Set C(K₂, ℂ))) Φ = discreteSchurNorm Φ :=
  haagerupNorm_eq_discreteSchurNorm_of_continuous hsep
    (isUniformlyClosedSubspace_image_closed_continuousMap S₁ hS₁)
    (isUniformlyClosedSubspace_image_closed_continuousMap S₂ hS₂)
    (fun _ ⟨f, _, hf⟩ ↦ hf ▸ f.continuous) (fun _ ⟨g, _, hg⟩ ↦ hg ▸ g.continuous) hΦ

/-- **Specialization to $C(K_1, \mathbb{C}) \otimes_{\mathrm{h}} C(K_2, \mathbb{C})$**. -/
theorem memHaagerupTensor_range_continuousMap_iff
    (hsep : TopologicalSpace.SeparableSpace K₁ ∨ TopologicalSpace.SeparableSpace K₂)
    (Φ : K₁ → K₂ → ℂ) : MemHaagerupTensor (Set.range (DFunLike.coe : C(K₁, ℂ) → K₁ → ℂ))
      (Set.range (DFunLike.coe : C(K₂, ℂ) → K₂ → ℂ)) Φ ↔ IsDiscreteSchurMultiplier Φ ∧
        (∀ y, Continuous fun x ↦ Φ x y) ∧ (∀ x, Continuous fun y ↦ Φ x y) := by
  have h := memHaagerupTensor_closedSubmodule_continuousMap_iff
    hsep ⊤ isClosed_univ ⊤ isClosed_univ Φ
  rw [Submodule.top_coe, Set.image_univ, Submodule.top_coe, Set.image_univ] at h
  exact h.trans <| and_congr_right fun _ ↦ and_congr
    (forall_congr' fun _ ↦ ⟨fun ⟨F, hF⟩ ↦ hF ▸ F.continuous, fun hc ↦ ⟨⟨_, hc⟩, rfl⟩⟩)
    (forall_congr' fun _ ↦ ⟨fun ⟨G, hG⟩ ↦ hG ▸ G.continuous, fun hc ↦ ⟨⟨_, hc⟩, rfl⟩⟩)

/-- Isometric norm equality on $C(K_1, \mathbb{C}) \otimes_{\mathrm{h}} C(K_2, \mathbb{C})$. -/
theorem haagerupNorm_range_continuousMap_eq
    (hsep : TopologicalSpace.SeparableSpace K₁ ∨ TopologicalSpace.SeparableSpace K₂)
    {Φ : K₁ → K₂ → ℂ} (hΦ : MemHaagerupTensor (Set.range (DFunLike.coe : C(K₁, ℂ) → K₁ → ℂ))
      (Set.range (DFunLike.coe : C(K₂, ℂ) → K₂ → ℂ)) Φ) :
    haagerupNorm (Set.range (DFunLike.coe : C(K₁, ℂ) → K₁ → ℂ))
      (Set.range (DFunLike.coe : C(K₂, ℂ) → K₂ → ℂ)) Φ = discreteSchurNorm Φ := by
  have h := haagerupNorm_closedSubmodule_continuousMap_eq (Φ := Φ)
    hsep ⊤ isClosed_univ ⊤ isClosed_univ
  rw [Submodule.top_coe, Set.image_univ, Submodule.top_coe, Set.image_univ] at h
  exact h hΦ
end CompactSubmodules
/-- **Specialization to closed submodules of $C(\mathbb{T}, \mathbb{C})$ (`Circle`)**. -/
theorem memHaagerupTensor_closedSubmodule_circle_iff
    (S₁ : Submodule ℂ C(Circle, ℂ)) (hS₁ : IsClosed (S₁ : Set C(Circle, ℂ)))
    (S₂ : Submodule ℂ C(Circle, ℂ)) (hS₂ : IsClosed (S₂ : Set C(Circle, ℂ)))
    (Φ : Circle → Circle → ℂ) : MemHaagerupTensor (DFunLike.coe '' (S₁ : Set C(Circle, ℂ)))
      (DFunLike.coe '' (S₂ : Set C(Circle, ℂ))) Φ ↔ IsDiscreteSchurMultiplier Φ ∧
        (∀ y, (fun x ↦ Φ x y) ∈ DFunLike.coe '' (S₁ : Set C(Circle, ℂ))) ∧
        (∀ x, (fun y ↦ Φ x y) ∈ DFunLike.coe '' (S₂ : Set C(Circle, ℂ))) :=
  memHaagerupTensor_closedSubmodule_continuousMap_iff (Or.inl inferInstance) S₁ hS₁ S₂ hS₂ Φ

/-- Isometric norm equality for closed submodules of $C(\mathbb{T}, \mathbb{C})$ (`Circle`). -/
theorem haagerupNorm_closedSubmodule_circle_eq
    (S₁ : Submodule ℂ C(Circle, ℂ)) (hS₁ : IsClosed (S₁ : Set C(Circle, ℂ)))
    (S₂ : Submodule ℂ C(Circle, ℂ)) (hS₂ : IsClosed (S₂ : Set C(Circle, ℂ)))
    {Φ : Circle → Circle → ℂ} (hΦ : MemHaagerupTensor (DFunLike.coe '' (S₁ : Set C(Circle, ℂ)))
      (DFunLike.coe '' (S₂ : Set C(Circle, ℂ))) Φ) :
    haagerupNorm (DFunLike.coe '' (S₁ : Set C(Circle, ℂ)))
      (DFunLike.coe '' (S₂ : Set C(Circle, ℂ))) Φ = discreteSchurNorm Φ :=
  haagerupNorm_closedSubmodule_continuousMap_eq (Or.inl inferInstance) S₁ hS₁ S₂ hS₂ hΦ

/-- The space $\ell^\infty(\alpha, \mathbb{C})$ of bounded functions `f : α → ℂ`. -/
def boundedFunctions (α : Type u) : Set (α → ℂ) := { f : α → ℂ | ∃ C : ℝ, ∀ x : α, ‖f x‖ ≤ C }

/-- Definitional expansion of `HaagerupTensor.boundedFunctions`. -/
theorem boundedFunctions_def (α : Type u) :
    boundedFunctions α = { f : α → ℂ | ∃ C : ℝ, ∀ x : α, ‖f x‖ ≤ C } := by rfl

/-- `boundedFunctions α` is a uniformly closed vector subspace of `α → ℂ`. -/
theorem isUniformlyClosedSubspace_boundedFunctions (α : Type u) :
    IsUniformlyClosedSubspace (boundedFunctions α) := by
  refine ⟨⟨0, fun _ ↦ by simp⟩,
    fun f ⟨C₁, hC₁⟩ g ⟨C₂, hC₂⟩ ↦
      ⟨C₁ + C₂, fun x ↦ (norm_add_le _ _).trans (add_le_add (hC₁ x) (hC₂ x))⟩,
    fun c f ⟨C, hC⟩ ↦ ⟨‖c‖ * max C 0, fun x ↦ by
      rw [Pi.smul_apply, norm_smul]
      exact mul_le_mul_of_nonneg_left ((hC x).trans (le_max_left C 0)) (norm_nonneg c)⟩,
    fun f g hf hunif ↦ ?_⟩
  obtain ⟨N, hN⟩ := (Metric.tendstoUniformly_iff.mp hunif 1 one_pos).exists
  obtain ⟨C, hC⟩ := hf N; refine ⟨C + 1, fun x ↦ ?_⟩
  have hd : ‖g x - f N x‖ < 1 := by simpa only [dist_eq_norm] using hN x
  linarith [norm_sub_norm_le (g x) (f N x), hC x]

private lemma separable_bot_of_countable {α : Type u} {β : Type v}
    (hcount : Countable α ∨ Countable β) :
    @TopologicalSpace.SeparableSpace α ⊥ ∨ @TopologicalSpace.SeparableSpace β ⊥ :=
  hcount.imp (fun hc ↦ @TopologicalSpace.SeparableSpace.mk α ⊥
      ⟨Set.univ, @Set.countable_univ α hc, @dense_univ α ⊥⟩)
    (fun hc ↦ @TopologicalSpace.SeparableSpace.mk β ⊥
      ⟨Set.univ, @Set.countable_univ β hc, @dense_univ β ⊥⟩)

/-- **Specialization to countable discrete spaces $\ell^\infty(\alpha) \otimes_{\mathrm{h}}
\ell^\infty(\beta)$**. -/
theorem memHaagerupTensor_boundedFunctions_iff {α : Type u} {β : Type v}
    (hcount : Countable α ∨ Countable β) (Φ : α → β → ℂ) :
    MemHaagerupTensor (boundedFunctions α) (boundedFunctions β) Φ ↔ IsDiscreteSchurMultiplier Φ :=
  ⟨isDiscreteSchurMultiplier_of_memHaagerupTensor, fun hΦ ↦
    @memHaagerupTensor_of_isDiscreteSchurMultiplier_of_separatelyContinuous α β ⊥ ⊥
      (separable_bot_of_countable hcount) _ _ (isUniformlyClosedSubspace_boundedFunctions α)
      (isUniformlyClosedSubspace_boundedFunctions β) Φ hΦ
      (fun _ ↦ @continuous_bot α ℂ _ _) (fun _ ↦ @continuous_bot β ℂ _ _)
      (fun y ↦ ⟨discreteSchurNorm Φ, fun x ↦ norm_entry_le_discreteSchurNorm hΦ x y⟩)
      (fun x ↦ ⟨discreteSchurNorm Φ, fun y ↦ norm_entry_le_discreteSchurNorm hΦ x y⟩)⟩

/-- Unconditional norm equality `haagerupNorm = discreteSchurNorm` on countable `α` or `β`. -/
theorem haagerupNorm_boundedFunctions_eq {α : Type u} {β : Type v}
    (hcount : Countable α ∨ Countable β) (Φ : α → β → ℂ) :
    haagerupNorm (boundedFunctions α) (boundedFunctions β) Φ = discreteSchurNorm Φ := by
  by_cases hΦ : IsDiscreteSchurMultiplier Φ
  · exact @haagerupNorm_eq_discreteSchurNorm_of_separatelyContinuous α β ⊥ ⊥
      (separable_bot_of_countable hcount) _ _ (isUniformlyClosedSubspace_boundedFunctions α)
      (isUniformlyClosedSubspace_boundedFunctions β) Φ hΦ
      (fun _ ↦ @continuous_bot α ℂ _ _) (fun _ ↦ @continuous_bot β ℂ _ _)
      (fun y ↦ ⟨discreteSchurNorm Φ, fun x ↦ norm_entry_le_discreteSchurNorm hΦ x y⟩)
      (fun x ↦ ⟨discreteSchurNorm Φ, fun y ↦ norm_entry_le_discreteSchurNorm hΦ x y⟩)
  · rw [haagerupNorm_of_not_memHaagerupTensor
      (mt isDiscreteSchurMultiplier_of_memHaagerupTensor hΦ), discreteSchurNorm_def,
      Real.sSup_of_not_bddAbove (mt (isDiscreteSchurMultiplier_iff_bddAbove Φ).mpr hΦ)]
end Specializations
/-! ### 5. Positive and Negative Separation Witnesses -/
section Witnesses
/-- **Positive witness**: constant-one kernel in $C(\widehat{\mathbb{R}}) \otimes_{\mathrm{h}}
C(\widehat{\mathbb{R}})$. -/
theorem memHaagerupTensor_and_norm_const_one_cobounded_real :
    MemHaagerupTensor
      { f : ℝ → ℂ | Continuous f ∧ ∃ L : ℂ, Tendsto f (Bornology.cobounded ℝ) (𝓝 L) }
      { g : ℝ → ℂ | Continuous g ∧ ∃ L : ℂ, Tendsto g (Bornology.cobounded ℝ) (𝓝 L) }
      (fun _ _ ↦ (1 : ℂ)) ∧ haagerupNorm
      { f : ℝ → ℂ | Continuous f ∧ ∃ L : ℂ, Tendsto f (Bornology.cobounded ℝ) (𝓝 L) }
      { g : ℝ → ℂ | Continuous g ∧ ∃ L : ℂ, Tendsto g (Bornology.cobounded ℝ) (𝓝 L) }
      (fun _ _ ↦ (1 : ℂ)) = 1 := by
  have hmem := (memHaagerupTensor_continuous_cobounded_real_iff (fun _ _ ↦ (1 : ℂ))).mpr
    ⟨isDiscreteSchurMultiplier_const_one, fun _ ↦ ⟨continuous_const, 1, tendsto_const_nhds⟩,
      fun _ ↦ ⟨continuous_const, 1, tendsto_const_nhds⟩⟩
  exact ⟨hmem, (haagerupNorm_continuous_cobounded_real_eq hmem).trans discreteSchurNorm_const_one⟩

/-- **Infinite-rank diagonal witness on `ℕ`** in `boundedFunctions ℕ ⊗_h boundedFunctions ℕ`. -/
theorem memHaagerupTensor_kroneckerDelta_nat :
    MemHaagerupTensor (boundedFunctions ℕ) (boundedFunctions ℕ)
      (fun i j : ℕ ↦ if i = j then (1 : ℂ) else 0) ∧ haagerupNorm (boundedFunctions ℕ)
      (boundedFunctions ℕ) (fun i j : ℕ ↦ if i = j then (1 : ℂ) else 0) = 1 :=
  ⟨(memHaagerupTensor_boundedFunctions_iff (Or.inl inferInstance) _).mpr
      isDiscreteSchurMultiplier_kroneckerDelta,
    (haagerupNorm_boundedFunctions_eq (Or.inl inferInstance) _).trans
      discreteSchurNorm_kroneckerDelta⟩

/-- **Infinite-rank sharpness**: Kronecker delta on `ℕ × ℕ` admits no finite-sum decomposition. -/
theorem not_exists_finset_sum_kroneckerDelta_nat :
    ¬ ∃ (s : Finset ℕ) (φ ψ : ℕ → ℕ → ℂ),
        ∀ i j : ℕ, (if i = j then (1 : ℂ) else 0) = ∑ k ∈ s, φ k i * ψ k j := by
  rintro ⟨s, φ, ψ, h_eq⟩
  refine not_exists_finiteDimensional_inner_eq_kroneckerDelta (ι := ℕ) (E := EuclideanSpace ℂ s)
    ⟨fun i ↦ WithLp.toLp 2 (fun k : s ↦ star (φ k.val i)),
      fun j ↦ WithLp.toLp 2 (fun k : s ↦ ψ k.val j), fun i j ↦ ?_⟩
  rw [h_eq i j, PiLp.inner_apply, ← Finset.sum_coe_sort s fun k ↦ φ k i * ψ k j]
  exact Finset.sum_congr rfl fun k _ ↦ by simp [mul_comm]

/-- **Negative witness on `ℕ`**: `livshitsBlockKernel` has bounded slices yet `∉ X ⊗_h Y`. -/
theorem not_memHaagerupTensor_livshitsBlockKernel (X Y : Set (ℕ → ℂ)) :
    (∀ j, (fun i ↦ livshitsBlockKernel i j) ∈ boundedFunctions ℕ) ∧
      (∀ i, (fun j ↦ livshitsBlockKernel i j) ∈ boundedFunctions ℕ) ∧
      ¬ MemHaagerupTensor X Y livshitsBlockKernel :=
  ⟨fun j ↦ ⟨1, fun i ↦ norm_livshitsBlockKernel_le_one i j⟩,
    fun i ↦ ⟨1, fun j ↦ norm_livshitsBlockKernel_le_one i j⟩,
    fun h ↦ not_isDiscreteSchurMultiplier_livshitsBlockKernel
      (isDiscreteSchurMultiplier_of_memHaagerupTensor h)⟩

/-- **Sharpness of separate continuity**: Kronecker delta on `ℝ × ℝ` is outside
$C_b(\mathbb{R}) \otimes_{\mathrm{h}} C_b(\mathbb{R})$. -/
theorem isDiscreteSchurMultiplier_and_not_memHaagerupTensor_kroneckerDelta_real :
    let Φ : ℝ → ℝ → ℂ := by classical exact fun x y ↦ if x = y then 1 else 0
    IsDiscreteSchurMultiplier Φ ∧ discreteSchurNorm Φ = 1 ∧
      ¬ MemHaagerupTensor (Set.range (DFunLike.coe : (ℝ →ᵇ ℂ) → ℝ → ℂ))
          (Set.range (DFunLike.coe : (ℝ →ᵇ ℂ) → ℝ → ℂ)) Φ := by
  classical
  set Φ : ℝ → ℝ → ℂ := fun x y ↦ if x = y then 1 else 0
  refine ⟨isDiscreteSchurMultiplier_kroneckerDelta, discreteSchurNorm_kroneckerDelta, fun hm ↦ ?_⟩
  have hcont : Continuous (fun x : ℝ ↦ Φ x 0) :=
    ((memHaagerupTensor_boundedContinuousFunction_real_iff Φ).mp hm).2.1 0
  have htend : Tendsto (fun n : ℕ ↦ Φ (1 / ((n : ℝ) + 1)) 0) atTop (𝓝 (Φ 0 0)) :=
    (hcont.tendsto 0).comp tendsto_one_div_add_atTop_nhds_zero_nat
  have hzero : (fun n : ℕ ↦ Φ (1 / ((n : ℝ) + 1)) 0) = fun _ ↦ 0 := funext fun n ↦
    ite_eq_right_of_eq_false _ _ (eq_false (one_div_ne_zero (by positivity)))
  exact zero_ne_one (tendsto_nhds_unique (hzero ▸ tendsto_const_nhds) (by simpa [Φ] using htend))
end Witnesses
end HaagerupTensor
