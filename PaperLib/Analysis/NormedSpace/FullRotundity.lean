module

public import PaperLib.Analysis.NormedSpace.NearlyUniformConvexity
public import Mathlib.Analysis.Convex.Extreme

import Mathlib.Analysis.InnerProductSpace.Convex
import TauCeti.Analysis.Normed.Lp.Reflexive
import TauCeti.Analysis.Normed.Module.Dual.Goldstine

/-!
# Full `k`-Rotundity and Reflexivity

This module develops extreme-point characterizations of strict convexity (`StrictConvexSpace ℝ E`),
Fan–Glicksberg full `k`-rotundity (`NormedSpace.IsFullyKRotund`), its sequential convergence
criterion, the implication hierarchy `UniformConvexSpace → IsFullyKRotund → StrictConvexSpace`,
monotonicity `kR → (k + 1)R`, the Fan–Glicksberg reflexivity theorem, the sharp bridge
`(k-NUC) ∧ StrictConvexSpace ℝ ↔ (kR)`, submodule and isometric invariance, and separating
witnesses on `ℝ`, `ℝ × ℝ`, and `ℓ¹`.

## Main declarations

* `NormedSpace.mem_extremePoints_closedBall_iff_forall_midpoint_eq`,
  `NormedSpace.strictConvexSpace_iff_sphere_subset_extremePoints`,
  `NormedSpace.strictConvexSpace_iff_forall_norm_add_eq_two`: extreme-point and norm-sum-two
  characterizations of strict convexity.
* `NormedSpace.IsFullyKRotund`, `NormedSpace.isFullyKRotund_iff`,
  `NormedSpace.isFullyKRotund_iff_tendsto`: full `k`-rotundity and its Banach convergence criterion.
* `UniformConvexSpace.toIsFullyKRotund`, `NormedSpace.IsFullyKRotund.succ`,
  `NormedSpace.IsFullyKRotund.toStrictConvexSpace`: convexity hierarchy and index monotonicity.
* `NormedSpace.IsFullyKRotund.surjective_inclusionInDoubleDual`: Fan–Glicksberg reflexivity of
  fully `k`-rotund Banach spaces.
* `NormedSpace.IsKNearlyUniformlyConvex.totallyBounded_range_of_tendsto_norm_sum`,
  `NormedSpace.IsKNearlyUniformlyConvex.isFullyKRotund_of_strictConvexSpace`,
  `NormedSpace.IsKNearlyUniformlyConvex.isFullyKRotund_iff_strictConvexSpace`: sharp equivalence
  `(k-NUC) ∧ StrictConvexSpace ℝ ↔ (kR)` for `k ≥ 2`.
* `Submodule.isFullyKRotund`, `LinearIsometryEquiv.isFullyKRotund_iff`: subspace inheritance and
  linear isometric invariance.
* `NormedSpace.isFullyKRotund_real`, `NormedSpace.not_isFullyKRotund_prod_real`,
  `lp.not_isFullyKRotund_one`: positive and separating negative witnesses.
-/

public section

open Bornology Filter Function Metric Set
open scoped Topology

namespace NormedSpace

section ExtremePoints

variable {E : Type*}

/-- Characterization of extreme points of the closed unit ball via midpoints: a unit vector `x`
is an extreme point of `closedBall 0 1` if and only if it is not the midpoint of two distinct
vectors in `closedBall 0 1`. -/
theorem mem_extremePoints_closedBall_iff_forall_midpoint_eq
    [SeminormedAddCommGroup E] [NormedSpace ℝ E] {x : E} (hx : ‖x‖ = 1) :
    x ∈ extremePoints ℝ (closedBall (0 : E) 1) ↔
      ∀ ⦃y z : E⦄, ‖y‖ ≤ 1 → ‖z‖ ≤ 1 → (2 : ℝ) • x = y + z → y = z := by
  constructor
  · intro hxt y z hy hz hmid
    have hx_seg : x ∈ openSegment ℝ y z := by
      refine ⟨1 / 2, 1 / 2, by positivity, by positivity, by norm_num, ?_⟩
      rw [← smul_add, ← hmid, smul_smul]
      norm_num
    have hmem := (mem_extremePoints.1 hxt).2 y (mem_closedBall_zero_iff.2 hy)
      z (mem_closedBall_zero_iff.2 hz) hx_seg
    exact hmem.1.trans hmem.2.symm
  · intro hmid
    refine mem_extremePoints_iff_left.2 ⟨mem_closedBall_zero_iff.2 hx.le, fun y hy z hz hseg ↦ ?_⟩
    rw [mem_closedBall_zero_iff] at hy hz
    obtain ⟨a, b, ha, hb, hab, hx_eq⟩ := hseg
    let t : ℝ := min a b
    have ht_pos : 0 < t := lt_min ha hb
    have ht_le_a : t ≤ a := min_le_left a b
    have ht_le_b : t ≤ b := min_le_right a b
    let y' : E := (a + t) • y + (b - t) • z
    let z' : E := (a - t) • y + (b + t) • z
    have hy'_norm : ‖y'‖ ≤ 1 := by
      calc
        ‖y'‖ ≤ ‖(a + t) • y‖ + ‖(b - t) • z‖ := norm_add_le _ _
        _ = (a + t) * ‖y‖ + (b - t) * ‖z‖ := by
          rw [norm_smul_of_nonneg (by linarith), norm_smul_of_nonneg (by linarith)]
        _ ≤ (a + t) * 1 + (b - t) * 1 := by gcongr
        _ = 1 := by linarith
    have hz'_norm : ‖z'‖ ≤ 1 := by
      calc
        ‖z'‖ ≤ ‖(a - t) • y‖ + ‖(b + t) • z‖ := norm_add_le _ _
        _ = (a - t) * ‖y‖ + (b + t) * ‖z‖ := by
          rw [norm_smul_of_nonneg (by linarith), norm_smul_of_nonneg (by linarith)]
        _ ≤ (a - t) * 1 + (b + t) * 1 := by gcongr
        _ = 1 := by linarith
    have hsum : (2 : ℝ) • x = y' + z' := by
      rw [← hx_eq]
      simp only [y', z']
      module
    have heq : y' = z' := hmid hy'_norm hz'_norm hsum
    have hdiff : (2 * t) • (y - z) = 0 := by
      have hd : y' - z' = (2 * t) • (y - z) := by
        simp only [y', z']
        module
      rw [← hd, heq, sub_self]
    have hyz : y = z := sub_eq_zero.1 ((smul_eq_zero.1 hdiff).resolve_left (by positivity))
    rw [← hx_eq, ← hyz, ← add_smul, hab, one_smul]

/-- **Extreme-point characterization of strict convexity**: a real normed space is strictly convex
if and only if every vector on the unit sphere is an extreme point of the closed unit ball. -/
theorem strictConvexSpace_iff_sphere_subset_extremePoints
    [NormedAddCommGroup E] [NormedSpace ℝ E] :
    StrictConvexSpace ℝ E ↔ sphere (0 : E) 1 ⊆ extremePoints ℝ (closedBall (0 : E) 1) := by
  constructor
  · intro _ x hx
    rw [mem_sphere_zero_iff_norm] at hx
    refine (mem_extremePoints_closedBall_iff_forall_midpoint_eq hx).2 fun y z hy hz hmid ↦ ?_
    by_contra hne
    have hlt := norm_combo_lt_of_ne hy hz hne one_half_pos one_half_pos (add_halves 1)
    have heq : (1 / 2 : ℝ) • y + (1 / 2 : ℝ) • z = x := by
      rw [← smul_add, ← hmid, smul_smul]
      norm_num
    rw [heq, hx] at hlt
    exact lt_irrefl (1 : ℝ) hlt
  · intro hsub
    refine StrictConvexSpace.of_norm_add_ne_two fun x y hx hy hne hsum ↦ ?_
    let m : E := (1 / 2 : ℝ) • (x + y)
    have hm : ‖m‖ = 1 := by
      rw [norm_smul_of_nonneg (by positivity), hsum]
      norm_num
    have hm_ext : m ∈ extremePoints ℝ (closedBall (0 : E) 1) :=
      hsub (mem_sphere_zero_iff_norm.2 hm)
    have hmid : (2 : ℝ) • m = x + y := by
      rw [smul_smul]
      norm_num
    exact hne ((mem_extremePoints_closedBall_iff_forall_midpoint_eq hm).1 hm_ext hx.le hy.le hmid)

/-- **Unit-ball sum-two characterization of strict convexity**: a real normed space is strictly
convex if and only if any two vectors in the closed unit ball whose sum has norm `2` are equal. -/
theorem strictConvexSpace_iff_forall_norm_add_eq_two
    [NormedAddCommGroup E] [NormedSpace ℝ E] :
    StrictConvexSpace ℝ E ↔
      ∀ ⦃x y : E⦄, ‖x‖ ≤ 1 → ‖y‖ ≤ 1 → ‖x + y‖ = 2 → x = y := by
  constructor
  · intro _ x y hx hy hsum
    have h2 : 2 ≤ ‖x‖ + ‖y‖ := hsum.symm.trans_le (norm_add_le x y)
    have hx1 : ‖x‖ = 1 := le_antisymm hx (by linarith)
    have hy1 : ‖y‖ = 1 := le_antisymm hy (by linarith)
    exact eq_of_norm_eq_of_norm_add_eq (hx1.trans hy1.symm) (by rw [hsum, hx1, hy1]; norm_num)
  · intro h
    exact StrictConvexSpace.of_norm_add_ne_two fun _ _ hx hy hne hsum ↦
      hne (h hx.le hy.le hsum)

end ExtremePoints

/-- A seminormed group `E` is **fully `k`-rotund** `(kR)` if every sequence `x : ℕ → E` in the
closed unit ball satisfying `‖∑ i : Fin k, x (idx i)‖ → k` along `Fin k → ℕ` is a Cauchy
sequence. -/
class IsFullyKRotund (E : Type*) [SeminormedAddCommGroup E] (k : ℕ) : Prop where
  /-- Every unit-ball sequence whose `k`-fold sums have norms tending to `k` is Cauchy. -/
  cauchySeq_of_tendsto_norm_sum :
    ∀ ⦃x : ℕ → E⦄, (∀ n, ‖x n‖ ≤ 1) →
      Tendsto (fun idx : Fin k → ℕ ↦ ‖∑ i, x (idx i)‖) atTop (𝓝 (k : ℝ)) → CauchySeq x

section FullKRotundity

variable {E : Type*}

/-- Defining characterization of `NormedSpace.IsFullyKRotund`. -/
@[grind =]
theorem isFullyKRotund_iff [SeminormedAddCommGroup E] {k : ℕ} :
    IsFullyKRotund E k ↔
      ∀ ⦃x : ℕ → E⦄, (∀ n, ‖x n‖ ≤ 1) →
        Tendsto (fun idx : Fin k → ℕ ↦ ‖∑ i, x (idx i)‖) atTop (𝓝 (k : ℝ)) → CauchySeq x :=
  ⟨fun h ↦ h.cauchySeq_of_tendsto_norm_sum, fun h ↦ ⟨h⟩⟩

/-- In a Banach space, full `k`-rotundity is equivalent to norm convergence of every unit-ball
sequence whose `k`-fold sums have norms tending to `k`. -/
theorem isFullyKRotund_iff_tendsto [NormedAddCommGroup E] [CompleteSpace E] {k : ℕ} :
    IsFullyKRotund E k ↔
      ∀ ⦃x : ℕ → E⦄, (∀ n, ‖x n‖ ≤ 1) →
        Tendsto (fun idx : Fin k → ℕ ↦ ‖∑ i, x (idx i)‖) atTop (𝓝 (k : ℝ)) →
        ∃ l : E, Tendsto x atTop (𝓝 l) :=
  ⟨fun _ _ hx hsum ↦
      cauchySeq_tendsto_of_complete (IsFullyKRotund.cauchySeq_of_tendsto_norm_sum hx hsum),
    fun h ↦ ⟨fun _ hx hsum ↦ let ⟨_, hl⟩ := h hx hsum; hl.cauchySeq⟩⟩

/-- For `1 ≤ k`, full `k`-rotundity implies full `(k + 1)`-rotundity. -/
theorem IsFullyKRotund.succ [SeminormedAddCommGroup E] {k : ℕ} (hk : 1 ≤ k)
    [IsFullyKRotund E k] : IsFullyKRotund E (k + 1) := by
  refine ⟨fun x hx hsum ↦ IsFullyKRotund.cauchySeq_of_tendsto_norm_sum (k := k) hx ?_⟩
  let i₀ : Fin k := ⟨0, hk⟩
  let f : (Fin k → ℕ) → (Fin (k + 1) → ℕ) := fun idx ↦ Fin.snoc idx (idx i₀)
  have hf_top : Tendsto f atTop atTop := by
    rw [tendsto_atTop_atTop]
    intro N
    refine ⟨fun i ↦ max (N (Fin.castSucc i)) (N (Fin.last k)), fun idx hidx ↦ ?_⟩
    refine Fin.lastCases ?_ (fun i ↦ ?_)
    · simpa [f] using (le_max_right (N (Fin.castSucc i₀)) (N (Fin.last k))).trans (hidx i₀)
    · simpa [f] using (le_max_left (N (Fin.castSucc i)) (N (Fin.last k))).trans (hidx i)
  have hcomp : Tendsto (fun idx : Fin k → ℕ ↦ ‖∑ i : Fin (k + 1), x (f idx i)‖ - 1)
      atTop (𝓝 (k : ℝ)) := by
    have h1 : Tendsto (fun idx : Fin k → ℕ ↦ ‖∑ i : Fin (k + 1), x (f idx i)‖) atTop
        (𝓝 ((k + 1 : ℕ) : ℝ)) := hsum.comp hf_top
    simpa [Nat.cast_add, Nat.cast_one] using h1.sub_const (1 : ℝ)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hcomp tendsto_const_nhds (fun idx ↦ ?_)
    (fun idx ↦ ?_)
  · have hsum_snoc : ∑ i : Fin (k + 1), x (f idx i) = (∑ i : Fin k, x (idx i)) + x (idx i₀) := by
      rw [Fin.sum_univ_castSucc]
      simp [f]
    rw [hsum_snoc]
    have htri := norm_add_le (∑ i : Fin k, x (idx i)) (x (idx i₀))
    linarith [hx (idx i₀)]
  · calc
      ‖∑ i : Fin k, x (idx i)‖ ≤ ∑ i : Fin k, ‖x (idx i)‖ := norm_sum_le _ _
      _ ≤ ∑ _i : Fin k, (1 : ℝ) := Finset.sum_le_sum fun i _ ↦ hx (idx i)
      _ = (k : ℝ) := by simp

/-- Every fully `k`-rotund real normed space with `2 ≤ k` is strictly convex. -/
theorem IsFullyKRotund.toStrictConvexSpace [NormedAddCommGroup E] [NormedSpace ℝ E] {k : ℕ}
    (hk : 2 ≤ k) [IsFullyKRotund E k] : StrictConvexSpace ℝ E := by
  refine strictConvexSpace_iff_forall_norm_add_eq_two.2 fun x y hx hy hsum ↦ ?_
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.2 (by omega)
  have hk_ne : (k : ℝ) ≠ 0 := hk_pos.ne'
  let u : ℕ → E := fun n ↦ if Even n then x else y
  have hu_norm (n : ℕ) : ‖u n‖ ≤ 1 := by
    dsimp only [u]; split_ifs <;> assumption
  have hu_pair (n : ℕ) : u n + u (n + 1) = x + y := by
    dsimp only [u]
    by_cases hn : Even n
    · have hn1 : ¬ Even (n + 1) := by simpa [Nat.even_add_one] using hn
      simp [hn, hn1]
    · have hn1 : Even (n + 1) := by simpa [Nat.even_add_one] using hn
      simp [hn, hn1, add_comm]
  have hsum_k (idx : Fin k → ℕ) : ‖∑ i : Fin k, u (idx i)‖ = (k : ℝ) := by
    let S₁ : E := (k : ℝ)⁻¹ • ∑ i : Fin k, u (idx i)
    let S₂ : E := (k : ℝ)⁻¹ • ∑ i : Fin k, u (idx i + 1)
    have hS₁_le : ‖S₁‖ ≤ 1 := by
      rw [norm_smul_of_nonneg (inv_nonneg.2 hk_pos.le)]
      calc
        (k : ℝ)⁻¹ * ‖∑ i : Fin k, u (idx i)‖ ≤ (k : ℝ)⁻¹ * ∑ i : Fin k, ‖u (idx i)‖ := by
          gcongr; exact norm_sum_le _ _
        _ ≤ (k : ℝ)⁻¹ * ∑ _i : Fin k, (1 : ℝ) := by
          gcongr with i; exact hu_norm (idx i)
        _ = 1 := by simp [hk_ne]
    have hS₂_le : ‖S₂‖ ≤ 1 := by
      rw [norm_smul_of_nonneg (inv_nonneg.2 hk_pos.le)]
      calc
        (k : ℝ)⁻¹ * ‖∑ i : Fin k, u (idx i + 1)‖ ≤ (k : ℝ)⁻¹ * ∑ i : Fin k, ‖u (idx i + 1)‖ := by
          gcongr; exact norm_sum_le _ _
        _ ≤ (k : ℝ)⁻¹ * ∑ _i : Fin k, (1 : ℝ) := by
          gcongr with i; exact hu_norm (idx i + 1)
        _ = 1 := by simp [hk_ne]
    have hS_add : S₁ + S₂ = x + y := by
      dsimp only [S₁, S₂]
      rw [← smul_add, ← Finset.sum_add_distrib]
      simp_rw [hu_pair, Finset.sum_const, Finset.card_fin, ← Nat.cast_smul_eq_nsmul ℝ k,
        smul_smul, inv_mul_cancel₀ hk_ne, one_smul]
    have h2_le : 2 ≤ ‖S₁‖ + ‖S₂‖ := by
      calc
        2 = ‖x + y‖ := hsum.symm
        _ = ‖S₁ + S₂‖ := by rw [hS_add]
        _ ≤ ‖S₁‖ + ‖S₂‖ := norm_add_le S₁ S₂
    have hS₁_eq : ‖S₁‖ = 1 := le_antisymm hS₁_le (by linarith)
    rw [norm_smul_of_nonneg (inv_nonneg.2 hk_pos.le), inv_mul_eq_one₀ hk_ne] at hS₁_eq
    exact hS₁_eq.symm
  have hcauchy : CauchySeq u :=
    IsFullyKRotund.cauchySeq_of_tendsto_norm_sum (k := k) hu_norm
      (by simpa only [hsum_k] using (tendsto_const_nhds : Tendsto (fun _ : Fin k → ℕ ↦ (k : ℝ))
        atTop (𝓝 (k : ℝ))))
  have hzero : Tendsto (fun n ↦ ‖u (2 * n) - u (2 * n + 1)‖) atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.1 hcauchy ε hε
    refine ⟨N, fun n hn ↦ ?_⟩
    have hmn := hN (2 * n) (by omega) (2 * n + 1) (by omega)
    simpa [dist_eq_norm] using hmn
  have hconst (n : ℕ) : ‖u (2 * n) - u (2 * n + 1)‖ = ‖x - y‖ := by
    have hev : Even (2 * n) := even_two_mul n
    have hodd : ¬ Even (2 * n + 1) := by simp
    simp [u, hev, hodd]
  have hxy0 : ‖x - y‖ = 0 :=
    tendsto_nhds_unique (tendsto_const_nhds (x := ‖x - y‖)) (hzero.congr fun n ↦ hconst n)
  exact sub_eq_zero.1 (norm_eq_zero.1 hxy0)

end FullKRotundity

section FanGlicksberg

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private lemma exists_closedBall_weakDual_approx (Φ : StrongDual ℝ (StrongDual ℝ E)) (hΦ : ‖Φ‖ ≤ 1)
    {m : ℕ} (h : Fin m → StrongDual ℝ E) {ε : ℝ} (hε : 0 < ε) :
    ∃ w : E, ‖w‖ ≤ 1 ∧ ∀ i : Fin m, |h i w - Φ (h i)| < ε := by
  let U : Set (WeakDual ℝ (StrongDual ℝ E)) :=
    ⋂ i : Fin m, {Ψ : WeakDual ℝ (StrongDual ℝ E) | |Ψ (h i) - Φ (h i)| < ε}
  have hU_open : IsOpen U :=
    isOpen_iInter_of_finite fun i ↦
      isOpen_lt
        ((WeakDual.continuous_eval continuous_id (h i)).sub continuous_const).abs continuous_const
  have hΦ_mem : StrongDual.toWeakDual Φ ∈ U := by
    simp only [U, mem_iInter, mem_ofPred_eq, StrongDual.toWeakDual_apply, sub_self, abs_zero]
    exact fun _ ↦ hε
  have hgold : StrongDual.toWeakDual Φ ∈
      closure (inclusionInDoubleDualWeak ℝ E '' (toWeakSpace ℝ E '' closedBall 0 1)) := by
    rw [NormedSpace.closure_image_inclusionInDoubleDualWeak_closedBall_zero_one ℝ E,
      Set.mem_preimage, StrongDual.toStrongDual_toWeakDual]
    exact (mem_closedBall_zero_iff (E := StrongDual ℝ (StrongDual ℝ E))).2 hΦ
  obtain ⟨Ψ, hΨU, ⟨_, ⟨w, hw, rfl⟩, rfl⟩⟩ :=
    mem_closure_iff.1 hgold U hU_open hΦ_mem
  refine ⟨w, mem_closedBall_zero_iff.1 hw, fun i ↦ ?_⟩
  have hi := mem_iInter.1 hΨU i
  simpa only [mem_ofPred_eq, inclusionInDoubleDualWeak_apply, LinearEquiv.symm_apply_apply,
    StrongDual.toWeakDual_apply, dual_def] using hi

private lemma cauchySeq_of_approx_norming {k : ℕ} (hk : 1 ≤ k) [IsFullyKRotund E k]
    {Φ : StrongDual ℝ (StrongDual ℝ E)} {f : ℕ → StrongDual ℝ E}
    (hf_norm : ∀ n, ‖f n‖ ≤ 1) (hf_lim : ∀ n : ℕ, 1 - 1 / ((n : ℝ) + 2) < Φ (f n))
    {w : ℕ → E} (hw_norm : ∀ n, ‖w n‖ ≤ 1) {r : ℕ → ℕ} (hr_top : Tendsto r atTop atTop)
    (hw_approx : ∀ n j, j ≤ r n → |f j (w n) - Φ (f j)| < 1 / ((r n : ℝ) + 2)) :
    CauchySeq w := by
  refine IsFullyKRotund.cauchySeq_of_tendsto_norm_sum (k := k) hw_norm ?_
  have hne : (Finset.univ : Finset (Fin k)).Nonempty := ⟨⟨0, hk⟩, Finset.mem_univ _⟩
  let m : (Fin k → ℕ) → ℕ := fun idx ↦ Finset.univ.inf' hne fun i ↦ r (idx i)
  have hm_top : Tendsto m atTop atTop := by
    rw [tendsto_atTop_atTop] at hr_top ⊢
    intro N
    obtain ⟨M, hM⟩ := hr_top N
    refine ⟨fun _ ↦ M, fun idx hidx ↦ Finset.le_inf' hne _ fun i _ ↦ hM (idx i) (hidx i)⟩
  have hlow_lim :
      Tendsto (fun idx : Fin k → ℕ ↦ (k : ℝ) * (1 - 2 / ((m idx : ℝ) + 2))) atTop (𝓝 (k : ℝ)) := by
    have hdiv : Tendsto (fun idx : Fin k → ℕ ↦ 2 / ((m idx : ℝ) + 2)) atTop (𝓝 0) := by
      have h1 : Tendsto (fun n : ℕ ↦ (2 : ℝ) * (1 / ((n : ℝ) + 1))) atTop (𝓝 (2 * 0)) :=
        tendsto_const_nhds.mul tendsto_one_div_add_atTop_nhds_zero_nat
      rw [mul_zero] at h1
      have h2 : Tendsto (fun n : ℕ ↦ (2 : ℝ) / ((n : ℝ) + 2)) atTop (𝓝 0) :=
        (h1.comp (tendsto_add_atTop_nat 1)).congr fun n ↦ by
          dsimp only [Function.comp_apply]
          push_cast
          ring
      exact h2.comp hm_top
    simpa only [mul_one, sub_zero] using
      (tendsto_const_nhds (x := (k : ℝ))).mul ((tendsto_const_nhds (x := (1 : ℝ))).sub hdiv)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hlow_lim tendsto_const_nhds (fun idx ↦ ?_)
    (fun idx ↦ ?_)
  · have hm_le (i : Fin k) : m idx ≤ r (idx i) := Finset.inf'_le _ (Finset.mem_univ i)
    have hterm (i : Fin k) : 1 - 2 / ((m idx : ℝ) + 2) < f (m idx) (w (idx i)) := by
      have h1 : 1 - 1 / ((m idx : ℝ) + 2) < Φ (f (m idx)) := hf_lim (m idx)
      have h2 : |f (m idx) (w (idx i)) - Φ (f (m idx))| < 1 / ((r (idx i) : ℝ) + 2) :=
        hw_approx (idx i) (m idx) (hm_le i)
      have hfrac : 1 / ((r (idx i) : ℝ) + 2) ≤ 1 / ((m idx : ℝ) + 2) :=
        one_div_le_one_div_of_le (by positivity)
          (by exact_mod_cast Nat.add_le_add_right (hm_le i) 2)
      have htwo : 2 / ((m idx : ℝ) + 2) = 1 / ((m idx : ℝ) + 2) + 1 / ((m idx : ℝ) + 2) := by ring
      linarith [(abs_lt.1 h2).1]
    have hsum_lt : (k : ℝ) * (1 - 2 / ((m idx : ℝ) + 2)) <
        f (m idx) (∑ i : Fin k, w (idx i)) := by
      calc
        (k : ℝ) * (1 - 2 / ((m idx : ℝ) + 2)) = ∑ _i : Fin k, (1 - 2 / ((m idx : ℝ) + 2)) := by
          rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
        _ < ∑ i : Fin k, f (m idx) (w (idx i)) :=
          Finset.sum_lt_sum_of_nonempty hne fun i _ ↦ hterm i
        _ = f (m idx) (∑ i : Fin k, w (idx i)) := (map_sum (f (m idx)) _ _).symm
    have hnorm_bound : f (m idx) (∑ i : Fin k, w (idx i)) ≤ ‖∑ i : Fin k, w (idx i)‖ := by
      calc
        f (m idx) (∑ i : Fin k, w (idx i)) ≤ |f (m idx) (∑ i : Fin k, w (idx i))| := le_abs_self _
        _ ≤ ‖f (m idx)‖ * ‖∑ i : Fin k, w (idx i)‖ := (f (m idx)).le_opNorm _
        _ ≤ 1 * ‖∑ i : Fin k, w (idx i)‖ :=
          mul_le_mul_of_nonneg_right (hf_norm (m idx)) (norm_nonneg _)
        _ = ‖∑ i : Fin k, w (idx i)‖ := one_mul _
    exact (hsum_lt.trans_le hnorm_bound).le
  · calc
      ‖∑ i : Fin k, w (idx i)‖ ≤ ∑ i : Fin k, ‖w (idx i)‖ := norm_sum_le _ _
      _ ≤ ∑ _i : Fin k, (1 : ℝ) := Finset.sum_le_sum fun i _ ↦ hw_norm (idx i)
      _ = (k : ℝ) := by simp

/-- **Fan–Glicksberg theorem**: every fully `k`-rotund real Banach space (`k ≥ 1`) is
reflexive. -/
theorem IsFullyKRotund.surjective_inclusionInDoubleDual [CompleteSpace E] {k : ℕ} (hk : 1 ≤ k)
    [IsFullyKRotund E k] : Surjective (inclusionInDoubleDual ℝ E) := by
  intro Φ
  rcases eq_or_ne Φ 0 with rfl | hΦ0
  · exact ⟨0, map_zero _⟩
  · have hΦ_pos : 0 < ‖Φ‖ := (norm_pos_iff (E := StrongDual ℝ (StrongDual ℝ E))).2 hΦ0
    let Ψ : StrongDual ℝ (StrongDual ℝ E) := ‖Φ‖⁻¹ • Φ
    have hΨ_norm : ‖Ψ‖ = 1 := by
      rw [norm_smul_of_nonneg (inv_nonneg.2 hΦ_pos.le), inv_mul_cancel₀ hΦ_pos.ne']
    have hex_f (n : ℕ) : ∃ f : StrongDual ℝ E, ‖f‖ = 1 ∧ 1 - 1 / ((n : ℝ) + 2) < Ψ f := by
      let r : ℝ := 1 - 1 / ((n : ℝ) + 2)
      have hr0 : 0 ≤ r := by
        dsimp only [r]
        have hle : 1 / ((n : ℝ) + 2) ≤ 1 := by
          rw [div_le_one (by positivity)]; linarith
        linarith
      have hr1 : r < ‖Ψ‖ := by
        rw [hΨ_norm]
        dsimp only [r]
        have hpos : 0 < 1 / ((n : ℝ) + 2) := by positivity
        linarith
      obtain ⟨g, hg⟩ := Ψ.exists_mul_lt_of_lt_opNorm hr0 hr1
      have hg_pos : 0 < ‖g‖ := by
        by_contra! hg0
        have hg_zero : ‖g‖ = 0 := le_antisymm hg0 (norm_nonneg g)
        simp [norm_eq_zero.1 hg_zero] at hg
      let s : ℝ := if 0 ≤ Ψ g then 1 else -1
      have hs_abs : |s| = 1 := by dsimp only [s]; split_ifs <;> norm_num
      refine ⟨(s * ‖g‖⁻¹) • g, ?_, ?_⟩
      · rw [norm_smul, Real.norm_eq_abs, abs_mul, hs_abs, one_mul,
          abs_of_nonneg (inv_nonneg.2 hg_pos.le), inv_mul_cancel₀ hg_pos.ne']
      · have hs_mul : s * Ψ g = ‖Ψ g‖ := by
          rw [Real.norm_eq_abs]
          dsimp only [s]
          split_ifs with h
          · rw [one_mul, abs_of_nonneg h]
          · rw [neg_one_mul, abs_of_neg (not_le.1 h)]
        rw [map_smul, smul_eq_mul, mul_comm s ‖g‖⁻¹, mul_assoc, hs_mul]
        calc
          r = ‖g‖⁻¹ * (r * ‖g‖) := by field_simp [hg_pos.ne']
          _ < ‖g‖⁻¹ * ‖Ψ g‖ := mul_lt_mul_of_pos_left hg (inv_pos.2 hg_pos)
    choose f hf_norm hf_lim using hex_f
    have hex_x (n : ℕ) :
        ∃ w : E, ‖w‖ ≤ 1 ∧ ∀ j ≤ n, |f j w - Ψ (f j)| < 1 / ((n : ℝ) + 2) := by
      obtain ⟨w, hw, hw_approx⟩ := exists_closedBall_weakDual_approx Ψ hΨ_norm.le
        (fun i : Fin (n + 1) ↦ f i.val) (by positivity : (0 : ℝ) < 1 / ((n : ℝ) + 2))
      exact ⟨w, hw, fun j hj ↦ hw_approx ⟨j, Nat.lt_succ_of_le hj⟩⟩
    choose x hx_norm hx_approx using hex_x
    have hx_cauchy : CauchySeq x :=
      cauchySeq_of_approx_norming hk (fun n ↦ (hf_norm n).le) hf_lim hx_norm tendsto_id
        hx_approx
    obtain ⟨x₀, hx₀⟩ := cauchySeq_tendsto_of_complete hx_cauchy
    have hΨ_eq : inclusionInDoubleDual ℝ E x₀ = Ψ := by
      ext g
      rw [dual_def]
      have hex_y (n : ℕ) :
          ∃ w : E, ‖w‖ ≤ 1 ∧ (∀ j ≤ n, |f j w - Ψ (f j)| < 1 / ((n : ℝ) + 2)) ∧
            |g w - Ψ g| < 1 / ((n : ℝ) + 2) := by
        let h : Fin (n + 2) → StrongDual ℝ E := Fin.snoc (fun i : Fin (n + 1) ↦ f i.val) g
        obtain ⟨w, hw, hw_approx⟩ := exists_closedBall_weakDual_approx Ψ hΨ_norm.le h
          (by positivity : (0 : ℝ) < 1 / ((n : ℝ) + 2))
        refine ⟨w, hw, fun j hj ↦ ?_, ?_⟩
        · have ha := hw_approx (Fin.castSucc (⟨j, Nat.lt_succ_of_le hj⟩ : Fin (n + 1)))
          simpa only [h, Fin.snoc_castSucc] using ha
        · simpa [h] using hw_approx (Fin.last (n + 1))
      choose y hy_norm hy_approx hy_g using hex_y
      let z : ℕ → E := fun n ↦ if Even n then x (n / 2) else y (n / 2)
      have hz_norm (n : ℕ) : ‖z n‖ ≤ 1 := by
        dsimp only [z]; split_ifs with hn
        · exact hx_norm (n / 2)
        · exact hy_norm (n / 2)
      have hz_approx (n j : ℕ) (hj : j ≤ n / 2) :
          |f j (z n) - Ψ (f j)| < 1 / (((n / 2 : ℕ) : ℝ) + 2) := by
        dsimp only [z]; split_ifs with hn
        · exact hx_approx (n / 2) j hj
        · exact hy_approx (n / 2) j hj
      have hr_top : Tendsto (fun n : ℕ ↦ n / 2) atTop atTop := by
        rw [tendsto_atTop_atTop]
        exact fun N ↦ ⟨2 * N, fun n hn ↦ by omega⟩
      have hz_cauchy : CauchySeq z :=
        cauchySeq_of_approx_norming hk (fun n ↦ (hf_norm n).le) hf_lim hz_norm hr_top hz_approx
      have hz_even : Tendsto (fun n ↦ z (2 * n)) atTop (𝓝 x₀) := by
        refine hx₀.congr fun n ↦ ?_
        have hev : Even (2 * n) := even_two_mul n
        simp [z, hev]
      have hz_lim : Tendsto z atTop (𝓝 x₀) := by
        rw [Metric.tendsto_atTop] at hz_even ⊢
        intro ε hε
        obtain ⟨N₁, hN₁⟩ := Metric.cauchySeq_iff.1 hz_cauchy (ε / 2) (half_pos hε)
        obtain ⟨N₂, hN₂⟩ := hz_even (ε / 2) (half_pos hε)
        refine ⟨max N₁ (2 * N₂), fun n hn ↦ ?_⟩
        have hn1 : N₁ ≤ n := (le_max_left _ _).trans hn
        have hn2 : N₁ ≤ 2 * max N₁ N₂ := by omega
        have htri := dist_triangle (z n) (z (2 * max N₁ N₂)) x₀
        have hd1 := hN₁ n hn1 (2 * max N₁ N₂) hn2
        have hd2 := hN₂ (max N₁ N₂) (le_max_right N₁ N₂)
        linarith
      have hy_lim : Tendsto y atTop (𝓝 x₀) := by
        have hz_odd : Tendsto (fun n ↦ z (2 * n + 1)) atTop (𝓝 x₀) :=
          hz_lim.comp (tendsto_atTop_atTop.2 fun N ↦ ⟨N, fun n hn ↦ by omega⟩)
        refine hz_odd.congr fun n ↦ ?_
        have hodd : ¬ Even (2 * n + 1) := by simp
        simp [z, hodd, show (2 * n + 1) / 2 = n by omega]
      have hgy_lim : Tendsto (fun n ↦ g (y n)) atTop (𝓝 (g x₀)) :=
        (g.continuous.tendsto x₀).comp hy_lim
      have hgy_psi : Tendsto (fun n ↦ g (y n)) atTop (𝓝 (Ψ g)) := by
        rw [Metric.tendsto_atTop]
        intro ε hε
        obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
        refine ⟨N + 1, fun n hn ↦ ?_⟩
        have hlt : 1 / ((n : ℝ) + 2) < 1 / ((N : ℝ) + 1) :=
          one_div_lt_one_div_of_lt (by positivity) (by exact_mod_cast (by omega : N + 1 < n + 2))
        simpa [Real.dist_eq] using (hy_g n).trans (hlt.trans hN)
      exact tendsto_nhds_unique hgy_lim hgy_psi
    refine ⟨‖Φ‖ • x₀, ?_⟩
    rw [map_smul, hΨ_eq, smul_smul, mul_inv_cancel₀ hΦ_pos.ne', one_smul]

end FanGlicksberg

section KNUCBridge

variable {E : Type*}

/-- If `E` is `k`-nearly uniformly convex (`k ≥ 1`), then any unit-ball sequence whose `k`-fold
sums have norms tending to `k` has totally bounded range. -/
theorem IsKNearlyUniformlyConvex.totallyBounded_range_of_tendsto_norm_sum
    [SeminormedAddCommGroup E] [NormedSpace ℝ E] {k : ℕ} (hk : 1 ≤ k)
    [IsKNearlyUniformlyConvex E k] {x : ℕ → E} (hx : ∀ n, ‖x n‖ ≤ 1)
    (hsum : Tendsto (fun idx : Fin k → ℕ ↦ ‖∑ i, x (idx i)‖) atTop (𝓝 (k : ℝ))) :
    TotallyBounded (Set.range x) := by
  by_contra hnot
  rcases totallyBounded_range_or_exists_strictMono_isEpsSeparated x with
    htb | ⟨ε, hε, φ, hφ, hsep⟩
  · exact hnot htb
  · obtain ⟨δ, hδ, hknuc⟩ :=
      IsKNearlyUniformlyConvex.exists_strictMono_norm_inv_smul_sum_lt (E := E) (k := k) hε
    have hk_pos : (0 : ℝ) < k := by positivity
    have hlt_k : (k : ℝ) * (1 - δ) < k := by nlinarith
    obtain ⟨idx₀, hidx₀⟩ := eventually_atTop.1 (hsum.eventually (Ioi_mem_nhds hlt_k))
    let N : ℕ := Finset.univ.sup idx₀
    let u : ℕ → E := fun n ↦ x (φ (n + N))
    have hu_norm (n : ℕ) : ‖u n‖ ≤ 1 := hx (φ (n + N))
    have hu_sep : IsEpsSeparated ε u := hsep.shift N
    obtain ⟨idx, _, havg⟩ := hknuc hu_norm hu_sep
    rw [norm_smul_of_nonneg (inv_nonneg.2 hk_pos.le), inv_mul_lt_iff₀ hk_pos] at havg
    let idx' : Fin k → ℕ := fun i ↦ φ (idx i + N)
    have hle : idx₀ ≤ idx' := fun i ↦
      (Finset.le_sup (Finset.mem_univ i)).trans ((Nat.le_add_left N (idx i)).trans (hφ.id_le _))
    exact (hidx₀ idx' hle).not_ge havg.le

/-- In a complete strictly convex space, `k`-near uniform convexity (`k ≥ 2`) implies full
`k`-rotundity. -/
theorem IsKNearlyUniformlyConvex.isFullyKRotund_of_strictConvexSpace
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] {k : ℕ} (hk : 2 ≤ k)
    [IsKNearlyUniformlyConvex E k] [StrictConvexSpace ℝ E] : IsFullyKRotund E k := by
  refine ⟨fun x hx hsum ↦ ?_⟩
  have htb : TotallyBounded (Set.range x) :=
    IsKNearlyUniformlyConvex.totallyBounded_range_of_tendsto_norm_sum (by omega) hx hsum
  have hcomp : IsCompact (closure (Set.range x)) :=
    isCompact_iff_totallyBounded_isComplete.2 ⟨htb.closure, isClosed_closure.isComplete⟩
  by_contra hnot
  rw [Metric.cauchySeq_iff] at hnot
  push Not at hnot
  obtain ⟨ε, hε, hex⟩ := hnot
  have hex' (N : ℕ) : ∃ p : ℕ × ℕ, N ≤ p.1 ∧ N ≤ p.2 ∧ ε ≤ dist (x p.1) (x p.2) := by
    obtain ⟨m, hm, n, hn, hmn⟩ := hex N
    exact ⟨(m, n), hm, hn, hmn⟩
  choose p hp1 hp2 hp_dist using hex'
  let m : ℕ → ℕ := fun n ↦ (p n).1
  let n : ℕ → ℕ := fun k ↦ (p k).2
  have hm_top : Tendsto m atTop atTop :=
    tendsto_atTop_atTop.2 fun N ↦ ⟨N, fun k hk' ↦ hk'.trans (hp1 k)⟩
  have hn_top : Tendsto n atTop atTop :=
    tendsto_atTop_atTop.2 fun N ↦ ⟨N, fun k hk' ↦ hk'.trans (hp2 k)⟩
  obtain ⟨a, _, τ, hτ, ha⟩ := hcomp.tendsto_subseq fun j ↦ subset_closure (mem_range_self (m j))
  obtain ⟨b, _, σ, hσ, hb⟩ :=
    hcomp.tendsto_subseq fun j ↦ subset_closure (mem_range_self (n (τ j)))
  have ha' : Tendsto (fun j ↦ x (m (τ (σ j)))) atTop (𝓝 a) := ha.comp hσ.tendsto_atTop
  have hb' : Tendsto (fun j ↦ x (n (τ (σ j)))) atTop (𝓝 b) := hb
  have ha_norm : ‖a‖ ≤ 1 :=
    le_of_tendsto (continuous_norm.continuousAt.tendsto.comp ha')
      (Eventually.of_forall fun j ↦ hx (m (τ (σ j))))
  have hb_norm : ‖b‖ ≤ 1 :=
    le_of_tendsto (continuous_norm.continuousAt.tendsto.comp hb')
      (Eventually.of_forall fun j ↦ hx (n (τ (σ j))))
  have hdist_ab : ε ≤ dist a b := by
    have hdist_lim : Tendsto (fun j ↦ dist (x (m (τ (σ j)))) (x (n (τ (σ j))))) atTop
        (𝓝 (dist a b)) := ha'.dist hb'
    exact ge_of_tendsto hdist_lim (Eventually.of_forall fun j ↦ hp_dist (τ (σ j)))
  let i₀ : Fin k := ⟨0, by omega⟩
  let i₁ : Fin k := ⟨1, by omega⟩
  have hi01 : i₁ ≠ i₀ := by simp [i₀, i₁, Fin.ext_iff]
  let idx : ℕ → Fin k → ℕ := fun j i ↦ if i = i₁ then n (τ (σ j)) else m (τ (σ j))
  have hidx_top : Tendsto idx atTop atTop := by
    rw [tendsto_atTop_atTop]
    intro N
    have hm' := tendsto_atTop_atTop.1 (hm_top.comp (hτ.tendsto_atTop.comp hσ.tendsto_atTop))
    have hn' := tendsto_atTop_atTop.1 (hn_top.comp (hτ.tendsto_atTop.comp hσ.tendsto_atTop))
    let M : ℕ := Finset.univ.sup N
    obtain ⟨J₁, hJ₁⟩ := hm' M
    obtain ⟨J₂, hJ₂⟩ := hn' M
    refine ⟨max J₁ J₂, fun j hj i ↦ (Finset.le_sup (Finset.mem_univ i)).trans ?_⟩
    dsimp only [idx]
    split_ifs
    · exact hJ₂ j ((le_max_right J₁ J₂).trans hj)
    · exact hJ₁ j ((le_max_left J₁ J₂).trans hj)
  have hnorm_sum_lim :
      Tendsto (fun j ↦ ‖∑ i : Fin k, x (idx j i)‖) atTop (𝓝 (k : ℝ)) := hsum.comp hidx_top
  have hvec_lim :
      Tendsto (fun j ↦ ∑ i : Fin k, x (idx j i)) atTop (𝓝 ((k - 1 : ℕ) • a + b)) := by
    have hsplit (j : ℕ) :
        ∑ i : Fin k, x (idx j i) = (k - 1 : ℕ) • x (m (τ (σ j))) + x (n (τ (σ j))) := by
      rw [← Finset.add_sum_erase Finset.univ (fun i ↦ x (idx j i)) (Finset.mem_univ i₁)]
      have hrest : ∑ i ∈ Finset.univ.erase i₁, x (idx j i) = (k - 1 : ℕ) • x (m (τ (σ j))) := by
        calc
          ∑ i ∈ Finset.univ.erase i₁, x (idx j i) =
              ∑ _i ∈ Finset.univ.erase i₁, x (m (τ (σ j))) :=
            Finset.sum_congr rfl fun i hi ↦ by
              simp [idx, (Finset.mem_erase.1 hi).1]
          _ = (k - 1 : ℕ) • x (m (τ (σ j))) := by simp
      simp [idx, hrest, add_comm]
    simp_rw [hsplit]
    exact (ha'.const_smul (k - 1 : ℕ)).add hb'
  have hnorm_eq : ‖(k - 1 : ℕ) • a + b‖ = (k : ℝ) :=
    tendsto_nhds_unique (continuous_norm.continuousAt.tendsto.comp hvec_lim) hnorm_sum_lim
  have hdecomp : (k - 1 : ℕ) • a + b = (k - 2 : ℕ) • a + (a + b) := by
    have heq : k - 1 = (k - 2) + 1 := by omega
    rw [heq, add_smul, one_smul, add_assoc]
  have h2_le : 2 ≤ ‖a + b‖ := by
    rw [hdecomp] at hnorm_eq
    have htri : ‖(k - 2 : ℕ) • a + (a + b)‖ ≤ ((k - 2 : ℕ) : ℝ) * ‖a‖ + ‖a + b‖ := by
      refine (norm_add_le _ _).trans (add_le_add ?_ le_rfl)
      simpa only [nsmul_eq_mul] using (norm_nsmul_le : ‖(k - 2 : ℕ) • a‖ ≤ _)
    have hmul : ((k - 2 : ℕ) : ℝ) * ‖a‖ ≤ (k : ℝ) - 2 := by
      have hle : ((k - 2 : ℕ) : ℝ) * ‖a‖ ≤ ((k - 2 : ℕ) : ℝ) := by
        simpa only [mul_one] using mul_le_mul_of_nonneg_left ha_norm (Nat.cast_nonneg _)
      have hk_cast : ((k - 2 : ℕ) : ℝ) = (k : ℝ) - 2 := by rw [Nat.cast_sub hk, Nat.cast_two]
      linarith
    linarith
  have hsum_ab : ‖a + b‖ = 2 := le_antisymm ((norm_add_le a b).trans (by linarith)) h2_le
  have hab : a = b := (strictConvexSpace_iff_forall_norm_add_eq_two.1 inferInstance) ha_norm hb_norm
    hsum_ab
  rw [hab, dist_self] at hdist_ab
  linarith

/-- **Sharp equivalence `(k-NUC) ∧ StrictConvexSpace ℝ ↔ (kR)`**: in a `k`-nearly uniformly
convex real Banach space (`k ≥ 2`), full `k`-rotundity holds if and only if the space is strictly
convex. -/
theorem IsKNearlyUniformlyConvex.isFullyKRotund_iff_strictConvexSpace
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] {k : ℕ} (hk : 2 ≤ k)
    [IsKNearlyUniformlyConvex E k] : IsFullyKRotund E k ↔ StrictConvexSpace ℝ E :=
  ⟨fun _ ↦ IsFullyKRotund.toStrictConvexSpace hk,
    fun _ ↦ IsKNearlyUniformlyConvex.isFullyKRotund_of_strictConvexSpace hk⟩

end KNUCBridge

end NormedSpace

namespace UniformConvexSpace

/-- Every uniformly convex real seminormed space is fully `k`-rotund for all `k ≥ 2`. -/
theorem toIsFullyKRotund {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    [UniformConvexSpace E] {k : ℕ} (hk : 2 ≤ k) : NormedSpace.IsFullyKRotund E k := by
  refine ⟨fun x hx hsum ↦ Metric.cauchySeq_iff.2 fun ε hε ↦ ?_⟩
  obtain ⟨δ, hδ, huc⟩ := exists_forall_closed_ball_dist_add_le_two_sub E hε
  obtain ⟨idx₀, hidx₀⟩ :=
    eventually_atTop.1 (hsum.eventually (Ioi_mem_nhds (sub_lt_self (k : ℝ) hδ)))
  let N : ℕ := Finset.univ.sup idx₀
  refine ⟨N, fun m hm n hn ↦ ?_⟩
  by_contra! hdist
  rw [dist_eq_norm] at hdist
  let i₀ : Fin k := ⟨0, by omega⟩
  let i₁ : Fin k := ⟨1, by omega⟩
  have hi01 : i₁ ≠ i₀ := by simp [i₀, i₁, Fin.ext_iff]
  let idx : Fin k → ℕ := fun i ↦ if i = i₀ then m else if i = i₁ then n else max m n
  have hle : idx₀ ≤ idx := fun i ↦ by
    refine (Finset.le_sup (Finset.mem_univ i)).trans ?_
    dsimp only [idx]
    split_ifs <;> omega
  have hgt : (k : ℝ) - δ < ‖∑ i : Fin k, x (idx i)‖ := hidx₀ idx hle
  let s : Finset (Fin k) := (Finset.univ.erase i₀).erase i₁
  have hs_card : (s.card : ℝ) = (k : ℝ) - 2 := by
    have hcard : s.card = k - 2 := by
      simp [s, Finset.card_erase_of_mem, hi01]
      omega
    rw [hcard, Nat.cast_sub hk, Nat.cast_two]
  have hsplit : ∑ i : Fin k, x (idx i) = x m + x n + ∑ i ∈ s, x (idx i) := by
    rw [← Finset.add_sum_erase Finset.univ (fun i ↦ x (idx i)) (Finset.mem_univ i₀),
      ← Finset.add_sum_erase (Finset.univ.erase i₀) (fun i ↦ x (idx i))
        (Finset.mem_erase.2 ⟨hi01, Finset.mem_univ i₁⟩)]
    simp only [idx, i₀, i₁, ↓reduceIte, Fin.ext_iff, one_ne_zero, s]
    abel
  have hnorm_le : ‖∑ i : Fin k, x (idx i)‖ ≤ (k : ℝ) - δ := by
    rw [hsplit]
    have htri : ‖x m + x n + ∑ i ∈ s, x (idx i)‖ ≤ ‖x m + x n‖ + ∑ i ∈ s, ‖x (idx i)‖ :=
      (norm_add_le _ _).trans (add_le_add le_rfl (norm_sum_le s _))
    have htail : ∑ i ∈ s, ‖x (idx i)‖ ≤ (k : ℝ) - 2 := by
      calc
        ∑ i ∈ s, ‖x (idx i)‖ ≤ ∑ _i ∈ s, (1 : ℝ) := Finset.sum_le_sum fun i _ ↦ hx (idx i)
        _ = (s.card : ℝ) := by simp
        _ = (k : ℝ) - 2 := hs_card
    have h01 := huc (hx m) (hx n) hdist
    linarith
  linarith

end UniformConvexSpace

private theorem isFullyKRotund_of_isometry_addMonoidHom {E F : Type*}
    [SeminormedAddCommGroup E] [SeminormedAddCommGroup F] (f : E →+ F) (hf : Isometry f)
    (k : ℕ) [NormedSpace.IsFullyKRotund F k] : NormedSpace.IsFullyKRotund E k where
  cauchySeq_of_tendsto_norm_sum x hx hsum := by
    have hnorm (y : E) : ‖f y‖ = ‖y‖ := by
      simpa only [← dist_zero_right, ← map_zero f] using hf.dist_eq y 0
    have hfx_norm (n : ℕ) : ‖f (x n)‖ ≤ 1 := (hnorm (x n)).trans_le (hx n)
    have hfx_sum :
        Tendsto (fun idx : Fin k → ℕ ↦ ‖∑ i, f (x (idx i))‖) atTop (𝓝 (k : ℝ)) := by
      refine hsum.congr fun idx ↦ ?_
      rw [← map_sum f, hnorm]
    have hfcauchy : CauchySeq (f ∘ x) :=
      NormedSpace.IsFullyKRotund.cauchySeq_of_tendsto_norm_sum hfx_norm hfx_sum
    rw [Metric.cauchySeq_iff] at hfcauchy ⊢
    intro ε hε
    obtain ⟨N, hN⟩ := hfcauchy ε hε
    exact ⟨N, fun m hm n hn ↦ by simpa only [Function.comp_apply, hf.dist_eq] using hN m hm n hn⟩

namespace Submodule

/-- Every submodule of a fully `k`-rotund seminormed module inherits full `k`-rotundity. -/
instance isFullyKRotund {R E : Type*} [Ring R] [SeminormedAddCommGroup E] [Module R E]
    (k : ℕ) [NormedSpace.IsFullyKRotund E k] (s : Submodule R E) :
    NormedSpace.IsFullyKRotund s k :=
  isFullyKRotund_of_isometry_addMonoidHom s.subtypeₗᵢ.toAddMonoidHom s.subtypeₗᵢ.isometry k

end Submodule

namespace LinearIsometryEquiv

/-- Full `k`-rotundity is invariant under semilinear isometric equivalence. -/
theorem isFullyKRotund_iff {R S E F : Type*} [Semiring R] [Semiring S] {σ : R →+* S}
    {σ' : S →+* R} [RingHomInvPair σ σ'] [RingHomInvPair σ' σ]
    [SeminormedAddCommGroup E] [SeminormedAddCommGroup F] [Module R E] [Module S F]
    (e : E ≃ₛₗᵢ[σ] F) (k : ℕ) :
    NormedSpace.IsFullyKRotund E k ↔ NormedSpace.IsFullyKRotund F k :=
  ⟨fun _ ↦ isFullyKRotund_of_isometry_addMonoidHom e.symm.toAddMonoidHom e.symm.isometry k,
    fun _ ↦ isFullyKRotund_of_isometry_addMonoidHom e.toAddMonoidHom e.isometry k⟩

end LinearIsometryEquiv

namespace NormedSpace

section Witnesses

/-- Positive witness on `ℝ`: the real line is fully `k`-rotund for every `k ≥ 2`. -/
theorem isFullyKRotund_real {k : ℕ} (hk : 2 ≤ k) : IsFullyKRotund ℝ k :=
  UniformConvexSpace.toIsFullyKRotund hk

/-- Negative separation witness on `ℝ × ℝ` (with the supremum norm): although finite-dimensional
and hence `k`-nearly uniformly convex for every `k`, `ℝ × ℝ` is not strictly convex and therefore
fails to be fully `k`-rotund for every `k ≥ 2`. -/
theorem not_isFullyKRotund_prod_real {k : ℕ} (hk : 2 ≤ k) :
    ¬ IsFullyKRotund (ℝ × ℝ) k := by
  intro hrot
  have hsc := hrot.toStrictConvexSpace hk
  have heq := (strictConvexSpace_iff_forall_norm_add_eq_two.1 hsc)
    (x := ((1 : ℝ), (1 : ℝ))) (y := ((1 : ℝ), (-1 : ℝ)))
    (by simp [Prod.norm_def]) (by simp [Prod.norm_def]) (by simp [Prod.norm_def]; norm_num)
  have h2 := congrArg Prod.snd heq
  norm_num at h2

end Witnesses

end NormedSpace

namespace lp

/-- Negative witness on `ℓ¹(ℕ; ℝ)`: since `ℓ¹(ℕ; ℝ)` is nonreflexive, it is not fully
`k`-rotund for any `k ≥ 1`. -/
theorem not_isFullyKRotund_one {k : ℕ} (hk : 1 ≤ k) :
    ¬ NormedSpace.IsFullyKRotund (lp (fun _ : ℕ ↦ ℝ) 1) k :=
  fun hrot ↦ lp.not_surjective_inclusionInDoubleDual_one
    (hrot.surjective_inclusionInDoubleDual hk)

end lp
