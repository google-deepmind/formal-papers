module

public import PaperLib.Topology.Dimension.CoveringDimension
public import Mathlib.Analysis.Convex.Combination
public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.Topology.ContinuousMap.Bounded.Basic

import PaperLib.Topology.Dimension.EuclideanDimension
import PaperLib.Topology.Dimension.GeneralPosition
import PaperLib.Topology.Dimension.TotallyNormal
import Mathlib.Topology.Baire.CompleteMetrizable
import Mathlib.Topology.UrysohnsLemma

/-!
# Hurewicz's Dimension-Preserving Metric Compactification

Hurewicz's metric compactification via Baire category on `X →ᵇ hilbertCubeLpSet`:
1. `hilbertCubeToLp` ($z \mapsto (2^{-n} z_n)_n$) embeds $[0, 1]^{\mathbb{N}}$ onto compact convex
   `hilbertCubeLpSet` $\subseteq \ell^\infty(\mathbb{N})$, making `X →ᵇ hilbertCubeLpSet` Baire.
2. `hurewiczDimDenseSet` ($\mathcal{D}_n$) and `hurewiczSepDenseSet` ($\mathcal{S}_{B_1, B_2}$) are
   open and dense via moment-curve $k$-skeleton approximations and Urysohn perturbations.
3. Every separable metrizable $X$ with `HasCoveringDimLE X k` embeds densely into a compact metric
   space $Z$ satisfying `HasCoveringDimLE Z k` and $\dim Z = \dim X$.

## Main declarations

- `hilbertCubeToLp`, `hilbertCubeLpSet`, `hilbertCubeToLpHomeomorph`, `isCompact_hilbertCubeLpSet`,
  `convex_hilbertCubeLpSet`, `hurewiczDimDenseSet`, `hurewiczSepDenseSet`,
  `dense_hurewiczDimDenseSet`, `dense_hurewiczSepDenseSet`,
  `exists_compactMetric_denseEmbedding_hasCoveringDimLE`,
  `exists_compactMetric_denseEmbedding_coveringDim_eq`.
-/

@[expose] public section

open Function Set Filter Metric Topology TopologicalSpace
open scoped ENNReal BoundedContinuousFunction
universe u

section HilbertCubeLpRealization
private lemma abs_sub_le_one_of_mem_Icc {a b : ℝ} (ha : a ∈ Icc 0 1) (hb : b ∈ Icc 0 1) :
    |a - b| ≤ 1 :=
  abs_le.mpr ⟨by linarith [ha.1, hb.2], by linarith [hb.1, ha.2]⟩

private lemma exists_two_inv_pow_lt {δ : ℝ} (hδ : 0 < δ) : ∃ N : ℕ, (2 : ℝ)⁻¹ ^ N < δ := by
  have h0 : Tendsto (fun N : ℕ ↦ (2 : ℝ)⁻¹ ^ N) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  obtain ⟨N, hN⟩ := eventually_atTop.mp ((tendsto_order.mp h0).2 δ hδ); exact ⟨N, hN N le_rfl⟩

/-- For every $z : \mathbb{N} \to [0, 1]$, $n \mapsto 2^{-n} z_n$ lies in $\ell^\infty$. -/
theorem memℓp_two_inv_pow_mul (z : ℕ → Icc (0 : ℝ) 1) :
    Memℓp (fun n : ℕ ↦ (2 : ℝ)⁻¹ ^ n * (z n : ℝ)) ⊤ := by
  refine memℓp_infty ⟨1, ?_⟩; rintro _ ⟨n, rfl⟩; dsimp only
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (by positivity) (z n).property.1)]
  exact (mul_le_mul (pow_le_one₀ (by norm_num) (by norm_num)) (z n).property.2 (z n).property.1
    zero_le_one).trans_eq (one_mul 1)

/-- Scaled Hilbert-cube map $\iota_\infty(z)_n := 2^{-n} z_n$ into $\ell^\infty(\mathbb{N})$. -/
noncomputable def hilbertCubeToLp (z : ℕ → Icc (0 : ℝ) 1) : lp (fun _ : ℕ ↦ ℝ) ⊤ :=
  ⟨fun n ↦ (2 : ℝ)⁻¹ ^ n * (z n : ℝ), memℓp_two_inv_pow_mul z⟩

/-- Definitional formula for `hilbertCubeToLp`. -/
theorem hilbertCubeToLp_def (z : ℕ → Icc (0 : ℝ) 1) :
    hilbertCubeToLp z = ⟨fun n ↦ (2 : ℝ)⁻¹ ^ n * (z n : ℝ), memℓp_two_inv_pow_mul z⟩ := rfl

/-- Coordinate evaluation of `hilbertCubeToLp`. -/
@[simp, grind =] theorem hilbertCubeToLp_apply (z : ℕ → Icc (0 : ℝ) 1) (n : ℕ) :
    hilbertCubeToLp z n = (2 : ℝ)⁻¹ ^ n * (z n : ℝ) := rfl

/-- Compact convex Hilbert-cube image $Q_\infty := \iota_\infty([0, 1]^{\mathbb{N}})$. -/
noncomputable def hilbertCubeLpSet : Set (lp (fun _ : ℕ ↦ ℝ) ⊤) := range hilbertCubeToLp

/-- Definitional formula for `hilbertCubeLpSet`. -/
theorem hilbertCubeLpSet_def : hilbertCubeLpSet = range hilbertCubeToLp := rfl

/-- Range characterization of membership in `hilbertCubeLpSet`. -/
@[grind =] theorem mem_hilbertCubeLpSet_iff {u : lp (fun _ : ℕ ↦ ℝ) ⊤} :
    u ∈ hilbertCubeLpSet ↔ ∃ z : ℕ → Icc (0 : ℝ) 1, hilbertCubeToLp z = u := Iff.rfl

/-- Every value of `hilbertCubeToLp` belongs to `hilbertCubeLpSet`. -/
@[simp] theorem hilbertCubeToLp_mem_hilbertCubeLpSet (z : ℕ → Icc (0 : ℝ) 1) :
    hilbertCubeToLp z ∈ hilbertCubeLpSet := mem_range_self z

/-- Coordinatewise characterization: $u \in Q_\infty$ iff $0 \le u_n \le 2^{-n}$ for all $n$. -/
theorem mem_hilbertCubeLpSet_iff_forall_coord {u : lp (fun _ : ℕ ↦ ℝ) ⊤} :
    u ∈ hilbertCubeLpSet ↔ ∀ n : ℕ, 0 ≤ u n ∧ u n ≤ (2 : ℝ)⁻¹ ^ n := by
  refine ⟨fun ⟨z, hz⟩ n ↦ hz ▸ ⟨mul_nonneg (by positivity) (z n).property.1,
    mul_le_of_le_one_right (by positivity) (z n).property.2⟩, fun hu ↦ ⟨fun n ↦ ⟨(2 : ℝ) ^ n * u n,
    mul_nonneg (by positivity) (hu n).1, (mul_le_mul_of_nonneg_left (hu n).2
      (by positivity)).trans_eq (by rw [← mul_pow]; norm_num)⟩, ?_⟩⟩
  ext n; change (2 : ℝ)⁻¹ ^ n * ((2 : ℝ) ^ n * u n) = u n; rw [← mul_assoc, ← mul_pow]; norm_num

private lemma dist_hilbertCubeLpSet_le_one (u v : hilbertCubeLpSet) : dist u v ≤ 1 := by
  rw [Subtype.dist_eq, dist_eq_norm]; refine lp.norm_le_of_forall_le zero_le_one fun n ↦ ?_
  have hu := mem_hilbertCubeLpSet_iff_forall_coord.mp u.property n
  have hv := mem_hilbertCubeLpSet_iff_forall_coord.mp v.property n
  have : (2 : ℝ)⁻¹ ^ n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  rw [FunLike.coe_sub, Pi.sub_apply, Real.norm_eq_abs, abs_le]
  exact ⟨by linarith [hu.1, hv.2], by linarith [hu.2, hv.1]⟩

private noncomputable def bcfOfContinuousToHilbertCube {X : Type*} [TopologicalSpace X]
    (f : X → hilbertCubeLpSet) (hf : Continuous f) : X →ᵇ hilbertCubeLpSet :=
  BoundedContinuousFunction.mkOfBound ⟨f, hf⟩ 1 fun x y ↦ dist_hilbertCubeLpSet_le_one (f x) (f y)

private lemma bcfOfContinuousToHilbertCube_apply {X : Type*} [TopologicalSpace X]
    (f : X → hilbertCubeLpSet) (hf : Continuous f) (x : X) :
    bcfOfContinuousToHilbertCube f hf x = f x := rfl

/-- The scaled coordinate map `hilbertCubeToLp` is continuous. -/
@[continuity, fun_prop] theorem continuous_hilbertCubeToLp : Continuous hilbertCubeToLp := by
  rw [continuous_iff_continuousAt]; intro z; rw [Metric.continuousAt_iff']; intro ε hε
  obtain ⟨N, hN⟩ := exists_two_inv_pow_lt (half_pos hε)
  have hnhds : (⋂ n ∈ Finset.range N, {w : ℕ → Icc (0 : ℝ) 1 | dist (w n) (z n) < ε / 2}) ∈ 𝓝 z :=
    (biInter_finset_mem (Finset.range N)).mpr fun n _ ↦
      (continuous_apply n).continuousAt (Metric.ball_mem_nhds (z n) (half_pos hε))
  refine mem_of_superset hnhds fun w hw ↦ ?_; rw [mem_ofPred_eq, dist_eq_norm]
  refine (lp.norm_le_of_forall_le (half_pos hε).le fun n ↦ ?_).trans_lt (half_lt_self hε)
  rw [FunLike.coe_sub, Pi.sub_apply, hilbertCubeToLp_apply, hilbertCubeToLp_apply, ← mul_sub,
    Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity)]; by_cases hn : n < N
  · have hwn : dist (w n) (z n) < ε / 2 := mem_iInter₂.mp hw n (Finset.mem_range.mpr hn)
    rw [Subtype.dist_eq, Real.dist_eq] at hwn
    exact (mul_le_mul (pow_le_one₀ (by norm_num) (by norm_num)) le_rfl (abs_nonneg _)
      zero_le_one).trans (by linarith)
  · push Not at hn; have hbd := abs_sub_le_one_of_mem_Icc (w n).property (z n).property
    exact (mul_le_mul (pow_le_pow_of_le_one (by norm_num) (by norm_num) hn) hbd (abs_nonneg _)
      (by positivity)).trans (by linarith)

/-- The scaled coordinate map `hilbertCubeToLp` is injective. -/
theorem injective_hilbertCubeToLp : Function.Injective hilbertCubeToLp := fun z₁ z₂ h ↦ by
  ext n; exact mul_left_cancel₀ (pow_ne_zero n (by norm_num))
    (congr_arg (fun u : lp (fun _ : ℕ ↦ ℝ) ⊤ ↦ u n) h)

/-- `hilbertCubeToLp` is a closed topological embedding into $\ell^\infty(\mathbb{N})$. -/
theorem isClosedEmbedding_hilbertCubeToLp : IsClosedEmbedding hilbertCubeToLp :=
  continuous_hilbertCubeToLp.isClosedEmbedding injective_hilbertCubeToLp

/-- Explicit homeomorphism $[0, 1]^{\mathbb{N}} \simeq Q_\infty$ via $u \mapsto (2^n u_n)$. -/
noncomputable def hilbertCubeToLpHomeomorph : (ℕ → Icc (0 : ℝ) 1) ≃ₜ hilbertCubeLpSet where
  toFun z := ⟨hilbertCubeToLp z, mem_range_self z⟩
  invFun u n := ⟨(2 : ℝ) ^ n * (u : lp (fun _ : ℕ ↦ ℝ) ⊤) n,
    mul_nonneg (by positivity) (mem_hilbertCubeLpSet_iff_forall_coord.mp u.property n).1,
    (mul_le_mul_of_nonneg_left (mem_hilbertCubeLpSet_iff_forall_coord.mp u.property n).2
      (by positivity)).trans_eq (by rw [← mul_pow]; norm_num)⟩
  left_inv z := by
    ext n; change (2 : ℝ) ^ n * ((2 : ℝ)⁻¹ ^ n * z n) = z n; rw [← mul_assoc, ← mul_pow]; norm_num
  right_inv u := by
    ext n; change (2 : ℝ)⁻¹ ^ n * ((2 : ℝ) ^ n * (u : lp (fun _ : ℕ ↦ ℝ) ⊤) n) = _
    rw [← mul_assoc, ← mul_pow]; norm_num
  continuous_toFun := continuous_hilbertCubeToLp.subtype_mk _
  continuous_invFun := continuous_pi fun n ↦ (continuous_const.mul
    ((lp.lipschitzWith_one_eval ⊤ n).continuous.comp continuous_subtypeVal)).subtype_mk _

/-- Forward evaluation of `hilbertCubeToLpHomeomorph`. -/
@[simp, grind =] theorem hilbertCubeToLpHomeomorph_apply (z : ℕ → Icc (0 : ℝ) 1) :
    hilbertCubeToLpHomeomorph z = ⟨hilbertCubeToLp z, mem_range_self z⟩ := rfl

/-- Real coordinate evaluation of `hilbertCubeToLpHomeomorph.symm`. -/
@[simp, grind =] theorem coe_hilbertCubeToLpHomeomorph_symm_apply (u : hilbertCubeLpSet) (n : ℕ) :
    (hilbertCubeToLpHomeomorph.symm u n : ℝ) = (2 : ℝ) ^ n * (u : lp (fun _ : ℕ ↦ ℝ) ⊤) n := rfl

private lemma dist_hilbertCubeToLpHomeomorph_le_two_inv_pow {z : ℕ → Icc (0 : ℝ) 1}
    {u : hilbertCubeLpSet} {N : ℕ} (h : ∀ m < N, z m = hilbertCubeToLpHomeomorph.symm u m) :
    dist (hilbertCubeToLpHomeomorph z) u ≤ (2 : ℝ)⁻¹ ^ N := by
  rw [Subtype.dist_eq, dist_eq_norm]; refine lp.norm_le_of_forall_le (by positivity) fun m ↦ ?_
  have hz : (hilbertCubeToLpHomeomorph z : lp (fun _ : ℕ ↦ ℝ) ⊤) m = (2 : ℝ)⁻¹ ^ m * z m := rfl
  have hum : (u : lp (fun _ : ℕ ↦ ℝ) ⊤) m = (2 : ℝ)⁻¹ ^ m * (hilbertCubeToLpHomeomorph.symm u m) :=
    (congr_arg (fun v : hilbertCubeLpSet ↦ (v : lp (fun _ : ℕ ↦ ℝ) ⊤) m)
      (hilbertCubeToLpHomeomorph.apply_symm_apply u)).symm
  rw [FunLike.coe_sub, Pi.sub_apply, Real.norm_eq_abs, hz, hum, ← mul_sub, abs_mul,
    abs_of_nonneg (by positivity)]; by_cases hm : m < N
  · rw [h m hm, sub_self, abs_zero, mul_zero]; positivity
  · push Not at hm; exact (mul_le_mul (pow_le_pow_of_le_one (by norm_num) (by norm_num) hm)
      (abs_sub_le_one_of_mem_Icc (z m).property (hilbertCubeToLpHomeomorph.symm u m).property)
          (abs_nonneg _)
      (by positivity)).trans_eq (mul_one _)

/-- The subset `hilbertCubeLpSet` is compact in $\ell^\infty(\mathbb{N})$. -/
theorem isCompact_hilbertCubeLpSet : IsCompact hilbertCubeLpSet :=
  isCompact_range continuous_hilbertCubeToLp

/-- The subset `hilbertCubeLpSet` is closed in $\ell^\infty(\mathbb{N})$. -/
theorem isClosed_hilbertCubeLpSet : IsClosed hilbertCubeLpSet := isCompact_hilbertCubeLpSet.isClosed

namespace Topology

/-- Compact space instance on `hilbertCubeLpSet`. -/
instance instCompactSpaceHilbertCubeLpSet : CompactSpace hilbertCubeLpSet :=
  isCompact_iff_compactSpace.mp isCompact_hilbertCubeLpSet

end Topology

/-- The subset `hilbertCubeLpSet` is convex over $\mathbb{R}$ in $\ell^\infty(\mathbb{N})$. -/
theorem convex_hilbertCubeLpSet : Convex ℝ hilbertCubeLpSet := by
  intro u hu v hv a b ha hb hab; rw [mem_hilbertCubeLpSet_iff_forall_coord] at hu hv ⊢; intro n
  rw [FunLike.coe_add, Pi.add_apply, FunLike.coe_smul, FunLike.coe_smul, Pi.smul_apply,
    Pi.smul_apply, smul_eq_mul, smul_eq_mul]
  exact ⟨add_nonneg (mul_nonneg ha (hu n).1) (mul_nonneg hb (hv n).1),
    (add_le_add (mul_le_mul_of_nonneg_left (hu n).2 ha)
      (mul_le_mul_of_nonneg_left (hv n).2 hb)).trans_eq (by rw [← add_mul, hab, one_mul])⟩

/-- `hilbertCubeLpSet` is closed under finite convex combinations $\sum_{a \in s} w_a y_a$. -/
theorem sum_smul_mem_hilbertCubeLpSet {ι : Type*} {s : Finset ι} {w : ι → ℝ}
    {y : ι → lp (fun _ : ℕ ↦ ℝ) ⊤} (hw0 : ∀ a ∈ s, 0 ≤ w a) (hw1 : ∑ a ∈ s, w a = 1)
    (hy : ∀ a ∈ s, y a ∈ hilbertCubeLpSet) : (∑ a ∈ s, w a • y a) ∈ hilbertCubeLpSet :=
  convex_hilbertCubeLpSet.sum_mem hw0 hw1 hy

/-- `hilbertCubeLpSet` is closed under positive-weight finite centers of mass. -/
theorem centerMass_mem_hilbertCubeLpSet {ι : Type*} {s : Finset ι} {w : ι → ℝ}
    {y : ι → lp (fun _ : ℕ ↦ ℝ) ⊤} (hw0 : ∀ a ∈ s, 0 ≤ w a) (hw_pos : 0 < ∑ a ∈ s, w a)
    (hy : ∀ a ∈ s, y a ∈ hilbertCubeLpSet) : s.centerMass w y ∈ hilbertCubeLpSet :=
  convex_hilbertCubeLpSet.centerMass_mem hw0 hw_pos hy

/-- The zero vector belongs to `hilbertCubeLpSet`. -/
@[simp] theorem zero_mem_hilbertCubeLpSet : (0 : lp (fun _ : ℕ ↦ ℝ) ⊤) ∈ hilbertCubeLpSet :=
  mem_hilbertCubeLpSet_iff_forall_coord.mpr fun _ ↦ ⟨le_rfl, by positivity⟩

/-- Positive non-vacuity witness: `hilbertCubeLpSet` is nonempty in $\ell^\infty(\mathbb{N})$. -/
theorem exists_mem_hilbertCubeLpSet : ∃ u, u ∈ hilbertCubeLpSet := ⟨0, zero_mem_hilbertCubeLpSet⟩

/-- Negative non-vacuity witness: $\ell^\infty(\mathbb{N})$ contains elements outside $Q_\infty$. -/
theorem exists_notMem_hilbertCubeLpSet : ∃ u : lp (fun _ : ℕ ↦ ℝ) ⊤, u ∉ hilbertCubeLpSet := by
  refine ⟨⟨fun _ ↦ -1, memℓp_infty ⟨1, by rintro _ ⟨_, rfl⟩; simp⟩⟩, fun hu ↦ ?_⟩
  have h0 := (mem_hilbertCubeLpSet_iff_forall_coord.mp hu 0).1; change (0 : ℝ) ≤ -1 at h0; linarith

namespace Topology

/-- Canonical `Nontrivial` instance on `hilbertCubeLpSet`. -/
instance instNontrivialHilbertCubeLpSet : Nontrivial hilbertCubeLpSet := by
  refine ⟨⟨⟨0, zero_mem_hilbertCubeLpSet⟩,
    hilbertCubeToLpHomeomorph (fun _ ↦ ⟨1, zero_le_one, le_rfl⟩), fun h ↦ ?_⟩⟩
  have h0 := congr_arg (fun u : hilbertCubeLpSet ↦ (u : lp (fun _ : ℕ ↦ ℝ) ⊤) 0) h; simp at h0

end Topology

/-- `hilbertCubeLpSet` is a complete metric space. -/
theorem completeSpace_hilbertCubeLpSet : CompleteSpace hilbertCubeLpSet := inferInstance

/-- For every topological space $X$, `X →ᵇ hilbertCubeLpSet` is a complete metric space. -/
theorem completeSpace_bcf_hilbertCubeLpSet (X : Type*) [TopologicalSpace X] :
    CompleteSpace (X →ᵇ hilbertCubeLpSet) := inferInstance

/-- For every topological space $X$, `X →ᵇ hilbertCubeLpSet` is a Baire space. -/
theorem baireSpace_bcf_hilbertCubeLpSet (X : Type*) [TopologicalSpace X] :
    BaireSpace (X →ᵇ hilbertCubeLpSet) := inferInstance
end HilbertCubeLpRealization

section HurewiczBaireFamilies
/-- Baire family $\mathcal{D}_n$: range closure covered at mesh $< (n+1)^{-1}$, ply $\le k+1$. -/
def hurewiczDimDenseSet (X : Type*) [TopologicalSpace X] (k n : ℕ) : Set (X →ᵇ hilbertCubeLpSet) :=
  {f : X →ᵇ hilbertCubeLpSet | ∃ (m : ℕ) (W : Fin m → Set hilbertCubeLpSet), (∀ i, IsOpen (W i)) ∧
    (∀ i, ∀ x ∈ W i, ∀ y ∈ W i, dist x y < ((n : ℝ) + 1)⁻¹) ∧ closure (range f) ⊆ ⋃ i, W i ∧
    ∀ z : hilbertCubeLpSet, {i : Fin m | z ∈ W i}.ncard ≤ k + 1}

/-- Definitional formula for `hurewiczDimDenseSet`. -/
theorem hurewiczDimDenseSet_def (X : Type*) [TopologicalSpace X] (k n : ℕ) :
    hurewiczDimDenseSet X k n = {f : X →ᵇ hilbertCubeLpSet |
      ∃ (m : ℕ) (W : Fin m → Set hilbertCubeLpSet), (∀ i, IsOpen (W i)) ∧
        (∀ i, ∀ x ∈ W i, ∀ y ∈ W i, dist x y < ((n : ℝ) + 1)⁻¹) ∧ closure (range f) ⊆ ⋃ i, W i ∧
        ∀ z : hilbertCubeLpSet, {i : Fin m | z ∈ W i}.ncard ≤ k + 1} := rfl

/-- Membership characterization of `hurewiczDimDenseSet`. -/
@[grind =] theorem mem_hurewiczDimDenseSet_iff {X : Type*} [TopologicalSpace X] {k n : ℕ}
    {f : X →ᵇ hilbertCubeLpSet} : f ∈ hurewiczDimDenseSet X k n ↔
      ∃ (m : ℕ) (W : Fin m → Set hilbertCubeLpSet), (∀ i, IsOpen (W i)) ∧
        (∀ i, ∀ x ∈ W i, ∀ y ∈ W i, dist x y < ((n : ℝ) + 1)⁻¹) ∧ closure (range f) ⊆ ⋃ i, W i ∧
        ∀ z : hilbertCubeLpSet, {i : Fin m | z ∈ W i}.ncard ≤ k + 1 := Iff.rfl

/-- Baire family $\mathcal{S}_{B_1, B_2}$ of maps separating $B_1$ and $B_2^c$ in closure. -/
def hurewiczSepDenseSet (X : Type*) [TopologicalSpace X] (B₁ B₂ : Set X) :
    Set (X →ᵇ hilbertCubeLpSet) := {f | Disjoint (closure (f '' B₁)) (closure (f '' B₂ᶜ))}

/-- Definitional formula for `hurewiczSepDenseSet`. -/
theorem hurewiczSepDenseSet_def (X : Type*) [TopologicalSpace X] (B₁ B₂ : Set X) :
    hurewiczSepDenseSet X B₁ B₂ =
      {f : X →ᵇ hilbertCubeLpSet | Disjoint (closure (f '' B₁)) (closure (f '' B₂ᶜ))} := rfl

/-- Membership characterization of `hurewiczSepDenseSet`. -/
@[simp, grind =] theorem mem_hurewiczSepDenseSet_iff {X : Type*} [TopologicalSpace X]
    {B₁ B₂ : Set X} {f : X →ᵇ hilbertCubeLpSet} :
    f ∈ hurewiczSepDenseSet X B₁ B₂ ↔ Disjoint (closure (f '' B₁)) (closure (f '' B₂ᶜ)) := Iff.rfl

private lemma exists_pos_forall_le_infDist_of_disjoint {K F : Set hilbertCubeLpSet}
    (hK : IsClosed K) (hF : IsClosed F) (hKF : Disjoint K F) (hKne : K.Nonempty)
    (hFne : F.Nonempty) : ∃ δ > 0, ∀ z ∈ K, δ ≤ Metric.infDist z F := by
  obtain ⟨z₀, hz₀, hmin⟩ :=
    hK.isCompact.exists_isMinOn hKne (Metric.continuous_infDist_pt F).continuousOn
  exact ⟨Metric.infDist z₀ F,
    (hF.notMem_iff_infDist_pos hFne).mp (Set.disjoint_left.mp hKF hz₀), fun z hz ↦ hmin hz⟩

/-- Every dimension set `hurewiczDimDenseSet X k n` is open in `X →ᵇ hilbertCubeLpSet`. -/
theorem isOpen_hurewiczDimDenseSet (X : Type*) [TopologicalSpace X] (k n : ℕ) :
    IsOpen (hurewiczDimDenseSet X k n) := by
  rw [Metric.isOpen_iff]; rintro f ⟨m, W, hWo, hWdiam, hcov, hWcard⟩
  let U : Set hilbertCubeLpSet := ⋃ i, W i; rcases isEmpty_or_nonempty X with hX | hX
  · refine ⟨1, zero_lt_one, fun g _ ↦ ⟨m, W, hWo, hWdiam, ?_, hWcard⟩⟩
    rw [show range g = ∅ from eq_empty_of_forall_notMem fun _ ⟨x, _⟩ ↦ hX.false x]; simp
  · rcases Uᶜ.eq_empty_or_nonempty with hUc_emp | hUc_ne
    · refine ⟨1, zero_lt_one, fun g _ ↦ ⟨m, W, hWo, hWdiam, ?_, hWcard⟩⟩
      change closure (range g) ⊆ U; rw [compl_empty_iff.mp hUc_emp]; exact subset_univ _
    · obtain ⟨δ, hδ, hmin⟩ := exists_pos_forall_le_infDist_of_disjoint isClosed_closure
        (isOpen_iUnion hWo).isClosed_compl (disjoint_compl_right_iff_subset.mpr hcov)
        (range_nonempty f).closure hUc_ne
      refine ⟨δ / 2, half_pos hδ, fun g hg ↦ ⟨m, W, hWo, hWdiam, ?_, hWcard⟩⟩
      have hdgf : dist g f < δ / 2 := Metric.mem_ball.mp hg
      have hFU : {w | δ / 2 ≤ Metric.infDist w Uᶜ} ⊆ U := fun w hw ↦ by
        by_contra hwU; linarith [Metric.infDist_zero_of_mem (mem_compl hwU),
          show δ / 2 ≤ Metric.infDist w Uᶜ from hw]
      refine (closure_minimal ?_ (isClosed_le continuous_const
        (Metric.continuous_infDist_pt Uᶜ))).trans hFU; rintro _ ⟨x, rfl⟩
      have hfx := hmin (f x) (subset_closure (mem_range_self x))
      have hlip := Metric.infDist_le_infDist_add_dist (x := f x) (y := g x) (s := Uᶜ)
      have hdpt : dist (f x) (g x) < δ / 2 := by
        rw [dist_comm]; exact (BoundedContinuousFunction.dist_coe_le_dist x).trans_lt hdgf
      change δ / 2 ≤ Metric.infDist (g x) Uᶜ; linarith

/-- Every separation set `hurewiczSepDenseSet X B₁ B₂` is open in `X →ᵇ hilbertCubeLpSet`. -/
theorem isOpen_hurewiczSepDenseSet (X : Type*) [TopologicalSpace X] (B₁ B₂ : Set X) :
    IsOpen (hurewiczSepDenseSet X B₁ B₂) := by
  rw [Metric.isOpen_iff]; intro f hf; rw [mem_hurewiczSepDenseSet_iff] at hf
  rcases B₁.eq_empty_or_nonempty with rfl | hB₁
  · exact ⟨1, zero_lt_one, fun _ _ ↦ by simp [mem_hurewiczSepDenseSet_iff]⟩
  · rcases B₂ᶜ.eq_empty_or_nonempty with hB₂_emp | hB₂
    · exact ⟨1, zero_lt_one, fun _ _ ↦ by simp [mem_hurewiczSepDenseSet_iff, hB₂_emp]⟩
    · let K₁ := closure (f '' B₁); let K₂ := closure (f '' B₂ᶜ)
      obtain ⟨δ, hδ, hmin⟩ := exists_pos_forall_le_infDist_of_disjoint isClosed_closure
        isClosed_closure hf (hB₁.image f).closure (hB₂.image f).closure
      refine ⟨δ / 3, by positivity, fun g hg ↦ ?_⟩
      have hdgf : dist g f < δ / 3 := Metric.mem_ball.mp hg
      have hsub (S : Set X) :
          closure (g '' S) ⊆ {w | Metric.infDist w (closure (f '' S)) ≤ δ / 3} :=
        closure_minimal
          (by
            rintro _ ⟨x, hx, rfl⟩
            exact (Metric.infDist_le_dist_of_mem (subset_closure (mem_image_of_mem f hx))).trans
              ((BoundedContinuousFunction.dist_coe_le_dist x).trans hdgf.le))
          (isClosed_le (Metric.continuous_infDist_pt _) continuous_const)
      rw [mem_hurewiczSepDenseSet_iff]
      refine Disjoint.mono (hsub B₁) (hsub B₂ᶜ) (Set.disjoint_left.mpr fun w hw₁ hw₂ ↦ ?_)
      obtain ⟨u, huK₁, hwu⟩ := isClosed_closure.isCompact.exists_infDist_eq_dist (K₁.nonempty_of_mem
        (subset_closure (mem_image_of_mem f hB₁.some_mem))) w
      obtain ⟨v, hvK₂, hwv⟩ := isClosed_closure.isCompact.exists_infDist_eq_dist (K₂.nonempty_of_mem
        (subset_closure (mem_image_of_mem f hB₂.some_mem))) w
      have huv : δ ≤ dist u v := (hmin u huK₁).trans (Metric.infDist_le_dist_of_mem hvK₂)
      have htri : dist u v ≤ dist w u + dist w v := by rw [dist_comm w u]; exact dist_triangle u w v
      change Metric.infDist w K₁ ≤ δ / 3 at hw₁; change Metric.infDist w K₂ ≤ δ / 3 at hw₂; linarith

/-- On normal $X$, `hurewiczSepDenseSet X B₁ B₂` is dense if `IsOpen B₂` and `closure B₁ ⊆ B₂`. -/
theorem dense_hurewiczSepDenseSet {X : Type*} [TopologicalSpace X] [NormalSpace X]
    {B₁ B₂ : Set X} (hB₂ : IsOpen B₂) (hsub : closure B₁ ⊆ B₂) :
    Dense (hurewiczSepDenseSet X B₁ B₂) := by
  rw [Metric.dense_iff]; intro f η hη
  obtain ⟨ψ, hψ0, hψ1, hψIcc⟩ := exists_continuous_zero_one_of_isClosed isClosed_closure
    hB₂.isClosed_compl (disjoint_compl_right_iff_subset.mpr hsub)
  obtain ⟨N, hN⟩ := exists_two_inv_pow_lt (half_pos hη)
  let z_g : X → (ℕ → Icc (0 : ℝ) 1) := fun x m ↦
    if m = N then ⟨ψ x, hψIcc x⟩ else hilbertCubeToLpHomeomorph.symm (f x) m
  have hz_cont : Continuous z_g := continuous_pi fun m ↦ by
    dsimp only [z_g]; split_ifs
    · exact ψ.continuous.subtype_mk hψIcc
    · exact (continuous_apply m).comp (hilbertCubeToLpHomeomorph.symm.continuous.comp f.continuous)
  let g : X →ᵇ hilbertCubeLpSet := bcfOfContinuousToHilbertCube
    (fun x ↦ hilbertCubeToLpHomeomorph (z_g x)) (hilbertCubeToLpHomeomorph.continuous.comp hz_cont)
  have hg_dist : dist g f < η := ((BoundedContinuousFunction.dist_le (half_pos hη).le).mpr fun x ↦
    (dist_hilbertCubeToLpHomeomorph_le_two_inv_pow fun m hm ↦ by simp [z_g, hm.ne]).trans
      hN.le).trans_lt (half_lt_self hη)
  refine ⟨g, Metric.mem_ball'.mpr (by rwa [dist_comm]), ?_⟩; rw [mem_hurewiczSepDenseSet_iff]
  let πN : hilbertCubeLpSet → ℝ := fun u ↦ (u : lp (fun _ : ℕ ↦ ℝ) ⊤) N
  have hπN_cont : Continuous πN :=
    (lp.lipschitzWith_one_eval ⊤ N).continuous.comp continuous_subtypeVal
  have hcl0 : closure (g '' B₁) ⊆ {u | πN u = 0} := closure_minimal
    (by rintro _ ⟨x, hx, rfl⟩
        simp [πN, g, z_g, bcfOfContinuousToHilbertCube_apply, hψ0 (subset_closure hx)])
    (isClosed_eq hπN_cont continuous_const)
  have hcl1 : closure (g '' B₂ᶜ) ⊆ {u | πN u = (2 : ℝ)⁻¹ ^ N} := closure_minimal
    (by rintro _ ⟨x, hx, rfl⟩; simp [πN, g, z_g, bcfOfContinuousToHilbertCube_apply, hψ1 hx])
    (isClosed_eq hπN_cont continuous_const)
  refine Disjoint.mono hcl0 hcl1 (Set.disjoint_left.mpr fun u hu0 hu1 ↦ ?_)
  have hpos : (0 : ℝ) < (2 : ℝ)⁻¹ ^ N := by positivity
  rw [mem_ofPred_eq] at hu0 hu1; linarith

private lemma isCompact_and_hasCoveringDimLE_convexHull_range
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {d : ℕ} {v : Fin (d + 1) → E}
    (hv : AffineIndependent ℝ v) :
    IsCompact (convexHull ℝ (range v)) ∧ HasCoveringDimLE (convexHull ℝ (range v)) d := by
  let Δ : Set (Fin (d + 1) → ℝ) := (⋂ i : Fin (d + 1), {w | 0 ≤ w i}) ∩ {w | ∑ i, w i = 1}
  have hΔ_cl : IsClosed Δ :=
    (isClosed_iInter fun i ↦ isClosed_le continuous_const (continuous_apply i)).inter
      (isClosed_eq (continuous_finsetSum _ fun i _ ↦ continuous_apply i) continuous_const)
  have : CompactSpace Δ := isCompact_iff_compactSpace.mp (isCompact_Icc.of_isClosed_subset hΔ_cl
    fun _ ⟨hw0, hw1⟩ ↦ ⟨fun i ↦ mem_iInter.mp hw0 i, fun i ↦ (Finset.single_le_sum
      (fun j _ ↦ mem_iInter.mp hw0 j) (Finset.mem_univ i)).trans_eq hw1⟩)
  have hproj_inj : Function.Injective (fun w : Δ ↦ fun i : Fin d ↦ w.val i.succ) := fun w₁ w₂ h ↦
    Subtype.ext <| funext <| Fin.cases (by
      have h1 : ∑ i, w₁.val i = 1 := w₁.property.2; have h2 : ∑ i, w₂.val i = 1 := w₂.property.2
      rw [Fin.sum_univ_succ] at h1 h2
      have htail : ∑ i : Fin d, w₁.val i.succ = ∑ i : Fin d, w₂.val i.succ :=
        Finset.sum_congr rfl fun i _ ↦ congr_fun h i
      linarith) (congr_fun h)
  have hΔ_dim : HasCoveringDimLE Δ d := ((continuous_pi fun i : Fin d ↦
    (continuous_apply i.succ).comp continuous_subtypeVal).isClosedEmbedding
      hproj_inj).hasCoveringDimLE (hasCoveringDimLE_pi_real d)
  let φ : Δ → E := fun w ↦ ∑ i : Fin (d + 1), w.val i • v i
  have hφ_cont : Continuous φ := continuous_finsetSum _ fun i _ ↦
    ((continuous_apply i).comp continuous_subtypeVal).smul continuous_const
  have hφ_range : range φ = convexHull ℝ (range v) := Subset.antisymm (by
    rintro _ ⟨w, rfl⟩; exact mem_convexHull_of_exists_fintype w.val v
      (fun i ↦ mem_iInter.mp w.property.1 i) w.property.2
          (fun i ↦ mem_range_self i) rfl) fun x hx ↦ by
    rw [convexHull_range_eq_exists_affineCombination] at hx
    rcases hx with ⟨s, w, hw0, hw1, rfl⟩; classical
    let w' : Fin (d + 1) → ℝ := fun i ↦ if i ∈ s then w i else 0
    have hw'0 : w' ∈ ⋂ i, {u : Fin (d + 1) → ℝ | 0 ≤ u i} := mem_iInter.mpr fun i ↦ by
      dsimp [w']; split_ifs with hi; exacts [hw0 i hi, le_rfl]
    have hw'1 : ∑ i : Fin (d + 1), w' i = 1 := by
      simpa [w', Finset.sum_ite, Finset.filter_mem_eq_inter] using hw1
    refine ⟨⟨w', hw'0, hw'1⟩, ?_⟩
    rw [Finset.affineCombination_eq_linear_combination s v w hw1]; simp [φ, w', ite_smul]
  rw [affineIndependent_iff_of_fintype] at hv
  have hφ_inj : Function.Injective φ := fun w₁ w₂ heq ↦ Subtype.ext <| funext fun i ↦ by
    have hsum0 : ∑ j : Fin (d + 1), (w₁.val j - w₂.val j) = 0 := by
      have h1 : ∑ j, w₁.val j = 1 := w₁.property.2; have h2 : ∑ j, w₂.val j = 1 := w₂.property.2
      simp [Finset.sum_sub_distrib, h1, h2]
    have hcomb0 : Finset.univ.weightedVSub v (fun j ↦ w₁.val j - w₂.val j) = 0 := by
      rw [Finset.weightedVSub_eq_weightedVSubOfPoint_of_sum_eq_zero _ _ _ hsum0 (0 : E),
        Finset.weightedVSubOfPoint_apply]
      simpa [φ, sub_smul, Finset.sum_sub_distrib, sub_eq_zero] using heq
    exact sub_eq_zero.mp (hv _ hsum0 hcomb0 i)
  let e : Δ ≃ₜ convexHull ℝ (range v) :=
    (hφ_cont.isClosedEmbedding hφ_inj).isEmbedding.toHomeomorph.trans (Homeomorph.setCongr hφ_range)
  exact ⟨hφ_range ▸ isCompact_range hφ_cont, (e.hasCoveringDimLE d).mp hΔ_dim⟩

private lemma isCompact_and_hasCoveringDimLE_skeleton
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {r k : ℕ} {y : Fin r → E}
    (hy_aff : ∀ S : Finset (Fin r), S.card ≤ k + 1 → AffineIndependent ℝ (fun a : S ↦ y a.val)) :
    IsCompact (⋃ S : {S : Finset (Fin r) // S.card ≤ k + 1},
      convexHull ℝ (y '' (S.val : Set (Fin r)))) ∧
      HasCoveringDimLE (⋃ S : {S : Finset (Fin r) // S.card ≤ k + 1},
        convexHull ℝ (y '' (S.val : Set (Fin r)))) k := by
  let C : {S : Finset (Fin r) // S.card ≤ k + 1} → Set E := fun S ↦ convexHull ℝ (y '' S.val)
  let K : Set E := ⋃ S, C S
  have hC : ∀ S, IsCompact (C S) ∧ HasCoveringDimLE (C S) k := fun ⟨S, hS⟩ ↦ by
    rcases S.eq_empty_or_nonempty with rfl | hSne
    · have : IsEmpty (C ⟨∅, hS⟩) := by simp [C]
      exact ⟨by simp [C], hasCoveringDimLT_of_isEmpty _ _⟩
    · have hpos : 0 < S.card := Finset.card_pos.mpr hSne; let d : ℕ := S.card - 1
      let eqv : Fin (d + 1) ≃ S := (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe]; omega)).symm
      have hv_aff : AffineIndependent ℝ (fun j : Fin (d + 1) ↦ y (eqv j).val) :=
        (affineIndependent_equiv eqv).mpr (hy_aff S hS)
      have hrng : range (fun j : Fin (d + 1) ↦ y (eqv j).val) = y '' (S : Set (Fin r)) := by
        ext u; simp only [mem_range, mem_image, Finset.mem_coe]
        exact ⟨fun ⟨j, hj⟩ ↦ ⟨(eqv j).val, (eqv j).property, hj⟩,
          fun ⟨a, ha, hau⟩ ↦ ⟨eqv.symm ⟨a, ha⟩, by simp [hau]⟩⟩
      obtain ⟨hcomp, hdim⟩ := isCompact_and_hasCoveringDimLE_convexHull_range hv_aff
      rw [hrng] at hcomp hdim; exact ⟨hcomp, hdim.mono (by omega)⟩
  let F : {S : Finset (Fin r) // S.card ≤ k + 1} → Set K := fun S ↦ (Subtype.val : K → E) ⁻¹' C S
  have hF_cov : (⋃ S, F S) = univ := eq_univ_of_forall fun ⟨_, hu⟩ ↦
    let ⟨S, huS⟩ := mem_iUnion.mp hu; mem_iUnion.mpr ⟨S, huS⟩
  exact ⟨isCompact_iUnion fun S ↦ (hC S).1, hasCoveringDimLE_of_finite_closed_cover
    (fun S ↦ (hC S).1.isClosed.preimage continuous_subtypeVal) hF_cov fun S ↦
      ((Set.subtypePreimageHomeomorph (subset_iUnion C S)).hasCoveringDimLE k).mpr (hC S).2⟩

private lemma mem_hurewiczDimDenseSet_of_subset_compact_hasCoveringDimLE
    {X : Type*} [TopologicalSpace X] {k : ℕ} (n : ℕ) {g : X →ᵇ hilbertCubeLpSet}
    {K : Set hilbertCubeLpSet} (hK : IsCompact K) (hK_dim : HasCoveringDimLE K k)
    (hrng : range g ⊆ K) : g ∈ hurewiczDimDenseSet X k n := by
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let δ : ℝ := ((n : ℝ) + 1)⁻¹ / 3; have hδ : 0 < δ := by dsimp [δ]; positivity
  obtain ⟨m, U₀, hU₀_open, hU₀_cov, hU₀_card, hU₀_dist⟩ :=
    Metric.hasCoveringDimLE_iff_forall_pos_exists_isOpen_cover.mp hK_dim δ hδ
  obtain ⟨V₀, -, -, hV₀_cov, -, hV₀_cl⟩ :=
    exists_pointFinite_open_closure_subset hU₀_open (pointFinite_of_finite U₀) hU₀_cov
  let C : Fin m → Set hilbertCubeLpSet :=
    fun i ↦ (Subtype.val : K → hilbertCubeLpSet) '' closure (V₀ i)
  have hC_cov : K ⊆ ⋃ i, C i := fun z hz ↦
    let ⟨i, hzi⟩ := mem_iUnion.mp (hV₀_cov ▸ mem_univ (⟨z, hz⟩ : K))
    mem_iUnion.mpr ⟨i, ⟨z, hz⟩, subset_closure hzi, rfl⟩
  have hC_card : ∀ z : hilbertCubeLpSet, {i : Fin m | z ∈ C i}.ncard ≤ k + 1 := fun z ↦ by
    by_cases hz : z ∈ K
    · refine (Set.ncard_le_ncard (t := {i : Fin m | (⟨z, hz⟩ : K) ∈ U₀ i}) fun i hi ↦ ?_).trans
        (hU₀_card ⟨z, hz⟩); rcases hi with ⟨⟨_, _⟩, hcl, rfl⟩; exact hV₀_cl i hcl
    · have hemp : {i : Fin m | z ∈ C i} = ∅ := eq_empty_of_forall_notMem fun i ⟨w, _, hwz⟩ ↦
        hz (hwz ▸ w.property)
      rw [hemp, Set.ncard_empty]; omega
  let U : Fin m → Set hilbertCubeLpSet := fun i ↦ ⋃ x ∈ C i, Metric.ball x δ
  have hU_dist : ∀ i, ∀ u ∈ U i, ∀ v ∈ U i, dist u v < ((n : ℝ) + 1)⁻¹ := fun i u hu v hv ↦ by
    rcases mem_iUnion₂.mp hu with ⟨_, ⟨x', hx'cl, rfl⟩, hux⟩
    rcases mem_iUnion₂.mp hv with ⟨_, ⟨y', hy'cl, rfl⟩, hvy⟩
    have hxy : dist x'.val y'.val < δ := hU₀_dist i x' (hV₀_cl i hx'cl) y' (hV₀_cl i hy'cl)
    have hux' : dist u x'.val < δ := Metric.mem_ball.mp hux
    have hvy'' : dist y'.val v < δ := by rw [dist_comm]; exact Metric.mem_ball.mp hvy
    have h3δ : 3 * δ = ((n : ℝ) + 1)⁻¹ := by dsimp [δ]; ring
    linarith [dist_triangle u x'.val v, dist_triangle x'.val y'.val v]
  obtain ⟨W, hWo, hCW, hWU, -, hWcard⟩ := exists_open_swelling_of_isClosed
    (fun i ↦ hK.isClosed.isClosedEmbedding_subtypeVal.isClosedMap _ isClosed_closure)
    (fun _ ↦ isOpen_biUnion fun _ _ ↦ Metric.isOpen_ball)
    (fun _ _ hx ↦ mem_biUnion hx (Metric.mem_ball_self hδ)) hC_card
  exact ⟨m, W, hWo, fun i u hu v hv ↦ hU_dist i u (hWU i (subset_closure hu))
    v (hWU i (subset_closure hv)),
    (closure_minimal hrng hK.isClosed).trans (hC_cov.trans (iUnion_mono hCW)), hWcard⟩

private lemma exists_momentCurve_perturbation_hilbertCubeLpSet {r k : ℕ}
    (e : Fin r → hilbertCubeLpSet) {δ : ℝ} (hδ : 0 < δ) :
    ∃ y : Fin r → hilbertCubeLpSet, (∀ a, dist (y a) (e a) < δ) ∧
      ∀ S : Finset (Fin r), S.card ≤ k + 1 →
        AffineIndependent ℝ (fun a : S ↦ (y a.val : lp (fun _ : ℕ ↦ ℝ) ⊤)) := by
  obtain ⟨N, hN_lt⟩ := exists_two_inv_pow_lt hδ
  let t : Fin r → ℝ := fun a ↦ (a.val + 1 : ℝ) / (r + 1 : ℝ)
  have ht_Icc : ∀ a : Fin r, t a ∈ Icc (0 : ℝ) 1 := fun a ↦ ⟨by positivity,
    (div_le_one (by positivity)).mpr (by exact_mod_cast (Nat.succ_le_of_lt a.isLt).trans r.le_succ)⟩
  have ht_inj : Function.Injective t := fun a₁ a₂ h ↦ Fin.ext <| Nat.cast_injective (R := ℝ) <| by
    have h1 := (div_left_inj₀ (by positivity : (r + 1 : ℝ) ≠ 0)).mp h; linarith
  let q (a : Fin r) := EuclideanSpace.momentCurve (2 * k + 1) (t a)
  have hq_gp := EuclideanSpace.inGeneralPosition_momentCurve (d := 2 * k + 1) ht_inj
  let z_y : Fin r → (ℕ → Icc (0 : ℝ) 1) := fun a m ↦ if hm : N ≤ m ∧ m < N + (2 * k + 1) then
      ⟨q a ⟨m - N, by omega⟩, EuclideanSpace.momentCurve_apply_mem_Icc (ht_Icc a) _⟩
    else hilbertCubeToLpHomeomorph.symm (e a) m
  let y : Fin r → hilbertCubeLpSet := fun a ↦ hilbertCubeToLpHomeomorph (z_y a)
  refine ⟨y, fun a ↦ (dist_hilbertCubeToLpHomeomorph_le_two_inv_pow fun m hm ↦ by
    have hnot : ¬ (N ≤ m ∧ m < N + (2 * k + 1)) := fun h ↦ hm.not_ge h.1
    simp [z_y, hnot]).trans_lt hN_lt, fun S hS ↦ ?_⟩
  have hqS := hq_gp.affineIndependent (by omega : S.card ≤ (2 * k + 1) + 1)
  rw [affineIndependent_iff_of_fintype] at hqS ⊢; intro w hw0 hcomb
  rw [Finset.weightedVSub_eq_weightedVSubOfPoint_of_sum_eq_zero _ _ _ hw0 0,
    Finset.weightedVSubOfPoint_apply] at hcomb
  simp_rw [vsub_eq_sub, sub_zero] at hcomb; refine hqS w hw0 ?_
  rw [Finset.weightedVSub_eq_weightedVSubOfPoint_of_sum_eq_zero _ _ _ hw0 0,
    Finset.weightedVSubOfPoint_apply]; simp_rw [vsub_eq_sub, sub_zero]; ext j
  have hj_eval : ∑ a : S, (w a • (y a.val : lp (fun _ : ℕ ↦ ℝ) ⊤)) (N + j.val) = 0 := by
    have h0 := congr_arg (fun u : lp (fun _ : ℕ ↦ ℝ) ⊤ ↦ u (N + j.val)) hcomb
    rwa [FunLike.coe_sum, Finset.sum_apply, FunLike.coe_zero, Pi.zero_apply] at h0
  have hterm : ∀ a : S, (w a • (y a.val : lp (fun _ : ℕ ↦ ℝ) ⊤)) (N + j.val) =
      (2 : ℝ)⁻¹ ^ (N + j.val) * (w a * q a.val j) := fun a ↦ by
    have hm : N ≤ N + j.val ∧ N + j.val < N + (2 * k + 1) := ⟨Nat.le_add_right N j.val, by omega⟩
    have hya : (y a.val : lp (fun _ : ℕ ↦ ℝ) ⊤) (N + j.val) =
        (2 : ℝ)⁻¹ ^ (N + j.val) * q a.val ⟨(N + j.val) - N, by omega⟩ := by simp [y, z_y, hm]
    have hidx : (⟨(N + j.val) - N, by omega⟩ : Fin (2 * k + 1)) = j :=
      Fin.ext (Nat.add_sub_cancel_left N j.val)
    rw [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, hya, hidx]; ring
  rw [Finset.sum_congr rfl fun a _ ↦ hterm a, ← Finset.mul_sum] at hj_eval
  simpa [q] using (mul_eq_zero.mp hj_eval).resolve_left (pow_ne_zero _ (by norm_num))

private lemma exists_partition_of_unity {X : Type*} [TopologicalSpace X] [PseudoMetrizableSpace X]
    {r : ℕ} {V : Fin r → Set X} (hVo : ∀ a, IsOpen (V a)) (hVc : (⋃ a, V a) = univ) :
    ∃ φ : Fin r → X → ℝ, (∀ a, Continuous (φ a)) ∧ (∀ a x, 0 ≤ φ a x) ∧
      (∀ x, ∑ a, φ a x = 1) ∧ ∀ a x, x ∉ V a → φ a x = 0 := by
  let _ : PseudoMetricSpace X := TopologicalSpace.pseudoMetrizableSpacePseudoMetric X
  exact ⟨fun a ↦ Metric.openCoverPartition V a,
    fun a ↦ Metric.continuous_openCoverPartition hVo hVc a,
    fun a x ↦ Metric.openCoverPartition_nonneg V a x,
    fun x ↦ Metric.sum_openCoverPartition hVo hVc x,
    fun a x hx ↦ (Metric.openCoverPartition_eq_zero_iff hVo hVc).mpr hx⟩

/-- On pseudometrizable $X$ with `HasCoveringDimLE X k`, `hurewiczDimDenseSet X k n` is dense. -/
theorem dense_hurewiczDimDenseSet {X : Type*} [TopologicalSpace X] [PseudoMetrizableSpace X]
    {k : ℕ} (hdim : HasCoveringDimLE X k) (n : ℕ) : Dense (hurewiczDimDenseSet X k n) := by
  rw [Metric.dense_iff]; intro f η hη; have hη4 : 0 < η / 4 := by positivity
  obtain ⟨t, ht_cov⟩ := isCompact_univ.elim_finite_subcover
    (fun u : hilbertCubeLpSet ↦ Metric.ball u (η / 4)) (fun _ ↦ Metric.isOpen_ball)
    (fun u _ ↦ mem_iUnion.mpr ⟨u, Metric.mem_ball_self hη4⟩)
  let eqv := t.equivFin; let r : ℕ := t.card
  let e : Fin r → hilbertCubeLpSet := fun a ↦ (eqv.symm a).val
  let U : Fin r → Set X := fun a ↦ f ⁻¹' Metric.ball (e a) (η / 4)
  have hU_cov : (⋃ a, U a) = univ := eq_univ_of_forall fun x ↦
    let ⟨u, hu_mem, hfx⟩ := mem_iUnion₂.mp (ht_cov (mem_univ (f x)))
    mem_iUnion.mpr ⟨eqv ⟨u, hu_mem⟩, by simpa [U, e] using hfx⟩
  obtain ⟨V, hV_open, hV_sub, hV_cov, hV_card⟩ :=
    hasCoveringDimLT_iff.mp hdim r U (fun _ ↦ Metric.isOpen_ball.preimage f.continuous) hU_cov
  obtain ⟨φ, hφ_cont, hφ_nonneg, hφ_sum, hφ_zero⟩ := exists_partition_of_unity hV_open hV_cov
  obtain ⟨y, hy_dist, hy_aff⟩ := exists_momentCurve_perturbation_hilbertCubeLpSet (k := k) e hη4
  let y_lp (a : Fin r) : lp (fun _ : ℕ ↦ ℝ) ⊤ := y a; let g_lp (x : X) := ∑ a, φ a x • y_lp a
  have hg_mem : ∀ x, g_lp x ∈ hilbertCubeLpSet := fun x ↦
    sum_smul_mem_hilbertCubeLpSet (fun a _ ↦ hφ_nonneg a x) (hφ_sum x) (fun a _ ↦ (y a).property)
  let g : X →ᵇ hilbertCubeLpSet := bcfOfContinuousToHilbertCube (fun x ↦ ⟨g_lp x, hg_mem x⟩)
    ((continuous_finsetSum _ fun a _ ↦ (hφ_cont a).smul continuous_const).subtype_mk hg_mem)
  have hg_dist : dist g f < η := ((BoundedContinuousFunction.dist_le (half_pos hη).le).mpr
    fun x ↦ by
      rw [Subtype.dist_eq, dist_eq_norm, bcfOfContinuousToHilbertCube_apply, Subtype.coe_mk]
      have hfx : (f x : lp (fun _ : ℕ ↦ ℝ) ⊤) = ∑ a, φ a x • (f x : lp (fun _ : ℕ ↦ ℝ) ⊤) := by
        rw [← Finset.sum_smul, hφ_sum x, one_smul]
      have hsub : g_lp x - (f x : lp (fun _ : ℕ ↦ ℝ) ⊤) =
          ∑ a, φ a x • (y_lp a - (f x : lp (fun _ : ℕ ↦ ℝ) ⊤)) := by
        dsimp only [g_lp]; nth_rw 1 [hfx]; rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun _ _ ↦ (smul_sub _ _ _).symm
      refine (hsub ▸ norm_sum_le _ _).trans ((Finset.sum_le_sum fun a _ ↦ ?_).trans_eq
        (by rw [← Finset.sum_mul, hφ_sum x, one_mul]))
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hφ_nonneg a x)]; by_cases hxV : x ∈ V a
      · refine mul_le_mul_of_nonneg_left ?_ (hφ_nonneg a x); rw [← dist_eq_norm, ← Subtype.dist_eq]
        have h1 := Metric.mem_ball.mp (hV_sub a hxV); have h2 := hy_dist a
        have htri := dist_triangle (y a) (e a) (f x); rw [dist_comm (e a)] at htri; linarith
      · rw [hφ_zero a x hxV, zero_mul, zero_mul]).trans_lt (half_lt_self hη)
  obtain ⟨hK_lp_comp, hK_lp_dim⟩ := isCompact_and_hasCoveringDimLE_skeleton (y := y_lp) hy_aff
  have hK_lp_sub : (⋃ S : {S : Finset (Fin r) // S.card ≤ k + 1},
      convexHull ℝ (y_lp '' (S.val : Set (Fin r)))) ⊆ hilbertCubeLpSet := iUnion_subset fun _ ↦
    convexHull_min (by rintro _ ⟨a, _, rfl⟩; exact (y a).property) convex_hilbertCubeLpSet
  have : CompactSpace _ := isCompact_iff_compactSpace.mp hK_lp_comp
  let homeo := Set.subtypePreimageHomeomorph hK_lp_sub
  have hK_comp : IsCompact _ := isCompact_iff_compactSpace.mpr homeo.symm.compactSpace
  have hK_dim : HasCoveringDimLE _ k := (homeo.hasCoveringDimLE k).mpr hK_lp_dim
  have hg_in_K : range g ⊆ (Subtype.val : hilbertCubeLpSet → lp (fun _ : ℕ ↦ ℝ) ⊤) ⁻¹'
      (⋃ S : {S : Finset (Fin r) // S.card ≤ k + 1},
        convexHull ℝ (y_lp '' (S.val : Set (Fin r)))) := by
    rintro _ ⟨x, rfl⟩; rw [mem_preimage, bcfOfContinuousToHilbertCube_apply, Subtype.coe_mk]
    classical
    let Sx : Finset (Fin r) := Finset.univ.filter fun a ↦ x ∈ V a
    have hSx_card : Sx.card ≤ k + 1 := by
      simpa [Set.ncard_eq_toFinset_card', Sx] using hV_card x
    have hvan : ∀ a ∉ Sx, φ a x = 0 := fun a ha ↦ hφ_zero a x (by simpa [Sx] using ha)
    have hsum1 : ∑ a ∈ Sx, φ a x = 1 :=
      (Finset.sum_subset (Finset.subset_univ Sx) fun a _ ha ↦ hvan a ha).trans (hφ_sum x)
    have hsum_vec : g_lp x = ∑ a ∈ Sx, φ a x • y_lp a :=
      (Finset.sum_subset (Finset.subset_univ Sx) fun a _ ha ↦ by simp [hvan a ha]).symm
    refine mem_iUnion.mpr ⟨⟨Sx, hSx_card⟩, ?_⟩; rw [hsum_vec, ← Sx.centerMass_eq_of_sum_1 _ hsum1]
    exact Sx.centerMass_mem_convexHull (fun a _ ↦ hφ_nonneg a x) (by linarith)
      (fun a ha ↦ mem_image_of_mem _ ha)
  exact ⟨g, Metric.mem_ball'.mpr (by rwa [dist_comm]),
    mem_hurewiczDimDenseSet_of_subset_compact_hasCoveringDimLE n hK_comp hK_dim hg_in_K⟩

/-- Constant maps into `hilbertCubeLpSet` belong to `hurewiczDimDenseSet X k n`. -/
theorem const_mem_hurewiczDimDenseSet {X : Type*} [TopologicalSpace X] (u₀ : hilbertCubeLpSet)
    (k n : ℕ) : BoundedContinuousFunction.const X u₀ ∈ hurewiczDimDenseSet X k n := by
  let r : ℝ := ((n : ℝ) + 1)⁻¹ / 3; have hr : 0 < r := by dsimp [r]; positivity
  refine ⟨1, fun _ ↦ Metric.ball u₀ r, fun _ ↦ Metric.isOpen_ball, fun _ x hx y hy ↦ ?_, ?_,
    fun _ ↦ (Set.ncard_le_ncard (subset_univ _)).trans (by simp)⟩
  · have hx' := Metric.mem_ball.mp hx
    have hy' : dist u₀ y < r := by rw [dist_comm]; exact Metric.mem_ball.mp hy
    have h3 : 3 * r = ((n : ℝ) + 1)⁻¹ := by dsimp [r]; ring
    linarith [dist_triangle x u₀ y]
  · refine (closure_minimal (t := {u₀}) (by rintro _ ⟨_, rfl⟩; rfl) isClosed_singleton).trans ?_
    rw [singleton_subset_iff]; exact mem_iUnion.mpr ⟨0, Metric.mem_ball_self hr⟩

/-- Positive non-vacuity witness on $\mathbb{R}$: `hurewiczDimDenseSet ℝ k n` is nonempty. -/
theorem exists_mem_hurewiczDimDenseSet_real (k n : ℕ) :
    ∃ f : ℝ →ᵇ hilbertCubeLpSet, f ∈ hurewiczDimDenseSet ℝ k n :=
  ⟨.const ℝ ⟨0, zero_mem_hilbertCubeLpSet⟩, const_mem_hurewiczDimDenseSet _ k n⟩

/-- Negative non-vacuity witness on $\mathbb{R}$: `hurewiczDimDenseSet ℝ 0 1` is proper. -/
theorem exists_notMem_hurewiczDimDenseSet_real :
    ∃ f : ℝ →ᵇ hilbertCubeLpSet, f ∉ hurewiczDimDenseSet ℝ 0 1 := by
  let cl : ℝ → Icc (0 : ℝ) 1 := fun t ↦
    ⟨max 0 (min t 1), le_max_left _ _, max_le zero_le_one (min_le_right _ _)⟩
  let z_f : ℝ → (ℕ → Icc (0 : ℝ) 1) := fun t m ↦ if m = 0 then cl t else ⟨0, le_rfl, zero_le_one⟩
  have hz_cont : Continuous z_f := continuous_pi fun m ↦ by
    dsimp only [z_f]; split_ifs
    · exact (continuous_const.max (continuous_id.min continuous_const)).subtype_mk _
    · exact continuous_const
  let f : ℝ →ᵇ hilbertCubeLpSet := bcfOfContinuousToHilbertCube
    (fun t ↦ hilbertCubeToLpHomeomorph (z_f t)) (hilbertCubeToLpHomeomorph.continuous.comp hz_cont)
  refine ⟨f, ?_⟩; rintro ⟨m, W, hWo, hWdiam, hcov, hWcard⟩
  let S : Set hilbertCubeLpSet := f '' Icc 0 1
  have hS_pre : IsPreconnected S := isPreconnected_Icc.image f f.continuous.continuousOn
  have hS_sub : S ⊆ ⋃ i, W i := (image_subset_range f (Icc 0 1)).trans (subset_closure.trans hcov)
  obtain ⟨i₀, hi₀⟩ := mem_iUnion.mp (hS_sub (mem_image_of_mem f ⟨le_rfl, zero_le_one⟩))
  let B : Set hilbertCubeLpSet := ⋃ (i : Fin m) (_ : i ≠ i₀), W i
  have hSAB : S ⊆ W i₀ ∪ B := fun u hu ↦ let ⟨i, hui⟩ := mem_iUnion.mp (hS_sub hu)
    (eq_or_ne i i₀).elim (fun h ↦ Or.inl (h ▸ hui)) fun h ↦ Or.inr (mem_iUnion₂.mpr ⟨i, h, hui⟩)
  have hf1_Wi₀ : f 1 ∈ W i₀ := by
    by_contra hf1_not
    obtain ⟨u, _, huA, huB⟩ := hS_pre (W i₀) B (hWo i₀)
      (isOpen_iUnion fun i ↦ isOpen_iUnion fun _ ↦ hWo i) hSAB
      ⟨f 0, mem_image_of_mem f ⟨le_rfl, zero_le_one⟩, hi₀⟩
      ⟨f 1, mem_image_of_mem f ⟨zero_le_one, le_rfl⟩,
        (hSAB (mem_image_of_mem f ⟨zero_le_one, le_rfl⟩)).resolve_left hf1_not⟩
    obtain ⟨i, hne, hui⟩ := mem_iUnion₂.mp huB
    have h2 : 2 ≤ {j : Fin m | u ∈ W j}.ncard := by
      rw [← Set.ncard_pair hne.symm]
      exact Set.ncard_le_ncard fun j hj ↦ (mem_insert_iff.mp hj).elim (fun h ↦ h ▸ huA)
        fun h ↦ mem_singleton_iff.mp h ▸ hui
    have hle1 := hWcard u; omega
  have hd_lt := hWdiam i₀ (f 1) hf1_Wi₀ (f 0) hi₀; have hd_ge : (1 : ℝ) ≤ dist (f 1) (f 0) := by
    rw [Subtype.dist_eq, dist_eq_norm]
    have h0_eval : ‖((f 1 : lp (fun _ : ℕ ↦ ℝ) ⊤) - (f 0 : lp (fun _ : ℕ ↦ ℝ) ⊤)) 0‖ = 1 := by
      simp [f, z_f, cl, bcfOfContinuousToHilbertCube_apply]
    exact h0_eval.symm.trans_le (lp.norm_apply_le_norm (E := fun _ : ℕ ↦ ℝ) (p := ⊤) (by simp) _ 0)
  push_cast at hd_lt; norm_num at hd_lt; linarith

/-- If $B_1$ and $B_2^c$ are nonempty, no constant map lies in `hurewiczSepDenseSet X B₁ B₂`. -/
theorem const_notMem_hurewiczSepDenseSet {X : Type*} [TopologicalSpace X] {B₁ B₂ : Set X}
    (hB₁ : B₁.Nonempty) (hB₂ : B₂ᶜ.Nonempty) (u₀ : hilbertCubeLpSet) :
    BoundedContinuousFunction.const X u₀ ∉ hurewiczSepDenseSet X B₁ B₂ := by
  rw [mem_hurewiczSepDenseSet_iff]; intro hd; rcases hB₁ with ⟨x₁, hx₁⟩; rcases hB₂ with ⟨x₂, hx₂⟩
  exact Set.disjoint_left.mp hd
    (subset_closure (show u₀ ∈ BoundedContinuousFunction.const X u₀ '' B₁ from ⟨x₁, hx₁, rfl⟩))
    (subset_closure (show u₀ ∈ BoundedContinuousFunction.const X u₀ '' B₂ᶜ from ⟨x₂, hx₂, rfl⟩))

/-- Positive non-vacuity witness on $\mathbb{R}$ for `hurewiczSepDenseSet`. -/
theorem exists_mem_hurewiczSepDenseSet_real :
    ∃ f : ℝ →ᵇ hilbertCubeLpSet, f ∈ hurewiczSepDenseSet ℝ (Ioo (-1) 0) (Ioo (-2) 1) := by
  have hsub : closure (Ioo (-1 : ℝ) 0) ⊆ Ioo (-2 : ℝ) 1 := by
    rw [closure_Ioo (by norm_num)]; exact fun x hx ↦ ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have : Nonempty (ℝ →ᵇ hilbertCubeLpSet) := ⟨.const ℝ ⟨0, zero_mem_hilbertCubeLpSet⟩⟩
  exact (dense_hurewiczSepDenseSet isOpen_Ioo hsub).nonempty

/-- Negative non-vacuity witness on $\mathbb{R}$ for `hurewiczSepDenseSet`. -/
theorem exists_notMem_hurewiczSepDenseSet_real :
    ∃ f : ℝ →ᵇ hilbertCubeLpSet, f ∉ hurewiczSepDenseSet ℝ (Ioo (-1) 0) (Ioo (-2) 1) :=
  ⟨BoundedContinuousFunction.const ℝ ⟨0, zero_mem_hilbertCubeLpSet⟩,
    const_notMem_hurewiczSepDenseSet ⟨-1 / 2, by norm_num⟩ ⟨2, fun h ↦ by linarith [h.2]⟩ _⟩
end HurewiczBaireFamilies

section HurewiczCompactificationTheorem
/-- Every separable metrizable $X$ with `HasCoveringDimLE X k` embeds into $Q_\infty$ with
`HasCoveringDimLE` closure. -/
theorem exists_bcf_hilbertCubeLpSet_isEmbedding_hasCoveringDimLE
    {X : Type u} [TopologicalSpace X] [MetrizableSpace X] [SeparableSpace X] {k : ℕ}
    (hdim : HasCoveringDimLE X k) :
    ∃ f : X →ᵇ hilbertCubeLpSet, IsEmbedding f ∧ HasCoveringDimLE (closure (range f)) k := by
  have : SecondCountableTopology X := by
    let _ : PseudoMetricSpace X := TopologicalSpace.pseudoMetrizableSpacePseudoMetric X
    exact UniformSpace.secondCountable_of_separable X
  let B : Set (Set X) := TopologicalSpace.countableBasis X
  have hB_basis : IsTopologicalBasis B := TopologicalSpace.isBasis_countableBasis X
  have hB_count : B.Countable := TopologicalSpace.countable_countableBasis X
  let P : Set (Set X × Set X) := {p | p.1 ∈ B ∧ p.2 ∈ B ∧ closure p.1 ⊆ p.2}
  have : Countable P :=
    ((hB_count.prod hB_count).mono (show P ⊆ B ×ˢ B from fun p hp ↦ ⟨hp.1, hp.2.1⟩)).to_subtype
  have : Nonempty (X →ᵇ hilbertCubeLpSet) := ⟨.const X ⟨0, zero_mem_hilbertCubeLpSet⟩⟩
  let fam : ℕ ⊕ P → Set (X →ᵇ hilbertCubeLpSet) :=
    Sum.elim (fun n ↦ hurewiczDimDenseSet X k n) (fun p ↦ hurewiczSepDenseSet X p.val.1 p.val.2)
  obtain ⟨f, hf_mem⟩ := (dense_iInter_of_isOpen (f := fam)
    (Sum.forall.mpr ⟨fun n ↦ isOpen_hurewiczDimDenseSet X k n,
      fun (p : P) ↦ isOpen_hurewiczSepDenseSet X p.val.1 p.val.2⟩)
    (Sum.forall.mpr ⟨fun n ↦ dense_hurewiczDimDenseSet hdim n,
      fun (p : P) ↦ dense_hurewiczSepDenseSet
          (hB_basis.isOpen p.property.2.1) p.property.2.2⟩)).nonempty
  have hf_dim : ∀ n : ℕ, f ∈ hurewiczDimDenseSet X k n := fun n ↦ mem_iInter.mp hf_mem (Sum.inl n)
  have hf_sep : ∀ B₁ ∈ B, ∀ B₂ ∈ B, closure B₁ ⊆ B₂ →
      Disjoint (closure (f '' B₁)) (closure (f '' B₂ᶜ)) :=
    fun B₁ hB₁ B₂ hB₂ hsub ↦ mem_iInter.mp hf_mem (Sum.inr ⟨(B₁, B₂), hB₁, hB₂, hsub⟩)
  have hf_ind : IsInducing f := by
    rw [isInducing_iff_nhds]; intro x; refine le_antisymm (f.continuous.tendsto x).le_comap ?_
    intro U hU; obtain ⟨B₂, hB₂B, hxB₂, hB₂U⟩ := hB_basis.mem_nhds_iff.mp hU
    obtain ⟨C, ⟨hC_nhds, hC_closed⟩, hCB₂⟩ :=
      (closed_nhds_basis x).mem_iff.mp ((hB_basis.isOpen hB₂B).mem_nhds hxB₂)
    obtain ⟨B₁, hB₁B, hxB₁, hB₁C⟩ := hB_basis.mem_nhds_iff.mp hC_nhds
    have hd := hf_sep B₁ hB₁B B₂ hB₂B ((closure_minimal hB₁C hC_closed).trans hCB₂)
    refine ⟨(closure (f '' B₂ᶜ))ᶜ, isClosed_closure.isOpen_compl.mem_nhds fun hfx ↦
      Set.disjoint_left.mp hd (subset_closure (mem_image_of_mem f hxB₁)) hfx, fun y hyO ↦ hB₂U ?_⟩
    by_contra hyB₂; exact hyO (subset_closure (mem_image_of_mem f hyB₂))
  have := isCompact_iff_compactSpace.mp (isClosed_closure (s := range f)).isCompact
  refine ⟨f, hf_ind.isEmbedding,
    Metric.hasCoveringDimLE_iff_forall_pos_exists_isOpen_cover.mpr fun δ hδ ↦ ?_⟩
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hδ; rw [one_div] at hn
  obtain ⟨m, W, hWo, hWdist, hcov, hWcard⟩ := hf_dim n
  exact ⟨m, fun i ↦ (Subtype.val : closure (range f) → hilbertCubeLpSet) ⁻¹' W i,
    fun i ↦ (hWo i).preimage continuous_subtypeVal,
    eq_univ_of_forall fun z ↦
      let ⟨i, hzi⟩ := mem_iUnion.mp (hcov z.property); mem_iUnion.mpr ⟨i, hzi⟩,
    fun z ↦ hWcard z.val, fun i x hx y hy ↦ (hWdist i x.val hx y.val hy).trans hn⟩

/-- Concrete realization in `hilbertCubeLpSet`: separable metrizable $X$ (`HasCoveringDimLE X k`)
embeds densely into compact $Z_0 \subseteq Q_\infty$ with `HasCoveringDimLE Z₀ k`. -/
theorem exists_isEmbedding_denseRange_subset_hilbertCubeLpSet
    {X : Type u} [TopologicalSpace X] [MetrizableSpace X] [SeparableSpace X] {k : ℕ}
    (hdim : HasCoveringDimLE X k) :
    ∃ (Z₀ : Set hilbertCubeLpSet) (j : X → Z₀),
      IsCompact Z₀ ∧ IsEmbedding j ∧ DenseRange j ∧ HasCoveringDimLE Z₀ k := by
  obtain ⟨f, hf_emb, hZ_dim⟩ := exists_bcf_hilbertCubeLpSet_isEmbedding_hasCoveringDimLE hdim
  let Z₀ := closure (range f); let j : X → Z₀ := fun x ↦ ⟨f x, subset_closure (mem_range_self x)⟩
  have hj_dense : DenseRange j := by
    rw [denseRange_iff_closure_range]; ext z; simp only [mem_univ, iff_true, _root_.mem_closure_iff]
    intro V hVo hzV; obtain ⟨V', hV'o, rfl⟩ := isOpen_induced_iff.mp hVo
    obtain ⟨_, hwV', x, rfl⟩ := _root_.mem_closure_iff.mp z.property V' hV'o hzV
    exact ⟨⟨f x, subset_closure (mem_range_self x)⟩, hwV', ⟨x, rfl⟩⟩
  exact ⟨Z₀, j, isClosed_closure.isCompact,
    hf_emb.codRestrict Z₀ fun x ↦ subset_closure (mem_range_self x), hj_dense, hZ_dim⟩

/-- **Hurewicz's dimension-preserving metric compactification theorem** (`HasCoveringDimLE`). -/
theorem exists_compactMetric_denseEmbedding_hasCoveringDimLE
    {X : Type u} [TopologicalSpace X] [MetrizableSpace X] [SeparableSpace X] {k : ℕ}
    (hdim : HasCoveringDimLE X k) :
    ∃ (Z : Type u) (_ : MetricSpace Z) (_ : CompactSpace Z) (j : X → Z),
      IsEmbedding j ∧ DenseRange j ∧ HasCoveringDimLE Z k := by
  obtain ⟨Z₀, j₀, hZ₀_comp, hj₀_emb, hj₀_dense, hZ₀_dim⟩ :=
    exists_isEmbedding_denseRange_subset_hilbertCubeLpSet hdim
  have : CompactSpace Z₀ := isCompact_iff_compactSpace.mp hZ₀_comp
  let e : ULift.{u, 0} Z₀ ≃ₜ Z₀ := Homeomorph.ulift
  exact ⟨ULift.{u, 0} Z₀, inferInstance, inferInstance, e.symm ∘ j₀,
    e.symm.isEmbedding.comp hj₀_emb, e.symm.surjective.denseRange.comp hj₀_dense e.symm.continuous,
    (e.hasCoveringDimLE k).mpr hZ₀_dim⟩

/-- **Hurewicz's dimension-preserving metric compactification theorem** (exact dimension equality):
every separable metrizable $X$ with `HasCoveringDimLE X k` embeds densely into a compact metric
space $Z$ satisfying `HasCoveringDimLE Z k` and $\dim Z = \dim X$. -/
theorem exists_compactMetric_denseEmbedding_coveringDim_eq
    {X : Type u} [TopologicalSpace X] [MetrizableSpace X] [SeparableSpace X] {k : ℕ}
    (hdim : HasCoveringDimLE X k) :
    ∃ (Z : Type u) (_ : MetricSpace Z) (_ : CompactSpace Z) (j : X → Z),
      IsEmbedding j ∧ DenseRange j ∧ HasCoveringDimLE Z k ∧ coveringDim Z = coveringDim X := by
  rcases isEmpty_or_nonempty X with hX | hX
  · obtain ⟨Z, hZM, hZC, j, hj_emb, hj_dense, hZ_dim⟩ :=
      exists_compactMetric_denseEmbedding_hasCoveringDimLE hdim
    have : IsEmpty Z := ⟨fun z ↦ by
      obtain ⟨x, -⟩ := hj_dense.mem_nhds (isOpen_univ.mem_nhds (mem_univ z)); exact hX.false x⟩
    exact ⟨Z, hZM, hZC, j, hj_emb, hj_dense, hZ_dim,
      (coveringDim_of_isEmpty Z).trans (coveringDim_of_isEmpty X).symm⟩
  · have hle_k : coveringDim X ≤ k := coveringDim_le_iff.mpr hdim
    rcases hd : coveringDim X with _ | _ | n₀
    · exact False.elim ((coveringDim_eq_bot_iff.mp hd).false hX.some)
    · rw [hd] at hle_k
      exact False.elim (not_lt_of_ge hle_k (WithBot.coe_lt_coe.mpr (ENat.natCast_lt_top k)))
    · have hd' : coveringDim X = (n₀ : WithBot ℕ∞) := hd
      have hn₀_le_k : n₀ ≤ k := by
        by_contra! hgt
        exact not_lt_of_ge (hd' ▸ hle_k) (by exact_mod_cast hgt : (k : WithBot ℕ∞) < n₀)
      obtain ⟨Z, hZM, hZC, j, hj_emb, hj_dense, hZ_n₀⟩ :=
        exists_compactMetric_denseEmbedding_hasCoveringDimLE (coveringDim_le_iff.mp hd.le)
      have hlower : (n₀ : WithBot ℕ∞) ≤ coveringDim Z := hd' ▸ hj_emb.coveringDim_le
      exact ⟨Z, hZM, hZC, j, hj_emb, hj_dense, hZ_n₀.mono hn₀_le_k,
        le_antisymm (coveringDim_le_iff.mpr hZ_n₀) hlower⟩

/-- Finite-dimension corollary of `exists_compactMetric_denseEmbedding_coveringDim_eq`. -/
theorem HasFiniteCoveringDim.exists_compactMetric_denseEmbedding_coveringDim_eq
    {X : Type u} [TopologicalSpace X] [MetrizableSpace X] [SeparableSpace X]
    (hX : HasFiniteCoveringDim X) :
    ∃ (Z : Type u) (_ : MetricSpace Z) (_ : CompactSpace Z) (j : X → Z),
      IsEmbedding j ∧ DenseRange j ∧ HasFiniteCoveringDim Z ∧ coveringDim Z = coveringDim X := by
  rcases hX with ⟨k, hk⟩
  obtain ⟨Z, hZM, hZC, j, hj_emb, hj_dense, hZ_k, hZ_eq⟩ :=
    _root_.exists_compactMetric_denseEmbedding_coveringDim_eq hk
  exact ⟨Z, hZM, hZC, j, hj_emb, hj_dense, hZ_k.hasFiniteCoveringDim, hZ_eq⟩

/-- Active `[Nontrivial]` witness: $\mathbb{R}$ embeds densely in compact metric $Z$ ($\dim 1$). -/
theorem exists_compactMetric_denseEmbedding_real :
    ∃ (Z : Type) (_ : MetricSpace Z) (_ : CompactSpace Z) (j : ℝ → Z),
      IsEmbedding j ∧ DenseRange j ∧ HasCoveringDimLE Z 1 ∧ coveringDim Z = 1 := by
  have hdim_R : HasCoveringDimLE ℝ 1 :=
    ((Homeomorph.funUnique (Fin 1) ℝ).hasCoveringDimLE 1).mp (hasCoveringDimLE_pi_real 1)
  have hcov_R : coveringDim ℝ = 1 :=
    (Homeomorph.funUnique (Fin 1) ℝ).symm.coveringDim_congr.trans (coveringDim_pi_real 1)
  obtain ⟨Z, hZM, hZC, j, hj_emb, hj_dense, hZ_1, hZ_eq⟩ :=
    exists_compactMetric_denseEmbedding_coveringDim_eq hdim_R
  exact ⟨Z, hZM, hZC, j, hj_emb, hj_dense, hZ_1, hZ_eq.trans hcov_R⟩

/-- Negative witness: discrete $\mathcal{P}(\mathbb{N})$ embeds into no compact metric space. -/
theorem not_exists_compactMetric_embedding_discrete_set_nat :
    ¬ ∃ (Z : Type) (_ : MetricSpace Z) (_ : CompactSpace Z) (j : Set ℕ → Z),
      @IsEmbedding (Set ℕ) Z ⊥ PseudoMetricSpace.toUniformSpace.toTopologicalSpace j := by
  rintro ⟨Z, _, _, j, hj⟩; let _ : TopologicalSpace (Set ℕ) := ⊥
  have : DiscreteTopology (Set ℕ) := ⟨rfl⟩
  have : SecondCountableTopology Z := UniformSpace.secondCountable_of_separable Z
  have := hj.secondCountableTopology
  have : Countable (Set ℕ) := separableSpace_iff_countable.mp inferInstance
  obtain ⟨f, hf⟩ := exists_surjective_nat (Set ℕ); exact Function.cantor_surjective f hf
end HurewiczCompactificationTheorem
