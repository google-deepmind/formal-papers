module

public import PaperLib.Geometry.Convex.MixedVolume.SmoothSymmetry

import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Minkowski Polynomial, Mixed-Volume Properties, and Quermassintegrals

This module re-exports the smooth spherical mixed-volume integral formula
(`ConvexBody.IsC2Plus.mixedVolume_eq_integral`, `ConvexBody.mixedVolume_eq_integral_of_isC2Plus`),
proves Minkowski's homogeneous polynomial expansion of $n$-dimensional Lebesgue volume, establishes
the structural properties of `ConvexBody.mixedVolume` (symmetry, diagonal specialization, positive
multilinearity, translation and $O(n)$ invariance, nonnegativity, slotwise monotonicity, and strict
positivity on bodies with nonempty interior), and develops mixed-volume quermassintegrals, mixed
quermassintegrals, and intrinsic volumes with planar evaluation witnesses.

## Main declarations

- `ConvexBody.volume_sum_smul_eq_sum_mixedVolume`: Minkowski's polynomial theorem
  `volume.real (∑ r, t r • K r) = ∑ j, mixedVolume (K ∘ j) * ∏ i, t (j i)`.
- `ConvexBody.mixedVolume_comp_perm`, `ConvexBody.mixedVolume_const`,
  `ConvexBody.mixedVolume_update_add`, `ConvexBody.mixedVolume_update_smul`,
  `ConvexBody.mixedVolume_update_zero`, `ConvexBody.mixedVolume_smul`,
  `ConvexBody.mixedVolume_vadd`, `ConvexBody.mixedVolume_update_vadd`,
  `ConvexBody.mixedVolume_linearIsometryEquiv`: symmetry, diagonal specialization, positive
  multilinearity, translation invariance, and $O(n)$ invariance.
- `ConvexBody.mixedVolume_nonneg`, `ConvexBody.mixedVolume_mono`,
  `ConvexBody.mixedVolume_pos_of_nonempty_interior`: nonnegativity, slotwise monotonicity, and
  strict positivity when all bodies have nonempty interior.
- `ConvexBody.quermassintegralMixed`, `ConvexBody.mixedQuermassintegral`,
  `ConvexBody.intrinsicVolume`: $W_k(K)$, $W_k(K, L)$, and $V_i(K)$ with their `_def` lemmas,
  endpoint specializations, scaling, translation and $O(n)$ invariance, monotonicity, positivity,
  mean-width spherical integral formula (`quermassintegralMixed_pred_eq_integral`), and planar
  evaluation witnesses (`quermassintegralMixed_one_unitBall_fin_two`,
  `mixedQuermassintegral_zero_unitBall_fin_two`, `intrinsicVolume_one_unitBall_fin_two`).
-/

public section

noncomputable section

open Filter MeasureTheory Metric Module Set Topology
open scoped BigOperators ContDiff ENNReal Gradient Matrix Pointwise RealInnerProductSpace

namespace ConvexBody

/-! ### Section 1: Symmetry, translation invariance, and `O(n)` invariance -/

section Invariance

/-- Permutation symmetry of `ConvexBody.mixedVolume` in all dimensions `n`. -/
theorem mixedVolume_comp_perm {n : ℕ}
    (K : Fin n → ConvexBody (EuclideanSpace ℝ (Fin n))) (σ : Equiv.Perm (Fin n)) :
    mixedVolume (K ∘ σ) = mixedVolume K := by
  rw [mixedVolume_def, mixedVolume_def]; congr 1
  refine Finset.sum_bij (fun I _ ↦ I.map σ.toEmbedding)
    (fun _ _ ↦ Finset.mem_univ _)
    (fun I₁ _ I₂ _ h ↦ by ext x; simpa using Finset.ext_iff.mp h (σ x))
    (fun J _ ↦ ⟨J.map σ.symm.toEmbedding, Finset.mem_univ _, by ext x; simp⟩)
    (fun I _ ↦ ?_)
  have hsum : (∑ i ∈ I, (K ∘ σ) i) = ∑ i ∈ I.map σ.toEmbedding, K i :=
    (Finset.sum_map I σ.toEmbedding K).symm
  rw [Finset.card_map, hsum]

private lemma finset_sum_vadd_eq {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (I : Finset ι) (x : ι → E) (K : ι → ConvexBody E) :
    ((∑ i ∈ I, (x i +ᵥ K i) : ConvexBody E) : Set E) =
      (∑ i ∈ I, x i) +ᵥ ((∑ i ∈ I, K i : ConvexBody E) : Set E) := by
  classical
  induction I using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty, coe_zero, zero_vadd]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, Finset.sum_insert ha,
      coe_add, coe_add, ih, coe_vadd]
    ext z; simp only [Set.mem_add, Set.mem_vadd_set, vadd_eq_add]
    constructor
    · rintro ⟨_, ⟨u, hu, rfl⟩, _, ⟨w, hw, rfl⟩, rfl⟩
      exact ⟨u + w, ⟨u, hu, w, hw, rfl⟩, by abel⟩
    · rintro ⟨_, ⟨u, hu, w, hw, rfl⟩, rfl⟩
      exact ⟨x a + u, ⟨u, hu, rfl⟩, ∑ i ∈ s, x i + w, ⟨w, hw, rfl⟩, by abel⟩

/-- Invariance of `ConvexBody.mixedVolume` under independent translations of all `n` arguments. -/
@[simp]
theorem mixedVolume_vadd {n : ℕ}
    (x : Fin n → EuclideanSpace ℝ (Fin n))
    (K : Fin n → ConvexBody (EuclideanSpace ℝ (Fin n))) :
    mixedVolume (fun i ↦ x i +ᵥ K i) = mixedVolume K := by
  rw [mixedVolume_def, mixedVolume_def]; congr 1
  refine Finset.sum_congr rfl fun I _ ↦ ?_
  congr 1
  rw [finset_sum_vadd_eq, Measure.real, Measure.real, measure_vadd]

/-- Invariance of `ConvexBody.mixedVolume` under translating a single slot `i`. -/
@[simp]
theorem mixedVolume_update_vadd {n : ℕ}
    (K : Fin n → ConvexBody (EuclideanSpace ℝ (Fin n)))
    (i : Fin n) (w : EuclideanSpace ℝ (Fin n)) :
    mixedVolume (Function.update K i (w +ᵥ K i)) = mixedVolume K := by
  have heq : Function.update K i (w +ᵥ K i) =
      fun j ↦ (if j = i then w else 0) +ᵥ K j := by
    funext j; by_cases hj : j = i
    · subst hj; simp
    · rw [Function.update_of_ne hj]; simp [hj]
  rw [heq, mixedVolume_vadd]

private lemma map_finset_sum_convexBody {V W ι : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] (T : V →L[ℝ] W) (I : Finset ι)
    (K : ι → ConvexBody V) :
    (∑ i ∈ I, K i).map T = ∑ i ∈ I, (K i).map T := by
  classical
  induction I using Finset.induction_on with
  | empty =>
    ext y; simp [coe_map]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, ← ih]
    ext y; simp only [coe_map, coe_add, Set.mem_image, Set.mem_add]
    constructor
    · rintro ⟨_, ⟨u, hu, v, hv, rfl⟩, rfl⟩
      exact ⟨T u, ⟨u, hu, rfl⟩, T v, ⟨v, hv, rfl⟩, (map_add T u v).symm⟩
    · rintro ⟨_, ⟨u, hu, rfl⟩, _, ⟨v, hv, rfl⟩, rfl⟩
      exact ⟨u + v, ⟨u, hu, v, hv, rfl⟩, map_add T u v⟩

/-- Invariance of `ConvexBody.mixedVolume` under simultaneous `O(n)` linear isometries. -/
theorem mixedVolume_linearIsometryEquiv {n : ℕ}
    (U : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))
    (K : Fin n → ConvexBody (EuclideanSpace ℝ (Fin n))) :
    mixedVolume (fun i ↦ (K i).map U.toLinearIsometry.toContinuousLinearMap) =
      mixedVolume K := by
  rw [mixedVolume_def, mixedVolume_def]; congr 1
  refine Finset.sum_congr rfl fun I _ ↦ ?_
  congr 1
  rw [← map_finset_sum_convexBody U.toLinearIsometry.toContinuousLinearMap I K, coe_map]
  have hpre : (U.toLinearIsometry.toContinuousLinearMap ''
        ((∑ i ∈ I, K i : ConvexBody (EuclideanSpace ℝ (Fin n))) : Set _)) =
      U.symm.toMeasurableEquiv ⁻¹'
        ((∑ i ∈ I, K i : ConvexBody (EuclideanSpace ℝ (Fin n))) : Set _) := by
    ext y
    simp only [Set.mem_image, Set.mem_preimage, LinearIsometryEquiv.coe_toMeasurableEquiv]
    exact ⟨fun ⟨x, hx, hxy⟩ ↦ by rw [← hxy]; simpa using hx,
      fun hy ↦ ⟨U.symm y, hy, U.apply_symm_apply y⟩⟩
  rw [hpre, Measure.real, Measure.real,
    U.symm.measurePreserving.measure_preimage_equiv (f := U.symm.toMeasurableEquiv)]

end Invariance

/-! ### Section 2: Minkowski's polynomial theorem and structural properties of `mixedVolume` -/

section MinkowskiPolynomialAndProperties

private lemma exists_isC2Plus_seq_tendsto {n : ℕ}
    (B : ConvexBody (EuclideanSpace ℝ (Fin n))) :
    ∃ A : ℕ → ConvexBody (EuclideanSpace ℝ (Fin n)),
      (∀ k, (A k).IsC2Plus) ∧ Tendsto A atTop (𝓝 B) := by
  have hex (k : ℕ) :
      ∃ C : ConvexBody (EuclideanSpace ℝ (Fin n)), C.IsC2Plus ∧ dist C B < ((k : ℝ) + 1)⁻¹ :=
    exists_isC2Plus_dist_lt B (by positivity)
  choose A hA_c2 hA_dist using hex
  refine ⟨A, hA_c2, Metric.tendsto_atTop.mpr fun ε hε ↦ ?_⟩
  have hinv : Tendsto (fun k : ℕ ↦ ((k : ℝ) + 1)⁻¹) atTop (𝓝 (0 : ℝ)) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hinv ε hε
  refine ⟨N, fun k hk ↦ (hA_dist k).trans_le ?_⟩
  have := hN k hk
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at this
  exact this.le

/-- **Minkowski's Polynomial Theorem** ( (ii)):
for `1 ≤ n`, any `m` convex bodies `K: Fin m → ConvexBody (EuclideanSpace ℝ (Fin n))`, and
nonnegative scalars `t: Fin m → ℝ`,
$$\mathrm{vol}_n\left(\sum_{r=1}^m t_r K_r\right) =
  \sum_{j \in \{1, \dots, m\}^n} V(K_{j_1}, \dots, K_{j_n})\, t_{j_1} \cdots t_{j_n}.$$ -/
theorem volume_sum_smul_eq_sum_mixedVolume {n m : ℕ} (hn : 1 ≤ n)
    (K : Fin m → ConvexBody (EuclideanSpace ℝ (Fin n)))
    (t : Fin m → ℝ) (ht : ∀ r, 0 ≤ t r) :
    (volume : Measure (EuclideanSpace ℝ (Fin n))).real
        ((∑ r : Fin m, t r • K r : ConvexBody (EuclideanSpace ℝ (Fin n))) :
          Set (EuclideanSpace ℝ (Fin n))) =
      ∑ j : Fin n → Fin m, mixedVolume (K ∘ j) * ∏ i : Fin n, t (j i) := by
  let E := EuclideanSpace ℝ (Fin n)
  have hex (r : Fin m) := exists_isC2Plus_seq_tendsto (K r)
  choose A hA_c2 hA_lim using hex
  let K_seq (k : ℕ) : Fin m → ConvexBody E := fun r ↦ A r k
  have hK_lim : Tendsto K_seq atTop (𝓝 K) := tendsto_pi_nhds.mpr hA_lim
  have hsum_cont : Continuous fun F : Fin m → ConvexBody E ↦ ∑ r : Fin m, t r • F r :=
    continuous_finset_sum Finset.univ fun r _ ↦
      (continuous_const_smul (t r)).comp (continuous_apply r)
  have hLHS : Tendsto
      (fun k : ℕ ↦ (volume : Measure E).real
        ((∑ r : Fin m, t r • K_seq k r : ConvexBody E) : Set E))
      atTop (𝓝 ((volume : Measure E).real ((∑ r : Fin m, t r • K r : ConvexBody E) : Set E))) :=
    (continuous_volume_real.comp hsum_cont).continuousAt.tendsto.comp hK_lim
  have hRHS_cont : Continuous fun F : Fin m → ConvexBody E ↦
      ∑ j : Fin n → Fin m, mixedVolume (F ∘ j) * ∏ i : Fin n, t (j i) := by
    have hj_cont (j : Fin n → Fin m) : Continuous fun F : Fin m → ConvexBody E ↦
        mixedVolume (F ∘ j) * ∏ i : Fin n, t (j i) :=
      (continuous_mixedVolume.comp (continuous_pi fun i ↦ continuous_apply (j i))).mul
        continuous_const
    fun_prop
  have hRHS : Tendsto
      (fun k : ℕ ↦ ∑ j : Fin n → Fin m, mixedVolume (K_seq k ∘ j) * ∏ i : Fin n, t (j i))
      atTop (𝓝 (∑ j : Fin n → Fin m, mixedVolume (K ∘ j) * ∏ i : Fin n, t (j i))) :=
    hRHS_cont.continuousAt.tendsto.comp hK_lim
  refine tendsto_nhds_unique hLHS (hRHS.congr fun k ↦ ?_)
  rw [volume_sum_smul_isC2Plus_nonneg hn (K_seq k) (fun r ↦ hA_c2 r k) t ht]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [IsC2Plus.mixedVolume_eq_integral hn (K := K_seq k ∘ j) (fun i ↦ hA_c2 (j i) k),
    smoothMixedIntegral_def]

/-- Diagonal specialization of `ConvexBody.mixedVolume`: for `1 ≤ n`, the mixed volume of `n`
copies of a convex body `A` equals its $n$-dimensional Lebesgue volume. -/
theorem mixedVolume_const {n : ℕ} (hn : 1 ≤ n)
    (A : ConvexBody (EuclideanSpace ℝ (Fin n))) :
    mixedVolume (fun _ : Fin n ↦ A) =
      (volume : Measure (EuclideanSpace ℝ (Fin n))).real
        (A : Set (EuclideanSpace ℝ (Fin n))) := by
  have h := volume_sum_smul_eq_sum_mixedVolume hn (fun _ : Fin 1 ↦ A) (fun _ ↦ (1 : ℝ))
    (fun _ ↦ zero_le_one)
  have hA : (∑ _ : Fin 1, (1 : ℝ) • A) = A := by
    rw [Finset.univ_unique, Finset.sum_singleton]
    exact SetLike.coe_injective (by rw [coe_smul, one_smul])
  rw [hA, Finset.univ_unique, Finset.sum_singleton] at h
  simp only [Finset.prod_const_one, mul_one] at h
  exact h.symm

private lemma mixedVolume_update_eq_swap_zero {n : ℕ} (hn : 1 ≤ n)
    (K : Fin n → ConvexBody (EuclideanSpace ℝ (Fin n))) (i : Fin n)
    (X : ConvexBody (EuclideanSpace ℝ (Fin n))) :
    mixedVolume (Function.update K i X) =
      mixedVolume (fun r ↦ if r.val = 0 then X else (K ∘ Equiv.swap ⟨0, hn⟩ i) r) := by
  rw [← mixedVolume_comp_perm (Function.update K i X) (Equiv.swap ⟨0, hn⟩ i)]
  congr 1; funext r; rw [Function.comp_apply]
  by_cases hr0 : r.val = 0
  · have hr : r = ⟨0, hn⟩ := Fin.ext hr0; subst hr
    simp
  · have hr_ne : r ≠ ⟨0, hn⟩ := fun h ↦ hr0 (congrArg Fin.val h)
    have hsw : Equiv.swap ⟨0, hn⟩ i r ≠ i := fun h ↦ hr_ne (by
      have := congrArg (Equiv.swap ⟨0, hn⟩ i) h
      simpa using this)
    simp [hr0, Function.update_of_ne hsw]

private lemma exists_tail_isC2Plus_approx {n : ℕ} (hn : 1 ≤ n)
    (K : Fin n → ConvexBody (EuclideanSpace ℝ (Fin n))) (i : Fin n) :
    ∃ G : ConvexBody (EuclideanSpace ℝ (Fin n)) → ℕ → Fin n →
        ConvexBody (EuclideanSpace ℝ (Fin n)),
      (∀ X k, ∀ r : Fin n, r.val ≠ 0 → (G X k r).IsC2Plus) ∧
      (∀ X k, G X k ⟨0, hn⟩ = X) ∧
      (∀ X₁ X₂ k (u : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1)
          (j : Fin (Module.finrank ℝ (ℝ ∙ (u : EuclideanSpace ℝ (Fin n)))ᗮ)),
        G X₁ k (tailIdx hn u j) = G X₂ k (tailIdx hn u j)) ∧
      ∀ X, Tendsto (fun k ↦ mixedVolume (G X k)) atTop
        (𝓝 (mixedVolume (Function.update K i X))) := by
  let E := EuclideanSpace ℝ (Fin n)
  let T : Fin n → ConvexBody E := K ∘ Equiv.swap ⟨0, hn⟩ i
  have hex (r : Fin n) := exists_isC2Plus_seq_tendsto (T r)
  choose S hS_c2 hS_lim using hex
  let G (X : ConvexBody E) (k : ℕ) (r : Fin n) : ConvexBody E :=
    if r.val = 0 then X else S r k
  refine ⟨G, fun X k r hr ↦ ?_, fun X k ↦ by simp [G], fun X₁ X₂ k u j ↦ ?_, fun X ↦ ?_⟩
  · dsimp only [G]; rw [ite_eq_right_iff.mpr fun h ↦ (hr h).elim]; exact hS_c2 r k
  · simp [G, val_tailIdx]
  · rw [mixedVolume_update_eq_swap_zero hn K i X]
    have hlim : Tendsto (G X) atTop (𝓝 fun r : Fin n ↦ if r.val = 0 then X else T r) := by
      rw [tendsto_pi_nhds]; intro r; dsimp only [G]
      split_ifs with hr
      · exact tendsto_const_nhds
      · exact hS_lim r
    exact continuous_mixedVolume.continuousAt.tendsto.comp hlim

/-- Minkowski additivity of `ConvexBody.mixedVolume` in each slot `i`. -/
theorem mixedVolume_update_add {n : ℕ}
    (K : Fin n → ConvexBody (EuclideanSpace ℝ (Fin n))) (i : Fin n)
    (A B : ConvexBody (EuclideanSpace ℝ (Fin n))) :
    mixedVolume (Function.update K i (A + B)) =
      mixedVolume (Function.update K i A) + mixedVolume (Function.update K i B) := by
  have hn : 1 ≤ n := by have := i.isLt; omega
  obtain ⟨G, hG_c2, hG0, hG_tail, hG_lim⟩ := exists_tail_isC2Plus_approx hn K i
  refine tendsto_nhds_unique (hG_lim (A + B)) (((hG_lim A).add (hG_lim B)).congr fun k ↦ ?_)
  rw [mixedVolume_eq_integral_of_isC2Plus hn (hG_c2 (A + B) k),
    mixedVolume_eq_integral_of_isC2Plus hn (hG_c2 A k),
    mixedVolume_eq_integral_of_isC2Plus hn (hG_c2 B k), ← mul_add,
    ← integral_add (integrable_smoothMixedIntegrand hn (hG_c2 A k))
      (integrable_smoothMixedIntegrand hn (hG_c2 B k))]
  congr 1; refine integral_congr_ae (ae_of_all _ fun u ↦ ?_); dsimp only
  rw [hG0, hG0, hG0, innerSupportFun_add]
  have h1 : LinearMap.mixedDiscriminant
      (fun j ↦ tangentialHessian (G B k (tailIdx hn u j)).innerSupportFun (u : _)) =
    LinearMap.mixedDiscriminant
      (fun j ↦ tangentialHessian (G A k (tailIdx hn u j)).innerSupportFun (u : _)) := by
    congr 1; funext j; rw [hG_tail B A k u j]
  have h2 : LinearMap.mixedDiscriminant
      (fun j ↦ tangentialHessian (G (A + B) k (tailIdx hn u j)).innerSupportFun (u : _)) =
    LinearMap.mixedDiscriminant
      (fun j ↦ tangentialHessian (G A k (tailIdx hn u j)).innerSupportFun (u : _)) := by
    congr 1; funext j; rw [hG_tail (A + B) A k u j]
  rw [h1, h2, add_mul]

/-- Positive homogeneity of `ConvexBody.mixedVolume` in each slot `i` (`0 ≤ c`). -/
theorem mixedVolume_update_smul {n : ℕ}
    (K : Fin n → ConvexBody (EuclideanSpace ℝ (Fin n))) (i : Fin n)
    {c : ℝ} (hc : 0 ≤ c) (A : ConvexBody (EuclideanSpace ℝ (Fin n))) :
    mixedVolume (Function.update K i (c • A)) =
      c * mixedVolume (Function.update K i A) := by
  have hn : 1 ≤ n := by have := i.isLt; omega
  obtain ⟨G, hG_c2, hG0, hG_tail, hG_lim⟩ := exists_tail_isC2Plus_approx hn K i
  refine tendsto_nhds_unique (hG_lim (c • A)) (((hG_lim A).const_mul c).congr fun k ↦ ?_)
  rw [mixedVolume_eq_integral_of_isC2Plus hn (hG_c2 (c • A) k),
    mixedVolume_eq_integral_of_isC2Plus hn (hG_c2 A k), mul_left_comm, ← integral_const_mul c]
  congr 1; refine integral_congr_ae (ae_of_all _ fun u ↦ ?_); dsimp only
  rw [hG0, hG0, innerSupportFun_smul hc, mul_assoc]
  congr 2; congr 1; funext j; rw [hG_tail (c • A) A k u j]

/-- Replacing any argument of `ConvexBody.mixedVolume` by the singleton `{0}` yields `0`. -/
@[simp]
theorem mixedVolume_update_zero {n : ℕ}
    (K : Fin n → ConvexBody (EuclideanSpace ℝ (Fin n))) (i : Fin n) :
    mixedVolume (Function.update K i 0) = 0 := by
  have h0 : (0 : ConvexBody (EuclideanSpace ℝ (Fin n))) =
      (0 : ℝ) • (0 : ConvexBody (EuclideanSpace ℝ (Fin n))) :=
    SetLike.coe_injective (by
      rw [coe_smul, Set.zero_smul_set (0 : ConvexBody _).nonempty, coe_zero])
  rw [h0, mixedVolume_update_smul K i le_rfl, zero_mul]

/-- Joint positive homogeneity of `ConvexBody.mixedVolume` under slotwise nonnegative scaling. -/
theorem mixedVolume_smul {n : ℕ}
    (K : Fin n → ConvexBody (EuclideanSpace ℝ (Fin n)))
    {c : Fin n → ℝ} (hc : ∀ i, 0 ≤ c i) :
    mixedVolume (fun i ↦ c i • K i) = (∏ i : Fin n, c i) * mixedVolume K := by
  suffices h : ∀ s : Finset (Fin n),
      mixedVolume (fun i ↦ if i ∈ s then c i • K i else K i) =
        (∏ i ∈ s, c i) * mixedVolume K by
    simpa using h Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t hat ih =>
    have heq : (fun i ↦ if i ∈ insert a t then c i • K i else K i) =
        Function.update (fun i ↦ if i ∈ t then c i • K i else K i) a (c a • K a) := by
      funext i; by_cases hia : i = a
      · subst hia; simp
      · rw [Function.update_of_ne hia]; simp [hia]
    have hrestore : Function.update (fun i ↦ if i ∈ t then c i • K i else K i) a (K a) =
        fun i ↦ if i ∈ t then c i • K i else K i := by
      funext i; by_cases hia : i = a
      · subst hia; simp [hat]
      · rw [Function.update_of_ne hia]
    rw [heq, mixedVolume_update_smul _ a (hc a), hrestore, ih, Finset.prod_insert hat, mul_assoc]

private lemma mixedVolume_mono_update {n : ℕ}
    (K : Fin n → ConvexBody (EuclideanSpace ℝ (Fin n))) (i : Fin n)
    {A B : ConvexBody (EuclideanSpace ℝ (Fin n))} (hAB : A ≤ B) :
    mixedVolume (Function.update K i A) ≤ mixedVolume (Function.update K i B) := by
  let E := EuclideanSpace ℝ (Fin n)
  have hn : 1 ≤ n := by have := i.isLt; omega
  obtain ⟨G, hG_c2, hG0, hG_tail, hG_lim⟩ := exists_tail_isC2Plus_approx hn K i
  refine le_of_tendsto_of_tendsto (hG_lim A) (hG_lim B) (Filter.Eventually.of_forall fun k ↦ ?_)
  dsimp only
  rw [mixedVolume_eq_integral_of_isC2Plus hn (hG_c2 A k),
    mixedVolume_eq_integral_of_isC2Plus hn (hG_c2 B k)]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  refine integral_mono_ae (integrable_smoothMixedIntegrand hn (hG_c2 A k))
    (integrable_smoothMixedIntegrand hn (hG_c2 B k)) (ae_of_all _ fun u ↦ ?_)
  dsimp only; rw [hG0, hG0]
  have h1 : LinearMap.mixedDiscriminant
      (fun j ↦ tangentialHessian (G B k (tailIdx hn u j)).innerSupportFun (u : E)) =
    LinearMap.mixedDiscriminant
      (fun j ↦ tangentialHessian (G A k (tailIdx hn u j)).innerSupportFun (u : E)) := by
    congr 1; funext j; rw [hG_tail B A k u j]
  rw [h1]
  have hsupp_le : A.innerSupportFun (u : E) ≤ B.innerSupportFun (u : E) := by
    rw [innerSupportFun_eq_supportFun_toDual, innerSupportFun_eq_supportFun_toDual]
    exact le_iff_forall_supportFun_le.mp hAB _
  have hD_nn : 0 ≤ LinearMap.mixedDiscriminant
      (fun j ↦ tangentialHessian (G A k (tailIdx hn u j)).innerSupportFun (u : E)) := by
    refine LinearMap.mixedDiscriminant_nonneg_of_isPositive fun j ↦ ?_
    have hc2 := hG_c2 A k (tailIdx hn u j) (by rw [val_tailIdx]; omega)
    have hu_ne : (u : E) ≠ 0 := fun h0 ↦ by
      have := norm_eq_of_mem_sphere u; rw [h0, norm_zero] at this; norm_num at this
    refine ⟨tangentialHessian_isSymmetric (isC2Plus_iff.mp hc2).1 hu_ne, fun v ↦ ?_⟩
    by_cases hv : v = 0
    · subst hv; simp
    · exact (hc2.tangentialHessian_pos u hv).le
  exact mul_le_mul_of_nonneg_right hsupp_le hD_nn

/-- Slotwise inclusion monotonicity of `ConvexBody.mixedVolume`:
if `K₁ i ≤ K₂ i` for every `i`, then `mixedVolume K₁ ≤ mixedVolume K₂`. -/
theorem mixedVolume_mono {n : ℕ}
    {K₁ K₂ : Fin n → ConvexBody (EuclideanSpace ℝ (Fin n))}
    (h : ∀ i, K₁ i ≤ K₂ i) :
    mixedVolume K₁ ≤ mixedVolume K₂ := by
  suffices hstep : ∀ s : Finset (Fin n),
      mixedVolume K₁ ≤ mixedVolume (fun i ↦ if i ∈ s then K₂ i else K₁ i) by
    simpa using hstep Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t hat ih =>
    refine ih.trans ?_
    have hL : (fun i ↦ if i ∈ t then K₂ i else K₁ i) =
        Function.update (fun i ↦ if i ∈ t then K₂ i else K₁ i) a (K₁ a) := by
      funext i; by_cases hia : i = a
      · subst hia; simp [hat]
      · rw [Function.update_of_ne hia]
    have hR : (fun i ↦ if i ∈ insert a t then K₂ i else K₁ i) =
        Function.update (fun i ↦ if i ∈ t then K₂ i else K₁ i) a (K₂ a) := by
      funext i; by_cases hia : i = a
      · subst hia; simp
      · rw [Function.update_of_ne hia]; simp [hia]
    rw [hL, hR]
    exact mixedVolume_mono_update _ a (h a)

/-- Nonnegativity of `ConvexBody.mixedVolume` for all convex bodies in all dimensions `n`. -/
theorem mixedVolume_nonneg {n : ℕ}
    (K : Fin n → ConvexBody (EuclideanSpace ℝ (Fin n))) :
    0 ≤ mixedVolume K := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [mixedVolume_fin_zero]; exact zero_le_one
  · have hex (i : Fin n) : ∃ x : EuclideanSpace ℝ (Fin n), x ∈ K i := (K i).nonempty
    choose x hx using hex
    have h0_le (i : Fin n) : x i +ᵥ (0 : ConvexBody (EuclideanSpace ℝ (Fin n))) ≤ K i := by
      refine SetLike.coe_subset_coe.mp fun z hz ↦ ?_
      rw [coe_vadd, coe_zero, Set.mem_vadd_set] at hz
      rcases hz with ⟨_, ⟨⟩, rfl⟩
      simpa using hx i
    have hmono := mixedVolume_mono h0_le
    rw [mixedVolume_vadd] at hmono
    have hzero : mixedVolume (fun _ : Fin n ↦ (0 : ConvexBody (EuclideanSpace ℝ (Fin n)))) = 0 := by
      have heq : (fun _ : Fin n ↦ (0 : ConvexBody (EuclideanSpace ℝ (Fin n)))) =
          Function.update (fun _ : Fin n ↦ (0 : ConvexBody (EuclideanSpace ℝ (Fin n))))
            ⟨0, hn⟩ 0 := by
        funext i; by_cases hi : i = ⟨0, hn⟩ <;> simp [hi]
      rw [heq, mixedVolume_update_zero]
    rwa [hzero] at hmono

/-- Strict positivity of `ConvexBody.mixedVolume` when every body `K i` has nonempty interior. -/
theorem mixedVolume_pos_of_nonempty_interior {n : ℕ}
    {K : Fin n → ConvexBody (EuclideanSpace ℝ (Fin n))}
    (hK : ∀ i, (interior (K i : Set (EuclideanSpace ℝ (Fin n)))).Nonempty) :
    0 < mixedVolume K := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [mixedVolume_fin_zero]; exact zero_lt_one
  · have hball (i : Fin n) :
        ∃ (x : EuclideanSpace ℝ (Fin n)) (r : ℝ),
          0 < r ∧ x +ᵥ (r • closedUnitBall (EuclideanSpace ℝ (Fin n))) ≤ K i := by
      obtain ⟨x, hx⟩ := hK i
      obtain ⟨ε, hε, hsub⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hx)
      refine ⟨x, ε / 2, half_pos hε, SetLike.coe_subset_coe.mp fun z hz ↦ hsub ?_⟩
      rw [coe_vadd, coe_smul, coe_closedUnitBall, Set.mem_vadd_set] at hz
      rcases hz with ⟨y, hy, rfl⟩
      rw [Set.mem_smul_set] at hy
      rcases hy with ⟨w, hw, rfl⟩
      rw [mem_closedBall_zero_iff] at hw
      rw [vadd_eq_add, Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
        Real.norm_of_nonneg (half_pos hε).le]
      have : (ε / 2) * ‖w‖ ≤ (ε / 2) * 1 :=
        mul_le_mul_of_nonneg_left hw (half_pos hε).le
      linarith
    choose x r hr_pos hr_le using hball
    have hmono := mixedVolume_mono hr_le
    rw [mixedVolume_vadd, mixedVolume_smul _ (fun i ↦ (hr_pos i).le),
      mixedVolume_const hn, volume_real_closedUnitBall_eq] at hmono
    exact lt_of_lt_of_le
      (mul_pos (Finset.prod_pos fun i _ ↦ hr_pos i) (unitBallVol_pos n)) hmono

end MinkowskiPolynomialAndProperties

/-! ### Section 3: Quermassintegrals, mixed quermassintegrals, and intrinsic volumes -/

section QuermassintegralsAndIntrinsicVolumes

/-- The $k$-th mixed-volume quermassintegral
$$W_k(K) = V(K[n - k], B[k])$$
of a convex body `K` in `EuclideanSpace ℝ (Fin n)`. For `k ≥ n` all
slots are `closedUnitBall (EuclideanSpace ℝ (Fin n))`. Note `ConvexBody.quermassintegral` in
`PaperLib.Geometry.Convex.Quermassintegral` denotes $W_{n-k}(K)$ via Kubota's formula. -/
def quermassintegralMixed {n : ℕ} (k : ℕ)
    (K : ConvexBody (EuclideanSpace ℝ (Fin n))) : ℝ :=
  mixedVolume (fun r : Fin n ↦
    if r.val + k < n then K else closedUnitBall (EuclideanSpace ℝ (Fin n)))

/-- Definitional unfolding of `ConvexBody.quermassintegralMixed`. -/
theorem quermassintegralMixed_def {n : ℕ} (k : ℕ)
    (K : ConvexBody (EuclideanSpace ℝ (Fin n))) :
    quermassintegralMixed k K =
      mixedVolume (fun r : Fin n ↦
        if r.val + k < n then K else closedUnitBall (EuclideanSpace ℝ (Fin n))) := (rfl)

/-- For `1 ≤ n`, the `0`-th quermassintegral $W_0(K)$ equals `volume.real K`. -/
@[simp]
theorem quermassintegralMixed_zero {n : ℕ} (hn : 1 ≤ n)
    (K : ConvexBody (EuclideanSpace ℝ (Fin n))) :
    quermassintegralMixed 0 K =
      (volume : Measure (EuclideanSpace ℝ (Fin n))).real
        (K : Set (EuclideanSpace ℝ (Fin n))) := by
  rw [quermassintegralMixed_def]
  have heq : (fun r : Fin n ↦
        if r.val + 0 < n then K else closedUnitBall (EuclideanSpace ℝ (Fin n))) =
      fun _ ↦ K := by
    funext r; simp [r.isLt]
  rw [heq, mixedVolume_const hn]

/-- The $n$-th quermassintegral $W_n(K)$ equals the unit-ball volume $\kappa_n$. -/
@[simp]
theorem quermassintegralMixed_self {n : ℕ}
    (K : ConvexBody (EuclideanSpace ℝ (Fin n))) :
    quermassintegralMixed n K = unitBallVol n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [quermassintegralMixed_def, mixedVolume_fin_zero, unitBallVol_zero]
  · rw [quermassintegralMixed_def]
    have heq : (fun r : Fin n ↦
          if r.val + n < n then K else closedUnitBall (EuclideanSpace ℝ (Fin n))) =
        fun _ ↦ closedUnitBall (EuclideanSpace ℝ (Fin n)) := by
      funext r; have : ¬(r.val + n < n) := by omega
      simp [this]
    rw [heq, mixedVolume_const hn, volume_real_closedUnitBall_eq]

/-- Every quermassintegral $W_k(B)$ of the Euclidean unit ball equals $\kappa_n$. -/
@[simp]
theorem quermassintegralMixed_unitBall {n : ℕ} (k : ℕ) :
    quermassintegralMixed k (closedUnitBall (EuclideanSpace ℝ (Fin n))) = unitBallVol n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [quermassintegralMixed_def, mixedVolume_fin_zero, unitBallVol_zero]
  · rw [quermassintegralMixed_def]
    have heq : (fun r : Fin n ↦
          if r.val + k < n then closedUnitBall (EuclideanSpace ℝ (Fin n))
          else closedUnitBall (EuclideanSpace ℝ (Fin n))) =
        fun _ ↦ closedUnitBall (EuclideanSpace ℝ (Fin n)) := by funext r; simp
    rw [heq, mixedVolume_const hn, volume_real_closedUnitBall_eq]

/-- Homogeneous scaling of degree `n - k` for `ConvexBody.quermassintegralMixed` (`k ≤ n`,
`0 ≤ c`). -/
theorem quermassintegralMixed_smul {n k : ℕ} (hk : k ≤ n) {c : ℝ} (hc : 0 ≤ c)
    (K : ConvexBody (EuclideanSpace ℝ (Fin n))) :
    quermassintegralMixed k (c • K) = c ^ (n - k) * quermassintegralMixed k K := by
  rw [quermassintegralMixed_def, quermassintegralMixed_def]
  have heq : (fun r : Fin n ↦
        if r.val + k < n then c • K else closedUnitBall (EuclideanSpace ℝ (Fin n))) =
      fun r : Fin n ↦ (if r.val + k < n then c else 1) •
        (if r.val + k < n then K else closedUnitBall (EuclideanSpace ℝ (Fin n))) := by
    funext r; by_cases hr : r.val + k < n
    · simp [hr]
    · simp only [hr, ↓reduceIte]
      exact SetLike.coe_injective (by rw [coe_smul, one_smul])
  rw [heq, mixedVolume_smul _ fun r ↦ by split_ifs <;> linarith]
  congr 1
  rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const]
  have hcard : (Finset.univ.filter (fun r : Fin n ↦ r.val + k < n)).card = n - k := by
    have hbij : (Finset.univ.filter (fun r : Fin n ↦ r.val + k < n)).card =
        (Finset.univ : Finset (Fin (n - k))).card :=
      Finset.card_bij
        (fun r hr ↦ (⟨r.val, by have := (Finset.mem_filter.mp hr).2; omega⟩ : Fin (n - k)))
        (fun _ _ ↦ Finset.mem_univ _)
        (fun r₁ _ r₂ _ h ↦ Fin.ext (by simpa using congrArg Fin.val h))
        (fun j _ ↦ ⟨⟨j.val, by have := j.isLt; omega⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩, rfl⟩)
    rw [hbij, Finset.card_univ, Fintype.card_fin]
  rw [hcard]

/-- Translation invariance of `ConvexBody.quermassintegralMixed`. -/
@[simp, grind =]
theorem quermassintegralMixed_vadd {n : ℕ} (k : ℕ)
    (x : EuclideanSpace ℝ (Fin n)) (K : ConvexBody (EuclideanSpace ℝ (Fin n))) :
    quermassintegralMixed k (x +ᵥ K) = quermassintegralMixed k K := by
  rw [quermassintegralMixed_def, quermassintegralMixed_def]
  have heq : (fun r : Fin n ↦
        if r.val + k < n then x +ᵥ K else closedUnitBall (EuclideanSpace ℝ (Fin n))) =
      fun r : Fin n ↦ (if r.val + k < n then x else 0) +ᵥ
        (if r.val + k < n then K else closedUnitBall (EuclideanSpace ℝ (Fin n))) := by
    funext r; by_cases hr : r.val + k < n <;> simp [hr]
  rw [heq, mixedVolume_vadd]

private lemma map_closedUnitBall_linearIsometryEquiv {n : ℕ}
    (U : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n)) :
    (closedUnitBall (EuclideanSpace ℝ (Fin n))).map U.toLinearIsometry.toContinuousLinearMap =
      closedUnitBall (EuclideanSpace ℝ (Fin n)) := by
  apply SetLike.coe_injective
  ext y; rw [coe_map, coe_closedUnitBall]
  simp only [Set.mem_image, mem_closedBall_zero_iff]
  refine ⟨fun ⟨x, hx, hxy⟩ ↦ ?_, fun hy ↦ ⟨U.symm y, ?_, U.apply_symm_apply y⟩⟩
  · rw [← hxy]; exact (U.norm_map x).trans_le hx
  · exact (U.symm.norm_map y).trans_le hy

/-- `O(n)` invariance of `ConvexBody.quermassintegralMixed`. -/
theorem quermassintegralMixed_linearIsometryEquiv {n : ℕ} (k : ℕ)
    (U : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))
    (K : ConvexBody (EuclideanSpace ℝ (Fin n))) :
    quermassintegralMixed k (K.map U.toLinearIsometry.toContinuousLinearMap) =
      quermassintegralMixed k K := by
  rw [quermassintegralMixed_def, quermassintegralMixed_def]
  have heq : (fun r : Fin n ↦ if r.val + k < n
        then K.map U.toLinearIsometry.toContinuousLinearMap
        else closedUnitBall (EuclideanSpace ℝ (Fin n))) =
      fun r : Fin n ↦
        (if r.val + k < n then K else closedUnitBall (EuclideanSpace ℝ (Fin n))).map
          U.toLinearIsometry.toContinuousLinearMap := by
    funext r; by_cases hr : r.val + k < n
    · simp [hr]
    · simp [hr, map_closedUnitBall_linearIsometryEquiv U]
  rw [heq, mixedVolume_linearIsometryEquiv]

/-- Nonnegativity of `ConvexBody.quermassintegralMixed`. -/
theorem quermassintegralMixed_nonneg {n : ℕ} (k : ℕ)
    (K : ConvexBody (EuclideanSpace ℝ (Fin n))) :
    0 ≤ quermassintegralMixed k K :=
  mixedVolume_nonneg _

/-- Inclusion monotonicity of `ConvexBody.quermassintegralMixed`. -/
theorem quermassintegralMixed_mono {n : ℕ} (k : ℕ)
    {K L : ConvexBody (EuclideanSpace ℝ (Fin n))} (hKL : K ≤ L) :
    quermassintegralMixed k K ≤ quermassintegralMixed k L :=
  mixedVolume_mono fun r ↦ by split_ifs; exacts [hKL, le_rfl]

/-- Strict positivity of `ConvexBody.quermassintegralMixed` when `K` has nonempty interior. -/
theorem quermassintegralMixed_pos_of_nonempty_interior {n : ℕ} (k : ℕ)
    {K : ConvexBody (EuclideanSpace ℝ (Fin n))}
    (hK : (interior (K : Set (EuclideanSpace ℝ (Fin n)))).Nonempty) :
    0 < quermassintegralMixed k K :=
  mixedVolume_pos_of_nonempty_interior fun r ↦ by
    split_ifs; exacts [hK, interior_closedUnitBall_nonempty]

/-- **Mean-Width Spherical Integral Formula for $W_{n-1}(K)$**:
for `1 ≤ n` and every convex body `K` in `EuclideanSpace ℝ (Fin n)`,
$$W_{n-1}(K) = \frac{1}{n} \int_{S^{n-1}} h_K(u)\, d\sigma(u).$$ -/
theorem quermassintegralMixed_pred_eq_integral {n : ℕ} (hn : 1 ≤ n)
    (K : ConvexBody (EuclideanSpace ℝ (Fin n))) :
    quermassintegralMixed (n - 1) K =
      (1 / (n : ℝ)) *
        ∫ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
          K.innerSupportFun (u : EuclideanSpace ℝ (Fin n))
          ∂(volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere := by
  rw [quermassintegralMixed_def,
    mixedVolume_eq_integral_of_isC2Plus hn fun r hr ↦ by
      have : ¬(r.val + (n - 1) < n) := by omega
      simp only [this, ↓reduceIte]; exact isC2Plus_closedUnitBall n]
  congr 1; refine integral_congr_ae (ae_of_all _ fun u ↦ ?_); dsimp only
  have h0 : (0 : ℕ) + (n - 1) < n := by omega
  have htail (j : Fin (Module.finrank ℝ (ℝ ∙ (u : EuclideanSpace ℝ (Fin n)))ᗮ)) :
      ¬((tailIdx hn u j).val + (n - 1) < n) := by rw [val_tailIdx]; omega
  simp only [h0, ↓reduceIte, htail, tangentialHessian_closedUnitBall,
    LinearMap.mixedDiscriminant_id, mul_one]

/-- The $k$-th mixed quermassintegral
$$W_k(K, L) = V(K[n - k - 1], L, B[k])$$
of convex bodies `K, L` in `EuclideanSpace ℝ (Fin n)`. -/
def mixedQuermassintegral {n : ℕ} (k : ℕ)
    (K L : ConvexBody (EuclideanSpace ℝ (Fin n))) : ℝ :=
  mixedVolume (fun r : Fin n ↦
    if r.val + k + 1 < n then K
    else if r.val + k + 1 = n then L else closedUnitBall (EuclideanSpace ℝ (Fin n)))

/-- Definitional unfolding of `ConvexBody.mixedQuermassintegral`. -/
theorem mixedQuermassintegral_def {n : ℕ} (k : ℕ)
    (K L : ConvexBody (EuclideanSpace ℝ (Fin n))) :
    mixedQuermassintegral k K L =
      mixedVolume (fun r : Fin n ↦
        if r.val + k + 1 < n then K
        else if r.val + k + 1 = n then L else closedUnitBall (EuclideanSpace ℝ (Fin n))) := (rfl)

/-- Diagonal specialization: for every `k`, $W_k(K, K) = W_k(K)$ (`k < n` is the nondegenerate
range, and the equality in fact holds for all `k : ℕ`). -/
@[simp]
theorem mixedQuermassintegral_self {n : ℕ} (k : ℕ)
    (K : ConvexBody (EuclideanSpace ℝ (Fin n))) :
    mixedQuermassintegral k K K = quermassintegralMixed k K := by
  rw [mixedQuermassintegral_def, quermassintegralMixed_def]
  congr 1; funext r
  by_cases h1 : r.val + k + 1 < n
  · have h2 : r.val + k < n := by omega
    simp [h1, h2]
  · by_cases h2 : r.val + k + 1 = n
    · have h3 : r.val + k < n := by omega
      simp [h2, h3]
    · have h3 : ¬(r.val + k < n) := by omega
      simp [h1, h2, h3]

private lemma mixedQuermassTuple_eq_update {n k : ℕ} (hk : k < n)
    (K X : ConvexBody (EuclideanSpace ℝ (Fin n))) :
    (fun r : Fin n ↦
        if r.val + k + 1 < n then K
        else if r.val + k + 1 = n then X else closedUnitBall (EuclideanSpace ℝ (Fin n))) =
      Function.update
        (fun r : Fin n ↦ if r.val + k + 1 < n then K else closedUnitBall (EuclideanSpace ℝ (Fin n)))
        ⟨n - 1 - k, by omega⟩ X := by
  let i₀ : Fin n := ⟨n - 1 - k, by omega⟩
  funext r; by_cases hr : r = i₀
  · subst hr
    have h2 : i₀.val + k + 1 = n := by dsimp [i₀]; omega
    simp [h2, i₀]
  · rw [Function.update_of_ne hr]
    have hne : r.val + k + 1 ≠ n := fun h ↦ hr (Fin.ext (by dsimp [i₀]; omega))
    by_cases hlt : r.val + k + 1 < n <;> simp [hlt, hne]

/-- Minkowski additivity of `ConvexBody.mixedQuermassintegral` in its second body argument `L`
(`k < n`). -/
theorem mixedQuermassintegral_add_right {n k : ℕ} (hk : k < n)
    (K L₁ L₂ : ConvexBody (EuclideanSpace ℝ (Fin n))) :
    mixedQuermassintegral k K (L₁ + L₂) =
      mixedQuermassintegral k K L₁ + mixedQuermassintegral k K L₂ := by
  rw [mixedQuermassintegral_def, mixedQuermassintegral_def, mixedQuermassintegral_def,
    mixedQuermassTuple_eq_update hk K (L₁ + L₂),
    mixedQuermassTuple_eq_update hk K L₁,
    mixedQuermassTuple_eq_update hk K L₂,
    mixedVolume_update_add]

/-- Positive homogeneity of `ConvexBody.mixedQuermassintegral` in its second body argument `L`
(`k < n`, `0 ≤ c`). -/
theorem mixedQuermassintegral_smul_right {n k : ℕ} (hk : k < n) {c : ℝ} (hc : 0 ≤ c)
    (K L : ConvexBody (EuclideanSpace ℝ (Fin n))) :
    mixedQuermassintegral k K (c • L) = c * mixedQuermassintegral k K L := by
  rw [mixedQuermassintegral_def, mixedQuermassintegral_def,
    mixedQuermassTuple_eq_update hk K (c • L),
    mixedQuermassTuple_eq_update hk K L,
    mixedVolume_update_smul _ _ hc]

/-- Independent translation invariance of `ConvexBody.mixedQuermassintegral`. -/
@[simp, grind =]
theorem mixedQuermassintegral_vadd {n : ℕ} (k : ℕ)
    (x y : EuclideanSpace ℝ (Fin n))
    (K L : ConvexBody (EuclideanSpace ℝ (Fin n))) :
    mixedQuermassintegral k (x +ᵥ K) (y +ᵥ L) = mixedQuermassintegral k K L := by
  rw [mixedQuermassintegral_def, mixedQuermassintegral_def]
  have heq : (fun r : Fin n ↦
        if r.val + k + 1 < n then x +ᵥ K
        else if r.val + k + 1 = n then y +ᵥ L else closedUnitBall (EuclideanSpace ℝ (Fin n))) =
      fun r : Fin n ↦
        (if r.val + k + 1 < n then x else if r.val + k + 1 = n then y else 0) +ᵥ
          (if r.val + k + 1 < n then K
           else if r.val + k + 1 = n then L else closedUnitBall (EuclideanSpace ℝ (Fin n))) := by
    funext r; split_ifs <;> simp
  rw [heq, mixedVolume_vadd]

/-- Simultaneous `O(n)` invariance of `ConvexBody.mixedQuermassintegral`. -/
theorem mixedQuermassintegral_linearIsometryEquiv {n : ℕ} (k : ℕ)
    (U : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))
    (K L : ConvexBody (EuclideanSpace ℝ (Fin n))) :
    mixedQuermassintegral k
        (K.map U.toLinearIsometry.toContinuousLinearMap)
        (L.map U.toLinearIsometry.toContinuousLinearMap) =
      mixedQuermassintegral k K L := by
  rw [mixedQuermassintegral_def, mixedQuermassintegral_def]
  have heq : (fun r : Fin n ↦
        if r.val + k + 1 < n then K.map U.toLinearIsometry.toContinuousLinearMap
        else if r.val + k + 1 = n then L.map U.toLinearIsometry.toContinuousLinearMap
        else closedUnitBall (EuclideanSpace ℝ (Fin n))) =
      fun r : Fin n ↦
        (if r.val + k + 1 < n then K
         else if r.val + k + 1 = n then L else closedUnitBall (EuclideanSpace ℝ (Fin n))).map
          U.toLinearIsometry.toContinuousLinearMap := by
    funext r; split_ifs <;> simp [map_closedUnitBall_linearIsometryEquiv U]
  rw [heq, mixedVolume_linearIsometryEquiv]

/-- Nonnegativity of `ConvexBody.mixedQuermassintegral`. -/
theorem mixedQuermassintegral_nonneg {n : ℕ} (k : ℕ)
    (K L : ConvexBody (EuclideanSpace ℝ (Fin n))) :
    0 ≤ mixedQuermassintegral k K L :=
  mixedVolume_nonneg _

/-- Inclusion monotonicity of `ConvexBody.mixedQuermassintegral` in both arguments. -/
theorem mixedQuermassintegral_mono {n : ℕ} (k : ℕ)
    {K₁ K₂ L₁ L₂ : ConvexBody (EuclideanSpace ℝ (Fin n))}
    (hK : K₁ ≤ K₂) (hL : L₁ ≤ L₂) :
    mixedQuermassintegral k K₁ L₁ ≤ mixedQuermassintegral k K₂ L₂ :=
  mixedVolume_mono fun r ↦ by split_ifs; exacts [hK, hL, le_rfl]

/-- Strict positivity of `ConvexBody.mixedQuermassintegral` when `K` and `L` have nonempty
interior. -/
theorem mixedQuermassintegral_pos_of_nonempty_interior {n : ℕ} (k : ℕ)
    {K L : ConvexBody (EuclideanSpace ℝ (Fin n))}
    (hK : (interior (K : Set (EuclideanSpace ℝ (Fin n)))).Nonempty)
    (hL : (interior (L : Set (EuclideanSpace ℝ (Fin n)))).Nonempty) :
    0 < mixedQuermassintegral k K L :=
  mixedVolume_pos_of_nonempty_interior fun r ↦ by
    split_ifs; exacts [hK, hL, interior_closedUnitBall_nonempty]

/-- The $i$-th intrinsic volume
$$V_i(K) = \frac{\binom{n}{i}}{\kappa_{n - i}}\, W_{n - i}(K)$$
of a convex body `K` in `EuclideanSpace ℝ (Fin n)`. Note that the
denominator `unitBallVol (n - i)` is strictly positive for all `n, i: ℕ` by `unitBallVol_pos`. -/
def intrinsicVolume {n : ℕ} (i : ℕ)
    (K : ConvexBody (EuclideanSpace ℝ (Fin n))) : ℝ :=
  ((Nat.choose n i : ℝ) / unitBallVol (n - i)) * quermassintegralMixed (n - i) K

/-- Definitional unfolding of `ConvexBody.intrinsicVolume`. -/
theorem intrinsicVolume_def {n : ℕ} (i : ℕ)
    (K : ConvexBody (EuclideanSpace ℝ (Fin n))) :
    intrinsicVolume i K =
      ((Nat.choose n i : ℝ) / unitBallVol (n - i)) * quermassintegralMixed (n - i) K := (rfl)

/-- Clearing the strictly positive unit-ball denominator in `ConvexBody.intrinsicVolume`:
$\kappa_{n-i} V_i(K) = \binom{n}{i} W_{n-i}(K)$. -/
theorem unitBallVol_mul_intrinsicVolume {n : ℕ} (i : ℕ)
    (K : ConvexBody (EuclideanSpace ℝ (Fin n))) :
    unitBallVol (n - i) * intrinsicVolume i K =
      (Nat.choose n i : ℝ) * quermassintegralMixed (n - i) K := by
  rw [intrinsicVolume_def, ← mul_assoc, mul_div_cancel₀ _ (unitBallVol_pos (n - i)).ne']

/-- The `0`-th intrinsic volume (Euler characteristic) of any convex body `K` equals `1`. -/
@[simp]
theorem intrinsicVolume_zero {n : ℕ}
    (K : ConvexBody (EuclideanSpace ℝ (Fin n))) :
    intrinsicVolume 0 K = 1 := by
  rw [intrinsicVolume_def, Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one,
    quermassintegralMixed_self, div_mul_cancel₀ _ (unitBallVol_pos n).ne']

/-- For `1 ≤ n`, the top intrinsic volume $V_n(K)$ equals `volume.real K`. -/
@[simp]
theorem intrinsicVolume_self {n : ℕ} (hn : 1 ≤ n)
    (K : ConvexBody (EuclideanSpace ℝ (Fin n))) :
    intrinsicVolume n K =
      (volume : Measure (EuclideanSpace ℝ (Fin n))).real
        (K : Set (EuclideanSpace ℝ (Fin n))) := by
  rw [intrinsicVolume_def, Nat.sub_self, Nat.choose_self, Nat.cast_one, unitBallVol_zero,
    div_one, one_mul, quermassintegralMixed_zero hn]

/-- Homogeneous scaling of degree `i` for `ConvexBody.intrinsicVolume` (`i ≤ n`, `0 ≤ c`). -/
theorem intrinsicVolume_smul {n i : ℕ} (hi : i ≤ n) {c : ℝ} (hc : 0 ≤ c)
    (K : ConvexBody (EuclideanSpace ℝ (Fin n))) :
    intrinsicVolume i (c • K) = c ^ i * intrinsicVolume i K := by
  rw [intrinsicVolume_def, intrinsicVolume_def, quermassintegralMixed_smul (Nat.sub_le n i) hc,
    Nat.sub_sub_self hi, mul_left_comm]

/-- Translation invariance of `ConvexBody.intrinsicVolume`. -/
@[simp, grind =]
theorem intrinsicVolume_vadd {n : ℕ} (i : ℕ)
    (x : EuclideanSpace ℝ (Fin n)) (K : ConvexBody (EuclideanSpace ℝ (Fin n))) :
    intrinsicVolume i (x +ᵥ K) = intrinsicVolume i K := by
  rw [intrinsicVolume_def, intrinsicVolume_def, quermassintegralMixed_vadd]

/-- `O(n)` invariance of `ConvexBody.intrinsicVolume`. -/
theorem intrinsicVolume_linearIsometryEquiv {n : ℕ} (i : ℕ)
    (U : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))
    (K : ConvexBody (EuclideanSpace ℝ (Fin n))) :
    intrinsicVolume i (K.map U.toLinearIsometry.toContinuousLinearMap) =
      intrinsicVolume i K := by
  rw [intrinsicVolume_def, intrinsicVolume_def, quermassintegralMixed_linearIsometryEquiv]

/-- Nonnegativity of `ConvexBody.intrinsicVolume`. -/
theorem intrinsicVolume_nonneg {n : ℕ} (i : ℕ)
    (K : ConvexBody (EuclideanSpace ℝ (Fin n))) :
    0 ≤ intrinsicVolume i K := by
  rw [intrinsicVolume_def]
  exact mul_nonneg (div_nonneg (Nat.cast_nonneg _) (unitBallVol_pos _).le)
    (quermassintegralMixed_nonneg _ K)

/-- Inclusion monotonicity of `ConvexBody.intrinsicVolume`. -/
theorem intrinsicVolume_mono {n : ℕ} (i : ℕ)
    {K L : ConvexBody (EuclideanSpace ℝ (Fin n))} (hKL : K ≤ L) :
    intrinsicVolume i K ≤ intrinsicVolume i L := by
  rw [intrinsicVolume_def, intrinsicVolume_def]
  exact mul_le_mul_of_nonneg_left (quermassintegralMixed_mono _ hKL)
    (div_nonneg (Nat.cast_nonneg _) (unitBallVol_pos _).le)

/-- Strict positivity of `ConvexBody.intrinsicVolume` for `i ≤ n` when `K` has nonempty
interior. -/
theorem intrinsicVolume_pos_of_nonempty_interior {n i : ℕ} (hi : i ≤ n)
    {K : ConvexBody (EuclideanSpace ℝ (Fin n))}
    (hK : (interior (K : Set (EuclideanSpace ℝ (Fin n)))).Nonempty) :
    0 < intrinsicVolume i K := by
  rw [intrinsicVolume_def]
  exact mul_pos
    (div_pos (Nat.cast_pos.mpr (Nat.choose_pos hi)) (unitBallVol_pos _))
    (quermassintegralMixed_pos_of_nonempty_interior _ hK)

end QuermassintegralsAndIntrinsicVolumes

/-! ### Section 4: Concrete planar evaluation witnesses -/

section Witnesses

/-- Concrete planar witness: the first quermassintegral $W_1(B^2)$ of the unit disk in `ℝ²` equals
$\pi$. -/
theorem quermassintegralMixed_one_unitBall_fin_two :
    quermassintegralMixed 1 (closedUnitBall (EuclideanSpace ℝ (Fin 2))) = Real.pi := by
  rw [quermassintegralMixed_unitBall, unitBallVol_two]

/-- Concrete planar witness: the `0`-th mixed quermassintegral $W_0(B^2, (2 : ℝ) • B^2)$ in `ℝ²`
equals $2 \pi$. -/
theorem mixedQuermassintegral_zero_unitBall_fin_two :
    mixedQuermassintegral 0 (closedUnitBall (EuclideanSpace ℝ (Fin 2)))
      ((2 : ℝ) • closedUnitBall (EuclideanSpace ℝ (Fin 2))) = 2 * Real.pi := by
  rw [mixedQuermassintegral_smul_right (by omega) (by norm_num),
    mixedQuermassintegral_self, quermassintegralMixed_unitBall, unitBallVol_two]

/-- Concrete planar witness: the first intrinsic volume (half-perimeter) $V_1(B^2)$ of the unit
disk in `ℝ²` equals $\pi$. -/
theorem intrinsicVolume_one_unitBall_fin_two :
    intrinsicVolume 1 (closedUnitBall (EuclideanSpace ℝ (Fin 2))) = Real.pi := by
  rw [intrinsicVolume_def, show 2 - 1 = 1 from rfl, quermassintegralMixed_unitBall,
    unitBallVol_two, unitBallVol_one, show Nat.choose 2 1 = 2 from rfl]
  norm_num

end Witnesses

end ConvexBody
