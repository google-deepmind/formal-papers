module

public import TauCeti.Topology.MetricSpace.Intrinsic.Basic

/-!
# Intrinsic Pseudometrics on Ambient Topological Spaces

Given a topological space `X` equipped with a pseudometric `d : PseudoMetricSpace X` whose
induced topology need not coincide with `[TopologicalSpace X]`, `Metric.pathLength d γ` is the
supremum of discrete `d`-variation sums over finite monotone partitions of `[0, 1]`, and
`Metric.intrinsicDist d x y` is the infimum of `Metric.pathLength d γ` over ambient-continuous
paths joining `x` to `y`. Defining `Metric.pathLength` directly as a partition supremum avoids a
`TopologicalSpace` diamond with `eVariationOn` while agreeing with `eVariationOn` and
`TauCeti.intrinsicEDist` whenever `X` carries a single ambient `PseudoMetricSpace`. Moreover, local
equality of two pseudometrics along a path (or on neighborhoods of every point) globalizes to
equality of path lengths and intrinsic distances on `X` and on arbitrary subspaces.

## Main declarations

- `Metric.pathLength`, `Metric.pathLength_def`, `Metric.sum_ofReal_dist_le_pathLength`,
  `Metric.pathLength_eq_iSup_monotone`, `Metric.edist_le_pathLength`, `Metric.pathLength_refl`,
  `Metric.pathLength_symm`, `Metric.pathLength_trans`, `Metric.pathLength_cast`,
  `Metric.pathLength_reparam`, `Metric.pathLength_mono`, `Metric.pathLength_congr_dist`,
  `Metric.pathLength_map_induced`, `Metric.pathLength_map_le_of_dist_le`,
  `Metric.pathLength_eq_eVariationOn`, `Metric.intrinsicDist`, `Metric.intrinsicDist_def`,
  `Metric.intrinsicDist_le_pathLength`, `Metric.le_intrinsicDist_iff`,
  `Metric.intrinsicDist_lt_iff`, `Metric.intrinsicDist_eq_top_of_not_joined`,
  `Metric.edist_le_intrinsicDist`, `Metric.intrinsicDist_self`, `Metric.intrinsicDist_comm`,
  `Metric.intrinsicDist_triangle`, `Metric.intrinsicDist_mono`, `Metric.intrinsicDist_map_le`,
  `Metric.intrinsicDist_map_le_of_dist_le`, `Metric.intrinsicDist_map_le_of_joined`,
  `Metric.intrinsicDist_le_subspace`, `Metric.intrinsicDist_eq_tauCeti_intrinsicEDist`,
  `Metric.IsIntrinsicGeodesic`, `Metric.isIntrinsicGeodesic_def`, `Metric.isIntrinsicGeodesic_iff`,
  `Metric.isIntrinsicGeodesic_refl`, `Metric.isIntrinsicGeodesic_symm`,
  `Metric.isIntrinsicGeodesic_of_pathLength_le`, `Metric.isIntrinsicGeodesic_of_pathLength_eq_dist`
- `Metric.exists_subordinate_partition_dist_eq`, `Metric.pathLength_le_of_local_eq`,
  `Metric.pathLength_eq_of_local_eq`, `Metric.pathLength_eq_of_nhds_eq`,
  `Metric.intrinsicDist_eq_of_local_eq`, `Metric.intrinsicDist_eq_of_nhds_eq`,
  `Metric.intrinsicDist_induced_eq_of_local_eq`
- `Metric.truncatedPseudoMetric`, `Metric.truncatedPseudoMetric_dist`,
  `Metric.intrinsicDist_truncatedPseudoMetric`, `Metric.intrinsicDist_eq_top_of_discrete`,
  `Metric.truncatedRealDist_zero_two`, `Metric.intrinsicDist_real`,
  `Metric.intrinsicDist_truncatedReal_zero_two`, `Metric.intrinsicDist_discrete_real_zero_one`,
  `Metric.foldedRealPseudoMetric`, `Metric.foldedRealPseudoMetric_dist_zero_one`,
  `Metric.intrinsicDist_foldedRealPseudoMetric_zero_one`,
  `Metric.isIntrinsicGeodesic_segment_zero_two_real`,
  `Metric.not_isIntrinsicGeodesic_folded_loop_real`

## References

* David Beers, Gillian Grindstaff, *Intrinsic Bottleneck Distance for Merge Trees*,
  arXiv:2509.02755 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Set Filter
open scoped ENNReal NNReal Topology unitInterval

namespace Metric

/-! ### Path length and the induced intrinsic pseudometric -/

section Core

variable {X : Type*} [TopologicalSpace X] (d : PseudoMetricSpace X)

/-- The length of a continuous path `γ : Path a b` with respect to a pseudometric `d` on `X`
(whose topology may differ from `[TopologicalSpace X]`), defined as the supremum over finite
monotone partitions `0 = t₀ ≤ t₁ ≤ ⋯ ≤ tₙ = 1` of `[0, 1]` of
`∑ i, ENNReal.ofReal (d.dist (γ (t i)) (γ (t (i + 1))))`. -/
noncomputable def pathLength {a b : X} (γ : Path a b) : ℝ≥0∞ :=
  ⨆ p : Σ n : ℕ, { t : Fin (n + 1) → I // Monotone t ∧ t 0 = 0 ∧ t (Fin.last n) = 1 },
    ∑ i : Fin p.1, ENNReal.ofReal (d.dist (γ (p.2.val i.castSucc)) (γ (p.2.val i.succ)))

/-- Definitional unfolding of `Metric.pathLength`. -/
theorem pathLength_def {a b : X} (γ : Path a b) :
    pathLength d γ =
      ⨆ p : Σ n : ℕ, { t : Fin (n + 1) → I // Monotone t ∧ t 0 = 0 ∧ t (Fin.last n) = 1 },
        ∑ i : Fin p.1, ENNReal.ofReal (d.dist (γ (p.2.val i.castSucc)) (γ (p.2.val i.succ))) := rfl

/-- Any finite monotone partition of `[0, 1]` bounds `Metric.pathLength` from below. -/
theorem sum_ofReal_dist_le_pathLength {a b : X} (γ : Path a b) {n : ℕ} (t : Fin (n + 1) → I)
    (ht : Monotone t) (ht0 : t 0 = 0) (ht1 : t (Fin.last n) = 1) :
    ∑ i : Fin n, ENNReal.ofReal (d.dist (γ (t i.castSucc)) (γ (t i.succ))) ≤ pathLength d γ :=
  le_iSup_of_le ⟨n, t, ht, ht0, ht1⟩ le_rfl

/-- `Metric.pathLength` coincides with the supremum over all finite monotone chains in `I`,
without endpoint constraints. -/
theorem pathLength_eq_iSup_monotone {a b : X} (γ : Path a b) :
    pathLength d γ =
      ⨆ p : Σ n : ℕ, { t : Fin (n + 1) → I // Monotone t },
        ∑ i : Fin p.1, ENNReal.ofReal (d.dist (γ (p.2.val i.castSucc)) (γ (p.2.val i.succ))) := by
  refine le_antisymm (iSup_le fun ⟨n, t, ht, _, _⟩ ↦ le_iSup_of_le ⟨n, t, ht⟩ le_rfl) ?_
  refine iSup_le fun ⟨n, t, ht⟩ ↦ ?_
  let s : Fin (n + 3) → I := Fin.cons (α := fun _ ↦ I) 0 (Fin.snoc t 1)
  have hsnoc : Monotone (Fin.snoc t (1 : I)) := Fin.monotone_iff_le_succ.mpr <| Fin.lastCases
    (by simp [Fin.snoc_castSucc, Fin.snoc_last, unitInterval.le_one'])
    fun j ↦ by
      rw [Fin.succ_castSucc, Fin.snoc_castSucc, Fin.snoc_castSucc]
      exact ht j.castSucc_le_succ
  have hs_mono : Monotone s := Fin.monotone_iff_le_succ.mpr <| Fin.cases (by simp [s]) fun i ↦ by
    rw [← Fin.succ_castSucc]; simp only [s, Fin.cons_succ]; exact hsnoc i.castSucc_le_succ
  have hs1 : s (Fin.last (n + 2)) = 1 := by
    change Fin.cons (α := fun _ ↦ I) 0 (Fin.snoc t 1) (Fin.last (n + 1)).succ = 1
    rw [Fin.cons_succ, Fin.snoc_last]
  have hsplit :
      ∑ i : Fin n, ENNReal.ofReal (d.dist (γ (t i.castSucc)) (γ (t i.succ))) ≤
        ∑ j : Fin (n + 2), ENNReal.ofReal (d.dist (γ (s j.castSucc)) (γ (s j.succ))) := by
    rw [Fin.sum_univ_succ, Fin.sum_univ_castSucc]
    refine le_add_of_nonneg_of_le bot_le (le_add_of_le_of_nonneg (le_of_eq ?_) bot_le)
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    change ENNReal.ofReal (d.dist (γ (t i.castSucc)) (γ (t i.succ))) =
      ENNReal.ofReal (d.dist (γ (s i.castSucc.succ.castSucc)) (γ (s i.castSucc.succ.succ)))
    rw [← Fin.succ_castSucc i.castSucc, Fin.succ_castSucc i]
    simp only [s, Fin.cons_succ, Fin.snoc_castSucc]
  exact hsplit.trans (sum_ofReal_dist_le_pathLength d γ s hs_mono (Fin.cons_zero _ _) hs1)

/-- The `d`-distance between the endpoints of a continuous path is bounded above by its
`d`-length. -/
theorem edist_le_pathLength {a b : X} (γ : Path a b) :
    ENNReal.ofReal (d.dist a b) ≤ pathLength d γ := by
  let t : Fin 2 → I := fun i ↦ if i = 0 then 0 else 1
  have ht : Monotone t := fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all [t]
  simpa [t, γ.source, γ.target] using
    sum_ofReal_dist_le_pathLength d γ t ht (by simp [t]) (by simp [t])

/-- A constant path has zero `d`-length. -/
@[simp, grind =]
theorem pathLength_refl (a : X) : pathLength d (Path.refl a) = 0 := by
  rw [pathLength_def, ENNReal.iSup_eq_zero]
  exact fun ⟨_, _, _⟩ ↦ Finset.sum_eq_zero fun _ _ ↦ by simp

private lemma pathLength_symm_le {a b : X} (γ : Path a b) :
    pathLength d γ.symm ≤ pathLength d γ := by
  refine iSup_le fun ⟨n, t, ht, ht0, ht1⟩ ↦ ?_
  let s : Fin (n + 1) → I := fun i ↦ unitInterval.symm (t i.rev)
  rw [show ∑ i : Fin n, ENNReal.ofReal (d.dist (γ.symm (t i.castSucc)) (γ.symm (t i.succ))) =
      ∑ j : Fin n, ENNReal.ofReal (d.dist (γ (s j.castSucc)) (γ (s j.succ))) from by
    rw [← Equiv.sum_comp Fin.revPerm]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Fin.revPerm_apply, Path.symm_apply, Path.symm_apply, ← Fin.rev_succ, ← Fin.rev_castSucc,
      d.dist_comm]; rfl]
  exact sum_ofReal_dist_le_pathLength d γ s (fun _ _ hij ↦ unitInterval.symm_le_symm.mpr
    (ht (Fin.rev_le_rev.mpr hij))) (by simp [s, ht1]) (by simp [s, Fin.rev_last, ht0])

/-- Reversing a path preserves its `d`-length. -/
@[simp, grind =]
theorem pathLength_symm {a b : X} (γ : Path a b) : pathLength d γ.symm = pathLength d γ :=
  le_antisymm (pathLength_symm_le d γ) (by simpa using pathLength_symm_le d γ.symm)

private lemma path_trans_le_half {a b c : X} (γ : Path a b) (δ : Path b c)
    {t : I} (ht : (t : ℝ) ≤ 1 / 2) :
    (γ.trans δ) t = γ ⟨2 * t, ⟨mul_nonneg zero_le_two t.property.1, by linarith⟩⟩ := by
  simp only [Path.trans_apply, ht, ↓reduceDIte]

private lemma path_trans_half_le {a b c : X} (γ : Path a b) (δ : Path b c)
    {t : I} (ht : 1 / 2 ≤ (t : ℝ)) :
    (γ.trans δ) t = δ ⟨2 * t - 1, unitInterval.two_mul_sub_one_mem_iff.mpr ⟨ht, t.property.2⟩⟩ := by
  rw [Path.trans_apply]; split_ifs with h
  · have ht_eq : (t : ℝ) = 1 / 2 := le_antisymm h ht
    rw [show (⟨2 * (t : ℝ), (unitInterval.mul_pos_mem_iff zero_lt_two).2 ⟨t.property.1, h⟩⟩ : I) =
      1 from
        Subtype.ext (by simp [ht_eq]),
      show (⟨2 * (t : ℝ) - 1, unitInterval.two_mul_sub_one_mem_iff.mpr ⟨ht, t.property.2⟩⟩ : I) =
        0 from
        Subtype.ext (by simp [ht_eq]), γ.target, δ.source]
  · rfl

private noncomputable def clampL (u : I) : I := ⟨2 * min (u : ℝ) (1 / 2),
  ⟨mul_nonneg zero_le_two (le_min u.property.1 (by norm_num)),
    by linarith [min_le_right (u : ℝ) (1 / 2)]⟩⟩

private noncomputable def clampR (u : I) : I :=
  ⟨2 * max (u : ℝ) (1 / 2) - 1, ⟨by linarith [le_max_right (u : ℝ) (1 / 2)],
    by linarith [max_le u.property.2 (by norm_num : (1 / 2 : ℝ) ≤ 1)]⟩⟩

private noncomputable def halfL (u : I) : I :=
  ⟨(u : ℝ) / 2, ⟨div_nonneg u.property.1 zero_le_two, by linarith [u.property.2]⟩⟩

private noncomputable def halfR (u : I) : I :=
  ⟨1 / 2 + (u : ℝ) / 2, ⟨by linarith [u.property.1], by linarith [u.property.2]⟩⟩

private lemma trans_halfL {a b c : X} (γ : Path a b) (δ : Path b c) (u : I) :
    (γ.trans δ) (halfL u) = γ u :=
  (path_trans_le_half γ δ (by dsimp [halfL]; linarith [u.property.2])).trans
    (congrArg γ (Subtype.ext (by dsimp [halfL]; ring)))

private lemma trans_halfR {a b c : X} (γ : Path a b) (δ : Path b c) (u : I) :
    (γ.trans δ) (halfR u) = δ u :=
  (path_trans_half_le γ δ (by dsimp [halfR]; linarith [u.property.1])).trans
    (congrArg δ (Subtype.ext (by dsimp [halfR]; ring)))

/-- Concatenating two paths adds their `d`-lengths. -/
@[simp, grind =]
theorem pathLength_trans {a b c : X} (γ : Path a b) (δ : Path b c) :
    pathLength d (γ.trans δ) = pathLength d γ + pathLength d δ := by
  refine le_antisymm ?_ ?_
  · refine iSup_le fun ⟨n, t, ht, ht0, ht1⟩ ↦ ?_
    let t₁ : Fin (n + 1) → I := clampL ∘ t
    let t₂ : Fin (n + 1) → I := clampR ∘ t
    have hL1 {u : I} (h : (u : ℝ) ≤ 1 / 2) :
        clampL u = ⟨2 * u, ⟨mul_nonneg zero_le_two u.property.1, by linarith⟩⟩ :=
      Subtype.ext (by dsimp [clampL]; rw [min_eq_left h])
    have hG1 {u : I} (h : 1 / 2 ≤ (u : ℝ)) : clampL u = 1 :=
      Subtype.ext (by dsimp [clampL]; rw [min_eq_right h]; norm_num)
    have hL2 {u : I} (h : (u : ℝ) ≤ 1 / 2) : clampR u = 0 :=
      Subtype.ext (by dsimp [clampR]; rw [max_eq_right h]; norm_num)
    have hG2 {u : I} (h : 1 / 2 ≤ (u : ℝ)) :
        clampR u = ⟨2 * u - 1, unitInterval.two_mul_sub_one_mem_iff.mpr ⟨h, u.property.2⟩⟩ :=
      Subtype.ext (by dsimp [clampR]; rw [max_eq_left h])
    have hterm (i : Fin n) :
        ENNReal.ofReal (d.dist ((γ.trans δ) (t i.castSucc)) ((γ.trans δ) (t i.succ))) ≤
          ENNReal.ofReal (d.dist (γ (t₁ i.castSucc)) (γ (t₁ i.succ))) +
            ENNReal.ofReal (d.dist (δ (t₂ i.castSucc)) (δ (t₂ i.succ))) := by
      dsimp only [t₁, t₂, Function.comp_apply]
      rcases le_or_gt (t i.succ : ℝ) (1 / 2) with hv | hv
      · have hu : (t i.castSucc : ℝ) ≤ 1 / 2 :=
          (Subtype.coe_le_coe.mpr (ht i.castSucc_le_succ)).trans hv
        rw [path_trans_le_half γ δ hu, path_trans_le_half γ δ hv, hL1 hu, hL1 hv, hL2 hu, hL2 hv,
          d.dist_self, ENNReal.ofReal_zero]; simp only [add_zero]; rfl
      · rcases le_or_gt (1 / 2 : ℝ) (t i.castSucc) with hu | hu
        · have hv' : 1 / 2 ≤ (t i.succ : ℝ) :=
            hu.trans (Subtype.coe_le_coe.mpr (ht i.castSucc_le_succ))
          rw [path_trans_half_le γ δ hu, path_trans_half_le γ δ hv', hG1 hu, hG1 hv', hG2 hu,
            hG2 hv', d.dist_self, ENNReal.ofReal_zero]; simp only [zero_add]; rfl
        · rw [path_trans_le_half γ δ hu.le, path_trans_half_le γ δ hv.le, hL1 hu.le, hG1 hv.le,
            hL2 hu.le, hG2 hv.le, γ.target, δ.source, ← ENNReal.ofReal_add dist_nonneg dist_nonneg]
          exact ENNReal.ofReal_le_ofReal (d.dist_triangle _ b _)
    calc ∑ i : Fin n, ENNReal.ofReal (d.dist ((γ.trans δ) (t i.castSucc)) ((γ.trans δ) (t i.succ)))
        ≤ (∑ i : Fin n, ENNReal.ofReal (d.dist (γ (t₁ i.castSucc)) (γ (t₁ i.succ)))) +
            ∑ i : Fin n, ENNReal.ofReal (d.dist (δ (t₂ i.castSucc)) (δ (t₂ i.succ))) := by
          rw [← Finset.sum_add_distrib]; exact Finset.sum_le_sum fun i _ ↦ hterm i
      _ ≤ pathLength d γ + pathLength d δ := add_le_add
          (sum_ofReal_dist_le_pathLength d γ t₁ (fun _ _ h ↦ Subtype.coe_le_coe.mp
            (mul_le_mul_of_nonneg_left (min_le_min_right _ (Subtype.coe_le_coe.mpr (ht h)))
              zero_le_two))
            (Subtype.ext (by simp [t₁, clampL, ht0]))
            (Subtype.ext (by simp [t₁, clampL, ht1]; norm_num)))
          (sum_ofReal_dist_le_pathLength d δ t₂ (fun _ _ h ↦ Subtype.coe_le_coe.mp
            (sub_le_sub_right (mul_le_mul_of_nonneg_left (max_le_max_right _
              (Subtype.coe_le_coe.mpr (ht h))) zero_le_two) 1))
            (Subtype.ext (by simp [t₂, clampR, ht0]))
            (Subtype.ext (by simp [t₂, clampR, ht1]; norm_num)))
  · have : Nonempty
        (Σ n : ℕ, { t : Fin (n + 1) → I // Monotone t ∧ t 0 = 0 ∧ t (Fin.last n) = 1 }) :=
      ⟨⟨1, fun i ↦ if i = 0 then 0 else 1, fun i j _ ↦ by fin_cases i <;> fin_cases j <;> simp_all,
        rfl, rfl⟩⟩
    refine ENNReal.iSup_add_iSup_le ?_
    rintro ⟨n, t, ht, ht0, ht1⟩ ⟨m, s, hs, hs0, hs1⟩
    let r : Fin (n + m + 1) → I := fun k ↦ if hk : k.val ≤ n then
      halfL (t ⟨k.val, Nat.lt_succ_of_le hk⟩) else halfR (s ⟨k.val - n, by omega⟩)
    have hr_left (i : Fin (n + 1)) : r ⟨i.val, by omega⟩ = halfL (t i) := by
      simp only [r, Nat.le_of_lt_succ i.isLt, ↓reduceDIte]
    have hr_right (j : Fin (m + 1)) : r ⟨n + j.val, by omega⟩ = halfR (s j) := by
      by_cases hj : j.val = 0
      · obtain rfl : j = 0 := Fin.ext hj
        simp only [r, Fin.val_zero, add_zero, le_refl, ↓reduceDIte, hs0]
        rw [show (⟨n, Nat.lt_succ_self n⟩ : Fin (n + 1)) = Fin.last n from Fin.ext rfl, ht1]
        exact Subtype.ext (by dsimp [halfL, halfR]; norm_num)
      · simp only [r, show ¬ n + j.val ≤ n by omega, ↓reduceDIte]; congr 2; exact Fin.ext (by simp)
    have hr_mono : Monotone r := Fin.monotone_iff_le_succ.mpr fun k ↦ by
      by_cases hk : k.val < n
      · rw [show k.castSucc = ⟨k.val, by omega⟩ from Fin.ext rfl,
          show k.succ = ⟨k.val + 1, by omega⟩ from Fin.ext rfl,
          hr_left ⟨k.val, by omega⟩, hr_left ⟨k.val + 1, by omega⟩]
        exact Subtype.coe_le_coe.mp (div_le_div_of_nonneg_right
          (Subtype.coe_le_coe.mpr (ht (Fin.mk_le_mk.mpr (Nat.le_succ _)))) zero_le_two)
      · rw [show k.castSucc = ⟨n + (k.val - n), by omega⟩ from Fin.ext (by simp; omega),
          show k.succ = ⟨n + (k.val - n + 1), by omega⟩ from Fin.ext (by simp; omega),
          hr_right ⟨k.val - n, by omega⟩, hr_right ⟨k.val - n + 1, by omega⟩]
        exact Subtype.coe_le_coe.mp (add_le_add_right (div_le_div_of_nonneg_right
          (Subtype.coe_le_coe.mpr (hs (Fin.mk_le_mk.mpr (Nat.le_succ _)))) zero_le_two) _)
    rw [show (∑ i : Fin n, ENNReal.ofReal (d.dist (γ (t i.castSucc)) (γ (t i.succ)))) +
          (∑ j : Fin m, ENNReal.ofReal (d.dist (δ (s j.castSucc)) (δ (s j.succ)))) =
          ∑ k : Fin (n + m), ENNReal.ofReal (d.dist ((γ.trans δ) (r k.castSucc))
            ((γ.trans δ) (r k.succ))) from by
      rw [Fin.sum_univ_add]; congr 1
      · refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [show (Fin.castAdd m i).castSucc = ⟨i.castSucc.val, by omega⟩ from Fin.ext rfl,
          show (Fin.castAdd m i).succ = ⟨i.succ.val, by omega⟩ from Fin.ext rfl,
          hr_left i.castSucc, hr_left i.succ, trans_halfL, trans_halfL]
      · refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [show (Fin.natAdd n j).castSucc = ⟨n + j.castSucc.val, by omega⟩ from Fin.ext rfl,
          show (Fin.natAdd n j).succ = ⟨n + j.succ.val, by omega⟩ from Fin.ext (by simp; omega),
          hr_right j.castSucc, hr_right j.succ, trans_halfR, trans_halfR]]
    exact sum_ofReal_dist_le_pathLength d (γ.trans δ) r hr_mono
      (Subtype.ext <| by
        have h := hr_left 0; dsimp [halfL] at h; simpa [ht0] using congrArg Subtype.val h)
      (by
        rw [show (Fin.last (n + m) : Fin (n + m + 1)) = ⟨n + (Fin.last m).val, by omega⟩ from
          Fin.ext (by simp), hr_right (Fin.last m), hs1]
        exact Subtype.ext (by dsimp [halfR]; norm_num))

/-- Casting the endpoints of a path preserves its `d`-length. -/
@[simp]
theorem pathLength_cast {a b a' b' : X} (γ : Path a b) (ha : a' = a) (hb : b' = b) :
    pathLength d (γ.cast ha hb) = pathLength d γ := by subst ha hb; rfl

/-- Increasing continuous endpoint-fixing reparametrization preserves `d`-length. -/
@[simp]
theorem pathLength_reparam {a b : X} (γ : Path a b) {f : I → I} (hf : Monotone f)
    (hc : Continuous f) (h0 : f 0 = 0) (h1 : f 1 = 1) :
    pathLength d (γ.reparam f hc h0 h1) = pathLength d γ := by
  refine le_antisymm (iSup_le fun ⟨_, t, ht, ht0, ht1⟩ ↦ sum_ofReal_dist_le_pathLength d γ
    (f ∘ t) (hf.comp ht) (by simp [ht0, h0]) (by simp [ht1, h1])) ?_
  have hsurj : Function.Surjective f := range_eq_univ.mp <| by
    rw [unitInterval.univ_eq_Icc, ← h0, ← h1,
      ← hc.continuousOn.image_Icc_of_monotoneOn zero_le_one (hf.monotoneOn _),
      ← unitInterval.univ_eq_Icc, image_univ]
  refine iSup_le fun ⟨n, t, ht, ht0, ht1⟩ ↦ ?_
  classical
  let g : Fin (n + 1) → I := fun i ↦
    if i = 0 then 0 else if i = Fin.last n then 1 else Classical.choose (hsurj (t i))
  have hfg (i : Fin (n + 1)) : f (g i) = t i := by
    dsimp only [g]; split_ifs with h0i h1i
    · rw [h0i, ht0, h0]
    · rw [h1i, ht1, h1]
    · exact Classical.choose_spec (hsurj (t i))
  let s : Fin (n + 1) → I := fun i ↦ (Finset.Iic i).sup' Finset.nonempty_Iic g
  have hfs (i : Fin (n + 1)) : f (s i) = t i := by
    apply le_antisymm
    · obtain ⟨j, hj, hsup⟩ := Finset.exists_mem_eq_sup' (Finset.nonempty_Iic (a := i)) g
      exact (hsup ▸ hfg j) ▸ ht (Finset.mem_Iic.mp hj)
    · exact (hfg i).symm.trans_le (hf (Finset.le_sup' g (Finset.mem_Iic.mpr le_rfl)))
  rw [show ∑ i : Fin n, ENNReal.ofReal (d.dist (γ (t i.castSucc)) (γ (t i.succ))) =
      ∑ i : Fin n, ENNReal.ofReal (d.dist ((γ.reparam f hc h0 h1) (s i.castSucc))
        ((γ.reparam f hc h0 h1) (s i.succ))) from
    Finset.sum_congr rfl fun i _ ↦ by simp only [Path.coe_reparam, Function.comp_apply, hfs]]
  exact sum_ofReal_dist_le_pathLength d (γ.reparam f hc h0 h1) s (fun _ _ hij ↦
    Finset.sup'_le _ _ fun _ hk ↦ Finset.le_sup' g (Finset.Iic_subset_Iic.mpr hij hk))
    (by have : Finset.Iic (0 : Fin (n + 1)) = {0} := by ext k; simp
        simp [s, this, g])
    (le_antisymm unitInterval.le_one' <| by
      have h0l : Fin.last n ≠ 0 := fun h0l ↦ zero_ne_one (by rw [← ht0, ← h0l, ht1])
      rw [← show g (Fin.last n) = 1 by simp [g, h0l]]
      exact Finset.le_sup' g (Finset.mem_Iic.mpr le_rfl))

/-- Monotonicity of `Metric.pathLength` under pointwise domination of pseudometrics. -/
theorem pathLength_mono {d₁ d₂ : PseudoMetricSpace X} (hle : ∀ x y : X, d₁.dist x y ≤ d₂.dist x y)
    {a b : X} (γ : Path a b) : pathLength d₁ γ ≤ pathLength d₂ γ :=
  iSup_le fun ⟨_n, t, ht, ht0, ht1⟩ ↦ (Finset.sum_le_sum fun _ _ ↦
    ENNReal.ofReal_le_ofReal (hle _ _)).trans (sum_ofReal_dist_le_pathLength d₂ γ t ht ht0 ht1)

/-- If two pseudometrics have equal distance functions, they assign the same length to every
path. -/
theorem pathLength_congr_dist {d₁ d₂ : PseudoMetricSpace X}
    (heq : ∀ x y : X, d₁.dist x y = d₂.dist x y) {a b : X} (γ : Path a b) :
    pathLength d₁ γ = pathLength d₂ γ :=
  le_antisymm (pathLength_mono (fun x y ↦ (heq x y).le) γ)
    (pathLength_mono (fun x y ↦ (heq x y).ge) γ)

/-- Pushing a path forward along a continuous map `f : X → Y` preserves path length relative to
`dY.induced f`. -/
theorem pathLength_map_induced {Y : Type*} [TopologicalSpace Y] (dY : PseudoMetricSpace Y)
    {f : X → Y} (hf : Continuous f) {a b : X} (γ : Path a b) :
    pathLength dY (γ.map hf) = pathLength (dY.induced f) γ := rfl

/-- If `f : X → Y` is continuous and `C`-Lipschitz from `(X, dX)` to `(Y, dY)` (`0 ≤ C`), then
pushing `γ` forward scales `d`-length by at most `ENNReal.ofReal C`. -/
theorem pathLength_map_le_of_dist_le {Y : Type*} [TopologicalSpace Y]
    (dX : PseudoMetricSpace X) (dY : PseudoMetricSpace Y) {f : X → Y} (hf : Continuous f)
    {C : ℝ} (hC : 0 ≤ C) (hLip : ∀ x y : X, dY.dist (f x) (f y) ≤ C * dX.dist x y)
    {a b : X} (γ : Path a b) :
    pathLength dY (γ.map hf) ≤ ENNReal.ofReal C * pathLength dX γ := by
  refine iSup_le fun ⟨n, t, ht, ht0, ht1⟩ ↦ ?_
  calc ∑ i : Fin n, ENNReal.ofReal (dY.dist (f (γ (t i.castSucc))) (f (γ (t i.succ))))
      ≤ ∑ i : Fin n, ENNReal.ofReal (C * dX.dist (γ (t i.castSucc)) (γ (t i.succ))) :=
        Finset.sum_le_sum fun i _ ↦ ENNReal.ofReal_le_ofReal (hLip _ _)
    _ = ENNReal.ofReal C *
          ∑ i : Fin n, ENNReal.ofReal (dX.dist (γ (t i.castSucc)) (γ (t i.succ))) := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ ENNReal.ofReal_mul hC
    _ ≤ ENNReal.ofReal C * pathLength dX γ := by
        gcongr; exact sum_ofReal_dist_le_pathLength dX γ t ht ht0 ht1

/-- When `X` carries a single ambient `PseudoMetricSpace X` structure, `Metric.pathLength`
coincides with Mathlib's total variation `eVariationOn γ Set.univ`. -/
theorem pathLength_eq_eVariationOn {Y : Type*} [PseudoMetricSpace Y] {a b : Y} (γ : Path a b) :
    pathLength (inferInstance : PseudoMetricSpace Y) γ = eVariationOn γ univ := by
  rw [pathLength_eq_iSup_monotone]
  refine le_antisymm ?_ ?_
  · refine iSup_le fun ⟨n, t, ht⟩ ↦ ?_
    let u : ℕ → I := fun k ↦ if h : k < n + 1 then t ⟨k, h⟩ else t (Fin.last n)
    have hu : Monotone u := fun i j hij ↦ by
      dsimp only [u]; split_ifs with hi hj hj
      · exact ht (Fin.mk_le_mk.mpr hij)
      · exact ht (Fin.le_last _)
      · omega
      · exact le_rfl
    rw [show ∑ i : Fin n, ENNReal.ofReal (dist (γ (t i.castSucc)) (γ (t i.succ))) =
        ∑ i ∈ Finset.range n, edist (γ (u (i + 1))) (γ (u i)) from by
      rw [← Fin.sum_univ_eq_sum_range]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [edist_comm, edist_dist]
      rw [show u i.val = t i.castSucc from by
          simp only [u, Nat.lt_succ_of_lt i.isLt, ↓reduceDIte]; rfl,
        show u (i.val + 1) = t i.succ from by
          simp only [u, Nat.succ_lt_succ i.isLt, ↓reduceDIte]; rfl]]
    exact eVariationOn.sum_le hu fun _ ↦ mem_univ _
  · refine iSup_le fun ⟨n, u, hu, _⟩ ↦ ?_
    let t : Fin (n + 1) → I := fun i ↦ u i.val
    rw [show ∑ i ∈ Finset.range n, edist (γ (u (i + 1))) (γ (u i)) =
        ∑ i : Fin n, ENNReal.ofReal (dist (γ (t i.castSucc)) (γ (t i.succ))) from by
      rw [← Fin.sum_univ_eq_sum_range]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [edist_comm, edist_dist]; rfl]
    exact le_iSup_of_le ⟨n, t, fun _ _ hij ↦ hu hij⟩ le_rfl

/-- The intrinsic extended distance induced by a pseudometric `d` on an ambient topological space
`X`: the infimum of `Metric.pathLength d γ` over all ambient-continuous paths `γ : Path x y`. -/
noncomputable def intrinsicDist (x y : X) : ℝ≥0∞ := ⨅ γ : Path x y, pathLength d γ

/-- Definitional unfolding of `Metric.intrinsicDist`. -/
theorem intrinsicDist_def (x y : X) :
    intrinsicDist d x y = ⨅ γ : Path x y, pathLength d γ := rfl

/-- Any continuous path from `a` to `b` bounds `Metric.intrinsicDist d a b` from above by its
`d`-length. -/
theorem intrinsicDist_le_pathLength {a b : X} (γ : Path a b) :
    intrinsicDist d a b ≤ pathLength d γ := iInf_le _ γ

/-- `r ≤ Metric.intrinsicDist d x y` holds iff every continuous path from `x` to `y` has
`d`-length at least `r`. -/
theorem le_intrinsicDist_iff {x y : X} {r : ℝ≥0∞} :
    r ≤ intrinsicDist d x y ↔ ∀ γ : Path x y, r ≤ pathLength d γ := le_iInf_iff

/-- `Metric.intrinsicDist d x y < r` holds iff some continuous path from `x` to `y` has `d`-length
strictly less than `r`. -/
theorem intrinsicDist_lt_iff {x y : X} {r : ℝ≥0∞} :
    intrinsicDist d x y < r ↔ ∃ γ : Path x y, pathLength d γ < r := iInf_lt_iff

/-- If `x` and `y` are not joined by an ambient-continuous path, their intrinsic distance is `⊤`. -/
theorem intrinsicDist_eq_top_of_not_joined {x y : X} (h : ¬ Joined x y) :
    intrinsicDist d x y = ⊤ := by
  have : IsEmpty (Path x y) := ⟨fun γ ↦ h ⟨γ⟩⟩
  rw [intrinsicDist_def]; exact iInf_of_empty (fun γ : Path x y ↦ pathLength d γ)

/-- The intrinsic distance dominates the original pseudometric distance. -/
theorem edist_le_intrinsicDist (x y : X) : ENNReal.ofReal (d.dist x y) ≤ intrinsicDist d x y :=
  le_iInf fun γ ↦ edist_le_pathLength d γ

/-- The intrinsic distance from a point to itself vanishes. -/
@[simp, grind =]
theorem intrinsicDist_self (x : X) : intrinsicDist d x x = 0 :=
  nonpos_iff_eq_zero.mp <|
    (intrinsicDist_le_pathLength d (Path.refl x)).trans_eq (pathLength_refl d x)

/-- Symmetry of `Metric.intrinsicDist`. -/
theorem intrinsicDist_comm (x y : X) : intrinsicDist d x y = intrinsicDist d y x := by
  have hle (u v : X) : intrinsicDist d u v ≤ intrinsicDist d v u :=
    le_iInf fun γ ↦ (intrinsicDist_le_pathLength d γ.symm).trans_eq (pathLength_symm d γ)
  exact le_antisymm (hle x y) (hle y x)

/-- Triangle inequality for `Metric.intrinsicDist`. -/
theorem intrinsicDist_triangle (x y z : X) :
    intrinsicDist d x z ≤ intrinsicDist d x y + intrinsicDist d y z :=
  ENNReal.le_iInf_add_iInf fun γ δ ↦
    (intrinsicDist_le_pathLength d (γ.trans δ)).trans_eq (pathLength_trans d γ δ)

/-- Monotonicity of `Metric.intrinsicDist` under pointwise domination of pseudometrics. -/
theorem intrinsicDist_mono {d₁ d₂ : PseudoMetricSpace X}
    (hle : ∀ x y : X, d₁.dist x y ≤ d₂.dist x y) (x y : X) :
    intrinsicDist d₁ x y ≤ intrinsicDist d₂ x y :=
  le_iInf fun γ ↦ (intrinsicDist_le_pathLength d₁ γ).trans (pathLength_mono hle γ)

/-- Pushing forward along a continuous map `f : X → Y` does not increase intrinsic distance. -/
theorem intrinsicDist_map_le {Y : Type*} [TopologicalSpace Y] (dY : PseudoMetricSpace Y)
    {f : X → Y} (hf : Continuous f) (x y : X) :
    intrinsicDist dY (f x) (f y) ≤ intrinsicDist (dY.induced f) x y :=
  le_iInf fun γ ↦
    (intrinsicDist_le_pathLength dY (γ.map hf)).trans_eq (pathLength_map_induced dY hf γ)

/-- Pushing forward along a continuous `C`-Lipschitz map with `0 < C` scales intrinsic distance
by at most `ENNReal.ofReal C`. -/
theorem intrinsicDist_map_le_of_dist_le {Y : Type*} [TopologicalSpace Y]
    (dX : PseudoMetricSpace X) (dY : PseudoMetricSpace Y) {f : X → Y} (hf : Continuous f)
    {C : ℝ} (hC : 0 < C) (hLip : ∀ x y : X, dY.dist (f x) (f y) ≤ C * dX.dist x y) (x y : X) :
    intrinsicDist dY (f x) (f y) ≤ ENNReal.ofReal C * intrinsicDist dX x y := by
  rw [intrinsicDist_def, intrinsicDist_def,
    ENNReal.mul_iInf_of_ne (ENNReal.ofReal_pos.mpr hC).ne' ENNReal.ofReal_ne_top]
  exact le_iInf fun γ ↦ (intrinsicDist_le_pathLength dY (γ.map hf)).trans
    (pathLength_map_le_of_dist_le dX dY hf hC.le hLip γ)

/-- Pushing forward joined points along a continuous `C`-Lipschitz map (`0 ≤ C`) scales
intrinsic distance by at most `ENNReal.ofReal C`. -/
theorem intrinsicDist_map_le_of_joined {Y : Type*} [TopologicalSpace Y]
    (dX : PseudoMetricSpace X) (dY : PseudoMetricSpace Y) {f : X → Y} (hf : Continuous f)
    {C : ℝ} (hC : 0 ≤ C) (hLip : ∀ x y : X, dY.dist (f x) (f y) ≤ C * dX.dist x y)
    {x y : X} (hxy : Joined x y) :
    intrinsicDist dY (f x) (f y) ≤ ENNReal.ofReal C * intrinsicDist dX x y := by
  have : Nonempty (Path x y) := ⟨hxy.somePath⟩
  rw [intrinsicDist_def, intrinsicDist_def,
    ENNReal.mul_iInf (fun h ↦ absurd h ENNReal.ofReal_ne_top)]
  exact le_iInf fun γ ↦ (intrinsicDist_le_pathLength dY (γ.map hf)).trans
    (pathLength_map_le_of_dist_le dX dY hf hC hLip γ)

/-- Constraining paths to a subset `S : Set X` can only increase intrinsic distance. -/
theorem intrinsicDist_le_subspace (S : Set X) (x y : S) :
    intrinsicDist d x.val y.val ≤ intrinsicDist (d.induced Subtype.val) x y :=
  intrinsicDist_map_le d continuous_subtypeVal x y

/-- When `X` carries an ambient `PseudoMetricSpace X`, `Metric.intrinsicDist` equals
`TauCeti.intrinsicEDist`. -/
theorem intrinsicDist_eq_tauCeti_intrinsicEDist {Y : Type*} [PseudoMetricSpace Y] (x y : Y) :
    intrinsicDist (inferInstance : PseudoMetricSpace Y) x y = TauCeti.intrinsicEDist x y := by
  rw [intrinsicDist_def, TauCeti.intrinsicEDist_def]
  exact iInf_congr fun γ ↦ pathLength_eq_eVariationOn γ

/-- A continuous path `γ : Path a b` is an *intrinsic geodesic* if its `d`-length equals
`Metric.intrinsicDist d a b`. -/
def IsIntrinsicGeodesic {a b : X} (γ : Path a b) : Prop := pathLength d γ = intrinsicDist d a b

/-- Definitional unfolding of `Metric.IsIntrinsicGeodesic`. -/
theorem isIntrinsicGeodesic_def {a b : X} (γ : Path a b) :
    IsIntrinsicGeodesic d γ = (pathLength d γ = intrinsicDist d a b) := rfl

/-- Characterization of `Metric.IsIntrinsicGeodesic`. -/
@[simp, grind =]
theorem isIntrinsicGeodesic_iff {a b : X} (γ : Path a b) :
    IsIntrinsicGeodesic d γ ↔ pathLength d γ = intrinsicDist d a b := Iff.rfl

/-- A constant path is an intrinsic geodesic. -/
theorem isIntrinsicGeodesic_refl (a : X) : IsIntrinsicGeodesic d (Path.refl a) := by simp

/-- Reversing an intrinsic geodesic yields an intrinsic geodesic. -/
theorem isIntrinsicGeodesic_symm {a b : X} {γ : Path a b} (hγ : IsIntrinsicGeodesic d γ) :
    IsIntrinsicGeodesic d γ.symm := by
  rwa [isIntrinsicGeodesic_iff, pathLength_symm, intrinsicDist_comm, ← isIntrinsicGeodesic_iff]

/-- A path whose `d`-length is at most `Metric.intrinsicDist d a b` is an intrinsic geodesic. -/
theorem isIntrinsicGeodesic_of_pathLength_le {a b : X} {γ : Path a b}
    (hγ : pathLength d γ ≤ intrinsicDist d a b) : IsIntrinsicGeodesic d γ :=
  le_antisymm hγ (intrinsicDist_le_pathLength d γ)

/-- A path whose `d`-length equals `ENNReal.ofReal (d.dist a b)` is an intrinsic geodesic. -/
theorem isIntrinsicGeodesic_of_pathLength_eq_dist {a b : X} {γ : Path a b}
    (hγ : pathLength d γ = ENNReal.ofReal (d.dist a b)) : IsIntrinsicGeodesic d γ :=
  isIntrinsicGeodesic_of_pathLength_le d (hγ.le.trans (edist_le_intrinsicDist d a b))

end Core

/-! ### Local-equality globalization for path lengths -/

section LocalEquality

private lemma exists_partition_Icc_dist_eq {X : Type*} [TopologicalSpace X]
    (d₁ d₂ : PseudoMetricSpace X) {x₀ y₀ : X} (γ : Path x₀ y₀)
    (hloc : ∀ t : I, ∃ U ∈ 𝓝 t, ∀ s ∈ U, d₁.dist (γ t) (γ s) = d₂.dist (γ t) (γ s))
    {a b : I} (hab : a ≤ b) :
    ∃ (m : ℕ) (s : Fin (m + 1) → I), Monotone s ∧ s 0 = a ∧ s (Fin.last m) = b ∧
      ∀ i : Fin m, d₁.dist (γ (s i.castSucc)) (γ (s i.succ)) =
        d₂.dist (γ (s i.castSucc)) (γ (s i.succ)) := by
  let Reachable : I → Prop := fun x ↦ a ≤ x ∧ ∃ (m : ℕ) (s : Fin (m + 1) → I),
    Monotone s ∧ s 0 = a ∧ s (Fin.last m) = x ∧
      ∀ i : Fin m, d₁.dist (γ (s i.castSucc)) (γ (s i.succ)) =
        d₂.dist (γ (s i.castSucc)) (γ (s i.succ))
  have hsnoc : ∀ {x y : I}, Reachable x → x ≤ y →
      d₁.dist (γ x) (γ y) = d₂.dist (γ x) (γ y) → Reachable y := by
    rintro x y ⟨hax, m, s, hs_mono, hs0, hs1, hseq⟩ hxy heq
    refine ⟨hax.trans hxy, m + 1, Fin.snoc s y, Fin.monotone_iff_le_succ.mpr <| Fin.lastCases
      (by rw [Fin.succ_last, Fin.snoc_castSucc, Fin.snoc_last]; exact hs1 ▸ hxy)
      (fun k ↦ by
        rw [Fin.succ_castSucc, Fin.snoc_castSucc, Fin.snoc_castSucc]
        exact hs_mono k.castSucc_le_succ),
      by rw [← Fin.castSucc_zero, Fin.snoc_castSucc, hs0], by simp, Fin.lastCases
      (by rw [Fin.succ_last, Fin.snoc_castSucc, Fin.snoc_last, hs1]; exact heq)
      (fun k ↦ by
        rw [Fin.succ_castSucc, Fin.snoc_castSucc, Fin.snoc_castSucc]; exact hseq k)⟩
  let S : Set ℝ := { x : ℝ | ∃ hx : x ∈ I, x ≤ b ∧ Reachable ⟨x, hx⟩ }
  have ha_mem : (a : ℝ) ∈ S :=
    ⟨a.property, hab, le_rfl, 0, fun _ ↦ a, fun _ _ _ ↦ le_rfl, rfl, rfl, fun i ↦ i.elim0⟩
  have hNonempty : S.Nonempty := ⟨a, ha_mem⟩
  have hBdd : BddAbove S := ⟨b, fun _ hx ↦ hx.2.1⟩
  let c : ℝ := sSup S
  have hac : (a : ℝ) ≤ c := le_csSup hBdd ha_mem
  have hcb : c ≤ (b : ℝ) := csSup_le hNonempty fun _ hx ↦ hx.2.1
  let cI : I := ⟨c, ⟨a.property.1.trans hac, hcb.trans b.property.2⟩⟩
  obtain ⟨U, hU_nhds, hU_eq⟩ := hloc cI
  obtain ⟨δ, hδ_pos, hball⟩ := Metric.mem_nhds_iff.mp hU_nhds
  have hc_reach : Reachable cI := by
    rcases hac.eq_or_lt with hca | hac_lt
    · exact (show cI = a from Subtype.ext hca.symm) ▸ ha_mem.2.2
    · obtain ⟨x, hx_mem, hrx⟩ := exists_lt_of_lt_csSup hNonempty
        (max_lt hac_lt (sub_lt_self c (half_pos hδ_pos)))
      have hxc : x ≤ c := le_csSup hBdd hx_mem
      exact hsnoc hx_mem.2.2 hxc (by
        rw [d₁.dist_comm, d₂.dist_comm]
        exact hU_eq ⟨x, hx_mem.1⟩ (hball <| by
          rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hxc),
            neg_sub]
          linarith [(le_max_right (a : ℝ) (c - δ / 2)).trans_lt hrx]))
  have hcb_eq : c = (b : ℝ) := by
    by_contra hne
    let y : ℝ := min (b : ℝ) (c + δ / 2)
    have hcy : c < y := lt_min (lt_of_le_of_ne hcb hne) (lt_add_of_pos_right c (half_pos hδ_pos))
    have hyb : y ≤ (b : ℝ) := min_le_left _ _
    let yI : I := ⟨y, ⟨a.property.1.trans (hac.trans hcy.le), hyb.trans b.property.2⟩⟩
    exact hcy.not_ge (le_csSup hBdd ⟨yI.property, hyb, hsnoc hc_reach hcy.le (hU_eq yI (hball <| by
      rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hcy.le)]
      linarith [min_le_right (b : ℝ) (c + δ / 2)]))⟩)
  rw [show cI = b from Subtype.ext hcb_eq] at hc_reach; exact hc_reach.2

private lemma exists_subordinate_chain_dist_eq {X : Type*} [TopologicalSpace X]
    (d₁ d₂ : PseudoMetricSpace X) {x₀ y₀ : X} (γ : Path x₀ y₀)
    (hloc : ∀ t : I, ∃ U ∈ 𝓝 t, ∀ s ∈ U, d₁.dist (γ t) (γ s) = d₂.dist (γ t) (γ s))
    {l : ℕ} (t : Fin (l + 1) → I) (ht_mono : Monotone t) :
    ∃ (m : ℕ) (s : Fin (m + 1) → I),
      Monotone s ∧ s 0 = t 0 ∧ s (Fin.last m) = t (Fin.last l) ∧
      (∀ j : Fin (l + 1), ∃ k : Fin (m + 1), s k = t j) ∧
      (∀ i : Fin m, d₁.dist (γ (s i.castSucc)) (γ (s i.succ)) =
        d₂.dist (γ (s i.castSucc)) (γ (s i.succ))) := by
  induction l with
  | zero =>
    refine ⟨0, t, ht_mono, rfl, rfl, fun j ↦ ⟨0, by rw [Fin.eq_zero j]⟩, fun i ↦ i.elim0⟩
  | succ l ih =>
    obtain ⟨m₁, s₁, hs₁_mono, hs₁0, hs₁1, hs₁_cov, hs₁_eq⟩ :=
      ih (fun j ↦ t j.castSucc) (fun _ _ h ↦ ht_mono (Fin.castSucc_le_castSucc_iff.mpr h))
    obtain ⟨m₂, s₂, hs₂_mono, hs₂0, hs₂1, hs₂_eq⟩ :=
      exists_partition_Icc_dist_eq d₁ d₂ γ hloc (ht_mono (Fin.castSucc_le_succ (Fin.last l)))
    let s : Fin (m₁ + m₂ + 1) → I := fun k ↦
      if hk : k.val ≤ m₁ then s₁ ⟨k.val, Nat.lt_succ_of_le hk⟩ else s₂ ⟨k.val - m₁, by omega⟩
    have hs_left (k : Fin (m₁ + 1)) : s ⟨k.val, by omega⟩ = s₁ k := by
      simp [s, Nat.le_of_lt_succ k.isLt]
    have hs_right (r : Fin (m₂ + 1)) : s ⟨m₁ + r.val, by omega⟩ = s₂ r := by
      by_cases hr : r.val = 0
      · obtain rfl : r = 0 := Fin.ext hr; simpa [hs₁1, hs₂0] using hs_left (Fin.last m₁)
      · simp only [s, show ¬ m₁ + r.val ≤ m₁ by omega, ↓reduceDIte]
        congr 1; exact Fin.ext (by simp)
    have hs_pair (i : Fin (m₁ + m₂)) :
        (∃ j : Fin m₁, s i.castSucc = s₁ j.castSucc ∧ s i.succ = s₁ j.succ) ∨
        (∃ r : Fin m₂, s i.castSucc = s₂ r.castSucc ∧ s i.succ = s₂ r.succ) := by
      by_cases hi : i.val < m₁
      · exact Or.inl ⟨⟨i.val, hi⟩,
          by rw [show i.castSucc = ⟨i.val, by omega⟩ from Fin.ext rfl]
             exact hs_left ⟨i.val, by omega⟩,
          by rw [show i.succ = ⟨i.val + 1, by omega⟩ from Fin.ext rfl]
             exact hs_left ⟨i.val + 1, by omega⟩⟩
      · exact Or.inr ⟨⟨i.val - m₁, by omega⟩,
          by rw [show i.castSucc = ⟨m₁ + (i.val - m₁), by omega⟩ from Fin.ext (by simp; omega)]
             exact hs_right ⟨i.val - m₁, by omega⟩,
          by rw [show i.succ = ⟨m₁ + (i.val - m₁ + 1), by omega⟩ from Fin.ext (by simp; omega)]
             exact hs_right ⟨i.val - m₁ + 1, by omega⟩⟩
    refine ⟨m₁ + m₂, s, Fin.monotone_iff_le_succ.mpr fun i ↦ ?_, (hs_left 0).trans hs₁0, ?_, ?_, ?_⟩
    · rcases hs_pair i with ⟨j, hL, hR⟩ | ⟨r, hL, hR⟩ <;> rw [hL, hR]
      · exact hs₁_mono j.castSucc_le_succ
      · exact hs₂_mono r.castSucc_le_succ
    · rw [show (Fin.last (m₁ + m₂) : Fin (m₁ + m₂ + 1)) = ⟨m₁ + (Fin.last m₂).val, by omega⟩ from
        Fin.ext (by simp), hs_right (Fin.last m₂)]; exact hs₂1
    · exact Fin.lastCases
        ⟨⟨m₁ + (Fin.last m₂).val, by omega⟩, (hs_right (Fin.last m₂)).trans hs₂1⟩
        fun j₀ ↦ let ⟨k, hk⟩ := hs₁_cov j₀; ⟨⟨k.val, by omega⟩, (hs_left k).trans hk⟩
    · intro i; rcases hs_pair i with ⟨j, hL, hR⟩ | ⟨r, hL, hR⟩ <;> rw [hL, hR]
      · exact hs₁_eq j
      · exact hs₂_eq r

/-- **Local-equality subordinate partition lemma**: given two pseudometrics `d₁, d₂` on
`[TopologicalSpace X]` and a path `γ : Path a b` such that every `t ∈ [0, 1]` has a neighborhood
`U` on which `d₁.dist (γ t) (γ s) = d₂.dist (γ t) (γ s)`, any finite monotone partition
`0 = t₀ ≤ ⋯ ≤ tₗ = 1` admits a subordinate partition `0 = s₀ ≤ ⋯ ≤ sₘ = 1` containing every `tⱼ`
such that `d₁` and `d₂` agree on every consecutive pair `(γ (sᵢ), γ (sᵢ₊₁))`. -/
theorem exists_subordinate_partition_dist_eq {X : Type*} [TopologicalSpace X]
    (d₁ d₂ : PseudoMetricSpace X) {a b : X} (γ : Path a b)
    (hloc : ∀ t : I, ∃ U ∈ 𝓝 t, ∀ s ∈ U, d₁.dist (γ t) (γ s) = d₂.dist (γ t) (γ s))
    {l : ℕ} (t : Fin (l + 1) → I) (ht_mono : Monotone t)
    (ht0 : t 0 = 0) (ht1 : t (Fin.last l) = 1) :
    ∃ (m : ℕ) (s : Fin (m + 1) → I), Monotone s ∧ s 0 = 0 ∧ s (Fin.last m) = 1 ∧
      (∀ j : Fin (l + 1), ∃ k : Fin (m + 1), s k = t j) ∧
      (∀ i : Fin m, d₁.dist (γ (s i.castSucc)) (γ (s i.succ)) =
        d₂.dist (γ (s i.castSucc)) (γ (s i.succ))) :=
  let ⟨m, s, hs_mono, hs0, hs1, hcov, heq⟩ :=
    exists_subordinate_chain_dist_eq d₁ d₂ γ hloc t ht_mono
  ⟨m, s, hs_mono, hs0.trans ht0, hs1.trans ht1, hcov, heq⟩

private lemma exists_monotone_index_of_subset {α : Type*} [LinearOrder α] {l m : ℕ}
    {t : Fin (l + 1) → α} (ht : Monotone t) {s : Fin (m + 1) → α} (hs : Monotone s)
    (hsub : ∀ j : Fin (l + 1), ∃ i : Fin (m + 1), s i = t j) :
    ∃ k : Fin (l + 1) → Fin (m + 1), Monotone k ∧ ∀ j, s (k j) = t j := by
  classical
  let S : Fin (l + 1) → Finset (Fin (m + 1)) := fun j ↦ Finset.univ.filter (fun i ↦ s i = t j)
  have hSne (j) : (S j).Nonempty :=
    let ⟨i, hi⟩ := hsub j; ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
  let k : Fin (l + 1) → Fin (m + 1) := fun j ↦ (S j).min' (hSne j)
  have hsk (j) : s (k j) = t j := (Finset.mem_filter.mp ((S j).min'_mem (hSne j))).2
  refine ⟨k, fun j₁ j₂ hj ↦ ?_, hsk⟩
  rcases (ht hj).eq_or_lt with heq | hlt
  · have hSeq : S j₁ = S j₂ := by
      ext i; simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, heq]
    simp only [k, hSeq]; exact le_rfl
  · exact (hs.reflect_lt (by rwa [hsk j₁, hsk j₂] : s (k j₁) < s (k j₂))).le

private lemma dist_le_sum_Ico {X : Type*} (d : PseudoMetricSpace X) (f : ℕ → X) :
    ∀ {a b : ℕ}, a ≤ b → d.dist (f a) (f b) ≤ ∑ r ∈ Finset.Ico a b, d.dist (f r) (f (r + 1))
  | a, 0, hab => by obtain rfl : a = 0 := Nat.le_zero.mp hab; simp
  | a, b + 1, hab => by
    rcases hab.eq_or_lt with rfl | hlt
    · simp
    · have hab' : a ≤ b := Nat.lt_succ_iff.mp hlt
      rw [Finset.sum_Ico_succ_top hab']
      exact (d.dist_triangle _ (f b) _).trans (by gcongr; exact dist_le_sum_Ico d f hab')

private lemma sum_fin_dist_le_of_monotone_index {X : Type*} (d : PseudoMetricSpace X)
    {m l : ℕ} (f : Fin (m + 1) → X) (k : Fin (l + 1) → Fin (m + 1)) (hk : Monotone k) :
    ∑ j : Fin l, ENNReal.ofReal (d.dist (f (k j.castSucc)) (f (k j.succ))) ≤
      ∑ i : Fin m, ENNReal.ofReal (d.dist (f i.castSucc) (f i.succ)) := by
  let f' : ℕ → X := fun r ↦ if h : r < m + 1 then f ⟨r, h⟩ else f (Fin.last m)
  let g : ℕ → ℝ≥0∞ := fun r ↦ if h : r < m then
    ENNReal.ofReal (d.dist (f ⟨r, Nat.lt_succ_of_lt h⟩) (f ⟨r + 1, Nat.succ_lt_succ h⟩)) else 0
  have hterm (j : Fin l) :
      ENNReal.ofReal (d.dist (f (k j.castSucc)) (f (k j.succ))) ≤
        ∑ r ∈ Finset.Ico (k j.castSucc).val (k j.succ).val, g r := by
    have hdist := dist_le_sum_Ico d f' (hk j.castSucc_le_succ)
    rw [show f' (k j.castSucc).val = f (k j.castSucc) from
        by simp only [f', (k j.castSucc).isLt, ↓reduceDIte],
      show f' (k j.succ).val = f (k j.succ) from
        by simp only [f', (k j.succ).isLt, ↓reduceDIte]] at hdist
    refine (ENNReal.ofReal_le_ofReal hdist).trans_eq ?_
    rw [ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ dist_nonneg]
    refine Finset.sum_congr rfl fun r hr ↦ ?_
    have hrm : r < m := lt_of_lt_of_le (Finset.mem_Ico.mp hr).2 (Nat.le_of_lt_succ (k j.succ).isLt)
    simp only [g, hrm, ↓reduceDIte, f', Nat.lt_succ_of_lt hrm, Nat.succ_lt_succ hrm]
  have hcombine : ∀ (l' : ℕ) (k' : Fin (l' + 1) → Fin (m + 1)), Monotone k' →
      ∑ j : Fin l', ∑ r ∈ Finset.Ico (k' j.castSucc).val (k' j.succ).val, g r =
        ∑ r ∈ Finset.Ico (k' 0).val (k' (Fin.last l')).val, g r := fun l' ↦ by
    induction l' with
    | zero => intro _ _; simp
    | succ l' ih =>
      intro k' hk'; rw [Fin.sum_univ_castSucc]
      have hih := ih (k' ∘ Fin.castSucc) fun _ _ hij ↦ hk' (Fin.castSucc_le_castSucc_iff.mpr hij)
      simp only [Function.comp_apply, Fin.castSucc_zero, ← Fin.succ_castSucc] at hih
      rw [hih]; exact Finset.sum_Ico_consecutive g
        (hk' (Fin.zero_le (Fin.last l').castSucc)) (hk' (Fin.castSucc_le_succ (Fin.last l')))
  calc ∑ j : Fin l, ENNReal.ofReal (d.dist (f (k j.castSucc)) (f (k j.succ)))
      ≤ ∑ j : Fin l, ∑ r ∈ Finset.Ico (k j.castSucc).val (k j.succ).val, g r :=
        Finset.sum_le_sum fun j _ ↦ hterm j
    _ = ∑ r ∈ Finset.Ico (k 0).val (k (Fin.last l)).val, g r := hcombine l k hk
    _ ≤ ∑ r ∈ Finset.range m, g r := Finset.sum_le_sum_of_subset fun r hr ↦ Finset.mem_range.mpr
        (lt_of_lt_of_le (Finset.mem_Ico.mp hr).2 (Nat.le_of_lt_succ (k (Fin.last l)).isLt))
    _ = ∑ i : Fin m, ENNReal.ofReal (d.dist (f i.castSucc) (f i.succ)) := by
        rw [← Fin.sum_univ_eq_sum_range]
        exact Finset.sum_congr rfl fun i _ ↦ by simp only [g, i.isLt, ↓reduceDIte]; rfl

/-- One-sided path-length globalization from local equality along a path `γ`: without any global
domination hypothesis, local agreement of `d₁` and `d₂` along `γ` implies
`Metric.pathLength d₂ γ ≤ Metric.pathLength d₁ γ`. -/
theorem pathLength_le_of_local_eq {X : Type*} [TopologicalSpace X]
    (d₁ d₂ : PseudoMetricSpace X) {a b : X} (γ : Path a b)
    (hloc : ∀ t : I, ∃ W ∈ 𝓝 (γ t), ∀ y ∈ W, d₁.dist (γ t) y = d₂.dist (γ t) y) :
    pathLength d₂ γ ≤ pathLength d₁ γ := by
  have hlocI (t : I) : ∃ U ∈ 𝓝 t, ∀ s ∈ U, d₁.dist (γ t) (γ s) = d₂.dist (γ t) (γ s) :=
    let ⟨W, hW, hWeq⟩ := hloc t
    ⟨γ ⁻¹' W, γ.continuous.continuousAt.preimage_mem_nhds hW, fun s hs ↦ hWeq (γ s) hs⟩
  refine iSup_le fun ⟨l, t, ht_mono, ht0, ht1⟩ ↦ ?_
  obtain ⟨m, s, hs_mono, hs0, hs1, hcov, heq⟩ :=
    exists_subordinate_partition_dist_eq d₁ d₂ γ hlocI t ht_mono ht0 ht1
  obtain ⟨k, hk_mono, hsk⟩ := exists_monotone_index_of_subset ht_mono hs_mono hcov
  rw [show ∑ j : Fin l, ENNReal.ofReal (d₂.dist (γ (t j.castSucc)) (γ (t j.succ))) =
      ∑ j : Fin l, ENNReal.ofReal (d₂.dist ((γ ∘ s) (k j.castSucc)) ((γ ∘ s) (k j.succ))) from
    Finset.sum_congr rfl fun j _ ↦ by simp only [Function.comp_apply, hsk]]
  calc ∑ j : Fin l, ENNReal.ofReal (d₂.dist ((γ ∘ s) (k j.castSucc)) ((γ ∘ s) (k j.succ)))
      ≤ ∑ i : Fin m, ENNReal.ofReal (d₂.dist ((γ ∘ s) i.castSucc) ((γ ∘ s) i.succ)) :=
        sum_fin_dist_le_of_monotone_index d₂ (γ ∘ s) k hk_mono
    _ = ∑ i : Fin m, ENNReal.ofReal (d₁.dist (γ (s i.castSucc)) (γ (s i.succ))) :=
        Finset.sum_congr rfl fun i _ ↦ by simp only [Function.comp_apply, heq i]
    _ ≤ pathLength d₁ γ := sum_ofReal_dist_le_pathLength d₁ γ s hs_mono hs0 hs1

/-- **Local-equality path-length globalization**: if `d₁ ≤ d₂` everywhere and `d₁` agrees locally
with `d₂` around `γ t` for every `t : I`, then `Metric.pathLength d₁ γ = Metric.pathLength d₂ γ`. -/
theorem pathLength_eq_of_local_eq {X : Type*} [TopologicalSpace X]
    (d₁ d₂ : PseudoMetricSpace X) (hle : ∀ x y : X, d₁.dist x y ≤ d₂.dist x y)
    {a b : X} (γ : Path a b)
    (hloc : ∀ t : I, ∃ W ∈ 𝓝 (γ t), ∀ y ∈ W, d₁.dist (γ t) y = d₂.dist (γ t) y) :
    pathLength d₁ γ = pathLength d₂ γ :=
  le_antisymm (pathLength_mono hle γ) (pathLength_le_of_local_eq d₁ d₂ γ hloc)

/-- Symmetric local-equality path-length globalization without global domination. -/
theorem pathLength_eq_of_nhds_eq {X : Type*} [TopologicalSpace X]
    (d₁ d₂ : PseudoMetricSpace X) {a b : X} (γ : Path a b)
    (hloc : ∀ t : I, ∃ W ∈ 𝓝 (γ t), ∀ y ∈ W, d₁.dist (γ t) y = d₂.dist (γ t) y) :
    pathLength d₁ γ = pathLength d₂ γ :=
  le_antisymm (pathLength_le_of_local_eq d₂ d₁ γ fun t ↦
      let ⟨W, hW, h⟩ := hloc t; ⟨W, hW, fun y hy ↦ (h y hy).symm⟩)
    (pathLength_le_of_local_eq d₁ d₂ γ hloc)

/-- **Local-equality intrinsic-distance globalization**: if `d₁ ≤ d₂` everywhere and every point
`x : X` has an ambient neighborhood `W ∈ 𝓝 x` on which `d₁.dist x y = d₂.dist x y`, then
`Metric.intrinsicDist d₁ x y = Metric.intrinsicDist d₂ x y` for all `x, y : X`. -/
theorem intrinsicDist_eq_of_local_eq {X : Type*} [TopologicalSpace X]
    (d₁ d₂ : PseudoMetricSpace X) (hle : ∀ x y : X, d₁.dist x y ≤ d₂.dist x y)
    (hloc : ∀ x : X, ∃ W ∈ 𝓝 x, ∀ y ∈ W, d₁.dist x y = d₂.dist x y) (x y : X) :
    intrinsicDist d₁ x y = intrinsicDist d₂ x y :=
  le_antisymm (intrinsicDist_mono hle x y) <| le_iInf fun γ ↦
    (intrinsicDist_le_pathLength d₂ γ).trans (pathLength_le_of_local_eq d₁ d₂ γ fun t ↦ hloc (γ t))

/-- Symmetric local-equality intrinsic-distance globalization without global domination. -/
theorem intrinsicDist_eq_of_nhds_eq {X : Type*} [TopologicalSpace X]
    (d₁ d₂ : PseudoMetricSpace X) (hloc : ∀ x : X, ∃ W ∈ 𝓝 x, ∀ y ∈ W, d₁.dist x y = d₂.dist x y)
    (x y : X) : intrinsicDist d₁ x y = intrinsicDist d₂ x y :=
  iInf_congr fun γ ↦ pathLength_eq_of_nhds_eq d₁ d₂ γ fun t ↦ hloc (γ t)

/-- Subspace local-equality globalization under the hypotheses of
`Metric.intrinsicDist_eq_of_local_eq`. -/
theorem intrinsicDist_induced_eq_of_local_eq {X : Type*} [TopologicalSpace X]
    (d₁ d₂ : PseudoMetricSpace X) (hle : ∀ x y : X, d₁.dist x y ≤ d₂.dist x y)
    (hloc : ∀ x : X, ∃ W ∈ 𝓝 x, ∀ y ∈ W, d₁.dist x y = d₂.dist x y) (S : Set X) :
    intrinsicDist (d₁.induced (Subtype.val : S → X)) =
      intrinsicDist (d₂.induced (Subtype.val : S → X)) :=
  funext₂ fun x y ↦ intrinsicDist_eq_of_local_eq (d₁.induced Subtype.val) (d₂.induced Subtype.val)
    (fun u v ↦ hle u.val v.val) (fun u ↦ let ⟨W, hW, hWeq⟩ := hloc u.val
      ⟨Subtype.val ⁻¹' W, continuousAt_subtypeVal.preimage_mem_nhds hW, fun v hv ↦ hWeq v.val hv⟩)
    x y

end LocalEquality

/-! ### Truncated pseudometrics and concrete separation witnesses -/

section TruncatedAndWitnesses

/-- Truncating a pseudometric `d` at threshold `c : ℝ≥0`, yielding `(x, y) ↦ min c (d.dist x y)`. -/
@[instance_reducible]
noncomputable def truncatedPseudoMetric {X : Type*} (d : PseudoMetricSpace X) (c : ℝ≥0) :
    PseudoMetricSpace X where
  dist x y := min (c : ℝ) (d.dist x y)
  dist_self x := by simp
  dist_comm x y := by rw [d.dist_comm]
  dist_triangle x y z := by
    rcases le_total (c : ℝ) (d.dist x y) with hxy | hxy
    · exact (min_le_left _ _).trans
        (le_add_of_le_of_nonneg (le_min le_rfl hxy) (le_min c.val_nonneg dist_nonneg))
    · rcases le_total (c : ℝ) (d.dist y z) with hyz | hyz
      · exact (min_le_left _ _).trans
          (le_add_of_nonneg_of_le (le_min c.val_nonneg dist_nonneg) (le_min le_rfl hyz))
      · exact (min_le_right _ _).trans
          ((d.dist_triangle x y z).trans (add_le_add (le_min hxy le_rfl) (le_min hyz le_rfl)))

/-- Distance formula for `Metric.truncatedPseudoMetric`. -/
theorem truncatedPseudoMetric_dist {X : Type*} (d : PseudoMetricSpace X) (c : ℝ≥0) (x y : X) :
    (truncatedPseudoMetric d c).dist x y = min (c : ℝ) (d.dist x y) := rfl

/-- Truncating a compatible pseudometric at any strictly positive threshold `c > 0` leaves its
intrinsic distance unchanged. -/
theorem intrinsicDist_truncatedPseudoMetric {X : Type*} [PseudoMetricSpace X]
    {c : ℝ≥0} (hc : 0 < c) (x y : X) :
    intrinsicDist (truncatedPseudoMetric (inferInstance : PseudoMetricSpace X) c) x y =
      intrinsicDist (inferInstance : PseudoMetricSpace X) x y :=
  intrinsicDist_eq_of_local_eq (truncatedPseudoMetric (inferInstance : PseudoMetricSpace X) c)
    (inferInstance : PseudoMetricSpace X) (fun _ _ ↦ min_le_right _ _)
    (fun u ↦ ⟨Metric.ball u c, Metric.ball_mem_nhds u hc, fun v hv ↦ by
      rw [Metric.mem_ball, dist_comm] at hv; rw [truncatedPseudoMetric_dist, min_eq_right hv.le]⟩)
    x y

/-- On a discrete topological space, the intrinsic distance between any two distinct points is `⊤`
regardless of the choice of pseudometric `d`. -/
theorem intrinsicDist_eq_top_of_discrete {X : Type*} [TopologicalSpace X] [DiscreteTopology X]
    (d : PseudoMetricSpace X) {x y : X} (hxy : x ≠ y) : intrinsicDist d x y = ⊤ := by
  refine intrinsicDist_eq_top_of_not_joined d fun ⟨γ⟩ ↦ hxy ?_
  have hclopen : IsClopen (γ ⁻¹' ({x} : Set X)) :=
    (isClopen_discrete ({x} : Set X)).preimage γ.continuous
  have h1 : (1 : I) ∈ γ ⁻¹' ({x} : Set X) :=
    (hclopen.eq_univ ⟨0, by simp [γ.source]⟩) ▸ mem_univ (1 : I)
  simpa [γ.target] using h1.symm

/-- On `ℝ`, the `1`-truncated Euclidean metric assigns distance `1` to `0` and `2`. -/
theorem truncatedRealDist_zero_two :
    (truncatedPseudoMetric (inferInstance : PseudoMetricSpace ℝ) 1).dist (0 : ℝ) 2 = 1 := by
  norm_num [truncatedPseudoMetric_dist, Real.dist_eq]

/-- On Euclidean `ℝ`, the intrinsic distance of the standard metric equals
`ENNReal.ofReal |x - y|`. -/
theorem intrinsicDist_real (x y : ℝ) :
    intrinsicDist (inferInstance : PseudoMetricSpace ℝ) x y = ENNReal.ofReal |x - y| := by
  rw [intrinsicDist_eq_tauCeti_intrinsicEDist,
    ← TauCeti.isLengthSpace_iff_edist_eq_intrinsicEDist.mp inferInstance x y,
    edist_dist, Real.dist_eq]

/-- On `ℝ`, the `1`-truncated Euclidean metric has intrinsic distance `2 > 1` between `0` and
`2`. -/
theorem intrinsicDist_truncatedReal_zero_two :
    ENNReal.ofReal
        ((truncatedPseudoMetric (inferInstance : PseudoMetricSpace ℝ) 1).dist (0 : ℝ) 2) <
      intrinsicDist
        (truncatedPseudoMetric (inferInstance : PseudoMetricSpace ℝ) 1) (0 : ℝ) 2 ∧
    intrinsicDist
      (truncatedPseudoMetric (inferInstance : PseudoMetricSpace ℝ) 1) (0 : ℝ) 2 = 2 := by
  have heq : intrinsicDist
      (truncatedPseudoMetric (inferInstance : PseudoMetricSpace ℝ) 1) (0 : ℝ) 2 = 2 := by
    rw [intrinsicDist_truncatedPseudoMetric one_pos, intrinsicDist_real]; norm_num
  exact ⟨by rw [truncatedRealDist_zero_two, heq]; norm_num, heq⟩

/-- Discrete vs Euclidean topology separation on `ℝ`: the discrete intrinsic distance between `0`
and `1` is `⊤`. -/
theorem intrinsicDist_discrete_real_zero_one :
    intrinsicDist (inferInstance : PseudoMetricSpace ℝ) (0 : ℝ) 1 <
      @intrinsicDist ℝ ⊥ (inferInstance : PseudoMetricSpace ℝ) 0 1 ∧
    @intrinsicDist ℝ ⊥ (inferInstance : PseudoMetricSpace ℝ) 0 1 = ⊤ := by
  have hdisc : @intrinsicDist ℝ ⊥ (inferInstance : PseudoMetricSpace ℝ) 0 1 = ⊤ := by
    let topDisc : TopologicalSpace ℝ := ⊥
    exact @intrinsicDist_eq_top_of_discrete ℝ topDisc (@DiscreteTopology.mk ℝ topDisc (@rfl _ ⊥))
      (inferInstance : PseudoMetricSpace ℝ) 0 1 zero_ne_one
  exact ⟨by rw [hdisc, intrinsicDist_real]; norm_num, hdisc⟩

/-- Folded pullback pseudometric on `ℝ` induced by `x ↦ |2 * x - 1| - 1`, which identifies
`0` and `1` at distance `0` while mapping `1 / 2` to `-1`. -/
@[instance_reducible]
noncomputable def foldedRealPseudoMetric : PseudoMetricSpace ℝ :=
  (inferInstance : PseudoMetricSpace ℝ).induced fun x : ℝ ↦ |2 * x - 1| - 1

/-- Under `Metric.foldedRealPseudoMetric`, `0` and `1` are at pseudometric distance `0`. -/
theorem foldedRealPseudoMetric_dist_zero_one : foldedRealPseudoMetric.dist (0 : ℝ) 1 = 0 := by
  change dist (|2 * (0 : ℝ) - 1| - 1) (|2 * (1 : ℝ) - 1| - 1) = 0; norm_num [Real.dist_eq]

private lemma pathLength_segment_real_le {a b : ℝ} (hab : a ≤ b) :
    pathLength (inferInstance : PseudoMetricSpace ℝ) (Path.segment a b) ≤
      ENNReal.ofReal (b - a) := by
  rw [pathLength_eq_eVariationOn]
  have hmono : MonotoneOn (Path.segment a b) univ := fun u _ v _ huv ↦ by
    simp only [Path.segment_apply, AffineMap.lineMap_apply_ring]
    nlinarith [sub_nonneg.mpr hab, sub_nonneg.mpr (Subtype.coe_le_coe.mpr huv)]
  rw [show (univ : Set I) = univ ∩ Icc 0 1 by rw [univ_inter, unitInterval.univ_eq_Icc],
    hmono.eVariationOn_eq (mem_univ 0) (mem_univ 1)]
  simp

/-- Under `Metric.foldedRealPseudoMetric` on Euclidean `ℝ`, `0` and `1` have pseudometric
distance `0` yet intrinsic distance `2`. -/
theorem intrinsicDist_foldedRealPseudoMetric_zero_one :
    ENNReal.ofReal (foldedRealPseudoMetric.dist (0 : ℝ) 1) <
      intrinsicDist foldedRealPseudoMetric (0 : ℝ) 1 ∧
    intrinsicDist foldedRealPseudoMetric (0 : ℝ) 1 = 2 := by
  have hge : (2 : ℝ≥0∞) ≤ intrinsicDist foldedRealPseudoMetric (0 : ℝ) 1 := by
    refine le_iInf fun γ ↦ ?_
    obtain ⟨t, htI, ht_eq⟩ := intermediate_value_Icc zero_le_one γ.continuous_extend.continuousOn
      (by rw [γ.extend_zero, γ.extend_one]; norm_num :
        (1 / 2 : ℝ) ∈ Icc (γ.extend 0) (γ.extend 1))
    let tI : I := ⟨t, htI⟩
    have hγt : γ tI = 1 / 2 := (γ.extend_apply htI).symm.trans ht_eq
    let p : Fin 3 → I := ![0, tI, 1]
    have hp_mono : Monotone p := fun i j hij ↦ by
      fin_cases i <;> fin_cases j <;> simp_all [p, unitInterval.le_one']
    have hsum := sum_ofReal_dist_le_pathLength foldedRealPseudoMetric γ p hp_mono rfl rfl
    rw [Fin.sum_univ_two] at hsum
    have hd1 : foldedRealPseudoMetric.dist (γ (p (Fin.castSucc 0))) (γ (p (Fin.succ 0))) = 1 := by
      change foldedRealPseudoMetric.dist (γ 0) (γ tI) = 1
      rw [γ.source, hγt]; change dist (|2 * (0 : ℝ) - 1| - 1) (|2 * (1 / 2 : ℝ) - 1| - 1) = 1
      norm_num [Real.dist_eq]
    have hd2 : foldedRealPseudoMetric.dist (γ (p (Fin.castSucc 1))) (γ (p (Fin.succ 1))) = 1 := by
      change foldedRealPseudoMetric.dist (γ tI) (γ 1) = 1
      rw [hγt, γ.target]; change dist (|2 * (1 / 2 : ℝ) - 1| - 1) (|2 * (1 : ℝ) - 1| - 1) = 1
      norm_num [Real.dist_eq]
    rw [hd1, hd2, ENNReal.ofReal_one] at hsum; exact (by norm_num : (2 : ℝ≥0∞) = 1 + 1) ▸ hsum
  have hle : intrinsicDist foldedRealPseudoMetric (0 : ℝ) 1 ≤ 2 := by
    refine (intrinsicDist_le_pathLength foldedRealPseudoMetric (Path.segment (0 : ℝ) 1)).trans ?_
    have hLip (x y : ℝ) : foldedRealPseudoMetric.dist x y ≤ 2 * dist x y := by
      change dist (|2 * x - 1| - 1) (|2 * y - 1| - 1) ≤ 2 * dist x y
      rw [Real.dist_eq, Real.dist_eq, sub_sub_sub_cancel_right]
      calc |(|2 * x - 1|) - (|2 * y - 1|)| ≤ |(2 * x - 1) - (2 * y - 1)| := abs_abs_sub_abs_le _ _
        _ = 2 * |x - y| := by
          rw [show (2 * x - 1) - (2 * y - 1) = 2 * (x - y) by ring, abs_mul, abs_of_pos two_pos]
    calc pathLength foldedRealPseudoMetric (Path.segment (0 : ℝ) 1)
        ≤ ENNReal.ofReal 2 *
            pathLength (inferInstance : PseudoMetricSpace ℝ) (Path.segment (0 : ℝ) 1) :=
          pathLength_map_le_of_dist_le (inferInstance : PseudoMetricSpace ℝ) foldedRealPseudoMetric
            (continuous_id : Continuous (id : ℝ → ℝ)) zero_le_two hLip (Path.segment (0 : ℝ) 1)
      _ ≤ ENNReal.ofReal 2 * 1 := by gcongr; simpa using pathLength_segment_real_le zero_le_one
      _ = 2 := by norm_num
  have heq : intrinsicDist foldedRealPseudoMetric (0 : ℝ) 1 = 2 := le_antisymm hle hge
  exact ⟨by rw [foldedRealPseudoMetric_dist_zero_one, heq, ENNReal.ofReal_zero]; norm_num, heq⟩

/-- On Euclidean `ℝ`, the affine segment `Path.segment (0 : ℝ) 2` is an intrinsic geodesic for
the `1`-truncated Euclidean metric. -/
theorem isIntrinsicGeodesic_segment_zero_two_real :
    IsIntrinsicGeodesic (truncatedPseudoMetric (inferInstance : PseudoMetricSpace ℝ) 1)
      (Path.segment (0 : ℝ) 2) :=
  isIntrinsicGeodesic_of_pathLength_le _ <| by
    rw [intrinsicDist_truncatedReal_zero_two.2]
    exact (pathLength_mono (fun _ _ ↦ min_le_right _ _) _).trans
      (by simpa using pathLength_segment_real_le (by norm_num : (0 : ℝ) ≤ 2))

/-- On Euclidean `ℝ`, the folded loop `(Path.segment (0 : ℝ) 1).trans (Path.segment 1 0)` is not
an intrinsic geodesic for the standard Euclidean metric. -/
theorem not_isIntrinsicGeodesic_folded_loop_real :
    ¬ IsIntrinsicGeodesic (inferInstance : PseudoMetricSpace ℝ)
        ((Path.segment (0 : ℝ) 1).trans (Path.segment (1 : ℝ) 0)) := by
  rw [isIntrinsicGeodesic_iff, intrinsicDist_self, pathLength_trans]
  have h1 : (1 : ℝ≥0∞) ≤ pathLength (inferInstance : PseudoMetricSpace ℝ)
      (Path.segment (0 : ℝ) 1) := by
    simpa [Real.dist_eq] using
      edist_le_pathLength (inferInstance : PseudoMetricSpace ℝ) (Path.segment (0 : ℝ) 1)
  have h2 : (1 : ℝ≥0∞) ≤ pathLength (inferInstance : PseudoMetricSpace ℝ)
      (Path.segment (1 : ℝ) 0) := by
    simpa [Real.dist_eq] using
      edist_le_pathLength (inferInstance : PseudoMetricSpace ℝ) (Path.segment (1 : ℝ) 0)
  exact fun heq ↦ absurd (heq ▸ add_le_add h1 h2) (by norm_num)

end TruncatedAndWitnesses

end Metric

