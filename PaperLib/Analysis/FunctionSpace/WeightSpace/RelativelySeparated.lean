module

public import PaperLib.Analysis.Fourier.MultidimWienerAlgebra

/-!
# Relatively Separated Index Sets and Discrete Kernel Summability

This module develops the theory of relatively separated sets `X ⊆ EuclideanSpace ℝ (Fin d)` via
bounded intersections with shifted unit cubes `x + [0, 1]^d`, establishes countability and the
polynomial closed-ball counting estimate `|X ∩ closedBall l R| ≤ C (1 + R)^d`, proves the
Gröchenig–Leinert summability and convolution bounds for `(1 + ‖x - k‖) ^ (-s)` (`s > d`),
including the nonemptiness-guarded supremum identity and empty-set separation witness, and records
concrete positive and negative witnesses (`ℤ^d` vs `{1 / (n + 1)}`).

## Main definitions

* `PaperLib.WeightSpace.unitCube`: the shifted unit cube `x + [0, 1]^d`.
* `PaperLib.WeightSpace.IsRelativelySeparated`: relatively separated subsets of
  `EuclideanSpace ℝ (Fin d)`.

## Main results

* `PaperLib.WeightSpace.mem_unitCube_iff`, `PaperLib.WeightSpace.isRelativelySeparated_def`,
  `PaperLib.WeightSpace.isRelativelySeparated_iff`,
  `PaperLib.WeightSpace.isRelativelySeparated_iff_finite_ncard`: basic characterizations and
  equivalence with uniform finiteness and `ncard` bounds.
* `PaperLib.WeightSpace.IsRelativelySeparated.countable`: every relatively separated set is
  countable.
* `PaperLib.WeightSpace.IsRelativelySeparated.finite_inter_closedBall`,
  `PaperLib.WeightSpace.IsRelativelySeparated.ncard_inter_closedBall_le`,
  `PaperLib.WeightSpace.IsRelativelySeparated.encard_inter_closedBall_le`: closed-ball counting
  bounds.
* `PaperLib.WeightSpace.IsRelativelySeparated.summable_one_add_norm_rpow_neg`,
  `PaperLib.WeightSpace.IsRelativelySeparated.exists_tsum_one_add_norm_rpow_neg_le`,
  `PaperLib.WeightSpace.IsRelativelySeparated.exists_iSup_tsum_one_add_norm_rpow_neg_eq`,
  `PaperLib.WeightSpace.not_exists_iSup_tsum_one_add_norm_rpow_neg_eq_pos_empty`,
  `PaperLib.WeightSpace.IsRelativelySeparated.summable_one_add_norm_rpow_neg_mul`,
  `PaperLib.WeightSpace.IsRelativelySeparated.exists_tsum_one_add_norm_rpow_neg_mul_le`:
  Gröchenig–Leinert discrete kernel summability and off-diagonal convolution inequalities.
* `PaperLib.WeightSpace.isRelativelySeparated_range_intVec`,
  `PaperLib.WeightSpace.not_isRelativelySeparated_inv_nat_finOne`: lattice positive witness
  (`M = 2 ^ d`) and convergent sequence negative witness.

## References

* K. Gröchenig, *Foundations of Time-Frequency Analysis*, Birkhäuser, 2001.
  DOI: 10.1007/978-1-4612-0003-1.
* K. Gröchenig, *Describing functions: Atomic decompositions versus frames*, Monatsh. Math.
  **112** (1991), no. 1, 1–42. DOI: 10.1007/bf01321715.
* K. Gröchenig and M. Leinert, *Wiener's lemma for twisted convolution and Gabor frames*,
  J. Amer. Math. Soc. **17** (2004), no. 1, 1–18. DOI: 10.1090/s0894-0347-03-00444-2.
* H. G. Feichtinger, *Modulation Spaces: Looking Back and Ahead*, Sampl. Theory Signal Image
  Process. **5** (2006), no. 2, 109–140. DOI: 10.1007/bf03549447.
* Lukas Köhldorfer, Peter Balazs, *Wiener pairs of Banach algebras of operator-valued matrices*,
  arXiv:2407.16416 (2024) (source licensed under CC BY 4.0).
-/

open Set
open scoped ENNReal

namespace PaperLib.WeightSpace

public section

/-! ### Shifted Unit Cubes and Relatively Separated Sets -/

section CubesAndDef

variable {d : ℕ}

/-- The shifted closed unit cube `x + [0, 1]^d` in `EuclideanSpace ℝ (Fin d)`. -/
@[expose] def unitCube (x : EuclideanSpace ℝ (Fin d)) : Set (EuclideanSpace ℝ (Fin d)) :=
  {y | ∀ j, y j - x j ∈ Set.Icc (0 : ℝ) 1}

lemma unitCube_def (x : EuclideanSpace ℝ (Fin d)) :
    unitCube x = {y : EuclideanSpace ℝ (Fin d) | ∀ j, y j - x j ∈ Set.Icc (0 : ℝ) 1} :=
  rfl

@[grind =]
lemma mem_unitCube_iff (x y : EuclideanSpace ℝ (Fin d)) :
    y ∈ unitCube x ↔ ∀ j, y j - x j ∈ Set.Icc (0 : ℝ) 1 :=
  Iff.rfl

/-- Every point belongs to its own shifted unit cube `unitCube x`. -/
lemma self_mem_unitCube (x : EuclideanSpace ℝ (Fin d)) : x ∈ unitCube x := by
  simp only [mem_unitCube_iff, sub_self]
  exact fun _ ↦ ⟨le_rfl, zero_le_one⟩

lemma unitCube_nonempty (x : EuclideanSpace ℝ (Fin d)) : (unitCube x).Nonempty :=
  ⟨x, self_mem_unitCube x⟩

lemma isCompact_unitCube (x : EuclideanSpace ℝ (Fin d)) : IsCompact (unitCube x) := by
  have himg : unitCube x = (fun z : EuclideanSpace ℝ (Fin d) ↦ x + z) ''
      ((WithLp.toLp (p := 2)) '' Set.univ.pi (fun _ : Fin d ↦ Set.Icc (0 : ℝ) 1)) := by
    ext y
    simp only [mem_unitCube_iff, mem_image, mem_univ_pi]
    constructor
    · intro hy
      refine ⟨y - x, ⟨fun j ↦ y j - x j, hy, ?_⟩, add_sub_cancel x y⟩
      ext j; rfl
    · rintro ⟨z, ⟨w, hw, rfl⟩, rfl⟩ j
      simpa only [PiLp.add_apply, add_sub_cancel_left] using hw j
  rw [himg]
  exact ((isCompact_univ_pi fun _ ↦ isCompact_Icc).image (PiLp.continuous_toLp 2 _)).image
    (continuous_const.add continuous_id)

/-- A subset `X ⊆ EuclideanSpace ℝ (Fin d)` is relatively separated if the cardinalities of
`X ∩ (x + [0, 1]^d)` are uniformly bounded over all `x : EuclideanSpace ℝ (Fin d)`. -/
@[expose] def IsRelativelySeparated (X : Set (EuclideanSpace ℝ (Fin d))) : Prop :=
  ∃ M : ℕ, ∀ x : EuclideanSpace ℝ (Fin d), (X ∩ unitCube x).encard ≤ M

lemma isRelativelySeparated_def (X : Set (EuclideanSpace ℝ (Fin d))) :
    IsRelativelySeparated X = (∃ M : ℕ, ∀ x, (X ∩ unitCube x).encard ≤ M) :=
  rfl

@[grind =]
lemma isRelativelySeparated_iff (X : Set (EuclideanSpace ℝ (Fin d))) :
    IsRelativelySeparated X ↔ ∃ M : ℕ, ∀ x, (X ∩ unitCube x).encard ≤ M :=
  Iff.rfl

/-- Equivalence of `IsRelativelySeparated` with uniform finiteness and `Set.ncard` bounds. -/
theorem isRelativelySeparated_iff_finite_ncard (X : Set (EuclideanSpace ℝ (Fin d))) :
    IsRelativelySeparated X ↔
      ∃ M : ℕ, ∀ x : EuclideanSpace ℝ (Fin d),
        (X ∩ unitCube x).Finite ∧ (X ∩ unitCube x).ncard ≤ M := by
  constructor
  · rintro ⟨M, hM⟩
    refine ⟨M, fun x ↦ ?_⟩
    have hfin : (X ∩ unitCube x).Finite := Set.finite_of_encard_le_coe (hM x)
    refine ⟨hfin, ?_⟩
    have hle : ((X ∩ unitCube x).ncard : ℕ∞) ≤ M := by
      rw [hfin.cast_ncard_eq]
      exact hM x
    exact Nat.cast_le.mp hle
  · rintro ⟨M, hM⟩
    refine ⟨M, fun x ↦ ?_⟩
    rw [← (hM x).1.cast_ncard_eq]
    exact Nat.cast_le.mpr (hM x).2

lemma IsRelativelySeparated.finite_inter_unitCube {X : Set (EuclideanSpace ℝ (Fin d))}
    (hX : IsRelativelySeparated X) (x : EuclideanSpace ℝ (Fin d)) :
    (X ∩ unitCube x).Finite :=
  ((isRelativelySeparated_iff_finite_ncard X).mp hX).choose_spec x |>.1

/-- The empty set is relatively separated. -/
theorem isRelativelySeparated_empty :
    IsRelativelySeparated (∅ : Set (EuclideanSpace ℝ (Fin d))) :=
  ⟨0, fun _ ↦ by simp⟩

/-- Relative separation is inherited by subsets. -/
theorem IsRelativelySeparated.subset {X Y : Set (EuclideanSpace ℝ (Fin d))}
    (hX : IsRelativelySeparated X) (hYX : Y ⊆ X) : IsRelativelySeparated Y := by
  obtain ⟨M, hM⟩ := hX
  exact ⟨M, fun x ↦ (Set.encard_le_encard (Set.inter_subset_inter_left (unitCube x) hYX)).trans
    (hM x)⟩

/-- The union of two relatively separated sets is relatively separated. -/
theorem IsRelativelySeparated.union {X Y : Set (EuclideanSpace ℝ (Fin d))}
    (hX : IsRelativelySeparated X) (hY : IsRelativelySeparated Y) :
    IsRelativelySeparated (X ∪ Y) := by
  obtain ⟨M₁, hM₁⟩ := hX
  obtain ⟨M₂, hM₂⟩ := hY
  refine ⟨M₁ + M₂, fun x ↦ ?_⟩
  rw [Set.union_inter_distrib_right]
  refine (Set.encard_union_le _ _).trans ?_
  push_cast
  exact add_le_add (hM₁ x) (hM₂ x)

/-- Every finite set in `EuclideanSpace ℝ (Fin d)` is relatively separated. -/
theorem IsRelativelySeparated.of_finite {X : Set (EuclideanSpace ℝ (Fin d))} (hX : X.Finite) :
    IsRelativelySeparated X :=
  ⟨X.ncard, fun x ↦ by
    calc (X ∩ unitCube x).encard ≤ X.encard := Set.encard_le_encard Set.inter_subset_left
      _ = (X.ncard : ℕ∞) := hX.cast_ncard_eq.symm⟩

/-- Every relatively separated subset of `EuclideanSpace ℝ (Fin d)` is countable. -/
theorem IsRelativelySeparated.countable {X : Set (EuclideanSpace ℝ (Fin d))}
    (hX : IsRelativelySeparated X) : X.Countable := by
  have hcov : X = ⋃ k : Fin d → ℤ, X ∩ unitCube (DiscreteConvolution.intVec k) := by
    ext y
    simp only [Set.mem_iUnion, Set.mem_inter_iff]
    refine ⟨fun hy ↦ ⟨fun j ↦ ⌊y j⌋, hy, fun j ↦ ?_⟩, fun ⟨_, hy, _⟩ ↦ hy⟩
    rw [DiscreteConvolution.intVec_apply]
    exact ⟨sub_nonneg.mpr (Int.floor_le (y j)),
      (sub_lt_iff_lt_add'.mpr (Int.lt_floor_add_one (y j))).le⟩
  rw [hcov]
  exact Set.countable_iUnion fun _ ↦ (hX.finite_inter_unitCube _).countable

end CubesAndDef

/-! ### Closed-Ball Counting Estimate -/

section ClosedBallCount

variable {d : ℕ}

private lemma encard_biUnion_finset_le {α ι : Type*} (s : Finset ι) (f : ι → Set α) :
    (⋃ i ∈ s, f i).encard ≤ ∑ i ∈ s, (f i).encard := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s has ih =>
    rw [Finset.set_biUnion_insert, Finset.sum_insert has]
    refine (Set.encard_union_le _ _).trans ?_
    gcongr

private lemma closedBall_subset_iUnion_unitCube (l : EuclideanSpace ℝ (Fin d)) {R : ℝ}
    (_hR : 0 ≤ R) :
    let N : ℕ := Nat.ceil R
    let S : Finset (Fin d → ℤ) := Fintype.piFinset fun _ : Fin d ↦ Finset.Icc (-(N : ℤ)) (N : ℤ)
    Metric.closedBall l R ⊆ ⋃ k ∈ S, unitCube (l + DiscreteConvolution.intVec k) := by
  classical
  intro N S y hy
  simp only [Set.mem_iUnion, mem_unitCube_iff, PiLp.add_apply, DiscreteConvolution.intVec_apply]
  refine ⟨fun j ↦ ⌊y j - l j⌋, Fintype.mem_piFinset.mpr fun j ↦ ?_, fun j ↦ ?_⟩
  · rw [Finset.mem_Icc]
    have hdist : |y j - l j| ≤ R := by
      have h1 : ‖(y - l) j‖ ≤ ‖y - l‖ := PiLp.norm_apply_le (y - l) j
      rw [PiLp.sub_apply, Real.norm_eq_abs, ← dist_eq_norm] at h1
      exact h1.trans (Metric.mem_closedBall.mp hy)
    have hN : R ≤ (N : ℝ) := Nat.le_ceil R
    have hlow : ((-(N : ℤ) : ℤ) : ℝ) ≤ y j - l j := by
      push_cast; linarith [(abs_le.mp (hdist.trans hN)).1]
    have hhigh : y j - l j ≤ ((N : ℤ) : ℝ) := by
      push_cast; exact (abs_le.mp (hdist.trans hN)).2
    exact ⟨Int.le_floor.mpr hlow, Int.cast_le.mp ((Int.floor_le (y j - l j)).trans hhigh)⟩
  · have hsub : y j - (l j + (⌊y j - l j⌋ : ℝ)) = (y j - l j) - ⌊y j - l j⌋ := by ring
    rw [hsub]
    exact ⟨sub_nonneg.mpr (Int.floor_le _),
      (sub_lt_iff_lt_add'.mpr (Int.lt_floor_add_one _)).le⟩

/-- For any relatively separated set `X`, `X ∩ Metric.closedBall l R` is finite. -/
theorem IsRelativelySeparated.finite_inter_closedBall {X : Set (EuclideanSpace ℝ (Fin d))}
    (hX : IsRelativelySeparated X) (l : EuclideanSpace ℝ (Fin d)) (R : ℝ) :
    (X ∩ Metric.closedBall l R).Finite := by
  by_cases hR : 0 ≤ R
  · have hsub : X ∩ Metric.closedBall l R ⊆
        ⋃ k ∈ (Fintype.piFinset fun _ : Fin d ↦
          Finset.Icc (-(Nat.ceil R : ℤ)) (Nat.ceil R : ℤ)),
          X ∩ unitCube (l + DiscreteConvolution.intVec k) := by
      intro y ⟨hyX, hyB⟩
      have hcov := closedBall_subset_iUnion_unitCube l hR hyB
      simp only [Set.mem_iUnion] at hcov ⊢
      obtain ⟨k, hkS, hky⟩ := hcov
      exact ⟨k, hkS, hyX, hky⟩
    refine Set.Finite.subset ?_ hsub
    exact Finset.finite_toSet _ |>.biUnion fun k _ ↦ hX.finite_inter_unitCube _
  · push Not at hR
    have heq : X ∩ Metric.closedBall l R = ∅ := by
      ext y; simp only [Set.mem_inter_iff, Metric.mem_closedBall, Set.mem_empty_iff_false,
        iff_false, not_and]
      intro _; linarith [dist_nonneg (x := y) (y := l)]
    rw [heq]
    exact Set.finite_empty

/-- Polynomial closed-ball counting bound in `ℝ` (`Set.ncard`):
`((X ∩ Metric.closedBall l R).ncard : ℝ) ≤ C * (1 + R) ^ d` for all `l` and `R ≥ 0`. -/
theorem IsRelativelySeparated.ncard_inter_closedBall_le {X : Set (EuclideanSpace ℝ (Fin d))}
    (hX : IsRelativelySeparated X) :
    ∃ C > 0, ∀ (l : EuclideanSpace ℝ (Fin d)) (R : ℝ), 0 ≤ R →
      ((X ∩ Metric.closedBall l R).ncard : ℝ) ≤ C * (1 + R) ^ d := by
  obtain ⟨M, hM⟩ := id hX
  refine ⟨(3 : ℝ) ^ d * max (M : ℝ) 1, by positivity, fun l R hR ↦ ?_⟩
  classical
  let N : ℕ := Nat.ceil R
  let S : Finset (Fin d → ℤ) := Fintype.piFinset fun _ : Fin d ↦ Finset.Icc (-(N : ℤ)) (N : ℤ)
  have hsub : X ∩ Metric.closedBall l R ⊆
      ⋃ k ∈ S, X ∩ unitCube (l + DiscreteConvolution.intVec k) := by
    intro y ⟨hyX, hyB⟩
    have hcov := closedBall_subset_iUnion_unitCube l hR hyB
    simp only [Set.mem_iUnion] at hcov ⊢
    obtain ⟨k, hkS, hky⟩ := hcov
    exact ⟨k, hkS, hyX, hky⟩
  have hencard_le : (X ∩ Metric.closedBall l R).encard ≤ (S.card * M : ℕ) := by
    calc (X ∩ Metric.closedBall l R).encard
        ≤ (⋃ k ∈ S, X ∩ unitCube (l + DiscreteConvolution.intVec k)).encard :=
          Set.encard_le_encard hsub
      _ ≤ ∑ k ∈ S, (X ∩ unitCube (l + DiscreteConvolution.intVec k)).encard :=
          encard_biUnion_finset_le S _
      _ ≤ ∑ _ ∈ S, (M : ℕ∞) := Finset.sum_le_sum fun k _ ↦ hM _
      _ = (S.card * M : ℕ) := by simp [Finset.sum_const, nsmul_eq_mul]
  have hfin := hX.finite_inter_closedBall l R
  rw [← hfin.cast_ncard_eq, Nat.cast_le] at hencard_le
  have hcardS : S.card = (2 * N + 1) ^ d := by
    simp only [S, Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    congr 1
    rw [Int.card_Icc]
    omega
  have hN_lt : (N : ℝ) < R + 1 := Nat.ceil_lt_add_one hR
  have h3 : (2 * (N : ℝ) + 1) ≤ 3 * (1 + R) := by linarith
  calc ((X ∩ Metric.closedBall l R).ncard : ℝ)
      ≤ (S.card * M : ℕ) := by exact_mod_cast hencard_le
    _ = ((2 * (N : ℝ) + 1) ^ d) * (M : ℝ) := by
        rw [hcardS]; push_cast; ring
    _ ≤ (3 * (1 + R)) ^ d * max (M : ℝ) 1 := by
        refine mul_le_mul (pow_le_pow_left₀ (by positivity) h3 d) (le_max_left _ _)
          (Nat.cast_nonneg M) (by positivity)
    _ = ((3 : ℝ) ^ d * max (M : ℝ) 1) * (1 + R) ^ d := by
        rw [mul_pow]; ring

/-- Extended-real closed-ball counting bound (`Set.encard`):
`((X ∩ Metric.closedBall l R).encard : ℝ≥0∞) ≤ ENNReal.ofReal (C * (1 + R) ^ d)`. -/
theorem IsRelativelySeparated.encard_inter_closedBall_le {X : Set (EuclideanSpace ℝ (Fin d))}
    (hX : IsRelativelySeparated X) :
    ∃ C > 0, ∀ (l : EuclideanSpace ℝ (Fin d)) (R : ℝ), 0 ≤ R →
      ((X ∩ Metric.closedBall l R).encard : ℝ≥0∞) ≤ ENNReal.ofReal (C * (1 + R) ^ d) := by
  obtain ⟨C, hC, hbound⟩ := hX.ncard_inter_closedBall_le
  refine ⟨C, hC, fun l R hR ↦ ?_⟩
  have hfin := hX.finite_inter_closedBall l R
  rw [← hfin.cast_ncard_eq, ENat.toENNReal_coe]
  exact (ENNReal.ofReal_natCast _).symm.trans_le (ENNReal.ofReal_le_ofReal (hbound l R hR))

end ClosedBallCount

/-! ### Summability and Off-Diagonal Convolution Estimates -/

section SeparatedLemma

variable {d : ℕ}

private lemma exists_dyadic_shell :
    ∀ (J : ℕ) {r : ℝ}, 1 ≤ r → r < (2 : ℝ) ^ J →
      ∃ j < J, (2 : ℝ) ^ j ≤ r ∧ r < (2 : ℝ) ^ (j + 1)
  | 0, r, hr1, hr0 => by norm_num at hr0; linarith
  | J + 1, r, hr1, hrJ => by
    by_cases hlt : r < (2 : ℝ) ^ J
    · obtain ⟨j, hj, h1, h2⟩ := exists_dyadic_shell J hr1 hlt
      exact ⟨j, Nat.lt_succ_of_lt hj, h1, h2⟩
    · push Not at hlt
      exact ⟨J, Nat.lt_succ_self J, hlt, hrJ⟩

private lemma one_add_norm_rpow_neg_pos (x y : EuclideanSpace ℝ (Fin d)) (s : ℝ) :
    0 ≤ (1 + ‖x - y‖) ^ (-s) :=
  Real.rpow_nonneg (by linarith [norm_nonneg (x - y)]) _

private lemma card_filter_closedBall_le {X : Set (EuclideanSpace ℝ (Fin d))}
    (hX : IsRelativelySeparated X) {C : ℝ}
    (hC : ∀ (l : EuclideanSpace ℝ (Fin d)) (R : ℝ), 0 ≤ R →
      ((X ∩ Metric.closedBall l R).ncard : ℝ) ≤ C * (1 + R) ^ d)
    (F : Finset X) (x : EuclideanSpace ℝ (Fin d)) {R : ℝ} (hR : 0 ≤ R)
    (hFR : ∀ k ∈ F, ‖x - k.val‖ ≤ R) :
    (F.card : ℝ) ≤ C * (1 + R) ^ d := by
  let S : Set (EuclideanSpace ℝ (Fin d)) := Subtype.val '' (F : Set X)
  have hS_sub : S ⊆ X ∩ Metric.closedBall x R := by
    rintro y ⟨⟨k, hkX⟩, hkF, rfl⟩
    refine ⟨hkX, Metric.mem_closedBall.mpr ?_⟩
    rw [dist_eq_norm, norm_sub_rev]
    exact hFR ⟨k, hkX⟩ hkF
  have hcard : F.card = S.ncard := by
    rw [← Set.ncard_coe_finset F, ← Set.ncard_image_of_injective (F : Set X) Subtype.val_injective]
  have hncard_le : S.ncard ≤ (X ∩ Metric.closedBall x R).ncard :=
    Set.ncard_le_ncard hS_sub (hX.finite_inter_closedBall x R)
  exact (Nat.cast_le.mpr (hcard ▸ hncard_le)).trans (hC x R hR)

private lemma exists_uniform_sum_bound {X : Set (EuclideanSpace ℝ (Fin d))}
    (hX : IsRelativelySeparated X) {s : ℝ} (hs : (d : ℝ) < s) :
    ∃ B > 0, ∀ (x : EuclideanSpace ℝ (Fin d)) (F : Finset X),
      ∑ k ∈ F, (1 + ‖x - k.val‖) ^ (-s) ≤ B := by
  classical
  obtain ⟨C₀, hC₀, hball⟩ := hX.ncard_inter_closedBall_le
  set r : ℝ := (2 : ℝ) ^ ((d : ℝ) - s)
  have hr₀ : 0 < r := by positivity
  have hr₁ : r < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  set B : ℝ := C₀ * (2 : ℝ) ^ d + C₀ * (4 : ℝ) ^ d * (1 - r)⁻¹
  have hB : 0 < B := by
    have h1 : 0 < C₀ * (2 : ℝ) ^ d := by positivity
    have h2 : 0 ≤ C₀ * (4 : ℝ) ^ d * (1 - r)⁻¹ := by
      have : 0 < 1 - r := sub_pos.mpr hr₁
      positivity
    linarith
  refine ⟨B, hB, fun x F ↦ ?_⟩
  by_cases hF : F.Nonempty
  · let distFn : X → ℝ := fun k ↦ ‖x - k.val‖
    let Rmax : ℝ := F.sup' hF distFn
    obtain ⟨J, hJ⟩ := pow_unbounded_of_one_lt Rmax (by norm_num : (1 : ℝ) < 2)
    let F₀ : Finset X := F.filter (fun k ↦ distFn k < 1)
    let Fj : ℕ → Finset X :=
      fun j ↦ F.filter (fun k ↦ (2 : ℝ) ^ j ≤ distFn k ∧ distFn k < (2 : ℝ) ^ (j + 1))
    have hsub : F ⊆ F₀ ∪ (Finset.range J).biUnion Fj := by
      intro k hkF
      rw [Finset.mem_union, Finset.mem_biUnion]
      by_cases h1 : distFn k < 1
      · exact Or.inl (Finset.mem_filter.mpr ⟨hkF, h1⟩)
      · push Not at h1
        have hltJ : distFn k < (2 : ℝ) ^ J :=
          (Finset.le_sup' distFn hkF).trans_lt hJ
        obtain ⟨j, hj, hlow, hhigh⟩ := exists_dyadic_shell J h1 hltJ
        exact Or.inr ⟨j, Finset.mem_range.mpr hj, Finset.mem_filter.mpr ⟨hkF, hlow, hhigh⟩⟩
    have hs_pos : 0 < s := by
      have : (0 : ℝ) ≤ d := Nat.cast_nonneg d
      linarith
    have hF₀_bound : ∑ k ∈ F₀, (1 + ‖x - k.val‖) ^ (-s) ≤ C₀ * (2 : ℝ) ^ d := by
      have hcard := card_filter_closedBall_le hX hball F₀ x zero_le_one
        fun k hk ↦ (Finset.mem_filter.mp hk).2.le
      have hterm : ∀ k ∈ F₀, (1 + ‖x - k.val‖) ^ (-s) ≤ 1 := fun k _ ↦
        Real.rpow_le_one_of_one_le_of_nonpos (by linarith [norm_nonneg (x - k.val)])
          (neg_nonpos.mpr hs_pos.le)
      calc ∑ k ∈ F₀, (1 + ‖x - k.val‖) ^ (-s)
          ≤ ∑ _ ∈ F₀, (1 : ℝ) := Finset.sum_le_sum hterm
        _ = (F₀.card : ℝ) := by simp
        _ ≤ C₀ * (1 + 1) ^ d := hcard
        _ = C₀ * (2 : ℝ) ^ d := by norm_num
    have hFj_bound : ∀ j : ℕ, ∑ k ∈ Fj j, (1 + ‖x - k.val‖) ^ (-s) ≤
        C₀ * (4 : ℝ) ^ d * r ^ j := fun j ↦ by
      have hcard := card_filter_closedBall_le hX hball (Fj j) x (by positivity)
        fun k hk ↦ (Finset.mem_filter.mp hk).2.2.le
      have hterm : ∀ k ∈ Fj j, (1 + ‖x - k.val‖) ^ (-s) ≤ ((2 : ℝ) ^ (-s)) ^ j := fun k hk ↦ by
        have hlow : (2 : ℝ) ^ j ≤ ‖x - k.val‖ := (Finset.mem_filter.mp hk).2.1
        have h1 : (2 : ℝ) ^ j ≤ 1 + ‖x - k.val‖ := by linarith
        calc (1 + ‖x - k.val‖) ^ (-s)
            ≤ ((2 : ℝ) ^ j) ^ (-s) :=
              Real.rpow_le_rpow_of_nonpos (by positivity) h1 (neg_nonpos.mpr hs_pos.le)
          _ = ((2 : ℝ) ^ (-s)) ^ j := by
              rw [← Real.rpow_natCast (2 : ℝ) j, ← Real.rpow_mul (by norm_num),
                mul_comm, Real.rpow_mul (by norm_num), Real.rpow_natCast]
      have hpow4 : (1 + (2 : ℝ) ^ (j + 1)) ^ d ≤ (4 : ℝ) ^ d * ((2 : ℝ) ^ d) ^ j := by
        have h2j : (1 : ℝ) ≤ (2 : ℝ) ^ j := one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)
        have hbase : 1 + (2 : ℝ) ^ (j + 1) ≤ 4 * (2 : ℝ) ^ j := by
          rw [pow_succ']; linarith
        calc (1 + (2 : ℝ) ^ (j + 1)) ^ d ≤ (4 * (2 : ℝ) ^ j) ^ d :=
              pow_le_pow_left₀ (by positivity) hbase d
          _ = (4 : ℝ) ^ d * ((2 : ℝ) ^ d) ^ j := by
              rw [mul_pow, ← pow_mul, mul_comm j d, pow_mul]
      have hrj : ((2 : ℝ) ^ d) ^ j * ((2 : ℝ) ^ (-s)) ^ j = r ^ j := by
        rw [← mul_pow, ← Real.rpow_natCast (2 : ℝ) d, ← Real.rpow_add (by norm_num),
          ← sub_eq_add_neg]
      calc ∑ k ∈ Fj j, (1 + ‖x - k.val‖) ^ (-s)
          ≤ ∑ _ ∈ Fj j, ((2 : ℝ) ^ (-s)) ^ j := Finset.sum_le_sum hterm
        _ = ((Fj j).card : ℝ) * ((2 : ℝ) ^ (-s)) ^ j := by
            simp [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (C₀ * (1 + (2 : ℝ) ^ (j + 1)) ^ d) * ((2 : ℝ) ^ (-s)) ^ j :=
            mul_le_mul_of_nonneg_right hcard (by positivity)
        _ ≤ (C₀ * ((4 : ℝ) ^ d * ((2 : ℝ) ^ d) ^ j)) * ((2 : ℝ) ^ (-s)) ^ j := by gcongr
        _ = C₀ * (4 : ℝ) ^ d * (((2 : ℝ) ^ d) ^ j * ((2 : ℝ) ^ (-s)) ^ j) := by ring
        _ = C₀ * (4 : ℝ) ^ d * r ^ j := by rw [hrj]
    have hgeom : ∑ j ∈ Finset.range J, C₀ * (4 : ℝ) ^ d * r ^ j ≤
        C₀ * (4 : ℝ) ^ d * (1 - r)⁻¹ := by
      rw [← Finset.mul_sum, ← tsum_geometric_of_lt_one hr₀.le hr₁]
      exact mul_le_mul_of_nonneg_left
        ((summable_geometric_of_lt_one hr₀.le hr₁).sum_le_tsum (Finset.range J)
          fun _ _ ↦ pow_nonneg hr₀.le _)
        (by positivity)
    have hsum_union : ∀ s₁ t₁ : Finset X,
        ∑ k ∈ s₁ ∪ t₁, (1 + ‖x - k.val‖) ^ (-s) ≤
          ∑ k ∈ s₁, (1 + ‖x - k.val‖) ^ (-s) + ∑ k ∈ t₁, (1 + ‖x - k.val‖) ^ (-s) := by
      intro s₁ t₁
      have h := Finset.sum_union_inter (s₁ := s₁) (s₂ := t₁)
        (f := fun k : X ↦ (1 + ‖x - k.val‖) ^ (-s))
      have hnn : 0 ≤ ∑ k ∈ s₁ ∩ t₁, (1 + ‖x - k.val‖) ^ (-s) :=
        Finset.sum_nonneg fun k _ ↦ one_add_norm_rpow_neg_pos x k.val s
      linarith
    have hsum_biUnion : ∀ u : Finset ℕ,
        ∑ k ∈ u.biUnion Fj, (1 + ‖x - k.val‖) ^ (-s) ≤
          ∑ j ∈ u, ∑ k ∈ Fj j, (1 + ‖x - k.val‖) ^ (-s) := by
      intro u
      induction u using Finset.induction_on with
      | empty => simp
      | @insert a u ha ih =>
        rw [Finset.biUnion_insert, Finset.sum_insert ha]
        exact (hsum_union _ _).trans (by gcongr)
    calc ∑ k ∈ F, (1 + ‖x - k.val‖) ^ (-s)
        ≤ ∑ k ∈ F₀ ∪ (Finset.range J).biUnion Fj, (1 + ‖x - k.val‖) ^ (-s) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub
            fun k _ _ ↦ one_add_norm_rpow_neg_pos x k.val s
      _ ≤ (∑ k ∈ F₀, (1 + ‖x - k.val‖) ^ (-s)) +
            ∑ k ∈ (Finset.range J).biUnion Fj, (1 + ‖x - k.val‖) ^ (-s) := hsum_union _ _
      _ ≤ (∑ k ∈ F₀, (1 + ‖x - k.val‖) ^ (-s)) +
            ∑ j ∈ Finset.range J, ∑ k ∈ Fj j, (1 + ‖x - k.val‖) ^ (-s) := by
          gcongr; exact hsum_biUnion _
      _ ≤ C₀ * (2 : ℝ) ^ d + ∑ j ∈ Finset.range J, (C₀ * (4 : ℝ) ^ d * r ^ j) :=
          add_le_add hF₀_bound (Finset.sum_le_sum fun j _ ↦ hFj_bound j)
      _ ≤ C₀ * (2 : ℝ) ^ d + C₀ * (4 : ℝ) ^ d * (1 - r)⁻¹ := by gcongr
  · rw [Finset.not_nonempty_iff_eq_empty.mp hF, Finset.sum_empty]
    exact hB.le

/-- **Discrete kernel summability** (Gröchenig–Leinert): for any relatively separated set
`X ⊆ ℝ^d` and `s > d`, the series `∑' k : X, (1 + ‖x - k‖) ^ (-s)` converges for all `x`. -/
theorem IsRelativelySeparated.summable_one_add_norm_rpow_neg
    {X : Set (EuclideanSpace ℝ (Fin d))} (hX : IsRelativelySeparated X)
    {s : ℝ} (hs : (d : ℝ) < s) (x : EuclideanSpace ℝ (Fin d)) :
    Summable fun k : X ↦ (1 + ‖x - k.val‖) ^ (-s) := by
  obtain ⟨B, _, hB⟩ := exists_uniform_sum_bound hX hs
  exact summable_of_sum_le (fun k ↦ one_add_norm_rpow_neg_pos x k.val s) (hB x)

/-- Uniform upper bound for discrete kernel sums over a relatively separated set `X`, without
requiring `X.Nonempty`. -/
theorem IsRelativelySeparated.exists_tsum_one_add_norm_rpow_neg_le
    {X : Set (EuclideanSpace ℝ (Fin d))} (hX : IsRelativelySeparated X)
    {s : ℝ} (hs : (d : ℝ) < s) :
    ∃ C > 0, ∀ x : EuclideanSpace ℝ (Fin d), ∑' k : X, (1 + ‖x - k.val‖) ^ (-s) ≤ C := by
  obtain ⟨B, hB_pos, hB⟩ := exists_uniform_sum_bound hX hs
  exact ⟨B, hB_pos, fun x ↦
    Real.tsum_le_of_sum_le (fun k ↦ one_add_norm_rpow_neg_pos x k.val s) (hB x)⟩

/-- Supremum identity for nonempty relatively separated sets:
`⨆ x, ∑' k : X, (1 + ‖x - k.1‖) ^ (-s) = C` with `C > 0`. -/
theorem IsRelativelySeparated.exists_iSup_tsum_one_add_norm_rpow_neg_eq
    {X : Set (EuclideanSpace ℝ (Fin d))} (hX : IsRelativelySeparated X) [Nonempty X]
    {s : ℝ} (hs : (d : ℝ) < s) :
    ∃ C > 0, (⨆ x : EuclideanSpace ℝ (Fin d), ∑' k : X, (1 + ‖x - k.val‖) ^ (-s)) = C := by
  obtain ⟨B, _, hB⟩ := hX.exists_tsum_one_add_norm_rpow_neg_le hs
  let f : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ ∑' k : X, (1 + ‖x - k.val‖) ^ (-s)
  have hbdd : BddAbove (Set.range f) := ⟨B, by rintro _ ⟨x, rfl⟩; exact hB x⟩
  obtain ⟨k₀⟩ := ‹Nonempty X›
  have h1_le : 1 ≤ f k₀.val := by
    have hs_k₀ := hX.summable_one_add_norm_rpow_neg hs k₀.val
    have hle := hs_k₀.le_tsum k₀ fun k _ ↦ one_add_norm_rpow_neg_pos k₀.val k.val s
    simpa [f] using hle
  have hpos : 0 < ⨆ x, f x := lt_of_lt_of_le zero_lt_one (h1_le.trans (le_ciSup hbdd k₀.val))
  exact ⟨⨆ x, f x, hpos, rfl⟩

/-- Empty-set sharpness witness: when `X = ∅`, the supremum over `x : EuclideanSpace ℝ (Fin d)`
of `∑' k : X, (1 + ‖x - k.1‖) ^ (-s)` equals `0`, so no strictly positive constant `C > 0`
satisfies the supremum equality. -/
theorem not_exists_iSup_tsum_one_add_norm_rpow_neg_eq_pos_empty (s : ℝ) :
    ¬ ∃ C > 0, (⨆ x : EuclideanSpace ℝ (Fin d),
      ∑' k : (∅ : Set (EuclideanSpace ℝ (Fin d))), (1 + ‖x - k.val‖) ^ (-s)) = C := by
  rintro ⟨C, hC, hEq⟩
  have h0 : (⨆ x : EuclideanSpace ℝ (Fin d),
      ∑' k : (∅ : Set (EuclideanSpace ℝ (Fin d))), (1 + ‖x - k.val‖) ^ (-s)) = 0 := by
    simp only [tsum_empty, ciSup_const]
  linarith

private lemma one_add_norm_rpow_neg_mul_le {s : ℝ} (hs : 0 < s)
    (k l n : EuclideanSpace ℝ (Fin d)) :
    (1 + ‖k - n‖) ^ (-s) * (1 + ‖l - n‖) ^ (-s) ≤
      (2 : ℝ) ^ s * (1 + ‖k - l‖) ^ (-s) *
        ((1 + ‖k - n‖) ^ (-s) + (1 + ‖l - n‖) ^ (-s)) := by
  have hhalf : ‖k - l‖ / 2 ≤ ‖k - n‖ ∨ ‖k - l‖ / 2 ≤ ‖l - n‖ := by
    by_contra hnot; push Not at hnot
    have htri : ‖k - l‖ ≤ ‖k - n‖ + ‖l - n‖ := by
      calc ‖k - l‖ = ‖(k - n) - (l - n)‖ := by rw [sub_sub_sub_cancel_right]
        _ ≤ ‖k - n‖ + ‖l - n‖ := norm_sub_le _ _
    linarith
  have h2pow : ((1 / 2 : ℝ) * (1 + ‖k - l‖)) ^ (-s) =
      (2 : ℝ) ^ s * (1 + ‖k - l‖) ^ (-s) := by
    rw [Real.mul_rpow (by norm_num) (by linarith [norm_nonneg (k - l)]),
      show (1 / 2 : ℝ) ^ (-s) = (2 : ℝ) ^ s by
        rw [one_div, Real.inv_rpow (by norm_num), Real.rpow_neg (by norm_num), inv_inv]]
  rcases hhalf with hk | hl
  · have hpow : (1 + ‖k - n‖) ^ (-s) ≤ (2 : ℝ) ^ s * (1 + ‖k - l‖) ^ (-s) := by
      rw [← h2pow]
      exact Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (neg_nonpos.mpr hs.le)
    calc (1 + ‖k - n‖) ^ (-s) * (1 + ‖l - n‖) ^ (-s)
        ≤ (2 : ℝ) ^ s * (1 + ‖k - l‖) ^ (-s) * (1 + ‖l - n‖) ^ (-s) :=
          mul_le_mul_of_nonneg_right hpow (one_add_norm_rpow_neg_pos l n s)
      _ ≤ (2 : ℝ) ^ s * (1 + ‖k - l‖) ^ (-s) *
            ((1 + ‖k - n‖) ^ (-s) + (1 + ‖l - n‖) ^ (-s)) := by
          gcongr; exact le_add_of_nonneg_left (one_add_norm_rpow_neg_pos k n s)
  · have hpow : (1 + ‖l - n‖) ^ (-s) ≤ (2 : ℝ) ^ s * (1 + ‖k - l‖) ^ (-s) := by
      rw [← h2pow]
      exact Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (neg_nonpos.mpr hs.le)
    calc (1 + ‖k - n‖) ^ (-s) * (1 + ‖l - n‖) ^ (-s)
        ≤ (1 + ‖k - n‖) ^ (-s) * ((2 : ℝ) ^ s * (1 + ‖k - l‖) ^ (-s)) :=
          mul_le_mul_of_nonneg_left hpow (one_add_norm_rpow_neg_pos k n s)
      _ = (2 : ℝ) ^ s * (1 + ‖k - l‖) ^ (-s) * (1 + ‖k - n‖) ^ (-s) := by ring
      _ ≤ (2 : ℝ) ^ s * (1 + ‖k - l‖) ^ (-s) *
            ((1 + ‖k - n‖) ^ (-s) + (1 + ‖l - n‖) ^ (-s)) := by
          gcongr; exact le_add_of_nonneg_right (one_add_norm_rpow_neg_pos l n s)

/-- Summability of the convolution product `(1 + ‖k - n‖) ^ (-s) * (1 + ‖l - n‖) ^ (-s)`
over a relatively separated set `X` for `s > d`. -/
theorem IsRelativelySeparated.summable_one_add_norm_rpow_neg_mul
    {X : Set (EuclideanSpace ℝ (Fin d))} (hX : IsRelativelySeparated X)
    {s : ℝ} (hs : (d : ℝ) < s) (k l : X) :
    Summable fun n : X ↦ (1 + ‖k.val - n.val‖) ^ (-s) * (1 + ‖l.val - n.val‖) ^ (-s) := by
  have hs_pos : 0 < s := by
    have : (0 : ℝ) ≤ d := Nat.cast_nonneg d
    linarith
  have hmaj : Summable fun n : X ↦ (2 : ℝ) ^ s * (1 + ‖k.val - l.val‖) ^ (-s) *
      ((1 + ‖k.val - n.val‖) ^ (-s) + (1 + ‖l.val - n.val‖) ^ (-s)) :=
    ((hX.summable_one_add_norm_rpow_neg hs k.val).add
      (hX.summable_one_add_norm_rpow_neg hs l.val)).mul_left _
  exact Summable.of_nonneg_of_le
    (fun n ↦ mul_nonneg (one_add_norm_rpow_neg_pos k.val n.val s)
      (one_add_norm_rpow_neg_pos l.val n.val s))
    (fun n ↦ one_add_norm_rpow_neg_mul_le hs_pos k.val l.val n.val) hmaj

/-- **Off-diagonal discrete convolution estimate**: for any relatively separated set `X ⊆ ℝ^d`
and `s > d`, there exists `C > 0` such that
`∑' n : X, (1 + ‖k - n‖) ^ (-s) * (1 + ‖l - n‖) ^ (-s) ≤ C * (1 + ‖k - l‖) ^ (-s)`. -/
theorem IsRelativelySeparated.exists_tsum_one_add_norm_rpow_neg_mul_le
    {X : Set (EuclideanSpace ℝ (Fin d))} (hX : IsRelativelySeparated X)
    {s : ℝ} (hs : (d : ℝ) < s) :
    ∃ C > 0, ∀ k l : X,
      ∑' n : X, (1 + ‖k.val - n.val‖) ^ (-s) * (1 + ‖l.val - n.val‖) ^ (-s) ≤
        C * (1 + ‖k.val - l.val‖) ^ (-s) := by
  obtain ⟨C₀, hC₀, hbound⟩ := hX.exists_tsum_one_add_norm_rpow_neg_le hs
  refine ⟨(2 : ℝ) ^ s * (2 * C₀), by positivity, fun k l ↦ ?_⟩
  have hs_pos : 0 < s := by
    have : (0 : ℝ) ≤ d := Nat.cast_nonneg d
    linarith
  have hsk := hX.summable_one_add_norm_rpow_neg hs k.val
  have hsl := hX.summable_one_add_norm_rpow_neg hs l.val
  have hsum_maj : Summable fun n : X ↦ (2 : ℝ) ^ s * (1 + ‖k.val - l.val‖) ^ (-s) *
      ((1 + ‖k.val - n.val‖) ^ (-s) + (1 + ‖l.val - n.val‖) ^ (-s)) :=
    (hsk.add hsl).mul_left _
  calc ∑' n : X, (1 + ‖k.val - n.val‖) ^ (-s) * (1 + ‖l.val - n.val‖) ^ (-s)
      ≤ ∑' n : X, (2 : ℝ) ^ s * (1 + ‖k.val - l.val‖) ^ (-s) *
          ((1 + ‖k.val - n.val‖) ^ (-s) + (1 + ‖l.val - n.val‖) ^ (-s)) :=
        (hX.summable_one_add_norm_rpow_neg_mul hs k l).tsum_le_tsum
          (fun n ↦ one_add_norm_rpow_neg_mul_le hs_pos k.val l.val n.val) hsum_maj
    _ = (2 : ℝ) ^ s * (1 + ‖k.val - l.val‖) ^ (-s) *
          ((∑' n : X, (1 + ‖k.val - n.val‖) ^ (-s)) + ∑' n : X, (1 + ‖l.val - n.val‖) ^ (-s)) := by
        rw [tsum_mul_left, hsk.tsum_add hsl]
    _ ≤ (2 : ℝ) ^ s * (1 + ‖k.val - l.val‖) ^ (-s) * (C₀ + C₀) := by
        gcongr
        · exact hbound k.val
        · exact hbound l.val
    _ = (2 : ℝ) ^ s * (2 * C₀) * (1 + ‖k.val - l.val‖) ^ (-s) := by ring

end SeparatedLemma

/-! ### Concrete Witnesses -/

section Witnesses

/-- Positive witness: the integer lattice `Set.range (DiscreteConvolution.intVec (d := d))` in
`EuclideanSpace ℝ (Fin d)` is relatively separated with cube bound `2 ^ d`. -/
theorem isRelativelySeparated_range_intVec (d : ℕ) :
    IsRelativelySeparated (Set.range (DiscreteConvolution.intVec (d := d))) := by
  classical
  refine ⟨2 ^ d, fun x ↦ ?_⟩
  let T : Finset (Fin d → ℤ) := Fintype.piFinset fun j ↦ {⌈x j⌉, ⌈x j⌉ + 1}
  have hsub : Set.range (DiscreteConvolution.intVec (d := d)) ∩ unitCube x ⊆
      (T.image DiscreteConvolution.intVec : Set (EuclideanSpace ℝ (Fin d))) := by
    rintro _ ⟨⟨k, rfl⟩, hcube⟩
    simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe]
    refine ⟨k, Fintype.mem_piFinset.mpr fun j ↦ ?_, rfl⟩
    have hj := (mem_unitCube_iff x (DiscreteConvolution.intVec k)).mp hcube j
    rw [DiscreteConvolution.intVec_apply] at hj
    have hlow : ⌈x j⌉ ≤ k j := Int.ceil_le.mpr (sub_nonneg.mp hj.1)
    have hhigh : k j ≤ ⌈x j⌉ + 1 := by
      have h1 : (k j : ℝ) ≤ x j + 1 := by linarith [hj.2]
      have h2 : x j + 1 ≤ ((⌈x j⌉ + 1 : ℤ) : ℝ) := by
        push_cast; linarith [Int.le_ceil (x j)]
      exact Int.cast_le.mp (h1.trans h2)
    simp only [Finset.mem_insert, Finset.mem_singleton]
    omega
  have hcard : T.card ≤ 2 ^ d := by
    rw [Fintype.card_piFinset]
    calc ∏ j : Fin d, ({⌈x j⌉, ⌈x j⌉ + 1} : Finset ℤ).card
        ≤ ∏ _ : Fin d, 2 := by gcongr; exact Finset.card_le_two
      _ = 2 ^ d := by simp
  calc (Set.range (DiscreteConvolution.intVec (d := d)) ∩ unitCube x).encard
      ≤ ((T.image DiscreteConvolution.intVec : Set (EuclideanSpace ℝ (Fin d))).encard) :=
        Set.encard_le_encard hsub
    _ = ((T.image DiscreteConvolution.intVec).card : ℕ∞) := Set.encard_coe_eq_coe_finsetCard _
    _ ≤ (T.card : ℕ∞) := Nat.cast_le.mpr Finset.card_image_le
    _ ≤ ((2 ^ d : ℕ) : ℕ∞) := Nat.cast_le.mpr hcard

/-- Negative witness: the convergent sequence `{1 / (n + 1) | n : ℕ}` in
`EuclideanSpace ℝ (Fin 1)` is not relatively separated, even though it is countable and bounded. -/
theorem not_isRelativelySeparated_inv_nat_finOne :
    ¬ IsRelativelySeparated
      {y : EuclideanSpace ℝ (Fin 1) |
        ∃ n : ℕ, y = WithLp.toLp 2 (fun _ : Fin 1 ↦ ((n : ℝ) + 1)⁻¹)} := by
  intro hX
  let f : ℕ → EuclideanSpace ℝ (Fin 1) :=
    fun n ↦ WithLp.toLp 2 (fun _ : Fin 1 ↦ ((n : ℝ) + 1)⁻¹)
  have hf_inj : Function.Injective f := by
    intro m n hmn
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) hmn
    simp only [f] at h0
    have hadd : (m : ℝ) + 1 = (n : ℝ) + 1 := inv_injective h0
    exact Nat.cast_injective (add_right_cancel hadd)
  have hsub : Set.range f ⊆
      {y : EuclideanSpace ℝ (Fin 1) |
        ∃ n : ℕ, y = WithLp.toLp 2 (fun _ : Fin 1 ↦ ((n : ℝ) + 1)⁻¹)} ∩
        unitCube 0 := by
    rintro _ ⟨n, rfl⟩
    refine ⟨⟨n, rfl⟩, fun j ↦ ?_⟩
    simp only [f, PiLp.zero_apply, sub_zero, Set.mem_Icc]
    have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have h1 : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    exact ⟨inv_nonneg.mpr hpos.le, inv_le_one_of_one_le₀ h1⟩
  have hinf : (Set.range f).Infinite := Set.infinite_range_of_injective hf_inj
  exact hinf ((hX.finite_inter_unitCube 0).subset hsub)

end Witnesses

end

end PaperLib.WeightSpace
