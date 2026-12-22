module

public import PaperLib.Geometry.Sphere.CapVolume
public import PaperLib.Geometry.SpherePacking.ContactNumber

import Mathlib.Analysis.Normed.Affine.MazurUlam

/-!
# Euclidean Kissing Numbers, Spherical Codes, and Orthogonal Stabilizer Bounds

Theory of Euclidean kissing numbers `τ_d`, unit spherical codes `A(d, c)`, codimension-`k`
sphere-section kissing bounds, stabilizer product bounds for full-dimensional kissing
configurations, and the spherical cap-lift reduction from `τ_d` to `A(d + 1, (1/2 - t²)/(1 - t²))`.

## Main declarations

- `kissingNumber`, `kissingNumber_def`, `IsKissingConfiguration.finite_and_ncard_le_three_pow`,
  `IsKissingConfiguration.ncard_le_kissingNumber`, `kissingNumber_le_three_pow`,
  `exists_isKissingConfiguration_ncard_eq_kissingNumber`, `kissingNumber_zero`,
  `kissingNumber_one`, `kissingNumber_mono`, `two_le_kissingNumber`, `kissingNumber_pos`
- `IsSphericalCode`, `isSphericalCode_def`, `isSphericalCode_iff`, `isSphericalCode_empty`,
  `IsSphericalCode.mono`, `IsSphericalCode.mono_bound`,
  `isKissingConfiguration_one_zero_iff_isSphericalCode_half`, `IsSphericalCode.finite`,
  `sphericalCodeMaxCard`, `sphericalCodeMaxCard_def`, `sphericalCodeMaxCard_zero`,
  `IsSphericalCode.ncard_le_sphericalCodeMaxCard`, `sphericalCodeMaxCard_mono_right`,
  `exists_isSphericalCode_ncard_eq_sphericalCodeMaxCard`,
  `kissingNumber_eq_sphericalCodeMaxCard_half`
- `IsKissingConfiguration.ncard_subset_orthogonal_le_kissingNumber`,
  `IsKissingConfiguration.ncard_filter_inner_eq_le_kissingNumber`,
  `finite_stabilizer_kissingConfiguration`, `natCard_stabilizer_kissingConfiguration_le_prod`,
  `prod_Icc_kissingNumber_le_pow`, `natCard_stabilizer_kissingConfiguration_le_pow`
- `kissingNumber_mul_capVolume_le_sphericalCodeMaxCard`,
  `sphericalCodeMaxCard_half_le_mul_inv_capVolume`

## References

* Nikolay Dolbilin, Alexey Garber, Egon Schulte, Marjorie Senechal, *Bounds for the Regularity
  Radius of Delone Sets*, arXiv:2306.11127 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace EuclideanGeometry

open MeasureTheory Metric Real Set
open scoped Pointwise RealInnerProductSpace

/-! ### Euclidean kissing numbers and unit spherical codes -/

section KissingAndSphericalCodes

/-- The `d`-dimensional Euclidean kissing number `τ_d`: the maximum cardinality of a finite
unit-radius kissing configuration around `0` in `ℝ^d`. -/
noncomputable def kissingNumber (d : ℕ) : ℕ :=
  sSup { n : ℕ | ∃ S : Set (EuclideanSpace ℝ (Fin d)),
    S.Finite ∧ S.ncard = n ∧ IsKissingConfiguration 1 0 S }

/-- Definitional unfolding of `EuclideanGeometry.kissingNumber`. -/
theorem kissingNumber_def (d : ℕ) :
    kissingNumber d = sSup { n : ℕ | ∃ S : Set (EuclideanSpace ℝ (Fin d)),
      S.Finite ∧ S.ncard = n ∧ IsKissingConfiguration 1 0 S } := rfl

private theorem card_finset_le_ratio_pow_of_isSpherePacking {d : ℕ} {r R : ℝ}
    {x : EuclideanSpace ℝ (Fin d)} {S : Set (EuclideanSpace ℝ (Fin d))}
    (hS : IsSpherePacking r S) (hR : 0 ≤ R) (hdist : ∀ y ∈ S, dist x y ≤ R)
    (F : Finset (EuclideanSpace ℝ (Fin d))) (hFS : (F : Set (EuclideanSpace ℝ (Fin d))) ⊆ S) :
    (F.card : ℝ) ≤ ((R + r) / r) ^ d := by
  have hr : 0 < r := hS.pos
  have hRr : 0 < R + r := by linarith
  have hdisj : (F : Set (EuclideanSpace ℝ (Fin d))).PairwiseDisjoint fun y ↦ ball y r :=
    fun y₁ hy₁ y₂ hy₂ hne ↦ Metric.ball_disjoint_ball <| by
      linarith [hS.dist_le (hFS hy₁) (hFS hy₂) hne]
  have hsub : (⋃ y ∈ F, ball y r) ⊆ ball x (R + r) := by
    intro z hz
    rcases Set.mem_iUnion₂.mp hz with ⟨y, hyF, hzy⟩
    rw [mem_ball] at hzy ⊢
    linarith [dist_triangle z y x, dist_comm x y, hdist y (hFS hyF)]
  have hvol_le : (∑ y ∈ F, volume (ball y r)).toReal ≤ (volume (ball x (R + r))).toReal := by
    rw [← measure_biUnion_finset hdisj fun _ _ ↦ measurableSet_ball]
    exact ENNReal.toReal_mono measure_ball_lt_top.ne (measure_mono hsub)
  rw [ENNReal.toReal_sum fun _ _ ↦ measure_ball_lt_top.ne] at hvol_le
  have hball_eq : ∀ z : EuclideanSpace ℝ (Fin d), ∀ ρ > 0,
      (volume (ball z ρ)).toReal = Metric.unitBallVolume d * ρ ^ d := fun z ρ hρ ↦ by
    rw [Measure.addHaar_ball_center, ← Measure.real_def,
      Metric.volume_real_ball_euclideanSpace_of_pos d hρ]
  simp_rw [hball_eq _ r hr, hball_eq x (R + r) hRr, Finset.sum_const, nsmul_eq_mul] at hvol_le
  have hpos : 0 < Metric.unitBallVolume d * r ^ d :=
    mul_pos (Metric.unitBallVolume_pos d) (pow_pos hr d)
  rw [div_pow, le_div_iff₀ (pow_pos hr d)]
  nlinarith [Metric.unitBallVolume_pos d]

private theorem finite_and_ncard_le_of_forall_finset_card_le {α : Type*} {S : Set α} {M : ℕ}
    (h : ∀ F : Finset α, (F : Set α) ⊆ S → F.card ≤ M) : S.Finite ∧ S.ncard ≤ M := by
  have hfin : S.Finite := by
    by_contra hinf
    obtain ⟨F, hFS, hcard⟩ := Set.Infinite.exists_subset_card_eq hinf (M + 1)
    have hle := h F hFS
    omega
  refine ⟨hfin, ?_⟩
  rw [← hfin.coe_toFinset, Set.ncard_coe_finset]
  exact h hfin.toFinset (by simp)

/-- Every radius-`r` kissing configuration around `x` in `ℝ^d` is finite of cardinality at most
`3 ^ d`. -/
theorem IsKissingConfiguration.finite_and_ncard_le_three_pow {d : ℕ} {r : ℝ}
    {x : EuclideanSpace ℝ (Fin d)} {S : Set (EuclideanSpace ℝ (Fin d))}
    (h : IsKissingConfiguration r x S) : S.Finite ∧ S.ncard ≤ 3 ^ d := by
  have hr : 0 < r := h.isSpherePacking.pos
  refine finite_and_ncard_le_of_forall_finset_card_le fun F hFS ↦ ?_
  have hle := card_finset_le_ratio_pow_of_isSpherePacking h.isSpherePacking (by linarith)
    (fun y hy ↦ (h.dist_eq hy).le) F hFS
  rw [show (2 * r + r) / r = (3 : ℝ) by field_simp [hr.ne']; ring] at hle
  exact_mod_cast hle

private theorem bddAbove_kissingCardSet (d : ℕ) :
    BddAbove { n : ℕ | ∃ S : Set (EuclideanSpace ℝ (Fin d)),
      S.Finite ∧ S.ncard = n ∧ IsKissingConfiguration 1 0 S } :=
  ⟨3 ^ d, fun _ ⟨_, _, hcard, hS⟩ ↦ hcard ▸ hS.finite_and_ncard_le_three_pow.2⟩

/-- Every radius-`r` kissing configuration around `x` in `ℝ^d` has cardinality at most
`kissingNumber d`. -/
theorem IsKissingConfiguration.ncard_le_kissingNumber {d : ℕ} {r : ℝ}
    {x : EuclideanSpace ℝ (Fin d)} {S : Set (EuclideanSpace ℝ (Fin d))}
    (h : IsKissingConfiguration r x S) : S.ncard ≤ kissingNumber d := by
  have hr : 0 < r := h.isSpherePacking.pos
  let f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) := fun y ↦ r⁻¹ • (y - x)
  have hf_inj : Function.Injective f := fun y₁ y₂ heq ↦
    sub_left_injective (smul_right_injective _ (inv_ne_zero hr.ne') heq)
  have hS' : IsKissingConfiguration 1 0 (f '' S) := by
    rw [isKissingConfiguration_iff, isSpherePacking_iff]
    refine ⟨⟨zero_lt_one, ?_⟩, ?_⟩
    · rintro _ ⟨y₁, hy₁, rfl⟩ _ ⟨y₂, hy₂, rfl⟩ hne
      have hy_ne : y₁ ≠ y₂ := fun hy ↦ hne (congrArg f hy)
      have hd := h.isSpherePacking.dist_le hy₁ hy₂ hy_ne
      rw [dist_eq_norm, show f y₁ - f y₂ = r⁻¹ • (y₁ - y₂) by simp [f, smul_sub], norm_smul,
        Real.norm_of_nonneg (inv_nonneg.mpr hr.le), ← dist_eq_norm]
      exact (le_inv_mul_iff₀ hr).mpr (by linarith)
    · rintro _ ⟨y, hy, rfl⟩
      rw [dist_zero_left, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr.le),
        ← dist_eq_norm, dist_comm, h.dist_eq hy]
      field_simp [hr.ne']
  have hfin : S.Finite := h.finite_and_ncard_le_three_pow.1
  rw [kissingNumber_def, ← Set.ncard_image_of_injective S hf_inj]
  exact le_csSup (bddAbove_kissingCardSet d) ⟨f '' S, hfin.image f, rfl, hS'⟩

/-- Universal volume-packing upper bound on the Euclidean kissing number: `τ_d ≤ 3 ^ d`. -/
theorem kissingNumber_le_three_pow (d : ℕ) : kissingNumber d ≤ 3 ^ d := by
  rw [kissingNumber_def]
  exact csSup_le' fun _ ⟨_, _, hcard, hS⟩ ↦ hcard ▸ hS.finite_and_ncard_le_three_pow.2

/-- For every dimension `d : ℕ`, there exists a finite unit-radius kissing configuration around `0`
in `ℝ^d` attaining cardinality `kissingNumber d`. -/
theorem exists_isKissingConfiguration_ncard_eq_kissingNumber (d : ℕ) :
    ∃ S : Set (EuclideanSpace ℝ (Fin d)),
      S.Finite ∧ S.ncard = kissingNumber d ∧ IsKissingConfiguration 1 0 S := by
  have h0 : (0 : ℕ) ∈ { n : ℕ | ∃ S : Set (EuclideanSpace ℝ (Fin d)),
      S.Finite ∧ S.ncard = n ∧ IsKissingConfiguration 1 0 S } :=
    ⟨∅, Set.finite_empty, Set.ncard_empty _,
      isKissingConfiguration_iff.mpr ⟨isSpherePacking_iff.mpr ⟨zero_lt_one, by simp⟩, by simp⟩⟩
  exact Nat.sSup_mem ⟨0, h0⟩ (bddAbove_kissingCardSet d)

/-- In dimension `0`, the Euclidean kissing number is `0`. -/
@[simp, grind =]
theorem kissingNumber_zero : kissingNumber 0 = 0 := by
  obtain ⟨S, _, hcard, hS⟩ := exists_isKissingConfiguration_ncard_eq_kissingNumber 0
  have hSe : S = ∅ := Set.eq_empty_of_forall_notMem fun y hy ↦ by
    have hd := hS.dist_eq hy
    rw [Subsingleton.elim y 0, dist_self] at hd
    linarith
  rw [← hcard, hSe, Set.ncard_empty]

/-- In dimension `1`, the Euclidean kissing number is `2`. -/
@[simp, grind =]
theorem kissingNumber_one : kissingNumber 1 = 2 := by
  let e₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
  let P : Set (EuclideanSpace ℝ (Fin 1)) := {(-2 : ℝ) • e₀, (2 : ℝ) • e₀}
  have hne : (-2 : ℝ) • e₀ ≠ (2 : ℝ) • e₀ := fun h ↦ by
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) h
    simp [e₀] at h0
    norm_num at h0
  refine le_antisymm ?_ ?_
  · obtain ⟨S, _, hcard, hS⟩ := exists_isKissingConfiguration_ncard_eq_kissingNumber 1
    have hsub : S ⊆ P := fun y hy ↦ by
      have hd : ‖y‖ = 2 := by simpa [dist_zero_left] using hS.dist_eq hy
      have hsq : (y 0) ^ 2 = 2 ^ 2 := by
        have hn := EuclideanSpace.norm_sq_eq y
        rw [hd, Fin.sum_univ_one, Real.norm_eq_abs, sq_abs] at hn
        linarith
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with hy0 | hy0
      · right; ext i; rw [Fin.eq_zero i]; simp [e₀, hy0]
      · left; ext i; rw [Fin.eq_zero i]; simp [e₀, hy0]
    rw [← hcard]
    exact (Set.ncard_le_ncard hsub ((Set.finite_singleton _).insert _)).trans
      (by rw [Set.ncard_pair hne])
  · have hP : IsKissingConfiguration 1 0 P := by
      rw [isKissingConfiguration_iff, isSpherePacking_iff]
      refine ⟨⟨zero_lt_one, ?_⟩, ?_⟩
      · rintro a (rfl | rfl) b (rfl | rfl) hab
        · exact absurd rfl hab
        · rw [dist_eq_norm, show (-2 : ℝ) • e₀ - (2 : ℝ) • e₀ = (-4 : ℝ) • e₀ by module,
            norm_smul]
          norm_num [e₀]
        · rw [dist_eq_norm, show (2 : ℝ) • e₀ - (-2 : ℝ) • e₀ = (4 : ℝ) • e₀ by module,
            norm_smul]
          norm_num [e₀]
        · exact absurd rfl hab
      · rintro y (rfl | rfl) <;> norm_num [dist_zero_left, norm_smul, e₀]
    have hle := hP.ncard_le_kissingNumber
    rwa [Set.ncard_pair hne] at hle

private def padZeroLinearIsometry {d₁ d₂ : ℕ} (h : d₁ ≤ d₂) :
    EuclideanSpace ℝ (Fin d₁) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d₂) where
  toFun x := WithLp.toLp 2 fun j : Fin d₂ ↦ if hj : (j : ℕ) < d₁ then x ⟨j, hj⟩ else 0
  map_add' x y := by
    ext j; simp only [PiLp.add_apply]; split_ifs <;> simp
  map_smul' c x := by
    ext j; simp only [PiLp.smul_apply, RingHom.id_apply]; split_ifs <;> simp
  norm_map' x := by
    let y : EuclideanSpace ℝ (Fin d₂) :=
      WithLp.toLp 2 fun j : Fin d₂ ↦ if hj : (j : ℕ) < d₁ then x ⟨j, hj⟩ else 0
    have hsq : ‖y‖ ^ 2 = ‖x‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      have hsub : ∑ j ∈ Finset.univ.image (Fin.castLE h),
          ‖(if hj : (j : ℕ) < d₁ then x ⟨j, hj⟩ else 0)‖ ^ 2 =
          ∑ j : Fin d₂, ‖(if hj : (j : ℕ) < d₁ then x ⟨j, hj⟩ else 0)‖ ^ 2 := by
        refine Finset.sum_subset (Finset.subset_univ _) fun j _ hj_not ↦ ?_
        have hge : ¬ (j : ℕ) < d₁ := fun hj ↦
          hj_not (Finset.mem_image.mpr ⟨⟨j, hj⟩, Finset.mem_univ _, rfl⟩)
        simp [hge]
      rw [← hsub, Finset.sum_image fun _ _ _ _ heq ↦ Fin.castLE_injective h heq]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp [i.isLt]
    change ‖y‖ = ‖x‖
    nlinarith [norm_nonneg x, norm_nonneg y]

/-- Monotonicity of the Euclidean kissing number with respect to dimension:
`d₁ ≤ d₂ → τ_{d₁} ≤ τ_{d₂}`. -/
theorem kissingNumber_mono {d₁ d₂ : ℕ} (h : d₁ ≤ d₂) : kissingNumber d₁ ≤ kissingNumber d₂ := by
  obtain ⟨S, _, hcard, hS⟩ := exists_isKissingConfiguration_ncard_eq_kissingNumber d₁
  let ι := padZeroLinearIsometry h
  have hS' : IsKissingConfiguration 1 0 (ι '' S) := by
    rw [isKissingConfiguration_iff]
    refine ⟨hS.isSpherePacking.image_isometry ι.isometry, ?_⟩
    rintro _ ⟨y, hy, rfl⟩
    rw [← map_zero ι, ι.dist_map, hS.dist_eq hy]
  rw [← hcard, ← Set.ncard_image_of_injective S ι.injective]
  exact hS'.ncard_le_kissingNumber

/-- In every positive dimension `d ≥ 1`, the Euclidean kissing number satisfies `2 ≤ τ_d`. -/
theorem two_le_kissingNumber {d : ℕ} (hd : 1 ≤ d) : 2 ≤ kissingNumber d :=
  kissingNumber_one ▸ kissingNumber_mono hd

/-- In every positive dimension `d ≥ 1`, the Euclidean kissing number is strictly positive. -/
theorem kissingNumber_pos {d : ℕ} (hd : 1 ≤ d) : 0 < kissingNumber d :=
  Nat.lt_of_lt_of_le (by decide : 0 < 2) (two_le_kissingNumber hd)

/-- `C` is a unit spherical code in `ℝ^d` with inner-product bound `c` if every `x ∈ C` has unit
norm and distinct points in `C` have inner product at most `c`. -/
def IsSphericalCode (d : ℕ) (c : ℝ) (C : Set (EuclideanSpace ℝ (Fin d))) : Prop :=
  (∀ x ∈ C, ‖x‖ = 1) ∧ C.Pairwise fun x y ↦ ⟪x, y⟫ ≤ c

/-- Definitional unfolding of `EuclideanGeometry.IsSphericalCode`. -/
theorem isSphericalCode_def (d : ℕ) (c : ℝ) (C : Set (EuclideanSpace ℝ (Fin d))) :
    IsSphericalCode d c C = ((∀ x ∈ C, ‖x‖ = 1) ∧ C.Pairwise fun x y ↦ ⟪x, y⟫ ≤ c) := rfl

/-- Characterization of `EuclideanGeometry.IsSphericalCode`. -/
@[simp, grind =]
theorem isSphericalCode_iff {d : ℕ} {c : ℝ} {C : Set (EuclideanSpace ℝ (Fin d))} :
    IsSphericalCode d c C ↔ (∀ x ∈ C, ‖x‖ = 1) ∧ C.Pairwise fun x y ↦ ⟪x, y⟫ ≤ c := Iff.rfl

/-- The empty set is a unit spherical code for every dimension `d` and bound `c`. -/
theorem isSphericalCode_empty (d : ℕ) (c : ℝ) :
    IsSphericalCode d c (∅ : Set (EuclideanSpace ℝ (Fin d))) := by simp

/-- Subset monotonicity of unit spherical codes. -/
theorem IsSphericalCode.mono {d : ℕ} {c : ℝ} {C D : Set (EuclideanSpace ℝ (Fin d))}
    (hC : IsSphericalCode d c C) (hDC : D ⊆ C) : IsSphericalCode d c D :=
  ⟨fun x hx ↦ hC.1 x (hDC hx), hC.2.mono hDC⟩

/-- Inner-product bound monotonicity of unit spherical codes. -/
theorem IsSphericalCode.mono_bound {d : ℕ} {c₁ c₂ : ℝ} {C : Set (EuclideanSpace ℝ (Fin d))}
    (hC : IsSphericalCode d c₁ C) (hc : c₁ ≤ c₂) : IsSphericalCode d c₂ C :=
  ⟨hC.1, fun _ hx _ hy hne ↦ (hC.2 hx hy hne).trans hc⟩

/-- Rescaling by `1 / 2` identifies unit-radius kissing configurations around `0` in `ℝ^d` with
unit spherical codes of inner-product bound `1 / 2`. -/
theorem isKissingConfiguration_one_zero_iff_isSphericalCode_half {d : ℕ}
    {S : Set (EuclideanSpace ℝ (Fin d))} :
    IsKissingConfiguration 1 0 S ↔ IsSphericalCode d (1 / 2) ((2⁻¹ : ℝ) • S) := by
  rw [isKissingConfiguration_iff, isSpherePacking_iff, isSphericalCode_iff]
  constructor
  · rintro ⟨⟨_, hpair⟩, hnorm⟩
    refine ⟨?_, ?_⟩
    · rintro _ ⟨x, hx, rfl⟩
      have hx2 : ‖x‖ = 2 := by simpa [dist_zero_left] using hnorm x hx
      rw [norm_smul, hx2]; norm_num
    · rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ hne
      have hxy_ne : x ≠ y := fun h ↦ hne (congrArg ((2⁻¹ : ℝ) • ·) h)
      have hd : 2 ≤ ‖x - y‖ := by simpa [dist_eq_norm] using hpair hx hy hxy_ne
      have hu : ‖(2⁻¹ : ℝ) • x‖ = 1 := by
        have hx2 : ‖x‖ = 2 := by simpa [dist_zero_left] using hnorm x hx
        rw [norm_smul, hx2]; norm_num
      have hv : ‖(2⁻¹ : ℝ) • y‖ = 1 := by
        have hy2 : ‖y‖ = 2 := by simpa [dist_zero_left] using hnorm y hy
        rw [norm_smul, hy2]; norm_num
      have hsub_norm : 1 ≤ ‖(2⁻¹ : ℝ) • x - (2⁻¹ : ℝ) • y‖ := by
        rw [← smul_sub, norm_smul]; norm_num; linarith
      have hsq := norm_sub_sq_real ((2⁻¹ : ℝ) • x) ((2⁻¹ : ℝ) • y)
      rw [hu, hv] at hsq
      nlinarith [norm_nonneg ((2⁻¹ : ℝ) • x - (2⁻¹ : ℝ) • y)]
  · rintro ⟨hunit, hpair⟩
    refine ⟨⟨zero_lt_one, ?_⟩, ?_⟩
    · intro x hx y hy hne
      have hu_mem : (2⁻¹ : ℝ) • x ∈ (2⁻¹ : ℝ) • S := ⟨x, hx, rfl⟩
      have hv_mem : (2⁻¹ : ℝ) • y ∈ (2⁻¹ : ℝ) • S := ⟨y, hy, rfl⟩
      have huv_ne : (2⁻¹ : ℝ) • x ≠ (2⁻¹ : ℝ) • y :=
        smul_right_injective _ (by norm_num : (2⁻¹ : ℝ) ≠ 0) |>.ne hne
      have hinner : ⟪(2⁻¹ : ℝ) • x, (2⁻¹ : ℝ) • y⟫ ≤ 1 / 2 := hpair hu_mem hv_mem huv_ne
      have hsq := norm_sub_sq_real ((2⁻¹ : ℝ) • x) ((2⁻¹ : ℝ) • y)
      rw [hunit _ hu_mem, hunit _ hv_mem] at hsq
      have hnorm_ge : 1 ≤ ‖(2⁻¹ : ℝ) • x - (2⁻¹ : ℝ) • y‖ := by
        nlinarith [norm_nonneg ((2⁻¹ : ℝ) • x - (2⁻¹ : ℝ) • y)]
      rw [← smul_sub, norm_smul] at hnorm_ge
      norm_num at hnorm_ge
      rw [dist_eq_norm]
      linarith
    · intro x hx
      have hu := hunit ((2⁻¹ : ℝ) • x) ⟨x, hx, rfl⟩
      rw [norm_smul] at hu
      norm_num at hu
      rw [dist_zero_left]
      linarith

private theorem finite_and_ncard_le_of_isSphericalCode {d : ℕ} {c : ℝ}
    {C : Set (EuclideanSpace ℝ (Fin d))} (hc : c < 1) (hC : IsSphericalCode d c C) :
    C.Finite ∧
      C.ncard ≤ ⌊((1 + Real.sqrt (2 * (1 - c)) / 2) / (Real.sqrt (2 * (1 - c)) / 2)) ^ d⌋₊ := by
  let r : ℝ := Real.sqrt (2 * (1 - c)) / 2
  have h2c : 0 < 2 * (1 - c) := by linarith
  have hr : 0 < r := div_pos (Real.sqrt_pos.mpr h2c) two_pos
  have hpack : IsSpherePacking r C := by
    rw [isSpherePacking_iff]
    refine ⟨hr, fun x hx y hy hne ↦ ?_⟩
    have hsq := norm_sub_sq_real x y
    rw [hC.1 x hx, hC.1 y hy] at hsq
    have hpair_le : ⟪x, y⟫ ≤ c := hC.2 hx hy hne
    have hge : (2 * r) ^ 2 ≤ ‖x - y‖ ^ 2 := by
      have hr2 : (2 * r) ^ 2 = 2 * (1 - c) := by
        rw [show 2 * r = Real.sqrt (2 * (1 - c)) by dsimp only [r]; ring, Real.sq_sqrt h2c.le]
      nlinarith
    dsimp only
    rw [dist_eq_norm]
    nlinarith [norm_nonneg (x - y), hr]
  refine finite_and_ncard_le_of_forall_finset_card_le fun F hFC ↦ ?_
  have hle := card_finset_le_ratio_pow_of_isSpherePacking hpack zero_le_one
    (fun y hy ↦ by rw [dist_zero_left, hC.1 y hy]) F hFC
  exact Nat.le_floor hle

/-- Every unit spherical code in `ℝ^d` with inner-product bound `c < 1` is finite. -/
theorem IsSphericalCode.finite {d : ℕ} {c : ℝ} {C : Set (EuclideanSpace ℝ (Fin d))}
    (hc : c < 1) (hC : IsSphericalCode d c C) : C.Finite :=
  (finite_and_ncard_le_of_isSphericalCode hc hC).1

/-- The maximum cardinality `A(d, c)` of a finite unit spherical code in `ℝ^d` with pairwise inner
products at most `c` (`0` if unbounded). -/
noncomputable def sphericalCodeMaxCard (d : ℕ) (c : ℝ) : ℕ :=
  sSup { n : ℕ | ∃ C : Set (EuclideanSpace ℝ (Fin d)),
    C.Finite ∧ C.ncard = n ∧ IsSphericalCode d c C }

/-- Definitional unfolding of `EuclideanGeometry.sphericalCodeMaxCard`. -/
theorem sphericalCodeMaxCard_def (d : ℕ) (c : ℝ) :
    sphericalCodeMaxCard d c = sSup { n : ℕ | ∃ C : Set (EuclideanSpace ℝ (Fin d)),
      C.Finite ∧ C.ncard = n ∧ IsSphericalCode d c C } := rfl

private theorem bddAbove_sphericalCodeCardSet (d : ℕ) {c : ℝ} (hc : c < 1) :
    BddAbove { n : ℕ | ∃ C : Set (EuclideanSpace ℝ (Fin d)),
      C.Finite ∧ C.ncard = n ∧ IsSphericalCode d c C } :=
  ⟨⌊((1 + Real.sqrt (2 * (1 - c)) / 2) / (Real.sqrt (2 * (1 - c)) / 2)) ^ d⌋₊,
    fun _ ⟨_, _, hcard, hC⟩ ↦ hcard ▸ (finite_and_ncard_le_of_isSphericalCode hc hC).2⟩

/-- Every unit spherical code `C` in `ℝ^d` with `c < 1` satisfies
`C.ncard ≤ sphericalCodeMaxCard d c`. -/
theorem IsSphericalCode.ncard_le_sphericalCodeMaxCard {d : ℕ} {c : ℝ}
    {C : Set (EuclideanSpace ℝ (Fin d))} (hc : c < 1) (hC : IsSphericalCode d c C) :
    C.ncard ≤ sphericalCodeMaxCard d c :=
  le_csSup (bddAbove_sphericalCodeCardSet d hc) ⟨C, hC.finite hc, rfl, hC⟩

/-- In dimension `0`, no vector has norm `1`, so `sphericalCodeMaxCard 0 c = 0`. -/
@[simp, grind =]
theorem sphericalCodeMaxCard_zero (c : ℝ) : sphericalCodeMaxCard 0 c = 0 := by
  rw [sphericalCodeMaxCard_def]
  refine Nat.eq_zero_of_le_zero (csSup_le' fun n ⟨C, _, hcard, hC⟩ ↦ ?_)
  have hCe : C = ∅ := Set.eq_empty_of_forall_notMem fun x hx ↦ by
    have hn := hC.1 x hx
    rw [Subsingleton.elim x 0, norm_zero] at hn
    norm_num at hn
  simp [← hcard, hCe]

/-- Monotonicity of `sphericalCodeMaxCard d c` in the inner-product threshold `c < 1`. -/
theorem sphericalCodeMaxCard_mono_right (d : ℕ) {c₁ c₂ : ℝ} (hc : c₁ ≤ c₂) (hc₂ : c₂ < 1) :
    sphericalCodeMaxCard d c₁ ≤ sphericalCodeMaxCard d c₂ := by
  rw [sphericalCodeMaxCard_def]
  exact csSup_le' fun _ ⟨C, _, hcard, hC⟩ ↦
    hcard ▸ (hC.mono_bound hc).ncard_le_sphericalCodeMaxCard hc₂

/-- For every `d : ℕ` and `c < 1`, there exists a finite unit spherical code in `ℝ^d` attaining
cardinality `sphericalCodeMaxCard d c`. -/
theorem exists_isSphericalCode_ncard_eq_sphericalCodeMaxCard (d : ℕ) {c : ℝ} (hc : c < 1) :
    ∃ C : Set (EuclideanSpace ℝ (Fin d)),
      C.Finite ∧ C.ncard = sphericalCodeMaxCard d c ∧ IsSphericalCode d c C := by
  have h0 : (0 : ℕ) ∈ { n : ℕ | ∃ C : Set (EuclideanSpace ℝ (Fin d)),
      C.Finite ∧ C.ncard = n ∧ IsSphericalCode d c C } :=
    ⟨∅, Set.finite_empty, Set.ncard_empty _, by simp⟩
  exact Nat.sSup_mem ⟨0, h0⟩ (bddAbove_sphericalCodeCardSet d hc)

/-- The Euclidean kissing number `τ_d` equals the maximum unit spherical code cardinality
`sphericalCodeMaxCard d (1 / 2)`. -/
theorem kissingNumber_eq_sphericalCodeMaxCard_half (d : ℕ) :
    kissingNumber d = sphericalCodeMaxCard d (1 / 2) := by
  rw [kissingNumber_def, sphericalCodeMaxCard_def]
  congr 1; ext n; constructor
  · rintro ⟨S, hSfin, rfl, hS⟩
    refine ⟨(2⁻¹ : ℝ) • S, hSfin.image _, ?_,
      isKissingConfiguration_one_zero_iff_isSphericalCode_half.mp hS⟩
    rw [← Set.image_smul,
      Set.ncard_image_of_injective S (smul_right_injective _ (by norm_num : (2⁻¹ : ℝ) ≠ 0))]
  · rintro ⟨C, hCfin, rfl, hC⟩
    have hsmul : (2⁻¹ : ℝ) • ((2 : ℝ) • C) = C := by
      ext x; simp [smul_smul]
    refine ⟨(2 : ℝ) • C, hCfin.image _, ?_,
      isKissingConfiguration_one_zero_iff_isSphericalCode_half.mpr (hsmul.symm ▸ hC)⟩
    rw [← Set.image_smul,
      Set.ncard_image_of_injective C (smul_right_injective _ (by norm_num : (2 : ℝ) ≠ 0))]

end KissingAndSphericalCodes

/-! ### Codimension-`k` sphere-section bounds and stabilizer product bounds -/

section OrthogonalSectionAndStabilizer

/-- Codimension-`k` sphere-section bound: if `S` is a radius-`r` kissing configuration around `0`
in `ℝ^d`, `V` is a proper subspace (`finrank ℝ V < d`), `c ∈ V`, and `T ⊆ S` satisfies
`∀ y ∈ T, y - c ∈ Vᗮ`, then `T.ncard ≤ kissingNumber (d - Module.finrank ℝ V)`. -/
theorem IsKissingConfiguration.ncard_subset_orthogonal_le_kissingNumber {d : ℕ} {r : ℝ}
    {S T : Set (EuclideanSpace ℝ (Fin d))} (hS : IsKissingConfiguration r 0 S)
    (V : Submodule ℝ (EuclideanSpace ℝ (Fin d))) (hV : Module.finrank ℝ V < d)
    {c : EuclideanSpace ℝ (Fin d)} (hc : c ∈ V) (hTS : T ⊆ S) (hT : ∀ y ∈ T, y - c ∈ Vᗮ) :
    T.ncard ≤ kissingNumber (d - Module.finrank ℝ V) := by
  have hr : 0 < r := hS.isSpherePacking.pos
  have hdV : 1 ≤ d - Module.finrank ℝ V := by omega
  have hnorm_sub : ∀ y ∈ T, ‖y - c‖ ^ 2 = 4 * r ^ 2 - ‖c‖ ^ 2 := fun y hy ↦ by
    have hy_norm : ‖y‖ = 2 * r := by simpa [dist_zero_left] using hS.dist_eq (hTS hy)
    have horth : ⟪c, y - c⟫ = 0 := (V.mem_orthogonal (y - c)).mp (hT y hy) c hc
    have hadd := norm_add_sq_real c (y - c)
    rw [add_sub_cancel, hy_norm, horth] at hadd
    linarith
  by_cases hpos : 0 < 4 * r ^ 2 - ‖c‖ ^ 2
  · let ρ : ℝ := Real.sqrt (4 * r ^ 2 - ‖c‖ ^ 2)
    have hρ_pos : 0 < ρ := Real.sqrt_pos.mpr hpos
    have hρ_sq : ρ ^ 2 = 4 * r ^ 2 - ‖c‖ ^ 2 := Real.sq_sqrt hpos.le
    have hρ_le : ρ ≤ 2 * r := by nlinarith [sq_nonneg ‖c‖, hρ_pos, hr]
    have hrank : Module.finrank ℝ Vᗮ = d - Module.finrank ℝ V := by
      have hsum := Submodule.finrank_add_finrank_orthogonal V
      rw [finrank_euclideanSpace_fin] at hsum; omega
    let φ : Vᗮ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (d - Module.finrank ℝ V)) :=
      ((stdOrthonormalBasis ℝ Vᗮ).reindex (finCongr hrank)).repr
    let g : T → EuclideanSpace ℝ (Fin (d - Module.finrank ℝ V)) :=
      fun y ↦ φ ⟨y.val - c, hT y.val y.property⟩
    have hg_inj : Function.Injective g := fun y₁ y₂ heq ↦ Subtype.ext <|
      sub_left_injective (congrArg Subtype.val (φ.injective heq))
    have hT' : IsKissingConfiguration (ρ / 2) 0 (Set.range g) := by
      rw [isKissingConfiguration_iff, isSpherePacking_iff]
      refine ⟨⟨half_pos hρ_pos, ?_⟩, ?_⟩
      · rintro _ ⟨y₁, rfl⟩ _ ⟨y₂, rfl⟩ hne
        have hy_ne : y₁.val ≠ y₂.val := fun h ↦ hne (congrArg g (Subtype.ext h))
        have hd_ge := hS.isSpherePacking.dist_le (hTS y₁.property) (hTS y₂.property) hy_ne
        have hd_eq : dist (g y₁) (g y₂) = dist y₁.val y₂.val := by
          rw [φ.dist_map, Subtype.dist_eq, dist_eq_norm, sub_sub_sub_cancel_right, ← dist_eq_norm]
        linarith
      · rintro _ ⟨y, rfl⟩
        rw [dist_zero_left, φ.norm_map]
        change ‖y.val - c‖ = 2 * (ρ / 2)
        have hsq := (hnorm_sub y.val y.property).trans hρ_sq.symm
        nlinarith [norm_nonneg (y.val - c), hρ_pos]
    have hcard_eq : T.ncard = (Set.range g).ncard :=
      Set.ncard_congr (fun y hy ↦ g ⟨y, hy⟩) (fun y hy ↦ ⟨⟨y, hy⟩, rfl⟩)
        (fun _ _ _ _ heq ↦ congrArg Subtype.val (hg_inj heq))
        (by rintro _ ⟨y, rfl⟩; exact ⟨y.val, y.property, rfl⟩)
    rw [hcard_eq]
    exact hT'.ncard_le_kissingNumber
  · push Not at hpos
    have hsub : T.Subsingleton := fun y₁ hy₁ y₂ hy₂ ↦ by
      have h1 : y₁ - c = 0 := norm_eq_zero.mp (by nlinarith [hnorm_sub y₁ hy₁, sq_nonneg ‖y₁ - c‖])
      have h2 : y₂ - c = 0 := norm_eq_zero.mp (by nlinarith [hnorm_sub y₂ hy₂, sq_nonneg ‖y₂ - c‖])
      exact (sub_eq_zero.mp h1).trans (sub_eq_zero.mp h2).symm
    have hle1 : T.ncard ≤ 1 := by
      rcases hsub.eq_empty_or_singleton with rfl | ⟨z, rfl⟩ <;> simp
    exact hle1.trans ((by decide : 1 ≤ 2).trans (two_le_kissingNumber hdV))

/-- Prescribing inner products against `k < d` linearly independent vectors `u₀, ..., u_{k-1}`
restricts a radius-`r` kissing configuration around `0` in `ℝ^d` to at most
`kissingNumber (d - k)` points. -/
theorem IsKissingConfiguration.ncard_filter_inner_eq_le_kissingNumber {d k : ℕ} {r : ℝ}
    {S : Set (EuclideanSpace ℝ (Fin d))} (hS : IsKissingConfiguration r 0 S) (hk : k < d)
    {u : Fin k → EuclideanSpace ℝ (Fin d)} (hu : LinearIndependent ℝ u) (α : Fin k → ℝ) :
    { y ∈ S | ∀ i, ⟪y, u i⟫ = α i }.ncard ≤ kissingNumber (d - k) := by
  let T : Set (EuclideanSpace ℝ (Fin d)) := { y ∈ S | ∀ i, ⟪y, u i⟫ = α i }
  rcases T.eq_empty_or_nonempty with hTe | ⟨y₀, hy₀⟩
  · simp [T, hTe]
  · let V : Submodule ℝ (EuclideanSpace ℝ (Fin d)) := Submodule.span ℝ (Set.range u)
    have hrank : Module.finrank ℝ V = k := by
      rw [finrank_span_eq_card hu, Fintype.card_fin]
    let c : EuclideanSpace ℝ (Fin d) := V.starProjection y₀
    have hc : c ∈ V := Submodule.starProjection_apply_mem V y₀
    have hy₀_orth : y₀ - c ∈ Vᗮ := Submodule.sub_starProjection_mem_orthogonal y₀
    have hT_orth : ∀ y ∈ T, y - c ∈ Vᗮ := fun y hy ↦ by
      have hdiff : y - y₀ ∈ Vᗮ := by
        rw [Submodule.mem_orthogonal]
        refine fun v hv ↦ Submodule.span_induction ?_ (by simp)
          (fun a b _ _ ha hb ↦ by rw [inner_add_left, ha, hb, add_zero])
          (fun s a _ ha ↦ by rw [real_inner_smul_left, ha, mul_zero]) hv
        rintro _ ⟨i, rfl⟩
        rw [real_inner_comm, inner_sub_left, hy.2 i, hy₀.2 i, sub_self]
      simpa [sub_add_sub_cancel] using Vᗮ.add_mem hdiff hy₀_orth
    rw [show kissingNumber (d - k) = kissingNumber (d - Module.finrank ℝ V) by rw [hrank]]
    exact hS.ncard_subset_orthogonal_le_kissingNumber V (hrank ▸ hk) hc (fun _ hy ↦ hy.1) hT_orth

private theorem exists_stabilizer_prefix_bound {d : ℕ} {r : ℝ}
    {x : EuclideanSpace ℝ (Fin d)} {S : Set (EuclideanSpace ℝ (Fin d))}
    (hS : IsKissingConfiguration r x S) (hspan : affineSpan ℝ (insert x S) = ⊤)
    (G : Subgroup (EuclideanSpace ℝ (Fin d) ≃ᵢ EuclideanSpace ℝ (Fin d)))
    (hG : ∀ g ∈ G, g x = x ∧ g '' S = S) :
    ∃ f : G → (Fin d → EuclideanSpace ℝ (Fin d)),
      Function.Injective f ∧ (Set.range f).Finite ∧
      (Set.range f).ncard ≤ ∏ k ∈ Finset.range d, kissingNumber (d - k) := by
  classical
  let E := EuclideanSpace ℝ (Fin d)
  let S₀ : Set E := (fun y ↦ y - x) '' S
  have hS₀ : IsKissingConfiguration r 0 S₀ := by
    rw [isKissingConfiguration_iff, isSpherePacking_iff]
    refine ⟨⟨hS.isSpherePacking.pos, ?_⟩, ?_⟩
    · rintro _ ⟨y₁, hy₁, rfl⟩ _ ⟨y₂, hy₂, rfl⟩ hne
      rw [dist_sub_right]
      exact hS.isSpherePacking.dist_le hy₁ hy₂ fun h ↦ hne (congrArg (· - x) h)
    · rintro _ ⟨y, hy, rfl⟩
      rw [dist_zero_left, ← dist_eq_norm, dist_comm, hS.dist_eq hy]
  have hS₀_fin : S₀.Finite := hS₀.finite_and_ncard_le_three_pow.1
  have hspanS₀ : Submodule.span ℝ S₀ = ⊤ := by
    rw [eq_top_iff]
    intro v _
    have hsub : insert x S ⊆ (AffineSubspace.mk' x (Submodule.span ℝ S₀) : Set E) := by
      rintro y (rfl | hy)
      · rw [AffineSubspace.mem_coe, AffineSubspace.mem_mk', vsub_self]; exact zero_mem _
      · rw [AffineSubspace.mem_coe, AffineSubspace.mem_mk', vsub_eq_sub]
        exact Submodule.subset_span ⟨y, hy, rfl⟩
    have htop := hspan ▸ affineSpan_le.mpr hsub
    have hmem : v + x ∈ AffineSubspace.mk' x (Submodule.span ℝ S₀) := htop trivial
    rwa [AffineSubspace.mem_mk', vsub_eq_sub, add_sub_cancel_right] at hmem
  obtain ⟨B, hBS₀, hspanB, hlinB⟩ := exists_linearIndependent ℝ S₀
  have hBfin : B.Finite := hS₀_fin.subset hBS₀
  let F : Finset E := hBfin.toFinset
  let eFB : F → B := fun z ↦ ⟨z.val, hBfin.coe_toFinset ▸ z.property⟩
  have hlinF : LinearIndependent ℝ (fun z : F ↦ (z : E)) :=
    hlinB.comp eFB fun z₁ z₂ h ↦ Subtype.ext (congrArg (Subtype.val : B → E) h)
  have hrangeF : Set.range (fun z : F ↦ (z : E)) = B := by
    ext z
    exact ⟨by rintro ⟨w, rfl⟩; exact hBfin.coe_toFinset ▸ w.property,
      fun hz ↦ ⟨⟨z, hBfin.mem_toFinset.mpr hz⟩, rfl⟩⟩
  let bas : Module.Basis F ℝ E := Module.Basis.mk hlinF <| by
    rw [hrangeF, hspanB, hspanS₀]
  have hcardF : Fintype.card F = d :=
    (Module.finrank_eq_card_basis bas).symm.trans (finrank_euclideanSpace_fin)
  let σ : Fin d ≃ F := (Fintype.equivFinOfCardEq hcardF).symm
  let b : Fin d → E := fun j ↦ (σ j : E)
  have hb_mem : ∀ j : Fin d, b j ∈ S₀ := fun j ↦ hBS₀ (hBfin.coe_toFinset ▸ (σ j).property)
  have hb_lin : LinearIndependent ℝ b := hlinF.comp σ σ.injective
  have hb_span : Submodule.span ℝ (Set.range b) = ⊤ := by
    have hrange_b : Set.range b = B := by
      ext z
      exact ⟨by rintro ⟨j, rfl⟩; exact hBfin.coe_toFinset ▸ (σ j).property,
        fun hz ↦ ⟨σ.symm ⟨z, hBfin.mem_toFinset.mpr hz⟩, by simp [b]⟩⟩
    rw [hrange_b, hspanB, hspanS₀]
  let τ : E ≃ᵢ E := IsometryEquiv.vaddConst x
  let L : G → (E ≃ₗᵢ[ℝ] E) := fun g ↦
    (((τ.trans g.val).trans τ.symm).toRealAffineIsometryEquiv).linearIsometryEquiv
  have hL_apply : ∀ (g : G) (z : E), L g z = g.val (z + x) - x := fun g z ↦ by
    let g₀ : E ≃ᵢ E := (τ.trans g.val).trans τ.symm
    have hg₀0 : g₀ 0 = 0 := by
      simp [g₀, τ, (hG g.val g.property).1]
    have hm := g₀.toRealAffineIsometryEquiv.map_vsub z (0 : E)
    simp only [vsub_eq_sub, sub_zero, IsometryEquiv.coeFn_toRealAffineIsometryEquiv, hg₀0] at hm
    change g₀.toRealAffineIsometryEquiv.linearIsometryEquiv z = g.val (z + x) - x
    rw [hm]
    simp [g₀, τ, add_comm]
  have hL_mem : ∀ (g : G) {z : E}, z ∈ S₀ → L g z ∈ S₀ := by
    rintro g _ ⟨y, hy, rfl⟩
    rw [hL_apply, sub_add_cancel]
    exact ⟨g.val y, (hG g.val g.property).2 ▸ ⟨y, hy, rfl⟩, rfl⟩
  let pref : ∀ {m : ℕ}, m ≤ d → G → (Fin m → E) :=
    fun hm g i ↦ L g (b (Fin.castLE hm i))
  have hpref_ind : ∀ (m : ℕ) (hm : m ≤ d),
      (Set.range (pref hm)).Finite ∧
        (Set.range (pref hm)).ncard ≤ ∏ k ∈ Finset.range m, kissingNumber (d - k) := by
    intro m
    induction m with
    | zero =>
      intro hm
      have hsub : (Set.range (pref hm)).Subsingleton := fun a _ b _ ↦ Subsingleton.elim a b
      refine ⟨Set.toFinite _, ?_⟩
      rcases hsub.eq_empty_or_singleton with h0 | ⟨z, h0⟩ <;> simp [h0]
    | succ m ih =>
      intro hm1
      have hm : m ≤ d := Nat.le_of_succ_le hm1
      have hmd : m < d := hm1
      obtain ⟨hRm_fin, hRm_card⟩ := ih hm
      let split : (Fin (m + 1) → E) → (Fin m → E) × E :=
        fun w ↦ (fun i ↦ w i.castSucc, w (Fin.last m))
      have hsplit_inj : Function.Injective split := fun w₁ w₂ heq ↦ by
        funext j
        refine Fin.lastCases ?_ ?_ j
        · exact (Prod.ext_iff.mp heq).2
        · intro i; exact congrFun (Prod.ext_iff.mp heq).1 i
      let fib : (Fin m → E) → Set E := fun p ↦
        { y ∈ S₀ | ∀ i : Fin m, ⟪y, p i⟫ = ⟪b ⟨m, hmd⟩, b (Fin.castLE hm i)⟫ }
      have hfib_fin : ∀ p, (fib p).Finite := fun p ↦ hS₀_fin.subset fun _ hy ↦ hy.1
      have hfib_card : ∀ p ∈ Set.range (pref hm), (fib p).ncard ≤ kissingNumber (d - m) := by
        rintro _ ⟨g₀, rfl⟩
        have hp_lin : LinearIndependent ℝ (pref hm g₀) := by
          have hsub_lin : LinearIndependent ℝ (fun i : Fin m ↦ b (Fin.castLE hm i)) :=
            hb_lin.comp (Fin.castLE hm) (Fin.castLE_injective hm)
          exact hsub_lin.map' (L g₀).toLinearMap (LinearMap.ker_eq_bot.mpr (L g₀).injective)
        exact hS₀.ncard_filter_inner_eq_le_kissingNumber hmd hp_lin _
      let P_fin : Finset (Fin m → E) := hRm_fin.toFinset
      let U : Finset ((Fin m → E) × E) :=
        P_fin.biUnion fun p ↦ {p} ×ˢ (hfib_fin p).toFinset
      have himg_sub : split '' Set.range (pref hm1) ⊆ (U : Set ((Fin m → E) × E)) := by
        rintro _ ⟨_, ⟨g, rfl⟩, rfl⟩
        rw [Finset.mem_coe, Finset.mem_biUnion]
        have hcast_eq : (fun i : Fin m ↦ pref hm1 g i.castSucc) = pref hm g := rfl
        refine ⟨pref hm g, hRm_fin.mem_toFinset.mpr ⟨g, rfl⟩, ?_⟩
        rw [Finset.mem_product, Finset.mem_singleton, (hfib_fin _).mem_toFinset]
        exact ⟨hcast_eq, hL_mem g (hb_mem _), fun i ↦ (L g).inner_map_map _ _⟩
      have himg_fin : (split '' Set.range (pref hm1)).Finite := U.finite_toSet.subset himg_sub
      have hR1_fin : (Set.range (pref hm1)).Finite :=
        himg_fin.of_finite_image hsplit_inj.injOn
      refine ⟨hR1_fin, ?_⟩
      have hcard_le : (Set.range (pref hm1)).ncard ≤ U.card := by
        rw [← Set.ncard_image_of_injective _ hsplit_inj, ← Set.ncard_coe_finset]
        exact Set.ncard_le_ncard himg_sub U.finite_toSet
      have hU_le : U.card ≤ P_fin.card * kissingNumber (d - m) := by
        calc U.card
            ≤ ∑ p ∈ P_fin, ({p} ×ˢ (hfib_fin p).toFinset).card := Finset.card_biUnion_le
          _ = ∑ p ∈ P_fin, (fib p).ncard := by
              refine Finset.sum_congr rfl fun p _ ↦ ?_
              rw [Finset.card_product, Finset.card_singleton, one_mul, ← Set.ncard_coe_finset,
                (hfib_fin p).coe_toFinset]
          _ ≤ ∑ _p ∈ P_fin, kissingNumber (d - m) :=
              Finset.sum_le_sum fun p hp ↦ hfib_card p (hRm_fin.mem_toFinset.mp hp)
          _ = P_fin.card * kissingNumber (d - m) := by simp
      have hP_card : P_fin.card = (Set.range (pref hm)).ncard := by
        rw [← Set.ncard_coe_finset, hRm_fin.coe_toFinset]
      rw [Finset.prod_range_succ]
      exact hcard_le.trans (hU_le.trans (hP_card ▸ Nat.mul_le_mul_right _ hRm_card))
  have hpref_inj : Function.Injective (pref le_rfl) := fun g₁ g₂ heq ↦ by
    have hL_eq : (L g₁).toLinearMap = (L g₂).toLinearMap := by
      apply LinearMap.ext_on_range hb_span
      intro j
      exact congrFun heq j
    apply Subtype.ext; apply IsometryEquiv.ext; intro y
    have hz := congrArg (fun f : E →ₗ[ℝ] E ↦ f (y - x)) hL_eq
    change L g₁ (y - x) = L g₂ (y - x) at hz
    rw [hL_apply, hL_apply, sub_add_cancel] at hz
    exact sub_left_injective hz
  obtain ⟨hfin, hcard⟩ := hpref_ind d le_rfl
  exact ⟨pref le_rfl, hpref_inj, hfin, hcard⟩

/-- Any subgroup of Euclidean isometries fixing `x` and preserving a radius-`r` kissing
configuration `S` around `x` with `affineSpan ℝ (insert x S) = ⊤` is finite. -/
theorem finite_stabilizer_kissingConfiguration {d : ℕ} {r : ℝ}
    {x : EuclideanSpace ℝ (Fin d)} {S : Set (EuclideanSpace ℝ (Fin d))}
    (hS : IsKissingConfiguration r x S) (hspan : affineSpan ℝ (insert x S) = ⊤)
    (G : Subgroup (EuclideanSpace ℝ (Fin d) ≃ᵢ EuclideanSpace ℝ (Fin d)))
    (hG : ∀ g ∈ G, g x = x ∧ g '' S = S) : Finite G := by
  obtain ⟨f, hf_inj, hf_fin, _⟩ := exists_stabilizer_prefix_bound hS hspan G hG
  have _ : Finite (Set.range f) := hf_fin.to_subtype
  exact Finite.of_injective (Set.rangeFactorization f)
    (fun _ _ h ↦ hf_inj (congrArg Subtype.val h))

/-- Product kissing-number bound on the stabilizer subgroup of a full-dimensional kissing
configuration: `Nat.card G ≤ ∏ i ∈ Finset.Icc 1 d, kissingNumber i`. -/
theorem natCard_stabilizer_kissingConfiguration_le_prod {d : ℕ} {r : ℝ}
    {x : EuclideanSpace ℝ (Fin d)} {S : Set (EuclideanSpace ℝ (Fin d))}
    (hS : IsKissingConfiguration r x S) (hspan : affineSpan ℝ (insert x S) = ⊤)
    (G : Subgroup (EuclideanSpace ℝ (Fin d) ≃ᵢ EuclideanSpace ℝ (Fin d)))
    (hG : ∀ g ∈ G, g x = x ∧ g '' S = S) :
    Nat.card G ≤ ∏ i ∈ Finset.Icc 1 d, kissingNumber i := by
  obtain ⟨f, hf_inj, _, hf_card⟩ := exists_stabilizer_prefix_bound hS hspan G hG
  rw [← Set.ncard_range_of_injective hf_inj]
  refine hf_card.trans (le_of_eq ?_)
  refine Finset.prod_bij (fun k _ ↦ d - k) ?_ ?_ ?_ (fun _ _ ↦ rfl)
  · intro k hk; rw [Finset.mem_range] at hk; rw [Finset.mem_Icc]; omega
  · intro k₁ hk₁ k₂ hk₂ heq
    rw [Finset.mem_range] at hk₁ hk₂; omega
  · intro i hi; rw [Finset.mem_Icc] at hi
    exact ⟨d - i, Finset.mem_range.mpr (by omega), by omega⟩

/-- Monotonicity product bound: `∏ i ∈ Finset.Icc 1 d, kissingNumber i ≤ kissingNumber d ^ d`. -/
theorem prod_Icc_kissingNumber_le_pow (d : ℕ) :
    ∏ i ∈ Finset.Icc 1 d, kissingNumber i ≤ kissingNumber d ^ d := by
  calc ∏ i ∈ Finset.Icc 1 d, kissingNumber i
      ≤ ∏ _i ∈ Finset.Icc 1 d, kissingNumber d :=
        Finset.prod_le_prod fun i hi ↦ kissingNumber_mono (Finset.mem_Icc.mp hi).2
    _ = kissingNumber d ^ d := by rw [Finset.prod_const, Nat.card_Icc, Nat.add_sub_cancel]

/-- Power kissing-number bound on the stabilizer subgroup of a full-dimensional kissing
configuration: `Nat.card G ≤ kissingNumber d ^ d`. -/
theorem natCard_stabilizer_kissingConfiguration_le_pow {d : ℕ} {r : ℝ}
    {x : EuclideanSpace ℝ (Fin d)} {S : Set (EuclideanSpace ℝ (Fin d))}
    (hS : IsKissingConfiguration r x S) (hspan : affineSpan ℝ (insert x S) = ⊤)
    (G : Subgroup (EuclideanSpace ℝ (Fin d) ≃ᵢ EuclideanSpace ℝ (Fin d)))
    (hG : ∀ g ∈ G, g x = x ∧ g '' S = S) :
    Nat.card G ≤ kissingNumber d ^ d :=
  (natCard_stabilizer_kissingConfiguration_le_prod hS hspan G hG).trans
    (prod_Icc_kissingNumber_le_pow d)

end OrthogonalSectionAndStabilizer

/-! ### Spherical cap-lift reduction for Kabatyanskii–Levenshtein -/

section SphericalCapLift

private theorem exists_unit_vector_cap_ncard_ge {d : ℕ} (hd : 1 ≤ d)
    {C : Finset (EuclideanSpace ℝ (Fin d))} (hC_nonempty : C.Nonempty)
    (hC_unit : ∀ x ∈ C, ‖x‖ = 1) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    ∃ u : EuclideanSpace ℝ (Fin d), ‖u‖ = 1 ∧
      (C.card : ℝ) * Metric.capVolume d t ≤
        ((C.filter fun x ↦ t ≤ ⟪x, u⟫).card : ℝ) := by
  classical
  let B : Set (EuclideanSpace ℝ (Fin d)) := ball 0 1
  let ind : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ :=
    fun x ↦ (Metric.unitBallCap d x t).indicator 1
  have hcap_sub : ∀ x : EuclideanSpace ℝ (Fin d), Metric.unitBallCap d x t ⊆ B :=
    fun _ _ hy ↦ (Metric.mem_unitBallCap.mp hy).1
  have hcap_meas : ∀ x : EuclideanSpace ℝ (Fin d), MeasurableSet (Metric.unitBallCap d x t) :=
    fun x ↦ by
      have heq : Metric.unitBallCap d x t = {y ∈ B | t ≤ ⟪y, x⟫} :=
        Set.ext fun _ ↦ Metric.mem_unitBallCap
      rw [heq]
      have hcont : Continuous fun y : EuclideanSpace ℝ (Fin d) ↦ ⟪y, x⟫ :=
        Continuous.inner (𝕜 := ℝ) continuous_id continuous_const
      exact measurableSet_ball.inter (hcont.measurable measurableSet_Ici)
  have hind_int : ∀ x ∈ C, IntegrableOn (ind x) B volume := fun x _ ↦
    ((integrable_indicator_iff (hcap_meas x)).mpr
      (integrableOn_const (ne_top_of_le_ne_top measure_ball_lt_top.ne
        (measure_mono (hcap_sub x))))).integrableOn
  have hind_val : ∀ x ∈ C, ∫ y in B, ind x y = Metric.unitBallVolume d * Metric.capVolume d t :=
    fun x hx ↦ by
      rw [MeasureTheory.setIntegral_indicator (hcap_meas x),
        Set.inter_eq_self_of_subset_right (hcap_sub x)]
      simp only [Pi.one_apply, MeasureTheory.setIntegral_const, smul_eq_mul, mul_one,
        Metric.volume_real_unitBallCap_eq hd (hC_unit x hx) ⟨by linarith [ht.1], ht.2.le⟩]
  have hsum_int : ∀ S : Finset (EuclideanSpace ℝ (Fin d)), S ⊆ C →
      IntegrableOn (fun y ↦ ∑ x ∈ S, ind x y) B volume ∧
        ∫ y in B, (∑ x ∈ S, ind x y) = ∑ x ∈ S, ∫ y in B, ind x y := by
    intro S
    induction S using Finset.induction_on with
    | empty => intro _; simp
    | insert a s ha ih =>
      intro hSC
      have haC : a ∈ C := hSC (Finset.mem_insert_self a s)
      have hsC : s ⊆ C := fun z hz ↦ hSC (Finset.mem_insert_of_mem hz)
      obtain ⟨hs_int, hs_eq⟩ := ih hsC
      simp_rw [Finset.sum_insert ha]
      exact ⟨(hind_int a haC).add hs_int,
        (MeasureTheory.integral_add (hind_int a haC) hs_int).trans (by rw [hs_eq])⟩
  let f : EuclideanSpace ℝ (Fin d) → ℝ := fun y ↦ ∑ x ∈ C, ind x y
  have hf_eq : ∀ y, f y = ((C.filter fun x ↦ y ∈ Metric.unitBallCap d x t).card : ℝ) := fun y ↦ by
    simp only [f, ind, Set.indicator_apply, Pi.one_apply, Finset.sum_boole]
  obtain ⟨hf_int, hf_sum_eq⟩ := hsum_int C Finset.Subset.rfl
  have hf_int_val : ∫ y in B, f y =
      ((C.card : ℝ) * Metric.capVolume d t) * Metric.unitBallVolume d := by
    rw [show (∫ y in B, f y) = ∑ x ∈ C, ∫ y in B, ind x y from hf_sum_eq,
      Finset.sum_congr rfl hind_val, Finset.sum_const, nsmul_eq_mul]
    ring
  have hM_pos : 0 < (C.card : ℝ) * Metric.capVolume d t :=
    mul_pos (Nat.cast_pos.mpr hC_nonempty.card_pos)
      (Metric.capVolume_pos hd ⟨by linarith [ht.1], ht.2⟩)
  let k : ℕ := ⌈(C.card : ℝ) * Metric.capVolume d t⌉₊
  have hk_pos : 1 ≤ k := Nat.ceil_pos.mpr hM_pos
  have hexists_y : ∃ y ∈ B, k ≤ (C.filter fun x ↦ y ∈ Metric.unitBallCap d x t).card := by
    by_contra hno
    push Not at hno
    have hle_on : ∀ y ∈ B, f y ≤ ((k - 1 : ℕ) : ℝ) := fun y hy ↦ by
      rw [hf_eq y]
      exact_mod_cast Nat.le_sub_one_of_lt (hno y hy)
    have hint_le : ∫ y in B, f y ≤ ∫ _y in B, ((k - 1 : ℕ) : ℝ) :=
      MeasureTheory.setIntegral_mono_on hf_int
        (integrableOn_const measure_ball_lt_top.ne)
        measurableSet_ball hle_on
    rw [MeasureTheory.setIntegral_const, smul_eq_mul,
      Metric.volume_real_unitBall_euclideanSpace d, hf_int_val, mul_comm (Metric.unitBallVolume d)]
      at hint_le
    have hkm1 : ((k - 1 : ℕ) : ℝ) < (C.card : ℝ) * Metric.capVolume d t := by
      rw [Nat.cast_sub hk_pos, Nat.cast_one]
      linarith [Nat.ceil_lt_add_one hM_pos.le]
    nlinarith [Metric.unitBallVolume_pos d]
  obtain ⟨y, hyB, hyk⟩ := hexists_y
  have hfilt_ne : (C.filter fun x ↦ y ∈ Metric.unitBallCap d x t).Nonempty :=
    Finset.card_pos.mp (lt_of_lt_of_le (by omega) hyk)
  obtain ⟨x₀, hx₀⟩ := hfilt_ne
  have hy_cap : y ∈ Metric.unitBallCap d x₀ t := (Finset.mem_filter.mp hx₀).2
  have hy_ne : y ≠ 0 := fun hy0 ↦ by
    have ht_le := (Metric.mem_unitBallCap.mp hy_cap).2
    rw [hy0, inner_zero_left] at ht_le
    linarith [ht.1]
  have hy_pos : 0 < ‖y‖ := norm_pos_iff.mpr hy_ne
  have hy_lt : ‖y‖ < 1 := by simpa [B, mem_ball, dist_zero_right] using hyB
  let u : EuclideanSpace ℝ (Fin d) := ‖y‖⁻¹ • y
  have hu_norm : ‖u‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hy_pos.le), inv_mul_cancel₀ hy_pos.ne']
  have hfilt_sub : (C.filter fun x ↦ y ∈ Metric.unitBallCap d x t) ⊆
      C.filter fun x ↦ t ≤ ⟪x, u⟫ := fun x hx ↦ by
    rw [Finset.mem_filter] at hx ⊢
    refine ⟨hx.1, ?_⟩
    have hyx : t ≤ ⟪y, x⟫ := (Metric.mem_unitBallCap.mp hx.2).2
    rw [real_inner_smul_right, real_inner_comm y x]
    have hty : t * ‖y‖ ≤ ⟪y, x⟫ := by nlinarith [ht.1, hy_lt]
    exact (le_inv_mul_iff₀ hy_pos).mpr (by linarith)
  refine ⟨u, hu_norm, (Nat.le_ceil _).trans ?_⟩
  exact_mod_cast hyk.trans (Finset.card_le_card hfilt_sub)

/-- Spherical cap-lift inequality: for `d ≥ 1` and `t ∈ (0, 1)`, lifting a maximal unit spherical
code of inner product `1 / 2` from a cap of threshold `t` in `S^{d-1}` to `S^d` gives
`τ_d * C_d(t) ≤ A(d + 1, (1 / 2 - t ^ 2) / (1 - t ^ 2))`. -/
theorem kissingNumber_mul_capVolume_le_sphericalCodeMaxCard {d : ℕ} (hd : 1 ≤ d) {t : ℝ}
    (ht : t ∈ Ioo (0 : ℝ) 1) :
    (kissingNumber d : ℝ) * Metric.capVolume d t ≤
      (sphericalCodeMaxCard (d + 1) ((1 / 2 - t ^ 2) / (1 - t ^ 2)) : ℝ) := by
  classical
  obtain ⟨C₀, hC₀_fin, hC₀_card, hC₀⟩ :=
    exists_isSphericalCode_ncard_eq_sphericalCodeMaxCard d (by norm_num : (1 / 2 : ℝ) < 1)
  rw [← kissingNumber_eq_sphericalCodeMaxCard_half d] at hC₀_card
  let C : Finset (EuclideanSpace ℝ (Fin d)) := hC₀_fin.toFinset
  have hC_coe : (C : Set (EuclideanSpace ℝ (Fin d))) = C₀ := hC₀_fin.coe_toFinset
  have hC_card : C.card = kissingNumber d := by rw [← Set.ncard_coe_finset, hC_coe, hC₀_card]
  have hC_ne : C.Nonempty := Finset.card_pos.mp (hC_card ▸ kissingNumber_pos hd)
  obtain ⟨u, hu_norm, hcard_ge⟩ := exists_unit_vector_cap_ncard_ge hd hC_ne
    (fun x hx ↦ hC₀.1 x (hC_coe ▸ hx)) ht
  let s : ℝ := Real.sqrt (1 - t ^ 2)
  have h1t : 0 < 1 - t ^ 2 := by nlinarith [ht.1, ht.2]
  have hs_pos : 0 < s := Real.sqrt_pos.mpr h1t
  have hs_sq : s ^ 2 = 1 - t ^ 2 := Real.sq_sqrt h1t.le
  let w : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) := fun x ↦ s⁻¹ • (x - t • u)
  let h : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ Real.sqrt (1 - ‖w x‖ ^ 2)
  let Φ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin (d + 1)) :=
    fun x ↦ WithLp.toLp 2 (Fin.snoc (WithLp.ofLp (w x)) (h x))
  let F_cap : Finset (EuclideanSpace ℝ (Fin d)) := C.filter fun x ↦ t ≤ ⟪x, u⟫
  have hw_le : ∀ x ∈ F_cap, ‖w x‖ ^ 2 ≤ 1 := fun x hx ↦ by
    have hxC : x ∈ C₀ := hC_coe ▸ (Finset.mem_filter.mp hx).1
    have hxu : t ≤ ⟪x, u⟫ := (Finset.mem_filter.mp hx).2
    have hsub_sq : ‖x - t • u‖ ^ 2 ≤ s ^ 2 := by
      rw [norm_sub_sq_real, hC₀.1 x hxC, norm_smul, hu_norm, mul_one, real_inner_smul_right,
        Real.norm_eq_abs, sq_abs, hs_sq]
      nlinarith [ht.1]
    rw [norm_smul, mul_pow, Real.norm_of_nonneg (inv_nonneg.mpr hs_pos.le), inv_pow]
    exact (inv_mul_le_iff₀ (pow_pos hs_pos 2)).mpr (by linarith)
  have hΦ_unit : ∀ x ∈ F_cap, ‖Φ x‖ = 1 := fun x hx ↦ by
    have hsq : ‖Φ x‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_castSucc]
      simp only [Φ, Fin.snoc_castSucc, Fin.snoc_last]
      rw [← EuclideanSpace.norm_sq_eq (w x), Real.norm_eq_abs, sq_abs,
        Real.sq_sqrt (by linarith [hw_le x hx])]
      ring
    nlinarith [norm_nonneg (Φ x)]
  have hΦ_dist_sq : ∀ x ∈ F_cap, ∀ y ∈ F_cap, x ≠ y → (1 - t ^ 2)⁻¹ ≤ ‖Φ x - Φ y‖ ^ 2 :=
    fun x hx y hy hne ↦ by
      have hxC : x ∈ C₀ := hC_coe ▸ (Finset.mem_filter.mp hx).1
      have hyC : y ∈ C₀ := hC_coe ▸ (Finset.mem_filter.mp hy).1
      have hxy_sq : 1 ≤ ‖x - y‖ ^ 2 := by
        have hsq := norm_sub_sq_real x y
        rw [hC₀.1 x hxC, hC₀.1 y hyC] at hsq
        nlinarith [show ⟪x, y⟫ ≤ 1 / 2 from hC₀.2 hxC hyC hne]
      have hw_diff : w x - w y = s⁻¹ • (x - y) := by
        simp only [w, ← smul_sub, sub_sub_sub_cancel_right]
      have hw_sq : (1 - t ^ 2)⁻¹ ≤ ‖w x - w y‖ ^ 2 := by
        rw [hw_diff, norm_smul, mul_pow, Real.norm_of_nonneg (inv_nonneg.mpr hs_pos.le),
          inv_pow, hs_sq]
        exact le_mul_of_one_le_right (inv_nonneg.mpr h1t.le) hxy_sq
      have hΦ_decomp : ‖Φ x - Φ y‖ ^ 2 = ‖w x - w y‖ ^ 2 + (h x - h y) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_castSucc]
        simp only [Φ, PiLp.sub_apply, Fin.snoc_castSucc, Fin.snoc_last]
        have hsum_eq : ∑ i : Fin d, ‖(w x).ofLp i - (w y).ofLp i‖ ^ 2 = ‖w x - w y‖ ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq]; rfl
        rw [hsum_eq, Real.norm_eq_abs, sq_abs]
      nlinarith [sq_nonneg (h x - h y)]
  have hΦ_inj : Set.InjOn Φ (F_cap : Set (EuclideanSpace ℝ (Fin d))) := fun x hx y hy heq ↦ by
    by_contra hne
    have hge := hΦ_dist_sq x hx y hy hne
    rw [heq, sub_self, norm_zero, zero_pow two_ne_zero] at hge
    linarith [inv_pos.mpr h1t]
  let c' : ℝ := (1 / 2 - t ^ 2) / (1 - t ^ 2)
  have hc'_lt : c' < 1 := by
    have hdiff : 1 - c' = 1 / (2 * (1 - t ^ 2)) := by
      dsimp only [c']; field_simp [h1t.ne']; ring
    linarith [div_pos one_pos (mul_pos two_pos h1t)]
  have hcode : IsSphericalCode (d + 1) c' (Φ '' (F_cap : Set (EuclideanSpace ℝ (Fin d)))) := by
    rw [isSphericalCode_iff]
    refine ⟨?_, ?_⟩
    · rintro _ ⟨x, hx, rfl⟩; exact hΦ_unit x hx
    · rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ hne
      have hxy_ne : x ≠ y := fun h ↦ hne (congrArg Φ h)
      have hge := hΦ_dist_sq x hx y hy hxy_ne
      have hsq := norm_sub_sq_real (Φ x) (Φ y)
      rw [hΦ_unit x hx, hΦ_unit y hy] at hsq
      have hid : 1 - (1 - t ^ 2)⁻¹ / 2 = c' := by
        dsimp only [c']; field_simp [h1t.ne']; ring
      linarith
  have hncard_le := hcode.ncard_le_sphericalCodeMaxCard hc'_lt
  rw [(Set.ncard_image_iff F_cap.finite_toSet).mpr hΦ_inj, Set.ncard_coe_finset] at hncard_le
  rw [← hC_card]
  exact hcard_ge.trans (by exact_mod_cast hncard_le)

/-- Inverse cap-volume form of the spherical cap-lift reduction: for `d ≥ 1` and `t ∈ (0, 1)`,
`A(d, 1 / 2) ≤ A(d + 1, (1 / 2 - t ^ 2) / (1 - t ^ 2)) * (C_d(t))⁻¹`. -/
theorem sphericalCodeMaxCard_half_le_mul_inv_capVolume {d : ℕ} (hd : 1 ≤ d) {t : ℝ}
    (ht : t ∈ Ioo (0 : ℝ) 1) :
    (sphericalCodeMaxCard d (1 / 2) : ℝ) ≤
      (sphericalCodeMaxCard (d + 1) ((1 / 2 - t ^ 2) / (1 - t ^ 2)) : ℝ) *
        (Metric.capVolume d t)⁻¹ := by
  have hpos : 0 < Metric.capVolume d t := Metric.capVolume_pos hd ⟨by linarith [ht.1], ht.2⟩
  rw [← kissingNumber_eq_sphericalCodeMaxCard_half d, ← div_eq_mul_inv, le_div_iff₀ hpos]
  exact kissingNumber_mul_capVolume_le_sphericalCodeMaxCard hd ht

end SphericalCapLift

end EuclideanGeometry
