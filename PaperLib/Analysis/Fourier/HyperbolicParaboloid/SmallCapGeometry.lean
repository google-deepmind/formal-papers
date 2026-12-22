/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Fourier.HyperbolicParaboloid.Basic
public import PaperLib.Analysis.HarmonicAnalysis.MultilinearRestriction.CubeProjection

/-!
# Small-Cap Cube Geometry, Overlap Counts, and Slab Containment

Geometric infrastructure for isotropic `R⁻¹`-cube small caps on the truncated hyperbolic
paraboloid: the exponent vector `hpSmallCapExp`, lifted cube centers `hpSmallCapCenter`, containment
of every small cap `hpGridPiece v (hpSmallCapExp m) R c` inside a closed cube of radius
`hpSmallCapRadiusConst m * R⁻¹`, bounded overlap `hpOverlapCount m S` for dilated cubes, and
containment of dilated small-cap cubes in a fixed parabolic slab.

## Main declarations

* `MeasureTheory.hpSmallCapExp`, `MeasureTheory.hpSmallCapExp_def`,
  `MeasureTheory.hpSmallCapExp_apply`: isotropic small-cap exponent vector `(1, …, 1)`.
* `MeasureTheory.hpSmallCapHorizCenter`, `MeasureTheory.hpSmallCapCenter`,
  `MeasureTheory.hpSmallCapRadiusConst`: lifted small-cap cube centers and radius constant
  `2 + 3√m + 4m`.
* `MeasureTheory.hpGridPiece_subset_closedCube`: every nonempty small cap lies inside
  `closedCube (hpSmallCapCenter v R c) (hpSmallCapRadiusConst m * R⁻¹)`.
* `MeasureTheory.hpOverlapCount`, `MeasureTheory.card_closedCube_active_le`,
  `MeasureTheory.sum_norm_smoothCubeSymbol_sq_le_overlap`,
  `MeasureTheory.norm_sum_rpow_le_overlap`: bounded overlap counts and pointwise `ℓ²`/`ℓ^q`
  overlap estimates for cube families indexed by distinct integer grid vectors.
* `MeasureTheory.hpSlabBoxDim`, `MeasureTheory.hpSlabWidthConst`,
  `MeasureTheory.closedCube_subset_slab`: parabolic slab containment of dilated small-cap cubes.

## References

* Changkeun Oh, *On decoupling and restriction estimates*, arXiv:2503.14276 (2025) (source
  licensed under CC BY 4.0).
-/

public section

noncomputable section

open scoped ENNReal

namespace MeasureTheory

open PaperLib.MeasureTheory

/-! ### Isotropic small-cap exponent and cube containment -/

section SmallCapCubes

/-- The isotropic small-cap exponent vector `(1, …, 1) : Fin m → ℝ`, partitioning the
`R⁻¹`-neighborhood of the truncated hyperbolic paraboloid into cubes of horizontal sidelength
`R⁻¹`. -/
def hpSmallCapExp (m : ℕ) : Fin m → ℝ := fun _ ↦ 1

theorem hpSmallCapExp_def (m : ℕ) : hpSmallCapExp m = fun _ ↦ 1 := by
  unfold hpSmallCapExp; rfl

@[simp, grind =]
theorem hpSmallCapExp_apply (m : ℕ) (i : Fin m) : hpSmallCapExp m i = 1 := by
  unfold hpSmallCapExp; rfl

/-- Horizontal center `((c_i + 1 / 2) * R⁻¹)_{i}` of the small-cap cube indexed by `c`. -/
def hpSmallCapHorizCenter {m : ℕ} (R : ℝ) (c : Fin m → ℤ) : EuclideanSpace ℝ (Fin m) :=
  WithLp.toLp 2 fun i : Fin m ↦ ((c i : ℝ) + 1 / 2) * R⁻¹

theorem hpSmallCapHorizCenter_def {m : ℕ} (R : ℝ) (c : Fin m → ℤ) :
    hpSmallCapHorizCenter R c = WithLp.toLp 2 fun i : Fin m ↦ ((c i : ℝ) + 1 / 2) * R⁻¹ := by
  unfold hpSmallCapHorizCenter; rfl

@[simp, grind =]
theorem hpSmallCapHorizCenter_apply {m : ℕ} (R : ℝ) (c : Fin m → ℤ) (i : Fin m) :
    hpSmallCapHorizCenter R c i = ((c i : ℝ) + 1 / 2) * R⁻¹ := by
  rw [hpSmallCapHorizCenter_def]

/-- Parabolic lift `hpLift v (hpSmallCapHorizCenter R c)` of the small-cap cube center. -/
def hpSmallCapCenter {m : ℕ} (v : Fin m → ℝ) (R : ℝ) (c : Fin m → ℤ) :
    EuclideanSpace ℝ (Fin (m + 1)) :=
  hpLift v (hpSmallCapHorizCenter R c)

theorem hpSmallCapCenter_def {m : ℕ} (v : Fin m → ℝ) (R : ℝ) (c : Fin m → ℤ) :
    hpSmallCapCenter v R c = hpLift v (hpSmallCapHorizCenter R c) := by
  unfold hpSmallCapCenter; rfl

@[simp, grind =]
theorem hpSmallCapCenter_castSucc {m : ℕ} (v : Fin m → ℝ) (R : ℝ) (c : Fin m → ℤ) (i : Fin m) :
    hpSmallCapCenter v R c i.castSucc = ((c i : ℝ) + 1 / 2) * R⁻¹ := by
  simp [hpSmallCapCenter_def]

@[simp, grind =]
theorem hpSmallCapCenter_last {m : ℕ} (v : Fin m → ℝ) (R : ℝ) (c : Fin m → ℤ) :
    hpSmallCapCenter v R c (Fin.last m) = hpQuadForm v (hpSmallCapHorizCenter R c) := by
  simp [hpSmallCapCenter_def]

/-- Dimension-dependent half-width constant `2 + 3√m + 4m` for cubes containing small caps. -/
def hpSmallCapRadiusConst (m : ℕ) : ℝ := 2 + 3 * Real.sqrt m + 4 * (m : ℝ)

theorem hpSmallCapRadiusConst_def (m : ℕ) :
    hpSmallCapRadiusConst m = 2 + 3 * Real.sqrt m + 4 * (m : ℝ) := by
  unfold hpSmallCapRadiusConst; rfl

/-- The small-cap cube radius constant is strictly positive. -/
theorem hpSmallCapRadiusConst_pos (m : ℕ) : 0 < hpSmallCapRadiusConst m := by
  rw [hpSmallCapRadiusConst_def]; positivity

/-- The small-cap cube radius constant is at least `1`. -/
theorem one_le_hpSmallCapRadiusConst (m : ℕ) : 1 ≤ hpSmallCapRadiusConst m := by
  rw [hpSmallCapRadiusConst_def]; have : 0 ≤ 3 * Real.sqrt m := by positivity
  linarith [show (0 : ℝ) ≤ 4 * (m : ℝ) by positivity]

private theorem abs_hpSmallCapHorizCenter_le_three {m : ℕ} {v : Fin m → ℝ} {R : ℝ} (hR : 1 ≤ R)
    {c : Fin m → ℤ} (hne : (hpGridPiece v (hpSmallCapExp m) R c).Nonempty) (i : Fin m) :
    |hpSmallCapHorizCenter R c i| ≤ 3 := by
  obtain ⟨ξ, hbox, hnbhd⟩ := hne
  have hhor := mem_hpHorizProj_Icc_of_mem_hpNbhd hnbhd i
  have hci := hbox i; simp only [hpSmallCapExp_apply, Real.rpow_neg_one, Set.mem_Icc] at hci
  rw [hpSmallCapHorizCenter_apply, abs_le]
  have hd1 : -(1 / 2) * R⁻¹ ≤ ((c i : ℝ) + 1 / 2) * R⁻¹ - hpHorizProj ξ i := by linarith [hci.2]
  have hd2 : ((c i : ℝ) + 1 / 2) * R⁻¹ - hpHorizProj ξ i ≤ (1 / 2) * R⁻¹ := by linarith [hci.1]
  have hR0 : 0 ≤ R⁻¹ := inv_nonneg.mpr (zero_lt_one.trans_le hR).le
  constructor <;> nlinarith [hhor.1, hhor.2, inv_le_one_of_one_le₀ hR]

/-- Every nonempty small-cap grid piece `hpGridPiece v (hpSmallCapExp m) R c` is contained in the
closed cube centered at `hpSmallCapCenter v R c` of radius `hpSmallCapRadiusConst m * R⁻¹`. -/
theorem hpGridPiece_subset_closedCube {m : ℕ} {v : Fin m → ℝ} (hv : IsSignVec v)
    {R : ℝ} (hR : 1 ≤ R) {c : Fin m → ℤ}
    (hne : (hpGridPiece v (hpSmallCapExp m) R c).Nonempty) :
    hpGridPiece v (hpSmallCapExp m) R c ⊆
      closedCube (hpSmallCapCenter v R c) (hpSmallCapRadiusConst m * R⁻¹) := by
  intro ξ ⟨hbox, hnbhd⟩
  have hRinv_pos : 0 < R⁻¹ := inv_pos.mpr (zero_lt_one.trans_le hR)
  have hRinv_le1 : R⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hR
  rw [mem_closedCube_iff]; refine fun idx ↦ Fin.lastCases ?_ (fun i ↦ ?_) idx
  · rw [hpSmallCapCenter_last, ← hpLastCoord_def]
    have hquad : |hpQuadForm v (hpHorizProj ξ) - hpQuadForm v (hpSmallCapHorizCenter R c)| ≤
        3 * (m : ℝ) * R⁻¹ := by
      refine (abs_hpQuadForm_sub_le hv _ _).trans <|
        (Finset.sum_le_sum (g := fun _ : Fin m ↦ 3 * R⁻¹) fun i _ ↦ ?_).trans_eq
          (by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring)
      have hci := hbox i; simp only [hpSmallCapExp_apply, Real.rpow_neg_one, Set.mem_Icc] at hci
      have hd : |hpHorizProj ξ i - hpSmallCapHorizCenter R c i| ≤ (1 / 2) * R⁻¹ := by
        rw [hpSmallCapHorizCenter_apply, abs_le]
        exact ⟨by linarith [hci.2], by linarith [hci.1]⟩
      have hs : |hpHorizProj ξ i + hpSmallCapHorizCenter R c i| ≤ 6 := abs_le.mpr <| by
        have h1 := Set.mem_Icc.mp (mem_hpHorizProj_Icc_of_mem_hpNbhd hnbhd i)
        have h2 := abs_le.mp (abs_hpSmallCapHorizCenter_le_three hR hne i)
        exact ⟨by linarith [h1.1, h2.1, hRinv_le1], by linarith [h1.2, h2.2, hRinv_le1]⟩
      exact (mul_le_mul hd hs (abs_nonneg _) (by positivity)).trans_eq (by ring)
    refine (abs_sub_le _ (hpQuadForm v (hpHorizProj ξ)) _).trans
      ((add_le_add (abs_sub_hpQuadForm_le_of_mem_hpNbhd hv hRinv_le1 hnbhd) hquad).trans ?_)
    rw [hpSmallCapRadiusConst_def]; nlinarith [hRinv_pos.le, Nat.cast_nonneg (α := ℝ) m]
  · have hci := hbox i
    simp only [hpSmallCapExp_apply, Real.rpow_neg_one, Set.mem_Icc, hpHorizProj_apply] at hci
    rw [hpSmallCapCenter_castSucc]
    have hci' : |ξ i.castSucc - ((c i : ℝ) + 1 / 2) * R⁻¹| ≤ (1 / 2) * R⁻¹ :=
      abs_le.mpr ⟨by linarith [hci.1], by linarith [hci.2]⟩
    exact hci'.trans (by nlinarith [one_le_hpSmallCapRadiusConst m, hRinv_pos.le])

end SmallCapCubes

/-! ### Bounded overlap counts and parabolic slab containment -/

section OverlapAndSlab

/-- Combinatorial overlap multiplicity `(2 * (⌈S⌉₊ + 1) + 1) ^ m` for cubes of horizontal
radius `S * R⁻¹` centered at distinct integer grid points `(c_i + 1/2) R⁻¹`. -/
def hpOverlapCount (m : ℕ) (S : ℝ) : ℕ := (2 * (⌈S⌉₊ + 1) + 1) ^ m

theorem hpOverlapCount_def (m : ℕ) (S : ℝ) :
    hpOverlapCount m S = (2 * (⌈S⌉₊ + 1) + 1) ^ m := by
  unfold hpOverlapCount; rfl

/-- The combinatorial overlap multiplicity `hpOverlapCount m S` is strictly positive. -/
theorem hpOverlapCount_pos (m : ℕ) (S : ℝ) : 0 < hpOverlapCount m S := by
  rw [hpOverlapCount_def]; positivity

/-- Any collection of cubes of horizontal radius `S * R⁻¹` centered at points whose first `m`
coordinates correspond injectively to integer grid vectors `cOf j` has pointwise overlap at most
`hpOverlapCount m S`. -/
theorem card_closedCube_active_le {m k : ℕ} {cOf : Fin k → Fin m → ℤ}
    (hc_inj : Function.Injective cOf) {a : Fin k → EuclideanSpace ℝ (Fin (m + 1))}
    {R S : ℝ} (hR : 0 < R)
    (ha : ∀ (j : Fin k) (i : Fin m), a j i.castSucc = ((cOf j i : ℝ) + 1 / 2) * R⁻¹)
    (ζ : EuclideanSpace ℝ (Fin (m + 1))) (active : Finset (Fin k))
    (hact : ∀ j ∈ active, ζ ∈ closedCube (a j) (S * R⁻¹)) :
    active.card ≤ hpOverlapCount m S := by
  classical
  let W : ℤ := (⌈S⌉₊ : ℤ) + 1
  let box : Finset (Fin m → ℤ) := Fintype.piFinset fun i : Fin m ↦
    Finset.Icc (⌊R * ζ i.castSucc⌋ - W) (⌊R * ζ i.castSucc⌋ + W)
  have hmaps : ∀ j ∈ active, cOf j ∈ box := fun j hj ↦
    Fintype.mem_piFinset.mpr fun i ↦ Finset.mem_Icc.mpr <| by
      have hi := mem_closedCube_iff.mp (hact j hj) i.castSucc; rw [ha j i] at hi
      have hmul : |R * (ζ i.castSucc - ((cOf j i : ℝ) + 1 / 2) * R⁻¹)| ≤ R * (S * R⁻¹) := by
        rw [abs_mul, abs_of_pos hR]; exact mul_le_mul_of_nonneg_left hi hR.le
      rw [show R * (ζ i.castSucc - ((cOf j i : ℝ) + 1 / 2) * R⁻¹) =
          R * ζ i.castSucc - ((cOf j i : ℝ) + 1 / 2) by field_simp [hR.ne'],
        show R * (S * R⁻¹) = S by field_simp [hR.ne'], abs_le] at hmul
      have := Nat.le_ceil S; have := Int.floor_le (R * ζ i.castSucc)
      have := Int.lt_floor_add_one (R * ζ i.castSucc)
      exact ⟨Int.le_of_sub_one_lt <| by exact_mod_cast (by dsimp [W]; push_cast; linarith [hmul.2] :
          ((⌊R * ζ i.castSucc⌋ - W - 1 : ℤ) : ℝ) < (cOf j i : ℝ)),
        Int.le_of_lt <| by exact_mod_cast (by dsimp [W]; push_cast; linarith [hmul.1] :
          (cOf j i : ℝ) < ((⌊R * ζ i.castSucc⌋ + W : ℤ) : ℝ))⟩
  refine (Finset.card_le_card_of_injOn cOf hmaps hc_inj.injOn).trans_eq ?_
  rw [Fintype.card_piFinset]
  have hterm : ∀ i : Fin m, (Finset.Icc (⌊R * ζ i.castSucc⌋ - W)
      (⌊R * ζ i.castSucc⌋ + W)).card = 2 * (⌈S⌉₊ + 1) + 1 := fun i ↦ by
    rw [Int.card_Icc, show ⌊R * ζ i.castSucc⌋ + W + 1 - (⌊R * ζ i.castSucc⌋ - W) =
      ((2 * (⌈S⌉₊ + 1) + 1 : ℕ) : ℤ) by dsimp [W]; ring, Int.toNat_natCast]
  simp [hterm, hpOverlapCount_def]

/-- Pointwise square-sum bound `∑ j, ‖smoothCubeSymbol (a j) hr ζ‖² ≤ hpOverlapCount m (3/2 * S)`
for grid-indexed cube bump symbols (`hr : 0 < S * R⁻¹`). -/
theorem sum_norm_smoothCubeSymbol_sq_le_overlap {m k : ℕ}
    {cOf : Fin k → Fin m → ℤ} (hc_inj : Function.Injective cOf)
    {a : Fin k → EuclideanSpace ℝ (Fin (m + 1))} {R S : ℝ} (hR : 0 < R)
    (ha : ∀ (j : Fin k) (i : Fin m), a j i.castSucc = ((cOf j i : ℝ) + 1 / 2) * R⁻¹)
    (hr : 0 < S * R⁻¹) (ζ : EuclideanSpace ℝ (Fin (m + 1))) :
    ∑ j : Fin k, ‖smoothCubeSymbol (a j) hr ζ‖ ^ 2 ≤ (hpOverlapCount m ((3 / 2) * S) : ℝ) := by
  classical
  let active := Finset.univ.filter fun j : Fin k ↦ ζ ∈ closedCube (a j) (((3 / 2) * S) * R⁻¹)
  have hzero_off : ∀ j : Fin k, j ∉ active → smoothCubeSymbol (a j) hr ζ = 0 := fun j hj ↦ by
    simp only [active, Finset.mem_filter, Finset.mem_univ, true_and, mem_closedCube_iff,
      not_forall, not_le] at hj
    obtain ⟨idx, hidx⟩ := hj; rw [smoothCubeSymbol_apply]
    refine cubeBumpSchwartz_eq_zero_of_exists_ge ⟨idx, ?_⟩
    simp only [PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul, abs_mul, abs_inv, abs_of_pos hr]
    rw [le_inv_mul_iff₀ hr]; linarith
  rw [show ∑ j : Fin k, ‖smoothCubeSymbol (a j) hr ζ‖ ^ 2 =
      ∑ j ∈ active, ‖smoothCubeSymbol (a j) hr ζ‖ ^ 2 from
    (Finset.sum_subset (Finset.subset_univ _) fun j _ hj ↦ by simp [hzero_off j hj]).symm]
  calc ∑ j ∈ active, ‖smoothCubeSymbol (a j) hr ζ‖ ^ 2
      ≤ ∑ _j ∈ active, (1 : ℝ) := Finset.sum_le_sum fun j _ ↦ by
        nlinarith [norm_smoothCubeSymbol_le_one (a j) hr ζ,
          norm_nonneg (smoothCubeSymbol (a j) hr ζ)]
    _ = (active.card : ℝ) := by simp
    _ ≤ (hpOverlapCount m ((3 / 2) * S) : ℝ) := by
        exact_mod_cast card_closedCube_active_le hc_inj hR ha ζ active
          (fun _ hj ↦ (Finset.mem_filter.mp hj).2)

/-- Pointwise `ℓ^q` overlap bound `‖∑ j, w j‖ₑ^q ≤ hpOverlapCount m S ^ (q - 1) * ∑ j, ‖w j‖ₑ^q`
(`1 < q`) when `w j` vanishes whenever `ζ ∉ closedCube (a j) (S * R⁻¹)`. -/
theorem norm_sum_rpow_le_overlap {m k : ℕ} {cOf : Fin k → Fin m → ℤ}
    (hc_inj : Function.Injective cOf) {a : Fin k → EuclideanSpace ℝ (Fin (m + 1))}
    {R S q : ℝ} (hR : 0 < R) (hq : 1 < q)
    (ha : ∀ (j : Fin k) (i : Fin m), a j i.castSucc = ((cOf j i : ℝ) + 1 / 2) * R⁻¹)
    (ζ : EuclideanSpace ℝ (Fin (m + 1))) (w : Fin k → ℂ)
    (hw : ∀ j : Fin k, ζ ∉ closedCube (a j) (S * R⁻¹) → w j = 0) :
    ‖∑ j : Fin k, w j‖ₑ ^ q ≤
      (hpOverlapCount m S : ℝ≥0∞) ^ (q - 1) * ∑ j : Fin k, ‖w j‖ₑ ^ q := by
  classical
  have hq0 : 0 < q := zero_lt_one.trans hq
  let active := Finset.univ.filter fun j : Fin k ↦ ζ ∈ closedCube (a j) (S * R⁻¹)
  rw [show ∑ j : Fin k, w j = ∑ j ∈ active, w j from
    (Finset.sum_subset (Finset.subset_univ _) fun j _ hj ↦ hw j <| by simpa [active] using hj).symm]
  have hq' : Real.HolderConjugate q (q / (q - 1)) := by
    rw [Real.holderConjugate_iff]
    exact ⟨hq, by field_simp [(by linarith : q - 1 ≠ 0), hq0.ne']; ring⟩
  have hcard : active.card ≤ hpOverlapCount m S :=
    card_closedCube_active_le hc_inj hR ha ζ active (fun _ hj ↦ (Finset.mem_filter.mp hj).2)
  have hreal : ‖∑ j ∈ active, w j‖ ^ q ≤
      (hpOverlapCount m S : ℝ) ^ (q - 1) * ∑ j : Fin k, ‖w j‖ ^ q := by
    have h1 : ∑ j ∈ active, ‖w j‖ ≤
        (∑ j ∈ active, ‖w j‖ ^ q) ^ (1 / q) * (active.card : ℝ) ^ ((q - 1) / q) := by
      simpa [abs_norm, one_div_div] using
        Real.inner_le_Lp_mul_Lq active (fun j ↦ ‖w j‖) (fun _ ↦ (1 : ℝ)) hq'
    have hpow := Real.rpow_le_rpow (norm_nonneg _) ((norm_sum_le active w).trans h1) hq0.le
    rw [Real.mul_rpow (by positivity) (by positivity),
      ← Real.rpow_mul (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _),
      ← Real.rpow_mul (Nat.cast_nonneg _), one_div_mul_cancel hq0.ne', Real.rpow_one,
      div_mul_cancel₀ _ hq0.ne'] at hpow
    calc ‖∑ j ∈ active, w j‖ ^ q
        ≤ (active.card : ℝ) ^ (q - 1) * ∑ j ∈ active, ‖w j‖ ^ q := by
          linarith [mul_comm (∑ j ∈ active, ‖w j‖ ^ q) ((active.card : ℝ) ^ (q - 1))]
      _ ≤ (hpOverlapCount m S : ℝ) ^ (q - 1) * ∑ j : Fin k, ‖w j‖ ^ q :=
          mul_le_mul (Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast hcard) (by linarith))
            (Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _)
            (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _) (by positivity)
  have henn := ENNReal.ofReal_le_ofReal hreal
  have hofR : ∀ z : ℂ, ENNReal.ofReal (‖z‖ ^ q) = ‖z‖ₑ ^ q := fun z ↦ by
    rw [← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hq0.le, ofReal_norm]
  rw [hofR, ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_rpow_of_nonneg (Nat.cast_nonneg _) (by linarith), ENNReal.ofReal_natCast,
    ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _)] at henn
  exact henn.trans_eq (congrArg _ (Finset.sum_congr rfl fun _ _ ↦ hofR _))

/-- Integer horizontal box radius `⌈3 + S⌉₊ + 1` enclosing `S * R⁻¹`-dilated small-cap cubes. -/
def hpSlabBoxDim (S : ℝ) : ℕ := ⌈3 + S⌉₊ + 1

theorem hpSlabBoxDim_def (S : ℝ) : hpSlabBoxDim S = ⌈3 + S⌉₊ + 1 := by
  unfold hpSlabBoxDim; rfl

/-- The slab box dimension `hpSlabBoxDim S` is strictly positive. -/
theorem hpSlabBoxDim_pos (S : ℝ) : 0 < hpSlabBoxDim S := by
  rw [hpSlabBoxDim_def]; exact Nat.succ_pos _

/-- Vertical slab-width constant `S + m (6 + S) S + 1` for `S * R⁻¹`-dilated small-cap cubes. -/
def hpSlabWidthConst (m : ℕ) (S : ℝ) : ℝ := S + (m : ℝ) * (6 + S) * S + 1

theorem hpSlabWidthConst_def (m : ℕ) (S : ℝ) :
    hpSlabWidthConst m S = S + (m : ℝ) * (6 + S) * S + 1 := by
  unfold hpSlabWidthConst; rfl

/-- The parabolic slab width constant `hpSlabWidthConst m S` is strictly positive for `0 ≤ S`. -/
theorem hpSlabWidthConst_pos (m : ℕ) {S : ℝ} (hS : 0 ≤ S) :
    0 < hpSlabWidthConst m S := by
  rw [hpSlabWidthConst_def]; positivity

/-- Every `S * R⁻¹`-dilated cube around a nonempty small-cap center lies in the parabolic slab of
horizontal box radius `hpSlabBoxDim S` and vertical thickness `hpSlabWidthConst m S * R⁻¹`. -/
theorem closedCube_subset_slab {m : ℕ} {v : Fin m → ℝ} (hv : IsSignVec v)
    {R S : ℝ} (hR : 1 ≤ R) (hS : 0 ≤ S) {c : Fin m → ℤ}
    (hne : (hpGridPiece v (hpSmallCapExp m) R c).Nonempty)
    {ζ : EuclideanSpace ℝ (Fin (m + 1))}
    (hζ : ζ ∈ closedCube (hpSmallCapCenter v R c) (S * R⁻¹)) :
    (∀ i : Fin m,
        hpHorizProj ζ i ∈ Set.Icc (-(hpSlabBoxDim S : ℝ)) (hpSlabBoxDim S : ℝ)) ∧
      |hpLastCoord ζ - hpQuadForm v (hpHorizProj ζ)| ≤ hpSlabWidthConst m S * R⁻¹ := by
  have hRinv_pos : 0 < R⁻¹ := inv_pos.mpr (zero_lt_one.trans_le hR)
  have hSR_le : S * R⁻¹ ≤ S := by nlinarith [inv_le_one_of_one_le₀ hR]
  have hhor_bound : ∀ i : Fin m, |hpHorizProj ζ i| ≤ 3 + S := fun i ↦ by
    have hi := mem_closedCube_iff.mp hζ i.castSucc
    rw [hpSmallCapCenter_castSucc, ← hpSmallCapHorizCenter_apply R c i, ← hpHorizProj_apply] at hi
    have htri := abs_add_le (hpHorizProj ζ i - hpSmallCapHorizCenter R c i)
      (hpSmallCapHorizCenter R c i)
    rw [sub_add_cancel] at htri
    exact htri.trans ((add_le_add hi (abs_hpSmallCapHorizCenter_le_three hR hne i)).trans
      (by linarith))
  refine ⟨fun i ↦ abs_le.mp ((hhor_bound i).trans ?_), ?_⟩
  · rw [hpSlabBoxDim_def]; have := Nat.le_ceil (3 + S); push_cast; linarith
  · have hlast := mem_closedCube_iff.mp hζ (Fin.last m)
    rw [hpSmallCapCenter_last, ← hpLastCoord_def] at hlast
    have hquad : |hpQuadForm v (hpSmallCapHorizCenter R c) - hpQuadForm v (hpHorizProj ζ)| ≤
        (m : ℝ) * (6 + S) * S * R⁻¹ := by
      refine (abs_hpQuadForm_sub_le hv _ _).trans <|
        (Finset.sum_le_sum (g := fun _ : Fin m ↦ (6 + S) * S * R⁻¹) fun i _ ↦ ?_).trans_eq
          (by simp [mul_assoc])
      have hi := mem_closedCube_iff.mp hζ i.castSucc
      rw [hpSmallCapCenter_castSucc, ← hpSmallCapHorizCenter_apply R c i, ← hpHorizProj_apply,
        abs_sub_comm] at hi
      have hs : |hpSmallCapHorizCenter R c i + hpHorizProj ζ i| ≤ 6 + S :=
        (abs_add_le _ _).trans
          (add_le_add (abs_hpSmallCapHorizCenter_le_three hR hne i) (hhor_bound i)
            |>.trans_eq (by ring))
      exact (mul_le_mul hi hs (abs_nonneg _) (by positivity)).trans (le_of_eq (by ring))
    refine (abs_sub_le _ (hpQuadForm v (hpSmallCapHorizCenter R c)) _).trans
      ((add_le_add hlast hquad).trans ?_)
    rw [hpSlabWidthConst_def]; nlinarith [hRinv_pos.le]

end OverlapAndSlab

end MeasureTheory

end
