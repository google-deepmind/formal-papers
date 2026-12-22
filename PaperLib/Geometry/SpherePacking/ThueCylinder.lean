module

public import PaperLib.Geometry.SpherePacking.TruncatedVoronoi

/-!
# Ollerenshaw's Cylinder Critical Determinant

Determination of the critical determinant `√3 / 2` of the open unit circular cylinder
`C₃ = {(u₀, u₁, u₂) ∈ ℝ³ | u₀² + u₁² < 1 ∧ |u₂| < 1}`, together with the rescaled
elliptical-cylinder theorem, the extremal `A₂ ⊕ ℤ` witness realizing `|det| = √3 / 2`, and a
diagonal non-admissible counterexample.

## Main declarations

- **Cylinder admissibility**: `EuclideanGeometry.openUnitCylinder3D`,
  `EuclideanGeometry.openUnitCylinder3D_def`, `EuclideanGeometry.mem_openUnitCylinder3D_iff`,
  `EuclideanGeometry.AvoidsOpenUnitCylinder3D`, `EuclideanGeometry.avoidsOpenUnitCylinder3D_def`,
  `EuclideanGeometry.avoidsOpenUnitCylinder3D_iff`.
- **Nonsingularity and critical determinant**:
  `EuclideanGeometry.det_ne_zero_of_avoidsOpenUnitCylinder3D`,
  `EuclideanGeometry.sqrt_three_div_two_le_abs_det_of_avoidsOpenUnitCylinder3D`,
  `EuclideanGeometry.exists_nonzero_mem_ellipticalCylinder_of_det_lt`.
- **Extremal witness and counterexample**: `EuclideanGeometry.cylLatticeMatrix`,
  `EuclideanGeometry.cylLatticeMatrix_def`, `EuclideanGeometry.abs_det_cylLatticeMatrix`,
  `EuclideanGeometry.avoidsOpenUnitCylinder3D_cylLatticeMatrix`,
  `EuclideanGeometry.not_avoidsOpenUnitCylinder3D_halfDiag`.

## References

* Alon Agin, *Constructing Displacement Vectors*, arXiv:2308.03049 (2023) (source licensed under
  CC BY 4.0).
-/

@[expose] public section

namespace EuclideanGeometry

open Filter MeasureTheory Metric Set
open scoped ENNReal Matrix Pointwise Real Topology

/-! ### Open unit circular cylinder and admissibility -/

section CylinderDeterminant

/-- The open unit circular cylinder `C₃ = {(u₀, u₁, u₂) ∈ ℝ³ | u₀² + u₁² < 1 ∧ |u₂| < 1}`. -/
def openUnitCylinder3D : Set (Fin 3 → ℝ) :=
  {u | u 0 ^ 2 + u 1 ^ 2 < 1 ∧ |u 2| < 1}

/-- Definitional unfolding of `openUnitCylinder3D`. -/
theorem openUnitCylinder3D_def :
    openUnitCylinder3D = {u : Fin 3 → ℝ | u 0 ^ 2 + u 1 ^ 2 < 1 ∧ |u 2| < 1} := rfl

/-- Membership characterization for `openUnitCylinder3D`. -/
@[simp, grind =]
theorem mem_openUnitCylinder3D_iff {u : Fin 3 → ℝ} :
    u ∈ openUnitCylinder3D ↔ u 0 ^ 2 + u 1 ^ 2 < 1 ∧ |u 2| < 1 := Iff.rfl

/-- A `3 × 3` real matrix `B` is `openUnitCylinder3D`-admissible if `B *ᵥ z ∉ openUnitCylinder3D`
for every nonzero integer vector `z : Fin 3 → ℤ`. -/
def AvoidsOpenUnitCylinder3D (B : Matrix (Fin 3) (Fin 3) ℝ) : Prop :=
  ∀ z : Fin 3 → ℤ, z ≠ 0 → B *ᵥ (fun i ↦ (z i : ℝ)) ∉ openUnitCylinder3D

/-- Definitional unfolding of `AvoidsOpenUnitCylinder3D`. -/
theorem avoidsOpenUnitCylinder3D_def (B : Matrix (Fin 3) (Fin 3) ℝ) :
    AvoidsOpenUnitCylinder3D B ↔
      ∀ z : Fin 3 → ℤ, z ≠ 0 → B *ᵥ (fun i ↦ (z i : ℝ)) ∉ openUnitCylinder3D := Iff.rfl

/-- Characterization of `AvoidsOpenUnitCylinder3D` in terms of coordinates. -/
@[grind =]
theorem avoidsOpenUnitCylinder3D_iff {B : Matrix (Fin 3) (Fin 3) ℝ} :
    AvoidsOpenUnitCylinder3D B ↔
      ∀ z : Fin 3 → ℤ, z ≠ 0 →
        1 ≤ (B *ᵥ (fun i ↦ (z i : ℝ))) 0 ^ 2 + (B *ᵥ (fun i ↦ (z i : ℝ))) 1 ^ 2 ∨
          1 ≤ |(B *ᵥ (fun i ↦ (z i : ℝ))) 2| := by
  simp only [AvoidsOpenUnitCylinder3D, mem_openUnitCylinder3D_iff, not_and_or, not_lt]

private lemma card_fin2_lt_fin3 {C : ℝ} (hC1 : 1 ≤ C) :
    let N : ℕ := Nat.ceil (400 * C ^ 2) + 10
    let BoxSize : ℕ := Nat.ceil (8 * C * N) + 1
    Fintype.card (Fin 2 → Fin BoxSize) < Fintype.card (Fin 3 → Fin (N + 1)) := by
  dsimp only
  simp only [Fintype.card_fun, Fintype.card_fin]
  set N : ℕ := Nat.ceil (400 * C ^ 2) + 10
  set BoxSize : ℕ := Nat.ceil (8 * C * N) + 1
  have hN10 : 10 ≤ N := Nat.le_add_left 10 _
  have hN_ge1 : (1 : ℝ) ≤ N := by exact_mod_cast le_trans (by norm_num : 1 ≤ 10) hN10
  have hBox_le : (BoxSize : ℝ) ≤ 8 * C * N + 2 := by
    dsimp only [BoxSize]
    push_cast
    linarith [Nat.ceil_lt_add_one (by positivity : 0 ≤ 8 * C * N)]
  have h1 : 8 * C * N + 2 ≤ 10 * C * N := by
    have hCN : 1 ≤ C * N := by nlinarith
    linarith
  have hsq_le : (BoxSize : ℝ) ^ 2 ≤ (10 * C * N) ^ 2 := by
    have hBox_pos : (0 : ℝ) ≤ BoxSize := Nat.cast_nonneg _
    nlinarith
  have hN_gt : 400 * C ^ 2 < (N : ℝ) := by
    have hceil := Nat.le_ceil (400 * C ^ 2)
    dsimp only [N]
    push_cast
    linarith
  have hCN : (100 * C ^ 2) * (N : ℝ) ^ 2 < ((N : ℝ) + 1) ^ 3 := by
    have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg _
    nlinarith
  have hlt_real : (BoxSize : ℝ) ^ 2 < ((N : ℝ) + 1) ^ 3 := by
    calc (BoxSize : ℝ) ^ 2 ≤ (10 * C * N) ^ 2 := hsq_le
      _ = (100 * C ^ 2) * (N : ℝ) ^ 2 := by ring
      _ < ((N : ℝ) + 1) ^ 3 := hCN
  exact_mod_cast hlt_real

private lemma pigeonhole_interval_diff {u₁ u₂ rad : ℝ} {B : ℕ} (hB : 0 < B) (hrad : 0 < rad)
    (hu₁ : |u₁| ≤ rad - 1) (hu₂ : |u₂| ≤ rad - 1)
    (hfl : min (Int.toNat ⌊(u₁ + rad) / (2 * rad) * B⌋) (B - 1) =
      min (Int.toNat ⌊(u₂ + rad) / (2 * rad) * B⌋) (B - 1)) :
    |u₁ - u₂| ≤ 2 * rad / B := by
  have hbox_range : ∀ u : ℝ, |u| ≤ rad - 1 →
      0 ≤ (u + rad) / (2 * rad) * B ∧ (u + rad) / (2 * rad) * B < B := by
    intro u hu
    have h1 : 0 < u + rad := by linarith [(abs_le.mp hu).1]
    have h2 : u + rad < 2 * rad := by linarith [(abs_le.mp hu).2]
    refine ⟨by positivity, ?_⟩
    calc (u + rad) / (2 * rad) * B
        < (2 * rad) / (2 * rad) * B := by gcongr
      _ = B := by field_simp [(by linarith : 0 < 2 * rad).ne']
  have hb₁ := hbox_range u₁ hu₁
  have hb₂ := hbox_range u₂ hu₂
  have hn₁_nonneg : (0 : ℤ) ≤ ⌊(u₁ + rad) / (2 * rad) * B⌋ := Int.floor_nonneg.mpr hb₁.1
  have hn₂_nonneg : (0 : ℤ) ≤ ⌊(u₂ + rad) / (2 * rad) * B⌋ := Int.floor_nonneg.mpr hb₂.1
  have hfl₁_lt : ⌊(u₁ + rad) / (2 * rad) * B⌋.toNat < B := by
    have h1 : ⌊(u₁ + rad) / (2 * rad) * B⌋ < (B : ℤ) := Int.floor_lt.mpr hb₁.2
    exact (Int.ofNat_lt).mp (by rw [Int.toNat_of_nonneg hn₁_nonneg]; exact h1)
  have hfl₂_lt : ⌊(u₂ + rad) / (2 * rad) * B⌋.toNat < B := by
    have h2 : ⌊(u₂ + rad) / (2 * rad) * B⌋ < (B : ℤ) := Int.floor_lt.mpr hb₂.2
    exact (Int.ofNat_lt).mp (by rw [Int.toNat_of_nonneg hn₂_nonneg]; exact h2)
  rw [Nat.min_eq_left (Nat.le_sub_one_of_lt hfl₁_lt),
    Nat.min_eq_left (Nat.le_sub_one_of_lt hfl₂_lt)] at hfl
  have hfl_eq : ⌊(u₁ + rad) / (2 * rad) * B⌋ = ⌊(u₂ + rad) / (2 * rad) * B⌋ := by
    calc ⌊(u₁ + rad) / (2 * rad) * B⌋
        = ((⌊(u₁ + rad) / (2 * rad) * B⌋.toNat : ℕ) : ℤ) := (Int.toNat_of_nonneg hn₁_nonneg).symm
      _ = ((⌊(u₂ + rad) / (2 * rad) * B⌋.toNat : ℕ) : ℤ) := by rw [hfl]
      _ = ⌊(u₂ + rad) / (2 * rad) * B⌋ := Int.toNat_of_nonneg hn₂_nonneg
  let m := ⌊(u₁ + rad) / (2 * rad) * B⌋
  have h1a : (m : ℝ) ≤ (u₁ + rad) / (2 * rad) * B := Int.floor_le _
  have h1b : (u₁ + rad) / (2 * rad) * B < (m : ℝ) + 1 := Int.lt_floor_add_one _
  have h2a : (m : ℝ) ≤ (u₂ + rad) / (2 * rad) * B := by
    dsimp only [m]; rw [hfl_eq]; exact Int.floor_le _
  have h2b : (u₂ + rad) / (2 * rad) * B < (m : ℝ) + 1 := by
    dsimp only [m]; rw [hfl_eq]; exact Int.lt_floor_add_one _
  have hdiff_s : |(u₁ + rad) / (2 * rad) * B - (u₂ + rad) / (2 * rad) * B| < 1 :=
    abs_lt.mpr ⟨by linarith, by linarith⟩
  have hlin : |(u₁ + rad) / (2 * rad) * B - (u₂ + rad) / (2 * rad) * B| =
      |u₁ - u₂| * (B : ℝ) / (2 * rad) := by
    have hdiff_eq : (u₁ + rad) / (2 * rad) * B - (u₂ + rad) / (2 * rad) * B =
        (u₁ - u₂) * (B : ℝ) / (2 * rad) := by ring
    have hBpos : |(B : ℝ)| = B := abs_of_pos (Nat.cast_pos.mpr hB)
    have hRpos : |2 * rad| = 2 * rad := abs_of_pos (by linarith : 0 < 2 * rad)
    rw [hdiff_eq, abs_div, abs_mul, hBpos, hRpos]
  rw [hlin, div_lt_iff₀ (by linarith)] at hdiff_s
  rw [le_div_iff₀ (Nat.cast_pos.mpr hB)]
  linarith

/-- Every `openUnitCylinder3D`-admissible `3 × 3` real matrix is nonsingular (`B.det ≠ 0`). -/
theorem det_ne_zero_of_avoidsOpenUnitCylinder3D {B : Matrix (Fin 3) (Fin 3) ℝ}
    (hB : AvoidsOpenUnitCylinder3D B) : B.det ≠ 0 := by
  intro hdet
  obtain ⟨v₀, hv₀_ne, hv₀_zero⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  obtain ⟨k, hk⟩ : ∃ k : Fin 3, v₀ k ≠ 0 := Function.ne_iff.mp hv₀_ne
  let v : Fin 3 → ℝ := fun i ↦ v₀ i / v₀ k
  have hvk : v k = 1 := div_self hk
  have hv_zero : B *ᵥ v = 0 := by
    have hv_smul : v = (v₀ k)⁻¹ • v₀ := funext fun i ↦ by
      simp only [v, Pi.smul_apply, smul_eq_mul, div_eq_inv_mul]
    rw [hv_smul, Matrix.mulVec_smul, hv₀_zero, smul_zero]
  let idx := (Finset.univ : Finset (Fin 3)).erase k
  have hcard_idx : idx.card = 2 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ k), Finset.card_fin]
  let eIdx : idx ≃ Fin 2 := Fintype.equivFinOfCardEq (by simp [hcard_idx])
  let C : ℝ := 1 + ∑ i : Fin 3, ∑ j : Fin 3, |B i j| * (1 + |v j|)
  have hC1 : 1 ≤ C := by
    have : 0 ≤ ∑ i : Fin 3, ∑ j : Fin 3, |B i j| * (1 + |v j|) :=
      Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ by positivity
    linarith
  let N : ℕ := Nat.ceil (400 * C ^ 2) + 10
  let BoxSize : ℕ := Nat.ceil (8 * C * N) + 1
  have hBox_pos : 0 < BoxSize := Nat.succ_pos _
  have hcard_lt : Fintype.card (Fin 2 → Fin BoxSize) < Fintype.card (Fin 3 → Fin (N + 1)) :=
    card_fin2_lt_fin3 hC1
  have hM_le : ∀ z : Fin 3 → Fin (N + 1), ∀ j : Fin 3,
      |(z j : ℝ) - (z k : ℝ) * v j| ≤ (N : ℝ) * (1 + |v j|) := fun z j ↦ by
    have hz1 : (z j : ℝ) ≤ N := by exact_mod_cast Nat.le_of_lt_succ (z j).isLt
    have hz2 : (z k : ℝ) ≤ N := by exact_mod_cast Nat.le_of_lt_succ (z k).isLt
    calc |(z j : ℝ) - (z k : ℝ) * v j|
        ≤ |(z j : ℝ)| + |(z k : ℝ) * v j| := abs_sub _ _
      _ = (z j : ℝ) + (z k : ℝ) * |v j| := by
        rw [abs_of_nonneg (Nat.cast_nonneg _), abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
      _ ≤ (N : ℝ) + (N : ℝ) * |v j| := by nlinarith [abs_nonneg (v j)]
      _ = (N : ℝ) * (1 + |v j|) := by ring
  let rad : Fin 3 → ℝ := fun j ↦ (N : ℝ) * (1 + |v j|) + 1
  have hrad_pos : ∀ j, 0 < rad j := fun j ↦ by dsimp only [rad]; positivity
  let cellMap : (Fin 3 → Fin (N + 1)) → (Fin 2 → Fin BoxSize) := fun z t ↦
    let j := (eIdx.symm t).val
    let u := (z j : ℝ) - (z k : ℝ) * v j
    let b := Int.toNat ⌊(u + rad j) / (2 * rad j) * BoxSize⌋
    ⟨min b (BoxSize - 1),
      Nat.lt_of_le_of_lt (Nat.min_le_right _ _) (Nat.sub_lt hBox_pos Nat.one_pos)⟩
  obtain ⟨z₁, z₂, hz_ne, hcell_eq⟩ := Fintype.exists_ne_map_eq_of_card_lt cellMap hcard_lt
  let z : Fin 3 → ℤ := fun j ↦ (z₁ j : ℤ) - (z₂ j : ℤ)
  have hz_nz : z ≠ 0 := fun h ↦ hz_ne (funext fun j ↦ by
    have hzj : (z₁ j : ℤ) = (z₂ j : ℤ) := sub_eq_zero.mp (congrFun h j)
    exact Fin.ext (by exact_mod_cast hzj))
  let c : Fin 3 → ℝ := fun j ↦ (z j : ℝ) - (z k : ℝ) * v j
  have hBw_eq : ∀ i : Fin 3, (B *ᵥ (fun j ↦ (z j : ℝ))) i = ∑ j ∈ idx, B i j * c j := fun i ↦ by
    have hzero_i : ∑ j : Fin 3, B i j * ((z k : ℝ) * v j) = 0 := by
      have h0 := congrFun hv_zero i
      simp only [Matrix.mulVec, dotProduct, Pi.zero_apply] at h0
      calc ∑ j : Fin 3, B i j * ((z k : ℝ) * v j)
          = (z k : ℝ) * ∑ j : Fin 3, B i j * v j := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ by ring
        _ = 0 := by rw [h0, mul_zero]
    have hsub : ∑ j : Fin 3, B i j * (z j : ℝ) = ∑ j : Fin 3, B i j * c j := by
      calc ∑ j : Fin 3, B i j * (z j : ℝ)
          = ∑ j : Fin 3, B i j * (z j : ℝ) - ∑ j : Fin 3, B i j * ((z k : ℝ) * v j) := by
            rw [hzero_i, sub_zero]
        _ = ∑ j : Fin 3, B i j * c j := by
          rw [← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun j _ ↦ by dsimp only [c]; ring
    have hc_k : c k = 0 := by simp [c, hvk]
    rw [Matrix.mulVec, dotProduct, hsub, ← Finset.insert_erase (Finset.mem_univ k),
      Finset.sum_insert (Finset.notMem_erase k _), hc_k, mul_zero, zero_add]
  have hc_bound : ∀ j ∈ idx, |c j| ≤ 2 * rad j / BoxSize := fun j hj ↦ by
    let t := eIdx ⟨j, hj⟩
    have hce := congrArg Fin.val (congrFun hcell_eq t)
    dsimp only [cellMap] at hce
    simp only [t, Equiv.symm_apply_apply] at hce
    have hcj : c j = ((z₁ j : ℝ) - (z₁ k : ℝ) * v j) - ((z₂ j : ℝ) - (z₂ k : ℝ) * v j) := by
      dsimp only [c, z]; push_cast; ring
    rw [hcj]
    exact pigeonhole_interval_diff hBox_pos (hrad_pos j)
      (by linarith [hM_le z₁ j]) (by linarith [hM_le z₂ j]) hce
  have hBw_small : ∀ i : Fin 3, |(B *ᵥ (fun j ↦ (z j : ℝ))) i| < 1 / 2 := fun i ↦ by
    rw [hBw_eq i]
    have hN10 : 10 ≤ N := Nat.le_add_left 10 _
    have hN_ge1 : (1 : ℝ) ≤ N := by exact_mod_cast le_trans (by norm_num : 1 ≤ 10) hN10
    have hN_pos : (0 : ℝ) < N := by linarith
    have hBox_ge : 8 * C * N ≤ (BoxSize : ℝ) := by
      dsimp only [BoxSize]; push_cast; linarith [Nat.le_ceil (8 * C * N)]
    have hrad_le : ∀ j : Fin 3, rad j ≤ 2 * (N : ℝ) * (1 + |v j|) := fun j ↦ by
      have hv1 : 1 ≤ 1 + |v j| := le_add_of_nonneg_right (abs_nonneg _)
      dsimp only [rad]; nlinarith
    have hsum_eq : ∑ r : Fin 3, ∑ j : Fin 3, |B r j| * (1 + |v j|) = C - 1 := by
      dsimp only [C]; ring
    calc |∑ j ∈ idx, B i j * c j|
        ≤ ∑ j ∈ idx, |B i j| * |c j| :=
          (Finset.abs_sum_le_sum_abs _ _).trans_eq (Finset.sum_congr rfl fun j _ ↦ abs_mul _ _)
      _ ≤ ∑ j ∈ idx, |B i j| * (2 * rad j / BoxSize) :=
        Finset.sum_le_sum fun j hj ↦ mul_le_mul_of_nonneg_left (hc_bound j hj) (abs_nonneg _)
      _ ≤ ∑ j ∈ idx, |B i j| * (4 * (N : ℝ) * (1 + |v j|) / BoxSize) :=
        Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left
          (div_le_div_of_nonneg_right (by linarith [hrad_le j]) (Nat.cast_nonneg _)) (abs_nonneg _)
      _ ≤ ∑ j : Fin 3, |B i j| * (4 * (N : ℝ) * (1 + |v j|) / BoxSize) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _) fun _ _ _ ↦ by positivity
      _ ≤ ∑ r : Fin 3, ∑ j : Fin 3, |B r j| * (4 * (N : ℝ) * (1 + |v j|) / BoxSize) :=
        Finset.single_le_sum
          (f := fun r ↦ ∑ j : Fin 3, |B r j| * (4 * (N : ℝ) * (1 + |v j|) / BoxSize))
          (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity) (Finset.mem_univ i)
      _ = (4 * (N : ℝ) / BoxSize) * ∑ r : Fin 3, ∑ j : Fin 3, |B r j| * (1 + |v j|) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun r _ ↦ ?_
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
      _ = (4 * (N : ℝ) / BoxSize) * (C - 1) := by rw [hsum_eq]
      _ ≤ (4 * (N : ℝ) / (8 * C * N)) * (C - 1) := by
        have hsum_nn : 0 ≤ C - 1 := by
          rw [← hsum_eq]
          exact Finset.sum_nonneg fun r _ ↦ Finset.sum_nonneg fun j _ ↦ by positivity
        exact mul_le_mul_of_nonneg_right
          (div_le_div_of_nonneg_left (by positivity : 0 ≤ 4 * (N : ℝ))
            (by positivity : 0 < 8 * C * (N : ℝ)) hBox_ge)
          hsum_nn
      _ = (C - 1) / (2 * C) := by
        field_simp [(by linarith : C ≠ 0), hN_pos.ne']; ring
      _ < 1 / 2 := by rw [div_lt_div_iff₀ (by positivity) (by norm_num)]; linarith
  have hmem : B *ᵥ (fun j ↦ (z j : ℝ)) ∈ openUnitCylinder3D := by
    rw [mem_openUnitCylinder3D_iff]
    have h0 := abs_lt.mp (hBw_small 0)
    have h1 := abs_lt.mp (hBw_small 1)
    exact ⟨by nlinarith, (hBw_small 2).trans (by norm_num)⟩
  exact hB z hz_nz hmem

private noncomputable def euclidEquivOfDetNeZero {B : Matrix (Fin 3) (Fin 3) ℝ}
    (hdet : B.det ≠ 0) : EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 3) :=
  { toFun := fun v ↦ WithLp.toLp 2 (B *ᵥ v.ofLp)
    invFun := fun v ↦ WithLp.toLp 2 (B⁻¹ *ᵥ v.ofLp)
    map_add' := fun _ _ ↦ by ext i; simp [Matrix.mulVec_add]
    map_smul' := fun _ _ ↦ by ext i; simp [Matrix.mulVec_smul]
    left_inv := fun v ↦ by
      ext i
      simp only [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul B (Ne.isUnit hdet),
        Matrix.one_mulVec]
    right_inv := fun v ↦ by
      ext i
      simp only [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv B (Ne.isUnit hdet),
        Matrix.one_mulVec] }

private lemma measureReal_fundamentalDomain_euclidEquiv {B : Matrix (Fin 3) (Fin 3) ℝ}
    (hdet : B.det ≠ 0) :
    let b₀ := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
    MeasureTheory.volume.real (ZSpan.fundamentalDomain (b₀.map (euclidEquivOfDetNeZero hdet))) =
      |B.det| := by
  let b₀ : Module.Basis (Fin 3) ℝ (EuclideanSpace ℝ (Fin 3)) :=
    (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
  let vB : Module.Basis (Fin 3) ℝ (EuclideanSpace ℝ (Fin 3)) :=
    b₀.map (euclidEquivOfDetNeZero hdet)
  have hb₀_vol : MeasureTheory.volume.real (ZSpan.fundamentalDomain b₀) = 1 := by
    have hpre : MeasurableEquiv.toLp 2 (Fin 3 → ℝ) ⁻¹' ZSpan.fundamentalDomain b₀ =
        ZSpan.fundamentalDomain (Pi.basisFun ℝ (Fin 3)) := by
      ext c
      simp only [Set.mem_preimage, MeasurableEquiv.coe_toLp, ZSpan.mem_fundamentalDomain, b₀,
        OrthonormalBasis.coe_toBasis_repr_apply]
      rfl
    have hdom : volume (ZSpan.fundamentalDomain b₀) = 1 := by
      rw [← (PiLp.volume_preserving_toLp (Fin 3)).measure_preimage
        (ZSpan.fundamentalDomain_measurableSet b₀).nullMeasurableSet]
      change volume (MeasurableEquiv.toLp 2 (Fin 3 → ℝ) ⁻¹' ZSpan.fundamentalDomain b₀) = 1
      rw [hpre, ZSpan.fundamentalDomain_pi_basisFun, MeasureTheory.volume_pi,
        MeasureTheory.Measure.pi_pi, Real.volume_Ico, sub_zero, ENNReal.ofReal_one,
        Finset.prod_const_one]
    rw [MeasureTheory.measureReal_def, hdom, ENNReal.toReal_one]
  have hvB_mat : b₀.toMatrix vB = B := by
    ext i j
    rw [Module.Basis.toMatrix_apply, Module.Basis.map_apply]
    simp only [b₀, OrthonormalBasis.coe_toBasis_repr_apply,
      EuclideanSpace.basisFun_repr, OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply]
    change (B *ᵥ Pi.single j (1 : ℝ)) i = B i j
    simp [Matrix.mulVec, dotProduct, Pi.single_apply]
  change MeasureTheory.volume.real (ZSpan.fundamentalDomain vB) = |B.det|
  rw [ZSpan.measureReal_fundamentalDomain vB volume b₀, b₀.det_apply, hvB_mat, hb₀_vol, mul_one]

private lemma ollerenshaw_slab_card_le {B : Matrix (Fin 3) (Fin 3) ℝ}
    (hB : AvoidsOpenUnitCylinder3D B) (hdet : B.det ≠ 0) {R : ℝ} (hR0 : 0 ≤ R)
    {b : EuclideanSpace ℝ (Fin 3)} {S : Finset (EuclideanSpace ℝ (Fin 3))}
    (hS : ∀ w ∈ S, |w 0| ≤ R ∧ |w 1| ≤ R ∧
      ∃ g ∈ Submodule.span ℤ
        (Set.range ((EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.map (euclidEquivOfDetNeZero hdet))),
        g + b = w)
    (m : ℤ) (hm : ∀ w ∈ S, ⌊w 2⌋ = m) :
    (S.card : ℝ) ≤ 2 / Real.sqrt 3 * (2 * R + 2 / Real.sqrt 3) ^ 2 := by
  let b₀ := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
  let vB := b₀.map (euclidEquivOfDetNeZero hdet)
  let projXY : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 2) :=
    fun w ↦ WithLp.toLp 2 ![w 0, w 1]
  have hdiff_lat : ∀ w₁ ∈ S, ∀ w₂ ∈ S, w₁ ≠ w₂ →
      ∃ z : Fin 3 → ℤ, z ≠ 0 ∧ w₁ - w₂ = WithLp.toLp 2 (B *ᵥ fun j ↦ (z j : ℝ)) := by
    intro w₁ hw₁ w₂ hw₂ hne
    rcases (hS w₁ hw₁).2.2 with ⟨g₁, hg₁, rfl⟩
    rcases (hS w₂ hw₂).2.2 with ⟨g₂, hg₂, rfl⟩
    rcases (Submodule.mem_span_range_iff_exists_fun ℤ).mp
      (Submodule.sub_mem _ hg₁ hg₂) with ⟨z, hz⟩
    have hz_nz : z ≠ 0 := fun hz0 ↦ hne (by
      have hg_eq : g₁ = g₂ := sub_eq_zero.mp (by rw [← hz, hz0]; simp)
      rw [hg_eq])
    refine ⟨z, hz_nz, ?_⟩
    rw [add_sub_add_right_eq_sub, ← hz]
    ext i
    rw [WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_toLp, Matrix.mulVec, dotProduct]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hvBj : (vB j).ofLp i = B i j := by
      simp only [vB, Module.Basis.map_apply, b₀, euclidEquivOfDetNeZero,
        OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply]
      change (B *ᵥ Pi.single j (1 : ℝ)) i = B i j
      simp [Matrix.mulVec, dotProduct, Pi.single_apply]
    rw [← Int.cast_smul_eq_zsmul ℝ, PiLp.smul_apply, smul_eq_mul, hvBj, mul_comm]
  have hsep_pair : ∀ w₁ ∈ S, ∀ w₂ ∈ S, w₁ ≠ w₂ → 1 ≤ dist (projXY w₁) (projXY w₂) := by
    intro w₁ hw₁ w₂ hw₂ hne
    obtain ⟨z, hz_nz, hzw⟩ := hdiff_lat w₁ hw₁ w₂ hw₂ hne
    have hfl1 : (m : ℝ) ≤ w₁ 2 ∧ w₁ 2 < (m : ℝ) + 1 :=
      ⟨by rw [← hm w₁ hw₁]; exact Int.floor_le _, by rw [← hm w₁ hw₁]; exact Int.lt_floor_add_one _⟩
    have hfl2 : (m : ℝ) ≤ w₂ 2 ∧ w₂ 2 < (m : ℝ) + 1 :=
      ⟨by rw [← hm w₂ hw₂]; exact Int.floor_le _, by rw [← hm w₂ hw₂]; exact Int.lt_floor_add_one _⟩
    have hlt2 : |(B *ᵥ (fun j ↦ (z j : ℝ))) 2| < 1 := by
      have hcoord2 : (B *ᵥ (fun j ↦ (z j : ℝ))) 2 = w₁ 2 - w₂ 2 :=
        congrArg (fun u : EuclideanSpace ℝ (Fin 3) ↦ u 2) hzw.symm
      rw [hcoord2]
      exact abs_lt.mpr ⟨by linarith, by linarith⟩
    have hav := (avoidsOpenUnitCylinder3D_iff.mp hB z hz_nz).resolve_right (not_le.mpr hlt2)
    have hc0 : (B *ᵥ (fun j ↦ (z j : ℝ))) 0 = w₁ 0 - w₂ 0 :=
      congrArg (fun u : EuclideanSpace ℝ (Fin 3) ↦ u 0) hzw.symm
    have hc1 : (B *ᵥ (fun j ↦ (z j : ℝ))) 1 = w₁ 1 - w₂ 1 :=
      congrArg (fun u : EuclideanSpace ℝ (Fin 3) ↦ u 1) hzw.symm
    rw [hc0, hc1] at hav
    have hsq : dist (projXY w₁) (projXY w₂) ^ 2 = (w₁ 0 - w₂ 0) ^ 2 + (w₁ 1 - w₂ 1) ^ 2 := by
      rw [dist_eq_norm, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp [projXY, Real.norm_eq_abs, sq_abs]
    have h1_le_sq : 1 ≤ dist (projXY w₁) (projXY w₂) ^ 2 := by linarith
    nlinarith [dist_nonneg (x := projXY w₁) (y := projXY w₂)]
  let Xm : Set (EuclideanSpace ℝ (Fin 2)) := projXY '' (S : Set (EuclideanSpace ℝ (Fin 3)))
  have hinj : Set.InjOn projXY (S : Set (EuclideanSpace ℝ (Fin 3))) := by
    intro w₁ hw₁ w₂ hw₂ heq
    by_contra hne
    have := hsep_pair w₁ hw₁ w₂ hw₂ hne
    rw [heq, dist_self] at this
    linarith
  have hXm_card : Xm.ncard = S.card := by
    have hcoe : Xm = ((S.image projXY : Finset (EuclideanSpace ℝ (Fin 2))) :
        Set (EuclideanSpace ℝ (Fin 2))) := by
      simp [Xm]
    rw [hcoe, Set.ncard_coe_finset, Finset.card_image_of_injOn hinj]
  have hXm_box : ∀ x ∈ Xm, |x 0| ≤ R ∧ |x 1| ≤ R := by
    rintro _ ⟨w, hw, rfl⟩
    exact ⟨(hS w hw).1, (hS w hw).2.1⟩
  have hXm_sep : ∀ a ∈ Xm, ∀ b ∈ Xm, a ≠ b → 1 ≤ dist a b := by
    rintro _ ⟨w₁, hw₁, rfl⟩ _ ⟨w₂, hw₂, rfl⟩ hne
    exact hsep_pair w₁ hw₁ w₂ hw₂ fun h ↦ hne (congrArg projXY h)
  have hthue := ncard_le_of_isSeparated_subset_box ((Finset.finite_toSet S).image projXY)
    hR0 hXm_box hXm_sep
  rwa [hXm_card] at hthue

private lemma ollerenshaw_box_upper_bound {B : Matrix (Fin 3) (Fin 3) ℝ}
    (hB : AvoidsOpenUnitCylinder3D B) (hdet : B.det ≠ 0) (K : ℕ) :
    (8 * (K : ℝ) ^ 3) / |B.det| ≤
      (2 * (K : ℝ)) * (2 / Real.sqrt 3 * (2 * (K : ℝ) + 2 / Real.sqrt 3) ^ 2) := by
  let b₀ := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
  let vB := b₀.map (euclidEquivOfDetNeZero hdet)
  have hvB_vol : MeasureTheory.volume.real (ZSpan.fundamentalDomain vB) = |B.det| :=
    measureReal_fundamentalDomain_euclidEquiv hdet
  let R : ℝ := K
  let Ω : Set (EuclideanSpace ℝ (Fin 3)) :=
    {w | |w 0| ≤ R ∧ |w 1| ≤ R ∧ -R ≤ w 2 ∧ w 2 < R}
  have hpre : MeasurableEquiv.toLp 2 (Fin 3 → ℝ) ⁻¹' Ω =
      Set.univ.pi ![Set.Icc (-R) R, Set.Icc (-R) R, Set.Ico (-R) R] := by
    ext w
    simp only [Ω, Set.mem_preimage, MeasurableEquiv.coe_toLp, Set.mem_ofPred_eq, Set.mem_pi,
      Set.mem_univ, true_implies]
    constructor
    · intro ⟨h0, h1, h2a, h2b⟩ i
      fin_cases i <;> [exact abs_le.mp h0; exact abs_le.mp h1; exact ⟨h2a, h2b⟩]
    · intro h
      exact ⟨abs_le.mpr (h 0), abs_le.mpr (h 1), (h 2).1, (h 2).2⟩
  have hmeas_pi :
      MeasurableSet (Set.univ.pi ![Set.Icc (-R) R, Set.Icc (-R) R, Set.Ico (-R) R]) :=
    MeasurableSet.univ_pi fun i ↦ by
      fin_cases i <;> [exact measurableSet_Icc; exact measurableSet_Icc; exact measurableSet_Ico]
  have hΩ_meas : MeasurableSet Ω := by
    rw [← (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).measurableSet_preimage, hpre]
    exact hmeas_pi
  have hR0 : 0 ≤ R := Nat.cast_nonneg K
  have hΩ_vol : volume Ω = ENNReal.ofReal (8 * R ^ 3) := by
    rw [← (PiLp.volume_preserving_toLp (Fin 3)).measure_preimage hΩ_meas.nullMeasurableSet]
    change volume (MeasurableEquiv.toLp 2 (Fin 3 → ℝ) ⁻¹' Ω) = _
    rw [hpre, MeasureTheory.volume_pi, MeasureTheory.Measure.pi_pi, Fin.prod_univ_three]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
      Matrix.head_cons, Real.volume_Icc, Real.volume_Ico, sub_neg_eq_add, ← two_mul]
    rw [← ENNReal.ofReal_mul (by linarith : 0 ≤ 2 * R),
      ← ENNReal.ofReal_mul (by positivity : 0 ≤ 2 * R * (2 * R))]
    congr 1; ring
  have hΩ_fin : volume Ω < ⊤ := hΩ_vol ▸ ENNReal.ofReal_lt_top
  have hΩ_real : volume.real Ω = 8 * R ^ 3 := by
    rw [MeasureTheory.measureReal_def, hΩ_vol, ENNReal.toReal_ofReal (by positivity)]
  obtain ⟨b, _, hfin, hcard⟩ := exists_zspan_shift_ncard_ge vB hΩ_meas hΩ_fin
  rw [hvB_vol, hΩ_real] at hcard
  let I : Finset ℤ := Finset.Ico (-(K : ℤ)) (K : ℤ)
  have hI_card : I.card = 2 * K := by dsimp only [I]; rw [Int.card_Ico]; omega
  have hmaps : ∀ w ∈ hfin.toFinset, ⌊w 2⌋ ∈ I := fun w hw ↦ by
    have hwΩ : w ∈ Ω := (hfin.mem_toFinset.mp hw).1
    rw [Finset.mem_Ico]
    exact ⟨Int.le_floor.mpr (by simpa using (hwΩ.2.2.1 : -(K : ℝ) ≤ w 2)),
      Int.floor_lt.mpr (by exact_mod_cast (hwΩ.2.2.2 : w 2 < (K : ℝ)))⟩
  have hfiber_card := Finset.card_eq_sum_card_fiberwise
    (f := fun w : EuclideanSpace ℝ (Fin 3) ↦ ⌊w 2⌋) (s := hfin.toFinset) (t := I) hmaps
  have hcard_eq : (hfin.toFinset.card : ℝ) =
      ((Ω ∩ ((· + b) '' (Submodule.span ℤ (Set.range vB) : Set _))).ncard : ℝ) := by
    exact_mod_cast (by
      rw [← Set.ncard_coe_finset hfin.toFinset, hfin.coe_toFinset] :
        hfin.toFinset.card = _)
  have hslab : ∀ m ∈ I,
      ((hfin.toFinset.filter (fun w ↦ ⌊w 2⌋ = m)).card : ℝ) ≤
        2 / Real.sqrt 3 * (2 * R + 2 / Real.sqrt 3) ^ 2 := fun m _ ↦
    ollerenshaw_slab_card_le hB hdet hR0 (b := b)
      (fun w hw ↦ by
        rw [Finset.mem_filter, hfin.mem_toFinset] at hw
        exact ⟨hw.1.1.1, hw.1.1.2.1, hw.1.2⟩)
      m (fun w hw ↦ (Finset.mem_filter.mp hw).2)
  calc (8 * (K : ℝ) ^ 3) / |B.det|
      ≤ ((Ω ∩ ((· + b) '' (Submodule.span ℤ (Set.range vB) : Set _))).ncard : ℝ) := hcard
    _ = (hfin.toFinset.card : ℝ) := hcard_eq.symm
    _ = ∑ m ∈ I, ((hfin.toFinset.filter (fun w ↦ ⌊w 2⌋ = m)).card : ℝ) := by
        exact_mod_cast hfiber_card
    _ ≤ ∑ _ ∈ I, (2 / Real.sqrt 3 * (2 * R + 2 / Real.sqrt 3) ^ 2) := Finset.sum_le_sum hslab
    _ = (2 * (K : ℝ)) * (2 / Real.sqrt 3 * (2 * (K : ℝ) + 2 / Real.sqrt 3) ^ 2) := by
        simp [hI_card, R]

/-- **Ollerenshaw's cylinder critical determinant**: every `3 × 3` real matrix `B` satisfying
`AvoidsOpenUnitCylinder3D B` satisfies `√3 / 2 ≤ |B.det|`. -/
theorem sqrt_three_div_two_le_abs_det_of_avoidsOpenUnitCylinder3D {B : Matrix (Fin 3) (Fin 3) ℝ}
    (hB : AvoidsOpenUnitCylinder3D B) : Real.sqrt 3 / 2 ≤ |B.det| := by
  classical
  have hdet : B.det ≠ 0 := det_ne_zero_of_avoidsOpenUnitCylinder3D hB
  have hsqrt : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  by_contra hlt
  push Not at hlt
  have hdet_pos : 0 < |B.det| := abs_pos.mpr hdet
  have hgap : 2 / Real.sqrt 3 < 1 / |B.det| := by
    rw [div_lt_div_iff₀ hsqrt hdet_pos]; linarith
  have hstep : ∀ K : ℕ, 0 < K →
      1 / |B.det| ≤ 2 / Real.sqrt 3 * (1 + 1 / (Real.sqrt 3 * (K : ℝ))) ^ 2 := by
    intro K hK
    have hKpos : (0 : ℝ) < K := Nat.cast_pos.mpr hK
    have hb := ollerenshaw_box_upper_bound hB hdet K
    have hlhs : 8 * (K : ℝ) ^ 3 / |B.det| = (8 * (K : ℝ) ^ 3) * (1 / |B.det|) := by ring
    have hrhs : (2 * (K : ℝ)) * (2 / Real.sqrt 3 * (2 * (K : ℝ) + 2 / Real.sqrt 3) ^ 2) =
        (8 * (K : ℝ) ^ 3) * (2 / Real.sqrt 3 * (1 + 1 / (Real.sqrt 3 * (K : ℝ))) ^ 2) := by
      field_simp [hKpos.ne', hsqrt.ne']; ring
    rw [hlhs, hrhs] at hb
    exact le_of_mul_le_mul_left hb (by positivity)
  let δ := Real.sqrt 3 / 2 * (1 / |B.det|) - 1
  have hδ_pos : 0 < δ := by
    have : 2 / Real.sqrt 3 * (Real.sqrt 3 / 2) = 1 := by field_simp [hsqrt.ne']
    dsimp only [δ]; nlinarith [hgap]
  let ε := min (1 / 2 : ℝ) (δ / 4)
  have hε_pos : 0 < ε := lt_min (by norm_num) (by linarith)
  let K : ℕ := Nat.ceil (1 / (Real.sqrt 3 * ε)) + 1
  have hsmall : 1 / (Real.sqrt 3 * (K : ℝ)) ≤ ε := by
    have hceil : 1 / (Real.sqrt 3 * ε) ≤ (K : ℝ) := by
      dsimp only [K]; push_cast; linarith [Nat.le_ceil (1 / (Real.sqrt 3 * ε))]
    rw [div_le_iff₀ (by positivity)]
    have h1 : 1 ≤ ε * (Real.sqrt 3 * (K : ℝ)) := by
      rw [div_le_iff₀ (by positivity)] at hceil; linarith
    linarith
  have hsq_le : (1 + 1 / (Real.sqrt 3 * (K : ℝ))) ^ 2 ≤ (1 + ε) ^ 2 := by
    have : 0 ≤ 1 + 1 / (Real.sqrt 3 * (K : ℝ)) := by positivity
    nlinarith
  have hε_sq : (1 + ε) ^ 2 < 1 + δ := by
    have hε1 : ε ≤ 1 / 2 := min_le_left _ _
    have hε2 : ε ≤ δ / 4 := min_le_right _ _
    nlinarith
  have hfinal := hstep K (Nat.succ_pos _)
  have hcontr : 2 / Real.sqrt 3 * (1 + δ) = 1 / |B.det| := by
    dsimp only [δ]; field_simp [hsqrt.ne']; ring
  have hstrict :
      2 / Real.sqrt 3 * (1 + 1 / (Real.sqrt 3 * (K : ℝ))) ^ 2 < 2 / Real.sqrt 3 * (1 + δ) :=
    mul_lt_mul_of_pos_left (hsq_le.trans_lt hε_sq) (by positivity)
  linarith

/-- **Rescaled elliptical-cylinder theorem (Ollerenshaw)**: for `a, c, r, h > 0`, any `3 × 3`
real matrix `B` with `|B.det| < √3 * r ^ 2 * h / (2 * √(a * c))` maps some nonzero integer vector
`z : Fin 3 → ℤ` to `w = B *ᵥ z` satisfying `a * w 0 ^ 2 + c * w 1 ^ 2 < r ^ 2` and `|w 2| < h`. -/
theorem exists_nonzero_mem_ellipticalCylinder_of_det_lt {a c r h : ℝ}
    (ha : 0 < a) (hc : 0 < c) (hr : 0 < r) (hh : 0 < h)
    {B : Matrix (Fin 3) (Fin 3) ℝ}
    (hdet : |B.det| < Real.sqrt 3 * r ^ 2 * h / (2 * Real.sqrt (a * c))) :
    ∃ z : Fin 3 → ℤ, z ≠ 0 ∧
      let w := B *ᵥ (fun i ↦ (z i : ℝ))
      a * w 0 ^ 2 + c * w 1 ^ 2 < r ^ 2 ∧ |w 2| < h := by
  let S : Matrix (Fin 3) (Fin 3) ℝ :=
    Matrix.diagonal ![Real.sqrt a / r, Real.sqrt c / r, 1 / h]
  let B' := S * B
  have hS_det : S.det = Real.sqrt (a * c) / (r ^ 2 * h) := by
    dsimp only [S]
    rw [Matrix.det_diagonal, Fin.prod_univ_three]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
      Matrix.head_cons, Real.sqrt_mul ha.le]
    ring
  have hB'_det : |B'.det| < Real.sqrt 3 / 2 := by
    rw [Matrix.det_mul, abs_mul, hS_det, abs_of_pos (by positivity)]
    have hac : 0 < Real.sqrt (a * c) := Real.sqrt_pos.mpr (mul_pos ha hc)
    calc Real.sqrt (a * c) / (r ^ 2 * h) * |B.det|
        < Real.sqrt (a * c) / (r ^ 2 * h) * (Real.sqrt 3 * r ^ 2 * h / (2 * Real.sqrt (a * c))) :=
          mul_lt_mul_of_pos_left hdet (by positivity)
      _ = Real.sqrt 3 / 2 := by field_simp
  have hnot : ¬ AvoidsOpenUnitCylinder3D B' := fun hav ↦
    hB'_det.not_ge (sqrt_three_div_two_le_abs_det_of_avoidsOpenUnitCylinder3D hav)
  rw [avoidsOpenUnitCylinder3D_def] at hnot
  push Not at hnot
  rcases hnot with ⟨z, hz, hmem⟩
  rw [mem_openUnitCylinder3D_iff] at hmem
  refine ⟨z, hz, ?_⟩
  let w := B *ᵥ (fun i ↦ (z i : ℝ))
  change a * w 0 ^ 2 + c * w 1 ^ 2 < r ^ 2 ∧ |w 2| < h
  have hB'w : B' *ᵥ (fun i ↦ (z i : ℝ)) = S *ᵥ w := by
    dsimp only [B', w]; rw [Matrix.mulVec_mulVec]
  have h0 : (B' *ᵥ (fun i ↦ (z i : ℝ))) 0 = Real.sqrt a / r * w 0 := by
    rw [hB'w]; simp [S, Matrix.mulVec_diagonal]
  have h1 : (B' *ᵥ (fun i ↦ (z i : ℝ))) 1 = Real.sqrt c / r * w 1 := by
    rw [hB'w]; simp [S, Matrix.mulVec_diagonal]
  have h2 : (B' *ᵥ (fun i ↦ (z i : ℝ))) 2 = 1 / h * w 2 := by
    rw [hB'w]; simp [S, Matrix.mulVec_diagonal]
  rw [h0, h1, h2] at hmem
  have hxy : a * w 0 ^ 2 + c * w 1 ^ 2 < r ^ 2 := by
    have hsq : (Real.sqrt a / r * w 0) ^ 2 + (Real.sqrt c / r * w 1) ^ 2 =
        (a * w 0 ^ 2 + c * w 1 ^ 2) / r ^ 2 := by
      rw [mul_pow, mul_pow, div_pow, div_pow, Real.sq_sqrt ha.le, Real.sq_sqrt hc.le]; ring
    rw [hsq, div_lt_one (sq_pos_of_pos hr)] at hmem
    exact hmem.1
  have hz_abs : |w 2| < h := by
    rw [abs_mul, abs_of_pos (by positivity : 0 < 1 / h), one_div, inv_mul_lt_one₀ hh] at hmem
    exact hmem.2
  exact ⟨hxy, hz_abs⟩

/-- The canonical extremal matrix `A₂ ⊕ ℤ` realizing Ollerenshaw's cylinder critical
determinant `√3 / 2`. -/
noncomputable def cylLatticeMatrix : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => 1 | 0, 1 => 1 / 2 | 1, 1 => Real.sqrt 3 / 2 | 2, 2 => 1 | _, _ => 0

/-- Definitional unfolding of `cylLatticeMatrix`. -/
theorem cylLatticeMatrix_def :
    cylLatticeMatrix = Matrix.of fun i j ↦ match i, j with
      | 0, 0 => 1 | 0, 1 => 1 / 2 | 1, 1 => Real.sqrt 3 / 2 | 2, 2 => 1 | _, _ => 0 := rfl

/-- The extremal matrix `cylLatticeMatrix` has determinant `√3 / 2`. -/
theorem abs_det_cylLatticeMatrix : |cylLatticeMatrix.det| = Real.sqrt 3 / 2 := by
  have hdet : cylLatticeMatrix.det = Real.sqrt 3 / 2 := by
    rw [Matrix.det_fin_three]
    simp [cylLatticeMatrix]
  rw [hdet, abs_of_pos (by positivity)]

/-- The extremal matrix `cylLatticeMatrix` avoids the open unit cylinder `openUnitCylinder3D`. -/
theorem avoidsOpenUnitCylinder3D_cylLatticeMatrix :
    AvoidsOpenUnitCylinder3D cylLatticeMatrix := by
  rw [avoidsOpenUnitCylinder3D_iff]
  intro z hz
  have hmul : (cylLatticeMatrix *ᵥ (fun i ↦ (z i : ℝ))) 0 = (z 0 : ℝ) + (z 1 : ℝ) / 2 ∧
      (cylLatticeMatrix *ᵥ (fun i ↦ (z i : ℝ))) 1 = Real.sqrt 3 / 2 * (z 1 : ℝ) ∧
      (cylLatticeMatrix *ᵥ (fun i ↦ (z i : ℝ))) 2 = (z 2 : ℝ) := by
    refine ⟨?_, ?_, ?_⟩
    · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, cylLatticeMatrix]; ring
    · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, cylLatticeMatrix]
    · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, cylLatticeMatrix]
  rw [hmul.1, hmul.2.1, hmul.2.2]
  by_cases hz2 : z 2 = 0
  · left
    have hz01 : z 0 ≠ 0 ∨ z 1 ≠ 0 := by
      by_contra hnot
      push Not at hnot
      exact hz (funext fun i ↦ by fin_cases i <;> [exact hnot.1; exact hnot.2; exact hz2])
    have hquad_real : ((z 0 : ℝ) + (z 1 : ℝ) / 2) ^ 2 + (Real.sqrt 3 / 2 * (z 1 : ℝ)) ^ 2 =
        ((z 0 : ℝ) ^ 2 + (z 0 : ℝ) * (z 1 : ℝ) + (z 1 : ℝ) ^ 2) := by
      rw [mul_pow, div_pow, Real.sq_sqrt (by norm_num)]; ring
    rw [hquad_real]
    have hquad_int : (1 : ℤ) ≤ z 0 ^ 2 + z 0 * z 1 + z 1 ^ 2 := by
      rcases eq_or_ne (z 1) 0 with h1 | h1
      · have h0 : z 0 ≠ 0 := hz01.resolve_right (not_not.mpr h1)
        have hsq : (1 : ℤ) ≤ z 0 ^ 2 := by rw [← sq_abs]; nlinarith [Int.one_le_abs h0]
        nlinarith [h1]
      · have hb : (1 : ℤ) ≤ z 1 ^ 2 := by rw [← sq_abs]; nlinarith [Int.one_le_abs h1]
        nlinarith [sq_nonneg (2 * z 0 + z 1),
          show 4 * (z 0 ^ 2 + z 0 * z 1 + z 1 ^ 2) = (2 * z 0 + z 1) ^ 2 + 3 * z 1 ^ 2 by ring]
    exact_mod_cast hquad_int
  · right
    rw [← Int.cast_abs]
    exact_mod_cast Int.one_le_abs hz2

/-- Negative witness: `Matrix.diagonal ![1 / 2, 1, 1]` fails `AvoidsOpenUnitCylinder3D`. -/
theorem not_avoidsOpenUnitCylinder3D_halfDiag :
    ¬ AvoidsOpenUnitCylinder3D (Matrix.diagonal ![1 / 2, 1, 1]) := by
  intro h
  have hmem := h ![1, 0, 0] (fun h0 ↦ by simpa using congrFun h0 0)
  apply hmem
  rw [mem_openUnitCylinder3D_iff]
  simp [Matrix.mulVec_diagonal]
  norm_num

end CylinderDeterminant

end EuclideanGeometry
