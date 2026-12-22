module

public import PaperLib.NumericalAnalysis.LinearAlgebra.Householder
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.LinearAlgebra.Matrix.Permutation
public import TauCeti.Analysis.Matrix.Frobenius

import TauCeti.LinearAlgebra.Matrix.Triangular

/-!
# QR Angle–Length Filtering and Pollock–Rebholz Triangular Inverse Bounds

Deterministic column-conditioning and QR angle–length filtering theory for real matrices
`F, E : Matrix (Fin N) (Fin m) ℝ`, including the entrywise and columnwise upper bounds on `R⁻¹`
due to Pollock and Rebholz (2023):

1. **Prefix column spans, orthogonal components, and sine-gap predicate**:
   `Matrix.colSpanPrefix`, `Matrix.qrOrthComponent`, and `Matrix.HasSineGap`, with orthogonal
   projection identities, Pythagorean splitting, monotone submatrix transfer, and
   `Matrix.abs_inner_le_sqrt_one_sub_sq_of_hasSineGap`.
2. **Thin QR bounds and Pollock–Rebholz `R⁻¹` estimates**: `R i i = ‖qrOrthComponent F i‖`,
   `HasSineGap F c_s → F.rank = m` (`m ≤ N`), off-diagonal entry bounds on `R`,
   `Matrix.abs_inv_upperTriangular_le_of_hasSineGap`, and
   `Matrix.col_norm_sq_inv_upperTriangular_le` in terms of `Matrix.invUpperColBound`.
3. **Permutation invariance and angle–length filtering**: invariance of `‖R⁻¹‖_F`,
   `‖R⁻¹‖_{2→2}`, and `‖E * P‖_F` under column permutations (`Fin.revPerm` included), greedy
   QR angle filtering `Matrix.angleFilterCols`, prefix length filtering `Matrix.lengthFilterPrefix`
   and `Matrix.nonemptyLengthFilterPrefix`, and
   `Matrix.frobenius_norm_mul_inv_upperTriangular_le_of_lengthFilter`.
4. **Concrete positive and sharpness witnesses**: a `Fin 2 × Fin 2` witness and a `Fin 2 × Fin 1`
   sharpness witness where `nonemptyLengthFilterPrefix` violates
   `‖E_sub‖_F * ‖R_sub⁻¹‖_F ≤ kappaBar`.

## Main declarations

- `Matrix.colSpanPrefix`, `Matrix.qrOrthComponent`, `Matrix.HasSineGap`,
  `Matrix.abs_inner_le_sqrt_one_sub_sq_of_hasSineGap`.
- `Matrix.HasSineGap.mulVec_injective`, `Matrix.HasSineGap.rank_eq`,
  `Matrix.HasSineGap.le_height`, `Matrix.HasSineGap.exists_thin_qr`,
  `Matrix.thin_qr_diag_eq_norm_qrOrthComponent`, `Matrix.thin_qr_diag_zero_eq_norm_col`,
  `Matrix.le_thin_qr_diag_of_hasSineGap`, `Matrix.abs_thin_qr_entry_le_of_hasSineGap`,
  `Matrix.invUpperColBound`, `Matrix.abs_inv_upperTriangular_le_of_hasSineGap`,
  `Matrix.col_norm_sq_inv_upperTriangular_le`, `Matrix.frobenius_norm_sq_inv_upperTriangular_le`.
- `Matrix.frobenius_norm_inv_upperTriangular_perm_eq`,
  `Matrix.frobenius_norm_inv_upperTriangular_rev_eq`, `Matrix.angleFilterCols`,
  `Matrix.hasSineGap_submatrix_angleFilterCols`, `Matrix.lengthFilterPrefix`,
  `Matrix.nonemptyLengthFilterPrefix`,
  `Matrix.frobenius_norm_mul_inv_upperTriangular_le_of_lengthFilter`,
  `Matrix.exists_thin_qr_norm_mul_inv_le_of_lengthFilter`.
- `Matrix.fin_two_hasSineGap_and_lengthFilter_witness`,
  `Matrix.nonemptyLengthFilterPrefix_sharp_fin_two_fin_one`,
  `Matrix.exists_nonemptyLengthFilterPrefix_fails_fin_two_fin_one`.

## References

* Yingxin Zhou, Stefano Cipolla, Phan Tu Vuong, *Anderson Accelerated Primal-Dual Hybrid
  Gradient for solving LP*, arXiv:2508.08062 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped InnerProductSpace Matrix

namespace Matrix

/-! ### 1. Prefix column spans, orthogonal components, and sine-gap predicate -/

section SineGap

/-- The prefix column span `span ℝ {WithLp.toLp 2 (F.col j) | j < i}` in
`EuclideanSpace ℝ (Fin N)`. -/
def colSpanPrefix {N m : ℕ} (F : Matrix (Fin N) (Fin m) ℝ) (i : Fin m) :
    Submodule ℝ (EuclideanSpace ℝ (Fin N)) :=
  Submodule.span ℝ {v : EuclideanSpace ℝ (Fin N) |
    ∃ j : Fin m, j < i ∧ v = WithLp.toLp 2 (F.col j)}

/-- Definitional unfolding of `Matrix.colSpanPrefix`. -/
theorem colSpanPrefix_def {N m : ℕ} (F : Matrix (Fin N) (Fin m) ℝ) (i : Fin m) :
    colSpanPrefix F i = Submodule.span ℝ {v : EuclideanSpace ℝ (Fin N) |
      ∃ j : Fin m, j < i ∧ v = WithLp.toLp 2 (F.col j)} := rfl

/-- Every earlier column `j < i` of `F` lies in `colSpanPrefix F i`. -/
theorem mem_colSpanPrefix_of_lt {N m : ℕ} (F : Matrix (Fin N) (Fin m) ℝ) {i j : Fin m}
    (hji : j < i) : WithLp.toLp 2 (F.col j) ∈ colSpanPrefix F i :=
  Submodule.subset_span ⟨j, hji, rfl⟩

/-- At index value `0`, `colSpanPrefix F i = ⊥`. -/
theorem colSpanPrefix_eq_bot_of_val_eq_zero {N m : ℕ} (F : Matrix (Fin N) (Fin m) ℝ) {i : Fin m}
    (hi : (i : ℕ) = 0) : colSpanPrefix F i = ⊥ := by
  rw [colSpanPrefix_def, Submodule.span_eq_bot]
  rintro v ⟨j, hji, _⟩; exact absurd (Fin.lt_def.mp hji) (by omega)

/-- At `i = 0`, `colSpanPrefix F 0 = ⊥`. -/
@[simp, grind =] theorem colSpanPrefix_zero {N m : ℕ} [NeZero m]
    (F : Matrix (Fin N) (Fin m) ℝ) : colSpanPrefix F 0 = ⊥ :=
  colSpanPrefix_eq_bot_of_val_eq_zero F (by simp)

/-- `colSpanPrefix F i` is monotone in `i`. -/
theorem colSpanPrefix_mono {N m : ℕ} (F : Matrix (Fin N) (Fin m) ℝ) {i j : Fin m} (hij : i ≤ j) :
    colSpanPrefix F i ≤ colSpanPrefix F j :=
  Submodule.span_mono fun _ ⟨k, hki, h⟩ ↦ ⟨k, hki.trans_le hij, h⟩

/-- Strictly monotone column extraction maps `colSpanPrefix` into `colSpanPrefix F (f t)`. -/
theorem colSpanPrefix_submatrix_le {N m k : ℕ} (F : Matrix (Fin N) (Fin m) ℝ)
    {f : Fin k → Fin m} (hf : StrictMono f) (t : Fin k) :
    colSpanPrefix (F.submatrix id f) t ≤ colSpanPrefix F (f t) :=
  Submodule.span_le.mpr fun _ ⟨_, hst, hs⟩ ↦ hs ▸ mem_colSpanPrefix_of_lt F (hf hst)

/-- Prefix extraction `Fin.castLE hk` preserves `colSpanPrefix`. -/
theorem colSpanPrefix_castLE {N m k : ℕ} (F : Matrix (Fin N) (Fin m) ℝ) (hk : k ≤ m) (t : Fin k) :
    colSpanPrefix (F.submatrix id (Fin.castLE hk)) t = colSpanPrefix F (t.castLE hk) := by
  refine le_antisymm (colSpanPrefix_submatrix_le F (fun (a b : Fin k) (h : a < b) ↦ h) t)
    (Submodule.span_le.mpr ?_)
  rintro v ⟨j, hjt, rfl⟩
  have hcol : (F.submatrix id (Fin.castLE hk)).col ⟨j, lt_trans (Fin.lt_def.mp hjt) t.isLt⟩ =
      F.col j := rfl
  exact hcol ▸ mem_colSpanPrefix_of_lt _ (Fin.lt_def.mpr (Fin.lt_def.mp hjt))

/-- QR orthogonal component `f_i - P_{V_i}(f_i)` of column `i` of `F`. -/
noncomputable def qrOrthComponent {N m : ℕ} (F : Matrix (Fin N) (Fin m) ℝ) (i : Fin m) :
    EuclideanSpace ℝ (Fin N) :=
  WithLp.toLp 2 (F.col i) - (colSpanPrefix F i).starProjection (WithLp.toLp 2 (F.col i))

/-- Definitional expansion of `Matrix.qrOrthComponent`. -/
theorem qrOrthComponent_def {N m : ℕ} (F : Matrix (Fin N) (Fin m) ℝ) (i : Fin m) :
    qrOrthComponent F i =
      WithLp.toLp 2 (F.col i) - (colSpanPrefix F i).starProjection (WithLp.toLp 2 (F.col i)) :=
  rfl

/-- At index value `0`, `qrOrthComponent F i = WithLp.toLp 2 (F.col i)`. -/
theorem qrOrthComponent_eq_col_of_val_eq_zero {N m : ℕ} (F : Matrix (Fin N) (Fin m) ℝ)
    {i : Fin m} (hi : (i : ℕ) = 0) : qrOrthComponent F i = WithLp.toLp 2 (F.col i) := by
  rw [qrOrthComponent_def, colSpanPrefix_eq_bot_of_val_eq_zero F hi]; simp

/-- At `i = 0`, `qrOrthComponent F 0 = WithLp.toLp 2 (F.col 0)`. -/
@[simp, grind =] theorem qrOrthComponent_zero {N m : ℕ} [NeZero m]
    (F : Matrix (Fin N) (Fin m) ℝ) : qrOrthComponent F 0 = WithLp.toLp 2 (F.col 0) :=
  qrOrthComponent_eq_col_of_val_eq_zero F (by simp)

/-- `qrOrthComponent F i` is orthogonal to every vector in `colSpanPrefix F i`. -/
theorem qrOrthComponent_inner_eq_zero {N m : ℕ} (F : Matrix (Fin N) (Fin m) ℝ) (i : Fin m)
    {w : EuclideanSpace ℝ (Fin N)} (hw : w ∈ colSpanPrefix F i) :
    ⟪qrOrthComponent F i, w⟫_ℝ = 0 :=
  Submodule.starProjection_inner_eq_zero (WithLp.toLp 2 (F.col i)) w hw

/-- `qrOrthComponent F i` is orthogonal to every earlier column `F.col k` (`k < i`). -/
theorem qrOrthComponent_inner_col_eq_zero {N m : ℕ} (F : Matrix (Fin N) (Fin m) ℝ)
    {k i : Fin m} (hki : k < i) :
    ⟪qrOrthComponent F i, WithLp.toLp 2 (F.col k)⟫_ℝ = 0 :=
  qrOrthComponent_inner_eq_zero F i (mem_colSpanPrefix_of_lt F hki)

/-- Pythagorean decomposition `‖f_i‖^2 = ‖P_{V_i}(f_i)‖^2 + ‖qrOrthComponent F i‖^2`. -/
theorem norm_sq_col_eq_norm_sq_starProjection_add_norm_sq_qrOrthComponent {N m : ℕ}
    (F : Matrix (Fin N) (Fin m) ℝ) (i : Fin m) :
    ‖WithLp.toLp 2 (F.col i)‖ ^ 2 =
      ‖(colSpanPrefix F i).starProjection (WithLp.toLp 2 (F.col i))‖ ^ 2 +
        ‖qrOrthComponent F i‖ ^ 2 := by
  let p := (colSpanPrefix F i).starProjection (WithLp.toLp 2 (F.col i))
  have hsplit : WithLp.toLp 2 (F.col i) = p + qrOrthComponent F i := by
    rw [qrOrthComponent_def]; abel
  have horth : ⟪p, qrOrthComponent F i⟫_ℝ = 0 := by
    rw [real_inner_comm]
    exact qrOrthComponent_inner_eq_zero F i (Submodule.starProjection_apply_mem _ _)
  conv_lhs => rw [hsplit]
  rw [norm_add_sq_real, horth, mul_zero, add_zero]

/-- `‖qrOrthComponent F i‖ ≤ ‖WithLp.toLp 2 (F.col i)‖`. -/
theorem norm_qrOrthComponent_le {N m : ℕ} (F : Matrix (Fin N) (Fin m) ℝ) (i : Fin m) :
    ‖qrOrthComponent F i‖ ≤ ‖WithLp.toLp 2 (F.col i)‖ :=
  (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp <| by
    rw [norm_sq_col_eq_norm_sq_starProjection_add_norm_sq_qrOrthComponent]
    linarith [sq_nonneg ‖(colSpanPrefix F i).starProjection (WithLp.toLp 2 (F.col i))‖]

/-- Strictly monotone column extraction never decreases `‖qrOrthComponent‖`:
`‖qrOrthComponent F (f t)‖ ≤ ‖qrOrthComponent (F.submatrix id f) t‖`. -/
theorem norm_qrOrthComponent_le_submatrix {N m k : ℕ} (F : Matrix (Fin N) (Fin m) ℝ)
    {f : Fin k → Fin m} (hf : StrictMono f) (t : Fin k) :
    ‖qrOrthComponent F (f t)‖ ≤ ‖qrOrthComponent (F.submatrix id f) t‖ := by
  let fsub := F.submatrix id f
  let w := (colSpanPrefix fsub t).starProjection (WithLp.toLp 2 (fsub.col t))
  have hw_mem : w ∈ colSpanPrefix F (f t) :=
    colSpanPrefix_submatrix_le F hf t (Submodule.starProjection_apply_mem _ _)
  have hbdd : BddBelow (Set.range fun x : colSpanPrefix F (f t) ↦
      ‖WithLp.toLp 2 (F.col (f t)) - (x : EuclideanSpace ℝ (Fin N))‖) :=
    ⟨0, Set.forall_mem_range.mpr fun _ ↦ norm_nonneg _⟩
  rw [qrOrthComponent_def, (colSpanPrefix F (f t)).starProjection_minimal]
  exact (ciInf_le hbdd ⟨w, hw_mem⟩).trans_eq rfl

/-- Prefix extraction `Fin.castLE hk` preserves `qrOrthComponent`. -/
theorem qrOrthComponent_castLE {N m k : ℕ} (F : Matrix (Fin N) (Fin m) ℝ) (hk : k ≤ m)
    (t : Fin k) :
    qrOrthComponent (F.submatrix id (Fin.castLE hk)) t = qrOrthComponent F (t.castLE hk) := by
  have hcol : (F.submatrix id (Fin.castLE hk)).col t = F.col (t.castLE hk) := rfl
  rw [qrOrthComponent_def, qrOrthComponent_def, colSpanPrefix_castLE, hcol]

/-- `F : Matrix (Fin N) (Fin m) ℝ` satisfies the `c_s`-*sine gap* condition (`0 < c_s ≤ 1`) if
every column of `F` is nonzero and `c_s * ‖WithLp.toLp 2 (F.col i)‖ ≤ ‖qrOrthComponent F i‖`. -/
def HasSineGap {N m : ℕ} (F : Matrix (Fin N) (Fin m) ℝ) (c_s : ℝ) : Prop :=
  0 < c_s ∧ c_s ≤ 1 ∧ (∀ i : Fin m, F.col i ≠ 0) ∧
    ∀ i : Fin m, c_s * ‖WithLp.toLp 2 (F.col i)‖ ≤ ‖qrOrthComponent F i‖

/-- Definitional unfolding of `Matrix.HasSineGap`. -/
theorem hasSineGap_def {N m : ℕ} (F : Matrix (Fin N) (Fin m) ℝ) (c_s : ℝ) :
    HasSineGap F c_s ↔ 0 < c_s ∧ c_s ≤ 1 ∧ (∀ i : Fin m, F.col i ≠ 0) ∧
      ∀ i : Fin m, c_s * ‖WithLp.toLp 2 (F.col i)‖ ≤ ‖qrOrthComponent F i‖ := Iff.rfl

/-- Simplification characterization of `Matrix.HasSineGap`. -/
@[simp, grind =] theorem hasSineGap_iff {N m : ℕ} {F : Matrix (Fin N) (Fin m) ℝ} {c_s : ℝ} :
    HasSineGap F c_s ↔ 0 < c_s ∧ c_s ≤ 1 ∧ (∀ i : Fin m, F.col i ≠ 0) ∧
      ∀ i : Fin m, c_s * ‖WithLp.toLp 2 (F.col i)‖ ≤ ‖qrOrthComponent F i‖ := Iff.rfl

/-- Under `HasSineGap F c_s`, `0 < c_s`. -/
theorem HasSineGap.pos {N m : ℕ} {F : Matrix (Fin N) (Fin m) ℝ} {c_s : ℝ}
    (h : HasSineGap F c_s) : 0 < c_s := h.1

/-- Under `HasSineGap F c_s`, `c_s ≤ 1`. -/
theorem HasSineGap.le_one {N m : ℕ} {F : Matrix (Fin N) (Fin m) ℝ} {c_s : ℝ}
    (h : HasSineGap F c_s) : c_s ≤ 1 := h.2.1

/-- Under `HasSineGap F c_s`, every column `F.col i` is nonzero. -/
theorem HasSineGap.col_ne_zero {N m : ℕ} {F : Matrix (Fin N) (Fin m) ℝ} {c_s : ℝ}
    (h : HasSineGap F c_s) (i : Fin m) : F.col i ≠ 0 := h.2.2.1 i

/-- Under `HasSineGap F c_s`, `c_s * ‖WithLp.toLp 2 (F.col i)‖ ≤ ‖qrOrthComponent F i‖`. -/
theorem HasSineGap.le_norm_qrOrthComponent {N m : ℕ} {F : Matrix (Fin N) (Fin m) ℝ} {c_s : ℝ}
    (h : HasSineGap F c_s) (i : Fin m) :
    c_s * ‖WithLp.toLp 2 (F.col i)‖ ≤ ‖qrOrthComponent F i‖ := h.2.2.2 i

/-- Under `HasSineGap F c_s`, every column `F.col i` has strictly positive norm. -/
theorem HasSineGap.norm_col_pos {N m : ℕ} {F : Matrix (Fin N) (Fin m) ℝ} {c_s : ℝ}
    (h : HasSineGap F c_s) (i : Fin m) : 0 < ‖WithLp.toLp 2 (F.col i)‖ :=
  norm_pos_iff.mpr fun h0 ↦ h.2.2.1 i (congrArg WithLp.ofLp h0)

/-- Strictly monotone column extraction preserves `HasSineGap`. -/
theorem HasSineGap.submatrix_of_strictMono {N m k : ℕ} {F : Matrix (Fin N) (Fin m) ℝ} {c_s : ℝ}
    (h : HasSineGap F c_s) {f : Fin k → Fin m} (hf : StrictMono f) :
    HasSineGap (F.submatrix id f) c_s :=
  ⟨h.1, h.2.1, fun t ↦ h.2.2.1 (f t), fun t ↦
    (h.2.2.2 (f t)).trans (norm_qrOrthComponent_le_submatrix F hf t)⟩

/-- Leading prefix extraction `Fin.castLE hk` preserves `HasSineGap`. -/
theorem HasSineGap.castLE {N m k : ℕ} {F : Matrix (Fin N) (Fin m) ℝ} {c_s : ℝ}
    (h : HasSineGap F c_s) (hk : k ≤ m) : HasSineGap (F.submatrix id (Fin.castLE hk)) c_s :=
  h.submatrix_of_strictMono fun _ _ hab ↦ hab

/-- Under `HasSineGap F c_s`, `‖P_{V_i}(f_i)‖ ≤ √(1 - c_s^2) * ‖f_i‖`. -/
theorem HasSineGap.norm_starProjection_col_le {N m : ℕ} {F : Matrix (Fin N) (Fin m) ℝ}
    {c_s : ℝ} (h : HasSineGap F c_s) (i : Fin m) :
    ‖(colSpanPrefix F i).starProjection (WithLp.toLp 2 (F.col i))‖ ≤
      Real.sqrt (1 - c_s ^ 2) * ‖WithLp.toLp 2 (F.col i)‖ := by
  have h1c : 0 ≤ 1 - c_s ^ 2 := by nlinarith [h.1, h.2.1]
  refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
  rw [mul_pow, Real.sq_sqrt h1c]
  have hpyth := norm_sq_col_eq_norm_sq_starProjection_add_norm_sq_qrOrthComponent F i
  have hgap_sq := pow_le_pow_left₀ (mul_nonneg h.1.le (norm_nonneg _)) (h.2.2.2 i) 2
  nlinarith

/-- **Cosine inner-product bound from `HasSineGap`**: for `k < i`,
`|⟪WithLp.toLp 2 (F.col i), WithLp.toLp 2 (F.col k)⟫_ℝ| ≤ √(1 - c_s^2) * ‖f_i‖ * ‖f_k‖`. -/
theorem abs_inner_le_sqrt_one_sub_sq_of_hasSineGap {N m : ℕ} {F : Matrix (Fin N) (Fin m) ℝ}
    {c_s : ℝ} (h : HasSineGap F c_s) {k i : Fin m} (hki : k < i) :
    |⟪WithLp.toLp 2 (F.col i), WithLp.toLp 2 (F.col k)⟫_ℝ| ≤
      Real.sqrt (1 - c_s ^ 2) * ‖WithLp.toLp 2 (F.col i)‖ * ‖WithLp.toLp 2 (F.col k)‖ := by
  let p := (colSpanPrefix F i).starProjection (WithLp.toLp 2 (F.col i))
  have hsplit : WithLp.toLp 2 (F.col i) = qrOrthComponent F i + p := by
    rw [qrOrthComponent_def]; abel
  conv_lhs => rw [hsplit, inner_add_left, qrOrthComponent_inner_col_eq_zero F hki, zero_add]
  exact (abs_real_inner_le_norm p _).trans
    (mul_le_mul_of_nonneg_right (h.norm_starProjection_col_le i) (norm_nonneg _))

end SineGap

/-! ### 2. Thin QR diagonal/entry bounds and Pollock–Rebholz `R⁻¹` bounds -/

section ThinQRAndInverseBounds

/-- `HasSineGap F c_s` implies `Function.Injective F.mulVec`. -/
theorem HasSineGap.mulVec_injective {N m : ℕ} {F : Matrix (Fin N) (Fin m) ℝ} {c_s : ℝ}
    (h : HasSineGap F c_s) : Function.Injective F.mulVec := by
  classical
  refine (injective_iff_map_eq_zero F.mulVecLin).mpr fun x hx ↦ ?_
  by_contra hx0
  let s : Finset (Fin m) := Finset.univ.filter fun j ↦ x j ≠ 0
  have hs : s.Nonempty := let ⟨j, hj⟩ := Function.ne_iff.mp hx0
    ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩⟩
  let i : Fin m := s.max' hs
  have hxi : x i ≠ 0 := (Finset.mem_filter.mp (s.max'_mem hs)).2
  have hgt : ∀ j : Fin m, i < j → x j = 0 := fun j hij ↦ by
    by_contra hj0
    exact hij.not_ge (s.le_max' j (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj0⟩))
  have hFx : ∑ j : Fin m, x j • WithLp.toLp 2 (F.col j) = 0 :=
    WithLp.ofLp_injective 2 <| by
      ext a
      simpa [mulVec, dotProduct, Matrix.col_apply, Finset.sum_apply, mul_comm] using congrFun hx a
  let u := ∑ j ∈ Finset.univ.filter (· < i), x j • WithLp.toLp 2 (F.col j)
  have hu_mem : u ∈ colSpanPrefix F i := Submodule.sum_mem _ fun j hj ↦
    Submodule.smul_mem _ _ (mem_colSpanPrefix_of_lt F (Finset.mem_filter.mp hj).2)
  have hsplit : ∑ j : Fin m, x j • WithLp.toLp 2 (F.col j) =
      u + x i • WithLp.toLp 2 (F.col i) := by
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.filter (· ≤ i)))]
    · have hfilt : Finset.univ.filter (· ≤ i) = insert i (Finset.univ.filter (· < i)) := by
        ext j; simp [le_iff_eq_or_lt]
      rw [hfilt, Finset.sum_insert (by simp), add_comm]
    · intro j _ hj
      simp [hgt j (lt_of_not_ge fun hle ↦ hj (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hle⟩))]
  have hcol_eq : WithLp.toLp 2 (F.col i) = (-(x i)⁻¹) • u := by
    have hsmul : x i • WithLp.toLp 2 (F.col i) = -u := eq_neg_of_add_eq_zero_right (hsplit ▸ hFx)
    rw [← one_smul ℝ (WithLp.toLp 2 (F.col i)), ← inv_mul_cancel₀ hxi, mul_smul, hsmul,
      smul_neg, neg_smul]
  have horth0 : qrOrthComponent F i = 0 := by
    rw [qrOrthComponent_def, Submodule.starProjection_eq_self_iff.mpr
      (hcol_eq ▸ Submodule.smul_mem _ _ hu_mem), sub_self]
  have hpos : 0 < ‖qrOrthComponent F i‖ :=
    lt_of_lt_of_le (mul_pos h.1 (h.norm_col_pos i)) (h.2.2.2 i)
  rw [horth0, norm_zero] at hpos; exact hpos.false

/-- `HasSineGap F c_s` implies full column rank `F.rank = m`. -/
theorem HasSineGap.rank_eq {N m : ℕ} {F : Matrix (Fin N) (Fin m) ℝ} {c_s : ℝ}
    (h : HasSineGap F c_s) : F.rank = m := by
  rw [← Matrix.finrank_range_mulVecLin, LinearMap.finrank_range_of_inj h.mulVec_injective,
    Module.finrank_fintype_fun_eq_card, Fintype.card_fin]

/-- `HasSineGap F c_s` implies `m ≤ N`. -/
theorem HasSineGap.le_height {N m : ℕ} {F : Matrix (Fin N) (Fin m) ℝ} {c_s : ℝ}
    (h : HasSineGap F c_s) : m ≤ N :=
  h.rank_eq ▸ (F.rank_le_card_height.trans_eq (Fintype.card_fin N))

/-- When `0 < m`, `HasSineGap F c_s` implies `0 < N`. -/
theorem HasSineGap.height_pos {N m : ℕ} {F : Matrix (Fin N) (Fin m) ℝ} {c_s : ℝ}
    (h : HasSineGap F c_s) (hm : 0 < m) : 0 < N := lt_of_lt_of_le hm h.le_height

/-- Every matrix satisfying `HasSineGap F c_s` admits a positive-diagonal thin QR factorization. -/
theorem HasSineGap.exists_thin_qr {N m : ℕ} {F : Matrix (Fin N) (Fin m) ℝ} {c_s : ℝ}
    (h : HasSineGap F c_s) :
    ∃ (Q : Matrix (Fin N) (Fin m) ℝ) (R : Matrix (Fin m) (Fin m) ℝ),
      Q.IsUnitaryCols ∧ R.IsUpperTriangular ∧ (∀ j : Fin m, 0 < R j j) ∧ F = Q * R := by
  obtain ⟨Q, R, hQ, hR, -, hF, hpos⟩ := exists_thin_qr_factorization h.le_height F
  exact ⟨Q, R, hQ, hR, hpos h.rank_eq, hF⟩

private lemma inner_unitaryCols {N m : ℕ} {Q : Matrix (Fin N) (Fin m) ℝ}
    (hQ : Q.IsUnitaryCols) (a b : Fin m) :
    ⟪WithLp.toLp 2 (Q.col a), WithLp.toLp 2 (Q.col b)⟫_ℝ = if a = b then 1 else 0 := by
  rw [EuclideanSpace.inner_toLp_toLp]
  simpa [dotProduct, Matrix.mul_apply, Matrix.col_apply, Matrix.one_apply, mul_comm] using
    congrFun (congrFun (isUnitaryCols_iff.mp hQ) a) b

private lemma norm_unitaryCols_col {N m : ℕ} {Q : Matrix (Fin N) (Fin m) ℝ}
    (hQ : Q.IsUnitaryCols) (i : Fin m) : ‖WithLp.toLp 2 (Q.col i)‖ = 1 := by
  have hsq : ‖WithLp.toLp 2 (Q.col i)‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq, inner_unitaryCols hQ i i]; simp
  nlinarith [norm_nonneg (WithLp.toLp 2 (Q.col i))]

private lemma col_eq_sum_lt_add_diag {N m : ℕ} {F Q : Matrix (Fin N) (Fin m) ℝ}
    {R : Matrix (Fin m) (Fin m) ℝ} (hR : R.IsUpperTriangular) (hF : F = Q * R) (j : Fin m) :
    WithLp.toLp 2 (F.col j) =
      (∑ k ∈ Finset.univ.filter (· < j), R k j • WithLp.toLp 2 (Q.col k)) +
        R j j • WithLp.toLp 2 (Q.col j) := by
  have hcol : WithLp.toLp 2 (F.col j) = ∑ k : Fin m, R k j • WithLp.toLp 2 (Q.col k) :=
    WithLp.ofLp_injective 2 <| by
      ext a
      simpa [Matrix.col_apply, Matrix.mul_apply, Finset.sum_apply, mul_comm] using
        congrFun (congrFun hF a) j
  rw [hcol, ← Finset.sum_subset (Finset.subset_univ (Finset.univ.filter (· ≤ j)))]
  · have hfilt : Finset.univ.filter (· ≤ j) = insert j (Finset.univ.filter (· < j)) := by
      ext k; simp [le_iff_eq_or_lt]
    rw [hfilt, Finset.sum_insert (by simp), add_comm]
  · intro k _ hk
    simp [hR (lt_of_not_ge fun hle ↦ hk (Finset.mem_filter.mpr ⟨Finset.mem_univ k, hle⟩))]

private lemma col_mem_span_unitaryCols_prefix {N m : ℕ} {F Q : Matrix (Fin N) (Fin m) ℝ}
    {R : Matrix (Fin m) (Fin m) ℝ} (hR : R.IsUpperTriangular) (hF : F = Q * R)
    {j i : Fin m} (hji : j < i) :
    WithLp.toLp 2 (F.col j) ∈ Submodule.span ℝ {v : EuclideanSpace ℝ (Fin N) |
      ∃ k : Fin m, k < i ∧ v = WithLp.toLp 2 (Q.col k)} := by
  rw [col_eq_sum_lt_add_diag hR hF j]
  refine Submodule.add_mem _ (Submodule.sum_mem _ fun k hk ↦ Submodule.smul_mem _ _ ?_)
    (Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, hji, rfl⟩))
  exact Submodule.subset_span ⟨k, lt_trans (Finset.mem_filter.mp hk).2 hji, rfl⟩

private lemma unitaryCols_col_mem_colSpanPrefix_succ {N m : ℕ} {F Q : Matrix (Fin N) (Fin m) ℝ}
    {R : Matrix (Fin m) (Fin m) ℝ} (hR : R.IsUpperTriangular) (hRpos : ∀ j, 0 < R j j)
    (hF : F = Q * R) :
    ∀ (n : ℕ) (hn : n < m), WithLp.toLp 2 (Q.col ⟨n, hn⟩) ∈
      Submodule.span ℝ {v : EuclideanSpace ℝ (Fin N) |
        ∃ j : Fin m, j ≤ ⟨n, hn⟩ ∧ v = WithLp.toLp 2 (F.col j)} := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro hn
    let S := Submodule.span ℝ {v : EuclideanSpace ℝ (Fin N) |
      ∃ j : Fin m, j ≤ ⟨n, hn⟩ ∧ v = WithLp.toLp 2 (F.col j)}
    have hsum_mem :
        ∑ k ∈ Finset.univ.filter (· < ⟨n, hn⟩), R k ⟨n, hn⟩ • WithLp.toLp 2 (Q.col k) ∈ S := by
      refine Submodule.sum_mem _ fun k hk ↦ Submodule.smul_mem _ _ ?_
      have hkn : (k : ℕ) < n := Fin.lt_def.mp (Finset.mem_filter.mp hk).2
      exact Submodule.span_mono (fun v hv ↦ by
        rcases hv with ⟨j, hjk, rfl⟩; exact ⟨j, hjk.trans (Fin.le_def.mpr hkn.le), rfl⟩)
        (ih k.val hkn k.isLt)
    have hr_mem : R ⟨n, hn⟩ ⟨n, hn⟩ • WithLp.toLp 2 (Q.col ⟨n, hn⟩) ∈ S := by
      rw [show R ⟨n, hn⟩ ⟨n, hn⟩ • WithLp.toLp 2 (Q.col ⟨n, hn⟩) =
          WithLp.toLp 2 (F.col ⟨n, hn⟩) -
            ∑ k ∈ Finset.univ.filter (· < ⟨n, hn⟩), R k ⟨n, hn⟩ • WithLp.toLp 2 (Q.col k) from by
        rw [col_eq_sum_lt_add_diag hR hF ⟨n, hn⟩]; abel]
      exact Submodule.sub_mem _ (Submodule.subset_span ⟨⟨n, hn⟩, le_rfl, rfl⟩) hsum_mem
    simpa [smul_smul, inv_mul_cancel₀ (hRpos ⟨n, hn⟩).ne', one_smul] using
      Submodule.smul_mem S (R ⟨n, hn⟩ ⟨n, hn⟩)⁻¹ hr_mem

/-- Under positive-diagonal thin QR `F = Q * R`, `colSpanPrefix F i` equals the span of the
first `i` columns of `Q`. -/
theorem colSpanPrefix_eq_span_unitaryCols {N m : ℕ} {F Q : Matrix (Fin N) (Fin m) ℝ}
    {R : Matrix (Fin m) (Fin m) ℝ} (hR : R.IsUpperTriangular) (hRpos : ∀ j, 0 < R j j)
    (hF : F = Q * R) (i : Fin m) :
    colSpanPrefix F i = Submodule.span ℝ {v : EuclideanSpace ℝ (Fin N) |
      ∃ j : Fin m, j < i ∧ v = WithLp.toLp 2 (Q.col j)} := by
  refine le_antisymm (Submodule.span_le.mpr ?_) (Submodule.span_le.mpr ?_)
  · rintro v ⟨j, hji, rfl⟩; exact col_mem_span_unitaryCols_prefix hR hF hji
  · rintro v ⟨j, hji, rfl⟩
    exact Submodule.span_mono (fun w hw ↦ by
      rcases hw with ⟨l, hlj, rfl⟩; exact ⟨l, lt_of_le_of_lt hlj hji, rfl⟩)
      (unitaryCols_col_mem_colSpanPrefix_succ hR hRpos hF j.val j.isLt)

private lemma starProjection_col_of_thin_qr {N m : ℕ} {F Q : Matrix (Fin N) (Fin m) ℝ}
    {R : Matrix (Fin m) (Fin m) ℝ} (hQ : Q.IsUnitaryCols) (hR : R.IsUpperTriangular)
    (hRpos : ∀ j, 0 < R j j) (hF : F = Q * R) (i : Fin m) :
    (colSpanPrefix F i).starProjection (WithLp.toLp 2 (F.col i)) =
      ∑ k ∈ Finset.univ.filter (· < i), R k i • WithLp.toLp 2 (Q.col k) := by
  let u := ∑ k ∈ Finset.univ.filter (· < i), R k i • WithLp.toLp 2 (Q.col k)
  have hu_mem : u ∈ colSpanPrefix F i := by
    rw [colSpanPrefix_eq_span_unitaryCols hR hRpos hF i]
    exact Submodule.sum_mem _ fun k hk ↦
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, (Finset.mem_filter.mp hk).2, rfl⟩)
  have hz_orth : R i i • WithLp.toLp 2 (Q.col i) ∈ (colSpanPrefix F i)ᗮ := by
    rw [colSpanPrefix_eq_span_unitaryCols hR hRpos hF i, Submodule.mem_orthogonal]
    intro w hw
    induction hw using Submodule.span_induction with
    | mem x hx =>
      rcases hx with ⟨k, hki, rfl⟩
      rw [inner_smul_right, inner_unitaryCols hQ k i,
        ite_eq_right_iff.mpr (fun h ↦ absurd h hki.ne), mul_zero]
    | zero => simp
    | add x y _ _ hx hy => rw [inner_add_left, hx, hy, add_zero]
    | smul a x _ hx => rw [inner_smul_left, hx, mul_zero]
  exact Submodule.eq_starProjection_of_mem_orthogonal' hu_mem hz_orth
    (col_eq_sum_lt_add_diag hR hF i)

/-- In a positive-diagonal thin QR factorization `F = Q * R`, `R i i = ‖qrOrthComponent F i‖`. -/
theorem thin_qr_diag_eq_norm_qrOrthComponent {N m : ℕ} {F Q : Matrix (Fin N) (Fin m) ℝ}
    {R : Matrix (Fin m) (Fin m) ℝ} (hQ : Q.IsUnitaryCols) (hR : R.IsUpperTriangular)
    (hRpos : ∀ j, 0 < R j j) (hF : F = Q * R) (i : Fin m) :
    R i i = ‖qrOrthComponent F i‖ := by
  have horth : qrOrthComponent F i = R i i • WithLp.toLp 2 (Q.col i) := by
    rw [qrOrthComponent_def, starProjection_col_of_thin_qr hQ hR hRpos hF i,
      col_eq_sum_lt_add_diag hR hF i, add_sub_cancel_left]
  rw [horth, norm_smul, norm_unitaryCols_col hQ i, mul_one, Real.norm_of_nonneg (hRpos i).le]

/-- At index value `0`, `R i i = ‖WithLp.toLp 2 (F.col i)‖` in positive-diagonal thin QR. -/
theorem thin_qr_diag_zero_eq_norm_col {N m : ℕ} {F Q : Matrix (Fin N) (Fin m) ℝ}
    {R : Matrix (Fin m) (Fin m) ℝ} (hQ : Q.IsUnitaryCols) (hR : R.IsUpperTriangular)
    (hRpos : ∀ j, 0 < R j j) (hF : F = Q * R) {i : Fin m} (hi : (i : ℕ) = 0) :
    R i i = ‖WithLp.toLp 2 (F.col i)‖ := by
  rw [thin_qr_diag_eq_norm_qrOrthComponent hQ hR hRpos hF i,
    qrOrthComponent_eq_col_of_val_eq_zero F hi]

/-- At `(0 : Fin m)`, `R 0 0 = ‖WithLp.toLp 2 (F.col 0)‖` in positive-diagonal thin QR. -/
theorem thin_qr_diag_zero_eq_norm_col_fin {N m : ℕ} [NeZero m] {F Q : Matrix (Fin N) (Fin m) ℝ}
    {R : Matrix (Fin m) (Fin m) ℝ} (hQ : Q.IsUnitaryCols) (hR : R.IsUpperTriangular)
    (hRpos : ∀ j, 0 < R j j) (hF : F = Q * R) :
    R 0 0 = ‖WithLp.toLp 2 (F.col 0)‖ :=
  thin_qr_diag_zero_eq_norm_col hQ hR hRpos hF (by simp)

/-- Under `HasSineGap F c_s`, `c_s * ‖WithLp.toLp 2 (F.col i)‖ ≤ R i i`. -/
theorem le_thin_qr_diag_of_hasSineGap {N m : ℕ} {F Q : Matrix (Fin N) (Fin m) ℝ}
    {R : Matrix (Fin m) (Fin m) ℝ} {c_s : ℝ} (h : HasSineGap F c_s)
    (hQ : Q.IsUnitaryCols) (hR : R.IsUpperTriangular) (hRpos : ∀ j, 0 < R j j)
    (hF : F = Q * R) (i : Fin m) : c_s * ‖WithLp.toLp 2 (F.col i)‖ ≤ R i i := by
  rw [thin_qr_diag_eq_norm_qrOrthComponent hQ hR hRpos hF i]; exact h.2.2.2 i

/-- Under `HasSineGap F c_s`, for `i < j`, `|R i j| ≤ √(1 - c_s^2) * ‖WithLp.toLp 2 (F.col j)‖`. -/
theorem abs_thin_qr_entry_le_of_hasSineGap {N m : ℕ} {F Q : Matrix (Fin N) (Fin m) ℝ}
    {R : Matrix (Fin m) (Fin m) ℝ} {c_s : ℝ} (h : HasSineGap F c_s)
    (hQ : Q.IsUnitaryCols) (hR : R.IsUpperTriangular) (hRpos : ∀ j, 0 < R j j)
    (hF : F = Q * R) {i j : Fin m} (hij : i < j) :
    |R i j| ≤ Real.sqrt (1 - c_s ^ 2) * ‖WithLp.toLp 2 (F.col j)‖ := by
  let p := (colSpanPrefix F j).starProjection (WithLp.toLp 2 (F.col j))
  have hinner : ⟪WithLp.toLp 2 (Q.col i), p⟫_ℝ = R i j := by
    rw [show p = ∑ k ∈ Finset.univ.filter (· < j), R k j • WithLp.toLp 2 (Q.col k) from
      starProjection_col_of_thin_qr hQ hR hRpos hF j, inner_sum, Finset.sum_eq_single i]
    · rw [inner_smul_right, inner_unitaryCols hQ i i, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h),
        mul_one]
    · intro k _ hki
      rw [inner_smul_right, inner_unitaryCols hQ i k,
        ite_eq_right_iff.mpr (fun heq ↦ absurd heq.symm hki), mul_zero]
    · exact fun hi_not ↦ absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hij⟩) hi_not
  calc |R i j| = |⟪WithLp.toLp 2 (Q.col i), p⟫_ℝ| := by rw [hinner]
    _ ≤ ‖WithLp.toLp 2 (Q.col i)‖ * ‖p‖ := abs_real_inner_le_norm _ _
    _ = ‖p‖ := by rw [norm_unitaryCols_col hQ i, one_mul]
    _ ≤ Real.sqrt (1 - c_s ^ 2) * ‖WithLp.toLp 2 (F.col j)‖ := h.norm_starProjection_col_le j

/-- Every upper-triangular real matrix with strictly positive diagonal entries is a unit. -/
theorem isUnit_of_isUpperTriangular_pos_diag {m : ℕ} {R : Matrix (Fin m) (Fin m) ℝ}
    (hR : R.IsUpperTriangular) (hRpos : ∀ i, 0 < R i i) : IsUnit R := by
  rw [isUnit_iff_isUnit_det, det_of_isUpperTriangular hR, isUnit_iff_ne_zero]
  exact Finset.prod_ne_zero_iff.mpr fun i _ ↦ (hRpos i).ne'

/-- Diagonal entries of `R⁻¹` for positive-diagonal upper-triangular `R` equal `(R i i)⁻¹`. -/
theorem inv_upperTriangular_diag_eq {m : ℕ} {R : Matrix (Fin m) (Fin m) ℝ}
    (hR : R.IsUpperTriangular) (hRpos : ∀ i, 0 < R i i) (i : Fin m) :
    R⁻¹ i i = (R i i)⁻¹ := by
  let _ : Invertible R := invertibleOfIsUnitDet R
    ((isUnit_iff_isUnit_det R).mp (isUnit_of_isUpperTriangular_pos_diag hR hRpos))
  exact (inv_eq_of_mul_eq_one_left (inv_apply_diag_mul_of_isUpperTriangular hR i)).symm

section InvUpperColBoundDef
attribute [local instance 10] Classical.propDecidable

/-- Pollock–Rebholz column norm-square bound `b_j` for column `j` of `R⁻¹`. -/
noncomputable def invUpperColBound {N m : ℕ} (F : Matrix (Fin N) (Fin m) ℝ)
    (c_s : ℝ) (j : Fin m) : ℝ :=
  if (j : ℕ) = 0 then 1 / ‖WithLp.toLp 2 (F.col j)‖ ^ 2
  else
    let c_t := Real.sqrt (1 - c_s ^ 2)
    c_s⁻¹ ^ 2 *
      (c_t ^ 2 * (c_t + c_s) ^ (2 * ((j : ℕ) - 1)) /
          (‖WithLp.toLp 2 (F.col ⟨0, j.pos⟩)‖ ^ 2 * c_s ^ (2 * ((j : ℕ) - 1))) +
        (∑ i ∈ Finset.Ico 1 (j : ℕ), if hi : i < m then
          c_t ^ 2 * (c_t + c_s) ^ (2 * ((j : ℕ) - i - 1)) /
            (‖WithLp.toLp 2 (F.col ⟨i, hi⟩)‖ ^ 2 * c_s ^ (2 * ((j : ℕ) - i))) else 0) +
        1 / ‖WithLp.toLp 2 (F.col j)‖ ^ 2)

/-- Definitional expansion of `Matrix.invUpperColBound`. -/
theorem invUpperColBound_def {N m : ℕ} (F : Matrix (Fin N) (Fin m) ℝ) (c_s : ℝ) (j : Fin m) :
    invUpperColBound F c_s j =
      if (j : ℕ) = 0 then 1 / ‖WithLp.toLp 2 (F.col j)‖ ^ 2
      else
        let c_t := Real.sqrt (1 - c_s ^ 2)
        c_s⁻¹ ^ 2 *
          (c_t ^ 2 * (c_t + c_s) ^ (2 * ((j : ℕ) - 1)) /
              (‖WithLp.toLp 2 (F.col ⟨0, j.pos⟩)‖ ^ 2 * c_s ^ (2 * ((j : ℕ) - 1))) +
            (∑ i ∈ Finset.Ico 1 (j : ℕ), if hi : i < m then
              c_t ^ 2 * (c_t + c_s) ^ (2 * ((j : ℕ) - i - 1)) /
                (‖WithLp.toLp 2 (F.col ⟨i, hi⟩)‖ ^ 2 * c_s ^ (2 * ((j : ℕ) - i))) else 0) +
            1 / ‖WithLp.toLp 2 (F.col j)‖ ^ 2) := rfl

end InvUpperColBoundDef

/-- Value of `Matrix.invUpperColBound` when `(j : ℕ) = 0`. -/
theorem invUpperColBound_zero {N m : ℕ} (F : Matrix (Fin N) (Fin m) ℝ) (c_s : ℝ)
    {j : Fin m} (hj : (j : ℕ) = 0) :
    invUpperColBound F c_s j = 1 / ‖WithLp.toLp 2 (F.col j)‖ ^ 2 := by
  rw [invUpperColBound_def, ite_eq_left_iff.mpr fun h ↦ absurd hj h]

/-- Value of `Matrix.invUpperColBound` at `(0 : Fin m)`. -/
@[simp, grind =] theorem invUpperColBound_zero_fin {N m : ℕ} [NeZero m]
    (F : Matrix (Fin N) (Fin m) ℝ) (c_s : ℝ) :
    invUpperColBound F c_s 0 = 1 / ‖WithLp.toLp 2 (F.col 0)‖ ^ 2 :=
  invUpperColBound_zero F c_s (by simp)

/-- Formula for `Matrix.invUpperColBound` when `0 < (j : ℕ)`. -/
theorem invUpperColBound_of_pos {N m : ℕ} (F : Matrix (Fin N) (Fin m) ℝ) (c_s : ℝ)
    {j : Fin m} (hj : 0 < (j : ℕ)) :
    let c_t := Real.sqrt (1 - c_s ^ 2)
    invUpperColBound F c_s j =
      c_s⁻¹ ^ 2 *
        (c_t ^ 2 * (c_t + c_s) ^ (2 * ((j : ℕ) - 1)) /
            (‖WithLp.toLp 2 (F.col ⟨0, j.pos⟩)‖ ^ 2 * c_s ^ (2 * ((j : ℕ) - 1))) +
          (∑ i ∈ Finset.Ico 1 (j : ℕ), if hi : i < m then
            c_t ^ 2 * (c_t + c_s) ^ (2 * ((j : ℕ) - i - 1)) /
              (‖WithLp.toLp 2 (F.col ⟨i, hi⟩)‖ ^ 2 * c_s ^ (2 * ((j : ℕ) - i))) else 0) +
          1 / ‖WithLp.toLp 2 (F.col j)‖ ^ 2) := by
  rw [invUpperColBound_def, ite_eq_right_iff.mpr fun h ↦ absurd h hj.ne']

/-- Value of `Matrix.invUpperColBound` when `(j : ℕ) = 1`. -/
theorem invUpperColBound_one {N m : ℕ} (F : Matrix (Fin N) (Fin m) ℝ) (c_s : ℝ)
    {j : Fin m} (hj : (j : ℕ) = 1) :
    invUpperColBound F c_s j =
      c_s⁻¹ ^ 2 *
        (Real.sqrt (1 - c_s ^ 2) ^ 2 / ‖WithLp.toLp 2 (F.col ⟨0, j.pos⟩)‖ ^ 2 +
          1 / ‖WithLp.toLp 2 (F.col j)‖ ^ 2) := by
  rw [invUpperColBound_of_pos F c_s (by omega)]; simp [hj]

/-- `Matrix.invUpperColBound` is unconditionally nonnegative. -/
theorem invUpperColBound_nonneg {N m : ℕ} (F : Matrix (Fin N) (Fin m) ℝ) (c_s : ℝ) (j : Fin m) :
    0 ≤ invUpperColBound F c_s j := by
  have hpow : ∀ (x : ℝ) (k : ℕ), 0 ≤ x ^ (2 * k) := fun x k ↦
    (pow_mul x 2 k).symm ▸ pow_nonneg (sq_nonneg x) k
  rw [invUpperColBound_def]; split_ifs
  · positivity
  · refine mul_nonneg (sq_nonneg _) (add_nonneg (add_nonneg ?_ ?_) (by positivity))
    · exact div_nonneg (mul_nonneg (sq_nonneg _) (hpow _ _)) (mul_nonneg (sq_nonneg _) (hpow _ _))
    · refine Finset.sum_nonneg fun i _ ↦ ?_; split_ifs
      · exact div_nonneg (mul_nonneg (sq_nonneg _) (hpow _ _)) (mul_nonneg (sq_nonneg _) (hpow _ _))
      · exact le_rfl

/-- Prefix extraction `Fin.castLE hk` preserves `Matrix.invUpperColBound`. -/
theorem invUpperColBound_castLE {N m k : ℕ} (F : Matrix (Fin N) (Fin m) ℝ) (hk : k ≤ m)
    (c_s : ℝ) (j : Fin k) :
    invUpperColBound (F.submatrix id (Fin.castLE hk)) c_s j =
      invUpperColBound F c_s (j.castLE hk) := by
  by_cases hj : (j : ℕ) = 0
  · rw [invUpperColBound_zero _ c_s hj, invUpperColBound_zero _ c_s (by simpa using hj)]; rfl
  · have hj_pos := Nat.pos_of_ne_zero hj
    rw [invUpperColBound_of_pos _ c_s hj_pos, invUpperColBound_of_pos _ c_s (by simpa using hj_pos)]
    have hsum :
        (∑ i ∈ Finset.Ico 1 (j : ℕ), if hi : i < k then
            Real.sqrt (1 - c_s ^ 2) ^ 2 *
              (Real.sqrt (1 - c_s ^ 2) + c_s) ^ (2 * ((j : ℕ) - i - 1)) /
              (‖WithLp.toLp 2 ((F.submatrix id (Fin.castLE hk)).col ⟨i, hi⟩)‖ ^ 2 *
                c_s ^ (2 * ((j : ℕ) - i))) else 0) =
        (∑ i ∈ Finset.Ico 1 ((j.castLE hk : Fin m) : ℕ), if hi : i < m then
            Real.sqrt (1 - c_s ^ 2) ^ 2 *
              (Real.sqrt (1 - c_s ^ 2) + c_s) ^ (2 * (((j.castLE hk : Fin m) : ℕ) - i - 1)) /
              (‖WithLp.toLp 2 (F.col ⟨i, hi⟩)‖ ^ 2 *
                c_s ^ (2 * (((j.castLE hk : Fin m) : ℕ) - i))) else 0) :=
      Finset.sum_congr (by simp) fun i hi ↦ by
        have hik : i < k := lt_trans (Finset.mem_Ico.mp hi).2 j.isLt
        simp only [hik, lt_of_lt_of_le hik hk, ↓reduceDIte, Fin.val_castLE]; rfl
    simp only [Fin.val_castLE]; rw [hsum]; rfl

private lemma one_add_sum_range_ratio {a b : ℝ} (hb : b ≠ 0) (n : ℕ) :
    1 + ∑ l ∈ Finset.range n, (a / b) * ((a + b) / b) ^ l = ((a + b) / b) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ← add_assoc, ih, pow_succ']
    have h1 : 1 + a / b = (a + b) / b := by field_simp; ring
    rw [← h1]; ring

private lemma abs_inv_le_ratio_mul_sum_Ico {N m : ℕ} {F Q : Matrix (Fin N) (Fin m) ℝ}
    {R : Matrix (Fin m) (Fin m) ℝ} {c_s : ℝ} (h : HasSineGap F c_s)
    (hQ : Q.IsUnitaryCols) (hR : R.IsUpperTriangular) (hRpos : ∀ i, 0 < R i i)
    (hF : F = Q * R) {i j : Fin m} (hij : i < j) :
    |R⁻¹ i j| ≤ (Real.sqrt (1 - c_s ^ 2) / c_s) *
      ∑ k ∈ Finset.Ico (i : ℕ) (j : ℕ), if hk : k < m then |R⁻¹ i ⟨k, hk⟩| else 0 := by
  have hdet : IsUnit R.det :=
    (isUnit_iff_isUnit_det R).mp (isUnit_of_isUpperTriangular_pos_diag hR hRpos)
  let _ : Invertible R := invertibleOfIsUnitDet R hdet
  have hRinv_tri : R⁻¹.IsUpperTriangular := blockTriangular_inv_of_blockTriangular hR
  have hsum_eq : ∑ k ∈ Finset.univ.filter (fun k : Fin m ↦ i ≤ k ∧ k ≤ j), R⁻¹ i k * R k j = 0 := by
    rw [Finset.sum_subset (Finset.subset_univ _)]
    · simpa [Matrix.mul_apply, hij.ne] using congrFun (congrFun (nonsing_inv_mul R hdet) i) j
    · intro k _ hk
      rcases not_and_or.mp (fun hle ↦ hk (Finset.mem_filter.mpr ⟨Finset.mem_univ k, hle⟩)) with
        hlt | hgt
      · rw [hRinv_tri (lt_of_not_ge hlt), zero_mul]
      · rw [hR (lt_of_not_ge hgt), mul_zero]
  have hsplit : Finset.univ.filter (fun k : Fin m ↦ i ≤ k ∧ k ≤ j) =
      insert j (Finset.univ.filter (fun k : Fin m ↦ i ≤ k ∧ k < j)) := by
    ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
    exact ⟨fun ⟨hik, hkj⟩ ↦ (hkj.lt_or_eq).elim (fun hlt ↦ Or.inr ⟨hik, hlt⟩) Or.inl,
      fun hk ↦ hk.elim (fun heq ↦ ⟨heq ▸ hij.le, heq.le⟩) fun ⟨hik, hlt⟩ ↦ ⟨hik, hlt.le⟩⟩
  rw [hsplit, Finset.sum_insert (by simp)] at hsum_eq
  have hdiag_eq := eq_neg_of_add_eq_zero_left hsum_eq
  have hsum_ico : ∑ k ∈ Finset.univ.filter (fun k : Fin m ↦ i ≤ k ∧ k < j), |R⁻¹ i k| =
      ∑ k ∈ Finset.Ico (i : ℕ) (j : ℕ), if hk : k < m then |R⁻¹ i ⟨k, hk⟩| else 0 := by
    rw [Finset.sum_filter]
    have h1 : (∑ a : Fin m, if i ≤ a ∧ a < j then |R⁻¹ i a| else 0) =
        ∑ k ∈ Finset.range m, if hk : k < m then
          (if (i : ℕ) ≤ k ∧ k < (j : ℕ) then |R⁻¹ i ⟨k, hk⟩| else 0) else 0 := by
      rw [← Fin.sum_univ_eq_sum_range (fun k ↦ if hk : k < m then
        (if (i : ℕ) ≤ k ∧ k < (j : ℕ) then |R⁻¹ i ⟨k, hk⟩| else 0) else 0) m]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      simp only [a.isLt, ↓reduceDIte, Fin.le_def, Fin.lt_def]
    rw [h1, ← Finset.sum_subset (s₁ := Finset.Ico (i : ℕ) (j : ℕ)) (s₂ := Finset.range m)
        (fun k hk ↦ Finset.mem_range.mpr (lt_trans (Finset.mem_Ico.mp hk).2 j.isLt))]
    · refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hik := Finset.mem_Ico.mp hk
      have hkm : k < m := lt_trans hik.2 j.isLt
      simp only [hkm, ↓reduceDIte, hik.1, hik.2, and_self, ↓reduceIte]
    · intro k _ hnot
      by_cases hkm : k < m
      · simp only [hkm, ↓reduceDIte]
        rw [ite_eq_right_iff]; intro h; exact absurd (Finset.mem_Ico.mpr h) hnot
      · simp only [hkm, ↓reduceDIte]
  have hnum_le : |R⁻¹ i j| * R j j ≤ (Real.sqrt (1 - c_s ^ 2) * ‖WithLp.toLp 2 (F.col j)‖) *
      ∑ k ∈ Finset.Ico (i : ℕ) (j : ℕ), if hk : k < m then |R⁻¹ i ⟨k, hk⟩| else 0 := by
    rw [← hsum_ico]
    calc |R⁻¹ i j| * R j j = |R⁻¹ i j * R j j| := by rw [abs_mul, abs_of_pos (hRpos j)]
      _ = |∑ k ∈ Finset.univ.filter (fun k : Fin m ↦ i ≤ k ∧ k < j), R⁻¹ i k * R k j| := by
          rw [hdiag_eq, abs_neg]
      _ ≤ ∑ k ∈ Finset.univ.filter (fun k : Fin m ↦ i ≤ k ∧ k < j), |R⁻¹ i k * R k j| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ k ∈ Finset.univ.filter (fun k : Fin m ↦ i ≤ k ∧ k < j),
            |R⁻¹ i k| * (Real.sqrt (1 - c_s ^ 2) * ‖WithLp.toLp 2 (F.col j)‖) := by
          refine Finset.sum_le_sum fun k hk ↦ ?_
          rw [abs_mul]
          exact mul_le_mul_of_nonneg_left
            (abs_thin_qr_entry_le_of_hasSineGap h hQ hR hRpos hF (Finset.mem_filter.mp hk).2.2)
            (abs_nonneg _)
      _ = (Real.sqrt (1 - c_s ^ 2) * ‖WithLp.toLp 2 (F.col j)‖) *
            ∑ k ∈ Finset.univ.filter (fun k : Fin m ↦ i ≤ k ∧ k < j), |R⁻¹ i k| := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ by ring
  have hcs_fj : 0 < c_s * ‖WithLp.toLp 2 (F.col j)‖ := mul_pos h.1 (h.norm_col_pos j)
  have hle' := (le_div_iff₀ hcs_fj).mpr
    ((mul_le_mul_of_nonneg_left (le_thin_qr_diag_of_hasSineGap h hQ hR hRpos hF j)
      (abs_nonneg _)).trans hnum_le)
  have hfj_ne : ‖WithLp.toLp 2 (F.col j)‖ ≠ 0 := (h.norm_col_pos j).ne'
  refine hle'.trans_eq ?_
  rw [mul_right_comm (Real.sqrt (1 - c_s ^ 2)), mul_div_mul_right _ _ hfj_ne, mul_div_right_comm]

private lemma abs_inv_row_bound_aux {N m : ℕ} {F Q : Matrix (Fin N) (Fin m) ℝ}
    {R : Matrix (Fin m) (Fin m) ℝ} {c_s : ℝ} (h : HasSineGap F c_s)
    (hQ : Q.IsUnitaryCols) (hR : R.IsUpperTriangular) (hRpos : ∀ i, 0 < R i i)
    (hF : F = Q * R) (i : Fin m) {C : ℝ} (hdiag : |R⁻¹ i i| ≤ C) :
    ∀ (d : ℕ) (j : Fin m), (j : ℕ) - (i : ℕ) = d → i < j →
      |R⁻¹ i j| ≤ C * (Real.sqrt (1 - c_s ^ 2) *
        (Real.sqrt (1 - c_s ^ 2) + c_s) ^ (d - 1) / c_s ^ d) := by
  intro d; induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro j hdiff hij
    have hd1 : 1 ≤ d := by have := Fin.lt_def.mp hij; omega
    have hj_eq : (j : ℕ) = (i : ℕ) + d := by have := Fin.lt_def.mp hij; omega
    let g : ℕ → ℝ := fun k ↦ if hk : k < m then |R⁻¹ i ⟨k, hk⟩| else 0
    let c_t := Real.sqrt (1 - c_s ^ 2)
    have hsum_split : ∑ k ∈ Finset.Ico (i : ℕ) (j : ℕ), g k =
        |R⁻¹ i i| + ∑ l ∈ Finset.range (d - 1), g ((i : ℕ) + 1 + l) := by
      rw [Finset.sum_eq_sum_Ico_succ_bot (Fin.lt_def.mp hij) g, Finset.sum_Ico_eq_sum_range]
      simp only [g, i.isLt, ↓reduceDIte, Fin.eta]
      congr 1; rw [show (j : ℕ) - ((i : ℕ) + 1) = d - 1 by omega]
    have hterm : ∑ l ∈ Finset.range (d - 1), g ((i : ℕ) + 1 + l) ≤
        ∑ l ∈ Finset.range (d - 1), C * ((c_t / c_s) * ((c_t + c_s) / c_s) ^ l) := by
      refine Finset.sum_le_sum fun l hl ↦ ?_
      have hld := Finset.mem_range.mp hl
      have hkl_m : (i : ℕ) + 1 + l < m := by omega
      simp only [g, hkl_m, ↓reduceDIte]
      refine (ih (l + 1) (by omega) ⟨(i : ℕ) + 1 + l, hkl_m⟩ (by simp; omega)
        (Fin.lt_def.mpr (by dsimp; omega))).trans_eq ?_
      simp only [Nat.add_sub_cancel, c_t, div_pow, mul_div_assoc', ← mul_assoc]; ring
    have hsum_le : ∑ k ∈ Finset.Ico (i : ℕ) (j : ℕ), g k ≤ C * ((c_t + c_s) / c_s) ^ (d - 1) := by
      rw [hsum_split]
      calc |R⁻¹ i i| + ∑ l ∈ Finset.range (d - 1), g ((i : ℕ) + 1 + l)
          ≤ C + ∑ l ∈ Finset.range (d - 1), C * ((c_t / c_s) * ((c_t + c_s) / c_s) ^ l) :=
            add_le_add hdiag hterm
        _ = C * (1 + ∑ l ∈ Finset.range (d - 1), (c_t / c_s) * ((c_t + c_s) / c_s) ^ l) := by
            rw [← Finset.mul_sum]; ring
        _ = C * ((c_t + c_s) / c_s) ^ (d - 1) := by rw [one_add_sum_range_ratio h.1.ne' (d - 1)]
    refine (abs_inv_le_ratio_mul_sum_Ico h hQ hR hRpos hF hij).trans
      ((mul_le_mul_of_nonneg_left hsum_le (div_nonneg (Real.sqrt_nonneg _) h.1.le)).trans_eq ?_)
    have hpow_d : c_s ^ d = c_s * c_s ^ (d - 1) := by
      cases d with | zero => omega | succ n => simp [pow_succ']
    rw [div_pow, hpow_d]
    change (c_t / c_s) * (C * ((c_t + c_s) ^ (d - 1) / c_s ^ (d - 1))) =
      C * (c_t * (c_t + c_s) ^ (d - 1) / (c_s * c_s ^ (d - 1)))
    ring

/-- **Pollock–Rebholz Lemma 1.1**: entrywise bounds on `R⁻¹` for a thin QR factorization
`F = Q * R` satisfying `HasSineGap F c_s`. -/
theorem abs_inv_upperTriangular_le_of_hasSineGap {N m : ℕ} {F Q : Matrix (Fin N) (Fin m) ℝ}
    {R : Matrix (Fin m) (Fin m) ℝ} {c_s : ℝ} (h : HasSineGap F c_s)
    (hQ : Q.IsUnitaryCols) (hR : R.IsUpperTriangular) (hRpos : ∀ i, 0 < R i i)
    (hF : F = Q * R) :
    let c_t := Real.sqrt (1 - c_s ^ 2)
    (∀ i : Fin m, (i : ℕ) = 0 → R⁻¹ i i = 1 / ‖WithLp.toLp 2 (F.col i)‖) ∧
    (∀ i j : Fin m, (i : ℕ) = 0 → 1 ≤ (j : ℕ) →
      |R⁻¹ i j| ≤ c_t * (c_t + c_s) ^ ((j : ℕ) - 1) /
        (‖WithLp.toLp 2 (F.col i)‖ * c_s ^ (j : ℕ))) ∧
    (∀ i : Fin m, 1 ≤ (i : ℕ) →
      0 < R⁻¹ i i ∧ R⁻¹ i i ≤ 1 / (‖WithLp.toLp 2 (F.col i)‖ * c_s)) ∧
    (∀ i j : Fin m, 1 ≤ (i : ℕ) → i < j →
      |R⁻¹ i j| ≤ c_t * (c_t + c_s) ^ ((j : ℕ) - (i : ℕ) - 1) /
        (‖WithLp.toLp 2 (F.col i)‖ * c_s ^ ((j : ℕ) - (i : ℕ) + 1))) := by
  have h00 : ∀ i : Fin m, (i : ℕ) = 0 → R⁻¹ i i = 1 / ‖WithLp.toLp 2 (F.col i)‖ := fun i hi0 ↦ by
    rw [inv_upperTriangular_diag_eq hR hRpos i,
      thin_qr_diag_zero_eq_norm_col hQ hR hRpos hF hi0, one_div]
  have hii : ∀ i : Fin m, 1 ≤ (i : ℕ) →
      0 < R⁻¹ i i ∧ R⁻¹ i i ≤ 1 / (‖WithLp.toLp 2 (F.col i)‖ * c_s) := fun i _ ↦ by
    rw [inv_upperTriangular_diag_eq hR hRpos i, one_div]
    exact ⟨inv_pos.mpr (hRpos i), inv_anti₀ (mul_pos (h.norm_col_pos i) h.1)
      ((mul_comm c_s _).symm ▸ le_thin_qr_diag_of_hasSineGap h hQ hR hRpos hF i)⟩
  refine ⟨h00, fun i j hi0 hj1 ↦ ?_, hii, fun i j hi1 hij ↦ ?_⟩
  · have hdiag0 : |R⁻¹ i i| ≤ 1 / ‖WithLp.toLp 2 (F.col i)‖ := by
      rw [h00 i hi0, abs_of_nonneg (one_div_nonneg.mpr (norm_nonneg _))]
    exact (abs_inv_row_bound_aux h hQ hR hRpos hF i hdiag0
      (j : ℕ) j (by omega) (Fin.lt_def.mpr (by omega))).trans_eq (by ring)
  · have hdiag1 : |R⁻¹ i i| ≤ 1 / (‖WithLp.toLp 2 (F.col i)‖ * c_s) := by
      rw [abs_of_pos (hii i hi1).1]; exact (hii i hi1).2
    exact (abs_inv_row_bound_aux h hQ hR hRpos hF i hdiag1
      ((j : ℕ) - (i : ℕ)) j rfl hij).trans_eq (by rw [pow_succ]; ring)

/-- **Pollock–Rebholz Proposition 1.2**: for every column `j : Fin m`, the squared Euclidean norm
of column `j` of `R⁻¹` is at most `invUpperColBound F c_s j`. -/
theorem col_norm_sq_inv_upperTriangular_le {N m : ℕ} {F Q : Matrix (Fin N) (Fin m) ℝ}
    {R : Matrix (Fin m) (Fin m) ℝ} {c_s : ℝ} (h : HasSineGap F c_s)
    (hQ : Q.IsUnitaryCols) (hR : R.IsUpperTriangular) (hRpos : ∀ i, 0 < R i i)
    (hF : F = Q * R) (j : Fin m) :
    ∑ i : Fin m, (R⁻¹ i j) ^ 2 ≤ invUpperColBound F c_s j := by
  have hdet : IsUnit R.det :=
    (isUnit_iff_isUnit_det R).mp (isUnit_of_isUpperTriangular_pos_diag hR hRpos)
  let _ : Invertible R := invertibleOfIsUnitDet R hdet
  have hRinv_tri : R⁻¹.IsUpperTriangular := blockTriangular_inv_of_blockTriangular hR
  obtain ⟨h00, h0j, hii, hij⟩ := abs_inv_upperTriangular_le_of_hasSineGap h hQ hR hRpos hF
  by_cases hj0 : (j : ℕ) = 0
  · rw [invUpperColBound_zero F c_s hj0, Finset.sum_eq_single j]
    · rw [h00 j hj0, one_div, inv_pow, one_div]
    · intro i _ hij_ne
      have hlt : j < i := Fin.lt_def.mpr (by
        rw [hj0]; exact Nat.pos_of_ne_zero fun hi0 ↦ hij_ne (Fin.ext (hi0.trans hj0.symm)))
      simp [hRinv_tri hlt]
    · exact fun hnot ↦ absurd (Finset.mem_univ j) hnot
  · have hj_pos : 0 < (j : ℕ) := Nat.pos_of_ne_zero hj0
    rw [invUpperColBound_of_pos F c_s hj_pos]
    let g : ℕ → ℝ := fun k ↦ if hk : k < m then (R⁻¹ ⟨k, hk⟩ j) ^ 2 else 0
    have hrange : ∑ k ∈ Finset.range m, g k = ∑ k ∈ Finset.range ((j : ℕ) + 1), g k := by
      refine (Finset.sum_subset (Finset.range_mono j.isLt) fun k hk hnot ↦ ?_).symm
      have hm := Finset.mem_range.mp hk
      have hlt : j < ⟨k, hm⟩ := Fin.lt_def.mpr (Finset.mem_range.not.mp hnot |> not_lt.mp)
      simp [g, hm, hRinv_tri hlt]
    have hsum_split : ∑ i : Fin m, (R⁻¹ i j) ^ 2 =
        (R⁻¹ ⟨0, j.pos⟩ j) ^ 2 + (∑ i ∈ Finset.Ico 1 (j : ℕ), g i) + (R⁻¹ j j) ^ 2 := by
      rw [show ∑ i : Fin m, (R⁻¹ i j) ^ 2 = ∑ i : Fin m, g (i : ℕ) from
          Finset.sum_congr rfl fun i _ ↦ by simp [g, i.isLt],
        Fin.sum_univ_eq_sum_range g m, hrange, Finset.sum_range_succ,
        Finset.sum_range_eq_add_Ico g hj_pos]
      simp [g, j.pos, j.isLt]
    rw [hsum_split]
    let c_t := Real.sqrt (1 - c_s ^ 2)
    let i0 : Fin m := ⟨0, j.pos⟩
    have h0_bound : (R⁻¹ i0 j) ^ 2 ≤ c_s⁻¹ ^ 2 *
        (c_t ^ 2 * (c_t + c_s) ^ (2 * ((j : ℕ) - 1)) /
          (‖WithLp.toLp 2 (F.col i0)‖ ^ 2 * c_s ^ (2 * ((j : ℕ) - 1)))) := by
      rw [← sq_abs]
      refine (pow_le_pow_left₀ (abs_nonneg _) (h0j i0 j rfl hj_pos) 2).trans_eq ?_
      have hpow : c_s ^ (2 * (j : ℕ)) = c_s ^ 2 * c_s ^ (2 * ((j : ℕ) - 1)) := by
        rw [show 2 * (j : ℕ) = 2 + 2 * ((j : ℕ) - 1) by omega, pow_add]
      rw [div_pow, mul_pow, mul_pow, ← pow_mul, ← pow_mul, mul_comm ((j : ℕ) - 1) 2,
        mul_comm (j : ℕ) 2, hpow, inv_pow]
      change c_t ^ 2 * (c_t + c_s) ^ (2 * ((j : ℕ) - 1)) /
          (‖WithLp.toLp 2 (F.col i0)‖ ^ 2 * (c_s ^ 2 * c_s ^ (2 * ((j : ℕ) - 1)))) = _; ring
    have hj_bound : (R⁻¹ j j) ^ 2 ≤ c_s⁻¹ ^ 2 * (1 / ‖WithLp.toLp 2 (F.col j)‖ ^ 2) := by
      obtain ⟨hj_pos', hj_le⟩ := hii j hj_pos
      refine (pow_le_pow_left₀ hj_pos'.le hj_le 2).trans_eq ?_
      rw [div_pow, one_pow, mul_pow, inv_pow]; ring
    have hmid_bound : ∑ i ∈ Finset.Ico 1 (j : ℕ), g i ≤
        c_s⁻¹ ^ 2 * ∑ i ∈ Finset.Ico 1 (j : ℕ), if hi : i < m then
          c_t ^ 2 * (c_t + c_s) ^ (2 * ((j : ℕ) - i - 1)) /
            (‖WithLp.toLp 2 (F.col ⟨i, hi⟩)‖ ^ 2 * c_s ^ (2 * ((j : ℕ) - i))) else 0 := by
      rw [Finset.mul_sum]; refine Finset.sum_le_sum fun i hi ↦ ?_
      have him : i < m := lt_trans (Finset.mem_Ico.mp hi).2 j.isLt
      simp only [g, him, ↓reduceDIte]; rw [← sq_abs]
      refine (pow_le_pow_left₀ (abs_nonneg _)
        (hij ⟨i, him⟩ j (Finset.mem_Ico.mp hi).1 (Fin.lt_def.mpr (Finset.mem_Ico.mp hi).2))
        2).trans_eq ?_
      have hpow : c_s ^ (2 * ((j : ℕ) - i + 1)) = c_s ^ 2 * c_s ^ (2 * ((j : ℕ) - i)) := by
        rw [show 2 * ((j : ℕ) - i + 1) = 2 + 2 * ((j : ℕ) - i) by omega, pow_add]
      rw [div_pow, mul_pow, mul_pow, ← pow_mul, ← pow_mul, mul_comm ((j : ℕ) - i - 1) 2,
        mul_comm ((j : ℕ) - i + 1) 2, hpow, inv_pow]
      change c_t ^ 2 * (c_t + c_s) ^ (2 * ((j : ℕ) - i - 1)) /
          (‖WithLp.toLp 2 (F.col ⟨i, him⟩)‖ ^ 2 * (c_s ^ 2 * c_s ^ (2 * ((j : ℕ) - i)))) = _; ring
    exact (add_le_add (add_le_add h0_bound hmid_bound) hj_bound).trans_eq (by ring)

/-- Summed Frobenius bound: `‖R⁻¹‖_F ^ 2 ≤ ∑ j : Fin m, invUpperColBound F c_s j`. -/
theorem frobenius_norm_sq_inv_upperTriangular_le {N m : ℕ} {F Q : Matrix (Fin N) (Fin m) ℝ}
    {R : Matrix (Fin m) (Fin m) ℝ} {c_s : ℝ} (h : HasSineGap F c_s)
    (hQ : Q.IsUnitaryCols) (hR : R.IsUpperTriangular) (hRpos : ∀ i, 0 < R i i)
    (hF : F = Q * R) :
    open scoped Matrix.Norms.Frobenius in
    ‖R⁻¹‖ ^ 2 ≤ ∑ j : Fin m, invUpperColBound F c_s j := by
  open scoped Matrix.Norms.Frobenius in
  rw [frobenius_norm_sq_eq_sum_norm_col_sq]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  rw [EuclideanSpace.norm_sq_eq]
  simpa using col_norm_sq_inv_upperTriangular_le h hQ hR hRpos hF j

end ThinQRAndInverseBounds

/-! ### 3. Permutation / reversal invariance and Angle–Length Filtering -/

section PermAndFiltering

private lemma permMatrix_mem_unitary {m : ℕ} (σ : Equiv.Perm (Fin m)) :
    σ.permMatrix ℝ ∈ unitaryGroup (Fin m) ℝ := by
  rw [mem_unitaryGroup_iff, star_eq_conjTranspose, conjTranspose_permMatrix, ← permMatrix_mul,
    inv_mul_cancel, permMatrix_one]

private lemma frobenius_norm_sq_eq_trace_mul_transpose {N m : ℕ} (A : Matrix (Fin N) (Fin m) ℝ) :
    open scoped Matrix.Norms.Frobenius in ‖A‖ ^ 2 = (A * Aᵀ).trace := by
  open scoped Matrix.Norms.Frobenius in
  rw [frobenius_norm_def, ← Real.sqrt_eq_rpow,
    Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity)]
  simp [trace, Matrix.mul_apply, sq]

/-- **Permutation invariance of `R⁻¹` and `E * P`**: if `F = Q * R` and `F * P = Q' * R'` where
`P = σ.permMatrix ℝ` and `Q, Q'` have unitary columns, then `‖R'⁻¹‖_F = ‖R⁻¹‖_F`,
`‖R'⁻¹‖_{2→2} = ‖R⁻¹‖_{2→2}`, and `‖E * P‖_F = ‖E‖_F`. -/
theorem frobenius_norm_inv_upperTriangular_perm_eq {N m : ℕ}
    (E F Q Q' : Matrix (Fin N) (Fin m) ℝ) (R R' : Matrix (Fin m) (Fin m) ℝ)
    (σ : Equiv.Perm (Fin m)) (hQ : Q.IsUnitaryCols) (hF : F = Q * R)
    (hQ' : Q'.IsUnitaryCols) (hFP : F * σ.permMatrix ℝ = Q' * R') :
    (open scoped Matrix.Norms.Frobenius in ‖R'⁻¹‖ = ‖R⁻¹‖) ∧
    (open scoped Matrix.Norms.L2Operator in ‖R'⁻¹‖ = ‖R⁻¹‖) ∧
    (open scoped Matrix.Norms.Frobenius in ‖E * σ.permMatrix ℝ‖ = ‖E‖) := by
  let P : Matrix (Fin m) (Fin m) ℝ := σ.permMatrix ℝ
  have hP_unit : P ∈ unitaryGroup (Fin m) ℝ := permMatrix_mem_unitary σ
  have hP_left : Pᵀ * P = 1 := by
    have h := mem_unitaryGroup_iff'.mp hP_unit
    rwa [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] at h
  have hP_right : P * Pᵀ = 1 := by
    have h := mem_unitaryGroup_iff.mp hP_unit
    rwa [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] at h
  have hgram_F : Fᵀ * F = Rᵀ * R := by
    have h := hQ.conjTranspose_mul_self_mul R
    rwa [← hF, conjTranspose_eq_transpose_of_trivial, conjTranspose_eq_transpose_of_trivial] at h
  have hgram_R' : R'ᵀ * R' = Pᵀ * (Rᵀ * R) * P := by
    have h := hQ'.conjTranspose_mul_self_mul R'
    rw [← hFP, conjTranspose_eq_transpose_of_trivial, conjTranspose_eq_transpose_of_trivial] at h
    calc R'ᵀ * R' = (F * P)ᵀ * (F * P) := h.symm
      _ = Pᵀ * (Fᵀ * F) * P := by simp only [transpose_mul, Matrix.mul_assoc]
      _ = Pᵀ * (Rᵀ * R) * P := by rw [hgram_F]
  have hinv_gram : R'⁻¹ * (R'⁻¹)ᵀ = Pᵀ * (R⁻¹ * (R⁻¹)ᵀ) * P := by
    calc R'⁻¹ * (R'⁻¹)ᵀ = (R'ᵀ * R')⁻¹ := by rw [transpose_nonsing_inv, ← mul_inv_rev]
      _ = P⁻¹ * (Pᵀ * (Rᵀ * R))⁻¹ := by rw [hgram_R', mul_inv_rev]
      _ = Pᵀ * (R⁻¹ * (R⁻¹)ᵀ) * P := by
          rw [inv_eq_right_inv hP_right, mul_inv_rev Pᵀ, inv_eq_right_inv hP_left,
            mul_inv_rev Rᵀ]
          simp only [transpose_nonsing_inv, Matrix.mul_assoc]
  refine ⟨?_, ?_, ?_⟩
  · open scoped Matrix.Norms.Frobenius in
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    rw [frobenius_norm_sq_eq_trace_mul_transpose R'⁻¹, frobenius_norm_sq_eq_trace_mul_transpose R⁻¹,
      hinv_gram, trace_mul_cycle, hP_right, Matrix.one_mul]
  · open scoped Matrix.Norms.L2Operator in
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    have hl2 (A : Matrix (Fin m) (Fin m) ℝ) : ‖A‖ ^ 2 = ‖A * Aᵀ‖ := by
      rw [← l2_opNorm_conjTranspose A, sq, ← l2_opNorm_conjTranspose_mul_self Aᴴ,
        conjTranspose_conjTranspose, conjTranspose_eq_transpose_of_trivial]
    let u : unitaryGroup (Fin m) ℝ := ⟨P, hP_unit⟩
    have hu : (u : Matrix (Fin m) (Fin m) ℝ) = P := rfl
    have hu_star : ((star u : unitaryGroup (Fin m) ℝ) : Matrix (Fin m) (Fin m) ℝ) = Pᵀ := by
      simp [u, star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial]
    rw [hl2 R'⁻¹, hl2 R⁻¹, hinv_gram, ← hu, ← hu_star, CStarRing.norm_mul_coe_unitary,
      CStarRing.norm_coe_unitary_mul]
  · open scoped Matrix.Norms.Frobenius in
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    rw [frobenius_norm_sq_eq_trace_mul_transpose (E * P),
      frobenius_norm_sq_eq_trace_mul_transpose E]
    rw [show (E * P) * (E * P)ᵀ = E * Eᵀ by
      simp only [transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc P Pᵀ,
        hP_right, Matrix.one_mul]]

/-- Column-reversal invariance specialization (`σ = Fin.revPerm`). -/
theorem frobenius_norm_inv_upperTriangular_rev_eq {N m : ℕ}
    (E F Q Q' : Matrix (Fin N) (Fin m) ℝ) (R R' : Matrix (Fin m) (Fin m) ℝ)
    (hQ : Q.IsUnitaryCols) (hF : F = Q * R) (hQ' : Q'.IsUnitaryCols)
    (hFP : F * (Fin.revPerm (n := m)).permMatrix ℝ = Q' * R') :
    (open scoped Matrix.Norms.Frobenius in ‖R'⁻¹‖ = ‖R⁻¹‖) ∧
    (open scoped Matrix.Norms.L2Operator in ‖R'⁻¹‖ = ‖R⁻¹‖) ∧
    (open scoped Matrix.Norms.Frobenius in ‖E * (Fin.revPerm (n := m)).permMatrix ℝ‖ = ‖E‖) :=
  frobenius_norm_inv_upperTriangular_perm_eq E F Q Q' R R' Fin.revPerm hQ hF hQ' hFP

section FilteringDefs
attribute [local instance 10] Classical.propDecidable

/-- Ordered list of column indices surviving QR angle filtering (`F.col i ≠ 0` and
`c_s * ‖WithLp.toLp 2 (F.col i)‖ ≤ R i i`). -/
noncomputable def angleFilterCols {N m : ℕ} (F : Matrix (Fin N) (Fin m) ℝ)
    (R : Matrix (Fin m) (Fin m) ℝ) (c_s : ℝ) : List (Fin m) :=
  (List.finRange m).filter fun i ↦
    decide (F.col i ≠ 0 ∧ c_s * ‖WithLp.toLp 2 (F.col i)‖ ≤ R i i)

/-- Definitional expansion of `Matrix.angleFilterCols`. -/
theorem angleFilterCols_def {N m : ℕ} (F : Matrix (Fin N) (Fin m) ℝ)
    (R : Matrix (Fin m) (Fin m) ℝ) (c_s : ℝ) :
    angleFilterCols F R c_s = (List.finRange m).filter fun i ↦
      decide (F.col i ≠ 0 ∧ c_s * ‖WithLp.toLp 2 (F.col i)‖ ≤ R i i) := rfl

/-- Largest prefix length `k ≤ m` (`0` if even `k = 1` fails) satisfying the Pollock–Rebholz
length-filter criterion `(∑ j < k, ‖e_j‖^2) * (∑ j < k, invUpperColBound F c_s j) ≤ kappaBar^2`. -/
noncomputable def lengthFilterPrefix {N m : ℕ} (E F : Matrix (Fin N) (Fin m) ℝ)
    (c_s kappaBar : ℝ) : ℕ :=
  ((Finset.range (m + 1)).filter fun k ↦ ∃ hk : k ≤ m,
    (∑ j : Fin k, ‖WithLp.toLp 2 (E.col (j.castLE hk))‖ ^ 2) *
      (∑ j : Fin k, invUpperColBound F c_s (j.castLE hk)) ≤ kappaBar ^ 2).sup id

/-- Definitional expansion of `Matrix.lengthFilterPrefix`. -/
theorem lengthFilterPrefix_def {N m : ℕ} (E F : Matrix (Fin N) (Fin m) ℝ) (c_s kappaBar : ℝ) :
    lengthFilterPrefix E F c_s kappaBar =
      ((Finset.range (m + 1)).filter fun k ↦ ∃ hk : k ≤ m,
        (∑ j : Fin k, ‖WithLp.toLp 2 (E.col (j.castLE hk))‖ ^ 2) *
          (∑ j : Fin k, invUpperColBound F c_s (j.castLE hk)) ≤ kappaBar ^ 2).sup id := rfl

/-- Non-empty-prefix variant of length filtering keeping at least `1` column whenever `0 < m`. -/
noncomputable def nonemptyLengthFilterPrefix {N m : ℕ} (E F : Matrix (Fin N) (Fin m) ℝ)
    (c_s kappaBar : ℝ) : ℕ :=
  if m = 0 then 0 else max 1 (lengthFilterPrefix E F c_s kappaBar)

/-- Definitional expansion of `Matrix.nonemptyLengthFilterPrefix`. -/
theorem nonemptyLengthFilterPrefix_def {N m : ℕ} (E F : Matrix (Fin N) (Fin m) ℝ)
    (c_s kappaBar : ℝ) :
    nonemptyLengthFilterPrefix E F c_s kappaBar =
      if m = 0 then 0 else max 1 (lengthFilterPrefix E F c_s kappaBar) := rfl

end FilteringDefs

/-- Membership characterization for `Matrix.angleFilterCols`. -/
@[simp, grind =] theorem mem_angleFilterCols_iff {N m : ℕ} {F : Matrix (Fin N) (Fin m) ℝ}
    {R : Matrix (Fin m) (Fin m) ℝ} {c_s : ℝ} {i : Fin m} :
    i ∈ angleFilterCols F R c_s ↔
      F.col i ≠ 0 ∧ c_s * ‖WithLp.toLp 2 (F.col i)‖ ≤ R i i := by
  rw [angleFilterCols_def, List.mem_filter]; simp

/-- `angleFilterCols F R c_s` is strictly increasing. -/
theorem angleFilterCols_pairwise_lt {N m : ℕ} (F : Matrix (Fin N) (Fin m) ℝ)
    (R : Matrix (Fin m) (Fin m) ℝ) (c_s : ℝ) :
    (angleFilterCols F R c_s).Pairwise (· < ·) := by
  rw [angleFilterCols_def]; refine List.Pairwise.filter _ ?_
  rw [List.pairwise_iff_getElem]; intro i j _ _ hij; simpa [Fin.lt_def] using hij

/-- Indexing into `angleFilterCols F R c_s` is strictly monotone. -/
theorem angleFilterCols_strictMono {N m : ℕ} (F : Matrix (Fin N) (Fin m) ℝ)
    (R : Matrix (Fin m) (Fin m) ℝ) (c_s : ℝ) :
    StrictMono (fun k : Fin (angleFilterCols F R c_s).length ↦ (angleFilterCols F R c_s)[k]) :=
  fun a b hab ↦
    (List.pairwise_iff_getElem.mp (angleFilterCols_pairwise_lt F R c_s)) a b a.isLt b.isLt hab

/-- `(angleFilterCols F R c_s).length ≤ m`. -/
theorem angleFilterCols_length_le {N m : ℕ} (F : Matrix (Fin N) (Fin m) ℝ)
    (R : Matrix (Fin m) (Fin m) ℝ) (c_s : ℝ) : (angleFilterCols F R c_s).length ≤ m :=
  angleFilterCols_def F R c_s ▸ (List.length_filter_le _ _).trans (by simp)

/-- If `HasSineGap F c_s` and `F = Q * R`, all `m` columns survive `angleFilterCols F R c_s`. -/
theorem angleFilterCols_eq_finRange_of_hasSineGap {N m : ℕ} {F Q : Matrix (Fin N) (Fin m) ℝ}
    {R : Matrix (Fin m) (Fin m) ℝ} {c_s : ℝ} (h : HasSineGap F c_s)
    (hQ : Q.IsUnitaryCols) (hR : R.IsUpperTriangular) (hRpos : ∀ i, 0 < R i i)
    (hF : F = Q * R) : angleFilterCols F R c_s = List.finRange m := by
  rw [angleFilterCols_def, List.filter_eq_self]
  intro i _; simp [h.2.2.1 i, le_thin_qr_diag_of_hasSineGap h hQ hR hRpos hF i]

/-- **Angle filtering guarantees `HasSineGap` on the extracted submatrix**. -/
theorem hasSineGap_submatrix_angleFilterCols {N m : ℕ} {F Q : Matrix (Fin N) (Fin m) ℝ}
    {R : Matrix (Fin m) (Fin m) ℝ} {c_s : ℝ} (hc_pos : 0 < c_s) (hc_le : c_s ≤ 1)
    (hQ : Q.IsUnitaryCols) (hR : R.IsUpperTriangular) (hF : F = Q * R) :
    HasSineGap (F.submatrix id
      (fun k : Fin (angleFilterCols F R c_s).length ↦ (angleFilterCols F R c_s)[k])) c_s := by
  let idx : Fin (angleFilterCols F R c_s).length → Fin m := fun k ↦ (angleFilterCols F R c_s)[k]
  let Fsub := F.submatrix id idx
  have hmono : StrictMono idx := angleFilterCols_strictMono F R c_s
  refine ⟨hc_pos, hc_le, fun t ↦ (mem_angleFilterCols_iff.mp (List.getElem_mem _)).1, fun t ↦ ?_⟩
  have ht_spec := mem_angleFilterCols_iff.mp (List.getElem_mem (l := angleFilterCols F R c_s)
    (n := t) t.isLt)
  let QSpan := Submodule.span ℝ {v : EuclideanSpace ℝ (Fin N) |
    ∃ k : Fin m, k < idx t ∧ v = WithLp.toLp 2 (Q.col k)}
  have hV_le : colSpanPrefix Fsub t ≤ QSpan := Submodule.span_le.mpr fun _ ⟨s, hst, hs⟩ ↦
    hs ▸ col_mem_span_unitaryCols_prefix hR hF (hmono hst)
  let p_t := (colSpanPrefix Fsub t).starProjection (WithLp.toLp 2 (Fsub.col t))
  let u_t := ∑ k ∈ Finset.univ.filter (· < idx t), R k (idx t) • WithLp.toLp 2 (Q.col k)
  have hu_mem : u_t ∈ QSpan := Submodule.sum_mem _ fun k hk ↦
    Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, (Finset.mem_filter.mp hk).2, rfl⟩)
  have hcol : Fsub.col t = F.col (idx t) := rfl
  have hdiff : qrOrthComponent Fsub t =
      (u_t - p_t) + R (idx t) (idx t) • WithLp.toLp 2 (Q.col (idx t)) := by
    rw [qrOrthComponent_def]
    change WithLp.toLp 2 (Fsub.col t) - p_t = _
    rw [hcol, col_eq_sum_lt_add_diag hR hF (idx t)]
    change u_t + R (idx t) (idx t) • WithLp.toLp 2 (Q.col (idx t)) - p_t = _
    abel
  have horth_span : ∀ x ∈ QSpan,
      ⟪x, R (idx t) (idx t) • WithLp.toLp 2 (Q.col (idx t))⟫_ℝ = 0 := fun x hx ↦ by
    induction hx using Submodule.span_induction with
    | mem z hz =>
      rcases hz with ⟨k, hkt, rfl⟩
      rw [inner_smul_right, inner_unitaryCols hQ k (idx t),
        ite_eq_right_iff.mpr (fun h ↦ absurd h hkt.ne), mul_zero]
    | zero => simp
    | add x y _ _ hx hy => rw [inner_add_left, hx, hy, add_zero]
    | smul a x _ hx => rw [inner_smul_left, hx, mul_zero]
  have horth := horth_span (u_t - p_t)
    (Submodule.sub_mem _ hu_mem (hV_le (Submodule.starProjection_apply_mem _ _)))
  have hnorm_sq : (R (idx t) (idx t)) ^ 2 ≤ ‖qrOrthComponent Fsub t‖ ^ 2 := by
    rw [hdiff, norm_add_sq_real, horth, mul_zero, add_zero, norm_smul,
      norm_unitaryCols_col hQ (idx t), mul_one, Real.norm_eq_abs, sq_abs]
    linarith [sq_nonneg ‖u_t - p_t‖]
  exact ht_spec.2.trans ((sq_le_sq₀ ((mul_nonneg hc_pos.le (norm_nonneg _)).trans ht_spec.2)
    (norm_nonneg _)).mp hnorm_sq)

private lemma lengthFilterPrefix_mem_filter {N m : ℕ} (E F : Matrix (Fin N) (Fin m) ℝ)
    (c_s kappaBar : ℝ) :
    ∃ hk : lengthFilterPrefix E F c_s kappaBar ≤ m,
      (∑ j : Fin (lengthFilterPrefix E F c_s kappaBar),
          ‖WithLp.toLp 2 (E.col (j.castLE hk))‖ ^ 2) *
        (∑ j : Fin (lengthFilterPrefix E F c_s kappaBar),
          invUpperColBound F c_s (j.castLE hk)) ≤ kappaBar ^ 2 := by
  classical
  let P : ℕ → Prop := fun k ↦ ∃ hk : k ≤ m,
    (∑ j : Fin k, ‖WithLp.toLp 2 (E.col (j.castLE hk))‖ ^ 2) *
      (∑ j : Fin k, invUpperColBound F c_s (j.castLE hk)) ≤ kappaBar ^ 2
  let S : Finset ℕ := (Finset.range (m + 1)).filter fun k ↦ P k
  have hS : S.Nonempty := ⟨0, Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr (Nat.succ_pos m), ⟨Nat.zero_le m, by simp [sq_nonneg]⟩⟩⟩
  obtain ⟨a, ha, heq⟩ := Finset.exists_mem_eq_sup' hS id
  have hsup_mem : S.sup id ∈ S := by
    rw [← Finset.sup'_eq_sup hS id] at *; rw [heq]; exact ha
  exact (Finset.mem_filter.mp hsup_mem).2

/-- `lengthFilterPrefix E F c_s kappaBar ≤ m`. -/
theorem lengthFilterPrefix_le {N m : ℕ} (E F : Matrix (Fin N) (Fin m) ℝ)
    (c_s kappaBar : ℝ) : lengthFilterPrefix E F c_s kappaBar ≤ m :=
  (lengthFilterPrefix_mem_filter E F c_s kappaBar).1

/-- `lengthFilterPrefix` satisfies the Pollock–Rebholz squared length-filter inequality. -/
theorem lengthFilterPrefix_spec {N m : ℕ} (E F : Matrix (Fin N) (Fin m) ℝ) (c_s kappaBar : ℝ) :
    (∑ j : Fin (lengthFilterPrefix E F c_s kappaBar),
        ‖WithLp.toLp 2 (E.col (j.castLE (lengthFilterPrefix_le E F c_s kappaBar)))‖ ^ 2) *
      (∑ j : Fin (lengthFilterPrefix E F c_s kappaBar),
        invUpperColBound F c_s (j.castLE (lengthFilterPrefix_le E F c_s kappaBar))) ≤
      kappaBar ^ 2 :=
  (lengthFilterPrefix_mem_filter E F c_s kappaBar).2

/-- Any prefix `k ≤ m` satisfying the criterion satisfies
`k ≤ lengthFilterPrefix E F c_s kappaBar`. -/
theorem le_lengthFilterPrefix_of_le {N m : ℕ} (E F : Matrix (Fin N) (Fin m) ℝ) (c_s kappaBar : ℝ)
    {k : ℕ} (hk : k ≤ m)
    (hbound : (∑ j : Fin k, ‖WithLp.toLp 2 (E.col (j.castLE hk))‖ ^ 2) *
      (∑ j : Fin k, invUpperColBound F c_s (j.castLE hk)) ≤ kappaBar ^ 2) :
    k ≤ lengthFilterPrefix E F c_s kappaBar := by
  classical
  rw [lengthFilterPrefix_def]
  exact Finset.le_sup (f := id) (Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hk), ⟨hk, hbound⟩⟩)

/-- When `m = 0`, `lengthFilterPrefix E F c_s kappaBar = 0`. -/
@[simp, grind =] theorem lengthFilterPrefix_zero_cols {N : ℕ} (E F : Matrix (Fin N) (Fin 0) ℝ)
    (c_s kappaBar : ℝ) : lengthFilterPrefix E F c_s kappaBar = 0 :=
  Nat.eq_zero_of_le_zero (lengthFilterPrefix_le E F c_s kappaBar)

private lemma lengthFilterPrefix_lt_of_gt {N m : ℕ} (E F : Matrix (Fin N) (Fin m) ℝ)
    (c_s kappaBar : ℝ) {k : ℕ} (hk : k ≤ m)
    (hlt : kappaBar ^ 2 <
      (∑ j : Fin k, ‖WithLp.toLp 2 (E.col (j.castLE hk))‖ ^ 2) *
        (∑ j : Fin k, invUpperColBound F c_s (j.castLE hk))) :
    lengthFilterPrefix E F c_s kappaBar < k := by
  by_contra hnot
  have hle_k : k ≤ lengthFilterPrefix E F c_s kappaBar := not_lt.mp hnot
  have hk_le := lengthFilterPrefix_le E F c_s kappaBar
  have hsum_cast (f : Fin m → ℝ) {r : ℕ} (hr : r ≤ m) :
      (∑ j : Fin r, f (j.castLE hr)) =
        ∑ i ∈ Finset.range r, if hi : i < m then f ⟨i, hi⟩ else 0 := by
    rw [← Fin.sum_univ_eq_sum_range (fun i ↦ if hi : i < m then f ⟨i, hi⟩ else 0) r]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hj : (j : ℕ) < m := (j.castLE hr).isLt
    simp only [hj, ↓reduceDIte]; rfl
  have hE_le : (∑ j : Fin k, ‖WithLp.toLp 2 (E.col (j.castLE hk))‖ ^ 2) ≤
      ∑ j : Fin (lengthFilterPrefix E F c_s kappaBar),
        ‖WithLp.toLp 2 (E.col (j.castLE hk_le))‖ ^ 2 := by
    rw [hsum_cast (fun c ↦ ‖WithLp.toLp 2 (E.col c)‖ ^ 2) hk,
      hsum_cast (fun c ↦ ‖WithLp.toLp 2 (E.col c)‖ ^ 2) hk_le]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hle_k) fun _ _ _ ↦ by
      split_ifs <;> positivity
  have hB_le : (∑ j : Fin k, invUpperColBound F c_s (j.castLE hk)) ≤
      ∑ j : Fin (lengthFilterPrefix E F c_s kappaBar),
        invUpperColBound F c_s (j.castLE hk_le) := by
    rw [hsum_cast (fun c ↦ invUpperColBound F c_s c) hk,
      hsum_cast (fun c ↦ invUpperColBound F c_s c) hk_le]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hle_k) fun _ _ _ ↦ by
      split_ifs <;> [exact invUpperColBound_nonneg F c_s _; exact le_rfl]
  exact hlt.not_ge ((mul_le_mul hE_le hB_le
      (Finset.sum_nonneg fun _ _ ↦ invUpperColBound_nonneg _ _ _)
      (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)).trans (lengthFilterPrefix_spec E F c_s kappaBar))

/-- When even `k = 1` exceeds `kappaBar^2`, `lengthFilterPrefix E F c_s kappaBar = 0`. -/
theorem lengthFilterPrefix_eq_zero_of_one_lt {N m : ℕ} (E F : Matrix (Fin N) (Fin m) ℝ)
    (c_s kappaBar : ℝ) (hm : 0 < m)
    (hlt : kappaBar ^ 2 < ‖WithLp.toLp 2 (E.col ⟨0, hm⟩)‖ ^ 2 * invUpperColBound F c_s ⟨0, hm⟩) :
    lengthFilterPrefix E F c_s kappaBar = 0 :=
  Nat.lt_one_iff.mp (lengthFilterPrefix_lt_of_gt E F c_s kappaBar hm (by
    simpa [show Fin.castLE hm 0 = ⟨0, hm⟩ from rfl] using hlt))

/-- When `m = 0`, `nonemptyLengthFilterPrefix E F c_s kappaBar = 0`. -/
@[simp, grind =] theorem nonemptyLengthFilterPrefix_zero_cols {N : ℕ}
    (E F : Matrix (Fin N) (Fin 0) ℝ) (c_s kappaBar : ℝ) :
    nonemptyLengthFilterPrefix E F c_s kappaBar = 0 := by
  rw [nonemptyLengthFilterPrefix_def, ite_eq_left_iff.mpr fun h ↦ absurd rfl h]

/-- `nonemptyLengthFilterPrefix E F c_s kappaBar ≤ m`. -/
theorem nonemptyLengthFilterPrefix_le {N m : ℕ} (E F : Matrix (Fin N) (Fin m) ℝ)
    (c_s kappaBar : ℝ) : nonemptyLengthFilterPrefix E F c_s kappaBar ≤ m := by
  rw [nonemptyLengthFilterPrefix_def]; split_ifs with hm
  · exact hm ▸ le_rfl
  · exact max_le (Nat.pos_of_ne_zero hm) (lengthFilterPrefix_le E F c_s kappaBar)

/-- When `0 < m`, `1 ≤ nonemptyLengthFilterPrefix E F c_s kappaBar`. -/
theorem one_le_nonemptyLengthFilterPrefix {N m : ℕ} (E F : Matrix (Fin N) (Fin m) ℝ)
    (c_s kappaBar : ℝ) (hm : 0 < m) : 1 ≤ nonemptyLengthFilterPrefix E F c_s kappaBar := by
  rw [nonemptyLengthFilterPrefix_def, ite_eq_right_iff.mpr fun h ↦ absurd h hm.ne']
  exact le_max_left 1 _

/-- **Length-filtered conditioning bound**: for `k = lengthFilterPrefix E F c_s kappaBar`
(`0 < kappaBar`, `HasSineGap F c_s`), any positive-diagonal thin QR factorization
`F_sub = Q_sub * R_sub` of the extracted `k`-column submatrix satisfies
`‖E_sub‖_F * ‖R_sub⁻¹‖_F ≤ kappaBar` and `‖E_sub‖_{2→2} * ‖R_sub⁻¹‖_{2→2} ≤ kappaBar`. -/
theorem frobenius_norm_mul_inv_upperTriangular_le_of_lengthFilter {N m : ℕ}
    {E F : Matrix (Fin N) (Fin m) ℝ} {c_s kappaBar : ℝ}
    (hkappa : 0 < kappaBar) (hgap : HasSineGap F c_s)
    {Q_sub : Matrix (Fin N) (Fin (lengthFilterPrefix E F c_s kappaBar)) ℝ}
    {R_sub : Matrix (Fin (lengthFilterPrefix E F c_s kappaBar))
      (Fin (lengthFilterPrefix E F c_s kappaBar)) ℝ}
    (hQ_sub : Q_sub.IsUnitaryCols) (hR_sub : R_sub.IsUpperTriangular)
    (hR_sub_pos : ∀ i, 0 < R_sub i i)
    (hF_sub : F.submatrix id (Fin.castLE (lengthFilterPrefix_le E F c_s kappaBar)) =
      Q_sub * R_sub) :
    let hk := lengthFilterPrefix_le E F c_s kappaBar
    let E_sub := E.submatrix id (Fin.castLE hk)
    (open scoped Matrix.Norms.Frobenius in ‖E_sub‖ * ‖R_sub⁻¹‖ ≤ kappaBar) ∧
    (open scoped Matrix.Norms.L2Operator in ‖E_sub‖ * ‖R_sub⁻¹‖ ≤ kappaBar) := by
  let k := lengthFilterPrefix E F c_s kappaBar
  let hk : k ≤ m := lengthFilterPrefix_le E F c_s kappaBar
  let E_sub := E.submatrix id (Fin.castLE hk)
  let F_sub := F.submatrix id (Fin.castLE hk)
  have hfrob : open scoped Matrix.Norms.Frobenius in ‖E_sub‖ * ‖R_sub⁻¹‖ ≤ kappaBar := by
    open scoped Matrix.Norms.Frobenius in
    refine (sq_le_sq₀ (mul_nonneg (norm_nonneg _) (norm_nonneg _)) hkappa.le).mp ?_
    rw [mul_pow, frobenius_norm_sq_eq_sum_norm_col_sq E_sub]
    have hRinv_le :=
      frobenius_norm_sq_inv_upperTriangular_le (hgap.castLE hk) hQ_sub hR_sub hR_sub_pos hF_sub
    have hE_eq : (∑ j : Fin k, ‖WithLp.toLp 2 (E_sub.col j)‖ ^ 2) =
        ∑ j : Fin k, ‖WithLp.toLp 2 (E.col (j.castLE hk))‖ ^ 2 := rfl
    have hB_eq : (∑ j : Fin k, invUpperColBound F_sub c_s j) =
        ∑ j : Fin k, invUpperColBound F c_s (j.castLE hk) :=
      Finset.sum_congr rfl fun j _ ↦ invUpperColBound_castLE F hk c_s j
    rw [hE_eq]; rw [hB_eq] at hRinv_le
    exact (mul_le_mul_of_nonneg_left hRinv_le
      (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)).trans (lengthFilterPrefix_spec E F c_s kappaBar)
  refine ⟨hfrob, ?_⟩
  open scoped Matrix.Norms.L2Operator in
  exact (mul_le_mul (l2_opNorm_le_frobenius_norm E_sub) (l2_opNorm_le_frobenius_norm R_sub⁻¹)
    (norm_nonneg _) (open scoped Matrix.Norms.Frobenius in norm_nonneg E_sub)).trans hfrob

/-- Existential form of `frobenius_norm_mul_inv_upperTriangular_le_of_lengthFilter`. -/
theorem exists_thin_qr_norm_mul_inv_le_of_lengthFilter {N m : ℕ}
    {E F : Matrix (Fin N) (Fin m) ℝ} {c_s kappaBar : ℝ}
    (hkappa : 0 < kappaBar) (hgap : HasSineGap F c_s) :
    let hk := lengthFilterPrefix_le E F c_s kappaBar
    let E_sub := E.submatrix id (Fin.castLE hk)
    let F_sub := F.submatrix id (Fin.castLE hk)
    ∃ (Q_sub : Matrix (Fin N) (Fin (lengthFilterPrefix E F c_s kappaBar)) ℝ)
      (R_sub : Matrix (Fin (lengthFilterPrefix E F c_s kappaBar))
        (Fin (lengthFilterPrefix E F c_s kappaBar)) ℝ),
      Q_sub.IsUnitaryCols ∧ R_sub.IsUpperTriangular ∧ (∀ i, 0 < R_sub i i) ∧
      F_sub = Q_sub * R_sub ∧
      (open scoped Matrix.Norms.Frobenius in ‖E_sub‖ * ‖R_sub⁻¹‖ ≤ kappaBar) ∧
      (open scoped Matrix.Norms.L2Operator in ‖E_sub‖ * ‖R_sub⁻¹‖ ≤ kappaBar) := by
  let hk := lengthFilterPrefix_le E F c_s kappaBar
  obtain ⟨Q_sub, R_sub, hQ_sub, hR_sub, hR_sub_pos, hF_sub⟩ := (hgap.castLE hk).exists_thin_qr
  obtain ⟨hfrob, hl2⟩ := frobenius_norm_mul_inv_upperTriangular_le_of_lengthFilter
    hkappa hgap hQ_sub hR_sub hR_sub_pos hF_sub
  exact ⟨Q_sub, R_sub, hQ_sub, hR_sub, hR_sub_pos, hF_sub, hfrob, hl2⟩

end PermAndFiltering

/-! ### 4. Concrete positive and sharpness witnesses -/

section Witnesses

/-- **Positive `Fin 2 × Fin 2` witness**: `F = [[0, 1], [1, 1]]` with `Q = [[0, 1], [1, 0]]`,
`R = [[1, 1], [0, 1]]` satisfies `HasSineGap F (1 / 2)` and Pollock–Rebholz bounds, and with `E = 1`
yields `invUpperColBound F (1 / 2) 0 = 1`, `invUpperColBound F (1 / 2) 1 = 5`,
`lengthFilterPrefix E F (1 / 2) 4 = 2`, `lengthFilterPrefix E F (1 / 2) 2 = 1`, and
`‖E‖_F * ‖R⁻¹‖_F ≤ 4`. -/
theorem fin_two_hasSineGap_and_lengthFilter_witness :
    let F : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![0, 1], ![1, 1]]
    let Q : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![0, 1], ![1, 0]]
    let R : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 1], ![0, 1]]
    let E : Matrix (Fin 2) (Fin 2) ℝ := 1
    let c_s : ℝ := 1 / 2
    let c_t := Real.sqrt (1 - c_s ^ 2)
    HasSineGap F c_s ∧ Q.IsUnitaryCols ∧ R.IsUpperTriangular ∧ (∀ i, 0 < R i i) ∧ F = Q * R ∧
      R⁻¹ 0 0 = 1 / ‖WithLp.toLp 2 (F.col 0)‖ ∧
      |R⁻¹ 0 1| ≤ c_t * (c_t + c_s) ^ 0 / (‖WithLp.toLp 2 (F.col 0)‖ * c_s ^ 1) ∧
      0 < R⁻¹ 1 1 ∧ R⁻¹ 1 1 ≤ 1 / (‖WithLp.toLp 2 (F.col 1)‖ * c_s) ∧
      invUpperColBound F c_s 0 = 1 ∧ invUpperColBound F c_s 1 = 5 ∧
      lengthFilterPrefix E F c_s 4 = 2 ∧ lengthFilterPrefix E F c_s 2 = 1 ∧
      (open scoped Matrix.Norms.Frobenius in ‖E‖ * ‖R⁻¹‖ ≤ 4) := by
  let F : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![0, 1], ![1, 1]]
  let Q : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![0, 1], ![1, 0]]
  let R : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 1], ![0, 1]]
  let E : Matrix (Fin 2) (Fin 2) ℝ := 1
  let c_s : ℝ := 1 / 2
  have hQ : Q.IsUnitaryCols := by
    rw [isUnitaryCols_iff]; ext i j; fin_cases i <;> fin_cases j <;> simp [Q, Matrix.mul_apply]
  have hR : R.IsUpperTriangular := by
    intro i j hij; fin_cases i <;> fin_cases j <;> simp_all [R]
  have hRpos : ∀ i : Fin 2, 0 < R i i := fun i ↦ by fin_cases i <;> simp [R]
  have hF : F = Q * R := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [F, Q, R, Matrix.mul_apply]
  have hf0_norm : ‖WithLp.toLp 2 (F.col 0)‖ = 1 := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]; simp [F, Matrix.col_apply]
  have hf1_norm : ‖WithLp.toLp 2 (F.col 1)‖ = Real.sqrt 2 := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]; simp [F, Matrix.col_apply]; norm_num
  have hgap : HasSineGap F c_s := by
    refine ⟨by norm_num [c_s], by norm_num [c_s], fun i h0 ↦ ?_, fun i ↦ ?_⟩
    · fin_cases i <;> [have h := congrFun h0 1; have h := congrFun h0 0] <;>
        simp [F, Matrix.col_apply] at h
    · rw [← thin_qr_diag_eq_norm_qrOrthComponent hQ hR hRpos hF i]
      fin_cases i <;> dsimp
      · rw [hf0_norm]; change c_s * 1 ≤ 1; norm_num [c_s]
      · rw [hf1_norm]; refine (sq_le_sq₀ (by positivity) zero_le_one).mp ?_
        rw [mul_pow, Real.sq_sqrt (by norm_num)]; norm_num [c_s]
  obtain ⟨h00, h01, h11, -⟩ := abs_inv_upperTriangular_le_of_hasSineGap hgap hQ hR hRpos hF
  have hb0 : invUpperColBound F c_s 0 = 1 := by rw [invUpperColBound_zero_fin, hf0_norm]; norm_num
  have hb1 : invUpperColBound F c_s 1 = 5 := by
    rw [invUpperColBound_one F c_s rfl, show (⟨0, (1 : Fin 2).pos⟩ : Fin 2) = 0 from rfl,
      hf0_norm, hf1_norm, Real.sq_sqrt (by norm_num), Real.sq_sqrt (by norm_num)]
    norm_num [c_s]
  have he0 : ‖WithLp.toLp 2 (E.col 0)‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [E, Matrix.col_apply]
  have he1 : ‖WithLp.toLp 2 (E.col 1)‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [E, Matrix.col_apply]
  have hlen4 : lengthFilterPrefix E F c_s 4 = 2 :=
    le_antisymm (lengthFilterPrefix_le E F c_s 4) <|
      le_lengthFilterPrefix_of_le E F c_s 4 le_rfl <| by
      rw [Fin.sum_univ_two, Fin.sum_univ_two]
      change (‖WithLp.toLp 2 (E.col 0)‖ ^ 2 + ‖WithLp.toLp 2 (E.col 1)‖ ^ 2) *
          (invUpperColBound F c_s 0 + invUpperColBound F c_s 1) ≤ (4 : ℝ) ^ 2
      rw [he0, he1, hb0, hb1]; norm_num
  have hlen2 : lengthFilterPrefix E F c_s 2 = 1 := by
    have hge := le_lengthFilterPrefix_of_le E F c_s 2 (k := 1) (by decide) <| by
      rw [Fin.sum_univ_one, Fin.sum_univ_one]
      change ‖WithLp.toLp 2 (E.col 0)‖ ^ 2 * invUpperColBound F c_s 0 ≤ (2 : ℝ) ^ 2
      rw [he0, hb0]; norm_num
    have hlt := lengthFilterPrefix_lt_of_gt E F c_s 2 (k := 2) le_rfl <| by
      rw [Fin.sum_univ_two, Fin.sum_univ_two]
      change (2 : ℝ) ^ 2 < (‖WithLp.toLp 2 (E.col 0)‖ ^ 2 + ‖WithLp.toLp 2 (E.col 1)‖ ^ 2) *
          (invUpperColBound F c_s 0 + invUpperColBound F c_s 1)
      rw [he0, he1, hb0, hb1]; norm_num
    omega
  have hRinv : R⁻¹ = Matrix.of ![![1, -1], ![0, 1]] := Matrix.inv_eq_right_inv <| by
    ext i j; fin_cases i <;> fin_cases j <;> simp [R, Matrix.mul_apply]
  have hfrob_le : open scoped Matrix.Norms.Frobenius in ‖E‖ * ‖R⁻¹‖ ≤ 4 := by
    open scoped Matrix.Norms.Frobenius in
    refine (sq_le_sq₀ (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (by norm_num)).mp ?_
    rw [mul_pow, frobenius_norm_sq_eq_trace_mul_transpose E,
      frobenius_norm_sq_eq_trace_mul_transpose R⁻¹, hRinv]
    simp [trace, Fin.sum_univ_two, vecHead, vecTail, Function.swap, E]; norm_num
  refine ⟨hgap, hQ, hR, hRpos, hF, h00 0 rfl, h01 0 1 rfl (by decide),
    (h11 1 (by decide)).1, (h11 1 (by decide)).2, hb0, hb1, hlen4, hlen2, hfrob_le⟩

/-- **General `Fin 2 × Fin 1` sharpness criterion for `nonemptyLengthFilterPrefix`**: when
`0 < c_s ≤ 1`, `F.col 0 ≠ 0`, `0 < kappaBar`, `F = Q * R` is positive-diagonal thin QR, and
`‖e₀‖ / ‖f₀‖ > kappaBar`, we have `lengthFilterPrefix = 0`, `nonemptyLengthFilterPrefix = 1`,
and the 1-column extracted matrices violate `‖E_sub‖_F * ‖R_sub⁻¹‖_F ≤ kappaBar`. -/
theorem nonemptyLengthFilterPrefix_sharp_fin_two_fin_one {E F Q : Matrix (Fin 2) (Fin 1) ℝ}
    {R : Matrix (Fin 1) (Fin 1) ℝ} {c_s kappaBar : ℝ}
    (hc_pos : 0 < c_s) (hc_le : c_s ≤ 1) (hf0 : F.col 0 ≠ 0) (hkappa : 0 < kappaBar)
    (hQ : Q.IsUnitaryCols) (hR : R.IsUpperTriangular) (hRpos : ∀ i, 0 < R i i)
    (hF : F = Q * R)
    (hratio : kappaBar < ‖WithLp.toLp 2 (E.col 0)‖ / ‖WithLp.toLp 2 (F.col 0)‖) :
    HasSineGap F c_s ∧ lengthFilterPrefix E F c_s kappaBar = 0 ∧
    nonemptyLengthFilterPrefix E F c_s kappaBar = 1 ∧
    let hk := nonemptyLengthFilterPrefix_le E F c_s kappaBar
    let E_sub := E.submatrix id (Fin.castLE hk)
    let R_sub := R.submatrix (Fin.castLE hk) (Fin.castLE hk)
    open scoped Matrix.Norms.Frobenius in kappaBar < ‖E_sub‖ * ‖R_sub⁻¹‖ := by
  have hgap : HasSineGap F c_s := ⟨hc_pos, hc_le, fun i ↦ by fin_cases i; exact hf0, fun i ↦ by
    fin_cases i; dsimp; rw [qrOrthComponent_zero]
    exact mul_le_of_le_one_left (norm_nonneg _) hc_le⟩
  have hf0_pos := hgap.norm_col_pos 0
  have hlen0 : lengthFilterPrefix E F c_s kappaBar = 0 :=
    lengthFilterPrefix_eq_zero_of_one_lt E F c_s kappaBar Nat.one_pos <| by
      rw [invUpperColBound_zero F c_s rfl, mul_one_div, ← div_pow]
      exact pow_lt_pow_left₀ hratio hkappa.le two_ne_zero
  have hplen1 : nonemptyLengthFilterPrefix E F c_s kappaBar = 1 := by
    rw [nonemptyLengthFilterPrefix_def, ite_eq_right_iff.mpr (fun h ↦ absurd h Nat.one_ne_zero),
      hlen0]
    rfl
  refine ⟨hgap, hlen0, hplen1, ?_⟩
  dsimp only
  have hk1 : Finset.univ = ({⟨0, one_le_nonemptyLengthFilterPrefix E F c_s kappaBar Nat.one_pos⟩} :
      Finset (Fin (nonemptyLengthFilterPrefix E F c_s kappaBar))) := by
    ext t; simp [Fin.ext_iff]; omega
  open scoped Matrix.Norms.Frobenius in
  have hE_eq : ‖E.submatrix id (Fin.castLE (nonemptyLengthFilterPrefix_le E F c_s kappaBar))‖ =
      ‖WithLp.toLp 2 (E.col 0)‖ := (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp <| by
    rw [frobenius_norm_sq_eq_sum_norm_col_sq, hk1, Finset.sum_singleton]; rfl
  have hR_eq : ‖(R.submatrix (Fin.castLE (nonemptyLengthFilterPrefix_le E F c_s kappaBar))
      (Fin.castLE (nonemptyLengthFilterPrefix_le E F c_s kappaBar)))⁻¹‖ =
      ‖WithLp.toLp 2 (F.col 0)‖⁻¹ := by
    have hRsub_eq : R.submatrix (Fin.castLE (nonemptyLengthFilterPrefix_le E F c_s kappaBar))
        (Fin.castLE (nonemptyLengthFilterPrefix_le E F c_s kappaBar)) =
        Matrix.of (fun _ _ : Fin (nonemptyLengthFilterPrefix E F c_s kappaBar) ↦
          ‖WithLp.toLp 2 (F.col 0)‖) := by
      ext i j; have hij : i = j := Fin.ext (by have := i.isLt; have := j.isLt; omega)
      rw [hij, submatrix_apply,
        show Fin.castLE (nonemptyLengthFilterPrefix_le E F c_s kappaBar) j = 0
          from Fin.ext (by have := j.isLt; omega),
        thin_qr_diag_zero_eq_norm_col hQ hR hRpos hF rfl]
      rfl
    have hRsub_inv : (R.submatrix (Fin.castLE (nonemptyLengthFilterPrefix_le E F c_s kappaBar))
        (Fin.castLE (nonemptyLengthFilterPrefix_le E F c_s kappaBar)))⁻¹ =
        Matrix.of (fun _ _ : Fin (nonemptyLengthFilterPrefix E F c_s kappaBar) ↦
          ‖WithLp.toLp 2 (F.col 0)‖⁻¹) := Matrix.inv_eq_right_inv <| by
      ext i j; have hij : i = j := Fin.ext (by have := i.isLt; have := j.isLt; omega)
      rw [hRsub_eq, Matrix.mul_apply, hij, hk1, Finset.sum_singleton]
      simp [mul_inv_cancel₀ hf0_pos.ne']
    open scoped Matrix.Norms.Frobenius in
    refine (sq_eq_sq₀ (norm_nonneg _) (inv_nonneg.mpr hf0_pos.le)).mp ?_
    rw [hRsub_inv, frobenius_norm_sq_eq_sum_norm_col_sq, hk1, Finset.sum_singleton,
      EuclideanSpace.norm_sq_eq, hk1, Finset.sum_singleton]; simp
  rw [hE_eq, hR_eq, ← div_eq_mul_inv]; exact hratio

/-- **Concrete `Fin 2 × Fin 1` sharpness witness** for `nonemptyLengthFilterPrefix`. -/
theorem exists_nonemptyLengthFilterPrefix_fails_fin_two_fin_one :
    ∃ (E F Q : Matrix (Fin 2) (Fin 1) ℝ) (R : Matrix (Fin 1) (Fin 1) ℝ) (c_s kappaBar : ℝ),
      HasSineGap F c_s ∧ Q.IsUnitaryCols ∧ R.IsUpperTriangular ∧ (∀ i, 0 < R i i) ∧
      F = Q * R ∧ 0 < kappaBar ∧ lengthFilterPrefix E F c_s kappaBar = 0 ∧
      nonemptyLengthFilterPrefix E F c_s kappaBar = 1 ∧
      let hk := nonemptyLengthFilterPrefix_le E F c_s kappaBar
      let E_sub := E.submatrix id (Fin.castLE hk)
      let R_sub := R.submatrix (Fin.castLE hk) (Fin.castLE hk)
      open scoped Matrix.Norms.Frobenius in kappaBar < ‖E_sub‖ * ‖R_sub⁻¹‖ := by
  let E : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of ![![2], ![0]]
  let F : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of ![![1], ![0]]
  let R : Matrix (Fin 1) (Fin 1) ℝ := 1
  have hQ : F.IsUnitaryCols := by
    rw [isUnitaryCols_iff]; ext i j; fin_cases i; fin_cases j; simp [F, Matrix.mul_apply]
  have hR : R.IsUpperTriangular := fun i j hij ↦ by fin_cases i; fin_cases j; simp at hij
  have hRpos : ∀ i : Fin 1, 0 < R i i := fun i ↦ by fin_cases i; simp [R]
  have hf0 : F.col 0 ≠ 0 := fun h ↦ by have h0 := congrFun h 0; simp [F, Matrix.col_apply] at h0
  have he0_norm : ‖WithLp.toLp 2 (E.col 0)‖ = 2 := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]; simp [E, Matrix.col_apply]
  have hf0_norm : ‖WithLp.toLp 2 (F.col 0)‖ = 1 := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]; simp [F, Matrix.col_apply]
  obtain ⟨hgap, hl, hpl, hfail⟩ :=
    nonemptyLengthFilterPrefix_sharp_fin_two_fin_one (E := E) (F := F)
      (Q := F) (R := R) zero_lt_one le_rfl hf0 zero_lt_one hQ hR hRpos (by simp [R])
      (by rw [he0_norm, hf0_norm]; norm_num)
  exact ⟨E, F, F, R, 1, 1, hgap, hQ, hR, hRpos, by simp [R], zero_lt_one, hl, hpl, hfail⟩

end Witnesses

end Matrix
