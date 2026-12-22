module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Int.Interval
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Algebra.Field.GeomSum
import Mathlib.Analysis.Complex.Trigonometric

/-!
# Affine Kac--Peterson Alcoves, Twists, and Modular $S$-Matrices

Defines the integrable weight alcoves, Casimir ribbon twists, and Kac--Peterson modular
$S$-matrices for the affine Lie algebras $\mathfrak{sl}_2$, $\mathfrak{so}_{2r+1}$ ($r \ge 2$),
$\mathfrak{so}_{2r}$ ($r \ge 4$), and $\mathfrak{g}_2$, and establishes discrete sine
orthogonality, adjoint even-spin orthogonality at odd levels, order-$2$ boson invariants for
$\mathfrak{sl}_2$ at level $4N$ and $\mathfrak{so}_{2r}$ at level $4$, and the complete $4 \times 4$
Weyl determinant identification of $\mathrm{Spin}(8)_1$.

## Main declarations

- Affine $\mathfrak{sl}_2$: `sl2Alcove`, `sl2Alcove_card`, `sl2Twist`, `sl2SMatrixKP`, `sl2SMatrix`,
  `sl2QDim`, `sl2SMatrixKP_zero_zero_pos`, `sl2SMatrixKP_zero_zero_ne_zero`, `sl2QDim_pos`,
  `sl2QDim_zero`, `sl2SMatrixKP_symm`, `sl2SMatrix_symm`, `sl2SMatrix_zero_left`,
  `sl2SMatrix_zero_right`, `sl2Twist_zero`, `norm_sl2Twist`, `sl2SMatrixKP_orthog`,
  `sl2_sum_qdim_sq`, `sl2SMatrixKP_reflect`, `sl2SMatrix_reflect`, `sl2AdjointSet`,
  `sl2AdjointSet_card`, `sl2SMatrixKP_adjoint_orthog`, `sl2SMatrix_adjoint_orthog`,
  `sl2_adjoint_sum_qdim_sq`, `sl2Boson`, `sl2Boson_ne_zero`, `sl2QDim_sl2Boson`,
  `sl2Twist_sl2Boson`, `sl2SMatrix_sl2Boson`, `sl2SMatrix_fourMul_reflect`, `sl2_level8_core_dim`,
  `sl2Twist_eight_zero`, `sl2Twist_eight_four`, `sl2Twist_eight_two`, `sl2Twist_eight_six`.
- Affine $\mathfrak{so}_{2r+1}$: `IsSoOddAlcove`, `soOddAlcove`, `soOddUnit`,
  `isSoOddAlcove_zero_witness`, `not_isSoOddAlcove_mixed_parity`, `soOddTwiceShifted`, `soOddTwist`,
  `soOddSMatrixKP`, `soOddSMatrixKP_symm`, `soOddSMatrix`, `soOddSMatrix_symm`,
  `soOddAlcove_card_2_4`.
- Affine $\mathfrak{so}_{2r}$ and $\mathrm{Spin}(8)_1$: `IsSoEvenAlcove`, `soEvenAlcove`,
  `soEvenUnit`, `soEvenBoson`, `isSoEvenAlcove_boson_witness`, `not_isSoEvenAlcove_mixed_parity`,
  `soEvenTwiceShifted`, `soEvenAngle`, `soEvenTwist`, `soEvenCosDet`, `soEvenCosDet_symm`,
  `soEvenSinDet`, `soEvenSinDet_symm`, `soEvenSMatrixKP`, `soEvenSMatrixKP_symm`, `soEvenSMatrix`,
  `soEvenSMatrix_symm`, `soEvenAlcove41Equiv`, `soEvenAlcove_card_4_1`, `soEvenCosDet_4_1`,
  `soEvenSinDet_4_1`, `soEvenSMatrixKP_4_1`, `soEvenSMatrixKP_4_1_zero_zero`, `soEvenSMatrix_4_1`,
  `soEvenTwist_4_1`, `soEvenBoson_ne_unit`, `soEvenTwist_level4_boson`,
  `soEvenSMatrixKP_level4_boson_even`, `soEvenSMatrixKP_level4_boson_odd`,
  `soEvenSMatrix_level4_boson_even`, `soEvenSMatrix_level4_boson_odd`.
- Affine $\mathfrak{g}_2$: `g2Alcove`, `g2Unit`, `g2Twist`, `g2WeightForm`, `g2WeylOrbit`,
  `g2WeylSign`, `g2SMatrixKP`, `g2SMatrixKP_symm`, `g2SMatrix`, `g2SMatrix_symm`,
  `g2Alcove_card_1`, `g2Alcove_card_3`.

## References

* Takahilo Tanaka, Yu Nakayama, *Infinitely many new renormalization group flows between
  Virasoro minimal models from non-invertible symmetries*, arXiv:2407.21353 (2025) (source
  licensed under CC BY 4.0).
-/

@[expose] public section

namespace CategoryTheory

/-! ### Trigonometric Parity Helpers -/
private lemma cos_even_mul_pi_sub (q : ℤ) (x : ℝ) :
    Real.cos ((2 * q : ℤ) * Real.pi - x) = Real.cos x := by
  have h : ((2 * q : ℤ) : ℝ) * Real.pi - x = -x + (q : ℝ) * (2 * Real.pi) := by push_cast; ring
  rw [h, Real.cos_add_int_mul_two_pi, Real.cos_neg]
private lemma cos_odd_mul_pi_sub (q : ℤ) (x : ℝ) :
    Real.cos ((2 * q + 1 : ℤ) * Real.pi - x) = -Real.cos x := by
  have h : ((2 * q + 1 : ℤ) : ℝ) * Real.pi - x =
      (-x + Real.pi) + (q : ℝ) * (2 * Real.pi) := by push_cast; ring
  rw [h, Real.cos_add_int_mul_two_pi, Real.cos_add_pi, Real.cos_neg]
private lemma sin_nat_succ_mul_pi_sub (n : ℕ) (x : ℝ) :
    Real.sin (((n : ℝ) + 1) * Real.pi - x) = (-1 : ℝ) ^ n * Real.sin x := by
  induction n with
  | zero => simp [Real.sin_pi_sub]
  | succ n ih =>
    have h : (((n + 1 : ℕ) : ℝ) + 1) * Real.pi - x =
        (((n : ℝ) + 1) * Real.pi - x) + Real.pi := by push_cast; ring
    rw [h, Real.sin_add_pi, ih, pow_succ]; ring
private lemma cos_nat_mul_pi_sub (n : ℕ) (x : ℝ) :
    Real.cos ((n : ℝ) * Real.pi - x) = (-1 : ℝ) ^ n * Real.cos x := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h : ((n + 1 : ℕ) : ℝ) * Real.pi - x = ((n : ℝ) * Real.pi - x) + Real.pi := by
      push_cast; ring
    rw [h, Real.cos_add_pi, ih, pow_succ]; ring
private lemma cos_sub_nat_mul_pi (n : ℕ) (x : ℝ) :
    Real.cos (x - (n : ℝ) * Real.pi) = (-1 : ℝ) ^ n * Real.cos x := by
  rw [← Real.cos_neg, neg_sub, cos_nat_mul_pi_sub]

/-! ### Affine $\mathfrak{sl}_2$ Kac--Peterson Data -/
/-- The level-$k$ integrable weight alcove $P_+^k(\mathfrak{sl}_2) = \{0, \dots, k\}$. -/
abbrev sl2Alcove (k : ℕ) : Type := Fin (k + 1)
/-- Cardinality of the level-$k$ integrable alcove for $\mathfrak{sl}_2$. -/
theorem sl2Alcove_card (k : ℕ) : Fintype.card (sl2Alcove k) = k + 1 := Fintype.card_fin (k + 1)
/-- Casimir ribbon twist $\theta_j = \exp(\pi i j(j+2) / (2(k+2)))$ for $\mathfrak{sl}_2$ at
level $k$. -/
noncomputable def sl2Twist (k : ℕ) (j : sl2Alcove k) : ℂ :=
  Complex.exp (Real.pi * Complex.I * ((j.val : ℂ) * ((j.val : ℂ) + 2)) / (2 * ((k : ℂ) + 2)))
/-- Definitional unfolding of `sl2Twist`. -/
lemma sl2Twist_def (k : ℕ) (j : sl2Alcove k) : sl2Twist k j =
    Complex.exp (Real.pi * Complex.I * ((j.val : ℂ) * ((j.val : ℂ) + 2)) / (2 * ((k : ℂ) + 2))) :=
      rfl
/-- Unitary Kac--Peterson $S$-matrix $S^{\mathrm{KP}}_{j, \ell} = \sqrt{2 / (k + 2)}
\sin(\pi (j + 1)(\ell + 1) / (k + 2))$ for $\mathfrak{sl}_2$ at level $k$. -/
noncomputable def sl2SMatrixKP (k : ℕ) (j l : sl2Alcove k) : ℝ :=
  Real.sqrt (2 / ((k : ℝ) + 2)) *
    Real.sin (Real.pi * ((j.val : ℝ) + 1) * ((l.val : ℝ) + 1) / ((k : ℝ) + 2))
/-- Definitional unfolding of `sl2SMatrixKP`. -/
lemma sl2SMatrixKP_def (k : ℕ) (j l : sl2Alcove k) : sl2SMatrixKP k j l =
    Real.sqrt (2 / ((k : ℝ) + 2)) *
      Real.sin (Real.pi * ((j.val : ℝ) + 1) * ((l.val : ℝ) + 1) / ((k : ℝ) + 2)) := rfl
/-- Normalized modular $S$-matrix $S_{j, \ell} = S^{\mathrm{KP}}_{j, \ell} / S^{\mathrm{KP}}_{0, 0}$
for $\mathfrak{sl}_2$ at level $k$. -/
noncomputable def sl2SMatrix (k : ℕ) (j l : sl2Alcove k) : ℝ :=
  sl2SMatrixKP k j l / sl2SMatrixKP k 0 0
/-- Definitional unfolding of `sl2SMatrix`. -/
lemma sl2SMatrix_def (k : ℕ) (j l : sl2Alcove k) :
    sl2SMatrix k j l = sl2SMatrixKP k j l / sl2SMatrixKP k 0 0 := rfl
/-- Quantum dimension $d_j = S_{0, j}$ for $\mathfrak{sl}_2$ at level $k$. -/
noncomputable def sl2QDim (k : ℕ) (j : sl2Alcove k) : ℝ := sl2SMatrix k 0 j
/-- Definitional unfolding of `sl2QDim`. -/
lemma sl2QDim_def (k : ℕ) (j : sl2Alcove k) : sl2QDim k j = sl2SMatrix k 0 j := rfl
/-- Positivity of $S^{\mathrm{KP}}_{0, 0}$ for $\mathfrak{sl}_2$ at every level $k$. -/
theorem sl2SMatrixKP_zero_zero_pos (k : ℕ) : 0 < sl2SMatrixKP k 0 0 := by
  rw [sl2SMatrixKP_def]
  have hm : (0 : ℝ) < (k : ℝ) + 2 := by positivity
  refine mul_pos (Real.sqrt_pos.mpr (by positivity)) ?_
  simp only [Fin.val_zero, Nat.cast_zero, zero_add, mul_one]
  refine Real.sin_pos_of_pos_of_lt_pi (div_pos Real.pi_pos hm) ?_
  rw [div_lt_iff₀ hm]; nlinarith [Real.pi_pos, Nat.cast_nonneg (α := ℝ) k]
/-- Nonvanishing of $S^{\mathrm{KP}}_{0, 0}$ for $\mathfrak{sl}_2$ at every level $k$. -/
theorem sl2SMatrixKP_zero_zero_ne_zero (k : ℕ) : sl2SMatrixKP k 0 0 ≠ 0 :=
  (sl2SMatrixKP_zero_zero_pos k).ne'
/-- Explicit sine-ratio formula for the quantum dimension $d_j$ of $\mathfrak{sl}_2$. -/
theorem sl2QDim_eq_div_sin (k : ℕ) (j : sl2Alcove k) :
    sl2QDim k j =
      Real.sin (Real.pi * ((j.val : ℝ) + 1) / ((k : ℝ) + 2)) /
        Real.sin (Real.pi / ((k : ℝ) + 2)) := by
  rw [sl2QDim_def, sl2SMatrix_def, sl2SMatrixKP_def, sl2SMatrixKP_def]
  have hsq : Real.sqrt (2 / ((k : ℝ) + 2)) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  simp only [Fin.val_zero, Nat.cast_zero, zero_add, mul_one]
  exact mul_div_mul_left _ _ hsq
/-- Positivity of every quantum dimension $d_j$ for $\mathfrak{sl}_2$ at level $k$. -/
theorem sl2QDim_pos (k : ℕ) (j : sl2Alcove k) : 0 < sl2QDim k j := by
  rw [sl2QDim_eq_div_sin]
  have hm : (0 : ℝ) < (k : ℝ) + 2 := by positivity
  have hjm : (j.val : ℝ) + 1 < (k : ℝ) + 2 := by exact_mod_cast (by omega : j.val + 1 < k + 2)
  refine div_pos ?_ ?_
  · refine Real.sin_pos_of_pos_of_lt_pi (div_pos (mul_pos Real.pi_pos (by positivity)) hm) ?_
    rw [div_lt_iff₀ hm]; nlinarith [Real.pi_pos]
  · refine Real.sin_pos_of_pos_of_lt_pi (div_pos Real.pi_pos hm) ?_
    rw [div_lt_iff₀ hm]; nlinarith [Real.pi_pos, Nat.cast_nonneg (α := ℝ) k]
/-- The vacuum representation has quantum dimension $1$. -/
@[simp] theorem sl2QDim_zero (k : ℕ) : sl2QDim k 0 = 1 := by
  rw [sl2QDim_def, sl2SMatrix_def, div_self (sl2SMatrixKP_zero_zero_ne_zero k)]
/-- Symmetry of the unitary Kac--Peterson $S$-matrix for $\mathfrak{sl}_2$. -/
theorem sl2SMatrixKP_symm (k : ℕ) (j l : sl2Alcove k) :
    sl2SMatrixKP k j l = sl2SMatrixKP k l j := by simp only [sl2SMatrixKP_def]; congr 2; ring
/-- Symmetry of the normalized $S$-matrix for $\mathfrak{sl}_2$. -/
theorem sl2SMatrix_symm (k : ℕ) (j l : sl2Alcove k) :
    sl2SMatrix k j l = sl2SMatrix k l j := by simp only [sl2SMatrix_def, sl2SMatrixKP_symm]
/-- Vacuum row of the normalized $\mathfrak{sl}_2$ $S$-matrix. -/
@[simp] theorem sl2SMatrix_zero_left (k : ℕ) (j : sl2Alcove k) :
    sl2SMatrix k 0 j = sl2QDim k j := rfl
/-- Vacuum column of the normalized $\mathfrak{sl}_2$ $S$-matrix. -/
@[simp] theorem sl2SMatrix_zero_right (k : ℕ) (j : sl2Alcove k) :
    sl2SMatrix k j 0 = sl2QDim k j := by rw [sl2SMatrix_symm, sl2SMatrix_zero_left]
/-- The vacuum ribbon twist equals $1$. -/
@[simp] theorem sl2Twist_zero (k : ℕ) : sl2Twist k 0 = 1 := by simp [sl2Twist_def]
/-- Every $\mathfrak{sl}_2$ Casimir twist lies on the unit circle. -/
@[simp] theorem norm_sl2Twist (k : ℕ) (j : sl2Alcove k) : ‖sl2Twist k j‖ = 1 := by
  rw [sl2Twist_def]
  have harg :
      Real.pi * Complex.I * ((j.val : ℂ) * ((j.val : ℂ) + 2)) / (2 * ((k : ℂ) + 2)) =
        (((Real.pi * ((j.val : ℝ) * ((j.val : ℝ) + 2)) / (2 * ((k : ℝ) + 2))) : ℝ) : ℂ) *
          Complex.I := by push_cast; ring
  rw [harg]; exact Complex.norm_exp_ofReal_mul_I _
private lemma sum_cos_even_zero {m : ℕ} (hm : 0 < m) {d : ℤ} (hd0 : d ≠ 0)
    (hdm : |d| < (m : ℤ)) :
    ∑ t ∈ Finset.range m, Real.cos (2 * Real.pi * (d : ℝ) * (t : ℝ) / (m : ℝ)) = 0 := by
  set z : ℂ := Complex.exp (2 * Real.pi * (d : ℂ) / (m : ℂ) * Complex.I) with hz
  have hmC : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  have hz_ne : z ≠ 1 := by
    rw [hz, ne_eq, Complex.exp_eq_one_iff]
    rintro ⟨n, hn⟩
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    have h2piI : (2 : ℂ) * Real.pi * Complex.I ≠ 0 :=
      mul_ne_zero (mul_ne_zero two_ne_zero hpi) Complex.I_ne_zero
    have h1 : (d : ℂ) / (m : ℂ) = (n : ℂ) := mul_left_cancel₀ h2piI <| by
      calc (2 * (Real.pi : ℂ) * Complex.I) * ((d : ℂ) / (m : ℂ))
          = 2 * Real.pi * (d : ℂ) / (m : ℂ) * Complex.I := by ring
        _ = (n : ℂ) * (2 * Real.pi * Complex.I) := hn
        _ = (2 * (Real.pi : ℂ) * Complex.I) * (n : ℂ) := by ring
    have h3 : d = n * (m : ℤ) := by exact_mod_cast (div_eq_iff hmC).mp h1
    have h4 : |d| = |n| * (m : ℤ) := by rw [h3, abs_mul, abs_of_pos (Int.natCast_pos.mpr hm)]
    have hn0 : n ≠ 0 := fun h ↦ by rw [h, zero_mul] at h3; exact hd0 h3
    have h1le : 1 ≤ |n| := Int.one_le_abs hn0
    nlinarith
  have hzm : z ^ m = 1 := by
    rw [hz, ← Complex.exp_natCast_mul]
    have harg : (m : ℂ) * (2 * Real.pi * (d : ℂ) / (m : ℂ) * Complex.I) =
        (d : ℂ) * (2 * Real.pi * Complex.I) := by field_simp [hmC]
    rw [harg]; exact Complex.exp_int_mul_two_pi_mul_I d
  have hre : (∑ t ∈ Finset.range m, z ^ t).re = 0 := by
    rw [geom_sum_eq hz_ne, hzm, sub_self, zero_div]; rfl
  rw [Complex.re_sum] at hre
  convert hre using 1
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  rw [hz, ← Complex.exp_natCast_mul]
  have harg : (t : ℂ) * (2 * Real.pi * (d : ℂ) / (m : ℂ) * Complex.I) =
      (((2 * Real.pi * (d : ℝ) * (t : ℝ) / (m : ℝ)) : ℝ) : ℂ) * Complex.I := by push_cast; ring
  rw [harg, Complex.exp_ofReal_mul_I_re]
private lemma sum_cos_ico_even {m : ℕ} (hm : 0 < m) {d : ℤ} (hd0 : d ≠ 0) (hdm : |d| < (m : ℤ)) :
    ∑ t ∈ Finset.Ico 1 m,
      Real.cos (Real.pi * ((2 * d : ℤ) : ℝ) * (t : ℝ) / (m : ℝ)) = -1 := by
  have hsplit : Finset.range m = insert 0 (Finset.Ico 1 m) := by
    ext t; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
  have heq :
      ∑ t ∈ Finset.range m, Real.cos (Real.pi * ((2 * d : ℤ) : ℝ) * (t : ℝ) / (m : ℝ)) = 0 := by
    rw [← sum_cos_even_zero hm hd0 hdm]
    refine Finset.sum_congr rfl fun t _ ↦ ?_; congr 1; push_cast; ring
  rw [hsplit, Finset.sum_insert (by simp)] at heq
  simp only [Nat.cast_zero, mul_zero, zero_div, Real.cos_zero] at heq
  linarith
private lemma sum_cos_ico_odd {m : ℕ} (hm : 0 < m) {r : ℤ} (hr : Odd r) :
    ∑ t ∈ Finset.Ico 1 m, Real.cos (Real.pi * (r : ℝ) * (t : ℝ) / (m : ℝ)) = 0 := by
  have hmR : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  rcases hr with ⟨q, rfl⟩
  have hneg : ∀ t ∈ Finset.Ico 1 m,
      Real.cos (Real.pi * ((2 * q + 1 : ℤ) : ℝ) * ((m - t : ℕ) : ℝ) / (m : ℝ)) =
        -Real.cos (Real.pi * ((2 * q + 1 : ℤ) : ℝ) * (t : ℝ) / (m : ℝ)) := by
    intro t ht
    rw [Nat.cast_sub (Finset.mem_Ico.mp ht).2.le]
    have harg : Real.pi * ((2 * q + 1 : ℤ) : ℝ) * ((m : ℝ) - (t : ℝ)) / (m : ℝ) =
        ((2 * q + 1 : ℤ) : ℝ) * Real.pi -
          Real.pi * ((2 * q + 1 : ℤ) : ℝ) * (t : ℝ) / (m : ℝ) := by field_simp [hmR]
    rw [harg, cos_odd_mul_pi_sub]
  have hsum_eq :
      ∑ t ∈ Finset.Ico 1 m,
          Real.cos (Real.pi * ((2 * q + 1 : ℤ) : ℝ) * (t : ℝ) / (m : ℝ)) =
        -(∑ t ∈ Finset.Ico 1 m,
          Real.cos (Real.pi * ((2 * q + 1 : ℤ) : ℝ) * (t : ℝ) / (m : ℝ))) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_bij (fun t _ ↦ m - t) (fun t ht ↦ ?_) (fun a ha b hb hab ↦ ?_)
      (fun t ht ↦ ?_) (fun t ht ↦ by linarith [hneg t ht])
    · rw [Finset.mem_Ico] at ht ⊢; omega
    · rw [Finset.mem_Ico] at ha hb; omega
    · rw [Finset.mem_Ico] at ht
      exact ⟨m - t, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
  linarith
/-- Discrete sine orthogonality for the $\mathfrak{sl}_2$ Kac--Peterson $S$-matrix. -/
theorem sl2SMatrixKP_orthog (k : ℕ) (a b : sl2Alcove k) :
    ∑ l : sl2Alcove k, sl2SMatrixKP k a l * sl2SMatrixKP k b l = if a = b then 1 else 0 := by
  set m : ℕ := k + 2 with hm_def
  set r₁ : ℤ := (a.val : ℤ) - (b.val : ℤ) with hr₁
  set r₂ : ℤ := (a.val : ℤ) + (b.val : ℤ) + 2 with hr₂
  have hm_pos : 0 < m := by omega
  have hmR : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm_pos
  have hcast_m : ((k : ℝ) + 2) = (m : ℝ) := by simp [hm_def]
  have hsq : Real.sqrt (2 / (m : ℝ)) * Real.sqrt (2 / (m : ℝ)) = 2 / (m : ℝ) :=
    Real.mul_self_sqrt (by positivity)
  have hstep :
      ∑ l : sl2Alcove k, sl2SMatrixKP k a l * sl2SMatrixKP k b l =
        (1 / (m : ℝ)) *
          ((∑ t ∈ Finset.Ico 1 m, Real.cos (Real.pi * (r₁ : ℝ) * (t : ℝ) / (m : ℝ))) -
            ∑ t ∈ Finset.Ico 1 m, Real.cos (Real.pi * (r₂ : ℝ) * (t : ℝ) / (m : ℝ))) := by
    rw [← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_bij (fun l _ ↦ l.val + 1) (fun l _ ↦ by rw [Finset.mem_Ico]; omega)
      (fun _ _ _ _ h ↦ Fin.ext (by omega)) (fun t ht ↦ ?_) (fun l _ ↦ ?_)
    · rw [Finset.mem_Ico] at ht
      exact ⟨⟨t - 1, by omega⟩, Finset.mem_univ _, by dsimp; omega⟩
    · simp only [sl2SMatrixKP_def, hcast_m, Nat.cast_add, Nat.cast_one]
      have h1 : Real.pi * (r₁ : ℝ) * ((l.val : ℝ) + 1) / (m : ℝ) =
          Real.pi * ((a.val : ℝ) + 1) * ((l.val : ℝ) + 1) / (m : ℝ) -
            Real.pi * ((b.val : ℝ) + 1) * ((l.val : ℝ) + 1) / (m : ℝ) := by
              rw [hr₁]; push_cast; ring
      have h2 : Real.pi * (r₂ : ℝ) * ((l.val : ℝ) + 1) / (m : ℝ) =
          Real.pi * ((a.val : ℝ) + 1) * ((l.val : ℝ) + 1) / (m : ℝ) +
            Real.pi * ((b.val : ℝ) + 1) * ((l.val : ℝ) + 1) / (m : ℝ) := by
              rw [hr₂]; push_cast; ring
      rw [h1, h2, Real.cos_sub, Real.cos_add]
      have hfac :
          Real.sqrt (2 / (m : ℝ)) * Real.sin (Real.pi * ((a.val : ℝ) + 1) * ((l.val : ℝ) + 1) / m) *
              (Real.sqrt (2 / (m : ℝ)) *
                Real.sin (Real.pi * ((b.val : ℝ) + 1) * ((l.val : ℝ) + 1) / m)) =
            (Real.sqrt (2 / (m : ℝ)) * Real.sqrt (2 / (m : ℝ))) *
              (Real.sin (Real.pi * ((a.val : ℝ) + 1) * ((l.val : ℝ) + 1) / m) *
                Real.sin (Real.pi * ((b.val : ℝ) + 1) * ((l.val : ℝ) + 1) / m)) := by ring
      rw [hfac, hsq]; ring
  rw [hstep]
  by_cases hpar : Even r₁
  · rcases hpar with ⟨d, hd⟩
    have hr₁_eq : r₁ = 2 * d := by omega
    set d₂ : ℤ := d + (b.val : ℤ) + 1
    have hr₂_eq : r₂ = 2 * d₂ := by omega
    have ha : (a.val : ℤ) < (k : ℤ) + 1 := by exact_mod_cast a.isLt
    have hb : (b.val : ℤ) < (k : ℤ) + 1 := by exact_mod_cast b.isLt
    have hsum2 :
        ∑ t ∈ Finset.Ico 1 m, Real.cos (Real.pi * (r₂ : ℝ) * (t : ℝ) / (m : ℝ)) = -1 := by
      rw [hr₂_eq]
      exact sum_cos_ico_even hm_pos (by omega) (by rw [abs_of_pos (by omega : 0 < d₂)]; omega)
    by_cases hab : a = b
    · subst hab
      have hr₁0 : r₁ = 0 := sub_self _
      have hsum1 : ∑ t ∈ Finset.Ico 1 m,
          Real.cos (Real.pi * (r₁ : ℝ) * (t : ℝ) / (m : ℝ)) = (m : ℝ) - 1 := by
        simp only [hr₁0, Int.cast_zero, mul_zero, zero_mul, zero_div, Real.cos_zero,
          Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, mul_one]
        rw [Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one]
      rw [hsum1, hsum2, ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
      field_simp [hmR.ne']; ring
    · have hsum1 :
          ∑ t ∈ Finset.Ico 1 m, Real.cos (Real.pi * (r₁ : ℝ) * (t : ℝ) / (m : ℝ)) = -1 := by
        rw [hr₁_eq]
        exact sum_cos_ico_even hm_pos (fun h ↦ hab (Fin.ext (by omega))) (by rw [abs_lt]; omega)
      rw [hsum1, hsum2, ite_eq_right_iff.mpr fun h ↦ absurd h hab]; ring
  · have hodd1 : Odd r₁ := Int.not_even_iff_odd.mp hpar
    have hodd2 : Odd r₂ := by rcases hodd1 with ⟨q, hq⟩; exact ⟨q + (b.val : ℤ) + 1, by omega⟩
    have hab : a ≠ b := fun h ↦ hpar (by subst h; simp [hr₁])
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hab,
      sum_cos_ico_odd hm_pos hodd1, sum_cos_ico_odd hm_pos hodd2]; ring
/-- Total global dimension $\sum_{j=0}^k d_j^2 = (k + 2) / (2 \sin^2(\pi / (k + 2)))$ for
$\mathfrak{sl}_2$ at level $k$. -/
theorem sl2_sum_qdim_sq (k : ℕ) :
    ∑ j : sl2Alcove k, sl2QDim k j ^ 2 =
      ((k : ℝ) + 2) / (2 * Real.sin (Real.pi / ((k : ℝ) + 2)) ^ 2) := by
  have horth := sl2SMatrixKP_orthog k 0 0
  simp only [↓reduceIte] at horth
  have hsum : ∑ j : sl2Alcove k, sl2QDim k j ^ 2 = (1 : ℝ) / sl2SMatrixKP k 0 0 ^ 2 := by
    have h : ∑ j : sl2Alcove k, sl2QDim k j ^ 2 =
        (∑ j : sl2Alcove k, sl2SMatrixKP k 0 j * sl2SMatrixKP k 0 j) *
          (sl2SMatrixKP k 0 0 ^ 2)⁻¹ := by
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [sl2QDim_def, sl2SMatrix_def]; ring
    rw [h, horth, one_mul, one_div]
  rw [hsum, sl2SMatrixKP_def]
  simp only [Fin.val_zero, Nat.cast_zero, zero_add, mul_one]
  have hm : (0 : ℝ) < (k : ℝ) + 2 := by positivity
  rw [mul_pow, Real.sq_sqrt (by positivity)]; field_simp [hm.ne']
/-- Reflection symmetry $S^{\mathrm{KP}}_{k - j, \ell} = (-1)^\ell S^{\mathrm{KP}}_{j, \ell}$
for $\mathfrak{sl}_2$. -/
theorem sl2SMatrixKP_reflect (k : ℕ) (j l : sl2Alcove k) :
    sl2SMatrixKP k j.rev l = (-1 : ℝ) ^ l.val * sl2SMatrixKP k j l := by
  simp only [sl2SMatrixKP_def, Fin.val_rev]
  rw [show k + 1 - (j.val + 1) = k - j.val by omega, Nat.cast_sub (by omega : j.val ≤ k)]
  have hm : ((k : ℝ) + 2) ≠ 0 := by positivity
  have harg : Real.pi * ((k : ℝ) - (j.val : ℝ) + 1) * ((l.val : ℝ) + 1) / ((k : ℝ) + 2) =
      ((l.val : ℝ) + 1) * Real.pi -
        Real.pi * ((j.val : ℝ) + 1) * ((l.val : ℝ) + 1) / ((k : ℝ) + 2) := by field_simp [hm]; ring
  rw [harg, sin_nat_succ_mul_pi_sub]; ring
/-- Reflection symmetry $S_{k - j, \ell} = (-1)^\ell S_{j, \ell}$ for the normalized
$\mathfrak{sl}_2$ $S$-matrix. -/
theorem sl2SMatrix_reflect (k : ℕ) (j l : sl2Alcove k) :
    sl2SMatrix k j.rev l = (-1 : ℝ) ^ l.val * sl2SMatrix k j l := by
  simp only [sl2SMatrix_def, sl2SMatrixKP_reflect]; ring

/-! ### Adjoint Even-Spin Subcategory $\mathrm{PSU}(2)_{2n+1}$ -/
/-- The adjoint even-spin subset $\{0, 2, \dots, 2n\} \subseteq P_+^{2n+1}(\mathfrak{sl}_2)$ at odd
level $k = 2n + 1$. -/
def sl2AdjointSet (n : ℕ) : Finset (sl2Alcove (2 * n + 1)) :=
  Finset.univ.filter fun j : sl2Alcove (2 * n + 1) ↦ Even j.val
/-- Membership characterization for `sl2AdjointSet n`: `j` lies in the adjoint set iff `j.1` is
even. -/
lemma mem_sl2AdjointSet_iff {n : ℕ} {j : sl2Alcove (2 * n + 1)} :
    j ∈ sl2AdjointSet n ↔ Even j.val := by simp [sl2AdjointSet]
/-- Cardinality of the adjoint even-spin set at odd level $2n + 1$. -/
theorem sl2AdjointSet_card (n : ℕ) : (sl2AdjointSet n).card = n + 1 := by
  have hbij : (sl2AdjointSet n).card = (Finset.univ : Finset (Fin (n + 1))).card := by
    refine Finset.card_bij (fun j _ ↦ ⟨j.val / 2, by omega⟩) (fun _ _ ↦ Finset.mem_univ _)
      (fun a ha b hb hab ↦ ?_) (fun i _ ↦ ?_)
    · rcases mem_sl2AdjointSet_iff.mp ha with ⟨p, hp⟩
      rcases mem_sl2AdjointSet_iff.mp hb with ⟨q, hq⟩
      have hval : a.val / 2 = b.val / 2 := congrArg Fin.val hab
      exact Fin.ext (by omega)
    · refine ⟨⟨2 * i.val, by omega⟩, mem_sl2AdjointSet_iff.mpr ⟨i.val, by dsimp; omega⟩, ?_⟩
      exact Fin.ext (by simp)
  rw [hbij, Finset.card_fin]
/-- Orthogonality of the Kac--Peterson $S$-matrix restricted to the adjoint even-spin set
at odd level $2n + 1$. -/
theorem sl2SMatrixKP_adjoint_orthog (n : ℕ) {a b : sl2Alcove (2 * n + 1)}
    (ha : a ∈ sl2AdjointSet n) (hb : b ∈ sl2AdjointSet n) :
    ∑ l ∈ sl2AdjointSet n,
        sl2SMatrixKP (2 * n + 1) a l * sl2SMatrixKP (2 * n + 1) b l =
      if a = b then 1 / 2 else 0 := by
  have h1 := sl2SMatrixKP_orthog (2 * n + 1) a b
  have h2 := sl2SMatrixKP_orthog (2 * n + 1) a.rev b
  have hrev_ne : a.rev ≠ b := by
    intro h
    rcases mem_sl2AdjointSet_iff.mp ha with ⟨p, hp⟩
    rcases mem_sl2AdjointSet_iff.mp hb with ⟨q, hq⟩
    have hval := congrArg Fin.val h; simp only [Fin.val_rev] at hval; omega
  rw [ite_eq_right_iff.mpr fun h ↦ absurd h hrev_ne] at h2
  have h2' : ∑ l : sl2Alcove (2 * n + 1),
      (-1 : ℝ) ^ l.val * (sl2SMatrixKP (2 * n + 1) a l * sl2SMatrixKP (2 * n + 1) b l) = 0 := by
    convert h2 using 2 with l; rw [sl2SMatrixKP_reflect]; ring
  have hcomb :
      2 * ∑ l ∈ sl2AdjointSet n, sl2SMatrixKP (2 * n + 1) a l * sl2SMatrixKP (2 * n + 1) b l =
        (∑ l : sl2Alcove (2 * n + 1),
            sl2SMatrixKP (2 * n + 1) a l * sl2SMatrixKP (2 * n + 1) b l) +
          ∑ l : sl2Alcove (2 * n + 1),
            (-1 : ℝ) ^ l.val * (sl2SMatrixKP (2 * n + 1) a l * sl2SMatrixKP (2 * n + 1) b l) := by
    rw [Finset.mul_sum, sl2AdjointSet, Finset.sum_filter, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    by_cases hl : Even l.val
    · simp only [hl, ↓reduceIte, hl.neg_one_pow]; ring
    · simp only [hl, ↓reduceIte, (Nat.not_even_iff_odd.mp hl).neg_one_pow]; ring
  rw [h1, h2', add_zero] at hcomb
  split_ifs at hcomb ⊢ <;> linarith
/-- Sum of squared quantum dimensions on the adjoint even-spin set at odd level $2n + 1$. -/
theorem sl2_adjoint_sum_qdim_sq (n : ℕ) :
    ∑ l ∈ sl2AdjointSet n, sl2QDim (2 * n + 1) l ^ 2 =
      ((2 * n + 1 : ℕ) + 2 : ℝ) /
        (4 * Real.sin (Real.pi / (((2 * n + 1 : ℕ) : ℝ) + 2)) ^ 2) := by
  have h0 : (0 : sl2Alcove (2 * n + 1)) ∈ sl2AdjointSet n := mem_sl2AdjointSet_iff.mpr ⟨0, rfl⟩
  have horth := sl2SMatrixKP_adjoint_orthog n h0 h0
  simp only [↓reduceIte] at horth
  have hsum : ∑ l ∈ sl2AdjointSet n, sl2QDim (2 * n + 1) l ^ 2 =
      (1 / 2 : ℝ) / sl2SMatrixKP (2 * n + 1) 0 0 ^ 2 := by
    have h : ∑ l ∈ sl2AdjointSet n, sl2QDim (2 * n + 1) l ^ 2 =
        (∑ l ∈ sl2AdjointSet n,
            sl2SMatrixKP (2 * n + 1) 0 l * sl2SMatrixKP (2 * n + 1) 0 l) *
          (sl2SMatrixKP (2 * n + 1) 0 0 ^ 2)⁻¹ := by
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun l _ ↦ by rw [sl2QDim_def, sl2SMatrix_def]; ring
    rw [h, horth, ← div_eq_mul_inv]
  rw [hsum, sl2SMatrixKP_def]
  simp only [Fin.val_zero, Nat.cast_zero, zero_add, mul_one]
  have hm : (0 : ℝ) < ((2 * n + 1 : ℕ) : ℝ) + 2 := by positivity
  rw [mul_pow, Real.sq_sqrt (by positivity)]; field_simp [hm.ne']; ring
/-- Normalized $S$-matrix orthogonality on the adjoint even-spin set at odd level $2n + 1$. -/
theorem sl2SMatrix_adjoint_orthog (n : ℕ) {a b : sl2Alcove (2 * n + 1)}
    (ha : a ∈ sl2AdjointSet n) (hb : b ∈ sl2AdjointSet n) :
    ∑ l ∈ sl2AdjointSet n,
        sl2SMatrix (2 * n + 1) a l * sl2SMatrix (2 * n + 1) b l =
      if a = b then ∑ l ∈ sl2AdjointSet n, sl2QDim (2 * n + 1) l ^ 2 else 0 := by
  have horth := sl2SMatrixKP_adjoint_orthog n ha hb
  have h0 : (0 : sl2Alcove (2 * n + 1)) ∈ sl2AdjointSet n := mem_sl2AdjointSet_iff.mpr ⟨0, rfl⟩
  have horth0 := sl2SMatrixKP_adjoint_orthog n h0 h0
  simp only [↓reduceIte] at horth0
  have hdiv :
      ∑ l ∈ sl2AdjointSet n, sl2SMatrix (2 * n + 1) a l * sl2SMatrix (2 * n + 1) b l =
        (∑ l ∈ sl2AdjointSet n,
            sl2SMatrixKP (2 * n + 1) a l * sl2SMatrixKP (2 * n + 1) b l) *
          (sl2SMatrixKP (2 * n + 1) 0 0 ^ 2)⁻¹ := by
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun l _ ↦ by rw [sl2SMatrix_def, sl2SMatrix_def]; ring
  rw [hdiv, horth]
  split_ifs with hab
  · rw [← horth0, Finset.sum_mul]
    exact Finset.sum_congr rfl fun l _ ↦ by rw [sl2QDim_def, sl2SMatrix_def]; ring
  · simp

/-! ### Level-$4N$ Order-$2$ Boson Invariants for $\mathfrak{sl}_2$ -/
/-- The order-$2$ simple-current boson $b = 4N \in P_+^{4N}(\mathfrak{sl}_2)$. -/
def sl2Boson (N : ℕ) : sl2Alcove (4 * N) := ⟨4 * N, Nat.lt_succ_self (4 * N)⟩
/-- Definitional unfolding of `sl2Boson`. -/
lemma sl2Boson_def (N : ℕ) : sl2Boson N = ⟨4 * N, Nat.lt_succ_self (4 * N)⟩ := rfl
/-- Underlying natural-number coordinate of `sl2Boson N`. -/
@[simp] lemma sl2Boson_val (N : ℕ) : (sl2Boson N).val = 4 * N := rfl
/-- The level-$4N$ boson is nontrivial whenever $N \ge 1$. -/
theorem sl2Boson_ne_zero {N : ℕ} (hN : 0 < N) : sl2Boson N ≠ 0 := fun h ↦ by
  have hval := congrArg Fin.val h; simp only [sl2Boson_val, Fin.val_zero] at hval; omega
/-- The level-$4N$ boson has quantum dimension $1$. -/
@[simp] theorem sl2QDim_sl2Boson (N : ℕ) : sl2QDim (4 * N) (sl2Boson N) = 1 := by
  have hrev : sl2Boson N = (0 : sl2Alcove (4 * N)).rev := by ext; simp
  rw [sl2QDim_def, sl2SMatrix_symm, hrev, sl2SMatrix_reflect]; simp
/-- The level-$4N$ boson has trivial ribbon twist $\theta_{4N} = 1$. -/
@[simp] theorem sl2Twist_sl2Boson (N : ℕ) : sl2Twist (4 * N) (sl2Boson N) = 1 := by
  rw [sl2Twist_def, sl2Boson_val]
  have hm : (4 * (N : ℂ) + 2) ≠ 0 := by
    have : (0 : ℝ) < 4 * (N : ℝ) + 2 := by positivity
    exact_mod_cast this.ne'
  have harg :
      Real.pi * Complex.I * (((4 * N : ℕ) : ℂ) * (((4 * N : ℕ) : ℂ) + 2)) /
          (2 * (((4 * N : ℕ) : ℂ) + 2)) =
        (N : ℂ) * (2 * Real.pi * Complex.I) := by
    push_cast; field_simp [hm]; ring
  rw [harg]; exact Complex.exp_nat_mul_two_pi_mul_I N
/-- Braiding phase $S_{4N, \ell} = (-1)^\ell d_\ell$ of the level-$4N$ boson. -/
theorem sl2SMatrix_sl2Boson (N : ℕ) (l : sl2Alcove (4 * N)) :
    sl2SMatrix (4 * N) (sl2Boson N) l = (-1 : ℝ) ^ l.val * sl2QDim (4 * N) l := by
  have hrev : sl2Boson N = (0 : sl2Alcove (4 * N)).rev := by ext; simp
  rw [hrev, sl2SMatrix_reflect, sl2SMatrix_zero_left]
/-- Level-$4N$ reflection identity $S_{4N - j, \ell} = (-1)^\ell S_{j, \ell}$. -/
theorem sl2SMatrix_fourMul_reflect (N : ℕ) (j l : sl2Alcove (4 * N)) :
    sl2SMatrix (4 * N) ⟨4 * N - j.val, by omega⟩ l =
      (-1 : ℝ) ^ l.val * sl2SMatrix (4 * N) j l := by
  have hrev : (⟨4 * N - j.val, by omega⟩ : sl2Alcove (4 * N)) = j.rev := by ext; simp [Fin.val_rev]
  rw [hrev, sl2SMatrix_reflect]
/-- At level $8 = 4 \cdot 2$, the condensed core dimension $(4 \cdot 2 + 2) /
(8 \sin^2(\pi / 10))$ equals $((5 + \sqrt{5}) / 2)^2 = \dim(\mathrm{Fib})^2$. -/
theorem sl2_level8_core_dim :
    (4 * 2 + 2 : ℝ) / (8 * Real.sin (Real.pi / (4 * 2 + 2)) ^ 2) =
      ((5 + Real.sqrt 5) / 2) ^ 2 := by
  have hcos : Real.cos (Real.pi / 5) = (1 + Real.sqrt 5) / 4 := Real.cos_pi_div_five
  have hpyth := Real.sin_sq_add_cos_sq (Real.pi / (4 * 2 + 2))
  rw [show Real.pi / 5 = 2 * (Real.pi / (4 * 2 + 2)) by ring, Real.cos_two_mul] at hcos
  have hsin2 : 8 * Real.sin (Real.pi / (4 * 2 + 2)) ^ 2 = 3 - Real.sqrt 5 := by linarith
  have hsq5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hpos : (0 : ℝ) < 3 - Real.sqrt 5 := by
    have : Real.sqrt 5 < 3 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
    linarith
  rw [hsin2, div_eq_iff hpos.ne']; nlinarith [hsq5]
/-- Level-$8$ twist at spin $0$. -/
theorem sl2Twist_eight_zero : sl2Twist 8 (0 : sl2Alcove 8) = 1 := sl2Twist_zero 8
/-- Level-$8$ twist at spin $4$: $\theta_4 = e^{-4\pi i / 5}$. -/
theorem sl2Twist_eight_four :
    sl2Twist 8 ⟨4, by omega⟩ = Complex.exp (-(4 : ℂ) * Real.pi * Complex.I / 5) := by
  rw [sl2Twist_def]; simp only [Nat.cast_ofNat]
  rw [show Real.pi * Complex.I * ((4 : ℂ) * ((4 : ℂ) + 2)) / (2 * ((8 : ℂ) + 2)) =
      (-(4 : ℂ) * Real.pi * Complex.I / 5) + 2 * Real.pi * Complex.I by ring,
    Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
/-- Level-$8$ twist at spin $2$: $\theta_2 = e^{2\pi i / 5}$. -/
theorem sl2Twist_eight_two :
    sl2Twist 8 ⟨2, by omega⟩ = Complex.exp (2 * Real.pi * Complex.I / 5) := by
  rw [sl2Twist_def]; simp only [Nat.cast_ofNat]; congr 1; ring
/-- Level-$8$ twist at spin $6$: $\theta_6 = e^{2\pi i / 5}$. -/
theorem sl2Twist_eight_six :
    sl2Twist 8 ⟨6, by omega⟩ = Complex.exp (2 * Real.pi * Complex.I / 5) := by
  rw [sl2Twist_def]; simp only [Nat.cast_ofNat]
  rw [show Real.pi * Complex.I * ((6 : ℂ) * ((6 : ℂ) + 2)) / (2 * ((8 : ℂ) + 2)) =
      (2 * Real.pi * Complex.I / 5) + 2 * Real.pi * Complex.I by ring,
    Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]

/-! ### Affine $\mathfrak{so}_{2r+1}$ Kac--Peterson Data ($r \ge 2$) -/
/-- Integrable alcove predicate for $\mathfrak{so}_{2r+1}$ at level $k$ in doubled coordinates
$w = 2\lambda \in \mathbb{Z}^r$: all coordinates share parity, $0 \le w_a \le 2k$,
$w_0 \ge \dots \ge w_{r-1}$, and $w_0 + w_1 \le 2k$ when $r \ge 2$. -/
def IsSoOddAlcove (r k : ℕ) (w : Fin r → ℤ) : Prop :=
  (∀ a b : Fin r, w a % 2 = w b % 2) ∧ (∀ a : Fin r, 0 ≤ w a ∧ w a ≤ 2 * (k : ℤ)) ∧
    (∀ a b : Fin r, a ≤ b → w b ≤ w a) ∧ (∀ h : 1 < r, w ⟨0, by omega⟩ + w ⟨1, h⟩ ≤ 2 * (k : ℤ))
/-- Definitional unfolding of `IsSoOddAlcove`. -/
lemma isSoOddAlcove_iff (r k : ℕ) (w : Fin r → ℤ) : IsSoOddAlcove r k w ↔
    (∀ a b : Fin r, w a % 2 = w b % 2) ∧ (∀ a : Fin r, 0 ≤ w a ∧ w a ≤ 2 * (k : ℤ)) ∧
      (∀ a b : Fin r, a ≤ b → w b ≤ w a) ∧
      (∀ h : 1 < r, w ⟨0, by omega⟩ + w ⟨1, h⟩ ≤ 2 * (k : ℤ)) := Iff.rfl
/-- Decidability of the $\mathfrak{so}_{2r+1}$ alcove membership predicate `IsSoOddAlcove r k`. -/
instance instDecidablePredIsSoOddAlcove (r k : ℕ) : DecidablePred (IsSoOddAlcove r k) :=
  fun w ↦ decidable_of_iff _ (isSoOddAlcove_iff r k w).symm
/-- The level-$k$ integrable weight alcove $P_+^k(\mathfrak{so}_{2r+1})$ in doubled coordinates
$w = 2\lambda$. -/
abbrev soOddAlcove (r k : ℕ) : Type := { w : Fin r → ℤ // IsSoOddAlcove r k w }
/-- Finite enumeration of `soOddAlcove r k` inside $[0, 2k]^r$. -/
instance instFintypeSoOddAlcove (r k : ℕ) : Fintype (soOddAlcove r k) :=
  Fintype.subtype
    ((Fintype.piFinset fun _ : Fin r ↦ Finset.Icc (0 : ℤ) (2 * (k : ℤ))).filter (IsSoOddAlcove r k))
    (fun w ↦ by
      simp only [Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_Icc, and_iff_right_iff_imp]
      intro hw a; exact hw.2.1 a)
/-- Non-vacuity witness: the zero weight lies in $P_+^k(\mathfrak{so}_{2r+1})$. -/
theorem isSoOddAlcove_zero_witness (r k : ℕ) : IsSoOddAlcove r k 0 := by
  refine ⟨fun _ _ ↦ rfl, fun _ ↦ ⟨le_rfl, ?_⟩, fun _ _ _ ↦ le_rfl, fun _ ↦ by simp⟩
  simp only [Pi.zero_apply]; omega
/-- The vacuum weight $0 \in P_+^k(\mathfrak{so}_{2r+1})$. -/
def soOddUnit (r k : ℕ) : soOddAlcove r k := ⟨0, isSoOddAlcove_zero_witness r k⟩
/-- Underlying weight vector of the $\mathfrak{so}_{2r+1}$ vacuum `soOddUnit r k`. -/
@[simp] lemma soOddUnit_val (r k : ℕ) : (soOddUnit r k).val = 0 := rfl
/-- Non-tautology witness: mixed-parity vectors never lie in $P_+^k(\mathfrak{so}_{2r+1})$
for $r \ge 2$. -/
theorem not_isSoOddAlcove_mixed_parity {r : ℕ} (hr : 1 < r) (k : ℕ) :
    ¬ IsSoOddAlcove r k (fun a ↦ if a.val = 0 then 1 else 0) := fun hw ↦ by
  have h := hw.1 ⟨0, by omega⟩ ⟨1, hr⟩; norm_num at h
/-- Doubled $\rho$-shifted weight $2(\lambda_a + \rho_a) = w_a + 2r - 2a - 1$ for
$\mathfrak{so}_{2r+1}$. -/
def soOddTwiceShifted (r k : ℕ) (w : soOddAlcove r k) (a : Fin r) : ℤ :=
  w.val a + (2 * (r : ℤ) - 2 * (a.val : ℤ) - 1)
/-- Definitional unfolding of `soOddTwiceShifted`. -/
lemma soOddTwiceShifted_def (r k : ℕ) (w : soOddAlcove r k) (a : Fin r) :
    soOddTwiceShifted r k w a = w.val a + (2 * (r : ℤ) - 2 * (a.val : ℤ) - 1) := rfl
/-- Casimir ribbon twist $\theta_\lambda = \exp(\pi i \langle \lambda, \lambda + 2\rho \rangle /
(k + 2r - 1))$ for $\mathfrak{so}_{2r+1}$ at level $k$. -/
noncomputable def soOddTwist (r k : ℕ) (w : soOddAlcove r k) : ℂ :=
  Complex.exp (Real.pi * Complex.I *
    (∑ a : Fin r, (w.val a : ℂ) * ((w.val a : ℂ) + 2 * (2 * (r : ℂ) - 2 * (a.val : ℂ) - 1))) /
      (4 * ((k : ℂ) + 2 * (r : ℂ) - 1)))
/-- Definitional unfolding of `soOddTwist`. -/
lemma soOddTwist_def (r k : ℕ) (w : soOddAlcove r k) : soOddTwist r k w =
    Complex.exp (Real.pi * Complex.I *
      (∑ a : Fin r, (w.val a : ℂ) * ((w.val a : ℂ) + 2 * (2 * (r : ℂ) - 2 * (a.val : ℂ) - 1))) /
        (4 * ((k : ℂ) + 2 * (r : ℂ) - 1))) := rfl
/-- Unitary Kac--Peterson $S$-matrix for $\mathfrak{so}_{2r+1}$ at level $k$. -/
noncomputable def soOddSMatrixKP (r k : ℕ) (w v : soOddAlcove r k) : ℝ :=
  ((-1 : ℝ) ^ (r * (r - 1) / 2) * (2 : ℝ) ^ (r - 1) /
      ((k : ℝ) + 2 * (r : ℝ) - 1) ^ ((r : ℝ) / 2)) *
    Matrix.det (Matrix.of fun a b : Fin r ↦
      Real.sin (Real.pi * (soOddTwiceShifted r k w a : ℝ) * (soOddTwiceShifted r k v b : ℝ) /
        (2 * ((k : ℝ) + 2 * (r : ℝ) - 1))))
/-- Definitional unfolding of `soOddSMatrixKP`. -/
lemma soOddSMatrixKP_def (r k : ℕ) (w v : soOddAlcove r k) : soOddSMatrixKP r k w v =
    ((-1 : ℝ) ^ (r * (r - 1) / 2) * (2 : ℝ) ^ (r - 1) /
        ((k : ℝ) + 2 * (r : ℝ) - 1) ^ ((r : ℝ) / 2)) *
      Matrix.det (Matrix.of fun a b : Fin r ↦
        Real.sin (Real.pi * (soOddTwiceShifted r k w a : ℝ) *
          (soOddTwiceShifted r k v b : ℝ) / (2 * ((k : ℝ) + 2 * (r : ℝ) - 1)))) := rfl
/-- Symmetry of the unitary Kac--Peterson $S$-matrix for $\mathfrak{so}_{2r+1}$. -/
theorem soOddSMatrixKP_symm (r k : ℕ) (w v : soOddAlcove r k) :
    soOddSMatrixKP r k w v = soOddSMatrixKP r k v w := by
  simp only [soOddSMatrixKP_def]; congr 1; rw [← Matrix.det_transpose]
  congr 1; ext a b; simp only [Matrix.transpose_apply, Matrix.of_apply]; congr 1; ring
/-- Normalized modular $S$-matrix $S_{w, v} = S^{\mathrm{KP}}_{w, v} / S^{\mathrm{KP}}_{0, 0}$
for $\mathfrak{so}_{2r+1}$ at level $k$. -/
noncomputable def soOddSMatrix (r k : ℕ) (w v : soOddAlcove r k) : ℝ :=
  soOddSMatrixKP r k w v / soOddSMatrixKP r k (soOddUnit r k) (soOddUnit r k)
/-- Definitional unfolding of `soOddSMatrix`. -/
lemma soOddSMatrix_def (r k : ℕ) (w v : soOddAlcove r k) : soOddSMatrix r k w v =
    soOddSMatrixKP r k w v / soOddSMatrixKP r k (soOddUnit r k) (soOddUnit r k) := rfl
/-- Symmetry of the normalized $S$-matrix for $\mathfrak{so}_{2r+1}$. -/
theorem soOddSMatrix_symm (r k : ℕ) (w v : soOddAlcove r k) :
    soOddSMatrix r k w v = soOddSMatrix r k v w := by
  simp only [soOddSMatrix_def, soOddSMatrixKP_symm]
/-- The level-$4$ integrable alcove of $\mathfrak{so}_5$ has exact cardinality $15$. -/
theorem soOddAlcove_card_2_4 : Fintype.card (soOddAlcove 2 4) = 15 := by
  change ((Fintype.piFinset fun _ : Fin 2 ↦ Finset.Icc (0 : ℤ) (2 * (4 : ℤ))).filter
    (IsSoOddAlcove 2 4)).card = 15
  decide

/-! ### Affine $\mathfrak{so}_{2r}$ Kac--Peterson Data ($r \ge 4$) -/
/-- Integrable alcove predicate for $\mathfrak{so}_{2r}$ at level $k$ in doubled coordinates
$w = 2\lambda \in \mathbb{Z}^r$: all coordinates share parity, $|w_a| \le 2k$,
$|w_b| \le w_a$ for $a < b$, and $w_0 + w_1 \le 2k$ when $r \ge 2$. -/
def IsSoEvenAlcove (r k : ℕ) (w : Fin r → ℤ) : Prop :=
  (∀ a b : Fin r, w a % 2 = w b % 2) ∧ (∀ a : Fin r, |w a| ≤ 2 * (k : ℤ)) ∧
    (∀ a b : Fin r, a < b → |w b| ≤ w a) ∧ (∀ h : 1 < r, w ⟨0, by omega⟩ + w ⟨1, h⟩ ≤ 2 * (k : ℤ))
/-- Definitional unfolding of `IsSoEvenAlcove`. -/
lemma isSoEvenAlcove_iff (r k : ℕ) (w : Fin r → ℤ) : IsSoEvenAlcove r k w ↔
    (∀ a b : Fin r, w a % 2 = w b % 2) ∧ (∀ a : Fin r, |w a| ≤ 2 * (k : ℤ)) ∧
      (∀ a b : Fin r, a < b → |w b| ≤ w a) ∧
      (∀ h : 1 < r, w ⟨0, by omega⟩ + w ⟨1, h⟩ ≤ 2 * (k : ℤ)) := Iff.rfl
/-- Decidability of the $\mathfrak{so}_{2r}$ alcove membership predicate `IsSoEvenAlcove r k`. -/
instance instDecidablePredIsSoEvenAlcove (r k : ℕ) : DecidablePred (IsSoEvenAlcove r k) :=
  fun w ↦ decidable_of_iff _ (isSoEvenAlcove_iff r k w).symm
/-- The level-$k$ integrable weight alcove $P_+^k(\mathfrak{so}_{2r})$ in doubled coordinates
$w = 2\lambda$. -/
abbrev soEvenAlcove (r k : ℕ) : Type := { w : Fin r → ℤ // IsSoEvenAlcove r k w }
/-- Finite enumeration of `soEvenAlcove r k` inside $[-2k, 2k]^r$. -/
instance instFintypeSoEvenAlcove (r k : ℕ) : Fintype (soEvenAlcove r k) :=
  Fintype.subtype
    ((Fintype.piFinset fun _ : Fin r ↦ Finset.Icc (-(2 * (k : ℤ))) (2 * (k : ℤ))).filter
      (IsSoEvenAlcove r k))
    (fun w ↦ by
      simp only [Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_Icc, and_iff_right_iff_imp]
      intro hw a; exact abs_le.mp (hw.2.1 a))
/-- The vacuum weight $0 \in P_+^k(\mathfrak{so}_{2r})$. -/
def soEvenUnit (r k : ℕ) : soEvenAlcove r k :=
  ⟨0, ⟨fun _ _ ↦ rfl, fun _ ↦ by simp, fun _ _ _ ↦ by simp, fun _ ↦ by simp⟩⟩
/-- Underlying weight vector of the $\mathfrak{so}_{2r}$ vacuum `soEvenUnit r k`. -/
@[simp] lemma soEvenUnit_val (r k : ℕ) : (soEvenUnit r k).val = 0 := rfl
/-- Non-vacuity witness: the vector simple current $(k, 0, \dots, 0)$ (in doubled coordinates
$(2k, 0, \dots, 0)$) lies in $P_+^k(\mathfrak{so}_{2r})$. -/
theorem isSoEvenAlcove_boson_witness (r k : ℕ) :
    IsSoEvenAlcove r k (fun a ↦ if a.val = 0 then 2 * (k : ℤ) else 0) := by
  refine ⟨fun a b ↦ ?_, fun a ↦ ?_, fun a b hab ↦ ?_, fun _ ↦ by simp⟩
  · dsimp only; split_ifs <;> omega
  · dsimp only; split_ifs <;> simp
  · dsimp only; have hb : b.val ≠ 0 := by omega
    simp only [hb, ↓reduceIte, abs_zero]; split_ifs <;> omega
/-- The vector simple-current weight $(k, 0, \dots, 0) \in P_+^k(\mathfrak{so}_{2r})$
(an order-$2$ boson at even level $k$, in particular $k = 4$). -/
def soEvenBoson (r k : ℕ) : soEvenAlcove r k :=
  ⟨fun a ↦ if a.val = 0 then 2 * (k : ℤ) else 0, isSoEvenAlcove_boson_witness r k⟩
/-- Coordinates of the $\mathfrak{so}_{2r}$ vector simple current `soEvenBoson r k`. -/
@[simp] lemma soEvenBoson_val (r k : ℕ) (a : Fin r) :
    (soEvenBoson r k).val a = if a.val = 0 then 2 * (k : ℤ) else 0 := rfl
/-- Non-tautology witness: mixed-parity vectors never lie in $P_+^k(\mathfrak{so}_{2r})$
for $r \ge 2$. -/
theorem not_isSoEvenAlcove_mixed_parity {r : ℕ} (hr : 1 < r) (k : ℕ) :
    ¬ IsSoEvenAlcove r k (fun a ↦ if a.val = 0 then 1 else 0) := fun hw ↦ by
  have h := hw.1 ⟨0, by omega⟩ ⟨1, hr⟩; norm_num at h
/-- Doubled $\rho$-shifted weight $2(\lambda_a + \rho_a) = w_a + 2(r - 1 - a)$ for
$\mathfrak{so}_{2r}$. -/
def soEvenTwiceShifted (r k : ℕ) (w : soEvenAlcove r k) (a : Fin r) : ℤ :=
  w.val a + 2 * ((r : ℤ) - 1 - (a.val : ℤ))
/-- Definitional unfolding of `soEvenTwiceShifted`. -/
lemma soEvenTwiceShifted_def (r k : ℕ) (w : soEvenAlcove r k) (a : Fin r) :
    soEvenTwiceShifted r k w a = w.val a + 2 * ((r : ℤ) - 1 - (a.val : ℤ)) := rfl
/-- Kac--Peterson angle $2\pi \mu_a \nu'_b / m = \pi (2\mu_a)(2\nu'_b) / (2m)$ for
$\mathfrak{so}_{2r}$ at level $k$ ($m = k + 2r - 2$). -/
noncomputable def soEvenAngle (r k : ℕ) (w v : soEvenAlcove r k) (a b : Fin r) : ℝ :=
  Real.pi * (soEvenTwiceShifted r k w a : ℝ) * (soEvenTwiceShifted r k v b : ℝ) /
    (2 * ((k : ℝ) + 2 * (r : ℝ) - 2))
/-- Definitional unfolding of `soEvenAngle`. -/
lemma soEvenAngle_def (r k : ℕ) (w v : soEvenAlcove r k) (a b : Fin r) : soEvenAngle r k w v a b =
    Real.pi * (soEvenTwiceShifted r k w a : ℝ) * (soEvenTwiceShifted r k v b : ℝ) /
      (2 * ((k : ℝ) + 2 * (r : ℝ) - 2)) := rfl
/-- Transposition symmetry of `soEvenAngle` in weight and coordinate pairs. -/
lemma soEvenAngle_symm (r k : ℕ) (w v : soEvenAlcove r k) (a b : Fin r) :
    soEvenAngle r k w v a b = soEvenAngle r k v w b a := by simp only [soEvenAngle_def]; ring
/-- Casimir ribbon twist $\theta_\lambda = \exp(\pi i \langle \lambda, \lambda + 2\rho \rangle /
(k + 2r - 2))$ for $\mathfrak{so}_{2r}$ at level $k$. -/
noncomputable def soEvenTwist (r k : ℕ) (w : soEvenAlcove r k) : ℂ :=
  Complex.exp (Real.pi * Complex.I *
    (∑ a : Fin r, (w.val a : ℂ) * ((w.val a : ℂ) + 4 * ((r : ℂ) - 1 - (a.val : ℂ)))) /
      (4 * ((k : ℂ) + 2 * (r : ℂ) - 2)))
/-- Definitional unfolding of `soEvenTwist`. -/
lemma soEvenTwist_def (r k : ℕ) (w : soEvenAlcove r k) : soEvenTwist r k w =
    Complex.exp (Real.pi * Complex.I *
      (∑ a : Fin r, (w.val a : ℂ) * ((w.val a : ℂ) + 4 * ((r : ℂ) - 1 - (a.val : ℂ)))) /
        (4 * ((k : ℂ) + 2 * (r : ℂ) - 2))) := rfl
/-- Cosine Weyl determinant $C(\mu, \nu') = \det_{a, b}(\cos(2\pi \mu_a \nu'_b / m))$ for
$\mathfrak{so}_{2r}$ at level $k$. -/
noncomputable def soEvenCosDet (r k : ℕ) (w v : soEvenAlcove r k) : ℝ :=
  Matrix.det (Matrix.of fun a b : Fin r ↦ Real.cos (soEvenAngle r k w v a b))
/-- Definitional unfolding of `soEvenCosDet`. -/
lemma soEvenCosDet_def (r k : ℕ) (w v : soEvenAlcove r k) : soEvenCosDet r k w v =
    Matrix.det (Matrix.of fun a b : Fin r ↦ Real.cos (soEvenAngle r k w v a b)) := rfl
/-- Symmetry of the cosine Weyl determinant for $\mathfrak{so}_{2r}$. -/
theorem soEvenCosDet_symm (r k : ℕ) (w v : soEvenAlcove r k) :
    soEvenCosDet r k w v = soEvenCosDet r k v w := by
  rw [soEvenCosDet_def, soEvenCosDet_def, ← Matrix.det_transpose]
  congr 1; ext a b; simp only [Matrix.transpose_apply, Matrix.of_apply, soEvenAngle_symm]
/-- Sine Weyl determinant $D(\mu, \nu') = \det_{a, b}(\sin(2\pi \mu_a \nu'_b / m))$ for
$\mathfrak{so}_{2r}$ at level $k$. -/
noncomputable def soEvenSinDet (r k : ℕ) (w v : soEvenAlcove r k) : ℝ :=
  Matrix.det (Matrix.of fun a b : Fin r ↦ Real.sin (soEvenAngle r k w v a b))
/-- Definitional unfolding of `soEvenSinDet`. -/
lemma soEvenSinDet_def (r k : ℕ) (w v : soEvenAlcove r k) : soEvenSinDet r k w v =
    Matrix.det (Matrix.of fun a b : Fin r ↦ Real.sin (soEvenAngle r k w v a b)) := rfl
/-- Symmetry of the sine Weyl determinant for $\mathfrak{so}_{2r}$. -/
theorem soEvenSinDet_symm (r k : ℕ) (w v : soEvenAlcove r k) :
    soEvenSinDet r k w v = soEvenSinDet r k v w := by
  rw [soEvenSinDet_def, soEvenSinDet_def, ← Matrix.det_transpose]
  congr 1; ext a b; simp only [Matrix.transpose_apply, Matrix.of_apply, soEvenAngle_symm]
/-- Unitary Kac--Peterson $S$-matrix for $\mathfrak{so}_{2r}$ at level $k$. -/
noncomputable def soEvenSMatrixKP (r k : ℕ) (w v : soEvenAlcove r k) : ℂ :=
  (Complex.I ^ (r * (r - 1)) /
      (4 * (((((k : ℝ) + 2 * (r : ℝ) - 2) ^ ((r : ℝ) / 2)) : ℝ) : ℂ))) *
    ((2 : ℂ) ^ r * (soEvenCosDet r k w v : ℂ) +
      (-2 * Complex.I) ^ r * (soEvenSinDet r k w v : ℂ))
/-- Definitional unfolding of `soEvenSMatrixKP`. -/
lemma soEvenSMatrixKP_def (r k : ℕ) (w v : soEvenAlcove r k) : soEvenSMatrixKP r k w v =
    (Complex.I ^ (r * (r - 1)) /
        (4 * (((((k : ℝ) + 2 * (r : ℝ) - 2) ^ ((r : ℝ) / 2)) : ℝ) : ℂ))) *
      ((2 : ℂ) ^ r * (soEvenCosDet r k w v : ℂ) +
        (-2 * Complex.I) ^ r * (soEvenSinDet r k w v : ℂ)) := rfl
/-- Symmetry of the unitary Kac--Peterson $S$-matrix for $\mathfrak{so}_{2r}$. -/
theorem soEvenSMatrixKP_symm (r k : ℕ) (w v : soEvenAlcove r k) :
    soEvenSMatrixKP r k w v = soEvenSMatrixKP r k v w := by
  simp only [soEvenSMatrixKP_def, soEvenCosDet_symm, soEvenSinDet_symm]
/-- Normalized modular $S$-matrix $S_{w, v} = S^{\mathrm{KP}}_{w, v} / S^{\mathrm{KP}}_{0, 0}$
for $\mathfrak{so}_{2r}$ at level $k$. -/
noncomputable def soEvenSMatrix (r k : ℕ) (w v : soEvenAlcove r k) : ℂ :=
  soEvenSMatrixKP r k w v / soEvenSMatrixKP r k (soEvenUnit r k) (soEvenUnit r k)
/-- Definitional unfolding of `soEvenSMatrix`. -/
lemma soEvenSMatrix_def (r k : ℕ) (w v : soEvenAlcove r k) : soEvenSMatrix r k w v =
    soEvenSMatrixKP r k w v / soEvenSMatrixKP r k (soEvenUnit r k) (soEvenUnit r k) := rfl
/-- Symmetry of the normalized $S$-matrix for $\mathfrak{so}_{2r}$. -/
theorem soEvenSMatrix_symm (r k : ℕ) (w v : soEvenAlcove r k) :
    soEvenSMatrix r k w v = soEvenSMatrix r k v w := by
  simp only [soEvenSMatrix_def, soEvenSMatrixKP_symm]
private lemma soEvenSinDet_zero_of_last_zero {r k : ℕ} (hr : 0 < r)
    {w v : soEvenAlcove r k} (hw : w.val ⟨r - 1, by omega⟩ = 0) : soEvenSinDet r k w v = 0 := by
  rw [soEvenSinDet_def]
  refine Matrix.det_eq_zero_of_row_eq_zero ⟨r - 1, by omega⟩ fun b ↦ ?_
  simp only [Matrix.of_apply, soEvenAngle_def, soEvenTwiceShifted_def, hw, zero_add]
  rw [show ((r - 1 : ℕ) : ℤ) = (r : ℤ) - 1 by omega]; simp
private lemma soEvenAngle_boson_zero {r k : ℕ} (hr : 0 < r)
    (hm : (k : ℝ) + 2 * (r : ℝ) - 2 ≠ 0) (v : soEvenAlcove r k) (b : Fin r) :
    soEvenAngle r k (soEvenBoson r k) v ⟨0, hr⟩ b =
      (soEvenTwiceShifted r k v b : ℝ) * Real.pi -
        soEvenAngle r k (soEvenUnit r k) v ⟨0, hr⟩ b := by
  simp only [soEvenAngle_def, soEvenTwiceShifted_def, soEvenBoson_val, soEvenUnit_val,
    Pi.zero_apply, ↓reduceIte, Nat.cast_zero, zero_add]
  push_cast; field_simp [hm]; ring
private lemma soEvenCosDet_boson_even {r k : ℕ} (hr : 0 < r)
    (hm : (k : ℝ) + 2 * (r : ℝ) - 2 ≠ 0) (v : soEvenAlcove r k)
    (hv : ∀ a : Fin r, Even (v.val a)) :
    soEvenCosDet r k (soEvenBoson r k) v = soEvenCosDet r k (soEvenUnit r k) v := by
  rw [soEvenCosDet_def, soEvenCosDet_def]; congr 1; ext a b; simp only [Matrix.of_apply]
  by_cases ha : a.val = 0
  · obtain rfl : a = ⟨0, hr⟩ := Fin.ext ha
    rw [soEvenAngle_boson_zero hr hm]
    rcases hv b with ⟨q, hq⟩
    have hts : soEvenTwiceShifted r k v b = 2 * (q + ((r : ℤ) - 1 - (b.val : ℤ))) := by
      rw [soEvenTwiceShifted_def, hq]; ring
    rw [hts, cos_even_mul_pi_sub]
  · simp only [soEvenAngle_def, soEvenTwiceShifted_def, soEvenBoson_val, soEvenUnit_val,
      Pi.zero_apply, ha, ↓reduceIte]
private lemma soEvenCosDet_boson_odd {r k : ℕ} (hr : 0 < r)
    (hm : (k : ℝ) + 2 * (r : ℝ) - 2 ≠ 0) (v : soEvenAlcove r k)
    (hv : ∀ a : Fin r, Odd (v.val a)) :
    soEvenCosDet r k (soEvenBoson r k) v = -soEvenCosDet r k (soEvenUnit r k) v := by
  rw [soEvenCosDet_def, soEvenCosDet_def]
  set A : Matrix (Fin r) (Fin r) ℝ :=
    Matrix.of fun a b : Fin r ↦ Real.cos (soEvenAngle r k (soEvenUnit r k) v a b)
  set sgn : Fin r → ℝ := fun a ↦ if a.val = 0 then -1 else 1
  have hmat :
      (Matrix.of fun a b : Fin r ↦ Real.cos (soEvenAngle r k (soEvenBoson r k) v a b)) =
        Matrix.of fun a b : Fin r ↦ sgn a * A a b := by
    ext a b; simp only [Matrix.of_apply, A, sgn]
    by_cases ha : a.val = 0
    · obtain rfl : a = ⟨0, hr⟩ := Fin.ext ha
      simp only [↓reduceIte, neg_one_mul]; rw [soEvenAngle_boson_zero hr hm]
      rcases hv b with ⟨q, hq⟩
      have hts : soEvenTwiceShifted r k v b = 2 * (q + ((r : ℤ) - 1 - (b.val : ℤ))) + 1 := by
        rw [soEvenTwiceShifted_def, hq]; ring
      rw [hts, cos_odd_mul_pi_sub]
    · simp only [ha, ↓reduceIte, one_mul, soEvenAngle_def, soEvenTwiceShifted_def,
        soEvenBoson_val, soEvenUnit_val, Pi.zero_apply]
  rw [hmat, Matrix.det_mul_column]
  have hprod : ∏ a : Fin r, sgn a = -1 := by
    rw [Finset.prod_eq_single ⟨0, hr⟩]
    · simp [sgn]
    · intro a _ ha; simp [sgn, show a.val ≠ 0 from fun h ↦ ha (Fin.ext h)]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [hprod, neg_one_mul]

/-! ### Complete $\mathrm{Spin}(8)_1$ $4 \times 4$ Weyl Determinant Identification -/
/-- Canonical bijection $P_+^1(\mathfrak{so}_8) \simeq (\mathbb{Z}/2\mathbb{Z})^2$ sending
$\lambda^{(0)} \mapsto (0, 0)$, $\lambda^{(v)} \mapsto (1, 0)$,
$\lambda^{(s_+)} \mapsto (0, 1)$, and $\lambda^{(s_-)} \mapsto (1, 1)$. -/
def soEvenAlcove41Equiv : soEvenAlcove 4 1 ≃ ZMod 2 × ZMod 2 where
  toFun w :=
    if w.val 0 = 0 then (0, 0) else if w.val 0 = 2 then (1, 0)
    else if w.val 3 = 1 then (0, 1) else (1, 1)
  invFun p :=
    match p.1.val, p.2.val with
    | 0, 0 => soEvenUnit 4 1
    | 1, 0 => soEvenBoson 4 1
    | 0, 1 =>
      ⟨fun _ ↦ 1, ⟨fun _ _ ↦ rfl, fun _ ↦ by norm_num, fun _ _ _ ↦ by norm_num,
        fun _ ↦ by norm_num⟩⟩
    | _, _ =>
      ⟨fun a ↦ if a.val = 3 then -1 else 1,
        ⟨fun a b ↦ by fin_cases a <;> fin_cases b <;> decide,
          fun a ↦ by fin_cases a <;> decide,
          fun a b hab ↦ by fin_cases a <;> fin_cases b <;> simp_all,
          fun _ ↦ by norm_num⟩⟩
  left_inv w := by
    rcases w with ⟨f, hpar, hbd, hdom, hsum⟩
    have h01 := abs_le.mp (hdom 0 1 (by decide))
    have h12 := abs_le.mp (hdom 1 2 (by decide))
    have h23 := abs_le.mp (hdom 2 3 (by decide))
    have hsum' : f 0 + f 1 ≤ 2 := hsum (by decide)
    have hp01 : f 0 % 2 = f 1 % 2 := hpar 0 1
    have hp02 : f 0 % 2 = f 2 % 2 := hpar 0 2
    have hp03 : f 0 % 2 = f 3 % 2 := hpar 0 3
    have h0c : f 0 = 0 ∨ f 0 = 1 ∨ f 0 = 2 := by omega
    rcases h0c with h0 | h0 | h0
    · have h1 : f 1 = 0 := by omega
      have h2 : f 2 = 0 := by omega
      have h3 : f 3 = 0 := by omega
      ext a; simp only [h0, ↓reduceIte]; fin_cases a <;> simp [h0, h1, h2, h3]
    · have h1 : f 1 = 1 := by omega
      have h2 : f 2 = 1 := by omega
      have h3c : f 3 = 1 ∨ f 3 = -1 := by omega
      rcases h3c with h3 | h3
      · ext a; simp only [h0, h3, show (1 : ℤ) ≠ 0 by decide, show (1 : ℤ) ≠ 2 by decide,
          ↓reduceIte]; fin_cases a <;> simp [ZMod.val_one, h0, h1, h2, h3]
      · ext a; simp only [h0, h3, show (1 : ℤ) ≠ 0 by decide, show (1 : ℤ) ≠ 2 by decide,
          show (-1 : ℤ) ≠ 1 by decide, ↓reduceIte]
        fin_cases a <;> simp [ZMod.val_one, h0, h1, h2, h3]
    · have h1 : f 1 = 0 := by omega
      have h2 : f 2 = 0 := by omega
      have h3 : f 3 = 0 := by omega
      ext a; simp only [h0, show (2 : ℤ) ≠ 0 by decide, ↓reduceIte]
      fin_cases a <;> simp [ZMod.val_one, h0, h1, h2, h3]
  right_inv p := by rcases p with ⟨a, b⟩; fin_cases a <;> fin_cases b <;> rfl
/-- `soEvenAlcove41Equiv` sends the $\mathrm{Spin}(8)_1$ vacuum to `(0, 0)`. -/
@[simp] lemma soEvenAlcove41Equiv_unit :
    soEvenAlcove41Equiv (soEvenUnit 4 1) = (0, 0) := by simp [soEvenAlcove41Equiv]
/-- `soEvenAlcove41Equiv` sends the $\mathrm{Spin}(8)_1$ vector fermion to `(1, 0)`. -/
@[simp] lemma soEvenAlcove41Equiv_boson :
    soEvenAlcove41Equiv (soEvenBoson 4 1) = (1, 0) := by simp [soEvenAlcove41Equiv]
/-- The level-$1$ integrable alcove of $\mathfrak{so}_8$ has exact cardinality $4$. -/
theorem soEvenAlcove_card_4_1 : Fintype.card (soEvenAlcove 4 1) = 4 := by
  rw [Fintype.card_congr soEvenAlcove41Equiv, Fintype.card_prod, ZMod.card]
private abbrev spin8Sp : soEvenAlcove 4 1 := soEvenAlcove41Equiv.symm (0, 1)
private abbrev spin8Sm : soEvenAlcove 4 1 := soEvenAlcove41Equiv.symm (1, 1)
private lemma spin8Sp_val (a : Fin 4) : spin8Sp.val a = 1 := rfl
private lemma spin8Sm_val (a : Fin 4) : spin8Sm.val a = if a.val = 3 then -1 else 1 := rfl
private lemma spin8_cases (w : soEvenAlcove 4 1) :
    w = soEvenUnit 4 1 ∨ w = soEvenBoson 4 1 ∨ w = spin8Sp ∨ w = spin8Sm := by
  have h : w = soEvenAlcove41Equiv.symm (soEvenAlcove41Equiv w) :=
    (soEvenAlcove41Equiv.symm_apply_apply w).symm
  rcases hq : soEvenAlcove41Equiv w with ⟨a, b⟩
  rw [hq] at h
  fin_cases a <;> fin_cases b
  · left; exact h
  · right; right; left; exact h
  · right; left; exact h
  · right; right; right; exact h
private lemma spin8_cos_sum :
    Real.cos (2 * Real.pi / 7) + Real.cos (4 * Real.pi / 7) + Real.cos (6 * Real.pi / 7) =
      -(1 / 2) := by
  have hs : 0 < Real.sin (Real.pi / 7) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
  have h1 : 2 * Real.sin (Real.pi / 7) * Real.cos (2 * Real.pi / 7) =
      Real.sin (3 * Real.pi / 7) - Real.sin (Real.pi / 7) := by
    have ha := Real.sin_add (2 * Real.pi / 7) (Real.pi / 7)
    have hb := Real.sin_sub (2 * Real.pi / 7) (Real.pi / 7)
    rw [show 2 * Real.pi / 7 + Real.pi / 7 = 3 * Real.pi / 7 by ring] at ha
    rw [show 2 * Real.pi / 7 - Real.pi / 7 = Real.pi / 7 by ring] at hb; linarith
  have h2 : 2 * Real.sin (Real.pi / 7) * Real.cos (4 * Real.pi / 7) =
      Real.sin (5 * Real.pi / 7) - Real.sin (3 * Real.pi / 7) := by
    have ha := Real.sin_add (4 * Real.pi / 7) (Real.pi / 7)
    have hb := Real.sin_sub (4 * Real.pi / 7) (Real.pi / 7)
    rw [show 4 * Real.pi / 7 + Real.pi / 7 = 5 * Real.pi / 7 by ring] at ha
    rw [show 4 * Real.pi / 7 - Real.pi / 7 = 3 * Real.pi / 7 by ring] at hb; linarith
  have h3 : 2 * Real.sin (Real.pi / 7) * Real.cos (6 * Real.pi / 7) =
      -Real.sin (5 * Real.pi / 7) := by
    have ha := Real.sin_add (6 * Real.pi / 7) (Real.pi / 7)
    have hb := Real.sin_sub (6 * Real.pi / 7) (Real.pi / 7)
    rw [show 6 * Real.pi / 7 + Real.pi / 7 = Real.pi by ring, Real.sin_pi] at ha
    rw [show 6 * Real.pi / 7 - Real.pi / 7 = 5 * Real.pi / 7 by ring] at hb; linarith
  have htot : 2 * Real.sin (Real.pi / 7) *
      (Real.cos (2 * Real.pi / 7) + Real.cos (4 * Real.pi / 7) +
        Real.cos (6 * Real.pi / 7) + 1 / 2) = 0 := by linarith
  linarith [(mul_eq_zero.mp htot).resolve_left (by linarith)]
private lemma spin8_cosDet_unit_unit :
    soEvenCosDet 4 1 (soEvenUnit 4 1) (soEvenUnit 4 1) = 49 / 8 := by
  set c1 : ℝ := Real.cos (2 * Real.pi / 7)
  set c2 : ℝ := Real.cos (4 * Real.pi / 7)
  set c3 : ℝ := Real.cos (6 * Real.pi / 7)
  have hsum : c1 + c2 + c3 = -(1 / 2) := spin8_cos_sum
  have h8 : Real.cos (8 * Real.pi / 7) = c3 := by
    rw [show 8 * Real.pi / 7 = 2 * Real.pi - 6 * Real.pi / 7 by ring, Real.cos_two_pi_sub]
  have h10 : Real.cos (10 * Real.pi / 7) = c2 := by
    rw [show 10 * Real.pi / 7 = 2 * Real.pi - 4 * Real.pi / 7 by ring, Real.cos_two_pi_sub]
  have h12 : Real.cos (12 * Real.pi / 7) = c1 := by
    rw [show 12 * Real.pi / 7 = 2 * Real.pi - 2 * Real.pi / 7 by ring, Real.cos_two_pi_sub]
  have h18 : Real.cos (18 * Real.pi / 7) = c2 := by
    rw [show 18 * Real.pi / 7 = 4 * Real.pi / 7 + 2 * Real.pi by ring, Real.cos_add_two_pi]
  have h11 : 2 * c1 ^ 2 = 1 + c2 := by
    have h := Real.cos_two_mul (2 * Real.pi / 7)
    rw [show 2 * (2 * Real.pi / 7) = 4 * Real.pi / 7 by ring] at h; linarith
  have h22 : 2 * c2 ^ 2 = 1 + c3 := by
    have h := Real.cos_two_mul (4 * Real.pi / 7)
    rw [show 2 * (4 * Real.pi / 7) = 8 * Real.pi / 7 by ring, h8] at h; linarith
  have h33 : 2 * c3 ^ 2 = 1 + c1 := by
    have h := Real.cos_two_mul (6 * Real.pi / 7)
    rw [show 2 * (6 * Real.pi / 7) = 12 * Real.pi / 7 by ring, h12] at h; linarith
  have h12p : 2 * c1 * c2 = c1 + c3 := by
    have ha := Real.cos_add (4 * Real.pi / 7) (2 * Real.pi / 7)
    have hb := Real.cos_sub (4 * Real.pi / 7) (2 * Real.pi / 7)
    rw [show 4 * Real.pi / 7 + 2 * Real.pi / 7 = 6 * Real.pi / 7 by ring] at ha
    rw [show 4 * Real.pi / 7 - 2 * Real.pi / 7 = 2 * Real.pi / 7 by ring] at hb; linarith
  have h13p : 2 * c1 * c3 = c2 + c3 := by
    have ha := Real.cos_add (6 * Real.pi / 7) (2 * Real.pi / 7)
    have hb := Real.cos_sub (6 * Real.pi / 7) (2 * Real.pi / 7)
    rw [show 6 * Real.pi / 7 + 2 * Real.pi / 7 = 8 * Real.pi / 7 by ring, h8] at ha
    rw [show 6 * Real.pi / 7 - 2 * Real.pi / 7 = 4 * Real.pi / 7 by ring] at hb; linarith
  have h23p : 2 * c2 * c3 = c1 + c2 := by
    have ha := Real.cos_add (6 * Real.pi / 7) (4 * Real.pi / 7)
    have hb := Real.cos_sub (6 * Real.pi / 7) (4 * Real.pi / 7)
    rw [show 6 * Real.pi / 7 + 4 * Real.pi / 7 = 10 * Real.pi / 7 by ring, h10] at ha
    rw [show 6 * Real.pi / 7 - 4 * Real.pi / 7 = 2 * Real.pi / 7 by ring] at hb; linarith
  set M : Matrix (Fin 4) (Fin 4) ℝ := Matrix.of fun a b : Fin 4 ↦
    match a.val, b.val with
    | 0, 0 => c2 | 0, 1 => c1 | 0, 2 => c3 | 0, 3 => 1
    | 1, 0 => c1 | 1, 1 => c3 | 1, 2 => c2 | 1, 3 => 1
    | 2, 0 => c3 | 2, 1 => c2 | 2, 2 => c1 | 2, 3 => 1
    | _, _ => 1
  have hMeq :
      (Matrix.of fun a b : Fin 4 ↦
        Real.cos (soEvenAngle 4 1 (soEvenUnit 4 1) (soEvenUnit 4 1) a b)) = M := by
    ext a b
    fin_cases a <;> fin_cases b <;>
      simp only [M, Matrix.of_apply, soEvenAngle_def, soEvenTwiceShifted_def, soEvenUnit_val,
        Pi.zero_apply, zero_add]
    · rw [← h18]; congr 1; push_cast; ring
    · rw [← h12]; congr 1; push_cast; ring
    · exact congrArg Real.cos (by push_cast; ring)
    · rw [← Real.cos_zero]; congr 1; push_cast; ring
    · rw [← h12]; congr 1; push_cast; ring
    · rw [← h8]; congr 1; push_cast; ring
    · exact congrArg Real.cos (by push_cast; ring)
    · rw [← Real.cos_zero]; congr 1; push_cast; ring
    · exact congrArg Real.cos (by push_cast; ring)
    · exact congrArg Real.cos (by push_cast; ring)
    · exact congrArg Real.cos (by push_cast; ring)
    · rw [← Real.cos_zero]; congr 1; push_cast; ring
    · rw [← Real.cos_zero]; congr 1; push_cast; ring
    · rw [← Real.cos_zero]; congr 1; push_cast; ring
    · rw [← Real.cos_zero]; congr 1; push_cast; ring
    · rw [← Real.cos_zero]; congr 1; push_cast; ring
  rw [soEvenCosDet_def, hMeq]
  have hdet_poly : Matrix.det M =
      -(3 - (c1 + c2 + c3)) * (c1 * c2 + c2 * c3 + c3 * c1 - c1 ^ 2 - c2 ^ 2 - c3 ^ 2) := by
    rw [Matrix.det_succ_row_zero]
    simp only [Fin.sum_univ_four, Matrix.det_fin_three, Matrix.submatrix_apply,
      Fin.succ_zero_eq_one, Fin.succ_one_eq_two, M, Matrix.of_apply, Fin.succAbove, Fin.lt_def,
      Fin.val_zero, Fin.val_one, Fin.val_two, Fin.castSucc_zero, Fin.castSucc_one]
    norm_num; ring
  have hquad : c1 * c2 + c2 * c3 + c3 * c1 - c1 ^ 2 - c2 ^ 2 - c3 ^ 2 = -(7 / 4) := by linarith
  rw [hdet_poly, hsum, hquad]; norm_num
private def rev4Perm : Equiv.Perm (Fin 4) := ⟨Fin.rev, Fin.rev, Fin.rev_rev, Fin.rev_rev⟩
private lemma rev4Perm_sign : Equiv.Perm.sign rev4Perm = 1 := by decide
private lemma det_rev4_col (A : Matrix (Fin 4) (Fin 4) ℝ) :
    Matrix.det (Matrix.of fun a b : Fin 4 ↦ A a b.rev) = Matrix.det A := by
  have h := Matrix.det_permute' rev4Perm A
  rw [rev4Perm_sign, Units.val_one, Int.cast_one, one_mul] at h; exact h
private lemma det_rev4_row_col (A : Matrix (Fin 4) (Fin 4) ℝ) :
    Matrix.det (Matrix.of fun a b : Fin 4 ↦ A a.rev b.rev) = Matrix.det A := by
  have h := Matrix.det_permute rev4Perm (Matrix.of fun a b : Fin 4 ↦ A a b.rev)
  rw [rev4Perm_sign, Units.val_one, Int.cast_one, one_mul, det_rev4_col] at h; exact h
private lemma spin8_cosDet_unit_sp : soEvenCosDet 4 1 (soEvenUnit 4 1) spin8Sp = 49 / 8 := by
  rw [← spin8_cosDet_unit_unit, soEvenCosDet_def, soEvenCosDet_def]
  set A : Matrix (Fin 4) (Fin 4) ℝ :=
    Matrix.of fun a b : Fin 4 ↦ Real.cos (soEvenAngle 4 1 (soEvenUnit 4 1) (soEvenUnit 4 1) a b)
  set B : Matrix (Fin 4) (Fin 4) ℝ := Matrix.of fun a b : Fin 4 ↦ A a b.rev
  set sgn : Fin 4 → ℝ := fun a ↦ (-1 : ℝ) ^ (3 - a.val)
  have hmat :
      (Matrix.of fun a b : Fin 4 ↦ Real.cos (soEvenAngle 4 1 (soEvenUnit 4 1) spin8Sp a b)) =
        Matrix.of fun a b : Fin 4 ↦ sgn a * B a b := by
    ext a b
    simp only [Matrix.of_apply, B, A, sgn, soEvenAngle_def, soEvenTwiceShifted_def,
      soEvenUnit_val, Pi.zero_apply, zero_add, spin8Sp_val, Fin.val_rev, Nat.cast_ofNat,
      Nat.cast_one]
    have harg :
        Real.pi * (((2 * ((4 : ℤ) - 1 - (a.val : ℤ))) : ℤ) : ℝ) *
            (((1 + 2 * ((4 : ℤ) - 1 - (b.val : ℤ))) : ℤ) : ℝ) /
              (2 * ((1 : ℝ) + 2 * 4 - 2)) =
          ((3 - a.val : ℕ) : ℝ) * Real.pi -
            Real.pi * (((2 * ((4 : ℤ) - 1 - (a.val : ℤ))) : ℤ) : ℝ) *
              (((2 * ((4 : ℤ) - 1 - ((4 - (b.val + 1) : ℕ) : ℤ))) : ℤ) : ℝ) /
                (2 * ((1 : ℝ) + 2 * 4 - 2)) := by
      have ha3 : ((3 - a.val : ℕ) : ℝ) = 3 - (a.val : ℝ) := Nat.cast_sub (by omega)
      have hb3 : ((3 - b.val : ℕ) : ℝ) = 3 - (b.val : ℝ) := Nat.cast_sub (by omega)
      push_cast; rw [ha3, hb3]; ring
    rw [harg, cos_nat_mul_pi_sub]
  rw [hmat, Matrix.det_mul_column, det_rev4_col]
  have hprod : ∏ a : Fin 4, sgn a = 1 := by simp [Fin.prod_univ_four, sgn]; norm_num
  rw [hprod, one_mul]
private lemma spin8_cosDet_unit_sm : soEvenCosDet 4 1 (soEvenUnit 4 1) spin8Sm = 49 / 8 := by
  rw [← spin8_cosDet_unit_sp, soEvenCosDet_def, soEvenCosDet_def]
  congr 1; ext a b
  simp only [Matrix.of_apply, soEvenAngle_def, soEvenTwiceShifted_def, spin8Sm_val, spin8Sp_val]
  fin_cases b
  · simp
  · simp
  · simp
  · simp only [↓reduceIte]; rw [← Real.cos_neg]; congr 1; push_cast; ring
private lemma spin8_cosDet_spinor_spinor (w v : soEvenAlcove 4 1)
    (hw : w = spin8Sp ∨ w = spin8Sm) (hv : v = spin8Sp ∨ v = spin8Sm) :
    soEvenCosDet 4 1 w v = 0 := by
  rw [soEvenCosDet_def]
  refine Matrix.det_eq_zero_of_row_eq_zero (0 : Fin 4) fun b ↦ ?_
  simp only [Matrix.of_apply, soEvenAngle_def, soEvenTwiceShifted_def, Fin.val_zero,
    Nat.cast_ofNat, Nat.cast_one]
  have hw0 : w.val 0 = 1 := by rcases hw with rfl | rfl <;> simp [spin8Sp_val, spin8Sm_val]
  have hvb_odd : Odd (v.val b) := by
    rcases hv with rfl | rfl
    · exact ⟨0, by simp [spin8Sp_val]⟩
    · fin_cases b <;> simp [spin8Sm_val]
  rcases hvb_odd with ⟨q, hq⟩
  rw [hw0, hq]
  have harg :
      Real.pi * (((1 + 2 * ((4 : ℤ) - 1 - ((0 : ℕ) : ℤ))) : ℤ) : ℝ) *
          (((2 * q + 1 + 2 * ((4 : ℤ) - 1 - (b.val : ℤ))) : ℤ) : ℝ) /
            (2 * ((1 : ℝ) + 2 * 4 - 2)) =
        Real.pi / 2 + ((q + 3 - (b.val : ℤ) : ℤ) : ℝ) * Real.pi := by push_cast; ring
  rw [harg, Real.cos_add, Real.cos_pi_div_two, Real.sin_pi_div_two, zero_mul, one_mul, zero_sub,
    Real.sin_int_mul_pi, neg_zero]
private lemma spin8_sinDet_sp_sp : soEvenSinDet 4 1 spin8Sp spin8Sp = 49 / 8 := by
  rw [← spin8_cosDet_unit_unit, soEvenSinDet_def, soEvenCosDet_def]
  set A : Matrix (Fin 4) (Fin 4) ℝ :=
    Matrix.of fun a b : Fin 4 ↦ Real.cos (soEvenAngle 4 1 (soEvenUnit 4 1) (soEvenUnit 4 1) a b)
  set B : Matrix (Fin 4) (Fin 4) ℝ := Matrix.of fun a b : Fin 4 ↦ A a.rev b.rev
  set rSgn : Fin 4 → ℝ := fun a ↦ (-1 : ℝ) ^ (a.val + 1)
  set cSgn : Fin 4 → ℝ := fun b ↦ (-1 : ℝ) ^ b.val
  set C : Matrix (Fin 4) (Fin 4) ℝ := Matrix.of fun a b : Fin 4 ↦ cSgn b * B a b
  have hmat :
      (Matrix.of fun a b : Fin 4 ↦ Real.sin (soEvenAngle 4 1 spin8Sp spin8Sp a b)) =
        Matrix.of fun a b : Fin 4 ↦ rSgn a * C a b := by
    ext a b
    simp only [Matrix.of_apply, C, B, A, rSgn, cSgn, soEvenAngle_def, soEvenTwiceShifted_def,
      spin8Sp_val, soEvenUnit_val, Pi.zero_apply, zero_add, Fin.val_rev, Nat.cast_ofNat,
      Nat.cast_one]
    have harg :
        Real.pi * (((1 + 2 * ((4 : ℤ) - 1 - (a.val : ℤ))) : ℤ) : ℝ) *
            (((1 + 2 * ((4 : ℤ) - 1 - (b.val : ℤ))) : ℤ) : ℝ) /
              (2 * ((1 : ℝ) + 2 * 4 - 2)) =
          (Real.pi * (((2 * ((4 : ℤ) - 1 - ((4 - (a.val + 1) : ℕ) : ℤ))) : ℤ) : ℝ) *
              (((2 * ((4 : ℤ) - 1 - ((4 - (b.val + 1) : ℕ) : ℤ))) : ℤ) : ℝ) /
                (2 * ((1 : ℝ) + 2 * 4 - 2)) -
            (((a.val + b.val : ℕ) : ℝ) * Real.pi) + 3 * Real.pi) + Real.pi / 2 := by
      have ha' : ((3 - a.val : ℕ) : ℝ) = 3 - (a.val : ℝ) := Nat.cast_sub (by omega)
      have hb' : ((3 - b.val : ℕ) : ℝ) = 3 - (b.val : ℝ) := Nat.cast_sub (by omega)
      push_cast; rw [ha', hb']; ring
    rw [harg, Real.sin_add_pi_div_two]
    have h3pi : ∀ y : ℝ, Real.cos (y + 3 * Real.pi) = -Real.cos y := fun y ↦ by
      rw [show y + 3 * Real.pi = (y + Real.pi) + 2 * Real.pi by ring,
        Real.cos_add_two_pi, Real.cos_add_pi]
    rw [h3pi, cos_sub_nat_mul_pi, pow_add, pow_succ]; ring
  rw [hmat, Matrix.det_mul_column, Matrix.det_mul_row, det_rev4_row_col]
  have hrp : ∏ a : Fin 4, rSgn a = 1 := by simp [Fin.prod_univ_four, rSgn]; norm_num
  have hcp : ∏ b : Fin 4, cSgn b = 1 := by simp [Fin.prod_univ_four, cSgn]; norm_num
  rw [hrp, hcp, one_mul, one_mul]
private lemma spin8_sinDet_sp_sm : soEvenSinDet 4 1 spin8Sp spin8Sm = -(49 / 8) := by
  rw [← spin8_sinDet_sp_sp, soEvenSinDet_def, soEvenSinDet_def]
  set A : Matrix (Fin 4) (Fin 4) ℝ :=
    Matrix.of fun a b : Fin 4 ↦ Real.sin (soEvenAngle 4 1 spin8Sp spin8Sp a b)
  set cSgn : Fin 4 → ℝ := fun b ↦ if b.val = 3 then -1 else 1
  have hmat :
      (Matrix.of fun a b : Fin 4 ↦ Real.sin (soEvenAngle 4 1 spin8Sp spin8Sm a b)) =
        Matrix.of fun a b : Fin 4 ↦ cSgn b * A a b := by
    ext a b
    simp only [Matrix.of_apply, A, cSgn, soEvenAngle_def, soEvenTwiceShifted_def, spin8Sp_val,
      spin8Sm_val]
    fin_cases b
    · simp
    · simp
    · simp
    · simp only [↓reduceIte, neg_one_mul]; rw [← Real.sin_neg]; congr 1; push_cast; ring
  rw [hmat, Matrix.det_mul_row]
  have hcp : ∏ b : Fin 4, cSgn b = -1 := by simp [Fin.prod_univ_four, cSgn]
  rw [hcp, neg_one_mul]
private lemma spin8_sinDet_sm_sm : soEvenSinDet 4 1 spin8Sm spin8Sm = 49 / 8 := by
  have hneg : soEvenSinDet 4 1 spin8Sm spin8Sm = -soEvenSinDet 4 1 spin8Sp spin8Sm := by
    rw [soEvenSinDet_def, soEvenSinDet_def]
    set A : Matrix (Fin 4) (Fin 4) ℝ :=
      Matrix.of fun a b : Fin 4 ↦ Real.sin (soEvenAngle 4 1 spin8Sp spin8Sm a b)
    set rSgn : Fin 4 → ℝ := fun a ↦ if a.val = 3 then -1 else 1
    have hmat :
        (Matrix.of fun a b : Fin 4 ↦ Real.sin (soEvenAngle 4 1 spin8Sm spin8Sm a b)) =
          Matrix.of fun a b : Fin 4 ↦ rSgn a * A a b := by
      ext a b
      simp only [Matrix.of_apply, A, rSgn, soEvenAngle_def, soEvenTwiceShifted_def, spin8Sp_val,
        spin8Sm_val]
      fin_cases a
      · simp
      · simp
      · simp
      · simp only [↓reduceIte, neg_one_mul]; rw [← Real.sin_neg]; congr 1; push_cast; ring
    rw [hmat, Matrix.det_mul_column]
    have hrp : ∏ a : Fin 4, rSgn a = -1 := by simp [Fin.prod_univ_four, rSgn]
    rw [hrp, neg_one_mul]
  rw [hneg, spin8_sinDet_sp_sm, neg_neg]
/-- Exact evaluation of all $16$ entries of the $4 \times 4$ cosine Weyl determinant $C(\mu, \nu')$
for $\mathrm{Spin}(8)_1$. -/
theorem soEvenCosDet_4_1 (w v : soEvenAlcove 4 1) :
    soEvenCosDet 4 1 w v =
      if (soEvenAlcove41Equiv w).2 = 1 ∧ (soEvenAlcove41Equiv v).2 = 1 then 0
      else if (soEvenAlcove41Equiv w = (1, 0) ∧ (soEvenAlcove41Equiv v).2 = 1) ∨
          ((soEvenAlcove41Equiv w).2 = 1 ∧ soEvenAlcove41Equiv v = (1, 0)) then -(49 / 8 : ℝ)
      else 49 / 8 := by
  have hm7 : (((1 : ℕ) : ℝ) + 2 * ((4 : ℕ) : ℝ) - 2) ≠ 0 := by norm_num
  have hbu : soEvenCosDet 4 1 (soEvenBoson 4 1) (soEvenUnit 4 1) = 49 / 8 := by
    rw [soEvenCosDet_boson_even (by decide) hm7 _ (fun _ ↦ ⟨0, rfl⟩), spin8_cosDet_unit_unit]
  have hbb : soEvenCosDet 4 1 (soEvenBoson 4 1) (soEvenBoson 4 1) = 49 / 8 := by
    rw [soEvenCosDet_boson_even (by decide) hm7 _ (fun a ↦ by fin_cases a <;> decide),
      soEvenCosDet_symm, hbu]
  have hbsp : soEvenCosDet 4 1 (soEvenBoson 4 1) spin8Sp = -(49 / 8) := by
    rw [soEvenCosDet_boson_odd (by decide) hm7 _ (fun a ↦ ⟨0, by simp [spin8Sp_val]⟩),
      spin8_cosDet_unit_sp]
  have hbsm : soEvenCosDet 4 1 (soEvenBoson 4 1) spin8Sm = -(49 / 8) := by
    rw [soEvenCosDet_boson_odd (by decide) hm7 _ (fun a ↦ by fin_cases a <;> simp [spin8Sm_val]),
      spin8_cosDet_unit_sm]
  rcases spin8_cases w with rfl | rfl | rfl | rfl
  · rcases spin8_cases v with rfl | rfl | rfl | rfl
    · rw [spin8_cosDet_unit_unit]; simp
    · rw [soEvenCosDet_symm, hbu]; simp
    · rw [spin8_cosDet_unit_sp]; simp
    · rw [spin8_cosDet_unit_sm]; simp
  · rcases spin8_cases v with rfl | rfl | rfl | rfl
    · rw [hbu]; simp
    · rw [hbb]; simp
    · rw [hbsp]; simp
    · rw [hbsm]; simp
  · rcases spin8_cases v with rfl | rfl | rfl | rfl
    · rw [soEvenCosDet_symm, spin8_cosDet_unit_sp]; simp
    · rw [soEvenCosDet_symm, hbsp]; simp
    · rw [spin8_cosDet_spinor_spinor _ _ (Or.inl rfl) (Or.inl rfl)]; simp
    · rw [spin8_cosDet_spinor_spinor _ _ (Or.inl rfl) (Or.inr rfl)]; simp
  · rcases spin8_cases v with rfl | rfl | rfl | rfl
    · rw [soEvenCosDet_symm, spin8_cosDet_unit_sm]; simp
    · rw [soEvenCosDet_symm, hbsm]; simp
    · rw [spin8_cosDet_spinor_spinor _ _ (Or.inr rfl) (Or.inl rfl)]; simp
    · rw [spin8_cosDet_spinor_spinor _ _ (Or.inr rfl) (Or.inr rfl)]; simp
/-- Exact evaluation of all $16$ entries of the $4 \times 4$ sine Weyl determinant $D(\mu, \nu')$
for $\mathrm{Spin}(8)_1$. -/
theorem soEvenSinDet_4_1 (w v : soEvenAlcove 4 1) :
    soEvenSinDet 4 1 w v =
      if (soEvenAlcove41Equiv w).2 = 1 ∧ (soEvenAlcove41Equiv v).2 = 1 then
        if w = v then (49 / 8 : ℝ) else -(49 / 8 : ℝ)
      else 0 := by
  have hne : spin8Sp ≠ spin8Sm := fun h ↦
    absurd (congrArg Prod.fst (soEvenAlcove41Equiv.symm.injective h)) (by decide)
  have hu : ∀ x, soEvenSinDet 4 1 (soEvenUnit 4 1) x = 0 :=
    fun _ ↦ soEvenSinDet_zero_of_last_zero (by decide) rfl
  have hb : ∀ x, soEvenSinDet 4 1 (soEvenBoson 4 1) x = 0 :=
    fun _ ↦ soEvenSinDet_zero_of_last_zero (by decide) (by decide)
  rcases spin8_cases w with rfl | rfl | rfl | rfl
  · rw [hu]; simp
  · rw [hb]; simp
  · rcases spin8_cases v with rfl | rfl | rfl | rfl
    · rw [soEvenSinDet_symm, hu]; simp
    · rw [soEvenSinDet_symm, hb]; simp
    · rw [spin8_sinDet_sp_sp]; simp
    · rw [spin8_sinDet_sp_sm]; simp [hne]
  · rcases spin8_cases v with rfl | rfl | rfl | rfl
    · rw [soEvenSinDet_symm, hu]; simp
    · rw [soEvenSinDet_symm, hb]; simp
    · rw [soEvenSinDet_symm, spin8_sinDet_sp_sm]; simp [hne.symm]
    · rw [spin8_sinDet_sm_sm]; simp
/-- Exact evaluation of the unitary Kac--Peterson $S$-matrix for $\mathrm{Spin}(8)_1$:
$S^{\mathrm{KP}}_{w, v} = +1/2$ if $w = 0$, $v = 0$, or $w = v$, and $-1/2$ otherwise. -/
theorem soEvenSMatrixKP_4_1 (w v : soEvenAlcove 4 1) :
    soEvenSMatrixKP 4 1 w v =
      if w = soEvenUnit 4 1 ∨ v = soEvenUnit 4 1 ∨ w = v then (1 / 2 : ℂ)
      else -(1 / 2 : ℂ) := by
  have hpre : soEvenSMatrixKP 4 1 w v =
      (4 / 49 : ℂ) * ((soEvenCosDet 4 1 w v : ℂ) + (soEvenSinDet 4 1 w v : ℂ)) := by
    rw [soEvenSMatrixKP_def]
    have hI12 : (Complex.I : ℂ) ^ (4 * (4 - 1)) = 1 := by
      rw [show 4 * (4 - 1) = 12 by decide,
        show (Complex.I : ℂ) ^ 12 = ((Complex.I ^ 2) ^ 2) ^ 3 by ring]; simp [Complex.I_sq]
    have hI4 : (-2 * Complex.I : ℂ) ^ 4 = 16 := by
      rw [show (-2 * Complex.I : ℂ) ^ 4 = 16 * (Complex.I ^ 2) ^ 2 by ring, Complex.I_sq]; norm_num
    have h7 : (((1 : ℕ) : ℝ) + 2 * ((4 : ℕ) : ℝ) - 2) ^ (((4 : ℕ) : ℝ) / 2) = (49 : ℝ) := by
      rw [show ((1 : ℕ) : ℝ) + 2 * ((4 : ℕ) : ℝ) - 2 = 7 by norm_num,
        show ((4 : ℕ) : ℝ) / 2 = (2 : ℕ) by norm_num, Real.rpow_natCast]; norm_num
    rw [hI12, hI4, h7]; push_cast; ring
  rw [hpre, soEvenCosDet_4_1, soEvenSinDet_4_1]
  have hne : ∀ x y : soEvenAlcove 4 1,
      x = y ↔ soEvenAlcove41Equiv x = soEvenAlcove41Equiv y :=
    fun _ _ ↦ soEvenAlcove41Equiv.injective.eq_iff.symm
  rcases spin8_cases w with rfl | rfl | rfl | rfl <;>
    rcases spin8_cases v with rfl | rfl | rfl | rfl <;>
    simp [hne] <;> norm_num
/-- Vacuum Kac--Peterson entry $S^{\mathrm{KP}}_{0, 0} = 1/2$ for $\mathrm{Spin}(8)_1$. -/
theorem soEvenSMatrixKP_4_1_zero_zero :
    soEvenSMatrixKP 4 1 (soEvenUnit 4 1) (soEvenUnit 4 1) = (1 / 2 : ℂ) := by
  simp [soEvenSMatrixKP_4_1]
/-- Normalized modular $S$-matrix of $\mathrm{Spin}(8)_1$: $+1$ when $w = 0$, $v = 0$, or $w = v$,
and $-1$ on distinct nontrivial fermions. -/
theorem soEvenSMatrix_4_1 (w v : soEvenAlcove 4 1) :
    soEvenSMatrix 4 1 w v =
      if w = soEvenUnit 4 1 ∨ v = soEvenUnit 4 1 ∨ w = v then (1 : ℂ) else (-1 : ℂ) := by
  rw [soEvenSMatrix_def, soEvenSMatrixKP_4_1, soEvenSMatrixKP_4_1_zero_zero]
  split_ifs <;> norm_num
/-- Ribbon twists of $\mathrm{Spin}(8)_1$: $\theta_0 = 1$ and $\theta_v = \theta_{s_\pm} = -1$. -/
theorem soEvenTwist_4_1 (w : soEvenAlcove 4 1) :
    soEvenTwist 4 1 w = if w = soEvenUnit 4 1 then (1 : ℂ) else (-1 : ℂ) := by
  have hne : ∀ x : soEvenAlcove 4 1, x = soEvenUnit 4 1 ↔ soEvenAlcove41Equiv x = (0, 0) :=
    fun x ↦ by rw [← soEvenAlcove41Equiv_unit]; exact soEvenAlcove41Equiv.injective.eq_iff.symm
  rcases spin8_cases w with rfl | rfl | rfl | rfl
  · simp [soEvenTwist_def]
  · rw [ite_eq_right_iff.mpr fun h ↦ by rw [hne] at h; simp at h, soEvenTwist_def]
    simp only [Fin.sum_univ_four, soEvenBoson_val, Fin.val_zero, ↓reduceIte, Fin.val_one,
      one_ne_zero, Fin.val_two, OfNat.ofNat_ne_zero, show (3 : Fin 4).val = 3 from rfl]
    rw [← Complex.exp_pi_mul_I]; congr 1; push_cast; ring
  · rw [ite_eq_right_iff.mpr fun h ↦ by rw [hne] at h; simp at h, soEvenTwist_def]
    simp only [Fin.sum_univ_four, spin8Sp_val, Fin.val_zero, Fin.val_one, Fin.val_two,
      show (3 : Fin 4).val = 3 from rfl]
    rw [← Complex.exp_pi_mul_I]; congr 1; push_cast; ring
  · rw [ite_eq_right_iff.mpr fun h ↦ by rw [hne] at h; simp at h, soEvenTwist_def]
    simp only [Fin.sum_univ_four, spin8Sm_val, Fin.val_zero, Fin.val_one, Fin.val_two,
      show (3 : Fin 4).val = 3 from rfl, ↓reduceIte]
    rw [← Complex.exp_pi_mul_I]; congr 1; push_cast; ring

/-! ### Level-$4$ Order-$2$ Boson Invariants for $\mathfrak{so}_{2r}$ -/
/-- The vector simple current $(k, 0, \dots, 0)$ is distinct from the vacuum when $r \ge 1$ and
$k \ge 1$. -/
theorem soEvenBoson_ne_unit {r k : ℕ} (hr : 0 < r) (hk : 0 < k) :
    soEvenBoson r k ≠ soEvenUnit r k := fun h ↦ by
  have h0 := congrArg (fun x : soEvenAlcove r k ↦ x.val ⟨0, hr⟩) h
  simp only [soEvenBoson_val, soEvenUnit_val, Pi.zero_apply, ↓reduceIte] at h0; omega
/-- At level $k = 4$, the vector simple current $b = (4, 0, \dots, 0)$ has trivial ribbon twist
$\theta_b = 1$. -/
theorem soEvenTwist_level4_boson (r : ℕ) : soEvenTwist r 4 (soEvenBoson r 4) = 1 := by
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · simp [soEvenTwist_def]
  · rw [soEvenTwist_def]
    have hsum :
        ∑ a : Fin r, ((soEvenBoson r 4).val a : ℂ) *
            (((soEvenBoson r 4).val a : ℂ) + 4 * ((r : ℂ) - 1 - (a.val : ℂ))) =
          16 * (((4 : ℕ) : ℂ) + 2 * (r : ℂ) - 2) := by
      rw [Finset.sum_eq_single ⟨0, hr⟩]
      · simp only [soEvenBoson_val, ↓reduceIte, Nat.cast_ofNat, Int.cast_mul, Int.cast_ofNat,
          Nat.cast_zero]; ring
      · intro b _ hb; simp [soEvenBoson_val, show b.val ≠ 0 from fun h ↦ hb (Fin.ext h)]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hsum]
    have hm : (((4 : ℕ) : ℂ) + 2 * (r : ℂ) - 2) ≠ 0 := by
      have hr0 : (0 : ℝ) < (4 : ℝ) + 2 * (r : ℝ) - 2 := by linarith [Nat.cast_nonneg (α := ℝ) r]
      exact_mod_cast hr0.ne'
    rw [show Real.pi * Complex.I * (16 * (((4 : ℕ) : ℂ) + 2 * (r : ℂ) - 2)) /
        (4 * (((4 : ℕ) : ℂ) + 2 * (r : ℂ) - 2)) =
        ((2 : ℕ) : ℂ) * (2 * Real.pi * Complex.I) by field_simp [hm]; push_cast; ring]
    exact Complex.exp_nat_mul_two_pi_mul_I 2
/-- For $r \ge 2$ and every integer-lattice weight
$\nu \in \mathbb{Z}^r \cap P_+^4(\mathfrak{so}_{2r})$,
$S^{\mathrm{KP}}_{b, \nu} = +S^{\mathrm{KP}}_{0, \nu}$. -/
theorem soEvenSMatrixKP_level4_boson_even {r : ℕ} (hr : 2 ≤ r) (v : soEvenAlcove r 4)
    (hv : ∀ a : Fin r, Even (v.val a)) :
    soEvenSMatrixKP r 4 (soEvenBoson r 4) v = soEvenSMatrixKP r 4 (soEvenUnit r 4) v := by
  have hr0 : 0 < r := by omega
  have hm : (((4 : ℕ) : ℝ) + 2 * (r : ℝ) - 2) ≠ 0 := by
    norm_num; linarith [Nat.cast_nonneg (α := ℝ) r]
  have hsin1 : soEvenSinDet r 4 (soEvenBoson r 4) v = 0 :=
    soEvenSinDet_zero_of_last_zero hr0 (by simp [soEvenBoson_val]; omega)
  have hsin2 : soEvenSinDet r 4 (soEvenUnit r 4) v = 0 := soEvenSinDet_zero_of_last_zero hr0 rfl
  have hcos := soEvenCosDet_boson_even hr0 hm v hv
  simp only [soEvenSMatrixKP_def, hsin1, hsin2, hcos]
/-- For $r \ge 2$ and every spinor-lattice weight
$\nu \in (\mathbb{Z} + \tfrac{1}{2})^r \cap P_+^4(\mathfrak{so}_{2r})$,
$S^{\mathrm{KP}}_{b, \nu} = -S^{\mathrm{KP}}_{0, \nu}$. -/
theorem soEvenSMatrixKP_level4_boson_odd {r : ℕ} (hr : 2 ≤ r) (v : soEvenAlcove r 4)
    (hv : ∀ a : Fin r, Odd (v.val a)) :
    soEvenSMatrixKP r 4 (soEvenBoson r 4) v = -soEvenSMatrixKP r 4 (soEvenUnit r 4) v := by
  have hr0 : 0 < r := by omega
  have hm : (((4 : ℕ) : ℝ) + 2 * (r : ℝ) - 2) ≠ 0 := by
    norm_num; linarith [Nat.cast_nonneg (α := ℝ) r]
  have hsin1 : soEvenSinDet r 4 (soEvenBoson r 4) v = 0 :=
    soEvenSinDet_zero_of_last_zero hr0 (by simp [soEvenBoson_val]; omega)
  have hsin2 : soEvenSinDet r 4 (soEvenUnit r 4) v = 0 := soEvenSinDet_zero_of_last_zero hr0 rfl
  have hcos := soEvenCosDet_boson_odd hr0 hm v hv
  simp only [soEvenSMatrixKP_def, hsin1, hsin2, hcos, Complex.ofReal_zero, mul_zero, add_zero,
    Complex.ofReal_neg]; ring
/-- Normalized $S$-matrix braiding of the level-$4$ $\mathfrak{so}_{2r}$ boson with an
integer-lattice weight: $S_{b, \nu} = +S_{0, \nu}$. -/
theorem soEvenSMatrix_level4_boson_even {r : ℕ} (hr : 2 ≤ r) (v : soEvenAlcove r 4)
    (hv : ∀ a : Fin r, Even (v.val a)) :
    soEvenSMatrix r 4 (soEvenBoson r 4) v = soEvenSMatrix r 4 (soEvenUnit r 4) v := by
  rw [soEvenSMatrix_def, soEvenSMatrix_def, soEvenSMatrixKP_level4_boson_even hr v hv]
/-- Normalized $S$-matrix braiding of the level-$4$ $\mathfrak{so}_{2r}$ boson with a
spinor-lattice weight: $S_{b, \nu} = -S_{0, \nu}$. -/
theorem soEvenSMatrix_level4_boson_odd {r : ℕ} (hr : 2 ≤ r) (v : soEvenAlcove r 4)
    (hv : ∀ a : Fin r, Odd (v.val a)) :
    soEvenSMatrix r 4 (soEvenBoson r 4) v = -soEvenSMatrix r 4 (soEvenUnit r 4) v := by
  rw [soEvenSMatrix_def, soEvenSMatrix_def, soEvenSMatrixKP_level4_boson_odd hr v hv, neg_div]

/-! ### Affine $\mathfrak{g}_2$ Kac--Peterson Data -/
/-- The level-$k$ integrable weight alcove
$P_+^k(\mathfrak{g}_2) = \{(a_1, a_2) \in \mathbb{N}^2 \mid a_1 + 2a_2 \le k\}$. -/
abbrev g2Alcove (k : ℕ) : Type := { p : ℕ × ℕ // p.1 + 2 * p.2 ≤ k }
/-- Finite enumeration of `g2Alcove k` inside $\{0, \dots, k\}^2$. -/
instance instFintypeG2Alcove (k : ℕ) : Fintype (g2Alcove k) :=
  Fintype.subtype
    ((Finset.range (k + 1) ×ˢ Finset.range (k + 1)).filter fun p : ℕ × ℕ ↦ p.1 + 2 * p.2 ≤ k)
    (fun p ↦ by
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range, and_iff_right_iff_imp]
      intro hp; omega)
/-- The vacuum weight $(0, 0) \in P_+^k(\mathfrak{g}_2)$. -/
def g2Unit (k : ℕ) : g2Alcove k := ⟨(0, 0), Nat.zero_le k⟩
/-- Underlying Dynkin coordinates of the $\mathfrak{g}_2$ vacuum `g2Unit k`. -/
@[simp] lemma g2Unit_val (k : ℕ) : (g2Unit k).val = (0, 0) := rfl
/-- Long-root normalized invariant bilinear form $\langle u, v \rangle =
(2 u_1 v_1 + 3 u_1 v_2 + 3 u_2 v_1 + 6 u_2 v_2) / 3$ on the $\mathfrak{g}_2$ weight lattice
in fundamental weight coordinates $(\omega_1, \omega_2)$. -/
noncomputable def g2WeightForm (u v : ℤ × ℤ) : ℝ :=
  (2 * (u.1 : ℝ) * (v.1 : ℝ) + 3 * (u.1 : ℝ) * (v.2 : ℝ) +
    3 * (u.2 : ℝ) * (v.1 : ℝ) + 6 * (u.2 : ℝ) * (v.2 : ℝ)) / 3
/-- Definitional unfolding of `g2WeightForm`. -/
lemma g2WeightForm_def (u v : ℤ × ℤ) : g2WeightForm u v =
    (2 * (u.1 : ℝ) * (v.1 : ℝ) + 3 * (u.1 : ℝ) * (v.2 : ℝ) +
      3 * (u.2 : ℝ) * (v.1 : ℝ) + 6 * (u.2 : ℝ) * (v.2 : ℝ)) / 3 := rfl
/-- Casimir ribbon twist $\theta_\lambda = \exp(\pi i \langle \lambda, \lambda + 2\rho \rangle /
(k + 4))$ for $\mathfrak{g}_2$ at level $k$. -/
noncomputable def g2Twist (k : ℕ) (p : g2Alcove k) : ℂ :=
  Complex.exp (Real.pi * Complex.I *
    (g2WeightForm ((p.val.1 : ℤ), (p.val.2 : ℤ)) ((p.val.1 : ℤ) + 2, (p.val.2 : ℤ) + 2) : ℂ) /
      ((k : ℂ) + 4))
/-- Definitional unfolding of `g2Twist`. -/
lemma g2Twist_def (k : ℕ) (p : g2Alcove k) : g2Twist k p =
    Complex.exp (Real.pi * Complex.I *
      (g2WeightForm ((p.val.1 : ℤ), (p.val.2 : ℤ)) ((p.val.1 : ℤ) + 2, (p.val.2 : ℤ) + 2) : ℂ) /
        ((k : ℂ) + 4)) := rfl
/-- Action of the $12$-element Weyl group $W(G_2) \cong D_6$ on fundamental weight coordinates
$(x, y)$ ($0 \dots 5$ are rotations $r^j$; $6 \dots 11$ are reflections $s_1 r^j$). -/
def g2WeylOrbit (w : Fin 12) (p : ℤ × ℤ) : ℤ × ℤ :=
  match w.val with
  | 0 => (p.1, p.2)
  | 1 => (-p.1 - 3 * p.2, p.1 + 2 * p.2)
  | 2 => (-2 * p.1 - 3 * p.2, p.1 + p.2)
  | 3 => (-p.1, -p.2)
  | 4 => (p.1 + 3 * p.2, -p.1 - 2 * p.2)
  | 5 => (2 * p.1 + 3 * p.2, -p.1 - p.2)
  | 6 => (-p.1, p.1 + p.2)
  | 7 => (p.1 + 3 * p.2, -p.2)
  | 8 => (2 * p.1 + 3 * p.2, -p.1 - 2 * p.2)
  | 9 => (p.1, -p.1 - p.2)
  | 10 => (-p.1 - 3 * p.2, p.2)
  | _ => (-2 * p.1 - 3 * p.2, p.1 + 2 * p.2)
/-- Determinant character $\det(w) \in \{+1, -1\}$ of $W(G_2) \cong D_6$. -/
def g2WeylSign (w : Fin 12) : ℤ := if w.val < 6 then 1 else -1
/-- Definitional unfolding of `g2WeylSign`. -/
lemma g2WeylSign_def (w : Fin 12) : g2WeylSign w = if w.val < 6 then 1 else -1 := rfl
/-- Unitary Kac--Peterson $S$-matrix for $\mathfrak{g}_2$ at level $k$ ($h^\vee = 4$,
$|\Delta_+| = 6$, $|P / m Q^\vee| = 3 m^2$). -/
noncomputable def g2SMatrixKP (k : ℕ) (p q : g2Alcove k) : ℂ :=
  (-(1 : ℂ) / ((Real.sqrt 3 * ((k : ℝ) + 4)) : ℂ)) *
    ∑ w : Fin 12, (g2WeylSign w : ℂ) *
      Complex.exp (-2 * Real.pi * Complex.I *
        (g2WeightForm (g2WeylOrbit w ((p.val.1 : ℤ) + 1, (p.val.2 : ℤ) + 1))
          ((q.val.1 : ℤ) + 1, (q.val.2 : ℤ) + 1) : ℂ) / ((k : ℂ) + 4))
/-- Definitional unfolding of `g2SMatrixKP`. -/
lemma g2SMatrixKP_def (k : ℕ) (p q : g2Alcove k) : g2SMatrixKP k p q =
    (-(1 : ℂ) / ((Real.sqrt 3 * ((k : ℝ) + 4)) : ℂ)) *
      ∑ w : Fin 12, (g2WeylSign w : ℂ) *
        Complex.exp (-2 * Real.pi * Complex.I *
          (g2WeightForm (g2WeylOrbit w ((p.val.1 : ℤ) + 1, (p.val.2 : ℤ) + 1))
            ((q.val.1 : ℤ) + 1, (q.val.2 : ℤ) + 1) : ℂ) / ((k : ℂ) + 4)) := rfl
private def g2WeylInvFun (w : Fin 12) : Fin 12 :=
  match w.val with | 0 => 0 | 1 => 5 | 2 => 4 | 3 => 3 | 4 => 2 | 5 => 1 | _ => w
private def g2WeylInv : Fin 12 ≃ Fin 12 :=
  ⟨g2WeylInvFun, g2WeylInvFun, fun w ↦ by fin_cases w <;> decide, fun w ↦ by fin_cases w <;> decide⟩
private lemma g2WeylSign_inv (w : Fin 12) : g2WeylSign (g2WeylInv w) = g2WeylSign w := by
  fin_cases w <;> decide
private lemma g2WeightForm_weylOrbit_adj (w : Fin 12) (u v : ℤ × ℤ) :
    g2WeightForm (g2WeylOrbit w u) v = g2WeightForm (g2WeylOrbit (g2WeylInv w) v) u := by
  fin_cases w <;> simp [g2WeylOrbit, g2WeylInv, g2WeylInvFun, g2WeightForm] <;> ring
/-- Symmetry of the unitary Kac--Peterson $S$-matrix for $\mathfrak{g}_2$. -/
theorem g2SMatrixKP_symm (k : ℕ) (p q : g2Alcove k) :
    g2SMatrixKP k p q = g2SMatrixKP k q p := by
  simp only [g2SMatrixKP_def]; congr 1
  refine Fintype.sum_equiv g2WeylInv _ _ fun w ↦ ?_
  rw [g2WeylSign_inv, g2WeightForm_weylOrbit_adj]
/-- Normalized modular $S$-matrix $S_{p, q} = S^{\mathrm{KP}}_{p, q} / S^{\mathrm{KP}}_{0, 0}$
for $\mathfrak{g}_2$ at level $k$. -/
noncomputable def g2SMatrix (k : ℕ) (p q : g2Alcove k) : ℂ :=
  g2SMatrixKP k p q / g2SMatrixKP k (g2Unit k) (g2Unit k)
/-- Definitional unfolding of `g2SMatrix`. -/
lemma g2SMatrix_def (k : ℕ) (p q : g2Alcove k) : g2SMatrix k p q =
    g2SMatrixKP k p q / g2SMatrixKP k (g2Unit k) (g2Unit k) := rfl
/-- Symmetry of the normalized $S$-matrix for $\mathfrak{g}_2$. -/
theorem g2SMatrix_symm (k : ℕ) (p q : g2Alcove k) : g2SMatrix k p q = g2SMatrix k q p := by
  simp only [g2SMatrix_def, g2SMatrixKP_symm]
/-- The level-$1$ integrable alcove of $\mathfrak{g}_2$ has exact cardinality $2$. -/
theorem g2Alcove_card_1 : Fintype.card (g2Alcove 1) = 2 := by
  change ((Finset.range 2 ×ˢ Finset.range 2).filter
    fun p : ℕ × ℕ ↦ p.1 + 2 * p.2 ≤ 1).card = 2
  decide
/-- The level-$3$ integrable alcove of $\mathfrak{g}_2$ has exact cardinality $6$. -/
theorem g2Alcove_card_3 : Fintype.card (g2Alcove 3) = 6 := by
  change ((Finset.range 4 ×ˢ Finset.range 4).filter
    fun p : ℕ × ℕ ↦ p.1 + 2 * p.2 ≤ 3).card = 6
  decide

end CategoryTheory
