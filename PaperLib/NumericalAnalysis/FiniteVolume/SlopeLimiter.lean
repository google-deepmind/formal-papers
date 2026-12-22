module

public import Mathlib.Basic.Real.Basic

/-!
# Minmod Slope Limiters and MUSCL Reconstruction

Reusable finite-volume slope-limiting and second-order MUSCL reconstruction infrastructure
directly on `ℝ` (zero proxy structs):

1. **Two-argument minmod slope limiter**: `minmod`, symmetry (`minmod_comm`), idempotence
   (`minmod_self`), zero absorption (`minmod_zero_left`, `minmod_zero_right`), oddness
   (`minmod_neg`), positive homogeneity and division scaling (`minmod_mul_of_nonneg`,
   `minmod_div_of_pos`), opposite-sign clipping (`minmod_eq_zero_of_mul_nonpos`), contraction
   bounds (`abs_minmod_le_min`, `abs_minmod_le_left`, `abs_minmod_le_right`), and sign /
   one-sided bounds (`minmod_nonneg_of_nonneg`, `minmod_nonpos_of_nonpos`,
   `minmod_le_left_of_nonneg`, `minmod_ge_left_of_nonpos`).
2. **Minmod cell slope and 1D MUSCL reconstruction**: `minmodSlope`, `musclLeftPlus`,
   `musclRightMinus`, `dx`-scaled slope equivalence (`dx_mul_minmodSlope`,
   `musclLeftPlus_eq_of_minmodSlope`, `musclRightMinus_eq_of_minmodSlope`), cell-average
   conservation (`musclLeftPlus_add_musclRightMinus_div_two`), exactness on constant and affine
   states, positive homogeneity, extremum clipping, tight midpoint bounds
   (`musclLeftPlus_mem_uIcc_midpoint`, `musclRightMinus_mem_uIcc_midpoint`), monotone range
   preservation (`musclLeftPlus_mem_range`, `musclRightMinus_mem_range`), and nonnegativity
   preservation (`musclLeftPlus_nonneg`, `musclRightMinus_nonneg`).

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

* `NumericalAnalysis.FiniteVolume.minmod`: two-argument minmod slope limiter on `ℝ`.
* `NumericalAnalysis.FiniteVolume.minmodSlope`: minmod-limited cell-centered slope on uniform
  grid spacing `dx`.
* `NumericalAnalysis.FiniteVolume.musclLeftPlus`: 1D MUSCL reconstruction at the left cell edge.
* `NumericalAnalysis.FiniteVolume.musclRightMinus`: 1D MUSCL reconstruction at the right edge.

## Main results

* `NumericalAnalysis.FiniteVolume.minmod_mul_of_nonneg`,
  `NumericalAnalysis.FiniteVolume.minmod_eq_zero_of_mul_nonpos`,
  `NumericalAnalysis.FiniteVolume.abs_minmod_le_min`
* `NumericalAnalysis.FiniteVolume.minmodSlope_affine`,
  `NumericalAnalysis.FiniteVolume.minmodSlope_eq_zero_of_extremum`
* `NumericalAnalysis.FiniteVolume.musclLeftPlus_add_musclRightMinus_div_two`,
  `NumericalAnalysis.FiniteVolume.musclLeftPlus_affine`,
  `NumericalAnalysis.FiniteVolume.musclRightMinus_affine`,
  `NumericalAnalysis.FiniteVolume.musclLeftPlus_eq_of_extremum`,
  `NumericalAnalysis.FiniteVolume.musclRightMinus_eq_of_extremum`,
  `NumericalAnalysis.FiniteVolume.musclLeftPlus_mem_uIcc_midpoint`,
  `NumericalAnalysis.FiniteVolume.musclRightMinus_mem_uIcc_midpoint`,
  `NumericalAnalysis.FiniteVolume.musclLeftPlus_mem_range`,
  `NumericalAnalysis.FiniteVolume.musclRightMinus_mem_range`,
  `NumericalAnalysis.FiniteVolume.musclLeftPlus_nonneg`,
  `NumericalAnalysis.FiniteVolume.musclRightMinus_nonneg`

## References

* B. van Leer, *Towards the ultimate conservative difference scheme. V. A second-order sequel to
  Godunov's method*, J. Comput. Phys. **32** (1979), 101–136,
  `doi:10.1016/0021-9991(79)90145-1`.
* P. K. Sweby, *High resolution schemes using flux limiters for hyperbolic conservation laws*,
  SIAM J. Numer. Anal. **21** (1984), 995–1011, `doi:10.1137/0721062`.
* R. J. LeVeque, *Finite Volume Methods for Hyperbolic Problems*, Cambridge University Press,
  2002, `doi:10.1017/cbo9780511791253`.
* F. Bouchut, *Nonlinear Stability of Finite Volume Methods for Hyperbolic Conservation Laws*,
  Birkhäuser Basel, 2004, `doi:10.1007/b93802`.

## Tags

finite volume, MUSCL, minmod, slope limiter, reconstruction
-/

public section

namespace NumericalAnalysis.FiniteVolume

section MinmodAndMuscl

/-- Two-argument `minmod` slope limiter: returns the argument of smaller magnitude when $a$ and $b$
share strict sign, and $0$ otherwise. -/
noncomputable def minmod (a b : ℝ) : ℝ :=
  if 0 < a ∧ 0 < b then min a b else if a < 0 ∧ b < 0 then max a b else 0

theorem minmod_def (a b : ℝ) :
    minmod a b = if 0 < a ∧ 0 < b then min a b else if a < 0 ∧ b < 0 then max a b else 0 := by
  rfl

/-- Symmetry of `minmod`. -/
theorem minmod_comm (a b : ℝ) : minmod a b = minmod b a := by
  unfold minmod; split_ifs <;> first | exact min_comm a b | exact max_comm a b | rfl | grind

@[simp, grind =] theorem minmod_self (a : ℝ) : minmod a a = a := by
  unfold minmod; rcases lt_trichotomy a 0 with ha | rfl | ha
  · simp [ha, not_lt.mpr ha.le]
  · simp
  · simp [ha]

@[simp, grind =] theorem minmod_zero_left (b : ℝ) : minmod 0 b = 0 := by simp [minmod]

@[simp, grind =] theorem minmod_zero_right (a : ℝ) : minmod a 0 = 0 := by simp [minmod]

/-- Oddness: $\mathrm{minmod}(-a, -b) = -\mathrm{minmod}(a, b)$. -/
theorem minmod_neg (a b : ℝ) : minmod (-a) (-b) = -minmod a b := by
  unfold minmod; split_ifs <;> first
    | exact min_neg_neg (a := a) (b := b) | exact max_neg_neg (a := a) (b := b)
    | exact neg_zero.symm | (exfalso; grind)

/-- Positive homogeneity: $\mathrm{minmod}(c a, c b) = c\,\mathrm{minmod}(a, b)$ for $c \ge 0$. -/
theorem minmod_mul_of_nonneg {c : ℝ} (hc : 0 ≤ c) (a b : ℝ) :
    minmod (c * a) (c * b) = c * minmod a b := by
  rcases eq_or_lt_of_le hc with rfl | hc'
  · simp
  · unfold minmod
    by_cases hp : 0 < a ∧ 0 < b
    · simp [hp, mul_pos hc' hp.1, mul_pos hc' hp.2, mul_min_of_nonneg _ _ hc]
    · have hp' : ¬ (0 < c * a ∧ 0 < c * b) := fun h ↦
        hp ⟨pos_of_mul_pos_right h.1 hc, pos_of_mul_pos_right h.2 hc⟩
      by_cases hn : a < 0 ∧ b < 0
      · simp [hp, hp', hn, mul_neg_of_pos_of_neg hc' hn.1, mul_neg_of_pos_of_neg hc' hn.2,
          mul_max_of_nonneg _ _ hc]
      · have hn' : ¬ (c * a < 0 ∧ c * b < 0) := fun h ↦
          hn ⟨neg_of_mul_neg_right h.1 hc, neg_of_mul_neg_right h.2 hc⟩
        simp [hp, hp', hn, hn']

/-- Positive scaling under division: $\mathrm{minmod}(a/c, b/c) = \mathrm{minmod}(a, b)/c$. -/
theorem minmod_div_of_pos {c : ℝ} (hc : 0 < c) (a b : ℝ) :
    minmod (a / c) (b / c) = minmod a b / c := by
  simpa [div_eq_inv_mul] using minmod_mul_of_nonneg (inv_nonneg.mpr hc.le) a b

/-- Vanishing on opposite-sign or zero arguments: $a b \le 0 \implies \mathrm{minmod}(a, b) = 0$. -/
theorem minmod_eq_zero_of_mul_nonpos {a b : ℝ} (h : a * b ≤ 0) : minmod a b = 0 := by
  unfold minmod; split_ifs with hp hn
  · exact absurd h (not_le.mpr (mul_pos hp.1 hp.2))
  · exact absurd h (not_le.mpr (mul_pos_of_neg_of_neg hn.1 hn.2))
  · rfl

/-- Contraction bounds: $|\mathrm{minmod}(a, b)| \le \min(|a|, |b|)$. -/
theorem abs_minmod_le_min (a b : ℝ) : |minmod a b| ≤ min |a| |b| := by
  unfold minmod; split_ifs with hp hn
  · rw [abs_of_pos (lt_min hp.1 hp.2), abs_of_pos hp.1, abs_of_pos hp.2]
  · rw [abs_of_neg (max_lt hn.1 hn.2), abs_of_neg hn.1, abs_of_neg hn.2]
    rcases le_total a b with h | h <;> simp [h]
  · rw [abs_zero]; exact le_min (abs_nonneg a) (abs_nonneg b)

theorem abs_minmod_le_left (a b : ℝ) : |minmod a b| ≤ |a| :=
  (abs_minmod_le_min a b).trans (min_le_left _ _)

theorem abs_minmod_le_right (a b : ℝ) : |minmod a b| ≤ |b| :=
  (abs_minmod_le_min a b).trans (min_le_right _ _)

/-- Sign preservation and one-sided bounds for `minmod`. -/
theorem minmod_nonneg_of_nonneg {a b : ℝ} (ha : 0 ≤ a) : 0 ≤ minmod a b := by
  unfold minmod; split_ifs with hp hn
  · exact (lt_min hp.1 hp.2).le
  · exact absurd hn.1 (not_lt.mpr ha)
  · exact le_rfl

theorem minmod_nonpos_of_nonpos {a b : ℝ} (ha : a ≤ 0) : minmod a b ≤ 0 := by
  unfold minmod; split_ifs with hp hn
  · exact absurd hp.1 (not_lt.mpr ha)
  · exact (max_lt hn.1 hn.2).le
  · exact le_rfl

theorem minmod_le_left_of_nonneg {a b : ℝ} (ha : 0 ≤ a) : minmod a b ≤ a := by
  unfold minmod; split_ifs with hp hn
  · exact min_le_left a b
  · exact absurd hn.1 (not_lt.mpr ha)
  · exact ha

theorem minmod_ge_left_of_nonpos {a b : ℝ} (ha : a ≤ 0) : a ≤ minmod a b := by
  unfold minmod; split_ifs with hp hn
  · exact absurd hp.1 (not_lt.mpr ha)
  · exact le_max_left a b
  · exact ha

/-- Minmod-limited cell-centered slope on uniform grid spacing `dx`. -/
noncomputable def minmodSlope (dx uL uC uR : ℝ) : ℝ :=
  minmod ((uC - uL) / dx) ((uR - uC) / dx)

theorem minmodSlope_def (dx uL uC uR : ℝ) :
    minmodSlope dx uL uC uR = minmod ((uC - uL) / dx) ((uR - uC) / dx) := by rfl

/-- Scaling `minmodSlope` by $\Delta x > 0$ recovers $\mathrm{minmod}(u_C - u_L, u_R - u_C)$. -/
theorem dx_mul_minmodSlope {dx : ℝ} (hdx : 0 < dx) (uL uC uR : ℝ) :
    dx * minmodSlope dx uL uC uR = minmod (uC - uL) (uR - uC) := by
  rw [minmodSlope_def, minmod_div_of_pos hdx, mul_div_cancel₀ _ hdx.ne']

@[simp, grind =] theorem minmodSlope_const (dx u : ℝ) : minmodSlope dx u u u = 0 := by
  simp [minmodSlope]

/-- Exactness of `minmodSlope` on affine states for $\Delta x > 0$. -/
theorem minmodSlope_affine {dx : ℝ} (hdx : 0 < dx) (a s : ℝ) :
    minmodSlope dx (a - s * dx) a (a + s * dx) = s := by
  rw [minmodSlope_def, sub_sub_cancel, add_sub_cancel_left, mul_div_cancel_right₀ _ hdx.ne',
    minmod_self]

/-- Extremum clipping: `minmodSlope` vanishes whenever $(u_C - u_L)(u_R - u_C) \le 0$. -/
theorem minmodSlope_eq_zero_of_extremum (dx : ℝ) {uL uC uR : ℝ}
    (hext : (uC - uL) * (uR - uC) ≤ 0) : minmodSlope dx uL uC uR = 0 := by
  apply minmod_eq_zero_of_mul_nonpos; rw [div_mul_div_comm, ← sq]
  exact div_nonpos_of_nonpos_of_nonneg hext (sq_nonneg dx)

/-- 1D MUSCL reconstruction at the left cell edge ($i - 1/2^+$). -/
noncomputable def musclLeftPlus (uL uC uR : ℝ) : ℝ :=
  uC - (1 / 2 : ℝ) * minmod (uC - uL) (uR - uC)

/-- 1D MUSCL reconstruction at the right cell edge ($i + 1/2^-$). -/
noncomputable def musclRightMinus (uL uC uR : ℝ) : ℝ :=
  uC + (1 / 2 : ℝ) * minmod (uC - uL) (uR - uC)

theorem musclLeftPlus_def (uL uC uR : ℝ) :
    musclLeftPlus uL uC uR = uC - (1 / 2 : ℝ) * minmod (uC - uL) (uR - uC) := by rfl

theorem musclRightMinus_def (uL uC uR : ℝ) :
    musclRightMinus uL uC uR = uC + (1 / 2 : ℝ) * minmod (uC - uL) (uR - uC) := by rfl

/-- Equivalence of `musclLeftPlus` and `musclRightMinus` with the $\Delta x$-scaled slope formula
for $\Delta x > 0$. -/
theorem musclLeftPlus_eq_of_minmodSlope {dx : ℝ} (hdx : 0 < dx) (uL uC uR : ℝ) :
    musclLeftPlus uL uC uR = uC - (dx / 2) * minmodSlope dx uL uC uR := by
  rw [musclLeftPlus_def, ← dx_mul_minmodSlope hdx, ← mul_assoc, div_mul_eq_mul_div, one_mul]

theorem musclRightMinus_eq_of_minmodSlope {dx : ℝ} (hdx : 0 < dx) (uL uC uR : ℝ) :
    musclRightMinus uL uC uR = uC + (dx / 2) * minmodSlope dx uL uC uR := by
  rw [musclRightMinus_def, ← dx_mul_minmodSlope hdx, ← mul_assoc, div_mul_eq_mul_div, one_mul]

/-- Cell-average conservation: the midpoint of `musclLeftPlus` and `musclRightMinus` is $u_C$. -/
theorem musclLeftPlus_add_musclRightMinus_div_two (uL uC uR : ℝ) :
    (musclLeftPlus uL uC uR + musclRightMinus uL uC uR) / 2 = uC := by
  rw [musclLeftPlus_def, musclRightMinus_def, sub_add_add_cancel, add_self_div_two]

@[simp, grind =] theorem musclLeftPlus_const (u : ℝ) : musclLeftPlus u u u = u := by
  simp [musclLeftPlus]

@[simp, grind =] theorem musclRightMinus_const (u : ℝ) : musclRightMinus u u u = u := by
  simp [musclRightMinus]

/-- Exactness of `musclLeftPlus` and `musclRightMinus` on affine states $(a - s, a, a + s)$. -/
theorem musclLeftPlus_affine (a s : ℝ) :
    musclLeftPlus (a - s) a (a + s) = a - (1 / 2 : ℝ) * s := by rw [musclLeftPlus_def]; simp

theorem musclRightMinus_affine (a s : ℝ) :
    musclRightMinus (a - s) a (a + s) = a + (1 / 2 : ℝ) * s := by rw [musclRightMinus_def]; simp

/-- Positive-scaling homogeneity of `musclLeftPlus` and `musclRightMinus`. -/
theorem musclLeftPlus_const_mul {c : ℝ} (hc : 0 ≤ c) (uL uC uR : ℝ) :
    musclLeftPlus (c * uL) (c * uC) (c * uR) = c * musclLeftPlus uL uC uR := by
  rw [musclLeftPlus_def, musclLeftPlus_def, ← mul_sub, ← mul_sub, minmod_mul_of_nonneg hc,
    mul_left_comm, mul_sub]

theorem musclRightMinus_const_mul {c : ℝ} (hc : 0 ≤ c) (uL uC uR : ℝ) :
    musclRightMinus (c * uL) (c * uC) (c * uR) = c * musclRightMinus uL uC uR := by
  rw [musclRightMinus_def, musclRightMinus_def, ← mul_sub, ← mul_sub, minmod_mul_of_nonneg hc,
    mul_left_comm, mul_add]

/-- Extremum clipping: at any local extremum $(u_C - u_L)(u_R - u_C) \le 0$, both MUSCL edge
reconstructions reduce to first-order $u_C$. -/
theorem musclLeftPlus_eq_of_extremum {uL uC uR : ℝ} (hext : (uC - uL) * (uR - uC) ≤ 0) :
    musclLeftPlus uL uC uR = uC := by
  rw [musclLeftPlus_def, minmod_eq_zero_of_mul_nonpos hext, mul_zero, sub_zero]

theorem musclRightMinus_eq_of_extremum {uL uC uR : ℝ} (hext : (uC - uL) * (uR - uC) ≤ 0) :
    musclRightMinus uL uC uR = uC := by
  rw [musclRightMinus_def, minmod_eq_zero_of_mul_nonpos hext, mul_zero, add_zero]

/-- Tight midpoint bound: `musclLeftPlus` lies between $u_C$ and $(u_L + u_C)/2$. -/
theorem musclLeftPlus_mem_uIcc_midpoint (uL uC uR : ℝ) :
    min uC ((uL + uC) / 2) ≤ musclLeftPlus uL uC uR ∧
      musclLeftPlus uL uC uR ≤ max uC ((uL + uC) / 2) := by
  rw [musclLeftPlus_def]
  have h2pos : (0 : ℝ) < 2 := two_pos
  have h2le : (0 : ℝ) ≤ 2 := h2pos.le
  have h2ne : (2 : ℝ) ≠ 0 := h2pos.ne'
  have hhalf : (0 : ℝ) ≤ 1 / 2 := div_nonneg zero_le_one h2le
  have hmid : (uL + uC) / 2 = uC - (1 / 2 : ℝ) * (uC - uL) := by
    rw [eq_sub_iff_add_eq, one_div, inv_mul_eq_div, ← add_div, add_comm uL uC, add_assoc,
      add_sub_cancel, ← two_mul, mul_div_cancel_left₀ _ h2ne]
  rcases le_total uL uC with hle | hle
  · have hd : 0 ≤ uC - uL := sub_nonneg.mpr hle
    have h1 : (1 / 2 : ℝ) * minmod (uC - uL) (uR - uC) ≤ (1 / 2 : ℝ) * (uC - uL) :=
      mul_le_mul_of_nonneg_left (minmod_le_left_of_nonneg hd) hhalf
    have h2 : 0 ≤ (1 / 2 : ℝ) * minmod (uC - uL) (uR - uC) :=
      mul_nonneg hhalf (minmod_nonneg_of_nonneg hd)
    refine ⟨le_trans (min_le_right _ _) ?_, le_trans (sub_le_self _ h2) (le_max_left _ _)⟩
    rw [hmid]; exact sub_le_sub_left h1 uC
  · have hd : uC - uL ≤ 0 := sub_nonpos.mpr hle
    have h1 : (1 / 2 : ℝ) * (uC - uL) ≤ (1 / 2 : ℝ) * minmod (uC - uL) (uR - uC) :=
      mul_le_mul_of_nonneg_left (minmod_ge_left_of_nonpos hd) hhalf
    have h2 : (1 / 2 : ℝ) * minmod (uC - uL) (uR - uC) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hhalf (minmod_nonpos_of_nonpos hd)
    refine ⟨le_trans (min_le_left _ _) ?_, le_trans ?_ (le_max_right _ _)⟩
    · rw [sub_eq_add_neg]; exact le_add_of_nonneg_right (neg_nonneg.mpr h2)
    · rw [hmid]; exact sub_le_sub_left h1 uC

/-- Tight midpoint bound: `musclRightMinus` lies between $u_C$ and $(u_C + u_R)/2$. -/
theorem musclRightMinus_mem_uIcc_midpoint (uL uC uR : ℝ) :
    min uC ((uC + uR) / 2) ≤ musclRightMinus uL uC uR ∧
      musclRightMinus uL uC uR ≤ max uC ((uC + uR) / 2) := by
  rw [musclRightMinus_def, minmod_comm]
  have h2pos : (0 : ℝ) < 2 := two_pos
  have h2le : (0 : ℝ) ≤ 2 := h2pos.le
  have h2ne : (2 : ℝ) ≠ 0 := h2pos.ne'
  have hhalf : (0 : ℝ) ≤ 1 / 2 := div_nonneg zero_le_one h2le
  have hmid : uC + (1 / 2 : ℝ) * (uR - uC) = (uC + uR) / 2 := by
    rw [one_div, inv_mul_eq_div, eq_div_iff h2ne, add_mul, div_mul_cancel₀ _ h2ne,
      mul_two, add_assoc, add_sub_cancel]
  rcases le_total uC uR with hle | hle
  · have hd : 0 ≤ uR - uC := sub_nonneg.mpr hle
    have h1 : 0 ≤ (1 / 2 : ℝ) * minmod (uR - uC) (uC - uL) :=
      mul_nonneg hhalf (minmod_nonneg_of_nonneg hd)
    have h2 : (1 / 2 : ℝ) * minmod (uR - uC) (uC - uL) ≤ (1 / 2 : ℝ) * (uR - uC) :=
      mul_le_mul_of_nonneg_left (minmod_le_left_of_nonneg hd) hhalf
    refine ⟨le_trans (min_le_left _ _) (le_add_of_nonneg_right h1), le_trans ?_ (le_max_right _ _)⟩
    rw [← hmid]; exact add_le_add le_rfl h2
  · have hd : uR - uC ≤ 0 := sub_nonpos.mpr hle
    have h1 : (1 / 2 : ℝ) * (uR - uC) ≤ (1 / 2 : ℝ) * minmod (uR - uC) (uC - uL) :=
      mul_le_mul_of_nonneg_left (minmod_ge_left_of_nonpos hd) hhalf
    have h2 : (1 / 2 : ℝ) * minmod (uR - uC) (uC - uL) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hhalf (minmod_nonpos_of_nonpos hd)
    refine ⟨le_trans (min_le_right _ _) ?_, le_trans (add_le_of_nonpos_right h2) (le_max_left _ _)⟩
    rw [← hmid]; exact add_le_add le_rfl h1

/-- Monotone range preservation for `musclLeftPlus` and `musclRightMinus`. -/
theorem musclLeftPlus_mem_range (uL uC uR : ℝ) :
    min uL (min uC uR) ≤ musclLeftPlus uL uC uR ∧
      musclLeftPlus uL uC uR ≤ max uL (max uC uR) := by
  obtain ⟨hlo, hhi⟩ := musclLeftPlus_mem_uIcc_midpoint uL uC uR
  have h2pos : (0 : ℝ) < 2 := two_pos
  have h2le : (0 : ℝ) ≤ 2 := h2pos.le
  have h2ne : (2 : ℝ) ≠ 0 := h2pos.ne'
  have hmL : min uL (min uC uR) ≤ uL := min_le_left _ _
  have hmC : min uL (min uC uR) ≤ uC := (min_le_right _ _).trans (min_le_left _ _)
  have hML : uL ≤ max uL (max uC uR) := le_max_left _ _
  have hMC : uC ≤ max uL (max uC uR) := (le_max_left _ _).trans (le_max_right _ _)
  have hlo' : min uL (min uC uR) ≤ (uL + uC) / 2 :=
    (div_le_div_of_nonneg_right (add_le_add hmL hmC) h2le).trans_eq' (by
      rw [← two_mul, mul_div_cancel_left₀ _ h2ne])
  have hhi' : (uL + uC) / 2 ≤ max uL (max uC uR) :=
    (div_le_div_of_nonneg_right (add_le_add hML hMC) h2le).trans_eq (by
      rw [← two_mul, mul_div_cancel_left₀ _ h2ne])
  exact ⟨le_trans (le_min hmC hlo') hlo, le_trans hhi (max_le hMC hhi')⟩

theorem musclRightMinus_mem_range (uL uC uR : ℝ) :
    min uL (min uC uR) ≤ musclRightMinus uL uC uR ∧
      musclRightMinus uL uC uR ≤ max uL (max uC uR) := by
  obtain ⟨hlo, hhi⟩ := musclRightMinus_mem_uIcc_midpoint uL uC uR
  have h2pos : (0 : ℝ) < 2 := two_pos
  have h2le : (0 : ℝ) ≤ 2 := h2pos.le
  have h2ne : (2 : ℝ) ≠ 0 := h2pos.ne'
  have hmC : min uL (min uC uR) ≤ uC := (min_le_right _ _).trans (min_le_left _ _)
  have hmR : min uL (min uC uR) ≤ uR := (min_le_right _ _).trans (min_le_right _ _)
  have hMC : uC ≤ max uL (max uC uR) := (le_max_left _ _).trans (le_max_right _ _)
  have hMR : uR ≤ max uL (max uC uR) := (le_max_right _ _).trans (le_max_right _ _)
  have hlo' : min uL (min uC uR) ≤ (uC + uR) / 2 :=
    (div_le_div_of_nonneg_right (add_le_add hmC hmR) h2le).trans_eq' (by
      rw [← two_mul, mul_div_cancel_left₀ _ h2ne])
  have hhi' : (uC + uR) / 2 ≤ max uL (max uC uR) :=
    (div_le_div_of_nonneg_right (add_le_add hMC hMR) h2le).trans_eq (by
      rw [← two_mul, mul_div_cancel_left₀ _ h2ne])
  exact ⟨le_trans (le_min hmC hlo') hlo, le_trans hhi (max_le hMC hhi')⟩

/-- Nonnegativity preservation for `musclLeftPlus` and `musclRightMinus`. -/
theorem musclLeftPlus_nonneg {uL uC : ℝ} (huL : 0 ≤ uL) (huC : 0 ≤ uC) (uR : ℝ) :
    0 ≤ musclLeftPlus uL uC uR :=
  le_trans (le_min huC (div_nonneg (add_nonneg huL huC) zero_le_two))
    (musclLeftPlus_mem_uIcc_midpoint uL uC uR).1

theorem musclRightMinus_nonneg (uL : ℝ) {uC uR : ℝ} (huC : 0 ≤ uC) (huR : 0 ≤ uR) :
    0 ≤ musclRightMinus uL uC uR :=
  le_trans (le_min huC (div_nonneg (add_nonneg huC huR) zero_le_two))
    (musclRightMinus_mem_uIcc_midpoint uL uC uR).1

end MinmodAndMuscl

end NumericalAnalysis.FiniteVolume
