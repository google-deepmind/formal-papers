module

public import PaperLib.Analysis.NonlinearKineticDecoupling.SepC2.WeightedAverages

/-!
# Subcube Weight Comparison, Corner-Aligned Grids, and Dual-Box Tube Domination

Under standard Lean axioms, geometric and local-constancy primitives for Bourgain–Demeter ball
inflation: subcube
comparison and far-tail polynomial weight decay for `weightedCubeAvg`, corner-aligned cubic grids
partitioning scale-`N^2` cubes into `N^{k + 2}` subcubes of side `N`, anisotropic dual-box covering
and localization, and pointwise shifted tube domination.

## Main declarations

* Subcube weight comparison and finiteness:
  `MeasureTheory.polyWeight_subcube_le`,
  `MeasureTheory.weightedCubeAvg_subcube_le`,
  `MeasureTheory.polyWeight_subcube_tail_le`,
  `MeasureTheory.weightedCubeAvg_ne_top`.
* Corner-aligned cubic grids and subgrid partitioning:
  `MeasureTheory.sepGridCtr`, `MeasureTheory.sepGridCtr_apply`,
  `MeasureTheory.subGridCenter`, `MeasureTheory.subGridCenter_apply`,
  `MeasureTheory.hypersurfaceCube_subGridCenter_subset`,
  `MeasureTheory.subGridCenter_mem_cube`,
  `MeasureTheory.pairwiseDisjoint_interior_subGrid`,
  `MeasureTheory.subGridEquiv`, `MeasureTheory.subGridEquiv_apply`,
  `MeasureTheory.subGridEquiv_symm_apply`,
  `MeasureTheory.gridCenter_subGridEquiv`.
* Anisotropic dual-box covering, localization, and shifted tube domination:
  `MeasureTheory.dualBox_cover_and_loc`,
  `MeasureTheory.pointwise_body_tube_bound`.
-/

@[expose] public section

namespace MeasureTheory

open PaperLib.MeasureTheory

open FourierTransform
open scoped ENNReal ContDiff SchwartzMap RealInnerProductSpace


section WeightSubcube

/-- Pointwise comparison between a subcube polynomial weight `sepPolyWt E c_B R₁` and its parent
weight `sepPolyWt E c_Q R₂` when `0 < R₁ ≤ R₂` and `c_B ∈ hypersurfaceCube c_Q R₂`. -/
lemma polyWeight_subcube_le {n : ℕ} {E R₁ R₂ : ℝ} (hE : 0 ≤ E) (hR₁ : 0 < R₁) (hR : R₁ ≤ R₂)
    {c_B c_Q : EuclideanSpace ℝ (Fin n)} (hc : c_B ∈ hypersurfaceCube c_Q R₂)
    (x : EuclideanSpace ℝ (Fin n)) :
    sepPolyWt E c_B R₁ x ≤ (1 + Real.sqrt n) ^ E * sepPolyWt E c_Q R₂ x := by
  have hR₂ : 0 < R₂ := lt_of_lt_of_le hR₁ hR
  have hdist : ‖c_B - c_Q‖ ≤ Real.sqrt n * (R₂ / 2) :=
    norm_sub_le_sqrt_mul_half_of_mem_cube hR₂.le hc
  have htri : ‖x - c_Q‖ ≤ ‖x - c_B‖ + ‖c_B - c_Q‖ := by
    have h := norm_add_le (x - c_B) (c_B - c_Q)
    rwa [sub_add_sub_cancel] at h
  have hdiv : ‖x - c_B‖ / R₂ ≤ ‖x - c_B‖ / R₁ :=
    div_le_div_of_nonneg_left (norm_nonneg _) hR₁ hR
  have h1 : 1 + ‖x - c_Q‖ / R₂ ≤ (1 + Real.sqrt n) * (1 + ‖x - c_B‖ / R₁) := by
    have hle1 : ‖x - c_Q‖ / R₂ ≤ ‖x - c_B‖ / R₂ + Real.sqrt n / 2 := by
      calc ‖x - c_Q‖ / R₂ ≤ (‖x - c_B‖ + Real.sqrt n * (R₂ / 2)) / R₂ :=
            div_le_div_of_nonneg_right (htri.trans (add_le_add_right hdist _)) hR₂.le
        _ = ‖x - c_B‖ / R₂ + Real.sqrt n / 2 := by field_simp [hR₂.ne']
    have hnn1 : 0 ≤ Real.sqrt n := Real.sqrt_nonneg _
    have hnn2 : 0 ≤ ‖x - c_B‖ / R₁ := by positivity
    nlinarith
  have hposA : 0 < 1 + ‖x - c_Q‖ / R₂ := by positivity
  have hposB : 0 < 1 + ‖x - c_B‖ / R₁ := by positivity
  have hposC : 0 < 1 + Real.sqrt n := by positivity
  have hrpow : ((1 + Real.sqrt n) * (1 + ‖x - c_B‖ / R₁)) ^ (-E) ≤
      (1 + ‖x - c_Q‖ / R₂) ^ (-E) :=
    Real.rpow_le_rpow_of_nonpos hposA h1 (neg_nonpos.mpr hE)
  rw [Real.mul_rpow hposC.le hposB.le] at hrpow
  have hcancel : (1 + Real.sqrt n) ^ E * (1 + Real.sqrt n) ^ (-E) = 1 := by
    rw [← Real.rpow_add hposC, add_neg_cancel, Real.rpow_zero]
  rw [sepPolyWt_apply, sepPolyWt_apply]
  calc (1 + ‖x - c_B‖ / R₁) ^ (-E)
      = (1 + Real.sqrt n) ^ E * ((1 + Real.sqrt n) ^ (-E) * (1 + ‖x - c_B‖ / R₁) ^ (-E)) := by
        rw [← mul_assoc, hcancel, one_mul]
    _ ≤ (1 + Real.sqrt n) ^ E * (1 + ‖x - c_Q‖ / R₂) ^ (-E) :=
        mul_le_mul_of_nonneg_left hrpow (by positivity)

/-- Subcube domination for `weightedCubeAvg` raised to power `r > 0`. -/
lemma weightedCubeAvg_subcube_le {n : ℕ} {E R₁ R₂ r : ℝ} (hE : 0 ≤ E) (hR₁ : 0 < R₁)
    (hR : R₁ ≤ R₂) (hr : 0 < r) {c_B c_Q : EuclideanSpace ℝ (Fin n)}
    (hc : c_B ∈ hypersurfaceCube c_Q R₂) (g : EuclideanSpace ℝ (Fin n) → ℂ) :
    weightedCubeAvg E c_B R₁ r g ^ r ≤
      ENNReal.ofReal ((1 + Real.sqrt n) ^ E * (R₂ / R₁) ^ n) *
        weightedCubeAvg E c_Q R₂ r g ^ r := by
  have hR₂ : 0 < R₂ := lt_of_lt_of_le hR₁ hR
  rw [weightedCubeAvg_rpow E c_B R₁ hr, weightedCubeAvg_rpow E c_Q R₂ hr]
  have hvol : R₁ ^ (-(n : ℝ)) = (R₂ / R₁) ^ n * R₂ ^ (-(n : ℝ)) := by
    rw [div_pow, Real.rpow_neg hR₁.le, Real.rpow_neg hR₂.le, Real.rpow_natCast, Real.rpow_natCast]
    field_simp [hR₁.ne', hR₂.ne']
  have hint : ∫⁻ x, ‖g x‖ₑ ^ r * ENNReal.ofReal (sepPolyWt E c_B R₁ x) ≤
      ENNReal.ofReal ((1 + Real.sqrt n) ^ E) *
        ∫⁻ x, ‖g x‖ₑ ^ r * ENNReal.ofReal (sepPolyWt E c_Q R₂ x) := by
    calc ∫⁻ x, ‖g x‖ₑ ^ r * ENNReal.ofReal (sepPolyWt E c_B R₁ x)
        ≤ ∫⁻ x, ENNReal.ofReal ((1 + Real.sqrt n) ^ E) *
            (‖g x‖ₑ ^ r * ENNReal.ofReal (sepPolyWt E c_Q R₂ x)) := by
          refine lintegral_mono fun x ↦ ?_
          have hpw := ENNReal.ofReal_le_ofReal (polyWeight_subcube_le hE hR₁ hR hc x)
          rw [ENNReal.ofReal_mul (by positivity)] at hpw
          calc ‖g x‖ₑ ^ r * ENNReal.ofReal (sepPolyWt E c_B R₁ x)
              ≤ ‖g x‖ₑ ^ r * (ENNReal.ofReal ((1 + Real.sqrt n) ^ E) *
                  ENNReal.ofReal (sepPolyWt E c_Q R₂ x)) := mul_le_mul_right hpw _
            _ = ENNReal.ofReal ((1 + Real.sqrt n) ^ E) *
                  (‖g x‖ₑ ^ r * ENNReal.ofReal (sepPolyWt E c_Q R₂ x)) := by ring
      _ = ENNReal.ofReal ((1 + Real.sqrt n) ^ E) *
            ∫⁻ x, ‖g x‖ₑ ^ r * ENNReal.ofReal (sepPolyWt E c_Q R₂ x) :=
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
  calc ENNReal.ofReal (R₁ ^ (-(n : ℝ))) *
          ∫⁻ x, ‖g x‖ₑ ^ r * ENNReal.ofReal (sepPolyWt E c_B R₁ x)
      ≤ ENNReal.ofReal (R₁ ^ (-(n : ℝ))) *
          (ENNReal.ofReal ((1 + Real.sqrt n) ^ E) *
            ∫⁻ x, ‖g x‖ₑ ^ r * ENNReal.ofReal (sepPolyWt E c_Q R₂ x)) :=
        mul_le_mul_right hint _
    _ = ENNReal.ofReal ((1 + Real.sqrt n) ^ E * (R₂ / R₁) ^ n) *
          (ENNReal.ofReal (R₂ ^ (-(n : ℝ))) *
            ∫⁻ x, ‖g x‖ₑ ^ r * ENNReal.ofReal (sepPolyWt E c_Q R₂ x)) := by
        rw [hvol, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity)]
        ring

/-- Far-tail polynomial weight gain: outside `hypersurfaceCube c_Q (4 * n * N^2)`, the subcube
weight at scale `N` gains `(2 / N)^E` over the parent weight at scale `N^2`. -/
lemma polyWeight_subcube_tail_le {n : ℕ} (hn : 1 ≤ n) {E : ℝ} (hE : 0 ≤ E) {N : ℝ} (hN : 1 ≤ N)
    {c_B c_Q y : EuclideanSpace ℝ (Fin n)} (hc : c_B ∈ hypersurfaceCube c_Q (N ^ 2))
    (hy : y ∉ hypersurfaceCube c_Q (4 * (n : ℝ) * N ^ 2)) :
    sepPolyWt E c_B N y ≤ (2 / N) ^ E * sepPolyWt E c_Q (N ^ 2) y := by
  have hN_pos : 0 < N := lt_of_lt_of_le zero_lt_one hN
  have hN2_pos : 0 < N ^ 2 := pow_pos hN_pos 2
  have hn_pos : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hfar : 2 * (n : ℝ) * N ^ 2 < ‖y - c_Q‖ := by
    rw [mem_hypersurfaceCube_iff] at hy
    push Not at hy
    obtain ⟨i, hi⟩ := hy
    have hcoord : |y i - c_Q i| ≤ ‖y - c_Q‖ := by
      simpa [WithLp.ofLp_sub, Pi.sub_apply, Real.norm_eq_abs] using PiLp.norm_apply_le (y - c_Q) i
    linarith
  have hsqrt_le : Real.sqrt n ≤ (n : ℝ) := by
    rw [Real.sqrt_le_iff]
    exact ⟨by positivity, by nlinarith⟩
  have hdist : ‖c_B - c_Q‖ ≤ (n : ℝ) * N ^ 2 / 2 := by
    have h1 := norm_sub_le_sqrt_mul_half_of_mem_cube hN2_pos.le hc
    nlinarith
  have hyB : (3 / 4 : ℝ) * ‖y - c_Q‖ ≤ ‖y - c_B‖ := by
    have htri : ‖y - c_Q‖ ≤ ‖y - c_B‖ + ‖c_B - c_Q‖ := by
      have h := norm_add_le (y - c_B) (c_B - c_Q)
      rwa [sub_add_sub_cancel] at h
    linarith
  have hdiv_ge : (2 : ℝ) ≤ ‖y - c_Q‖ / N ^ 2 := by
    rw [le_div_iff₀ hN2_pos]
    nlinarith
  have h1 : 1 + ‖y - c_Q‖ / N ^ 2 ≤ (2 / N) * (1 + ‖y - c_B‖ / N) := by
    have hstep1 : 1 + ‖y - c_Q‖ / N ^ 2 ≤ (3 / 2 : ℝ) * (‖y - c_Q‖ / N ^ 2) := by linarith
    have hstep2 : (3 / 2 : ℝ) * (‖y - c_Q‖ / N ^ 2) ≤ (2 / N) * (‖y - c_B‖ / N) := by
      have heq : (2 / N) * (‖y - c_B‖ / N) = 2 * (‖y - c_B‖ / N ^ 2) := by
        field_simp [hN_pos.ne']
      rw [heq]
      have hdiv_le : (3 / 4 : ℝ) * (‖y - c_Q‖ / N ^ 2) ≤ ‖y - c_B‖ / N ^ 2 := by
        rw [← mul_div_assoc]
        exact div_le_div_of_nonneg_right hyB hN2_pos.le
      linarith
    have hstep3 : (2 / N) * (‖y - c_B‖ / N) ≤ (2 / N) * (1 + ‖y - c_B‖ / N) := by
      have hpos : 0 ≤ 2 / N := by positivity
      nlinarith
    linarith
  have hposA : 0 < 1 + ‖y - c_Q‖ / N ^ 2 := by positivity
  have hposB : 0 < 1 + ‖y - c_B‖ / N := by positivity
  have hposC : 0 < 2 / N := by positivity
  have hrpow : ((2 / N) * (1 + ‖y - c_B‖ / N)) ^ (-E) ≤ (1 + ‖y - c_Q‖ / N ^ 2) ^ (-E) :=
    Real.rpow_le_rpow_of_nonpos hposA h1 (neg_nonpos.mpr hE)
  rw [Real.mul_rpow hposC.le hposB.le] at hrpow
  have hcancel : (2 / N) ^ E * (2 / N) ^ (-E) = 1 := by
    rw [← Real.rpow_add hposC, add_neg_cancel, Real.rpow_zero]
  rw [sepPolyWt_apply, sepPolyWt_apply]
  calc (1 + ‖y - c_B‖ / N) ^ (-E)
      = (2 / N) ^ E * ((2 / N) ^ (-E) * (1 + ‖y - c_B‖ / N) ^ (-E)) := by
        rw [← mul_assoc, hcancel, one_mul]
    _ ≤ (2 / N) ^ E * (1 + ‖y - c_Q‖ / N ^ 2) ^ (-E) :=
        mul_le_mul_of_nonneg_left hrpow (by positivity)

/-- Weighted cube averages of Schwartz functions are always finite for `E ≥ 0`, `R > 0`, `r > 0`. -/
lemma weightedCubeAvg_ne_top {n : ℕ} {E R r : ℝ} (hE : 0 ≤ E) (hR : 0 < R) (hr : 0 < r)
    (c : EuclideanSpace ℝ (Fin n)) (f : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) :
    weightedCubeAvg E c R r f ≠ ⊤ := by
  have hp0 : ENNReal.ofReal r ≠ 0 := by simp [hr]
  have hp_top : ENNReal.ofReal r ≠ ⊤ := ENNReal.ofReal_ne_top
  have hmem : MemLp (f : EuclideanSpace ℝ (Fin n) → ℂ) (ENNReal.ofReal r) volume :=
    f.memLp (ENNReal.ofReal r) hp0 volume
  have hlt : eLpNorm (f : EuclideanSpace ℝ (Fin n) → ℂ) (ENNReal.ofReal r) volume < ⊤ :=
    hmem.eLpNorm_lt_top
  have heq : (∫⁻ x, ‖f x‖ₑ ^ r) ^ (1 / r) =
      eLpNorm (f : EuclideanSpace ℝ (Fin n) → ℂ) (ENNReal.ofReal r) volume := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp_top f.continuous.aestronglyMeasurable,
      ENNReal.toReal_ofReal hr.le]
  have hle : weightedCubeAvg E c R r f ≤
      ENNReal.ofReal (R ^ (-(n : ℝ))) ^ (1 / r) *
        eLpNorm (f : EuclideanSpace ℝ (Fin n) → ℂ) (ENNReal.ofReal r) volume := by
    have hpow : weightedCubeAvg E c R r f = (weightedCubeAvg E c R r f ^ r) ^ (1 / r) := by
      rw [← ENNReal.rpow_mul, mul_one_div_cancel hr.ne', ENNReal.rpow_one]
    rw [hpow, weightedCubeAvg_rpow E c R hr, ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← heq]
    refine mul_le_mul_right (ENNReal.rpow_le_rpow (lintegral_mono fun x ↦ ?_) (by positivity)) _
    have hpw : ENNReal.ofReal (sepPolyWt E c R x) ≤ 1 := by
      simpa [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal (sepPolyWt_le_one hE hR c x)
    exact (mul_le_mul_right hpw _).trans_eq (mul_one _)
  exact ne_of_lt (lt_of_le_of_lt hle
    (ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg (by positivity) ENNReal.ofReal_ne_top) hlt))

end WeightSubcube

/-! ### Section 2: Corner-Aligned Cubic Grids and Subgrid Partitioning -/

section SubGridGeometry

/-- Center of the corner-aligned grid cube `∏_i [R * m i, R * (m i + 1)]`. -/
noncomputable def sepGridCtr {n : ℕ} (R : ℝ) (m : Fin n → ℤ) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 fun i : Fin n ↦ R * ((m i : ℝ) + 1 / 2)

/-- Coordinate evaluation of the corner-aligned grid center `sepGridCtr R m`. -/
@[simp]
lemma sepGridCtr_apply {n : ℕ} (R : ℝ) (m : Fin n → ℤ) (i : Fin n) :
    sepGridCtr R m i = R * ((m i : ℝ) + 1 / 2) := rfl

/-- Center of the `b`-th side-`N` subcube inside `hypersurfaceCube c_Q (N^2)`. -/
noncomputable def subGridCenter {n : ℕ} (c_Q : EuclideanSpace ℝ (Fin n)) (N : ℕ)
    (b : Fin n → Fin N) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 fun i : Fin n ↦ c_Q i + (N : ℝ) * ((b i : ℝ) + 1 / 2 - (N : ℝ) / 2)

/-- Coordinate evaluation of the side-`N` subgrid center `subGridCenter c_Q N b`. -/
@[simp]
lemma subGridCenter_apply {n : ℕ} (c_Q : EuclideanSpace ℝ (Fin n)) (N : ℕ)
    (b : Fin n → Fin N) (i : Fin n) :
    subGridCenter c_Q N b i = c_Q i + (N : ℝ) * ((b i : ℝ) + 1 / 2 - (N : ℝ) / 2) := rfl

/-- Every side-`N` subcube `hypersurfaceCube (subGridCenter c_Q N b) N` lies inside
`hypersurfaceCube c_Q (N^2)`. -/
lemma hypersurfaceCube_subGridCenter_subset {n : ℕ} (c_Q : EuclideanSpace ℝ (Fin n)) {N : ℕ}
    (b : Fin n → Fin N) :
    hypersurfaceCube (subGridCenter c_Q N b) (N : ℝ) ⊆ hypersurfaceCube c_Q ((N : ℝ) ^ 2) := by
  intro x hx
  rw [mem_hypersurfaceCube_iff] at hx ⊢
  intro i
  have hi := hx i
  rw [subGridCenter_apply] at hi
  have hb0 : (0 : ℝ) ≤ (b i : ℝ) := Nat.cast_nonneg _
  have hb1 : (b i : ℝ) + 1 ≤ (N : ℝ) := by exact_mod_cast Nat.succ_le_of_lt (b i).isLt
  have hN0 : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
  rw [abs_le] at hi ⊢
  constructor <;> nlinarith

/-- Every side-`N` subgrid center `subGridCenter c_Q N b` lies in `hypersurfaceCube c_Q (N^2)`. -/
lemma subGridCenter_mem_cube {n : ℕ} (c_Q : EuclideanSpace ℝ (Fin n)) {N : ℕ}
    (b : Fin n → Fin N) :
    subGridCenter c_Q N b ∈ hypersurfaceCube c_Q ((N : ℝ) ^ 2) :=
  hypersurfaceCube_subGridCenter_subset c_Q b (by
    rw [mem_hypersurfaceCube_iff]
    intro i; simp only [sub_self, abs_zero]; positivity)

/-- Distinct subcubes `hypersurfaceCube (subGridCenter c_Q N b) N` have disjoint interiors. -/
lemma pairwiseDisjoint_interior_subGrid {n : ℕ} (c_Q : EuclideanSpace ℝ (Fin n)) {N : ℕ}
    (hN : 0 < N) :
    Set.PairwiseDisjoint (Set.univ : Set (Fin n → Fin N))
      (fun b ↦ interior (hypersurfaceCube (subGridCenter c_Q N b) (N : ℝ))) := by
  intro b₁ _ b₂ _ hne
  change Disjoint _ _
  rw [Set.disjoint_left]
  intro x hx₁ hx₂
  have ⟨i, hi⟩ : ∃ i : Fin n, b₁ i ≠ b₂ i := by
    by_contra hall; push Not at hall; exact hne (funext hall)
  dsimp only at hx₁ hx₂
  rw [interior_hypersurfaceCube_eq] at hx₁ hx₂
  have h1 := hx₁ i
  have h2 := hx₂ i
  rw [subGridCenter_apply] at h1 h2
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hdiff : |(N : ℝ) * ((b₁ i : ℝ) - (b₂ i : ℝ))| < (N : ℝ) := by
    have hsub : (N : ℝ) * ((b₁ i : ℝ) - (b₂ i : ℝ)) =
        (c_Q i + (N : ℝ) * ((b₁ i : ℝ) + 1 / 2 - (N : ℝ) / 2) - x i) +
          (x i - (c_Q i + (N : ℝ) * ((b₂ i : ℝ) + 1 / 2 - (N : ℝ) / 2))) := by ring
    rw [hsub]
    have htri := abs_add_le
      (c_Q i + (N : ℝ) * ((b₁ i : ℝ) + 1 / 2 - (N : ℝ) / 2) - x i)
      (x i - (c_Q i + (N : ℝ) * ((b₂ i : ℝ) + 1 / 2 - (N : ℝ) / 2)))
    rw [abs_sub_comm (c_Q i + (N : ℝ) * ((b₁ i : ℝ) + 1 / 2 - (N : ℝ) / 2)) (x i)] at htri
    linarith
  rw [abs_mul, abs_of_pos hN_pos] at hdiff
  have hlt1 : |(b₁ i : ℝ) - (b₂ i : ℝ)| < 1 := by nlinarith
  have hge1 : (1 : ℝ) ≤ |(b₁ i : ℝ) - (b₂ i : ℝ)| := by
    have hne_z : ((b₁ i : ℕ) : ℤ) - ((b₂ i : ℕ) : ℤ) ≠ 0 := by
      intro h0
      exact hi (Fin.ext (by omega))
    have h1_z : (1 : ℤ) ≤ |((b₁ i : ℕ) : ℤ) - ((b₂ i : ℕ) : ℤ)| := Int.one_le_abs hne_z
    exact_mod_cast h1_z
  linarith

/-- Reindexing equivalence between coarse `N`-grid pairs `(M, b)` and fine integer coordinates. -/
def subGridEquiv (n N : ℕ) (hN : 0 < N) :
    (Fin n → ℤ) × (Fin n → Fin N) ≃ (Fin n → ℤ) where
  toFun p i := (N : ℤ) * p.1 i + (p.2 i : ℤ)
  invFun m := (fun i ↦ m i / (N : ℤ),
    fun i ↦ ⟨(m i % (N : ℤ)).toNat, by
      have hN_pos : (0 : ℤ) < (N : ℤ) := by exact_mod_cast hN
      have hnn : 0 ≤ m i % (N : ℤ) := Int.emod_nonneg (m i) hN_pos.ne'
      have hlt : m i % (N : ℤ) < (N : ℤ) := Int.emod_lt_of_pos (m i) hN_pos
      omega⟩)
  left_inv p := by
    have hN_pos : (0 : ℤ) < (N : ℤ) := by exact_mod_cast hN
    ext i
    · dsimp only
      have h1 : ((N : ℤ) * p.1 i + (p.2 i : ℤ)) / (N : ℤ) =
          p.1 i + ((p.2 i : ℤ)) / (N : ℤ) := by
        rw [add_comm, Int.add_mul_ediv_left _ _ hN_pos.ne', add_comm]
      have h2 : ((p.2 i : ℤ)) / (N : ℤ) = 0 :=
        Int.ediv_eq_zero_of_lt (Int.natCast_nonneg _) (by exact_mod_cast (p.2 i).isLt)
      omega
    · dsimp only
      have hmod : ((N : ℤ) * p.1 i + (p.2 i : ℤ)) % (N : ℤ) = (p.2 i : ℤ) := by
        rw [add_comm, Int.add_mul_emod_self_left,
          Int.emod_eq_of_lt (Int.natCast_nonneg _) (by exact_mod_cast (p.2 i).isLt)]
      rw [hmod]
      exact Int.toNat_natCast (p.2 i).val
  right_inv m := by
    have hN_pos : (0 : ℤ) < (N : ℤ) := by exact_mod_cast hN
    ext i
    dsimp only
    have hnn : 0 ≤ m i % (N : ℤ) := Int.emod_nonneg (m i) hN_pos.ne'
    have hcast : ((m i % (N : ℤ)).toNat : ℤ) = m i % (N : ℤ) := Int.toNat_of_nonneg hnn
    rw [hcast]
    exact Int.mul_ediv_add_emod (m i) (N : ℤ)

/-- Coordinate evaluation of `subGridEquiv`. -/
@[simp]
lemma subGridEquiv_apply (n N : ℕ) (hN : 0 < N) (p : (Fin n → ℤ) × (Fin n → Fin N)) (i : Fin n) :
    subGridEquiv n N hN p i = (N : ℤ) * p.1 i + (p.2 i : ℤ) := rfl

/-- Evaluation of the inverse equivalence `(subGridEquiv n N hN).symm` into Euclidean quotient and
remainder coordinates. -/
@[simp]
lemma subGridEquiv_symm_apply (n N : ℕ) (hN : 0 < N) (m : Fin n → ℤ) :
    (subGridEquiv n N hN).symm m =
      (fun i ↦ m i / (N : ℤ),
        fun i ↦ ⟨(m i % (N : ℤ)).toNat, by
          have hN_pos : (0 : ℤ) < (N : ℤ) := by exact_mod_cast hN
          have hnn : 0 ≤ m i % (N : ℤ) := Int.emod_nonneg (m i) hN_pos.ne'
          have hlt : m i % (N : ℤ) < (N : ℤ) := Int.emod_lt_of_pos (m i) hN_pos
          omega⟩) := rfl

/-- Under `subGridEquiv n N hN`, the fine scale-`N` grid center indexed by `(M, b)` coincides with
the `b`-th subgrid center inside the coarse scale-`N^2` grid cube indexed by `M`. -/
lemma gridCenter_subGridEquiv {n N : ℕ} (hN : 0 < N) (M : Fin n → ℤ) (b : Fin n → Fin N) :
    sepGridCtr (N : ℝ) (subGridEquiv n N hN (M, b)) =
      subGridCenter (sepGridCtr ((N : ℝ) ^ 2) M) N b := by
  ext i
  simp only [sepGridCtr_apply, subGridCenter_apply, subGridEquiv_apply, Int.cast_add,
    Int.cast_mul, Int.cast_natCast]
  ring

end SubGridGeometry

/-! ### Section 3: Single-Scale Multilinear Kakeya Ball Inflation at Exponent `midExp k` -/

section BallInflationQPow

private lemma dualBox_cover_aux {k N B_hor B_ver : ℕ} {A C_t C_g : ℝ}
    (hN : 0 < N) (hA : 1 ≤ A) (hC_t : 0 < C_t)
    (hB_hor : 2 * (k + 2 : ℝ) * A * (1 + C_g) * (N : ℝ) + 1 / 2 ≤ (B_hor : ℝ))
    (hB_ver : 2 * (k + 2 : ℝ) * C_t + 1 / 2 ≤ (B_ver : ℝ))
    {g : EuclideanSpace ℝ (Fin (k + 1))} (hg : ∀ i, |g i| ≤ C_g)
    {M_fin : Finset (Fin (k + 2) → ℤ)}
    (hM_mem : ∀ m : Fin (k + 2) → ℤ,
      m ∈ M_fin ↔
        (∀ i : Fin (k + 1), |(m i.castSucc : ℝ)| ≤ (B_hor : ℝ)) ∧
          |(m (Fin.last (k + 1)) : ℝ)| ≤ (B_ver : ℝ))
    {c_Q y : EuclideanSpace ℝ (Fin (k + 2))}
    (hy : y ∈ hypersurfaceCube c_Q (4 * (k + 2 : ℝ) * (N : ℝ) ^ 2)) :
    let hr : A * (N : ℝ)⁻¹ ≠ 0 :=
      (mul_pos (lt_of_lt_of_le zero_lt_one hA) (inv_pos.mpr (Nat.cast_pos.mpr hN))).ne'
    let ht : C_t * (N : ℝ)⁻¹ ^ 2 ≠ 0 :=
      (mul_pos hC_t (pow_pos (inv_pos.mpr (Nat.cast_pos.mpr hN)) 2)).ne'
    ∃ m ∈ M_fin,
      y ∈ (fun w ↦ c_Q + adjointCLE (capAffineCLE g hr ht) w) ''
        hypersurfaceCube (sepIV m) 1 := by
  intro hr ht
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hr_pos : 0 < A * (N : ℝ)⁻¹ := by positivity
  have ht_pos : 0 < C_t * (N : ℝ)⁻¹ ^ 2 := by positivity
  let v : EuclideanSpace ℝ (Fin (k + 2)) := y - c_Q
  let w : EuclideanSpace ℝ (Fin (k + 2)) := WithLp.toLp 2 (Fin.snoc
    (fun i : Fin (k + 1) ↦ (A * (N : ℝ)⁻¹) *
      (v i.castSucc + v (Fin.last (k + 1)) * g i))
    ((C_t * (N : ℝ)⁻¹ ^ 2) * v (Fin.last (k + 1))))
  have hadj_w : adjointCLE (capAffineCLE g hr ht) w = v := by
    have ha := adjointCLE_capAffineCLE_apply g hr ht w
    ext i
    refine Fin.lastCases ?_ (fun j ↦ ?_) i
    · rw [ha.2]
      simp only [w, Fin.snoc_last]
      rw [inv_mul_cancel_left₀ ht_pos.ne']
    · rw [ha.1 j]
      simp only [w, Fin.snoc_castSucc, Fin.snoc_last]
      rw [inv_mul_cancel_left₀ hr_pos.ne', inv_mul_cancel_left₀ ht_pos.ne']
      ring
  let m : Fin (k + 2) → ℤ := fun i ↦ round (w i)
  have hv_bd : ∀ i : Fin (k + 2), |v i| ≤ 2 * (k + 2 : ℝ) * (N : ℝ) ^ 2 := fun i ↦ by
    have hi := mem_hypersurfaceCube_iff.mp hy i
    have hhalf : 4 * (k + 2 : ℝ) * (N : ℝ) ^ 2 / 2 = 2 * (k + 2 : ℝ) * (N : ℝ) ^ 2 := by ring
    rwa [hhalf] at hi
  have hm_in : m ∈ M_fin := by
    rw [hM_mem]
    constructor
    · intro i
      have hround := abs_sub_round (w i.castSucc)
      have hm_le : |(m i.castSucc : ℝ)| ≤ |w i.castSucc| + 1 / 2 := by
        have htri := abs_add_le ((m i.castSucc : ℝ) - w i.castSucc) (w i.castSucc)
        rw [sub_add_cancel, abs_sub_comm] at htri
        linarith
      have hw_le : |w i.castSucc| ≤ 2 * (k + 2 : ℝ) * A * (1 + C_g) * (N : ℝ) := by
        simp only [w, Fin.snoc_castSucc, abs_mul, abs_of_pos hr_pos]
        have hsum : |v i.castSucc + v (Fin.last (k + 1)) * g i| ≤
            (1 + C_g) * (2 * (k + 2 : ℝ) * (N : ℝ) ^ 2) := by
          calc |v i.castSucc + v (Fin.last (k + 1)) * g i|
              ≤ |v i.castSucc| + |v (Fin.last (k + 1))| * |g i| := by
                simpa [abs_mul] using abs_add_le (v i.castSucc) (v (Fin.last (k + 1)) * g i)
            _ ≤ 2 * (k + 2 : ℝ) * (N : ℝ) ^ 2 +
                  (2 * (k + 2 : ℝ) * (N : ℝ) ^ 2) * C_g := by
                gcongr
                · exact hv_bd i.castSucc
                · exact hv_bd (Fin.last (k + 1))
                · exact hg i
            _ = (1 + C_g) * (2 * (k + 2 : ℝ) * (N : ℝ) ^ 2) := by ring
        calc A * (N : ℝ)⁻¹ * |v i.castSucc + v (Fin.last (k + 1)) * g i|
            ≤ A * (N : ℝ)⁻¹ * ((1 + C_g) * (2 * (k + 2 : ℝ) * (N : ℝ) ^ 2)) :=
              mul_le_mul_of_nonneg_left hsum hr_pos.le
          _ = 2 * (k + 2 : ℝ) * A * (1 + C_g) * (N : ℝ) := by
              have hNinv : (N : ℝ)⁻¹ * (N : ℝ) ^ 2 = (N : ℝ) := by
                rw [sq, ← mul_assoc, inv_mul_cancel₀ hN_pos.ne', one_mul]
              calc A * (N : ℝ)⁻¹ * ((1 + C_g) * (2 * (k + 2 : ℝ) * (N : ℝ) ^ 2))
                  = 2 * (k + 2 : ℝ) * A * (1 + C_g) * ((N : ℝ)⁻¹ * (N : ℝ) ^ 2) := by ring
                _ = 2 * (k + 2 : ℝ) * A * (1 + C_g) * (N : ℝ) := by rw [hNinv]
      linarith
    · have hround := abs_sub_round (w (Fin.last (k + 1)))
      have hm_le : |(m (Fin.last (k + 1)) : ℝ)| ≤ |w (Fin.last (k + 1))| + 1 / 2 := by
        have htri := abs_add_le ((m (Fin.last (k + 1)) : ℝ) - w (Fin.last (k + 1)))
          (w (Fin.last (k + 1)))
        rw [sub_add_cancel, abs_sub_comm] at htri
        linarith
      have hw_le : |w (Fin.last (k + 1))| ≤ 2 * (k + 2 : ℝ) * C_t := by
        simp only [w, Fin.snoc_last, abs_mul, abs_of_pos ht_pos]
        have hNinv2 : (N : ℝ)⁻¹ ^ 2 * (N : ℝ) ^ 2 = 1 := by
          rw [inv_pow, inv_mul_cancel₀ (pow_pos hN_pos 2).ne']
        calc C_t * (N : ℝ)⁻¹ ^ 2 * |v (Fin.last (k + 1))|
            ≤ C_t * (N : ℝ)⁻¹ ^ 2 * (2 * (k + 2 : ℝ) * (N : ℝ) ^ 2) :=
              mul_le_mul_of_nonneg_left (hv_bd (Fin.last (k + 1))) ht_pos.le
          _ = 2 * (k + 2 : ℝ) * C_t * ((N : ℝ)⁻¹ ^ 2 * (N : ℝ) ^ 2) := by ring
          _ = 2 * (k + 2 : ℝ) * C_t := by rw [hNinv2, mul_one]
      linarith
  refine ⟨m, hm_in, w, ?_, ?_⟩
  · rw [mem_hypersurfaceCube_iff]
    intro i
    simpa [m, sepIV_apply] using abs_sub_round (w i)
  · dsimp only
    rw [hadj_w]
    simp [v]

private lemma dualBox_loc_aux {k N B_hor B_ver : ℕ} {A C_t C_g : ℝ}
    (hN : 0 < N) (hA : 1 ≤ A) (hC_t : 0 < C_t) (hC_g : 0 < C_g)
    (hBhor_le : (B_hor : ℝ) / (N : ℝ) ≤ 2 * (k + 2 : ℝ) * A * (1 + C_g) + 2)
    {g : EuclideanSpace ℝ (Fin (k + 1))} (hg : ∀ i, |g i| ≤ C_g)
    {m u : Fin (k + 2) → ℤ}
    (hm_hor : ∀ i : Fin (k + 1), |(m i.castSucc : ℝ)| ≤ (B_hor : ℝ))
    (hm_ver : |(m (Fin.last (k + 1)) : ℝ)| ≤ (B_ver : ℝ))
    {c_Q z : EuclideanSpace ℝ (Fin (k + 2))} :
    let hr : A * (N : ℝ)⁻¹ ≠ 0 :=
      (mul_pos (lt_of_lt_of_le zero_lt_one hA) (inv_pos.mpr (Nat.cast_pos.mpr hN))).ne'
    let ht : C_t * (N : ℝ)⁻¹ ^ 2 ≠ 0 :=
      (mul_pos hC_t (pow_pos (inv_pos.mpr (Nat.cast_pos.mpr hN)) 2)).ne'
    z ∈ (fun w ↦ c_Q + adjointCLE (capAffineCLE g hr ht) w) ''
        hypersurfaceCube (sepIV (m + u)) 1 →
      1 + ‖z - c_Q‖ / (N : ℝ) ^ 2 ≤
        (1 + (k + 2 : ℝ) *
          ((A⁻¹ * (2 * (k + 2 : ℝ) * A * (1 + C_g) + 3) + C_t⁻¹ * C_g * ((B_ver : ℝ) + 2)) +
            C_t⁻¹ * ((B_ver : ℝ) + 2))) *
          (1 + ‖sepIV u‖) := by
  intro hr ht ⟨w, hw, hz⟩
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hN_ge1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hA_pos : 0 < A := lt_of_lt_of_le zero_lt_one hA
  have hr_pos : 0 < A * (N : ℝ)⁻¹ := by positivity
  have ht_pos : 0 < C_t * (N : ℝ)⁻¹ ^ 2 := by positivity
  have hz_eq : z - c_Q = adjointCLE (capAffineCLE g hr ht) w := by
    rw [← hz, add_sub_cancel_left]
  have ha := adjointCLE_capAffineCLE_apply g hr ht w
  have hw_coord : ∀ i : Fin (k + 2), |w i| ≤ |(m i : ℝ)| + ‖sepIV u‖ + 1 / 2 := fun i ↦ by
    have hi := mem_hypersurfaceCube_iff.mp hw i
    have hu_i : |(u i : ℝ)| ≤ ‖sepIV u‖ := by
      simpa [sepIV_apply, Real.norm_eq_abs] using PiLp.norm_apply_le (sepIV u) i
    have htri : |w i| ≤ |w i - (sepIV (m + u)) i| + |(sepIV (m + u)) i| := by
      have h := abs_add_le (w i - (sepIV (m + u)) i) ((sepIV (m + u)) i)
      rwa [sub_add_cancel] at h
    have hmu : |(sepIV (m + u)) i| ≤ |(m i : ℝ)| + |(u i : ℝ)| := by
      simp only [sepIV_apply, Pi.add_apply, Int.cast_add]
      exact abs_add_le _ _
    linarith
  have hht_inv : (C_t * (N : ℝ)⁻¹ ^ 2)⁻¹ / (N : ℝ) ^ 2 = C_t⁻¹ := by
    rw [mul_inv, inv_pow, inv_inv, div_eq_mul_inv, mul_assoc,
      mul_inv_cancel₀ (pow_pos hN_pos 2).ne', mul_one]
  have hhr_inv : (A * (N : ℝ)⁻¹)⁻¹ / (N : ℝ) ^ 2 = A⁻¹ * (N : ℝ)⁻¹ := by
    rw [mul_inv, inv_inv, div_eq_mul_inv, sq, mul_inv, mul_assoc, mul_inv_cancel_left₀ hN_pos.ne']
  have hw_last : |w (Fin.last (k + 1))| ≤ ((B_ver : ℝ) + 2) * (1 + ‖sepIV u‖) := by
    have hw_l := hw_coord (Fin.last (k + 1))
    have hnn : 0 ≤ ‖sepIV u‖ := norm_nonneg _
    have hBnn : (0 : ℝ) ≤ (B_ver : ℝ) := Nat.cast_nonneg _
    nlinarith
  set C_ver : ℝ := C_t⁻¹ * ((B_ver : ℝ) + 2)
  set C_hor : ℝ :=
    A⁻¹ * (2 * (k + 2 : ℝ) * A * (1 + C_g) + 3) + C_t⁻¹ * C_g * ((B_ver : ℝ) + 2)
  have hlast_bd : |(z - c_Q) (Fin.last (k + 1))| / (N : ℝ) ^ 2 ≤ C_ver * (1 + ‖sepIV u‖) := by
    rw [hz_eq, ha.2, abs_mul, abs_inv, abs_of_pos ht_pos, mul_div_right_comm, hht_inv]
    calc C_t⁻¹ * |w (Fin.last (k + 1))|
        ≤ C_t⁻¹ * (((B_ver : ℝ) + 2) * (1 + ‖sepIV u‖)) :=
          mul_le_mul_of_nonneg_left hw_last (inv_nonneg.mpr hC_t.le)
      _ = C_ver * (1 + ‖sepIV u‖) := by ring
  have hhor_bd : ∀ i : Fin (k + 1),
      |(z - c_Q) i.castSucc| / (N : ℝ) ^ 2 ≤ C_hor * (1 + ‖sepIV u‖) := fun i ↦ by
    rw [hz_eq, ha.1 i]
    have htri : |(A * (N : ℝ)⁻¹)⁻¹ * w i.castSucc -
          (C_t * (N : ℝ)⁻¹ ^ 2)⁻¹ * w (Fin.last (k + 1)) * g i| ≤
        (A * (N : ℝ)⁻¹)⁻¹ * |w i.castSucc| +
          (C_t * (N : ℝ)⁻¹ ^ 2)⁻¹ * |w (Fin.last (k + 1))| * C_g := by
      have h1 := abs_sub ((A * (N : ℝ)⁻¹)⁻¹ * w i.castSucc)
        ((C_t * (N : ℝ)⁻¹ ^ 2)⁻¹ * w (Fin.last (k + 1)) * g i)
      rw [abs_mul, abs_inv, abs_of_pos hr_pos, abs_mul, abs_mul, abs_inv,
        abs_of_pos ht_pos] at h1
      have hgi := hg i
      have hnn : 0 ≤ (C_t * (N : ℝ)⁻¹ ^ 2)⁻¹ * |w (Fin.last (k + 1))| := by positivity
      nlinarith
    have hterm1 : (A * (N : ℝ)⁻¹)⁻¹ * |w i.castSucc| / (N : ℝ) ^ 2 ≤
        A⁻¹ * (2 * (k + 2 : ℝ) * A * (1 + C_g) + 3) * (1 + ‖sepIV u‖) := by
      have hsimp : (A * (N : ℝ)⁻¹)⁻¹ * |w i.castSucc| / (N : ℝ) ^ 2 =
          A⁻¹ * (|w i.castSucc| / (N : ℝ)) := by
        rw [mul_div_right_comm, hhr_inv, mul_assoc, mul_comm (N : ℝ)⁻¹, ← div_eq_mul_inv]
      rw [hsimp, mul_assoc]
      have hdiv_w : |w i.castSucc| / (N : ℝ) ≤
          (2 * (k + 2 : ℝ) * A * (1 + C_g) + 3) * (1 + ‖sepIV u‖) := by
        have hw_i := hw_coord i.castSucc
        have hm_i := hm_hor i
        have hstep : |w i.castSucc| / (N : ℝ) ≤
            (B_hor : ℝ) / (N : ℝ) + ‖sepIV u‖ / (N : ℝ) + (1 / 2) / (N : ℝ) := by
          have hsum_le : |w i.castSucc| ≤ (B_hor : ℝ) + ‖sepIV u‖ + 1 / 2 := by linarith
          calc |w i.castSucc| / (N : ℝ)
              ≤ ((B_hor : ℝ) + ‖sepIV u‖ + 1 / 2) / (N : ℝ) :=
                div_le_div_of_nonneg_right hsum_le hN_pos.le
            _ = (B_hor : ℝ) / (N : ℝ) + ‖sepIV u‖ / (N : ℝ) + (1 / 2) / (N : ℝ) := by ring
        have hu_div : ‖sepIV u‖ / (N : ℝ) ≤ ‖sepIV u‖ :=
          div_le_self (norm_nonneg _) hN_ge1
        have hhalf_div : (1 / 2 : ℝ) / (N : ℝ) ≤ 1 := by
          rw [div_le_iff₀ hN_pos]; linarith
        have hnn : 0 ≤ ‖sepIV u‖ := norm_nonneg _
        have hpos_coef : 0 ≤ 2 * (k + 2 : ℝ) * A * (1 + C_g) := by positivity
        nlinarith
      exact mul_le_mul_of_nonneg_left hdiv_w (inv_nonneg.mpr hA_pos.le)
    have hterm2 : (C_t * (N : ℝ)⁻¹ ^ 2)⁻¹ * |w (Fin.last (k + 1))| * C_g / (N : ℝ) ^ 2 ≤
        C_t⁻¹ * C_g * ((B_ver : ℝ) + 2) * (1 + ‖sepIV u‖) := by
      have hsimp : (C_t * (N : ℝ)⁻¹ ^ 2)⁻¹ * |w (Fin.last (k + 1))| * C_g / (N : ℝ) ^ 2 =
          C_t⁻¹ * C_g * |w (Fin.last (k + 1))| := by
        calc (C_t * (N : ℝ)⁻¹ ^ 2)⁻¹ * |w (Fin.last (k + 1))| * C_g / (N : ℝ) ^ 2
            = ((C_t * (N : ℝ)⁻¹ ^ 2)⁻¹ / (N : ℝ) ^ 2) * C_g * |w (Fin.last (k + 1))| := by ring
          _ = C_t⁻¹ * C_g * |w (Fin.last (k + 1))| := by rw [hht_inv]
      rw [hsimp, mul_assoc (C_t⁻¹ * C_g)]
      exact mul_le_mul_of_nonneg_left hw_last (by positivity)
    have hdiv_tri : |(A * (N : ℝ)⁻¹)⁻¹ * w i.castSucc -
          (C_t * (N : ℝ)⁻¹ ^ 2)⁻¹ * w (Fin.last (k + 1)) * g i| / (N : ℝ) ^ 2 ≤
        (A * (N : ℝ)⁻¹)⁻¹ * |w i.castSucc| / (N : ℝ) ^ 2 +
          (C_t * (N : ℝ)⁻¹ ^ 2)⁻¹ * |w (Fin.last (k + 1))| * C_g / (N : ℝ) ^ 2 := by
      rw [← add_div]
      exact div_le_div_of_nonneg_right htri (pow_pos hN_pos 2).le
    have hC_hor_eq : C_hor * (1 + ‖sepIV u‖) =
        A⁻¹ * (2 * (k + 2 : ℝ) * A * (1 + C_g) + 3) * (1 + ‖sepIV u‖) +
          C_t⁻¹ * C_g * ((B_ver : ℝ) + 2) * (1 + ‖sepIV u‖) := by ring
    linarith
  have hnorm_le_sum : ‖z - c_Q‖ ≤ ∑ i : Fin (k + 2), |(z - c_Q) i| := by
    have h1 := EuclideanSpace.norm_eq (z - c_Q)
    have h2 : ∑ i : Fin (k + 2), ‖(z - c_Q) i‖ ^ 2 ≤ (∑ i : Fin (k + 2), |(z - c_Q) i|) ^ 2 := by
      calc ∑ i : Fin (k + 2), ‖(z - c_Q) i‖ ^ 2
          = ∑ i : Fin (k + 2), |(z - c_Q) i| ^ 2 := by simp [Real.norm_eq_abs]
        _ ≤ (∑ i : Fin (k + 2), |(z - c_Q) i|) ^ 2 :=
            Finset.sum_sq_le_sq_sum_of_nonneg fun i _ ↦ abs_nonneg _
    rw [h1]
    exact Real.sqrt_le_iff.mpr ⟨Finset.sum_nonneg fun i _ ↦ abs_nonneg _, h2⟩
  have hsum_bd : (∑ i : Fin (k + 2), |(z - c_Q) i|) / (N : ℝ) ^ 2 ≤
      (k + 2 : ℝ) * (C_hor + C_ver) * (1 + ‖sepIV u‖) := by
    rw [Finset.sum_div]
    calc ∑ i : Fin (k + 2), |(z - c_Q) i| / (N : ℝ) ^ 2
        ≤ ∑ _ : Fin (k + 2), (C_hor + C_ver) * (1 + ‖sepIV u‖) := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          refine Fin.lastCases ?_ (fun j ↦ ?_) i
          · have hnn : 0 ≤ C_hor * (1 + ‖sepIV u‖) := by positivity
            linarith [hlast_bd]
          · have hnn : 0 ≤ C_ver * (1 + ‖sepIV u‖) := by positivity
            linarith [hhor_bd j]
      _ = (k + 2 : ℝ) * (C_hor + C_ver) * (1 + ‖sepIV u‖) := by
          simp [mul_assoc]
  have hdiv_norm : ‖z - c_Q‖ / (N : ℝ) ^ 2 ≤
      (k + 2 : ℝ) * (C_hor + C_ver) * (1 + ‖sepIV u‖) :=
    (div_le_div_of_nonneg_right hnorm_le_sum (pow_pos hN_pos 2).le).trans hsum_bd
  have hnn : 0 ≤ ‖sepIV u‖ := norm_nonneg _
  change 1 + ‖z - c_Q‖ / (N : ℝ) ^ 2 ≤ (1 + (k + 2 : ℝ) * (C_hor + C_ver)) * (1 + ‖sepIV u‖)
  rw [add_mul, one_mul]
  linarith

/-- Anisotropic finite dual-box index set `M_fin` covering `hypersurfaceCube c_Q (4 * (k+2) * N^2)`
together with `N`-independent polynomial localization on `c_Q + L^*(Q(m + u, 1))`. -/
lemma dualBox_cover_and_loc (k : ℕ) {M c_eta A : ℝ} (hM : 0 ≤ M) (hA : 1 ≤ A) :
    let C_t : ℝ := 2 + (M + 1) * (k + 1 : ℝ) * A ^ 2
    ∃ C_z : ℝ, 0 < C_z ∧
      ∀ (N : ℕ) (hN : 0 < N),
        ∃ M_fin : Finset (Fin (k + 2) → ℤ),
          ∀ (η : ℝ → ℝ), IsModelCurve η M c_eta →
            ∀ (σ : Fin k → ℝ), IsSignTuple σ →
              ∀ (θ : EuclideanSpace ℝ (Fin (k + 1))), (∀ i, |θ i| ≤ 2) →
                ∀ (c_Q : EuclideanSpace ℝ (Fin (k + 2))),
                  let L := capAffineCLE (modelGrad η σ θ)
                    (mul_pos (lt_of_lt_of_le zero_lt_one hA)
                      (inv_pos.mpr (Nat.cast_pos.mpr hN))).ne'
                    (mul_pos (by positivity : 0 < C_t)
                      (pow_pos (inv_pos.mpr (Nat.cast_pos.mpr hN)) 2)).ne'
                  (∀ y ∈ hypersurfaceCube c_Q (4 * (k + 2 : ℝ) * (N : ℝ) ^ 2),
                    ∃ m ∈ M_fin,
                      y ∈ (fun w ↦ c_Q + adjointCLE L w) '' hypersurfaceCube (sepIV m) 1) ∧
                  (∀ m ∈ M_fin, ∀ (u : Fin (k + 2) → ℤ),
                    ∀ z ∈ (fun w ↦ c_Q + adjointCLE L w) '' hypersurfaceCube (sepIV (m + u)) 1,
                      1 + ‖z - c_Q‖ / (N : ℝ) ^ 2 ≤ C_z * (1 + ‖sepIV u‖)) := by
  intro C_t
  have hC_t_pos : 0 < C_t := by positivity
  set C_g : ℝ := 2 * (M + 1)
  have hC_g_pos : 0 < C_g := by positivity
  set B_ver : ℕ := ⌈2 * (k + 2 : ℝ) * C_t⌉₊ + 1
  set C_z : ℝ := 1 + (k + 2 : ℝ) *
    ((A⁻¹ * (2 * (k + 2 : ℝ) * A * (1 + C_g) + 3) + C_t⁻¹ * C_g * ((B_ver : ℝ) + 2)) +
      C_t⁻¹ * ((B_ver : ℝ) + 2))
  have hC_z_pos : 0 < C_z := by positivity
  refine ⟨C_z, hC_z_pos, fun N hN ↦ ?_⟩
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  set B_hor : ℕ := ⌈2 * (k + 2 : ℝ) * A * (1 + C_g) * (N : ℝ)⌉₊ + 1
  let B_bound : Fin (k + 2) → ℕ := Fin.snoc (fun _ : Fin (k + 1) ↦ B_hor) B_ver
  let M_fin : Finset (Fin (k + 2) → ℤ) :=
    Fintype.piFinset fun i : Fin (k + 2) ↦ Finset.Icc (-(B_bound i : ℤ)) (B_bound i : ℤ)
  have hB_hor_ge : 2 * (k + 2 : ℝ) * A * (1 + C_g) * (N : ℝ) + 1 / 2 ≤ (B_hor : ℝ) := by
    have hceil : 2 * (k + 2 : ℝ) * A * (1 + C_g) * (N : ℝ) ≤
        (⌈2 * (k + 2 : ℝ) * A * (1 + C_g) * (N : ℝ)⌉₊ : ℝ) := Nat.le_ceil _
    have hB : (B_hor : ℝ) = (⌈2 * (k + 2 : ℝ) * A * (1 + C_g) * (N : ℝ)⌉₊ : ℝ) + 1 := by
      simp [B_hor]
    linarith
  have hB_ver_ge : 2 * (k + 2 : ℝ) * C_t + 1 / 2 ≤ (B_ver : ℝ) := by
    have hceil : 2 * (k + 2 : ℝ) * C_t ≤ (⌈2 * (k + 2 : ℝ) * C_t⌉₊ : ℝ) := Nat.le_ceil _
    have hB : (B_ver : ℝ) = (⌈2 * (k + 2 : ℝ) * C_t⌉₊ : ℝ) + 1 := by simp [B_ver]
    linarith
  have hB_hor_le : (B_hor : ℝ) / (N : ℝ) ≤ 2 * (k + 2 : ℝ) * A * (1 + C_g) + 2 := by
    have hceil_lt : (⌈2 * (k + 2 : ℝ) * A * (1 + C_g) * (N : ℝ)⌉₊ : ℝ) ≤
        2 * (k + 2 : ℝ) * A * (1 + C_g) * (N : ℝ) + 1 :=
      (Nat.ceil_lt_add_one (by positivity)).le
    have hB : (B_hor : ℝ) = (⌈2 * (k + 2 : ℝ) * A * (1 + C_g) * (N : ℝ)⌉₊ : ℝ) + 1 := by
      simp [B_hor]
    have hN_ge1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    rw [div_le_iff₀ hN_pos]
    nlinarith
  have hM_mem : ∀ m : Fin (k + 2) → ℤ,
      m ∈ M_fin ↔
        (∀ i : Fin (k + 1), |(m i.castSucc : ℝ)| ≤ (B_hor : ℝ)) ∧
          |(m (Fin.last (k + 1)) : ℝ)| ≤ (B_ver : ℝ) := fun m ↦ by
    simp only [M_fin, Fintype.mem_piFinset, Finset.mem_Icc]
    constructor
    · intro hm
      constructor
      · intro i
        have hi := hm i.castSucc
        simp only [B_bound, Fin.snoc_castSucc] at hi
        rw [abs_le]
        exact ⟨by exact_mod_cast hi.1, by exact_mod_cast hi.2⟩
      · have hl := hm (Fin.last (k + 1))
        simp only [B_bound, Fin.snoc_last] at hl
        rw [abs_le]
        exact ⟨by exact_mod_cast hl.1, by exact_mod_cast hl.2⟩
    · rintro ⟨hhor, hver⟩ i
      refine Fin.lastCases ?_ (fun j ↦ ?_) i
      · simp only [B_bound, Fin.snoc_last]
        rw [abs_le] at hver
        exact ⟨by exact_mod_cast hver.1, by exact_mod_cast hver.2⟩
      · simp only [B_bound, Fin.snoc_castSucc]
        have hj := hhor j
        rw [abs_le] at hj
        exact ⟨by exact_mod_cast hj.1, by exact_mod_cast hj.2⟩
  refine ⟨M_fin, fun η hη σ hσ θ hθ c_Q ↦ ?_⟩
  have hgrad_coord : ∀ i : Fin (k + 1), |modelGrad η σ θ i| ≤ C_g := fun i ↦ by
    refine Fin.cases ?_ (fun j ↦ ?_) i
    · rw [modelGrad_zero]
      have h1 := abs_deriv_modelCurve_le hη (θ 0)
      have h2 := hθ 0
      nlinarith
    · rw [modelGrad_succ, abs_mul, hσ.abs j, one_mul]
      have h2 := hθ j.succ
      linarith
  refine ⟨fun y hy ↦
    dualBox_cover_aux hN hA hC_t_pos hB_hor_ge hB_ver_ge hgrad_coord hM_mem hy,
    fun m hm u z hz ↦ ?_⟩
  have hm_bd := (hM_mem m).mp hm
  exact dualBox_loc_aux hN hA hC_t_pos hC_g_pos hB_hor_le hgrad_coord hm_bd.1 hm_bd.2 hz

private lemma pointwise_body_tube_bound_pt {k N : ℕ} {A C_t E_loc q C_loc : ℝ}
    {η : ℝ → ℝ} {σ : Fin k → ℝ} (hA : 1 ≤ A) (hN : 0 < N) (hC_t : 0 < C_t)
    {c_Q c_B x y : EuclideanSpace ℝ (Fin (k + 2))}
    (hx : x ∈ hypersurfaceCube c_B (N : ℝ)) (hy : y ∈ hypersurfaceCube c_B (N : ℝ))
    {M_fin : Finset (Fin (k + 2) → ℤ)} {θ : EuclideanSpace ℝ (Fin (k + 1))}
    (f : 𝓢(EuclideanSpace ℝ (Fin (k + 2)), ℂ))
    (hr : A * (N : ℝ)⁻¹ ≠ 0) (ht : C_t * (N : ℝ)⁻¹ ^ 2 ≠ 0)
    (hsupp_box : tsupport (𝓕 (f : EuclideanSpace ℝ (Fin (k + 2)) → ℂ)) ⊆
      {ξ | capAffineCLE (modelGrad η σ θ) hr ht ξ +
        (-capAffineCLE (modelGrad η σ θ) hr ht (graphPoint (modelPhase η σ) θ)) ∈
        hypersurfaceCube 0 1})
    (hcov : ∀ z ∈ hypersurfaceCube c_Q (4 * (k + 2 : ℝ) * (N : ℝ) ^ 2),
      ∃ m ∈ M_fin, z ∈ (fun w ↦ c_Q + adjointCLE (capAffineCLE (modelGrad η σ θ) hr ht) w) ''
        hypersurfaceCube (sepIV m) 1)
    (hloc : ∀ (L' : EuclideanSpace ℝ (Fin (k + 2)) ≃L[ℝ] EuclideanSpace ℝ (Fin (k + 2)))
      (b' : EuclideanSpace ℝ (Fin (k + 2))) (g : 𝓢(EuclideanSpace ℝ (Fin (k + 2)), ℂ)),
      tsupport (𝓕 (g : EuclideanSpace ℝ (Fin (k + 2)) → ℂ)) ⊆
        {ξ | L' ξ + b' ∈ hypersurfaceCube 0 1} →
      ∀ (x₀ z : EuclideanSpace ℝ (Fin (k + 2))),
        z ∈ (fun w ↦ x₀ + adjointCLE L' w) '' hypersurfaceCube 0 1 →
        ‖g z‖ₑ ^ q ≤ ENNReal.ofReal C_loc *
          ∑' u : Fin (k + 2) → ℤ, ENNReal.ofReal ((1 + ‖sepIV u‖) ^ (-E_loc)) *
            (ENNReal.ofReal |LinearMap.det L'.toLinearMap|⁻¹ *
              ∫⁻ z' in (fun w ↦ x₀ + adjointCLE L' w) '' hypersurfaceCube (sepIV u) 1,
                ‖g z'‖ₑ ^ q))
    (l : Fin (k + 2) → ℤ) :
    let L := capAffineCLE (modelGrad η σ θ) hr ht
    let Q_cut := hypersurfaceCube c_Q (4 * (k + 2 : ℝ) * (N : ℝ) ^ 2)
    let R_tube := Real.sqrt (k + 1 : ℝ) + Real.sqrt (k + 2 : ℝ)
    Q_cut.indicator (fun z ↦ ‖f z‖ₑ ^ q) (y + (N : ℝ) • sepIV l) ≤
      ENNReal.ofReal C_loc *
        ∑' u : Fin (k + 2) → ℤ, ENNReal.ofReal ((1 + ‖sepIV u‖) ^ (-E_loc)) *
          ∑ m ∈ M_fin,
            (ENNReal.ofReal |LinearMap.det L.toLinearMap|⁻¹ *
              ∫⁻ z in (fun w ↦ c_Q + adjointCLE L w) ''
                hypersurfaceCube (sepIV (m + u)) 1, ‖f z‖ₑ ^ q) *
            (infTube (c_Q + adjointCLE L (sepIV m) - (N : ℝ) • sepIV l)
              (modelUnitNormal η σ θ) (R_tube * (N : ℝ))).indicator 1 x := by
  intro L Q_cut R_tube
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hr_pos : 0 < A * (N : ℝ)⁻¹ := by positivity
  have ht_pos : 0 < C_t * (N : ℝ)⁻¹ ^ 2 := by positivity
  by_cases hmem : y + (N : ℝ) • sepIV l ∈ Q_cut
  · rw [Set.indicator_of_mem hmem]
    obtain ⟨m, hm, hm_box⟩ := hcov (y + (N : ℝ) • sepIV l) hmem
    have hbox0 : y + (N : ℝ) • sepIV l ∈
        (fun w ↦ (c_Q + adjointCLE L (sepIV m)) + adjointCLE L w) '' hypersurfaceCube 0 1 := by
      rcases hm_box with ⟨w, hw, hwy⟩
      refine ⟨w - sepIV m, ?_, ?_⟩
      · rw [mem_hypersurfaceCube_iff] at hw ⊢
        intro i; simpa [WithLp.ofLp_sub, Pi.sub_apply] using hw i
      · dsimp only
        rw [map_sub]
        dsimp only at hwy
        rw [← hwy]
        abel
    have htube_in : x ∈ infTube (c_Q + adjointCLE L (sepIV m) - (N : ℝ) • sepIV l)
        (modelUnitNormal η σ θ) (R_tube * (N : ℝ)) := by
      have htub := dualBox_subset_infTube η σ θ hr_pos ht_pos c_Q m hm_box
      rcases htub with ⟨s, hs⟩
      refine ⟨s, ?_⟩
      have hsub : x - (c_Q + adjointCLE L (sepIV m) - (N : ℝ) • sepIV l +
            s • modelUnitNormal η σ θ) =
          (x - y) + (y + (N : ℝ) • sepIV l -
            (c_Q + adjointCLE L (sepIV m) + s • modelUnitNormal η σ θ)) := by abel
      rw [hsub]
      have hxy : ‖x - y‖ ≤ Real.sqrt (k + 2 : ℝ) * (N : ℝ) := by
        have hx1 := norm_sub_le_sqrt_mul_half_of_mem_cube hN_pos.le hx
        have hy1 := norm_sub_le_sqrt_mul_half_of_mem_cube hN_pos.le hy
        have htri : ‖x - y‖ ≤ ‖x - c_B‖ + ‖y - c_B‖ := by
          have h := norm_add_le (x - c_B) (c_B - y)
          rw [sub_add_sub_cancel, norm_sub_rev c_B y] at h
          exact h
        have hcast : (Real.sqrt (k + 2 : ℕ) : ℝ) = Real.sqrt (k + 2 : ℝ) := by push_cast; rfl
        rw [hcast] at hx1 hy1
        linarith
      have hrad_le : (A * (N : ℝ)⁻¹)⁻¹ * Real.sqrt (k + 1 : ℝ) ≤
          Real.sqrt (k + 1 : ℝ) * (N : ℝ) := by
        have h1 : (A * (N : ℝ)⁻¹)⁻¹ = A⁻¹ * (N : ℝ) := by rw [mul_inv, inv_inv]
        rw [h1]
        have hAinv : A⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hA
        have hnn : 0 ≤ (N : ℝ) * Real.sqrt (k + 1 : ℝ) := by positivity
        nlinarith
      calc ‖(x - y) + (y + (N : ℝ) • sepIV l -
              (c_Q + adjointCLE L (sepIV m) + s • modelUnitNormal η σ θ))‖
          ≤ ‖x - y‖ + ‖y + (N : ℝ) • sepIV l -
              (c_Q + adjointCLE L (sepIV m) + s • modelUnitNormal η σ θ)‖ := norm_add_le _ _
        _ ≤ Real.sqrt (k + 2 : ℝ) * (N : ℝ) + Real.sqrt (k + 1 : ℝ) * (N : ℝ) :=
            add_le_add hxy (hs.trans hrad_le)
        _ = R_tube * (N : ℝ) := by dsimp [R_tube]; ring
    have him_eq : ∀ u : Fin (k + 2) → ℤ,
        (fun w ↦ (c_Q + adjointCLE L (sepIV m)) + adjointCLE L w) ''
            hypersurfaceCube (sepIV u) 1 =
          (fun w ↦ c_Q + adjointCLE L w) '' hypersurfaceCube (sepIV (m + u)) 1 := fun u ↦ by
      ext z
      constructor
      · rintro ⟨w, hw, rfl⟩
        refine ⟨sepIV m + w, ?_, by dsimp only; rw [map_add]; abel⟩
        rw [mem_hypersurfaceCube_iff] at hw ⊢
        intro i
        have hi := hw i
        simp only [WithLp.ofLp_add, Pi.add_apply, sepIV_apply, Int.cast_add] at hi ⊢
        have heq : (m i : ℝ) + w i - ((m i : ℝ) + (u i : ℝ)) = w i - (u i : ℝ) := by ring
        rw [heq]; exact hi
      · rintro ⟨w, hw, rfl⟩
        refine ⟨w - sepIV m, ?_, by dsimp only; rw [map_sub]; abel⟩
        rw [mem_hypersurfaceCube_iff] at hw ⊢
        intro i
        have hi := hw i
        simp only [WithLp.ofLp_sub, Pi.sub_apply, sepIV_apply, Pi.add_apply, Int.cast_add]
          at hi ⊢
        have heq : w i - (m i : ℝ) - (u i : ℝ) = w i - ((m i : ℝ) + (u i : ℝ)) := by ring
        rw [heq]; exact hi
    have hloc_app := hloc L (-L (graphPoint (modelPhase η σ) θ)) f hsupp_box
      (c_Q + adjointCLE L (sepIV m)) (y + (N : ℝ) • sepIV l) hbox0
    refine hloc_app.trans (mul_le_mul_right (tsum_le_tsum fun u ↦ mul_le_mul_right ?_ _) _)
    rw [him_eq u]
    have hsingle := Finset.single_le_sum
      (f := fun m' ↦ (ENNReal.ofReal |LinearMap.det L.toLinearMap|⁻¹ *
        ∫⁻ z in (fun w ↦ c_Q + adjointCLE L w) '' hypersurfaceCube (sepIV (m' + u)) 1,
          ‖f z‖ₑ ^ q) *
        (infTube (c_Q + adjointCLE L (sepIV m') - (N : ℝ) • sepIV l)
          (modelUnitNormal η σ θ) (R_tube * (N : ℝ))).indicator 1 x)
      (fun _ _ ↦ zero_le) hm
    rw [Set.indicator_of_mem htube_in, Pi.one_apply, mul_one] at hsingle
    exact hsingle
  · rw [Set.indicator_of_notMem hmem]
    exact zero_le

/-- Pointwise shifted tube domination on `hypersurfaceCube c_B N` for the body integral of a
cap-supported Schwartz function over `Q_cut := hypersurfaceCube c_Q (4 * (k+2) * N^2)`. -/
lemma pointwise_body_tube_bound {k : ℕ} {M c_eta A : ℝ} {η : ℝ → ℝ}
    (hη : IsModelCurve η M c_eta) {σ : Fin k → ℝ} (hσ : IsSignTuple σ) (hA : 1 ≤ A)
    {N : ℕ} (hN : 0 < N) {c_Q c_B : EuclideanSpace ℝ (Fin (k + 2))}
    {M_fin : Finset (Fin (k + 2) → ℤ)}
    {θ : EuclideanSpace ℝ (Fin (k + 1))}
    (f : 𝓢(EuclideanSpace ℝ (Fin (k + 2)), ℂ))
    (hsupp : tsupport (𝓕 (f : EuclideanSpace ℝ (Fin (k + 2)) → ℂ)) ⊆
      hypersurfaceVerticalNbhd (modelPhase η σ) ((N : ℝ)⁻¹ ^ 2)
        (hypersurfaceCube θ (A * (N : ℝ)⁻¹))) :
    let C_t : ℝ := 2 + (M + 1) * (k + 1 : ℝ) * A ^ 2
    let L := capAffineCLE (modelGrad η σ θ)
      (mul_pos (lt_of_lt_of_le zero_lt_one hA) (inv_pos.mpr (Nat.cast_pos.mpr hN))).ne'
      (mul_pos (by have := hη.1; positivity : 0 < C_t)
        (pow_pos (inv_pos.mpr (Nat.cast_pos.mpr hN)) 2)).ne'
    let Q_cut : Set (EuclideanSpace ℝ (Fin (k + 2))) :=
      hypersurfaceCube c_Q (4 * (k + 2 : ℝ) * (N : ℝ) ^ 2)
    let E : ℝ := ballDecayExp k
    let E_loc : ℝ := E + ((k + 1 : ℝ) * (k + 3 : ℝ))
    let q : ℝ := midExp k
    let R_tube : ℝ := Real.sqrt (k + 1 : ℝ) + Real.sqrt (k + 2 : ℝ)
    (∀ y ∈ Q_cut, ∃ m ∈ M_fin,
      y ∈ (fun w ↦ c_Q + adjointCLE L w) '' hypersurfaceCube (sepIV m) 1) →
    ∀ {C_loc : ℝ}, 0 < C_loc →
      (∀ (L' : EuclideanSpace ℝ (Fin (k + 2)) ≃L[ℝ] EuclideanSpace ℝ (Fin (k + 2)))
        (b' : EuclideanSpace ℝ (Fin (k + 2))) (g : 𝓢(EuclideanSpace ℝ (Fin (k + 2)), ℂ)),
        tsupport (𝓕 (g : EuclideanSpace ℝ (Fin (k + 2)) → ℂ)) ⊆
          {ξ | L' ξ + b' ∈ hypersurfaceCube 0 1} →
        ∀ (x₀ x : EuclideanSpace ℝ (Fin (k + 2))),
          x ∈ (fun w ↦ x₀ + adjointCLE L' w) '' hypersurfaceCube 0 1 →
          ‖g x‖ₑ ^ q ≤ ENNReal.ofReal C_loc *
            ∑' u : Fin (k + 2) → ℤ, ENNReal.ofReal ((1 + ‖sepIV u‖) ^ (-E_loc)) *
              (ENNReal.ofReal |LinearMap.det L'.toLinearMap|⁻¹ *
                ∫⁻ z in (fun w ↦ x₀ + adjointCLE L' w) '' hypersurfaceCube (sepIV u) 1,
                  ‖g z‖ₑ ^ q)) →
      ∀ x ∈ hypersurfaceCube c_B (N : ℝ),
        ENNReal.ofReal ((N : ℝ) ^ (-((k + 2 : ℕ) : ℝ))) *
            ∫⁻ y in Q_cut, ‖f y‖ₑ ^ q * ENNReal.ofReal (sepPolyWt E c_B (N : ℝ) y) ≤
          ENNReal.ofReal ((1 + Real.sqrt (k + 2 : ℕ)) ^ E * C_loc) *
            ∑' l : Fin (k + 2) → ℤ, ∑' u : Fin (k + 2) → ℤ,
              ENNReal.ofReal ((1 + ‖sepIV l‖) ^ (-E)) *
                ENNReal.ofReal ((1 + ‖sepIV u‖) ^ (-E_loc)) *
                  ∑ m ∈ M_fin,
                    (ENNReal.ofReal |LinearMap.det L.toLinearMap|⁻¹ *
                      ∫⁻ z in (fun w ↦ c_Q + adjointCLE L w) ''
                        hypersurfaceCube (sepIV (m + u)) 1, ‖f z‖ₑ ^ q) *
                    (infTube (c_Q + adjointCLE L (sepIV m) - (N : ℝ) • sepIV l)
                      (modelUnitNormal η σ θ) (R_tube * (N : ℝ))).indicator 1 x := by
  intro C_t L Q_cut E E_loc q R_tube hcov C_loc hC_loc hloc x hx
  have hM : 0 ≤ M := hη.1
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hC_t_pos : 0 < C_t := by positivity
  have hr_pos : 0 < A * (N : ℝ)⁻¹ := by positivity
  have ht_pos : 0 < C_t * (N : ℝ)⁻¹ ^ 2 := by positivity
  have hE0 : 0 ≤ E := (ballDecayExp_pos k).le
  have ht_ge : 2 * ((N : ℝ)⁻¹ ^ 2 + ((M + 1) / 2) * (k + 1 : ℝ) * (A * (N : ℝ)⁻¹ / 2) ^ 2) ≤
      C_t * (N : ℝ)⁻¹ ^ 2 := by
    have hnn : 0 ≤ (M + 1) * (k + 1 : ℝ) * A ^ 2 * (N : ℝ)⁻¹ ^ 2 := by positivity
    dsimp [C_t]
    nlinarith
  have hsupp_box : tsupport (𝓕 (f : EuclideanSpace ℝ (Fin (k + 2)) → ℂ)) ⊆
      {ξ | L ξ + (-L (graphPoint (modelPhase η σ) θ)) ∈ hypersurfaceCube 0 1} :=
    hsupp.trans (capAffineCLE_maps_cap_into_unitCube hη hσ θ hr_pos ht_pos ht_ge)
  have hQ_meas : MeasurableSet Q_cut := (isClosed_hypersurfaceCube _ _).measurableSet
  have hshift := lintegral_mul_decay_le_tsum_cube hE0 hN_pos c_B
    (Q_cut.indicator fun y ↦ ‖f y‖ₑ ^ q)
  have hlhs_eq : ∫⁻ y in Q_cut, ‖f y‖ₑ ^ q * ENNReal.ofReal (sepPolyWt E c_B (N : ℝ) y) =
      ∫⁻ y, Q_cut.indicator (fun y ↦ ‖f y‖ₑ ^ q) y *
        ENNReal.ofReal (sepPolyWt E c_B (N : ℝ) y) := by
    rw [← lintegral_indicator hQ_meas]
    exact lintegral_congr fun y ↦ by by_cases hy : y ∈ Q_cut <;> simp [hy]
  let S_term : (Fin (k + 2) → ℤ) → (Fin (k + 2) → ℤ) → ℝ≥0∞ := fun l u ↦
    ∑ m ∈ M_fin,
      (ENNReal.ofReal |LinearMap.det L.toLinearMap|⁻¹ *
        ∫⁻ z in (fun w ↦ c_Q + adjointCLE L w) '' hypersurfaceCube (sepIV (m + u)) 1,
          ‖f z‖ₑ ^ q) *
      (infTube (c_Q + adjointCLE L (sepIV m) - (N : ℝ) • sepIV l)
        (modelUnitNormal η σ θ) (R_tube * (N : ℝ))).indicator 1 x
  have hpt : ∀ (l : Fin (k + 2) → ℤ) (y : EuclideanSpace ℝ (Fin (k + 2))),
      y ∈ hypersurfaceCube c_B (N : ℝ) →
      Q_cut.indicator (fun z ↦ ‖f z‖ₑ ^ q) (y + (N : ℝ) • sepIV l) ≤
        ENNReal.ofReal C_loc *
          ∑' u : Fin (k + 2) → ℤ, ENNReal.ofReal ((1 + ‖sepIV u‖) ^ (-E_loc)) * S_term l u :=
    fun l y hy ↦ pointwise_body_tube_bound_pt hA hN hC_t_pos hx hy f _ _ hsupp_box hcov hloc l
  have hvol_cancel : ENNReal.ofReal ((N : ℝ) ^ (-((k + 2 : ℕ) : ℝ))) *
      ENNReal.ofReal ((N : ℝ) ^ (k + 2)) = 1 := by
    rw [← ENNReal.ofReal_mul (by positivity), ← Real.rpow_natCast (N : ℝ) (k + 2),
      ← Real.rpow_add hN_pos, neg_add_cancel, Real.rpow_zero, ENNReal.ofReal_one]
  change ENNReal.ofReal ((N : ℝ) ^ (-((k + 2 : ℕ) : ℝ))) *
      ∫⁻ y in Q_cut, ‖f y‖ₑ ^ q * ENNReal.ofReal (sepPolyWt E c_B (N : ℝ) y) ≤
    ENNReal.ofReal ((1 + Real.sqrt (k + 2 : ℕ)) ^ E * C_loc) *
      ∑' l : Fin (k + 2) → ℤ, ∑' u : Fin (k + 2) → ℤ,
        ENNReal.ofReal ((1 + ‖sepIV l‖) ^ (-E)) *
          ENNReal.ofReal ((1 + ‖sepIV u‖) ^ (-E_loc)) * S_term l u
  calc ENNReal.ofReal ((N : ℝ) ^ (-((k + 2 : ℕ) : ℝ))) *
          ∫⁻ y in Q_cut, ‖f y‖ₑ ^ q * ENNReal.ofReal (sepPolyWt E c_B (N : ℝ) y)
      = ENNReal.ofReal ((N : ℝ) ^ (-((k + 2 : ℕ) : ℝ))) *
          ∫⁻ y, Q_cut.indicator (fun y ↦ ‖f y‖ₑ ^ q) y *
            ENNReal.ofReal (sepPolyWt E c_B (N : ℝ) y) := by rw [hlhs_eq]
    _ ≤ ENNReal.ofReal ((N : ℝ) ^ (-((k + 2 : ℕ) : ℝ))) *
          (ENNReal.ofReal ((1 + Real.sqrt (k + 2 : ℕ)) ^ E) *
            ∑' l : Fin (k + 2) → ℤ, ENNReal.ofReal ((1 + ‖sepIV l‖) ^ (-E)) *
              ∫⁻ y in hypersurfaceCube c_B (N : ℝ),
                Q_cut.indicator (fun z ↦ ‖f z‖ₑ ^ q) (y + (N : ℝ) • sepIV l)) :=
        mul_le_mul_right hshift _
    _ ≤ ENNReal.ofReal ((N : ℝ) ^ (-((k + 2 : ℕ) : ℝ))) *
          (ENNReal.ofReal ((1 + Real.sqrt (k + 2 : ℕ)) ^ E) *
            ∑' l : Fin (k + 2) → ℤ, ENNReal.ofReal ((1 + ‖sepIV l‖) ^ (-E)) *
              (ENNReal.ofReal ((N : ℝ) ^ (k + 2)) *
                (ENNReal.ofReal C_loc *
                  ∑' u : Fin (k + 2) → ℤ,
                    ENNReal.ofReal ((1 + ‖sepIV u‖) ^ (-E_loc)) * S_term l u))) := by
        refine mul_le_mul_right (mul_le_mul_right (tsum_le_tsum fun l ↦
          mul_le_mul_right ?_ _) _) _
        have hconst : ∫⁻ y in hypersurfaceCube c_B (N : ℝ),
            Q_cut.indicator (fun z ↦ ‖f z‖ₑ ^ q) (y + (N : ℝ) • sepIV l) ≤
            ∫⁻ _ in hypersurfaceCube c_B (N : ℝ),
              ENNReal.ofReal C_loc *
                ∑' u : Fin (k + 2) → ℤ,
                  ENNReal.ofReal ((1 + ‖sepIV u‖) ^ (-E_loc)) * S_term l u :=
          setLIntegral_mono' (isClosed_hypersurfaceCube c_B (N : ℝ)).measurableSet
            fun y hy ↦ hpt l y hy
        simpa [setLIntegral_const, volume_hypersurfaceCube c_B hN_pos.le, mul_comm] using hconst
    _ = ENNReal.ofReal ((1 + Real.sqrt (k + 2 : ℕ)) ^ E * C_loc) *
          ∑' l : Fin (k + 2) → ℤ, ∑' u : Fin (k + 2) → ℤ,
            ENNReal.ofReal ((1 + ‖sepIV l‖) ^ (-E)) *
              ENNReal.ofReal ((1 + ‖sepIV u‖) ^ (-E_loc)) * S_term l u := by
        have hpull : ∀ l : Fin (k + 2) → ℤ,
            ENNReal.ofReal ((1 + ‖sepIV l‖) ^ (-E)) *
              (ENNReal.ofReal ((N : ℝ) ^ (k + 2)) *
                (ENNReal.ofReal C_loc *
                  ∑' u : Fin (k + 2) → ℤ,
                    ENNReal.ofReal ((1 + ‖sepIV u‖) ^ (-E_loc)) * S_term l u)) =
              ENNReal.ofReal ((N : ℝ) ^ (k + 2)) * ENNReal.ofReal C_loc *
                ∑' u : Fin (k + 2) → ℤ,
                  ENNReal.ofReal ((1 + ‖sepIV l‖) ^ (-E)) *
                    ENNReal.ofReal ((1 + ‖sepIV u‖) ^ (-E_loc)) * S_term l u := fun l ↦ by
          set T_u : ℝ≥0∞ := ∑' u : Fin (k + 2) → ℤ,
            ENNReal.ofReal ((1 + ‖sepIV u‖) ^ (-E_loc)) * S_term l u
          calc ENNReal.ofReal ((1 + ‖sepIV l‖) ^ (-E)) *
                (ENNReal.ofReal ((N : ℝ) ^ (k + 2)) * (ENNReal.ofReal C_loc * T_u))
              = (ENNReal.ofReal ((N : ℝ) ^ (k + 2)) * ENNReal.ofReal C_loc) *
                  (ENNReal.ofReal ((1 + ‖sepIV l‖) ^ (-E)) * T_u) := by ring
            _ = ENNReal.ofReal ((N : ℝ) ^ (k + 2)) * ENNReal.ofReal C_loc *
                  ∑' u : Fin (k + 2) → ℤ,
                    ENNReal.ofReal ((1 + ‖sepIV l‖) ^ (-E)) *
                      ENNReal.ofReal ((1 + ‖sepIV u‖) ^ (-E_loc)) * S_term l u := by
                congr 1
                rw [← ENNReal.tsum_mul_left]
                exact tsum_congr fun u ↦ by ring
        simp_rw [hpull, ENNReal.tsum_mul_left]
        rw [ENNReal.ofReal_mul (by positivity)]
        set T_lu : ℝ≥0∞ := ∑' l : Fin (k + 2) → ℤ, ∑' u : Fin (k + 2) → ℤ,
          ENNReal.ofReal ((1 + ‖sepIV l‖) ^ (-E)) *
            ENNReal.ofReal ((1 + ‖sepIV u‖) ^ (-E_loc)) * S_term l u
        calc ENNReal.ofReal ((N : ℝ) ^ (-((k + 2 : ℕ) : ℝ))) *
              (ENNReal.ofReal ((1 + Real.sqrt (k + 2 : ℕ)) ^ E) *
                (ENNReal.ofReal ((N : ℝ) ^ (k + 2)) * ENNReal.ofReal C_loc * T_lu))
            = (ENNReal.ofReal ((N : ℝ) ^ (-((k + 2 : ℕ) : ℝ))) *
                ENNReal.ofReal ((N : ℝ) ^ (k + 2))) *
              (ENNReal.ofReal ((1 + Real.sqrt (k + 2 : ℕ)) ^ E) * ENNReal.ofReal C_loc * T_lu) := by
              ring
          _ = ENNReal.ofReal ((1 + Real.sqrt (k + 2 : ℕ)) ^ E) * ENNReal.ofReal C_loc * T_lu := by
              rw [hvol_cancel, one_mul]

end BallInflationQPow

end MeasureTheory
