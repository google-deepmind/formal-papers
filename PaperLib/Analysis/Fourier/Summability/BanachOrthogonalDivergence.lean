module

public import PaperLib.Analysis.Fourier.Summability.HalmosHilbertDilation
public import Mathlib.Data.EReal.Basic
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Banach's Almost-Everywhere Divergence Theorem for General Orthonormal Systems

This module proves Banach's classical theorem (1932) on the existence of an orthonormal system
$(\varphi_k)_{k \ge 1}$ in $L^2(0, 1)$ whose Fourier partial sums diverge almost everywhere for
any given non-zero function $f \in L^2(0, 1)$, building on the discrete Hilbert matrix bound and
Halmos orthogonal dilation in `PaperLib.Analysis.Fourier.Summability.HalmosHilbertDilation`:

1. **Men'shov–Hilbert dyadic blocks and multi-scale assembly**: constructs zero-mean orthonormal
   dyadic step-function systems on $(0, 1]$ and a unit-norm $L^2(0, 1)$ series whose partial sums
   exhibit logarithmic oscillation on sets of uniform positive measure across independent dyadic
   bit blocks, hence diverge almost everywhere on $(0, 1]$.
2. **Unitary Householder reflection**: transports the universal divergent $L^2(0, 1)$ orthonormal
   expansion to any non-zero $f \in L^2(0, 1)$ via a rank-one Householder reflection in $L^2(0, 1)$.

## Main declarations

* `MeasureTheory.exists_orthonormal_unbounded_l2_series`: countable orthonormal step-function
  system on $(0, 1]$ and unit vector in $L^2(0, 1)$ with almost-everywhere unbounded partial sums.
* `MeasureTheory.exists_orthonormal_limsup_fourierPartialSum_eq_top`,
  `MeasureTheory.exists_orthonormal_ereal_limsup_fourierPartialSum_eq_top`:
  Banach's theorem in unbounded-range and `EReal` `Filter.limsup` forms.

## References

* L-E. Persson, V. Tsagareishvili, G. Tutberidze, *Properties of sequence of linear functionals
  on $BV$ with applications*, arXiv:2308.04403 (2023) (source licensed under CC BY 4.0).
-/

public section
noncomputable section
open Filter MeasureTheory Set
open scoped BigOperators ENNReal Matrix RealInnerProductSpace
namespace MeasureTheory

/-! ### 1. Men'shov–Hilbert Dyadic Step Blocks -/

private lemma intervalIntegrable_finset_sum {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ} {a b : ℝ}
    (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    IntervalIntegrable (fun x ↦ ∑ i ∈ s, f i x) volume a b := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    simpa [Finset.sum_insert hi] using (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma intervalIntegral_sum {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ} {a b : ℝ}
    (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    ∫ x in a..b, ∑ i ∈ s, f i x = ∑ i ∈ s, ∫ x in a..b, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    simpa [Finset.sum_insert hi] using (intervalIntegral.integral_add
      (hf i (Finset.mem_insert_self i s))
      (intervalIntegrable_finset_sum s fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))).trans
      (congr_arg _ (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)))

private def dyadicIco (D p : ℕ) : Set ℝ :=
  Set.Ico ((p : ℝ) / (2 : ℝ) ^ D) (((p + 1 : ℕ) : ℝ) / (2 : ℝ) ^ D)

private lemma measurableSet_dyadicIco (D p : ℕ) : MeasurableSet (dyadicIco D p) := measurableSet_Ico

private lemma dyadicIco_subset_Ico {D p : ℕ} (hp : p < 2 ^ D) :
    dyadicIco D p ⊆ Set.Ico (0 : ℝ) 1 := fun _ hx ↦
  ⟨le_trans (by positivity) hx.1,
    lt_of_lt_of_le hx.2 ((div_le_one (by positivity)).mpr (by exact_mod_cast hp))⟩

private lemma dyadicIco_disjoint {D p₁ p₂ : ℕ} (hne : p₁ ≠ p₂) :
    Disjoint (dyadicIco D p₁) (dyadicIco D p₂) := by
  rw [Set.disjoint_left]; intro x hx1 hx2
  rcases lt_trichotomy p₁ p₂ with h | rfl | h
  · have : ((p₁ + 1 : ℕ) : ℝ) / (2 : ℝ) ^ D ≤ (p₂ : ℝ) / (2 : ℝ) ^ D := by gcongr; omega
    linarith [hx1.2, hx2.1]
  · exact absurd rfl hne
  · have : ((p₂ + 1 : ℕ) : ℝ) / (2 : ℝ) ^ D ≤ (p₁ : ℝ) / (2 : ℝ) ^ D := by gcongr; omega
    linarith [hx2.2, hx1.1]

private lemma volume_dyadicIco (D p : ℕ) :
    volume (dyadicIco D p) = ENNReal.ofReal ((1 : ℝ) / (2 : ℝ) ^ D) := by
  rw [dyadicIco, Real.volume_Ico]; congr 1; push_cast; ring

private lemma mem_dyadicIco_floor {D : ℕ} {x : ℝ} (hx : x ∈ Set.Ico (0 : ℝ) 1) :
    Nat.floor (x * (2 : ℝ) ^ D) < 2 ^ D ∧ x ∈ dyadicIco D (Nat.floor (x * (2 : ℝ) ^ D)) := by
  refine ⟨(Nat.floor_lt (mul_nonneg hx.1 (by positivity))).mpr ?_,
    (div_le_iff₀ (by positivity)).mpr (Nat.floor_le (mul_nonneg hx.1 (by positivity))),
    (lt_div_iff₀ (by positivity)).mpr (by push_cast; exact Nat.lt_floor_add_one _)⟩
  calc x * (2 : ℝ) ^ D < 1 * (2 : ℝ) ^ D := by gcongr; exact hx.2
    _ = ((2 ^ D : ℕ) : ℝ) := by push_cast; ring

private lemma notMem_Ico_sub_of_notMem_dyadicIco {Q p : ℕ} {x : ℝ} (hx : x ∉ dyadicIco Q p) :
    (2 : ℝ) ^ Q * x - (p : ℝ) ∉ Set.Ico (0 : ℝ) 1 := fun hm ↦ hx
  ⟨(div_le_iff₀ (by positivity)).mpr (by linarith [hm.1]),
    (lt_div_iff₀ (by positivity)).mpr (by push_cast; linarith [hm.2])⟩

private lemma dyadicIco_subset_div_two_pow (A B r : ℕ) :
    dyadicIco (A + B) r ⊆ dyadicIco A (r / 2 ^ B) := by
  intro w hw; refine ⟨?_, ?_⟩
  · calc ((r / 2 ^ B : ℕ) : ℝ) / (2 : ℝ) ^ A
        = (((r / 2 ^ B) * 2 ^ B : ℕ) : ℝ) / (2 : ℝ) ^ (A + B) := by
            rw [pow_add]; push_cast; field_simp
      _ ≤ (r : ℝ) / (2 : ℝ) ^ (A + B) := by gcongr; exact Nat.div_mul_le_self _ _
      _ ≤ w := hw.1
  · calc w < ((r + 1 : ℕ) : ℝ) / (2 : ℝ) ^ (A + B) := hw.2
      _ ≤ (((r / 2 ^ B + 1) * 2 ^ B : ℕ) : ℝ) / (2 : ℝ) ^ (A + B) := by
          gcongr; have := Nat.lt_mul_div_succ r (Nat.two_pow_pos B); rw [mul_comm]; omega
      _ = ((r / 2 ^ B + 1 : ℕ) : ℝ) / (2 : ℝ) ^ A := by rw [pow_add]; push_cast; field_simp

private lemma dyadicIco_rescale_iff {A B p r : ℕ} {x : ℝ} :
    (2 : ℝ) ^ A * x - (p : ℝ) ∈ dyadicIco B r ↔ x ∈ dyadicIco (A + B) (p * 2 ^ B + r) := by
  have h1 : ((p * 2 ^ B + r : ℕ) : ℝ) / (2 : ℝ) ^ (A + B) =
      ((r : ℝ) / (2 : ℝ) ^ B + (p : ℝ)) / (2 : ℝ) ^ A := by
    rw [pow_add]; push_cast; field_simp; ring
  have h2 : ((p * 2 ^ B + r + 1 : ℕ) : ℝ) / (2 : ℝ) ^ (A + B) =
      (((r + 1 : ℕ) : ℝ) / (2 : ℝ) ^ B + (p : ℝ)) / (2 : ℝ) ^ A := by
    rw [pow_add]; push_cast; field_simp; ring
  simp only [dyadicIco, Set.mem_Ico, le_sub_iff_add_le, sub_lt_iff_lt_add,
    ← div_le_iff₀' (by positivity : (0 : ℝ) < (2 : ℝ) ^ A),
    ← lt_div_iff₀' (by positivity : (0 : ℝ) < (2 : ℝ) ^ A), h1, h2]

private lemma dyadicIco_eq_union_halves (D p : ℕ) :
    dyadicIco D p = dyadicIco (D + 1) (2 * p) ∪ dyadicIco (D + 1) (2 * p + 1) := by
  have ha : ((2 * p : ℕ) : ℝ) / (2 : ℝ) ^ (D + 1) = (p : ℝ) / (2 : ℝ) ^ D := by
    push_cast; rw [pow_succ]; field_simp
  have hb : ((2 * p + 1 + 1 : ℕ) : ℝ) / (2 : ℝ) ^ (D + 1) = ((p + 1 : ℕ) : ℝ) / (2 : ℝ) ^ D := by
    push_cast; rw [pow_succ]; field_simp; ring
  simp only [dyadicIco]; rw [← ha, ← hb]
  exact (Set.Ico_union_Ico_eq_Ico (by gcongr; omega) (by gcongr; omega)).symm

private lemma integral_indicator_dyadicIco {D p : ℕ} (hp : p < 2 ^ D) (c : ℝ) :
    ∫ x in (0 : ℝ)..1, Set.indicator (dyadicIco D p) (fun _ ↦ c) x = c / (2 : ℝ) ^ D := by
  rw [intervalIntegral.integral_of_le zero_le_one, Measure.restrict_congr_set Ico_ae_eq_Ioc.symm,
    integral_indicator (measurableSet_dyadicIco D p), integral_const, smul_eq_mul, Measure.real,
    Measure.restrict_apply_univ, Measure.restrict_apply (measurableSet_dyadicIco D p),
    Set.inter_eq_left.mpr (dyadicIco_subset_Ico hp), volume_dyadicIco,
    ENNReal.toReal_ofReal (by positivity)]
  ring

private lemma intervalIntegrable_unit_of_measurable_bdd {f : ℝ → ℝ} (hm : Measurable f)
    {C : ℝ} (hC : ∀ x, |f x| ≤ C) : IntervalIntegrable f volume 0 1 := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
  exact (integrableOn_const (C := C) (hs := measure_Ioc_lt_top.ne)).mono' hm.aestronglyMeasurable
    (ae_of_all _ fun y ↦ by rw [Real.norm_eq_abs]; exact hC y)

private lemma intervalIntegrable_indicator_dyadicIco (D p : ℕ) (c : ℝ) :
    IntervalIntegrable (fun x ↦ Set.indicator (dyadicIco D p) (fun _ ↦ c) x) volume 0 1 :=
  intervalIntegrable_unit_of_measurable_bdd (C := |c|)
    (measurable_const.indicator (measurableSet_dyadicIco D p))
    (fun x ↦ by by_cases hx : x ∈ dyadicIco D p <;> simp [hx])

private def rademacherSign (D : ℕ) (x : ℝ) : ℝ :=
  ∑ q ∈ Finset.range (2 ^ D),
    (Set.indicator (dyadicIco (D + 1) (2 * q)) 1 x -
      Set.indicator (dyadicIco (D + 1) (2 * q + 1)) 1 x)

private lemma rademacherSign_of_left {D p : ℕ} (hp : p < 2 ^ D) {x : ℝ}
    (hx : x ∈ dyadicIco (D + 1) (2 * p)) : rademacherSign D x = 1 :=
  (Finset.sum_eq_single p
    (fun q _ hq ↦ by
      simp [Set.disjoint_left.mp (dyadicIco_disjoint (show 2 * p ≠ 2 * q by omega)) hx,
        Set.disjoint_left.mp (dyadicIco_disjoint (show 2 * p ≠ 2 * q + 1 by omega)) hx])
    (fun h ↦ absurd (Finset.mem_range.mpr hp) h)).trans
    (by simp [hx, Set.disjoint_left.mp (dyadicIco_disjoint (show 2 * p ≠ 2 * p + 1 by omega)) hx])

private lemma rademacherSign_of_right {D p : ℕ} (hp : p < 2 ^ D) {x : ℝ}
    (hx : x ∈ dyadicIco (D + 1) (2 * p + 1)) : rademacherSign D x = -1 :=
  (Finset.sum_eq_single p
    (fun q _ hq ↦ by
      simp [Set.disjoint_left.mp (dyadicIco_disjoint (show 2 * p + 1 ≠ 2 * q by omega)) hx,
        Set.disjoint_left.mp (dyadicIco_disjoint (show 2 * p + 1 ≠ 2 * q + 1 by omega)) hx])
    (fun h ↦ absurd (Finset.mem_range.mpr hp) h)).trans
    (by simp [hx, Set.disjoint_right.mp (dyadicIco_disjoint (show 2 * p ≠ 2 * p + 1 by omega)) hx])

private lemma rademacherSign_sq_of_mem {D p : ℕ} (hp : p < 2 ^ D) {x : ℝ}
    (hx : x ∈ dyadicIco D p) : rademacherSign D x ^ 2 = 1 := by
  rw [dyadicIco_eq_union_halves] at hx; rcases hx with hl | hr
  · rw [rademacherSign_of_left hp hl]; norm_num
  · rw [rademacherSign_of_right hp hr]; norm_num

private lemma integral_rademacherSign_mul_indicator {D p : ℕ} (hp : p < 2 ^ D) :
    ∫ x in (0 : ℝ)..1, rademacherSign D x * Set.indicator (dyadicIco D p) 1 x = 0 := by
  have hfun : (fun x ↦ rademacherSign D x * Set.indicator (dyadicIco D p) 1 x) =
      (fun x ↦ Set.indicator (dyadicIco (D + 1) (2 * p)) (fun _ ↦ (1 : ℝ)) x -
        Set.indicator (dyadicIco (D + 1) (2 * p + 1)) (fun _ ↦ (1 : ℝ)) x) := by
    ext x; by_cases hx : x ∈ dyadicIco D p
    · have hmem := hx; rw [dyadicIco_eq_union_halves] at hx; rcases hx with hl | hr
      · simp [rademacherSign_of_left hp hl, hl, hmem,
          Set.disjoint_left.mp (dyadicIco_disjoint (show 2 * p ≠ 2 * p + 1 by omega)) hl]
      · simp [rademacherSign_of_right hp hr, hr, hmem,
          Set.disjoint_right.mp (dyadicIco_disjoint (show 2 * p ≠ 2 * p + 1 by omega)) hr]
    · simp [hx, show x ∉ dyadicIco (D + 1) (2 * p) from
        fun h ↦ hx ((dyadicIco_eq_union_halves D p) ▸ .inl h),
        show x ∉ dyadicIco (D + 1) (2 * p + 1) from
        fun h ↦ hx ((dyadicIco_eq_union_halves D p) ▸ .inr h)]
  rw [hfun, intervalIntegral.integral_sub (intervalIntegrable_indicator_dyadicIco _ _ 1)
    (intervalIntegrable_indicator_dyadicIco _ _ 1),
    integral_indicator_dyadicIco (by rw [pow_succ]; omega),
    integral_indicator_dyadicIco (by rw [pow_succ]; omega), sub_self]

private lemma harmonic_sum_two_pow_ge (L : ℕ) :
    (L : ℝ) / 2 ≤ ∑ m ∈ (Finset.Icc 1 (2 ^ L) : Finset ℕ), (1 / (m : ℝ)) := by
  induction L with
  | zero => simp
  | succ L ih =>
    have hsplit : (Finset.Icc 1 (2 ^ (L + 1)) : Finset ℕ) =
        Finset.Icc 1 (2 ^ L) ∪ Finset.Icc (2 ^ L + 1) (2 ^ (L + 1)) := by
      ext m; simp only [Finset.mem_Icc, Finset.mem_union]
      have : 2 ^ L ≤ 2 ^ (L + 1) := Nat.pow_le_pow_right (by norm_num) (Nat.le_succ L); omega
    rw [hsplit, Finset.sum_union (Finset.disjoint_left.mpr fun m hm1 hm2 ↦ by
      simp only [Finset.mem_Icc] at hm1 hm2; omega)]
    have htail : (1 / 2 : ℝ) ≤
        ∑ m ∈ (Finset.Icc (2 ^ L + 1) (2 ^ (L + 1)) : Finset ℕ), (1 / (m : ℝ)) := by
      calc (1 / 2 : ℝ) = ((2 ^ L : ℕ) : ℝ) * (1 / ((2 ^ (L + 1) : ℕ) : ℝ)) := by
            push_cast; rw [pow_succ]; field_simp
        _ = ∑ _m ∈ (Finset.Icc (2 ^ L + 1) (2 ^ (L + 1)) : Finset ℕ),
              (1 / ((2 ^ (L + 1) : ℕ) : ℝ)) := by
            rw [Finset.sum_const, Nat.card_Icc,
              show 2 ^ (L + 1) + 1 - (2 ^ L + 1) = 2 ^ L by rw [pow_succ]; omega, nsmul_eq_mul]
        _ ≤ ∑ m ∈ (Finset.Icc (2 ^ L + 1) (2 ^ (L + 1)) : Finset ℕ), (1 / (m : ℝ)) :=
            Finset.sum_le_sum fun m hm ↦ one_div_le_one_div_of_le
              (Nat.cast_pos.mpr (Nat.lt_of_lt_of_le (Nat.zero_lt_succ _) (Finset.mem_Icc.mp hm).1))
              (Nat.cast_le.mpr (Finset.mem_Icc.mp hm).2)
    push_cast; linarith

private structure DyadicOscBlock (e : ℕ) where
  g : Fin (2 ^ (2 ^ (2 * e) + 5)) → ℝ → ℝ
  β : Fin (2 ^ (2 ^ (2 * e) + 5)) → ℝ
  S : Finset (Fin (2 ^ (2 ^ (2 * e) + 6)))
  supp : ∀ k x, x ∉ Set.Ico (0 : ℝ) 1 → g k x = 0
  meas : ∀ k, Measurable (g k)
  bdd : ∀ k, ∃ C : ℝ, ∀ x, |g k x| ≤ C
  constOn : ∀ k, ∀ q : Fin (2 ^ (2 ^ (2 * e) + 6)), ∀ x y : ℝ,
    x ∈ dyadicIco (2 ^ (2 * e) + 6) q.val → y ∈ dyadicIco (2 ^ (2 * e) + 6) q.val →
    g k x = g k y
  zeroMean : ∀ k, ∫ x in (0 : ℝ)..1, g k x = 0
  ortho : ∀ j k, ∫ x in (0 : ℝ)..1, g j x * g k x = if j = k then 1 else 0
  normSq : ∑ k, β k ^ 2 = 1
  cardBound : 2 ^ (2 ^ (2 * e) + 6) ≤ 32 * S.card
  osc : ∀ q ∈ S, ∀ x ∈ dyadicIco (2 ^ (2 * e) + 6) q.val,
    ∃ m ≤ 2 ^ (2 ^ (2 * e) + 5),
      (1 / 16 : ℝ) * (2 : ℝ) ^ (2 * e) ≤
        |∑ k ∈ Finset.univ.filter (fun k : Fin (2 ^ (2 ^ (2 * e) + 5)) ↦ k.val < m), β k * g k x|

private noncomputable def buildDyadicOscBlock (e : ℕ) : DyadicOscBlock e := by
  let L := 2 ^ (2 * e); let M := 2 ^ L; let N := 8 * M; let D := L + 5
  have hM_pos : 1 ≤ M := Nat.one_le_two_pow
  have h2D : 2 ^ D = 4 * N := by dsimp [D, N, M]; rw [pow_add]; norm_num; ring
  let Kmat : Matrix (Fin (2 * N)) (Fin (2 * N)) ℝ := (1 / 8 : ℝ) • hilbertSkewMatrix (2 * N)
  have hK_skew : Kmatᵀ = -Kmat := by simp [Kmat, Matrix.transpose_smul, hilbertSkewMatrix_transpose]
  have hK_bound :
      ∀ v : Fin (2 * N) → ℝ, ∑ j, ((Kmat *ᵥ v) j) ^ 2 ≤ (1 / 4 : ℝ) * ∑ j, v j ^ 2 := fun v ↦ by
    have h1 : ∀ j, (Kmat *ᵥ v) j = (1 / 8 : ℝ) * (hilbertSkewMatrix (2 * N) *ᵥ v) j :=
      fun j ↦ by simp [Kmat, Matrix.mulVec, dotProduct, Finset.mul_sum, mul_assoc]
    simp_rw [h1, mul_pow, ← Finset.mul_sum]
    have hpi : Real.pi ^ 2 ≤ 16 := by nlinarith [Real.pi_lt_four, Real.pi_pos]
    calc ((1 / 8 : ℝ) ^ 2) * ∑ j, ((hilbertSkewMatrix (2 * N) *ᵥ v) j) ^ 2
        ≤ ((1 / 8 : ℝ) ^ 2) * (Real.pi ^ 2 * ∑ j, v j ^ 2) :=
          mul_le_mul_of_nonneg_left (sum_hilbertSkewMatrix_mulVec_sq_le _ v) (by positivity)
      _ ≤ ((1 / 8 : ℝ) ^ 2) * (16 * ∑ j, v j ^ 2) := by gcongr
      _ = (1 / 4 : ℝ) * ∑ j, v j ^ 2 := by ring
  let hexU := exists_halmosOrthogonal_of_skew_contraction Kmat hK_skew hK_bound
  let U := Classical.choose hexU
  have hU2 : U * Uᵀ = 1 := (Classical.choose_spec hexU).2.1
  have hUK : ∀ j l : Fin (2 * N), U ⟨j.val, by omega⟩ ⟨l.val, by omega⟩ = Kmat j l :=
    (Classical.choose_spec hexU).2.2
  let e4N : Fin (4 * N) ≃ Fin (2 * (2 * N)) := finCongr (by ring)
  let U' : Matrix (Fin (4 * N)) (Fin (4 * N)) ℝ := U.submatrix e4N e4N
  have hU'_orth : U' * U'ᵀ = 1 := by
    simp [U', Matrix.transpose_submatrix, Matrix.submatrix_mul_equiv, hU2,
      Matrix.submatrix_one_equiv]
  have hU'_top : ∀ j l : Fin (2 * N), U' ⟨j.val, by omega⟩ ⟨l.val, by omega⟩ = Kmat j l :=
    fun j l ↦ by simpa [U', e4N] using hUK j l
  have h2D1 : 2 ^ (2 ^ (2 * e) + 6) = 8 * N := by
    change 2 ^ (D + 1) = 8 * N; rw [pow_succ, h2D]; ring
  have hK_eq : 2 ^ (2 ^ (2 * e) + 5) = 32 * M := by
    change 2 ^ D = 32 * M; rw [h2D]; dsimp [N]; ring
  have hR_eq : 2 ^ (2 ^ (2 * e) + 6) = 64 * M := by rw [h2D1]; dsimp [N]; ring
  let eD : Fin (2 ^ (2 ^ (2 * e) + 5)) ≃ Fin (4 * N) := finCongr h2D
  let g : Fin (2 ^ (2 ^ (2 * e) + 5)) → ℝ → ℝ := fun k x ↦
    rademacherSign D x * ∑ l : Fin (2 ^ (2 ^ (2 * e) + 5)),
      U' (eD k) (eD l) * (Real.sqrt ((2 : ℝ) ^ D) * Set.indicator (dyadicIco D l.val) 1 x)
  let β : Fin (2 ^ (2 ^ (2 * e) + 5)) → ℝ :=
    fun k ↦ if k.val < 2 * N ∧ Odd k.val then 1 / Real.sqrt (N : ℝ) else 0
  let S : Finset (Fin (2 ^ (2 ^ (2 * e) + 6))) :=
    (Finset.Ico (2 * M) (3 * M)).attach.biUnion fun r₀ ↦
      have hr₀ := (Finset.mem_Ico.mp r₀.property).2
      {⟨4 * r₀.val, by omega⟩, ⟨4 * r₀.val + 1, by omega⟩}
  have hr_le : ∀ x, |rademacherSign D x| ≤ (2 : ℝ) ^ D := fun x ↦ by
    dsimp [rademacherSign]; refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ q ∈ Finset.range (2 ^ D),
          |Set.indicator (dyadicIco (D + 1) (2 * q)) (1 : ℝ → ℝ) x -
            Set.indicator (dyadicIco (D + 1) (2 * q + 1)) (1 : ℝ → ℝ) x|
        ≤ ∑ _q ∈ Finset.range (2 ^ D), (1 : ℝ) := Finset.sum_le_sum fun q _ ↦ by
          by_cases h1 : x ∈ dyadicIco (D + 1) (2 * q)
          · simp [h1,
              Set.disjoint_left.mp (dyadicIco_disjoint (show 2 * q ≠ 2 * q + 1 by omega)) h1]
          · by_cases h2 : x ∈ dyadicIco (D + 1) (2 * q + 1) <;> simp [h1, h2]
      _ = (2 : ℝ) ^ D := by simp
  have hm_rad : Measurable (rademacherSign D) := Finset.measurable_sum _ fun _ _ ↦
    (measurable_const.indicator (measurableSet_dyadicIco _ _)).sub
      (measurable_const.indicator (measurableSet_dyadicIco _ _))
  have hint_atom : ∀ l : Fin (2 ^ (2 ^ (2 * e) + 5)), IntervalIntegrable
      (fun x ↦ rademacherSign D x * Set.indicator (dyadicIco D l.val) 1 x) volume 0 1 :=
    fun l ↦ intervalIntegrable_unit_of_measurable_bdd
      (hm_rad.mul (measurable_const.indicator (measurableSet_dyadicIco _ _))) fun x ↦ by
        rw [abs_mul]; by_cases hx : x ∈ dyadicIco D l.val
        · simpa [hx] using hr_le x
        · simp [hx]
  refine ⟨g, β, S, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro k x hx; dsimp [g]; rw [Finset.sum_eq_zero, mul_zero]; intro l _
    rw [Set.indicator_of_notMem (fun h ↦ hx (dyadicIco_subset_Ico l.isLt h))]; ring
  · intro k; exact hm_rad.mul (Finset.measurable_sum _ fun _ _ ↦
      measurable_const.mul (measurable_const.mul
        (measurable_const.indicator (measurableSet_dyadicIco _ _))))
  · intro k
    refine ⟨(2 : ℝ) ^ D * ∑ l : Fin (2 ^ (2 ^ (2 * e) + 5)),
        |U' (eD k) (eD l)| * Real.sqrt ((2 : ℝ) ^ D), fun x ↦ ?_⟩
    dsimp [g]; rw [abs_mul]
    refine mul_le_mul (hr_le x) ((Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum fun l _ ↦ ?_)) (abs_nonneg _) (by positivity)
    rw [abs_mul, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
    by_cases hx : x ∈ dyadicIco D l.val <;> simp [hx]
  · intro k q x y hx hy
    have hq2 : q.val < 2 ^ (D + 1) := q.isLt
    have hq : q.val / 2 < 2 ^ D := by have := Nat.pow_succ 2 D; omega
    have hrad : rademacherSign D x = rademacherSign D y := by
      rcases Nat.even_or_odd q.val with ⟨r, hr⟩ | ⟨r, hr⟩
      · have hr_lt : r < 2 ^ D := by omega
        rw [show q.val = 2 * r by omega] at hx hy
        rw [rademacherSign_of_left hr_lt hx, rademacherSign_of_left hr_lt hy]
      · have hr_lt : r < 2 ^ D := by omega
        rw [hr] at hx hy
        rw [rademacherSign_of_right hr_lt hx, rademacherSign_of_right hr_lt hy]
    have hsub : dyadicIco (D + 1) q.val ⊆ dyadicIco D (q.val / 2) := by
      simpa using dyadicIco_subset_div_two_pow D 1 q.val
    have hind : ∀ l : Fin (2 ^ (2 ^ (2 * e) + 5)), Set.indicator (dyadicIco D l.val) (1 : ℝ → ℝ) x =
        Set.indicator (dyadicIco D l.val) (1 : ℝ → ℝ) y := fun l ↦ by
      by_cases hql : l.val = q.val / 2
      · simp [hsub hx, hsub hy, hql]
      · simp [Set.disjoint_left.mp (dyadicIco_disjoint (Ne.symm hql)) (hsub hx),
          Set.disjoint_left.mp (dyadicIco_disjoint (Ne.symm hql)) (hsub hy)]
    simp [g, hrad, hind]
  · intro k
    have hfun : g k = fun x ↦ ∑ l : Fin (2 ^ (2 ^ (2 * e) + 5)),
        (U' (eD k) (eD l) * Real.sqrt ((2 : ℝ) ^ D)) *
          (rademacherSign D x * Set.indicator (dyadicIco D l.val) 1 x) := by
      ext x; dsimp [g]; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hfun, intervalIntegral_sum Finset.univ
      (f := fun l x ↦ (U' (eD k) (eD l) * Real.sqrt ((2 : ℝ) ^ D)) *
        (rademacherSign D x * Set.indicator (dyadicIco D l.val) 1 x))
      fun l _ ↦ (hint_atom l).const_mul _]
    have h0 : ∀ l : Fin (2 ^ (2 ^ (2 * e) + 5)),
        ∫ x in (0 : ℝ)..1, rademacherSign D x * Set.indicator (dyadicIco D l.val) 1 x = 0 :=
      fun l ↦ integral_rademacherSign_mul_indicator (D := D) l.isLt
    simp [intervalIntegral.integral_const_mul, h0]
  · intro j k
    have hfun : (fun x ↦ g j x * g k x) = fun x ↦ ∑ l : Fin (2 ^ (2 ^ (2 * e) + 5)),
        (U' (eD j) (eD l) * U' (eD k) (eD l) * (2 : ℝ) ^ D) *
          Set.indicator (dyadicIco D l.val) (fun _ ↦ (1 : ℝ)) x := by
      ext x; dsimp [g]
      by_cases hx0 : x ∈ Set.Ico (0 : ℝ) 1
      · obtain ⟨ql, hxl⟩ := mem_dyadicIco_floor (D := D) hx0
        have hsum : ∀ i : Fin (2 ^ (2 ^ (2 * e) + 5)),
            ∑ l : Fin (2 ^ (2 ^ (2 * e) + 5)), U' (eD i) (eD l) *
              (Real.sqrt ((2 : ℝ) ^ D) * Set.indicator (dyadicIco D l.val) 1 x) =
              U' (eD i) (eD ⟨_, ql⟩) * Real.sqrt ((2 : ℝ) ^ D) := fun i ↦ by
          rw [Finset.sum_eq_single ⟨_, ql⟩]
          · simp [hxl]
          · intro l _ hl
            simp [Set.disjoint_left.mp (dyadicIco_disjoint (Fin.val_ne_of_ne hl.symm)) hxl]
          · intro h; exact absurd (Finset.mem_univ _) h
        rw [hsum j, hsum k, Finset.sum_eq_single ⟨_, ql⟩]
        · simp only [hxl, Set.indicator_of_mem]
          calc rademacherSign D x * (U' (eD j) (eD ⟨_, ql⟩) * Real.sqrt ((2 : ℝ) ^ D)) *
                (rademacherSign D x * (U' (eD k) (eD ⟨_, ql⟩) * Real.sqrt ((2 : ℝ) ^ D)))
              = rademacherSign D x ^ 2 * (U' (eD j) (eD ⟨_, ql⟩) * U' (eD k) (eD ⟨_, ql⟩)) *
                  (Real.sqrt ((2 : ℝ) ^ D) * Real.sqrt ((2 : ℝ) ^ D)) := by ring
            _ = _ := by
                rw [rademacherSign_sq_of_mem ql hxl, Real.mul_self_sqrt (by positivity)]; ring
        · intro l _ hl
          simp [Set.disjoint_left.mp (dyadicIco_disjoint (Fin.val_ne_of_ne hl.symm)) hxl]
        · intro h; exact absurd (Finset.mem_univ _) h
      · have hind0 : ∀ l : Fin (2 ^ (2 ^ (2 * e) + 5)),
            Set.indicator (dyadicIco D l.val) (fun _ ↦ (1 : ℝ)) x = 0 :=
          fun l ↦ Set.indicator_of_notMem (fun h ↦ hx0 (dyadicIco_subset_Ico l.isLt h)) _
        have hind1 : ∀ l : Fin (2 ^ (2 ^ (2 * e) + 5)),
            Set.indicator (dyadicIco D l.val) (1 : ℝ → ℝ) x = 0 := hind0
        simp [hind0, hind1]
    have hint_l : ∀ l : Fin (2 ^ (2 ^ (2 * e) + 5)),
        ∫ x in (0 : ℝ)..1, (U' (eD j) (eD l) * U' (eD k) (eD l) * (2 : ℝ) ^ D) *
          Set.indicator (dyadicIco D l.val) (fun _ ↦ (1 : ℝ)) x =
        U' (eD j) (eD l) * U' (eD k) (eD l) := fun l ↦ by
      rw [intervalIntegral.integral_const_mul, integral_indicator_dyadicIco l.isLt 1]
      dsimp only [D, L]; field_simp
    rw [hfun, intervalIntegral_sum Finset.univ
      (f := fun l x ↦ (U' (eD j) (eD l) * U' (eD k) (eD l) * (2 : ℝ) ^ D) *
        Set.indicator (dyadicIco D l.val) (fun _ ↦ (1 : ℝ)) x)
      fun l _ ↦ (intervalIntegrable_indicator_dyadicIco _ _ 1).const_mul _]
    simp_rw [hint_l]
    have horth : ∑ l : Fin (2 ^ (2 ^ (2 * e) + 5)),
        U' (eD j) (eD l) * U' (eD k) (eD l) = (U' * U'ᵀ) (eD j) (eD k) := by
      symm; rw [Matrix.mul_apply]; simp only [Matrix.transpose_apply]
      exact (Equiv.sum_comp eD (fun a ↦ U' (eD j) a * U' (eD k) a)).symm
    rw [horth, hU'_orth, Matrix.one_apply]
    by_cases hjk : j = k
    · subst hjk; simp
    · simp [hjk, eD.injective.ne hjk]
  · let oddEmb : Fin N ↪ Fin (2 ^ (2 ^ (2 * e) + 5)) :=
      ⟨fun r ↦ ⟨2 * r.val + 1, by omega⟩,
        fun _ _ h ↦ Fin.ext (by have := congr_arg Fin.val h; dsimp at this; omega)⟩
    have hodd_emb : ∀ r : Fin N, (oddEmb r).val = 2 * r.val + 1 := fun _ ↦ rfl
    have hsub : ∑ k : Fin (2 ^ (2 ^ (2 * e) + 5)), β k ^ 2 =
        ∑ k ∈ Finset.univ.map oddEmb, β k ^ 2 :=
      (Finset.sum_subset (Finset.subset_univ _) fun k _ hk ↦ by
        rw [Finset.mem_map] at hk
        have hnot : ¬(k.val < 2 * N ∧ Odd k.val) := by
          rintro ⟨hlt, ⟨r, hr⟩⟩
          exact hk ⟨⟨r, by omega⟩, Finset.mem_univ _, Fin.ext (by simp [hodd_emb]; omega)⟩
        simp [β, hnot]).symm
    rw [hsub, Finset.sum_map]
    have hterm : ∀ r : Fin N, β (oddEmb r) ^ 2 = (1 : ℝ) / (N : ℝ) := fun r ↦ by
      have hcond : (oddEmb r).val < 2 * N ∧ Odd (oddEmb r).val :=
        ⟨by rw [hodd_emb]; omega, ⟨r.val, rfl⟩⟩
      simp [β, hcond, one_div, inv_pow, Real.sq_sqrt (Nat.cast_nonneg N)]
    simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hNpos : (N : ℝ) ≠ 0 := by positivity
    field_simp [hNpos]
  · let pairEmb : Fin M × Bool ↪ Fin (2 ^ (2 ^ (2 * e) + 6)) :=
      ⟨fun ⟨r, b⟩ ↦ ⟨4 * (2 * M + r.val) + cond b 1 0, by
          have hb : (cond b 1 0 : ℕ) ≤ 1 := by cases b <;> simp
          omega⟩,
        fun ⟨r₁, b₁⟩ ⟨r₂, b₂⟩ h ↦ by
          have hv := congr_arg Fin.val h; dsimp at hv
          cases b₁ <;> cases b₂ <;> simp at hv <;> ext <;> dsimp <;> omega⟩
    have hsub : Finset.univ.map pairEmb ⊆ S := by
      intro q hq; rcases Finset.mem_map.mp hq with ⟨⟨r, b⟩, _, rfl⟩
      rw [Finset.mem_biUnion]
      refine ⟨⟨2 * M + r.val, Finset.mem_Ico.mpr ⟨by omega, by omega⟩⟩, Finset.mem_attach _ _, ?_⟩
      cases b <;> simp [pairEmb]
    have hcard : 2 * M ≤ S.card := by
      have := Finset.card_le_card hsub; simp [Finset.card_map, Fintype.card_prod] at this; omega
    calc 2 ^ (2 ^ (2 * e) + 6) = 32 * (2 * M) := by rw [hR_eq]; ring
      _ ≤ 32 * S.card := Nat.mul_le_mul_left 32 hcard
  · intro q hq x hx
    rcases Finset.mem_biUnion.mp hq with ⟨⟨r₀, hr₀⟩, _, hq_mem⟩
    rw [Finset.mem_Ico] at hr₀; simp only [Finset.mem_insert, Finset.mem_singleton] at hq_mem
    have hxD : x ∈ dyadicIco D (2 * r₀) := by
      have hD1 : D + 1 = 2 ^ (2 * e) + 6 := rfl
      have h4 : 2 * (2 * r₀) = 4 * r₀ := by ring
      rw [dyadicIco_eq_union_halves, hD1, h4]; rcases hq_mem with rfl | rfl
      · exact Or.inl hx
      · exact Or.inr hx
    let idx2r₀ : Fin (2 ^ (2 ^ (2 * e) + 5)) := ⟨2 * r₀, by omega⟩
    refine ⟨2 * r₀, by omega, ?_⟩
    have hrad_abs : |rademacherSign D x| = 1 := by
      have := rademacherSign_sq_of_mem idx2r₀.isLt hxD
      rw [sq_eq_one_iff] at this; rcases this with h | h <;> rw [h] <;> norm_num
    have hsum_eq : ∑ k ∈ Finset.univ.filter
          (fun k : Fin (2 ^ (2 ^ (2 * e) + 5)) ↦ k.val < 2 * r₀), β k * g k x =
        rademacherSign D x * ∑ k ∈ Finset.univ.filter
          (fun k : Fin (2 ^ (2 ^ (2 * e) + 5)) ↦ k.val < 2 * r₀),
          β k * U' (eD k) (eD idx2r₀) * Real.sqrt ((2 : ℝ) ^ D) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hgk : g k x = rademacherSign D x * U' (eD k) (eD idx2r₀) * Real.sqrt ((2 : ℝ) ^ D) := by
        dsimp [g]; rw [Finset.sum_eq_single idx2r₀]
        · simp [idx2r₀, hxD, mul_assoc]
        · intro l _ hl
          simp [Set.disjoint_left.mp (dyadicIco_disjoint (Fin.val_ne_of_ne hl.symm)) hxD]
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [hgk]; ring
    rw [hsum_eq, abs_mul, hrad_abs, one_mul]
    let oddSub : Fin r₀ ↪ Fin (2 ^ (2 ^ (2 * e) + 5)) :=
      ⟨fun r ↦ ⟨2 * r.val + 1, by omega⟩,
        fun _ _ h ↦ Fin.ext (by have := congr_arg Fin.val h; dsimp at this; omega)⟩
    have hsub_val : ∀ r : Fin r₀, (oddSub r).val = 2 * r.val + 1 := fun _ ↦ rfl
    let term : Fin r₀ → ℝ := fun r ↦
      β (oddSub r) * U' (eD (oddSub r)) (eD idx2r₀) * Real.sqrt ((2 : ℝ) ^ D)
    have hfilt_eq : ∑ k ∈ Finset.univ.filter
          (fun k : Fin (2 ^ (2 ^ (2 * e) + 5)) ↦ k.val < 2 * r₀),
          β k * U' (eD k) (eD idx2r₀) * Real.sqrt ((2 : ℝ) ^ D) = ∑ r : Fin r₀, term r := by
      rw [← Finset.sum_map Finset.univ oddSub
        (fun k ↦ β k * U' (eD k) (eD idx2r₀) * Real.sqrt ((2 : ℝ) ^ D))]
      refine (Finset.sum_subset (fun k hk ↦ ?_) (fun k hk hnot ↦ ?_)).symm
      · rcases Finset.mem_map.mp hk with ⟨r, _, rfl⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hsub_val]; omega⟩
      · rw [Finset.mem_filter] at hk; rw [Finset.mem_map] at hnot
        have hodd : ¬Odd k.val := fun ⟨r, hr⟩ ↦ hnot
          ⟨⟨r, by omega⟩, Finset.mem_univ _, Fin.ext (by simp [hsub_val]; omega)⟩
        simp [β, hodd]
    rw [hfilt_eq]
    have hterm_le : ∀ r : Fin r₀, term r ≤ -((1 : ℝ) / (8 * ((r₀ - r.val : ℕ) : ℝ))) := fun r ↦ by
      have hodd_val : (oddSub r).val = 2 * r.val + 1 := rfl
      have hcond : (oddSub r).val < 2 * N ∧ Odd (oddSub r).val :=
        ⟨by omega, ⟨r.val, rfl⟩⟩
      have hU_entry : U' (eD (oddSub r)) (eD idx2r₀) =
          Kmat ⟨(oddSub r).val, by omega⟩ ⟨2 * r₀, by omega⟩ := by
        have he1 : eD (oddSub r) = ⟨(oddSub r).val, by omega⟩ := Fin.ext rfl
        have he2 : eD idx2r₀ = ⟨2 * r₀, by omega⟩ := Fin.ext rfl
        rw [he1, he2]; exact hU'_top ⟨(oddSub r).val, by omega⟩ ⟨2 * r₀, by omega⟩
      have hne : (⟨(oddSub r).val, by omega⟩ : Fin (2 * N)) ≠ ⟨2 * r₀, by omega⟩ := by
        intro h; have := congr_arg Fin.val h; dsimp at this; omega
      have h2D_real : (2 : ℝ) ^ D = 4 * (N : ℝ) := by exact_mod_cast h2D
      have hsqrt : Real.sqrt ((2 : ℝ) ^ D) / Real.sqrt (N : ℝ) = 2 := by
        rw [← Real.sqrt_div (by positivity), h2D_real,
          mul_div_cancel_right₀ _ (by positivity : (N : ℝ) ≠ 0),
          show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      have hsub_ge : (1 : ℝ) ≤ ((r₀ - r.val : ℕ) : ℝ) := by
        exact_mod_cast (show 1 ≤ r₀ - r.val by omega)
      have hdenom : (((2 * r.val + 1 : ℕ) : ℝ) - ((2 * r₀ : ℕ) : ℝ)) =
          -(2 * ((r₀ - r.val : ℕ) : ℝ) - 1) := by
        rw [Nat.cast_sub (le_of_lt r.isLt)]; push_cast; ring
      have hβ : β (oddSub r) = 1 / Real.sqrt (N : ℝ) := by simp [β, hcond]
      have hne_val : (2 * r.val + 1 : ℕ) ≠ 2 * r₀ := by omega
      have hK : Kmat ⟨(oddSub r).val, by omega⟩ ⟨2 * r₀, by omega⟩ =
          (1 / 8 : ℝ) * (1 / (((2 * r.val + 1 : ℕ) : ℝ) - ((2 * r₀ : ℕ) : ℝ))) := by
        dsimp only [Kmat]; simp [hilbertSkewMatrix_apply, Fin.ext_iff, hodd_val, hne_val]
      have hnz : (2 * ((r₀ - r.val : ℕ) : ℝ) - 1) ≠ 0 := by linarith
      have hterm_eq : term r = -(1 / (4 * (2 * ((r₀ - r.val : ℕ) : ℝ) - 1))) := by
        dsimp only [term]; rw [hβ, hU_entry, hK, hdenom]
        have h1 : (1 / Real.sqrt (N : ℝ)) *
            ((1 / 8 : ℝ) * (1 / -(2 * ((r₀ - r.val : ℕ) : ℝ) - 1))) * Real.sqrt ((2 : ℝ) ^ D) =
            (Real.sqrt ((2 : ℝ) ^ D) / Real.sqrt (N : ℝ)) *
              ((1 / 8 : ℝ) * (1 / -(2 * ((r₀ - r.val : ℕ) : ℝ) - 1))) := by ring
        rw [h1, hsqrt]; field_simp [hnz]; ring
      rw [hterm_eq, neg_le_neg_iff]
      exact one_div_le_one_div_of_le (by linarith) (by linarith)
    let Hsum : ℝ := ∑ s ∈ (Finset.Icc 1 r₀ : Finset ℕ), (1 / (s : ℝ))
    have hsum_neg : ∑ r : Fin r₀, term r ≤ -((1 / 8 : ℝ) * Hsum) := by
      refine (Finset.sum_le_sum fun r _ ↦ hterm_le r).trans (le_of_eq ?_)
      rw [Finset.sum_neg_distrib, Finset.mul_sum]; congr 1
      rw [Finset.sum_congr rfl fun _ _ ↦ show (1 : ℝ) / (8 * ((r₀ - _ : ℕ) : ℝ)) =
        (1 / 8 : ℝ) * (1 / ((r₀ - _ : ℕ) : ℝ)) by ring, ← Finset.mul_sum, ← Finset.mul_sum]
      congr 1; refine Finset.sum_bij (fun (r : Fin r₀) _ ↦ r₀ - r.val)
        (fun r _ ↦ Finset.mem_Icc.mpr ⟨Nat.sub_pos_of_lt r.isLt, Nat.sub_le r₀ r.val⟩)
        (fun _ _ _ _ h ↦ Fin.ext (by omega))
        (fun s hs ↦ ⟨⟨r₀ - s, Nat.sub_lt (by obtain ⟨hs1, _⟩ := Finset.mem_Icc.mp hs; omega)
          (Finset.mem_Icc.mp hs).1⟩, Finset.mem_univ _,
          Nat.sub_sub_self (Finset.mem_Icc.mp hs).2⟩)
        (fun _ _ ↦ rfl)
    have harm_ge : (2 : ℝ) ^ (2 * e) / 2 ≤ Hsum :=
      (harmonic_sum_two_pow_ge L).trans' (by dsimp [L]; push_cast; rfl) |>.trans
        (Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.Icc_subset_Icc_right (by dsimp [M] at hr₀; omega)) fun _ _ _ ↦ by positivity)
    have hH_nonneg : 0 ≤ Hsum := Finset.sum_nonneg fun _ _ ↦ by positivity
    rw [abs_of_nonpos (by linarith)]; linarith

/-! ### 2. Multi-Scale Dyadic Assembly and Almost-Everywhere Divergence -/

private abbrev stageK (n : ℕ) : ℕ := 2 ^ (2 ^ (2 * n) + 5)

private abbrev stageR (n : ℕ) : ℕ := 2 ^ (2 * n) + 6

private def cumP : ℕ → ℕ
  | 0 => 0
  | n + 1 => cumP n + stageR (n + 1)

private def stageSize (n : ℕ) : ℕ := 2 ^ cumP (n - 1) * stageK n

private def stageOffset : ℕ → ℕ
  | 0 => 1
  | n + 1 => stageOffset n + stageSize (n + 1)

private lemma stageOffset_strictMono : StrictMono stageOffset :=
  strictMono_nat_of_lt_succ fun n ↦ by
    dsimp [stageOffset, stageSize, stageK]
    have : 1 ≤ 2 ^ cumP n * 2 ^ (2 ^ (2 * (n + 1)) + 5) :=
      Nat.mul_pos Nat.one_le_two_pow Nat.one_le_two_pow
    omega

private lemma exists_stage_of_pos {idx : ℕ} (hidx : 1 ≤ idx) :
    ∃ n, 1 ≤ n ∧ stageOffset (n - 1) ≤ idx ∧ idx < stageOffset n := by
  have hex : ∃ n, idx < stageOffset n := ⟨idx + 1, by
    have hle : idx + 1 ≤ stageOffset (idx + 1) := stageOffset_strictMono.id_le (idx + 1)
    omega⟩
  let n := Nat.find hex; have hn_lt : idx < stageOffset n := Nat.find_spec hex
  have hn_pos : 1 ≤ n := by
    by_contra h0; push Not at h0; have hn0 : n = 0 := by omega
    rw [hn0] at hn_lt; simp [stageOffset] at hn_lt; omega
  refine ⟨n, hn_pos, ?_, hn_lt⟩; by_contra hlt; push Not at hlt
  have := Nat.find_min hex (show n - 1 < n by omega); omega

private noncomputable def stageOf (idx : ℕ) : ℕ :=
  if h : 1 ≤ idx then Nat.find (exists_stage_of_pos h) else 0

private lemma stageOf_spec {idx : ℕ} (hidx : 1 ≤ idx) :
    1 ≤ stageOf idx ∧ stageOffset (stageOf idx - 1) ≤ idx ∧ idx < stageOffset (stageOf idx) := by
  simp only [stageOf, hidx, ↓reduceDIte]; exact Nat.find_spec (exists_stage_of_pos hidx)

private lemma stageOf_eq {idx n : ℕ} (hlo : stageOffset (n - 1) ≤ idx)
    (hhi : idx < stageOffset n) : stageOf idx = n := by
  have h1 : 1 ≤ stageOffset (n - 1) := by
    simpa [stageOffset] using stageOffset_strictMono.monotone (Nat.zero_le (n - 1))
  obtain ⟨_, hlo', hhi'⟩ := stageOf_spec (le_trans h1 hlo); by_contra hne
  rcases lt_trichotomy (stageOf idx) n with h1 | h2 | h3
  · have := stageOffset_strictMono.monotone (show stageOf idx ≤ n - 1 by omega); omega
  · exact hne h2
  · have := stageOffset_strictMono.monotone (show n ≤ stageOf idx - 1 by omega); omega

private noncomputable def univPsi (idx : ℕ) (x : ℝ) : ℝ :=
  if h : 1 ≤ idx then
    let n := stageOf idx; let rel := idx - stageOffset (n - 1)
    let p := rel / stageK n; let k := rel % stageK n
    have hk : k < stageK n := Nat.mod_lt _ (by dsimp [stageK]; positivity)
    (2 : ℝ) ^ ((cumP (n - 1) : ℝ) / 2) *
      (buildDyadicOscBlock n).g ⟨k, hk⟩ ((2 : ℝ) ^ cumP (n - 1) * x - (p : ℝ))
  else 0

private noncomputable def univAlpha (idx : ℕ) : ℝ :=
  if h : 1 ≤ idx then
    let n := stageOf idx; let rel := idx - stageOffset (n - 1); let k := rel % stageK n
    have hk : k < stageK n := Nat.mod_lt _ (by dsimp [stageK]; positivity)
    (2 : ℝ) ^ (-(n : ℝ) / 2) * (2 : ℝ) ^ (-(cumP (n - 1) : ℝ) / 2) *
      (buildDyadicOscBlock n).β ⟨k, hk⟩
  else 0

private lemma univAlpha_eq_of_stage {idx n : ℕ} (hidx : 1 ≤ idx) (hst : stageOf idx = n) :
    let rel := idx - stageOffset (n - 1); let k := rel % stageK n
    ∀ hk : k < stageK n, univAlpha idx = (2 : ℝ) ^ (-(n : ℝ) / 2) *
      (2 : ℝ) ^ (-(cumP (n - 1) : ℝ) / 2) * (buildDyadicOscBlock n).β ⟨k, hk⟩ := by
  intro rel k hk; unfold univAlpha; simp only [hidx, ↓reduceDIte]; subst hst; rfl

private lemma integral_dyadic_rescale {Q p : ℕ} (hp : p < 2 ^ Q) {h : ℝ → ℝ}
    (hsupp : ∀ y, y ∉ Set.Ico (0 : ℝ) 1 → h y = 0)
    (hint : IntervalIntegrable h volume 0 1) :
    ∫ x in (0 : ℝ)..1, h ((2 : ℝ) ^ Q * x - (p : ℝ)) =
      (1 / (2 : ℝ) ^ Q) * ∫ y in (0 : ℝ)..1, h y := by
  have ha : (0 : ℝ) < (2 : ℝ) ^ Q := by positivity
  have hcomp := intervalIntegral.integral_comp_mul_sub (f := h) (a := (0 : ℝ)) (b := (1 : ℝ))
    (c := (2 : ℝ) ^ Q) (d := (p : ℝ)) (ne_of_gt ha)
  rw [smul_eq_mul, mul_zero, zero_sub, mul_one] at hcomp
  have hp1 : ((p + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ Q := by exact_mod_cast hp
  have hle : (1 : ℝ) ≤ (2 : ℝ) ^ Q - (p : ℝ) := by push_cast at hp1; linarith
  have hae_ioo : ∀ a b : ℝ, a ≤ b → ∀ᵐ y ∂volume, y ∈ Set.uIoc a b → y ∈ Set.Ioo a b := by
    intro a b hab; rw [Set.uIoc_of_le hab, ae_iff]; push Not
    refine measure_mono_null (fun y hy ↦ ?_) (measure_singleton b)
    simp only [Set.mem_ofPred_eq, Set.mem_Ioc, Set.mem_Ioo, Set.mem_singleton_iff,
      not_and_or, not_lt] at hy ⊢
    rcases hy.2 with h1 | h2; · linarith [hy.1.1]
    · exact le_antisymm hy.1.2 h2
  have hoff_pair : ∀ a b : ℝ, a ≤ b → (∀ y ∈ Set.Ioo a b, y ∉ Set.Ico (0 : ℝ) 1) →
      IntervalIntegrable h volume a b ∧ ∫ y in a..b, h y = 0 := fun a b hab hoff ↦ by
    have hae : (fun _ : ℝ ↦ (0 : ℝ)) =ᵐ[volume.restrict (Set.uIoc a b)] h := by
      rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_uIoc]
      exact (hae_ioo a b hab).mono fun y hy hmem ↦ (hsupp y (hoff y (hy hmem))).symm
    exact ⟨(intervalIntegrable_const (c := (0 : ℝ))).congr_ae hae,
      by rw [intervalIntegral.integral_congr_ae
        ((hae_ioo a b hab).mono fun y hy hmem ↦ hsupp y (hoff y (hy hmem)))]; simp⟩
  have hleft := hoff_pair (-(p : ℝ)) 0 (neg_nonpos.mpr (Nat.cast_nonneg p)) fun y hy hmem ↦ by
    rw [Set.mem_Ioo] at hy; rw [Set.mem_Ico] at hmem; linarith [hy.2, hmem.1]
  have hright := hoff_pair 1 ((2 : ℝ) ^ Q - (p : ℝ)) hle fun y hy hmem ↦ by
    rw [Set.mem_Ioo] at hy; rw [Set.mem_Ico] at hmem; linarith [hy.1, hmem.2]
  rw [← intervalIntegral.integral_add_adjacent_intervals hleft.1 (hint.trans hright.1),
    ← intervalIntegral.integral_add_adjacent_intervals hint hright.1,
    hleft.2, hright.2, zero_add, add_zero] at hcomp
  rw [one_div, ← hcomp]

private lemma univPsi_eq_of_stage {idx n : ℕ} (hidx : 1 ≤ idx) (hst : stageOf idx = n) (x : ℝ) :
    let rel := idx - stageOffset (n - 1); let p := rel / stageK n; let k := rel % stageK n
    ∀ hk : k < stageK n, univPsi idx x = (2 : ℝ) ^ ((cumP (n - 1) : ℝ) / 2) *
      (buildDyadicOscBlock n).g ⟨k, hk⟩ ((2 : ℝ) ^ cumP (n - 1) * x - (p : ℝ)) := by
  intro rel p k hk; unfold univPsi; simp only [hidx, ↓reduceDIte]; subst hst; rfl

private lemma univPsi_memLp (idx : ℕ) (hidx : 1 ≤ idx) :
    MemLp (univPsi idx) 2 (volume.restrict (Set.Ioc (0 : ℝ) 1)) := by
  let n := stageOf idx; let rel := idx - stageOffset (n - 1); let k := rel % stageK n
  have hk : k < stageK n := Nat.mod_lt _ (by dsimp [stageK]; positivity)
  obtain ⟨C, hC⟩ := (buildDyadicOscBlock n).bdd ⟨k, hk⟩
  refine MemLp.of_bound (Measurable.aestronglyMeasurable ?_)
    ((2 : ℝ) ^ ((cumP (n - 1) : ℝ) / 2) * C) ?_
  · unfold univPsi; simp only [hidx, ↓reduceDIte]
    exact measurable_const.mul (((buildDyadicOscBlock n).meas ⟨k, hk⟩).comp
      ((measurable_const.mul measurable_id).sub measurable_const))
  · filter_upwards with x
    have hrpow : 0 ≤ (2 : ℝ) ^ ((cumP (n - 1) : ℝ) / 2) := Real.rpow_nonneg (by norm_num) _
    rw [univPsi_eq_of_stage hidx rfl x hk, Real.norm_eq_abs, abs_mul, abs_of_nonneg hrpow]
    exact mul_le_mul_of_nonneg_left (hC _) hrpow

private lemma univPsi_orthonormal :
    ∀ j ≥ 1, ∀ k ≥ 1, ∫ x in (0 : ℝ)..1, univPsi j x * univPsi k x = if j = k then 1 else 0 := by
  suffices hle : ∀ j ≥ 1, ∀ k ≥ 1, j ≤ k →
      ∫ x in (0 : ℝ)..1, univPsi j x * univPsi k x = if j = k then 1 else 0 by
    intro j hj k hk; rcases le_total j k with h | h
    · exact hle j hj k hk h
    · simp_rw [mul_comm (univPsi j _)]; rw [hle k hk j hj h]
      by_cases hjk : j = k <;> simp [hjk, eq_comm]
  intro j hj k hk hjk
  obtain ⟨hn1, hlo1, hhi1⟩ := stageOf_spec hj; obtain ⟨hn2, hlo2, hhi2⟩ := stageOf_spec hk
  set n₁ := stageOf j; set n₂ := stageOf k
  have hn12 : n₁ ≤ n₂ := by
    by_contra hlt; push Not at hlt
    have := stageOffset_strictMono.monotone (show n₂ ≤ n₁ - 1 by omega); omega
  by_cases hsame : n₁ = n₂
  · rw [hsame] at hn1 hlo1 hhi1
    let rel₁ := j - stageOffset (n₂ - 1); let rel₂ := k - stageOffset (n₂ - 1)
    obtain ⟨m₂, hm₂⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n₂ ≠ 0)
    have hoff : stageOffset n₂ = stageOffset (n₂ - 1) + stageSize n₂ := by rw [hm₂]; rfl
    have hrel₁ : rel₁ < stageSize n₂ := by dsimp [rel₁]; omega
    have hrel₂ : rel₂ < stageSize n₂ := by dsimp [rel₂]; omega
    let p₁ := rel₁ / stageK n₂; let p₂ := rel₂ / stageK n₂
    let k₁ := rel₁ % stageK n₂; let k₂ := rel₂ % stageK n₂
    have hp₁ : p₁ < 2 ^ cumP (n₂ - 1) :=
      Nat.div_lt_of_lt_mul (by rw [mul_comm]; simpa [stageSize] using hrel₁)
    have hk₁ : k₁ < stageK n₂ := Nat.mod_lt _ (by dsimp [stageK]; positivity)
    have hk₂ : k₂ < stageK n₂ := Nat.mod_lt _ (by dsimp [stageK]; positivity)
    by_cases hp12 : p₁ = p₂
    · have hprod : (fun x ↦ univPsi j x * univPsi k x) = fun x ↦
          (2 : ℝ) ^ (cumP (n₂ - 1) : ℝ) *
            ((buildDyadicOscBlock n₂).g ⟨k₁, hk₁⟩ ((2 : ℝ) ^ cumP (n₂ - 1) * x - (p₁ : ℝ)) *
              (buildDyadicOscBlock n₂).g ⟨k₂, hk₂⟩ ((2 : ℝ) ^ cumP (n₂ - 1) * x - (p₁ : ℝ))) := by
        ext x; rw [univPsi_eq_of_stage hj hsame x hk₁, univPsi_eq_of_stage hk rfl x hk₂]
        have hp12' : (k - stageOffset (n₂ - 1)) / stageK n₂ =
            (j - stageOffset (n₂ - 1)) / stageK n₂ := hp12.symm
        rw [hp12']
        have hpow :
            (2 : ℝ) ^ ((cumP (n₂ - 1) : ℝ) / 2) * (2 : ℝ) ^ ((cumP (n₂ - 1) : ℝ) / 2) =
              (2 : ℝ) ^ (cumP (n₂ - 1) : ℝ) := by
          rw [← Real.rpow_add (by norm_num)]; congr 1; ring
        rw [mul_mul_mul_comm, hpow]
      obtain ⟨C₁, hC₁⟩ := (buildDyadicOscBlock n₂).bdd ⟨k₁, hk₁⟩
      obtain ⟨C₂, hC₂⟩ := (buildDyadicOscBlock n₂).bdd ⟨k₂, hk₂⟩
      have hint_g : IntervalIntegrable
          (fun y ↦ (buildDyadicOscBlock n₂).g ⟨k₁, hk₁⟩ y * (buildDyadicOscBlock n₂).g ⟨k₂, hk₂⟩ y)
          volume 0 1 :=
        intervalIntegrable_unit_of_measurable_bdd
          (((buildDyadicOscBlock n₂).meas ⟨k₁, hk₁⟩).mul ((buildDyadicOscBlock n₂).meas ⟨k₂, hk₂⟩))
          (fun y ↦ by
            rw [abs_mul]
            exact mul_le_mul (hC₁ y) (hC₂ y) (abs_nonneg _) (le_trans (abs_nonneg _) (hC₁ y)))
      rw [hprod, intervalIntegral.integral_const_mul,
        integral_dyadic_rescale hp₁
          (fun y hy ↦ by simp [(buildDyadicOscBlock n₂).supp _ y hy]) hint_g,
        (buildDyadicOscBlock n₂).ortho]
      by_cases hjk_eq : j = k
      · subst hjk_eq; simp [k₁, k₂, rel₁, rel₂]
      · have hk12 : k₁ ≠ k₂ := fun hkv ↦ by
          have hrel_eq : rel₁ = rel₂ := by
            rw [← Nat.div_add_mod rel₁ (stageK n₂), ← Nat.div_add_mod rel₂ (stageK n₂),
              mul_comm (stageK n₂), mul_comm (stageK n₂)]
            change p₁ * stageK n₂ + k₁ = p₂ * stageK n₂ + k₂; rw [hp12, hkv]
          dsimp [rel₁, rel₂] at hrel_eq; omega
        have hfin_ne : (⟨k₁, hk₁⟩ : Fin (2 ^ (2 ^ (2 * n₂) + 5))) ≠ ⟨k₂, hk₂⟩ :=
          fun h ↦ hk12 (congr_arg Fin.val h)
        simp [hjk_eq, hfin_ne]
    · have hzero : (fun x ↦ univPsi j x * univPsi k x) = 0 := by
        ext x
        have h1 : ∀ (p : ℕ) (m : Fin (stageK n₂)), x ∉ dyadicIco (cumP (n₂ - 1)) p →
            (buildDyadicOscBlock n₂).g m ((2 : ℝ) ^ cumP (n₂ - 1) * x - (p : ℝ)) = 0 :=
          fun p m hx ↦
            (buildDyadicOscBlock n₂).supp _ _ (notMem_Ico_sub_of_notMem_dyadicIco hx)
        simp only [Pi.zero_apply]
        rw [univPsi_eq_of_stage hj hsame x hk₁, univPsi_eq_of_stage hk rfl x hk₂]
        by_cases hx1 : x ∈ dyadicIco (cumP (n₂ - 1)) p₁
        · rw [h1 p₂ ⟨k₂, hk₂⟩ (Set.disjoint_left.mp (dyadicIco_disjoint hp12) hx1)]; ring
        · rw [h1 p₁ ⟨k₁, hk₁⟩ hx1]; ring
      have hne_jk : j ≠ k := fun h ↦ hp12 (by subst h; rfl)
      rw [hzero, Pi.zero_def, intervalIntegral.integral_zero,
        ite_eq_right_iff.mpr fun h ↦ absurd h hne_jk]
  · have hlt : n₁ < n₂ := lt_of_le_of_ne hn12 hsame
    have hne_jk : j ≠ k := fun h ↦ hsame (by subst h; rfl)
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hne_jk]
    let rel₂ := k - stageOffset (n₂ - 1)
    obtain ⟨m₂, hm₂⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n₂ ≠ 0)
    have hoff₂ : stageOffset n₂ = stageOffset (n₂ - 1) + stageSize n₂ := by rw [hm₂]; rfl
    have hrel₂ : rel₂ < stageSize n₂ := by dsimp [rel₂]; omega
    let p₂ := rel₂ / stageK n₂; let k₂ := rel₂ % stageK n₂
    have hp₂ : p₂ < 2 ^ cumP (n₂ - 1) :=
      Nat.div_lt_of_lt_mul (by rw [mul_comm]; simpa [stageSize] using hrel₂)
    have hk₂ : k₂ < stageK n₂ := Nat.mod_lt _ (by dsimp [stageK]; positivity)
    have hconst_j : ∀ x y, x ∈ dyadicIco (cumP (n₂ - 1)) p₂ → y ∈ dyadicIco (cumP (n₂ - 1)) p₂ →
        univPsi j x = univPsi j y := by
      intro x y hx hy
      have hcum : cumP n₁ ≤ cumP (n₂ - 1) :=
        (monotone_nat_of_le_succ fun m ↦ by dsimp [cumP]; omega) (by omega)
      let d := cumP (n₂ - 1) - cumP n₁; let q₁ := p₂ / 2 ^ d
      have hsub_q₁ : dyadicIco (cumP (n₂ - 1)) p₂ ⊆ dyadicIco (cumP n₁) q₁ := by
        rw [show cumP (n₂ - 1) = cumP n₁ + d by omega]; exact dyadicIco_subset_div_two_pow _ _ _
      let rel₁ := j - stageOffset (n₁ - 1); let p₁ := rel₁ / stageK n₁; let k₁ := rel₁ % stageK n₁
      have hk₁ : k₁ < stageK n₁ := Nat.mod_lt _ (by dsimp [stageK]; positivity)
      obtain ⟨m₁, hm₁⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n₁ ≠ 0)
      have hP1 : cumP n₁ = cumP (n₁ - 1) + stageR n₁ := by rw [hm₁]; rfl
      let r₁ := q₁ % 2 ^ stageR n₁
      have hr₁ : r₁ < 2 ^ stageR n₁ := Nat.mod_lt _ Nat.one_le_two_pow
      by_cases hblock : q₁ / 2 ^ stageR n₁ = p₁
      · have hmap : ∀ z ∈ dyadicIco (cumP n₁) q₁,
            (2 : ℝ) ^ cumP (n₁ - 1) * z - (p₁ : ℝ) ∈ dyadicIco (stageR n₁) r₁ := fun z hz ↦ by
          rw [dyadicIco_rescale_iff]
          have hqm : p₁ * 2 ^ stageR n₁ + r₁ = q₁ := by
            rw [← hblock, mul_comm]; exact Nat.div_add_mod q₁ (2 ^ stageR n₁)
          simpa [hP1, hqm] using hz
        rw [univPsi_eq_of_stage hj rfl x hk₁, univPsi_eq_of_stage hj rfl y hk₁]; congr 1
        exact (buildDyadicOscBlock n₁).constOn ⟨k₁, hk₁⟩ ⟨r₁, hr₁⟩ _ _
          (hmap x (hsub_q₁ hx)) (hmap y (hsub_q₁ hy))
      · have hzero_z : ∀ z ∈ dyadicIco (cumP n₁) q₁, univPsi j z = 0 := fun z hz ↦ by
          have hsub_p₁ :
              dyadicIco (cumP n₁) q₁ ⊆ dyadicIco (cumP (n₁ - 1)) (q₁ / 2 ^ stageR n₁) := by
            rw [hP1]; exact dyadicIco_subset_div_two_pow _ _ _
          have hnot : z ∉ dyadicIco (cumP (n₁ - 1)) p₁ :=
            Set.disjoint_left.mp (dyadicIco_disjoint hblock) (hsub_p₁ hz)
          rw [univPsi_eq_of_stage hj rfl z hk₁,
            (buildDyadicOscBlock n₁).supp _ _ (notMem_Ico_sub_of_notMem_dyadicIco hnot), mul_zero]
        rw [hzero_z x (hsub_q₁ hx), hzero_z y (hsub_q₁ hy)]
    let x₀ : ℝ := (p₂ : ℝ) / (2 : ℝ) ^ cumP (n₂ - 1)
    have hx₀ : x₀ ∈ dyadicIco (cumP (n₂ - 1)) p₂ := ⟨le_rfl, by dsimp [x₀]; gcongr; omega⟩
    have hprod_eq : (fun x ↦ univPsi j x * univPsi k x) = fun x ↦ univPsi j x₀ * univPsi k x := by
      ext x; by_cases hx : x ∈ dyadicIco (cumP (n₂ - 1)) p₂
      · rw [hconst_j x x₀ hx hx₀]
      · have hzero_k : univPsi k x = 0 := by
          rw [univPsi_eq_of_stage hk rfl x hk₂,
            (buildDyadicOscBlock n₂).supp _ _ (notMem_Ico_sub_of_notMem_dyadicIco hx), mul_zero]
        simp [hzero_k]
    obtain ⟨C₂, hC₂⟩ := (buildDyadicOscBlock n₂).bdd ⟨k₂, hk₂⟩
    have hint_g2 : IntervalIntegrable ((buildDyadicOscBlock n₂).g ⟨k₂, hk₂⟩) volume 0 1 :=
      intervalIntegrable_unit_of_measurable_bdd ((buildDyadicOscBlock n₂).meas ⟨k₂, hk₂⟩) hC₂
    rw [hprod_eq, intervalIntegral.integral_const_mul,
      show ∫ x in (0 : ℝ)..1, univPsi k x = 0 by
        have : univPsi k = fun x ↦ (2 : ℝ) ^ ((cumP (n₂ - 1) : ℝ) / 2) *
            (buildDyadicOscBlock n₂).g ⟨k₂, hk₂⟩ ((2 : ℝ) ^ cumP (n₂ - 1) * x - (p₂ : ℝ)) := by
          ext x; simp [univPsi, hk, n₂, rel₂, p₂, k₂]
        rw [this, intervalIntegral.integral_const_mul,
          integral_dyadic_rescale hp₂ (fun y hy ↦ (buildDyadicOscBlock n₂).supp _ y hy) hint_g2,
          (buildDyadicOscBlock n₂).zeroMean, mul_zero, mul_zero],
      mul_zero]

private lemma inner_toLp_eq_intervalIntegral {u v : ℝ → ℝ}
    (hu : MemLp u 2 (volume.restrict (Set.Ioc (0 : ℝ) 1)))
    (hv : MemLp v 2 (volume.restrict (Set.Ioc (0 : ℝ) 1))) :
    ⟪hu.toLp u, hv.toLp v⟫ = ∫ x in (0 : ℝ)..1, u x * v x := by
  rw [intervalIntegral.integral_of_le zero_le_one, L2.inner_def]; refine integral_congr_ae ?_
  filter_upwards [hu.coeFn_toLp, hv.coeFn_toLp] with x hxu hxv
  rw [hxu, hxv]; simp only [RCLike.inner_apply, conj_trivial]; ring

private def univGoodSet (n : ℕ) : Set ℝ :=
  ⋃ p : Fin (2 ^ cumP (n - 1)), ⋃ q ∈ (buildDyadicOscBlock n).S,
    dyadicIco (cumP n) (p.val * 2 ^ stageR n + q.val)

private lemma volume_avoid_univGoodSet_le {a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) :
    volume (Set.Ico (0 : ℝ) 1 ∩ ⋂ n ∈ Finset.Icc a b, (univGoodSet n)ᶜ) ≤
      ENNReal.ofReal ((31 / 32 : ℝ) ^ (b + 1 - a)) := by
  have hScomp : ∀ l : ℕ, (((Finset.univ \ (buildDyadicOscBlock l).S).card : ℝ)) ≤
      (31 / 32 : ℝ) * (2 : ℝ) ^ stageR l := fun l ↦ by
    have hcard : (Finset.univ \ (buildDyadicOscBlock l).S).card + (buildDyadicOscBlock l).S.card =
        2 ^ stageR l := by
      rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
      exact Nat.sub_add_cancel
        (by simpa [Fintype.card_fin] using Finset.card_le_univ (buildDyadicOscBlock l).S)
    have hreal : ((Finset.univ \ (buildDyadicOscBlock l).S).card : ℝ) +
        ((buildDyadicOscBlock l).S.card : ℝ) = (2 : ℝ) ^ stageR l := by exact_mod_cast hcard
    have hb_real : (2 : ℝ) ^ stageR l ≤ 32 * ((buildDyadicOscBlock l).S.card : ℝ) := by
      exact_mod_cast (buildDyadicOscBlock l).cardBound
    linarith
  let splitFin : ∀ (A B : ℕ), Fin (2 ^ A) × Fin (2 ^ B) → Fin (2 ^ (A + B)) := fun A B ⟨p, q⟩ ↦
    ⟨p.val * 2 ^ B + q.val, by
      calc p.val * 2 ^ B + q.val < p.val * 2 ^ B + 2 ^ B := Nat.add_lt_add_left q.isLt _
        _ = (p.val + 1) * 2 ^ B := by ring
        _ ≤ 2 ^ A * 2 ^ B := Nat.mul_le_mul_right _ p.isLt
        _ = 2 ^ (A + B) := (pow_add 2 A B).symm⟩
  have hsplit_inj : ∀ (A B : ℕ), Function.Injective (splitFin A B) := by
    intro A B ⟨p₁, q₁⟩ ⟨p₂, q₂⟩ h
    have hv := congr_arg Fin.val h; dsimp [splitFin] at hv
    have hd1 := Nat.mul_add_div (Nat.two_pow_pos B) p₁.val q₁.val
    have hd2 := Nat.mul_add_div (Nat.two_pow_pos B) p₂.val q₂.val
    rw [Nat.div_eq_of_lt q₁.isLt, add_zero] at hd1; rw [Nat.div_eq_of_lt q₂.isLt, add_zero] at hd2
    have hm1 : (p₁.val * 2 ^ B + q₁.val) % 2 ^ B = q₁.val := by
      rw [mul_comm p₁.val, Nat.mul_add_mod, Nat.mod_eq_of_lt q₁.isLt]
    have hm2 : (p₂.val * 2 ^ B + q₂.val) % 2 ^ B = q₂.val := by
      rw [mul_comm p₂.val, Nat.mul_add_mod, Nat.mod_eq_of_lt q₂.isLt]
    exact Prod.ext (Fin.ext (by rw [← hd1, ← hd2, mul_comm (2 ^ B), hv, mul_comm (2 ^ B)]))
      (Fin.ext (by rw [← hm1, ← hm2, hv]))
  have hq_notMem : ∀ (l : ℕ) (x : ℝ) (p : Fin (2 ^ cumP (l - 1))) (r₀ : ℕ),
      x ∉ univGoodSet l → x ∈ dyadicIco (cumP l) r₀ → r₀ / 2 ^ stageR l = p.val →
      (⟨r₀ % 2 ^ stageR l, Nat.mod_lt _ Nat.one_le_two_pow⟩ : Fin (2 ^ stageR l)) ∉
        (buildDyadicOscBlock l).S := fun l x p r₀ hx_not hxr hdiv hqS ↦ hx_not (by
    rw [univGoodSet, Set.mem_iUnion]; refine ⟨p, Set.mem_iUnion₂.mpr ⟨_, hqS, ?_⟩⟩
    have hid : p.val * 2 ^ stageR l + r₀ % 2 ^ stageR l = r₀ := by
      rw [← hdiv, mul_comm]; exact Nat.div_add_mod r₀ (2 ^ stageR l)
    simpa [hid] using hxr)
  suffices hcard : ∀ m : ℕ, a ≤ m → ∃ T : Finset (Fin (2 ^ cumP m)),
      (Set.Ico (0 : ℝ) 1 ∩ ⋂ n ∈ Finset.Icc a m, (univGoodSet n)ᶜ) ⊆
        ⋃ r ∈ T, dyadicIco (cumP m) r.val ∧
      (T.card : ℝ) ≤ (2 : ℝ) ^ cumP m * (31 / 32 : ℝ) ^ (m + 1 - a) by
    obtain ⟨T, hTsub, hTcard⟩ := hcard b hab
    have h2b : (2 : ℝ) ^ cumP b ≠ 0 := by positivity
    calc volume (Set.Ico (0 : ℝ) 1 ∩ ⋂ n ∈ Finset.Icc a b, (univGoodSet n)ᶜ)
        ≤ volume (⋃ r ∈ T, dyadicIco (cumP b) r.val) := measure_mono hTsub
      _ ≤ ∑ r ∈ T, volume (dyadicIco (cumP b) r.val) := measure_biUnion_finset_le _ _
      _ = ENNReal.ofReal ((T.card : ℝ) * ((1 : ℝ) / (2 : ℝ) ^ cumP b)) := by
          simp_rw [volume_dyadicIco, Finset.sum_const, nsmul_eq_mul]
          rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
      _ ≤ ENNReal.ofReal ((31 / 32 : ℝ) ^ (b + 1 - a)) := by
          apply ENNReal.ofReal_le_ofReal
          have hmul := mul_le_mul_of_nonneg_right hTcard
            (by positivity : (0 : ℝ) ≤ 1 / (2 : ℝ) ^ cumP b)
          have hsimp : ((2 : ℝ) ^ cumP b * (31 / 32 : ℝ) ^ (b + 1 - a)) *
              ((1 : ℝ) / (2 : ℝ) ^ cumP b) = (31 / 32 : ℝ) ^ (b + 1 - a) := by field_simp [h2b]
          linarith
  intro m hm; induction m, hm using Nat.le_induction with
  | base =>
    have hPa : cumP a = cumP (a - 1) + stageR a := by cases a with | zero => omega | succ l => rfl
    let ePa : Fin (2 ^ (cumP (a - 1) + stageR a)) ≃ Fin (2 ^ cumP a) :=
      finCongr (congr_arg (2 ^ ·) hPa.symm)
    let Sa : Finset (Fin (2 ^ stageR a)) := (buildDyadicOscBlock a).S
    let T : Finset (Fin (2 ^ cumP a)) :=
      ((Finset.univ : Finset (Fin (2 ^ cumP (a - 1)))) ×ˢ (Finset.univ \ Sa)).image
        (ePa ∘ splitFin (cumP (a - 1)) (stageR a))
    refine ⟨T, ?_, ?_⟩
    · intro x ⟨hx01, hxavoid⟩
      have hx_a : x ∉ univGoodSet a := Set.mem_iInter.mp
        (Set.mem_iInter.mp hxavoid a) (Finset.mem_Icc.mpr ⟨le_rfl, le_rfl⟩)
      obtain ⟨hr_lt, hxr⟩ := mem_dyadicIco_floor (D := cumP a) hx01
      let r₀ := Nat.floor (x * (2 : ℝ) ^ cumP a)
      let p : Fin (2 ^ cumP (a - 1)) := ⟨r₀ / 2 ^ stageR a,
        Nat.div_lt_of_lt_mul (by rw [mul_comm, ← pow_add, ← hPa]; exact hr_lt)⟩
      let q : Fin (2 ^ stageR a) := ⟨r₀ % 2 ^ stageR a, Nat.mod_lt _ Nat.one_le_two_pow⟩
      have hmemT : ePa (splitFin _ _ (p, q)) ∈ T := Finset.mem_image.mpr ⟨(p, q),
        Finset.mem_product.mpr ⟨Finset.mem_univ _,
          Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hq_notMem a x p r₀ hx_a hxr rfl⟩⟩, rfl⟩
      have hval : (ePa (splitFin _ _ (p, q))).val = r₀ := by
        dsimp [ePa, splitFin]; rw [mul_comm]; exact Nat.div_add_mod r₀ (2 ^ stageR a)
      exact Set.mem_iUnion₂.mpr ⟨_, hmemT, by simpa [hval] using hxr⟩
    · have hcardT : T.card = 2 ^ cumP (a - 1) * (Finset.univ \ Sa).card := by
        rw [Finset.card_image_of_injective _ (ePa.injective.comp (hsplit_inj _ _)),
          Finset.card_product, Finset.card_univ, Fintype.card_fin]
      have hpow : (2 : ℝ) ^ cumP a = (2 : ℝ) ^ cumP (a - 1) * (2 : ℝ) ^ stageR a := by
        rw [hPa, pow_add]
      rw [hcardT, Nat.cast_mul, hpow, show a + 1 - a = 1 by omega, pow_one]; push_cast
      have := mul_le_mul_of_nonneg_left (hScomp a)
        (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ cumP (a - 1))
      linarith
  | succ m hm ih =>
    obtain ⟨Tprev, hTprev_sub, hTprev_card⟩ := ih
    let Sm1 : Finset (Fin (2 ^ stageR (m + 1))) := (buildDyadicOscBlock (m + 1)).S
    let T : Finset (Fin (2 ^ cumP (m + 1))) :=
      (Tprev ×ˢ (Finset.univ \ Sm1)).image (splitFin (cumP m) (stageR (m + 1)))
    refine ⟨T, ?_, ?_⟩
    · intro x ⟨hx01, hxavoid⟩
      have hx_prev : x ∈ Set.Ico (0 : ℝ) 1 ∩ ⋂ n ∈ Finset.Icc a m, (univGoodSet n)ᶜ :=
        ⟨hx01, Set.mem_iInter.mpr fun n ↦ Set.mem_iInter.mpr fun hn ↦
          Set.mem_iInter.mp (Set.mem_iInter.mp hxavoid n) (Finset.mem_Icc.mpr
            ⟨(Finset.mem_Icc.mp hn).1, Nat.le_succ_of_le (Finset.mem_Icc.mp hn).2⟩)⟩
      have hx_m1 : x ∉ univGoodSet (m + 1) := Set.mem_iInter.mp
        (Set.mem_iInter.mp hxavoid (m + 1)) (Finset.mem_Icc.mpr ⟨Nat.le_succ_of_le hm, le_rfl⟩)
      obtain ⟨p, hpT, hxp⟩ := Set.mem_iUnion₂.mp (hTprev_sub hx_prev)
      obtain ⟨_, hxr⟩ := mem_dyadicIco_floor (D := cumP (m + 1)) hx01
      let r₀ := Nat.floor (x * (2 : ℝ) ^ cumP (m + 1))
      have hdiv_p : r₀ / 2 ^ stageR (m + 1) = p.val := by
        by_contra hne
        exact Set.disjoint_left.mp (dyadicIco_disjoint hne)
          (dyadicIco_subset_div_two_pow (cumP m) (stageR (m + 1)) r₀ hxr) hxp
      let q : Fin (2 ^ stageR (m + 1)) :=
        ⟨r₀ % 2 ^ stageR (m + 1), Nat.mod_lt _ Nat.one_le_two_pow⟩
      have hmemT : splitFin _ _ (p, q) ∈ T := Finset.mem_image.mpr ⟨(p, q),
        Finset.mem_product.mpr ⟨hpT,
          Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hq_notMem (m + 1) x p r₀ hx_m1 hxr hdiv_p⟩⟩,
        rfl⟩
      have hval : (splitFin _ _ (p, q)).val = r₀ := by
        dsimp [splitFin]; rw [← hdiv_p, mul_comm]; exact Nat.div_add_mod r₀ (2 ^ stageR (m + 1))
      exact Set.mem_iUnion₂.mpr ⟨_, hmemT, by simpa [hval] using hxr⟩
    · have hcardT : T.card = (Tprev ×ˢ (Finset.univ \ Sm1)).card :=
        Finset.card_image_of_injective _ (hsplit_inj _ _)
      have hrhs : (2 : ℝ) ^ cumP (m + 1) * (31 / 32 : ℝ) ^ (m + 1 + 1 - a) =
          ((2 : ℝ) ^ cumP m * (31 / 32 : ℝ) ^ (m + 1 - a)) *
            ((31 / 32 : ℝ) * (2 : ℝ) ^ stageR (m + 1)) := by
        rw [show m + 1 + 1 - a = (m + 1 - a) + 1 by omega, pow_succ, cumP, pow_add]; ring
      rw [hcardT, Finset.card_product, Nat.cast_mul, hrhs]
      exact mul_le_mul hTprev_card (hScomp (m + 1)) (Nat.cast_nonneg _) (by positivity)

/-- Universal Banach divergence sequence on `(0, 1]`: there exist an orthonormal sequence
`(ψ_k)_{k ≥ 1}` in `L²(0, 1)`, a square-summable coefficient sequence `(α_k)_{k ≥ 1}`, and a
unit vector `w ∈ L²(0, 1)` with `⟪w, ψ_k⟫ = α_k` whose partial sums `∑_{k=1}^N α_k ψ_k(x)` are
unbounded almost everywhere on `(0, 1]`. -/
theorem exists_orthonormal_unbounded_l2_series :
    ∃ (ψ : ℕ → ℝ → ℝ) (α : ℕ → ℝ) (w : Lp ℝ 2 (volume.restrict (Set.Ioc (0 : ℝ) 1))),
      (∀ k ≥ 1, MemLp (ψ k) 2 (volume.restrict (Set.Ioc (0 : ℝ) 1))) ∧
      (∀ j ≥ 1, ∀ k ≥ 1, ∫ x in (0 : ℝ)..1, ψ j x * ψ k x = if j = k then 1 else 0) ∧
      ‖w‖ = 1 ∧
      (∀ k ≥ 1, ∀ (hmem : MemLp (ψ k) 2 (volume.restrict (Set.Ioc (0 : ℝ) 1))),
        ⟪w, hmem.toLp (ψ k)⟫ = α k) ∧
      (∀ᵐ x ∂(volume.restrict (Set.Ioc (0 : ℝ) 1)),
        ¬ BddAbove (Set.range (fun N : ℕ ↦ |∑ k ∈ Finset.Icc 1 N, α k * ψ k x|))) := by
  classical
  let μ := volume.restrict (Set.Ioc (0 : ℝ) 1)
  let e : ℕ → Lp ℝ 2 μ := fun k ↦ if h : 1 ≤ k then (univPsi_memLp k h).toLp (univPsi k) else 0
  have he_inner : ∀ j ≥ 1, ∀ k ≥ 1, ⟪e j, e k⟫ = if j = k then 1 else 0 := fun j hj k hk ↦ by
    simp only [e, hj, hk, ↓reduceDIte]
    rw [inner_toLp_eq_intervalIntegral (univPsi_memLp j hj) (univPsi_memLp k hk),
      univPsi_orthonormal j hj k hk]
  have hα_stage : ∀ n ≥ 1, ∑ idx ∈ Finset.Ico (stageOffset (n - 1)) (stageOffset n),
      univAlpha idx ^ 2 = (1 / 2 : ℝ) ^ n := by
    intro n hn
    have hoff : stageOffset n = stageOffset (n - 1) + stageSize n := by
      cases n with | zero => omega | succ m => rfl
    rw [hoff, Finset.sum_Ico_eq_sum_range]; simp only [add_tsub_cancel_left]
    have hbij : ∑ m ∈ Finset.range (stageSize n), univAlpha (stageOffset (n - 1) + m) ^ 2 =
        ∑ p : Fin (2 ^ cumP (n - 1)), ∑ k : Fin (stageK n),
          (2 : ℝ) ^ (-(n : ℝ)) * (2 : ℝ) ^ (-(cumP (n - 1) : ℝ)) *
            (buildDyadicOscBlock n).β k ^ 2 := by
      rw [← Fintype.sum_prod_type']
      refine Finset.sum_bij (fun (m : ℕ) (hm : m ∈ Finset.range (stageSize n)) ↦
          ((⟨m / stageK n, Nat.div_lt_of_lt_mul (by
              rw [mul_comm]; simpa [stageSize] using Finset.mem_range.mp hm)⟩,
            ⟨m % stageK n, Nat.mod_lt _ (by dsimp [stageK]; positivity)⟩) :
            Fin (2 ^ cumP (n - 1)) × Fin (stageK n)))
        (fun _ _ ↦ Finset.mem_univ _)
        (fun m₁ _ m₂ _ h ↦ by
          have hp := congr_arg (fun q ↦ q.1.val) h; have hk := congr_arg (fun q ↦ q.2.val) h
          dsimp at hp hk
          have hd1 := Nat.div_add_mod m₁ (stageK n); have hd2 := Nat.div_add_mod m₂ (stageK n)
          rw [hp, hk] at hd1; exact hd1.symm.trans hd2)
        (fun ⟨p, k⟩ _ ↦ ⟨p.val * stageK n + k.val, Finset.mem_range.mpr (by
            have hmul : p.val * stageK n + stageK n ≤ 2 ^ cumP (n - 1) * stageK n := by
              have := Nat.mul_le_mul_right (stageK n) p.isLt; linarith
            dsimp [stageSize]; omega),
          by ext
             · dsimp; rw [mul_comm p.val, Nat.mul_add_div (by dsimp [stageK]; positivity),
                 Nat.div_eq_of_lt k.isLt, add_zero]
             · dsimp; rw [mul_comm p.val, Nat.mul_add_mod, Nat.mod_eq_of_lt k.isLt]⟩)
        (fun m hm ↦ by
          have hpos : 1 ≤ stageOffset (n - 1) + m := by
            have := stageOffset_strictMono.monotone (Nat.zero_le (n - 1))
            simp [stageOffset] at this; omega
          have hst : stageOf (stageOffset (n - 1) + m) = n :=
            stageOf_eq (by omega) (by rw [hoff]; have := Finset.mem_range.mp hm; omega)
          have hk_lt : (stageOffset (n - 1) + m - stageOffset (n - 1)) % stageK n < stageK n :=
            Nat.mod_lt _ (by dsimp [stageK]; positivity)
          have hk_mod : m % stageK n < stageK n := Nat.mod_lt _ (by dsimp [stageK]; positivity)
          have hfin : (⟨(stageOffset (n - 1) + m - stageOffset (n - 1)) % stageK n, hk_lt⟩ :
              Fin (stageK n)) = ⟨m % stageK n, hk_mod⟩ :=
            Fin.ext (by dsimp; rw [add_tsub_cancel_left])
          rw [univAlpha_eq_of_stage hpos hst hk_lt, hfin]
          have h2 : ∀ x : ℝ, ((2 : ℝ) ^ (x / 2)) ^ 2 = (2 : ℝ) ^ x := fun x ↦ by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; congr 1; ring
          rw [mul_pow, mul_pow, h2 (-(n : ℝ)), h2 (-(cumP (n - 1) : ℝ))])
    rw [hbij]; simp_rw [← Finset.mul_sum, (buildDyadicOscBlock n).normSq]
    simp only [mul_one, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hpow1 : ((2 ^ cumP (n - 1) : ℕ) : ℝ) * (2 : ℝ) ^ (-(cumP (n - 1) : ℝ)) = 1 := by
      push_cast
      rw [← Real.rpow_natCast, ← Real.rpow_add (by norm_num), add_neg_cancel, Real.rpow_zero]
    rw [mul_assoc, mul_comm ((2 : ℝ) ^ (-(cumP (n - 1) : ℝ))), hpow1, mul_one,
      Real.rpow_neg (by norm_num), Real.rpow_natCast, one_div, inv_pow]
  have hgeom_block : ∀ K : ℕ, ∑ idx ∈ Finset.Ico 1 (stageOffset K), univAlpha idx ^ 2 =
      1 - (1 / 2 : ℝ) ^ K := by
    intro K; induction K with
    | zero => simp [stageOffset]
    | succ k ihk =>
      have hs : Finset.Ico 1 (stageOffset (k + 1)) =
          Finset.Ico 1 (stageOffset k) ∪ Finset.Ico (stageOffset k) (stageOffset (k + 1)) :=
        (Finset.Ico_union_Ico_eq_Ico
          (by simpa [stageOffset] using stageOffset_strictMono.monotone (Nat.zero_le k))
          (stageOffset_strictMono.monotone (Nat.le_succ k))).symm
      rw [hs, Finset.sum_union (Finset.Ico_disjoint_Ico_consecutive _ _ _), ihk,
        show ∑ idx ∈ Finset.Ico (stageOffset k) (stageOffset (k + 1)), univAlpha idx ^ 2 =
          (1 / 2 : ℝ) ^ (k + 1) by simpa using hα_stage (k + 1) (by omega)]; ring
  have hN_lt_off : ∀ N : ℕ, N < stageOffset N := fun N ↦ Nat.rec (by simp [stageOffset])
    (fun n ih ↦ by have := stageOffset_strictMono (Nat.lt_succ_self n); omega) N
  have hrange_off : ∀ K : ℕ, ∑ idx ∈ Finset.range (stageOffset K), univAlpha idx ^ 2 =
      1 - (1 / 2 : ℝ) ^ K := fun K ↦ by
    rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (by have := hN_lt_off K; omega),
      hgeom_block K]; simp [univAlpha]
  have hα_summable : Summable (fun idx ↦ univAlpha idx ^ 2) :=
    summable_of_sum_range_le (c := 1) (fun _ ↦ sq_nonneg _) fun N ↦
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (le_of_lt (hN_lt_off N)))
        fun _ _ _ ↦ sq_nonneg _).trans
        (by rw [hrange_off]; linarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) N])
  have hlim_off : Tendsto (fun K : ℕ ↦ ∑ idx ∈ Finset.range (stageOffset K), univAlpha idx ^ 2)
      atTop (nhds 1) := by
    simp_rw [hrange_off]; simpa using tendsto_const_nhds.sub
      (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num))
  have hα_tsum : ∑' idx : ℕ, univAlpha idx ^ 2 = 1 := tendsto_nhds_unique
    ((hα_summable.hasSum.tendsto_sum_nat).comp stageOffset_strictMono.tendsto_atTop) hlim_off
  let sPart : ℕ → Lp ℝ 2 μ := fun N ↦ ∑ idx ∈ Finset.range N, univAlpha idx • e idx
  have hsPart_normSq : ∀ s : Finset ℕ, ‖∑ idx ∈ s, univAlpha idx • e idx‖ ^ 2 =
      ∑ idx ∈ s, univAlpha idx ^ 2 := fun s ↦ by
    rw [← real_inner_self_eq_norm_sq, sum_inner]
    refine Finset.sum_congr rfl fun j hj ↦ ?_; rw [inner_sum, Finset.sum_eq_single j]
    · by_cases hj1 : 1 ≤ j
      · rw [inner_smul_left, inner_smul_right, he_inner j hj1 j hj1]; simp [sq]
      · simp [univAlpha, hj1]
    · intro l _ hlj; rw [inner_smul_left, inner_smul_right]; simp only [conj_trivial]
      by_cases hj1 : 1 ≤ j <;> by_cases hl1 : 1 ≤ l <;>
        simp [he_inner, univAlpha, hj1, hl1, hlj.symm]
    · intro h; exact absurd hj h
  have hsPart_cauchy : CauchySeq sPart := by
    rw [Metric.cauchySeq_iff]; intro ε hε
    obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp (hα_summable.hasSum.tendsto_sum_nat)
      (ε ^ 2 / 2) (half_pos (sq_pos_of_pos hε))
    refine ⟨N₀, fun m hm n hn ↦ ?_⟩
    wlog hmn : m ≤ n generalizing m n
    · rw [dist_comm]; exact this n hn m hm (le_of_not_ge hmn)
    rw [dist_eq_norm, norm_sub_rev, ← sq_lt_sq₀ (norm_nonneg _) hε.le]
    have hico : ∀ {G : Type} [AddCommGroup G] (f : ℕ → G),
        ∑ idx ∈ Finset.range n, f idx - ∑ idx ∈ Finset.range m, f idx =
          ∑ idx ∈ Finset.Ico m n, f idx := fun f ↦ by
      rw [Finset.range_eq_Ico, Finset.range_eq_Ico,
        ← Finset.sum_Ico_consecutive _ (Nat.zero_le m) hmn, add_sub_cancel_left]
    dsimp only [sPart]
    rw [hico (fun idx ↦ univAlpha idx • e idx), hsPart_normSq, ← hico (fun idx ↦ univAlpha idx ^ 2)]
    have h1 := hN₀ n hn; have h2 := hN₀ m hm
    rw [Real.dist_eq] at h1; rw [Real.dist_eq, abs_sub_comm] at h2
    have htri := abs_sub_le (∑ idx ∈ Finset.range n, univAlpha idx ^ 2) (∑' idx, univAlpha idx ^ 2)
      (∑ idx ∈ Finset.range m, univAlpha idx ^ 2)
    have habs : |∑ idx ∈ Finset.range n, univAlpha idx ^ 2 -
          ∑ idx ∈ Finset.range m, univAlpha idx ^ 2| =
        ∑ idx ∈ Finset.range n, univAlpha idx ^ 2 - ∑ idx ∈ Finset.range m, univAlpha idx ^ 2 :=
      abs_of_nonneg (by rw [hico]; exact Finset.sum_nonneg fun idx _ ↦ sq_nonneg (univAlpha idx))
    linarith
  obtain ⟨w, hw_lim⟩ := cauchySeq_tendsto_of_complete hsPart_cauchy
  have hw_norm : ‖w‖ = 1 := by
    have h1 : Tendsto (fun N ↦ ‖sPart N‖ ^ 2) atTop (nhds (‖w‖ ^ 2)) := hw_lim.norm.pow 2
    simp_rw [sPart, hsPart_normSq] at h1
    have hsq : ‖w‖ ^ 2 = 1 := tendsto_nhds_unique h1 (hα_tsum ▸ hα_summable.hasSum.tendsto_sum_nat)
    nlinarith [norm_nonneg w]
  have hw_inner : ∀ k ≥ 1, ⟪w, e k⟫ = univAlpha k := fun k hk ↦ by
    have h2 : ∀ᶠ N in atTop, ⟪sPart N, e k⟫ = univAlpha k :=
      eventually_atTop.mpr ⟨k + 1, fun N _ ↦ by
        dsimp [sPart]; rw [sum_inner, Finset.sum_eq_single k]
        · rw [inner_smul_left, he_inner k hk k hk]; simp
        · intro j _ hjk; rw [inner_smul_left]; simp only [conj_trivial]
          by_cases hj1 : 1 ≤ j
          · simp [he_inner j hj1 k hk, hjk]
          · simp [univAlpha, hj1]
        · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h⟩
    exact tendsto_nhds_unique (hw_lim.inner tendsto_const_nhds)
      (tendsto_const_nhds.congr' (h2.mono fun _ h ↦ h.symm))
  have hgood_osc : ∀ n ≥ 1, ∀ x ∈ univGoodSet n,
      ∃ N₁ N₂, N₁ ≤ N₂ ∧ (1 / 16 : ℝ) * (2 : ℝ) ^ (n : ℝ) ≤
        |(∑ k ∈ Finset.Icc 1 N₂, univAlpha k * univPsi k x) -
          (∑ k ∈ Finset.Icc 1 N₁, univAlpha k * univPsi k x)| := by
    intro n hn x hx; simp only [univGoodSet, Set.mem_iUnion] at hx; rcases hx with ⟨p, q, hqS, hxq⟩
    have hPn : cumP n = cumP (n - 1) + stageR n := by cases n with | zero => omega | succ m => rfl
    have hx_sub : (2 : ℝ) ^ cumP (n - 1) * x - (p.val : ℝ) ∈ dyadicIco (stageR n) q.val := by
      rw [dyadicIco_rescale_iff, ← hPn]; exact hxq
    obtain ⟨m, hm_le, hm_osc⟩ := (buildDyadicOscBlock n).osc q hqS _ hx_sub
    let base := stageOffset (n - 1) + p.val * stageK n
    have hbase_pos : 1 ≤ base := by
      have := stageOffset_strictMono.monotone (Nat.zero_le (n - 1))
      simp [stageOffset] at this; omega
    refine ⟨base - 1, base - 1 + m, Nat.le_add_right _ _, ?_⟩
    have hdiff_sum : (∑ k ∈ Finset.Icc 1 (base - 1 + m), univAlpha k * univPsi k x) -
          (∑ k ∈ Finset.Icc 1 (base - 1), univAlpha k * univPsi k x) =
        ∑ k ∈ Finset.univ.filter (fun k : Fin (stageK n) ↦ k.val < m),
          (2 : ℝ) ^ (-(n : ℝ) / 2) * ((buildDyadicOscBlock n).β k *
            (buildDyadicOscBlock n).g k ((2 : ℝ) ^ cumP (n - 1) * x - (p.val : ℝ))) := by
      have hs : Finset.Icc 1 (base - 1 + m) =
          Finset.Icc 1 (base - 1) ∪ Finset.Ico base (base + m) := by
        ext z; simp only [Finset.mem_Icc, Finset.mem_Ico, Finset.mem_union]; omega
      rw [hs, Finset.sum_union (Finset.disjoint_left.mpr fun z hz1 hz2 ↦ by
        simp only [Finset.mem_Icc, Finset.mem_Ico] at hz1 hz2; omega),
        add_sub_cancel_left, Finset.sum_Ico_eq_sum_range, add_tsub_cancel_left]
      refine Finset.sum_bij (fun (r : ℕ) (hr : r ∈ Finset.range m) ↦
          (⟨r, lt_of_lt_of_le (Finset.mem_range.mp hr) hm_le⟩ : Fin (stageK n)))
        (fun r hr ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hr⟩)
        (fun _ _ _ _ h ↦ congr_arg Fin.val h)
        (fun k hk ↦ ⟨k.val, Finset.mem_range.mpr (Finset.mem_filter.mp hk).2, Fin.ext rfl⟩)
        (fun r hr ↦ by
          have hr_lt : r < stageK n := lt_of_lt_of_le (Finset.mem_range.mp hr) hm_le
          have hoff : stageOffset n = stageOffset (n - 1) + stageSize n := by
            cases n with | zero => omega | succ l => rfl
          have hidx_pos : 1 ≤ base + r := by omega
          have hmul_lt : p.val * stageK n + r < stageSize n := by
            have : (p.val + 1) * stageK n ≤ 2 ^ cumP (n - 1) * stageK n :=
              Nat.mul_le_mul_right _ p.isLt
            dsimp [stageSize]; nlinarith
          have hst : stageOf (base + r) = n :=
            stageOf_eq (by dsimp [base]; omega) (by rw [hoff]; dsimp [base]; omega)
          have hrel : base + r - stageOffset (n - 1) = p.val * stageK n + r := by
            dsimp [base]; omega
          have hp_eq : (base + r - stageOffset (n - 1)) / stageK n = p.val := by
            rw [hrel, mul_comm p.val, Nat.mul_add_div (by dsimp [stageK]; positivity),
              Nat.div_eq_of_lt hr_lt, add_zero]
          have hk_eq : (base + r - stageOffset (n - 1)) % stageK n = r := by
            rw [hrel, mul_comm p.val, Nat.mul_add_mod, Nat.mod_eq_of_lt hr_lt]
          have hk_mod : (base + r - stageOffset (n - 1)) % stageK n < stageK n :=
            Nat.mod_lt _ (by dsimp [stageK]; positivity)
          rw [univAlpha_eq_of_stage hidx_pos hst hk_mod,
            univPsi_eq_of_stage hidx_pos hst x hk_mod]
          simp only [hp_eq, hk_eq]
          have hpow :
              (2 : ℝ) ^ (-(cumP (n - 1) : ℝ) / 2) * (2 : ℝ) ^ ((cumP (n - 1) : ℝ) / 2) = 1 := by
            rw [← Real.rpow_add (by norm_num), neg_div, neg_add_cancel, Real.rpow_zero]
          have hring : (2 : ℝ) ^ (-(n : ℝ) / 2) * (2 : ℝ) ^ (-(cumP (n - 1) : ℝ) / 2) *
                (buildDyadicOscBlock n).β ⟨r, hr_lt⟩ *
                ((2 : ℝ) ^ ((cumP (n - 1) : ℝ) / 2) *
                  (buildDyadicOscBlock n).g ⟨r, hr_lt⟩
                    ((2 : ℝ) ^ cumP (n - 1) * x - (p.val : ℝ))) =
              (2 : ℝ) ^ (-(n : ℝ) / 2) *
                (((2 : ℝ) ^ (-(cumP (n - 1) : ℝ) / 2) * (2 : ℝ) ^ ((cumP (n - 1) : ℝ) / 2)) *
                  ((buildDyadicOscBlock n).β ⟨r, hr_lt⟩ *
                    (buildDyadicOscBlock n).g ⟨r, hr_lt⟩
                      ((2 : ℝ) ^ cumP (n - 1) * x - (p.val : ℝ)))) := by ring
          rw [hring, hpow, one_mul])
    rw [hdiff_sum, ← Finset.mul_sum, abs_mul, abs_of_nonneg (Real.rpow_nonneg (by norm_num) _)]
    have hgrowth : (2 : ℝ) ^ (n : ℝ) ≤ (2 : ℝ) ^ (-(n : ℝ) / 2) * (2 : ℝ) ^ (2 * n) := by
      rw [← Real.rpow_natCast (2 : ℝ) (2 * n), ← Real.rpow_add (by norm_num)]
      refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
      push_cast; linarith [show (1 : ℝ) ≤ (n : ℝ) by exact_mod_cast hn]
    have hstep := mul_le_mul_of_nonneg_left hm_osc
      (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) (-(n : ℝ) / 2))
    have hstep2 := mul_le_mul_of_nonneg_left hgrowth (by positivity : (0 : ℝ) ≤ 1 / 16)
    linarith
  have hae_div : ∀ᵐ x ∂μ,
      ¬ BddAbove (Set.range (fun N : ℕ ↦ |∑ k ∈ Finset.Icc 1 N, univAlpha k * univPsi k x|)) := by
    have hnull : μ (⋃ a ≥ 1, ⋂ n ≥ a, (univGoodSet n)ᶜ) = 0 := by
      refine measure_iUnion_null fun a ↦ measure_iUnion_null fun ha ↦ ?_
      rw [Measure.restrict_apply' measurableSet_Ioc]
      have htend0 :
          Tendsto (fun k : ℕ ↦ ENNReal.ofReal ((31 / 32 : ℝ) ^ (k + 1))) atTop (nhds 0) := by
        rw [← ENNReal.ofReal_zero]
        exact ENNReal.tendsto_ofReal ((tendsto_pow_atTop_nhds_zero_of_lt_one
          (r := (31 / 32 : ℝ)) (by norm_num) (by norm_num)).comp (tendsto_add_atTop_nat 1))
      refine le_antisymm (le_of_tendsto_of_tendsto' tendsto_const_nhds htend0 fun k ↦ ?_) bot_le
      have hsub : (⋂ n ≥ a, (univGoodSet n)ᶜ) ∩ Set.Ioc (0 : ℝ) 1 ⊆
          (Set.Ico (0 : ℝ) 1 ∩ ⋂ n ∈ Finset.Icc a (a + k), (univGoodSet n)ᶜ) ∪ {(1 : ℝ)} :=
        fun x hx ↦ by
          by_cases hx1 : x = 1
          · exact Or.inr (Set.mem_singleton_iff.mpr hx1)
          · exact Or.inl ⟨⟨hx.2.1.le, lt_of_le_of_ne hx.2.2 hx1⟩,
              Set.mem_iInter.mpr fun n ↦ Set.mem_iInter.mpr fun hn ↦
                Set.mem_iInter.mp (Set.mem_iInter.mp hx.1 n) (Finset.mem_Icc.mp hn).1⟩
      calc volume ((⋂ n ≥ a, (univGoodSet n)ᶜ) ∩ Set.Ioc (0 : ℝ) 1)
          ≤ volume ((Set.Ico (0 : ℝ) 1 ∩ ⋂ n ∈ Finset.Icc a (a + k), (univGoodSet n)ᶜ) ∪
              {(1 : ℝ)}) := measure_mono hsub
        _ ≤ volume (Set.Ico (0 : ℝ) 1 ∩ ⋂ n ∈ Finset.Icc a (a + k), (univGoodSet n)ᶜ) +
              volume {(1 : ℝ)} := measure_union_le _ _
        _ ≤ ENNReal.ofReal ((31 / 32 : ℝ) ^ (k + 1)) := by
            rw [measure_singleton, add_zero]
            simpa [show a + k + 1 - a = k + 1 by omega] using
              volume_avoid_univGoodSet_le ha (by omega : a ≤ a + k)
    rw [ae_iff]; refine measure_mono_null (fun x hx ↦ ?_) hnull
    push Not at hx; rcases hx with ⟨M, hM⟩
    simp only [Set.mem_compl_iff, Set.mem_iUnion, Set.mem_iInter]
    obtain ⟨n₀, hn₀⟩ := exists_nat_gt (32 * (|M| + 1))
    let n := max 1 n₀; have hn1 : 1 ≤ n := le_max_left 1 n₀
    by_contra hnot; push Not at hnot; obtain ⟨m, hm_ge, hm_in⟩ := hnot n hn1
    obtain ⟨N₁, N₂, _, hosc⟩ := hgood_osc m (le_trans hn1 hm_ge) x hm_in
    have hb1 := hM (Set.mem_range_self N₁); have hb2 := hM (Set.mem_range_self N₂)
    have htri := abs_sub (∑ k ∈ Finset.Icc 1 N₂, univAlpha k * univPsi k x)
      (∑ k ∈ Finset.Icc 1 N₁, univAlpha k * univPsi k x)
    have hpow_ge : (m : ℝ) ≤ (2 : ℝ) ^ (m : ℝ) := by
      rw [Real.rpow_natCast (2 : ℝ) m]; exact_mod_cast le_of_lt Nat.lt_two_pow_self
    have hm_ge' : (n : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr hm_ge
    have hn_ge : (n₀ : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr (le_max_right 1 n₀)
    have hM_le : M ≤ |M| := le_abs_self M; linarith
  refine ⟨univPsi, univAlpha, w, univPsi_memLp, univPsi_orthonormal, hw_norm, ?_, hae_div⟩
  intro k hk hmem; rw [← hw_inner k hk]; congr 1
  dsimp [e]; simp only [hk, ↓reduceDIte]

/-! ### 3. Unitary Householder Reflection and Banach's Divergence Theorems -/

private def householderReflect {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (u z : E) : E := z - (2 * ⟪u, z⟫ / ‖u‖ ^ 2) • u

private lemma inner_householderReflect {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (u y z : E) : ⟪householderReflect u y, householderReflect u z⟫ = ⟪y, z⟫ := by
  by_cases hu : u = 0
  · simp [householderReflect, hu]
  · have hun : ‖u‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hu)
    dsimp [householderReflect]; rw [inner_sub_left, inner_sub_right, inner_sub_right,
      inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right,
      real_inner_comm u y, real_inner_self_eq_norm_sq]
    simp only [conj_trivial]; field_simp [hun]; ring

private lemma householderReflect_sub_apply {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {w e₀ : E} (hw : ‖w‖ = 1) (he₀ : ‖e₀‖ = 1) :
    householderReflect (w - e₀) w = e₀ := by
  by_cases hwe : w = e₀
  · subst hwe; simp [householderReflect]
  · have hun : ‖w - e₀‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hwe))
    have hnorm_sq : ‖w - e₀‖ ^ 2 = 2 * (1 - ⟪w, e₀⟫) := by
      rw [← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right, inner_sub_right,
        real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, real_inner_comm e₀ w, hw, he₀]; ring
    have hinner_w : ⟪w - e₀, w⟫ = 1 - ⟪w, e₀⟫ := by
      rw [inner_sub_left, real_inner_self_eq_norm_sq, real_inner_comm e₀ w, hw]; ring
    have h1 : 1 - ⟪w, e₀⟫ ≠ 0 := fun h ↦ hun (by rw [hnorm_sq, h, mul_zero])
    have hcoeff : 2 * ⟪w - e₀, w⟫ / ‖w - e₀‖ ^ 2 = 1 := by rw [hinner_w, hnorm_sq]; field_simp [h1]
    simp [householderReflect, hcoeff]

private lemma bessel_Icc_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {eLp : ℕ → E} {N : ℕ}
    (horth : ∀ j ∈ Finset.Icc 1 N, ∀ k ∈ Finset.Icc 1 N, ⟪eLp j, eLp k⟫ = if j = k then 1 else 0)
    (z : E) : ∑ k ∈ Finset.Icc 1 N, ⟪z, eLp k⟫ ^ 2 ≤ ‖z‖ ^ 2 := by
  have hnonneg : 0 ≤ ‖z - ∑ k ∈ Finset.Icc 1 N, ⟪z, eLp k⟫ • eLp k‖ ^ 2 := sq_nonneg _
  rw [← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right, inner_sub_right,
    sum_inner, sum_inner, inner_sum, real_inner_self_eq_norm_sq z] at hnonneg
  have hcross1 : ∑ k ∈ Finset.Icc 1 N, ⟪⟪z, eLp k⟫ • eLp k, z⟫ =
      ∑ k ∈ Finset.Icc 1 N, ⟪z, eLp k⟫ ^ 2 :=
    Finset.sum_congr rfl fun k _ ↦ by rw [inner_smul_left, real_inner_comm]; simp [sq]
  have hcross2 : ∑ k ∈ Finset.Icc 1 N, ⟪z, ⟪z, eLp k⟫ • eLp k⟫ =
      ∑ k ∈ Finset.Icc 1 N, ⟪z, eLp k⟫ ^ 2 :=
    Finset.sum_congr rfl fun k _ ↦ by rw [inner_smul_right]; simp [sq]
  have hdiag : ∑ k ∈ Finset.Icc 1 N,
        ⟪⟪z, eLp k⟫ • eLp k, ∑ j ∈ Finset.Icc 1 N, ⟪z, eLp j⟫ • eLp j⟫ =
      ∑ k ∈ Finset.Icc 1 N, ⟪z, eLp k⟫ ^ 2 := by
    refine Finset.sum_congr rfl fun k hk ↦ ?_; rw [inner_sum, Finset.sum_eq_single k]
    · rw [inner_smul_left, inner_smul_right, horth k hk k hk]; simp [sq]
    · intro j hj hjk; rw [inner_smul_left, inner_smul_right, horth k hk j hj]; simp [hjk.symm]
    · intro h; exact absurd hk h
  linarith

/-- **Banach's theorem (1932)**: for every non-zero function `f ∈ L²(0, 1)`, there exists an
orthonormal system `(φ_k)_{k ≥ 1}` in `L²(0, 1)` whose Fourier partial sums with respect to `f`
have unbounded partial sums almost everywhere on `(0, 1]`. -/
theorem exists_orthonormal_limsup_fourierPartialSum_eq_top
    {f : ℝ → ℝ} (hf_mem : MemLp f 2 (volume.restrict (Set.Ioc (0 : ℝ) 1)))
    (hf_nonzero : (∫ x in (0 : ℝ)..1, f x ^ 2) ≠ 0) :
    ∃ φ : ℕ → ℝ → ℝ,
      (∀ k ≥ 1, MemLp (φ k) 2 (volume.restrict (Set.Ioc (0 : ℝ) 1))) ∧
      (∀ j ≥ 1, ∀ k ≥ 1, ∫ x in (0 : ℝ)..1, φ j x * φ k x = if j = k then 1 else 0) ∧
      (∀ᵐ x ∂(volume.restrict (Set.Ioc (0 : ℝ) 1)),
        ¬ BddAbove (Set.range (fun N : ℕ ↦
          |∑ k ∈ Finset.Icc 1 N, (∫ t in (0 : ℝ)..1, f t * φ k t) * φ k x|))) := by
  let μ := volume.restrict (Set.Ioc (0 : ℝ) 1); let fLp : Lp ℝ 2 μ := hf_mem.toLp f
  obtain ⟨ψ, α, w, hψ_mem, hψ_orth, hw_norm, hw_inner, hψ_div⟩ :=
    exists_orthonormal_unbounded_l2_series
  have hfLp_ne : fLp ≠ 0 := fun h0 ↦ hf_nonzero (by
    have hsq : ∫ x in (0 : ℝ)..1, f x ^ 2 = ⟪fLp, fLp⟫ := by
      simp_rw [sq]; exact (inner_toLp_eq_intervalIntegral hf_mem hf_mem).symm
    rw [hsq, h0, inner_zero_left])
  have hfnorm_pos : 0 < ‖fLp‖ := norm_pos_iff.mpr hfLp_ne; let e₀ : Lp ℝ 2 μ := (‖fLp‖⁻¹) • fLp
  have he₀_norm : ‖e₀‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
      inv_mul_cancel₀ (ne_of_gt hfnorm_pos)]
  let u : Lp ℝ 2 μ := w - e₀; let uFun : ℝ → ℝ := (u : ℝ → ℝ)
  let c : ℕ → ℝ := fun k ↦ if h : 1 ≤ k then 2 * ⟪u, (hψ_mem k h).toLp (ψ k)⟫ / ‖u‖ ^ 2 else 0
  let φ : ℕ → ℝ → ℝ := fun k x ↦ ψ k x - c k * uFun x
  have hφ_mem : ∀ k ≥ 1, MemLp (φ k) 2 μ := fun k hk ↦ (hψ_mem k hk).sub ((Lp.memLp u).const_mul _)
  have hφ_toLp : ∀ (k : ℕ) (hk : 1 ≤ k),
      (hφ_mem k hk).toLp (φ k) = householderReflect u ((hψ_mem k hk).toLp (ψ k)) := fun k hk ↦ by
    apply Lp.ext; have hck : c k = 2 * ⟪u, (hψ_mem k hk).toLp (ψ k)⟫ / ‖u‖ ^ 2 := by simp [c, hk]
    filter_upwards [(hφ_mem k hk).coeFn_toLp, (hψ_mem k hk).coeFn_toLp,
      Lp.coeFn_sub ((hψ_mem k hk).toLp (ψ k)) (c k • u), Lp.coeFn_smul (c k) u]
      with x hx1 hx2 hx3 hx4
    unfold householderReflect; rw [← hck, hx1, hx3]; dsimp [Pi.sub_apply]; rw [hx2, hx4]
    simp only [Pi.smul_apply, smul_eq_mul, φ, uFun]
  have hφ_orth : ∀ j ≥ 1, ∀ k ≥ 1,
      ∫ x in (0 : ℝ)..1, φ j x * φ k x = if j = k then 1 else 0 := fun j hj k hk ↦ by
    rw [← inner_toLp_eq_intervalIntegral (hφ_mem j hj) (hφ_mem k hk),
      hφ_toLp j hj, hφ_toLp k hk, inner_householderReflect,
      inner_toLp_eq_intervalIntegral (hψ_mem j hj) (hψ_mem k hk), hψ_orth j hj k hk]
  have hcoeff : ∀ k ≥ 1, ∫ t in (0 : ℝ)..1, f t * φ k t = ‖fLp‖ * α k := fun k hk ↦ by
    have hf_eq : fLp = ‖fLp‖ • householderReflect (w - e₀) w := by
      rw [householderReflect_sub_apply hw_norm he₀_norm, smul_smul,
        mul_inv_cancel₀ (ne_of_gt hfnorm_pos), one_smul]
    rw [← inner_toLp_eq_intervalIntegral hf_mem (hφ_mem k hk), hφ_toLp k hk]
    change ⟪fLp, _⟫ = ‖fLp‖ * α k; conv_lhs => rw [hf_eq]
    rw [inner_smul_left, inner_householderReflect]; simp [hw_inner k hk (hψ_mem k hk)]
  let Ccorr : ℝ := if ‖u‖ = 0 then 0 else 2 / ‖u‖
  have hbessel : ∀ N : ℕ, |∑ k ∈ Finset.Icc 1 N, α k * c k| ≤ Ccorr := fun N ↦ by
    by_cases hu : u = 0
    · simp [c, hu, Ccorr]
    · have hun : 0 < ‖u‖ := norm_pos_iff.mpr hu; simp only [Ccorr, ne_of_gt hun, ↓reduceIte]
      let eLp : ℕ → Lp ℝ 2 μ := fun k ↦ if h : 1 ≤ k then (hψ_mem k h).toLp (ψ k) else 0
      have he_orth : ∀ j ∈ Finset.Icc 1 N, ∀ k ∈ Finset.Icc 1 N,
          ⟪eLp j, eLp k⟫ = if j = k then 1 else 0 := fun j hj k hk ↦ by
        have hj1 := (Finset.mem_Icc.mp hj).1; have hk1 := (Finset.mem_Icc.mp hk).1
        simp only [eLp, hj1, hk1, ↓reduceDIte]
        rw [inner_toLp_eq_intervalIntegral (hψ_mem j hj1) (hψ_mem k hk1), hψ_orth j hj1 k hk1]
      have hα_sq : ∑ k ∈ Finset.Icc 1 N, α k ^ 2 ≤ 1 := by
        rw [show ∑ k ∈ Finset.Icc 1 N, α k ^ 2 = ∑ k ∈ Finset.Icc 1 N, ⟪w, eLp k⟫ ^ 2 from
          Finset.sum_congr rfl fun k hk ↦ by
            have hk1 := (Finset.mem_Icc.mp hk).1; simp [eLp, hk1, hw_inner k hk1 (hψ_mem k hk1)]]
        simpa [hw_norm] using bessel_Icc_le he_orth w
      have hu_sq : ∑ k ∈ Finset.Icc 1 N, ⟪u, eLp k⟫ ^ 2 ≤ ‖u‖ ^ 2 := bessel_Icc_le he_orth u
      have hcs_fin : |∑ k ∈ Finset.Icc 1 N, α k * ⟪u, eLp k⟫| ≤ ‖u‖ := by
        have hsq_id : ∀ s : ℝ, 0 ≤ ‖u‖ ^ 2 * ∑ k ∈ Finset.Icc 1 N, α k ^ 2 +
            2 * s * ‖u‖ * ∑ k ∈ Finset.Icc 1 N, α k * ⟪u, eLp k⟫ +
            s ^ 2 * ∑ k ∈ Finset.Icc 1 N, ⟪u, eLp k⟫ ^ 2 := fun s ↦ by
          have hnn : 0 ≤ ∑ k ∈ Finset.Icc 1 N, (‖u‖ * α k + s * ⟪u, eLp k⟫) ^ 2 :=
            Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
          have hexp : ∑ k ∈ Finset.Icc 1 N, (‖u‖ * α k + s * ⟪u, eLp k⟫) ^ 2 =
              ‖u‖ ^ 2 * ∑ k ∈ Finset.Icc 1 N, α k ^ 2 +
                2 * s * ‖u‖ * ∑ k ∈ Finset.Icc 1 N, α k * ⟪u, eLp k⟫ +
                s ^ 2 * ∑ k ∈ Finset.Icc 1 N, ⟪u, eLp k⟫ ^ 2 := by
            simp_rw [add_sq, Finset.sum_add_distrib, mul_pow, ← Finset.mul_sum]
            congr 1; congr 1; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
          linarith
        have hm := hsq_id (-1); have hp := hsq_id 1
        rw [abs_le]; constructor <;> nlinarith [sq_nonneg ‖u‖]
      have hfactor : ∑ k ∈ Finset.Icc 1 N, α k * c k =
          (2 / ‖u‖ ^ 2) * ∑ k ∈ Finset.Icc 1 N, α k * ⟪u, eLp k⟫ := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k hk ↦ ?_
        have hk1 := (Finset.mem_Icc.mp hk).1; simp only [c, eLp, hk1, ↓reduceDIte]; ring
      rw [hfactor, abs_mul, abs_of_pos (div_pos (by norm_num) (sq_pos_of_pos hun))]
      calc (2 / ‖u‖ ^ 2) * |∑ k ∈ Finset.Icc 1 N, α k * ⟪u, eLp k⟫|
          ≤ (2 / ‖u‖ ^ 2) * ‖u‖ := mul_le_mul_of_nonneg_left hcs_fin (by positivity)
        _ = 2 / ‖u‖ := by field_simp [ne_of_gt hun]
  refine ⟨φ, hφ_mem, hφ_orth, ?_⟩
  filter_upwards [hψ_div] with x hx_unbdd; rintro ⟨M, hM⟩; apply hx_unbdd
  refine ⟨(|M| + 1) / ‖fLp‖ + Ccorr * |uFun x|, fun y hy ↦ ?_⟩; rcases hy with ⟨N, rfl⟩
  have hsum_id : ∑ k ∈ Finset.Icc 1 N, (∫ t in (0 : ℝ)..1, f t * φ k t) * φ k x =
      ‖fLp‖ * (∑ k ∈ Finset.Icc 1 N, α k * ψ k x - (∑ k ∈ Finset.Icc 1 N, α k * c k) * uFun x) := by
    have hsm : (∑ k ∈ Finset.Icc 1 N, α k * c k) * uFun x =
        ∑ k ∈ Finset.Icc 1 N, (α k * c k) * uFun x := Finset.sum_mul (R := ℝ) _ _ _
    symm
    rw [mul_sub, Finset.mul_sum (R := ℝ), hsm, Finset.mul_sum (R := ℝ),
      ← Finset.sum_sub_distrib (G := ℝ)]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [hcoeff k (Finset.mem_Icc.mp hk).1]; dsimp [φ]; ring
  have hM_N := hM (Set.mem_range_self N); rw [hsum_id, abs_mul, abs_of_pos hfnorm_pos] at hM_N
  have hcorr_le : |(∑ k ∈ Finset.Icc 1 N, α k * c k) * uFun x| ≤ Ccorr * |uFun x| := by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_right (hbessel N) (abs_nonneg _)
  have htri := abs_add_le
    (∑ k ∈ Finset.Icc 1 N, α k * ψ k x - (∑ k ∈ Finset.Icc 1 N, α k * c k) * uFun x)
    ((∑ k ∈ Finset.Icc 1 N, α k * c k) * uFun x)
  rw [sub_add_cancel] at htri
  have hdiv_le : |∑ k ∈ Finset.Icc 1 N, α k * ψ k x - (∑ k ∈ Finset.Icc 1 N, α k * c k) * uFun x| ≤
      (|M| + 1) / ‖fLp‖ := by rw [le_div_iff₀ hfnorm_pos, mul_comm]; linarith [le_abs_self M]
  linarith

/-- `EReal` `Filter.limsup` formulation of Banach's almost-everywhere divergence theorem for
general orthonormal systems on `(0, 1]`. -/
theorem exists_orthonormal_ereal_limsup_fourierPartialSum_eq_top
    {f : ℝ → ℝ} (hf_mem : MemLp f 2 (volume.restrict (Set.Ioc (0 : ℝ) 1)))
    (hf_nonzero : (∫ x in (0 : ℝ)..1, f x ^ 2) ≠ 0) :
    ∃ φ : ℕ → ℝ → ℝ,
      (∀ k ≥ 1, MemLp (φ k) 2 (volume.restrict (Set.Ioc (0 : ℝ) 1))) ∧
      (∀ j ≥ 1, ∀ k ≥ 1, ∫ x in (0 : ℝ)..1, φ j x * φ k x = if j = k then 1 else 0) ∧
      (∀ᵐ x ∂(volume.restrict (Set.Ioc (0 : ℝ) 1)),
        Filter.limsup (fun N : ℕ ↦
          ((|∑ k ∈ Finset.Icc 1 N, (∫ t in (0 : ℝ)..1, f t * φ k t) * φ k x| : ℝ) : EReal))
          Filter.atTop = ⊤) := by
  obtain ⟨φ, hφ_mem, hφ_orth, hφ_div⟩ :=
    exists_orthonormal_limsup_fourierPartialSum_eq_top hf_mem hf_nonzero
  refine ⟨φ, hφ_mem, hφ_orth, ?_⟩; filter_upwards [hφ_div] with x hx
  let g : ℕ → ℝ := fun N ↦ |∑ k ∈ Finset.Icc 1 N, (∫ t in (0 : ℝ)..1, f t * φ k t) * φ k x|
  change Filter.limsup (fun N : ℕ ↦ (g N : EReal)) Filter.atTop = ⊤
  by_contra htop; set L := Filter.limsup (fun N : ℕ ↦ (g N : EReal)) Filter.atTop
  have hne_bot : L ≠ ⊥ := ne_of_gt (lt_of_lt_of_le (EReal.bot_lt_coe 0)
    (le_limsup_of_frequently_le
      (Filter.Frequently.of_forall fun _ ↦ EReal.coe_nonneg.mpr (abs_nonneg _))))
  have hlt : L < ((L.toReal + 1 : ℝ) : EReal) := by
    conv_lhs => rw [← EReal.coe_toReal htop hne_bot]
    exact EReal.coe_lt_coe_iff.mpr (lt_add_one _)
  obtain ⟨n, hn⟩ := Filter.eventually_atTop.mp (eventually_lt_of_limsup_lt hlt)
  apply hx; let S : Finset ℝ := (Finset.range (n + 1)).image g
  refine ⟨max (L.toReal + 1)
    (S.sup' ⟨_, Finset.mem_image_of_mem g (Finset.mem_range.mpr (Nat.zero_lt_succ n))⟩ id), ?_⟩
  rintro _ ⟨N, rfl⟩; change g N ≤ _; by_cases hNn : n ≤ N
  · exact le_trans (le_of_lt (EReal.coe_lt_coe_iff.mp (hn N hNn))) (le_max_left _ _)
  · exact le_trans (Finset.le_sup' (f := id)
      (Finset.mem_image_of_mem g (Finset.mem_range.mpr (by omega)))) (le_max_right _ _)
end MeasureTheory
