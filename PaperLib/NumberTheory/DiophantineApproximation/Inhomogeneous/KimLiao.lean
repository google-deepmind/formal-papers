/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chunqing Liu, Chuyu Liu
-/
module

public import PaperLib.NumberTheory.DiophantineApproximation.Inhomogeneous.UniformRotation
import Mathlib.NumberTheory.Transcendental.Liouville.Residual
import PaperLib.NumberTheory.DiophantineApproximation.Inhomogeneous.KimLiao.Scales
import TauCeti.NumberTheory.DiophantineApproximation.ContinuedFractions.Basic
import TauCeti.MeasureTheory.Measure.Hausdorff

/-!
# Uniform inhomogeneous approximation along an irrational rotation

We prove the four strict regimes of Kim and Liao's dimension formula. The exterior
regimes admit set identities. In the interior regimes we use the subsequences from
`UniformRotation`. For a selected denominator q with return error e, choose the
time T and the radius R by the equations T e = q R and R = T ^ (−τ).

* Below one, rational grids provide the covers. We translate their centers in
  the direction of the rotation error so that positive times suffice.
* Above one, comparing a new hit at n with hits at n − 1 and at half time
  bounds n in terms of a selected denominator. The covers use orbit points
  and the children in the lower bound are obtained by adding multiples of q.

In either case the logarithmic growth in `KimLiao.Scales` telescopes to the
appropriate product in the theorem. The proofs use the positive-time convention
of `uniformInhomApproxSet` throughout.

## Reference

* D. H. Kim and L. Liao, *Dirichlet uniformly well-approximated numbers*,
  Int. Math. Res. Not. IMRN 2019 (24), 7691–7732, Theorem 1.
-/

open Filter Function MeasureTheory Measure Metric Set TauCeti DiophantineApproximation
open scoped ENNReal NNReal Topology

noncomputable section

namespace PaperLib.KimLiao

variable {α τ : ℝ}

/-! ### Rational grids and Dirichlet witnesses -/

section

theorem return_pos (ha : Irrational α) {q : ℕ} (hq : 0 < q) :
    0 < Real.distInt ((q : ℝ) * α) := by
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  refine (Real.distInt_nonneg _).lt_of_ne' fun h ↦ ?_
  obtain ⟨p, hp⟩ := Real.distInt_eq_zero_iff.mp h
  exact ha.ne_rat (p / q) (by push_cast; field_simp; linarith)

theorem eventually_large (ha : Irrational α) {r : ℕ → ℝ} (hr : Tendsto r atTop (𝓝 0))
    (N : ℕ) : ∀ᶠ Q in atTop, ∀ q : ℕ, 0 < q → Real.distInt (q * α) ≤ r Q → N ≤ q := by
  have h : ∀ᶠ Q in atTop, ∀ q ∈ Ioo 0 N, r Q < Real.distInt (q * α) :=
    (eventually_all_finite (finite_Ioo _ _)).mpr fun q hq ↦
      hr.eventually (gt_mem_nhds (return_pos ha hq.1))
  filter_upwards [h] with Q hQ q hq h
  exact le_of_not_gt fun hlt ↦ (hQ q ⟨hq, hlt⟩).not_ge h

theorem eventually_bad {s : ℝ} (h : simultaneousExponent ![α] < ENNReal.ofReal s) :
    ∀ᶠ q : ℕ in atTop, (q : ℝ) ^ (-s) < Real.distInt (q * α) := by
  have fin : (simultaneousApproximationDenominators ![α] s).Finite :=
    not_infinite.mp fun hi ↦ h.not_ge (le_simultaneousExponent_of_infinite hi)
  obtain ⟨N, hN⟩ := fin.bddAbove
  filter_upwards [eventually_gt_atTop N] with q hq
  refine lt_of_not_ge fun hle ↦ hq.not_ge (hN ?_)
  rw [mem_simultaneousApproximationDenominators]
  refine ⟨by omega, ![round (q * α)], ?_⟩
  intro i
  fin_cases i
  simpa [Real.distInt_def] using hle

theorem rat_error (α : ℝ) (r : ℚ) :
    |(r.den : ℝ) * α - r.num| = r.den * |α - r| := by
  have hp : (0 : ℝ) < r.den := by exact_mod_cast r.pos
  rw [← abs_of_pos hp, ← abs_mul, abs_of_pos hp, Rat.cast_def, mul_sub, mul_div_cancel₀ _ hp.ne']

theorem grid (r : ℚ) (p : ℤ) :
    ∃ n : ℕ, 1 ≤ n ∧ n ≤ r.den ∧ ∃ l : ℤ, (n : ℝ) * (r : ℝ) - l = (p : ℝ) / r.den := by
  obtain ⟨a, b, hab⟩ := Rat.isCoprime_num_den r
  let q : ℤ := r.den
  let z := a * p - 1
  have hq : 0 < q := by unfold q; exact_mod_cast r.pos
  have h0 := Int.emod_nonneg z hq.ne'
  have h1 := Int.emod_lt_of_pos z hq
  let n := (z % q + 1).toNat
  have hn : (n : ℤ) = z % q + 1 := Int.toNat_of_nonneg (by omega)
  refine ⟨n, by omega, by unfold q at *; omega, -(b * p + z / q * r.num), ?_⟩
  have e : (n : ℤ) * r.num - -(b * p + z / q * r.num) * q = p := by
    have hz := Int.emod_add_mul_ediv z q
    change a * r.num + b * q = 1 at hab
    have hz' : (n : ℤ) + q * (z / q) = a * p := by rw [hn]; unfold z at *; omega
    linear_combination r.num * hz' + p * hab
  have hp : (0 : ℝ) < r.den := by exact_mod_cast r.pos
  rw [Rat.cast_def, ← mul_div_assoc, div_sub' hp.ne', mul_comm (r.den : ℝ)]
  congr 1
  unfold q at e
  exact_mod_cast e

theorem dirichlet_rat (α : ℝ) {Q : ℕ} (hQ : 0 < Q) :
    ∃ r : ℚ, r.den ≤ Q ∧ |(r.den : ℝ) * α - r.num| ≤ (Q : ℝ)⁻¹ := by
  obtain ⟨r, hr, hq⟩ := Real.exists_rat_abs_sub_le_and_den_le α hQ
  have hp : (0 : ℝ) < r.den := by exact_mod_cast r.pos
  have h : (0 : ℝ) < Q := by exact_mod_cast hQ
  refine ⟨r, hq, ?_⟩
  rw [rat_error]
  calc
    _ ≤ r.den * (1 / (((Q : ℝ) + 1) * r.den)) := mul_le_mul_of_nonneg_left hr hp.le
    _ = ((Q : ℝ) + 1)⁻¹ := by field_simp
    _ ≤ _ := by gcongr; linarith

theorem coarse_hit {Q : ℕ} {r : ℚ} (_hQ : 0 < Q) (hden : r.den ≤ Q)
    (hr : |(r.den : ℝ) * α - r.num| ≤ (Q : ℝ)⁻¹) (y : ℝ) :
    ∃ n : ℕ, 1 ≤ n ∧ n ≤ Q ∧
      Real.distInt (n * α - y) ≤ (Q : ℝ)⁻¹ + 1 / 2 / r.den := by
  have hp : (0 : ℝ) < r.den := by exact_mod_cast r.pos
  obtain ⟨n, hn, hnq, l, hl⟩ := grid r (round (r.den * y))
  refine ⟨n, hn, hnq.trans hden, (Real.distInt_le_abs_sub_int _ l).trans ?_⟩
  rw [rat_error] at hr
  have hx : |((n : ℝ) * α - y) - l| =
      |(n : ℝ) * (α - r) - (r.den * y - round (r.den * y)) / r.den| := by
    congr 1
    rw [sub_div, mul_div_cancel_left₀ _ hp.ne', ← hl]
    ring
  rw [hx]
  refine (abs_sub _ _).trans (add_le_add ?_ ?_)
  · rw [abs_mul, Nat.abs_cast]
    exact le_trans (by gcongr) hr
  · rw [abs_div, Nat.abs_cast]
    exact div_le_div_of_nonneg_right (abs_sub_round _) hp.le

theorem pow_dom {s t C : ℝ} (hst : s < t) :
    ∀ᶠ Q : ℕ in atTop, C * (Q : ℝ) ^ s < (Q : ℝ) ^ t := by
  have ht := (tendsto_rpow_atTop (sub_pos.mpr hst)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [ht.eventually_gt_atTop C, eventually_gt_atTop 0] with Q h hQ
  have hp : (0 : ℝ) < Q := by exact_mod_cast hQ
  simpa only [← Real.rpow_add hp, sub_add_cancel] using
    mul_lt_mul_of_pos_right (show C < (Q : ℝ) ^ (t - s) from h) (Real.rpow_pos_of_pos hp s)

end

/-! ### The two exterior regimes -/

section

/-- Below the reciprocal exponent every target in the unit interval is attained. -/
public theorem full_set (ha : Irrational α) (ht : 0 < τ) (ht1 : τ < 1)
    (hw : ENNReal.ofReal τ < (simultaneousExponent ![α])⁻¹) :
    uniformInhomApproxSet α τ = Ico 0 1 := by
  have hw' : simultaneousExponent ![α] < ENNReal.ofReal τ⁻¹ := by
    rw [ENNReal.ofReal_inv_of_pos ht]
    simpa using ENNReal.inv_lt_inv.mpr hw
  obtain ⟨N, hN⟩ := eventually_atTop.mp (eventually_bad hw')
  refine Subset.antisymm (fun _ h ↦ h.1) fun y hy ↦ ⟨hy, ?_⟩
  have hinv : Tendsto (fun Q : ℕ ↦ (Q : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_natCast_atTop_atTop.inv_tendsto_atTop
  filter_upwards [eventually_large ha hinv N, eventually_gt_atTop 0,
    pow_dom (C := 2) (show (-1 : ℝ) < -τ by linarith)] with Q hbig hQ h2
  obtain ⟨r, hd, he⟩ := dirichlet_rat α hQ
  have hub := (Real.distInt_le_abs_sub_int _ r.num).trans he
  have hsmall := (hN _ (hbig _ r.pos hub)).trans_le hub
  have hp : (0 : ℝ) < r.den := by exact_mod_cast r.pos
  have hq : (0 : ℝ) < Q := by exact_mod_cast hQ
  have hi := Real.rpow_lt_rpow (by positivity) hsmall ht
  rw [← Real.rpow_mul hp.le, neg_mul, inv_mul_cancel₀ ht.ne', Real.rpow_neg_one,
    Real.inv_rpow hq.le, ← Real.rpow_neg hq.le] at hi
  obtain ⟨n, hn, hnQ, hb⟩ := coarse_hit hQ hd he y
  refine ⟨n, hn, hnQ, hb.trans_lt ?_⟩
  rw [Real.rpow_neg_one] at h2
  rw [div_eq_mul_inv (1 / 2 : ℝ)]
  linarith

theorem close_diff {m n : ℕ} {y : ℝ} (h : m ≤ n) :
    Real.distInt (((n - m : ℕ) : ℝ) * α) ≤
      Real.distInt (n * α - y) + Real.distInt (m * α - y) := by
  rw [Nat.cast_sub h, sub_mul]
  simpa only [neg_sub, Real.distInt_neg] using
    (Real.distInt_sub_le (n * α) y (m * α)).trans_eq
      (congrArg (Real.distInt (n * α - y) + ·)
        (show Real.distInt (y - m * α) = Real.distInt (m * α - y) by
          rw [← Real.distInt_neg, neg_sub]))

theorem sparse (ha : Irrational α) (ht : 0 < τ)
    (hw : simultaneousExponent ![α] < ENNReal.ofReal τ) :
    ∀ᶠ Q : ℕ in atTop, ∀ d : ℕ, 0 < d → d ≤ Q →
      2 * (Q : ℝ) ^ (-τ) < Real.distInt (d * α) := by
  obtain ⟨s, hs, hst⟩ := exists_between hw
  have hf := hst.trans ENNReal.ofReal_lt_top
  have hp := ENNReal.toReal_pos (ne_of_gt ((bot_le.trans_lt hs : (0 : ℝ≥0∞) < s))) hf.ne
  have hl : s.toReal < τ := by
    rw [← ENNReal.ofReal_toReal hf.ne] at hst
    exact (ENNReal.ofReal_lt_ofReal_iff ht).mp hst
  rw [← ENNReal.ofReal_toReal hf.ne] at hs
  obtain ⟨N, hN⟩ := eventually_atTop.mp (eventually_bad hs)
  have hr : Tendsto (fun Q : ℕ ↦ 2 * (Q : ℝ) ^ (-τ)) atTop (𝓝 0) := by
    simpa using ((tendsto_rpow_neg_atTop ht).comp
      (tendsto_natCast_atTop_atTop (R := ℝ))).const_mul (2 : ℝ)
  filter_upwards [eventually_large ha hr N, pow_dom (C := 2) (neg_lt_neg hl)]
    with Q hbig h d hd hdQ
  refine lt_of_not_ge fun hle ↦ ?_
  exact hle.not_gt ((h.trans_le (Real.rpow_le_rpow_of_nonpos
    (by positivity) (Nat.cast_le.mpr hdQ) (neg_nonpos.mpr hp.le))).trans
      (hN d (hbig d hd hle)))

/-- Above the exponent only points on the positive orbit survive. -/
public theorem orbit_set (ha : Irrational α) (ht : 0 < τ)
    (hw : simultaneousExponent ![α] < ENNReal.ofReal τ) :
    uniformInhomApproxSet α τ = (fun n : ℕ ↦ Int.fract (n * α)) '' Ici 1 := by
  apply Subset.antisymm
  · rintro y ⟨hy, hev⟩
    obtain ⟨N, hN⟩ := eventually_atTop.mp
      (hev.and ((eventually_gt_atTop 0).and (sparse ha ht hw)))
    obtain ⟨n, hn, hnN, hd⟩ := (hN N le_rfl).1
    have hit (Q : ℕ) (hQ : N ≤ Q) : Real.distInt (n * α - y) < (Q : ℝ) ^ (-τ) := by
      induction Q, hQ using Nat.le_induction with
      | base => exact hd
      | succ Q hQ ih =>
        obtain ⟨m, hm, hmQ, hmd⟩ := (hN (Q + 1) (by omega)).1
        have hp : (0 : ℝ) < Q := by exact_mod_cast (hN Q hQ).2.1
        have hm' := hmd.trans_le (Real.rpow_le_rpow_of_nonpos hp
          (Nat.cast_le.mpr (Nat.le_succ Q)) (neg_nonpos.mpr ht.le))
        rcases lt_trichotomy m n with h | h | h
        · have h1 := (hN Q hQ).2.2 (n - m) (by omega) (by omega)
          linarith [close_diff (α := α) (y := y) h.le]
        · exact h ▸ hmd
        · have h1 := (hN Q hQ).2.2 (m - n) (by omega) (by omega)
          linarith [close_diff (α := α) (y := y) h.le]
    have h0 : Real.distInt (n * α - y) = 0 := by
      refine le_antisymm (le_of_tendsto_of_tendsto
        tendsto_const_nhds ((tendsto_rpow_neg_atTop ht).comp tendsto_natCast_atTop_atTop)
        ((eventually_ge_atTop N).mono fun Q hQ ↦ (hit Q hQ).le)) (Real.distInt_nonneg _)
    obtain ⟨m, hm⟩ := Real.distInt_eq_zero_iff.mp h0
    exact ⟨n, hn, by dsimp only; rw [show (n : ℝ) * α = y + m by linarith,
      Int.fract_add_intCast, Int.fract_eq_self.mpr hy]⟩
  · rintro _ ⟨n, hn, rfl⟩
    refine ⟨⟨Int.fract_nonneg _, Int.fract_lt_one _⟩, ?_⟩
    filter_upwards [eventually_ge_atTop n] with Q hQ
    refine ⟨n, hn, hQ, ?_⟩
    have h : (0 : ℝ) < Q := by exact_mod_cast (show 0 < Q from lt_of_lt_of_le hn hQ)
    rw [Int.fract, sub_sub_cancel, (Real.distInt_eq_zero_iff.mpr ⟨_, rfl⟩)]
    positivity

end

/-! ### Balancing time and radius at a return -/

section

open Real

def err (α : ℝ) (q : ℕ) := distInt (q * α)

def time (α τ : ℝ) (q : ℕ) :=
  ((q : ℝ) / err α q) ^ (1 / (τ + 1))

def rad (α τ : ℝ) (q : ℕ) := time α τ q ^ (-τ)

variable {n m : ℕ}

theorem err_pos (ha : Irrational α) (hn : 0 < n) : 0 < err α n :=
  return_pos ha hn

theorem time_pos (ha : Irrational α) (hn : 0 < n) : 0 < time α τ n :=
  rpow_pos_of_pos (div_pos (by positivity) (err_pos ha hn)) _

theorem rad_pos (ha : Irrational α) (hn : 0 < n) : 0 < rad α τ n :=
  rpow_pos_of_pos (time_pos ha hn) _

theorem tendsto_time (ha : Irrational α) (ht : 0 < τ) :
    Tendsto (time α τ) atTop atTop := by
  refine (tendsto_rpow_atTop (by positivity : 0 < 1 / (τ + 1))).comp
    (tendsto_atTop_mono' atTop ?_ (tendsto_natCast_atTop_atTop (R := ℝ)))
  filter_upwards [eventually_gt_atTop 0] with n hn
  exact (le_div_iff₀ (err_pos ha hn)).mpr
    (mul_le_of_le_one_right (Nat.cast_nonneg _) ((distInt_le_half _).trans (by norm_num)))

/-- At the balancing time the accumulated drift equals the covering radius. -/
theorem balance (ha : Irrational α) (ht : 0 < τ) (hn : 0 < n) :
    time α τ n * err α n = n * rad α τ n := by
  have hx := err_pos ha hn
  have hp : (0 : ℝ) < n := by positivity
  have ht' : 0 < time α τ n := time_pos ha hn
  have h : time α τ n ^ (τ + 1) = (n : ℝ) / err α n := by
    unfold time
    rw [← rpow_mul (by positivity), one_div, inv_mul_cancel₀ (by positivity), rpow_one]
  rw [rpow_add ht', rpow_one, eq_div_iff hx.ne'] at h
  unfold rad
  rw [rpow_neg ht'.le, ← div_eq_mul_inv, eq_div_iff (by positivity)]
  exact (by linarith)

theorem log_rad (ha : Irrational α) (_ht : 0 < τ) (hn : 0 < n) :
    log (rad α τ n) = τ / (τ + 1) * (log (err α n) - log n) := by
  have hx := err_pos ha hn
  unfold rad
  rw [log_rpow (time_pos ha hn)]
  unfold time
  rw [log_rpow (by positivity), log_div (by positivity) hx.ne']
  ring

theorem int_gap {p t : ℤ} (h : p ≠ t) : (1 : ℝ) ≤ |(p : ℝ) - t| := by
  exact_mod_cast Int.one_le_abs (sub_ne_zero.mpr h)

theorem near_int {x : ℝ} {p : ℤ} (h : |x - p| ≤ 1 / 2) : distInt x = |x - p| := by
  refine le_antisymm (distInt_le_abs_sub_int x p) ?_
  rw [distInt_def]
  by_cases he : round x = p
  · rw [he]
  have h1 := int_gap he
  have h2 := abs_sub (x - p) (x - round x)
  rw [show x - p - (x - round x) = (round x : ℝ) - p by ring] at h2
  linarith

theorem determinant {a b : ℤ} (h : (n : ℤ) * b ≠ (m : ℤ) * a) (α : ℝ) :
    1 ≤ (n : ℝ) * |m * α - b| + m * |n * α - a| := by
  have hi := int_gap h
  push_cast at hi
  rw [show (n : ℝ) * b - m * a = m * (n * α - a) - n * (m * α - b) by ring] at hi
  exact hi.trans ((abs_sub _ _).trans_eq (by rw [abs_mul, abs_mul, Nat.abs_cast,
    Nat.abs_cast, add_comm]))

def Good (α : ℝ) (n : ℕ) := ∃ r : ℚ, r.den = n ∧ |(n : ℝ) * α - r.num| = err α n

theorem good_conv (α : ℝ) (hn : 2 ≤ n)
    (hc : ∃ j : ℕ, 1 ≤ j ∧ n = (α.convergent j).den) : Good α n := by
  obtain ⟨j, _, rfl⟩ := hc
  refine ⟨α.convergent j, rfl, (near_int ?_).symm⟩
  have hp : (0 : ℝ) < (α.convergent j).den := by exact_mod_cast (α.convergent j).pos
  have hi : (2 : ℝ) ≤ (α.convergent (j + 1)).den := by
    exact_mod_cast hn.trans (monotone_den_convergent α j.le_succ)
  have hp' : (0 : ℝ) < (α.convergent (j + 1)).den := by linarith
  rw [rat_error]
  refine (mul_le_mul_of_nonneg_left (abs_sub_convergent_le α j) hp.le).trans ?_
  field_simp
  linarith

theorem det_lower (hm : n < m) (h : Good α n) (h' : Good α m) :
    1 ≤ (n : ℝ) * err α m + m * err α n := by
  obtain ⟨a, rfl, ha⟩ := h
  obtain ⟨b, rfl, hb⟩ := h'
  rw [← ha, ← hb]
  apply determinant
  intro he
  have hd' := b.isCoprime_num_den.symm.dvd_of_dvd_mul_left
    (show (b.den : ℤ) ∣ b.num * a.den by rw [mul_comm, he]; exact dvd_mul_right _ _)
  exact hm.not_ge (Nat.le_of_dvd a.pos (by exact_mod_cast hd'))

theorem gap_of_good (hm : n < m) (h : Good α n) (h' : Good α m)
    (he : (m : ℝ) * err α m ≤ 1 / 2) : 1 / 2 ≤ (m : ℝ) * err α n := by
  have hh := mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ) |>.mpr hm.le)
    (show 0 ≤ err α m from distInt_nonneg _)
  linarith [det_lower hm h h']

structure Sparse (α τ : ℝ) (q : ℕ → ℕ) : Prop where
  irr : Irrational α
  pos : 0 < τ
  mono : StrictMono q
  den_pos : ∀ k, 0 < q k
  good : ∀ᶠ k in atTop, Good α (q k)
  tiny : ∀ C : ℝ, ∀ᶠ k in atTop, C * q k * err α (q k) < 1
  narrow : ∀ᶠ k in atTop, (q k : ℝ) * rad α τ (q k) ≤ 1
  wide : ∀ᶠ k in atTop, err α (q k) ≤ 2 * rad α τ (q k)

namespace Sparse

variable {q : ℕ → ℕ} (A : Sparse α τ q)

include A

theorem far : ∀ᶠ k in atTop, ∀ j > k, 1 / 2 ≤ (q j : ℝ) * err α (q k) := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp (A.good.and (A.tiny 2))
  filter_upwards [eventually_ge_atTop N] with k hk j hj
  obtain ⟨hg, ht⟩ := hN j (by omega)
  exact gap_of_good (A.mono hj) (hN k hk).1 hg (by linarith)

theorem jump (C : ℝ) : ∀ᶠ k in atTop, ∀ j > k, C * q k < (q j : ℝ) := by
  filter_upwards [A.far, A.tiny (2 * C)] with k hf ht j hj
  exact lt_of_mul_lt_mul_right (by linarith [hf j hj]) (err_pos A.irr (A.den_pos k)).le

theorem fast (a b : ℝ) : ∀ᶠ k : ℕ in atTop, a * k + b < -log (rad α τ (q k)) := by
  have hq (i : ℕ) : (0 : ℝ) < q i := by exact_mod_cast A.den_pos i
  obtain ⟨N, hN⟩ := eventually_atTop.mp (A.jump (exp (a + 1)))
  have inc (k : ℕ) (hk : N ≤ k) :
      log (q N) + (a + 1) * ((k : ℝ) - N) ≤ log (q k) := by
    induction k, hk using Nat.le_induction with
    | base => simp
    | succ m hm ih =>
      have h := log_lt_log (mul_pos (exp_pos _) (hq _)) (hN m hm _ m.lt_succ_self)
      rw [log_mul (exp_pos _).ne' (hq _).ne', log_exp] at h
      push_cast
      linarith
  filter_upwards [A.narrow, eventually_ge_atTop N,
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually_gt_atTop
      (b + (a + 1) * N - log (q N))] with k hn hk hbig
  have hr : 0 < rad α τ (q k) := rad_pos A.irr (A.den_pos _)
  have h := log_le_log (mul_pos (hq k) hr) hn
  rw [log_mul (hq _).ne' hr.ne', log_one] at h
  linarith [inc k hk]

theorem time_bound : ∀ᶠ k in atTop, (q k : ℝ) ≤ 2 * time α τ (q k) := by
  filter_upwards [A.wide] with k hk
  have hp : 0 < time α τ (q k) := time_pos A.irr (A.den_pos _)
  have hr : 0 < rad α τ (q k) := rad_pos A.irr (A.den_pos _)
  apply le_of_mul_le_mul_right _ hr
  rw [← balance A.irr A.pos (A.den_pos _)]
  linarith [mul_le_mul_of_nonneg_left hk hp.le]

theorem gap_antitone : ∀ᶠ i in atTop, ∀ j > i,
    err α (q j) ≤ err α (q i) ∧ rad α τ (q j) ≤ 8 * err α (q i) := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp (A.narrow.and (A.tiny 2))
  filter_upwards [eventually_ge_atTop N, A.far] with i hi hf j hj
  have hp : (0 : ℝ) < q j := by exact_mod_cast A.den_pos _
  have hh := hf j hj
  obtain ⟨hr, he⟩ := hN j (by omega)
  exact ⟨le_of_mul_le_mul_left (by linarith) hp, le_of_mul_le_mul_left (by linarith) hp⟩

end Sparse

end

/-! ### Growth along the selected convergents -/

section

open Real
variable {q : ℕ → ℕ}

theorem tiny_of_power (hq : StrictMono q) {u : ℝ} (hu : 1 < u)
    (he : ∀ i, (q i : ℝ) ^ u * err α (q i) ≤ 2) (C : ℝ) :
    ∀ᶠ k in atTop, C * q k * err α (q k) < 1 := by
  filter_upwards [hq.tendsto_atTop.eventually (pow_dom (C := 2 * C) hu)] with k h
  rw [rpow_one] at h
  have hpos : 0 ≤ err α (q k) := distInt_nonneg _
  rcases hpos.eq_or_lt with h0|hp
  · rw [← h0]; simp
  linarith [mul_lt_mul_of_pos_right h hp, he k]

theorem log_scale (ha : Irrational α) (ht : 0 < τ) {n : ℕ} (hn : 0 < n) :
    (τ + 1) * log (rad α τ n) = τ * (log (err α n) - log n) := by
  rw [log_rad ha ht hn]
  field_simp

theorem sub_small (ha : Irrational α) (ht : 0 < τ) (h1 : τ < 1) (C : ℝ) :
    ∀ᶠ n : ℕ in atTop, n ∈ kimLiaoSubseqSetSub α τ →
      (n : ℝ) * rad α τ n ≤ 1 ∧ C * n < time α τ n ∧ C * err α n < rad α τ n := by
  have hinv : 1 < τ⁻¹ := (one_lt_inv₀ ht).mpr h1
  filter_upwards [eventually_gt_atTop 0, pow_dom (C := C) hinv] with n hn hb h
  have he := (show (n : ℝ) * err α n ^ τ < 1 from (mem_kimLiaoSubseqSetSub.mp h).2)
  have hq : (0 : ℝ) < n := by positivity
  have he' := err_pos ha hn
  have hr : 0 < rad α τ n := rad_pos ha hn
  have hx : (n : ℝ) * rad α τ n < 1 := by
    apply (log_lt_log_iff (by positivity) zero_lt_one).mp
    rw [log_mul hq.ne' hr.ne', log_one]
    have hl := log_lt_log (mul_pos hq (rpow_pos_of_pos he' τ)) he
    rw [log_mul hq.ne' (by positivity), log_rpow he', log_one] at hl
    apply lt_of_mul_lt_mul_left _ (by positivity : 0 ≤ τ + 1)
    linarith [log_scale ha ht hn]
  have ht' : 0 < time α τ n := time_pos ha hn
  have hn' : (n : ℝ) < time α τ n ^ τ := by
    unfold rad at hx
    rwa [rpow_neg ht'.le, ← div_eq_mul_inv, div_lt_one (by positivity)] at hx
  have hu := rpow_lt_rpow hq.le hn' (inv_pos.mpr ht)
  rw [← rpow_mul ht'.le, mul_inv_cancel₀ ht.ne', rpow_one] at hu
  rw [rpow_one] at hb
  refine ⟨hx.le, hb.trans hu, ?_⟩
  apply lt_of_mul_lt_mul_left _ hq.le
  linarith [mul_lt_mul_of_pos_right (hb.trans hu) he', balance ha ht hn]

theorem super_wide (ha : Irrational α) (ht : 0 < τ) {n : ℕ} (hn : 0 < n)
    (h : n ∈ kimLiaoSubseqSetSup α τ) : err α n ≤ 2 * rad α τ n := by
  have he := (show (n : ℝ) ^ τ * err α n < 2 from (mem_kimLiaoSubseqSetSup.mp h).2)
  have hq : (0 : ℝ) < n := by positivity
  have he' := err_pos ha hn
  have hr : 0 < rad α τ n := rad_pos ha hn
  have hl := log_lt_log (mul_pos (rpow_pos_of_pos hq τ) he') he
  rw [log_mul (by positivity) he'.ne', log_rpow hq] at hl
  apply (log_le_log_iff he' (by positivity)).mp
  rw [log_mul (by norm_num) hr.ne']
  apply le_of_mul_le_mul_left _ (by positivity : 0 < τ + 1)
  linarith [log_scale ha ht hn, mul_pos ht (log_pos (by norm_num : (1 : ℝ)<2))]

theorem super_small (ha : Irrational α) (ht : 1 < τ) (C : ℝ) :
    ∀ᶠ n : ℕ in atTop, n ∈ kimLiaoSubseqSetSup α τ → C * n * rad α τ n < 1 := by
  have ht0 : 0 < τ := by linarith
  filter_upwards [pow_dom (C := C * (2 : ℝ) ^ τ) ht, eventually_gt_atTop 0] with n h hn he
  rw [rpow_one] at h
  have hp : 0 < time α τ n := time_pos ha hn
  have hr : 0 < rad α τ n := rad_pos ha hn
  have he' := super_wide ha ht0 hn he
  have hi : (n : ℝ) ≤ 2 * time α τ n := by
    apply le_of_mul_le_mul_right _ hr
    linarith [balance ha ht0 hn, mul_le_mul_of_nonneg_left he' hp.le]
  have hh := h.trans_le (rpow_le_rpow (by positivity) hi ht0.le)
  rw [mul_rpow (by norm_num) hp.le] at hh
  unfold rad
  rw [rpow_neg hp.le, ← div_eq_mul_inv, div_lt_one (by positivity)]
  apply lt_of_mul_lt_mul_left _ (show 0 ≤ (2 : ℝ) ^ τ by positivity)
  linarith

theorem sub_data (ha : Irrational α) (ht : 0 < τ) (h1 : τ < 1) (hq : StrictMono q)
    (mem : ∀ i, q i ∈ kimLiaoSubseqSetSub α τ) : Sparse α τ q := by
  have hp (i) : 0 < q i := by
    obtain ⟨j, _, hj⟩ := (mem_kimLiaoSubseqSetSub.mp (mem i)).1
    rw [hj]; exact (α.convergent j).pos
  have hev := (hq.tendsto_atTop.eventually (sub_small ha ht h1 1)).mono fun k h ↦ h (mem k)
  refine ⟨ha, ht, hq, hp, ?_, ?_, hev.mono fun k h ↦ h.1, ?_⟩
  · exact (hq.tendsto_atTop.eventually_ge_atTop 2).mono fun k h ↦
      good_conv α h (mem_kimLiaoSubseqSetSub.mp (mem k)).1
  · apply tiny_of_power hq ((one_lt_inv₀ ht).mpr h1)
    intro i
    have hr := err_pos ha (hp i)
    have hi : (0 : ℝ) < q i := by exact_mod_cast hp i
    have h : (q i : ℝ) * err α (q i) ^ τ < 1 := (mem_kimLiaoSubseqSetSub.mp (mem i)).2
    have hl := rpow_lt_rpow (mul_pos hi (rpow_pos_of_pos hr τ)).le h (inv_pos.mpr ht)
    rw [mul_rpow hi.le (by positivity), ← rpow_mul hr.le, mul_inv_cancel₀ ht.ne',
      rpow_one, one_rpow] at hl
    linarith
  · exact hev.mono fun k h ↦ by linarith [h.2.2, rad_pos (τ := τ) ha (hp k)]

theorem sup_data (ha : Irrational α) (ht : 1 < τ) (hq : StrictMono q)
    (mem : ∀ i, q i ∈ kimLiaoSubseqSetSup α τ) : Sparse α τ q := by
  have hp (i) : 0 < q i := by
    obtain ⟨j, _, hj⟩ := (mem_kimLiaoSubseqSetSup.mp (mem i)).1
    rw [hj]; exact (α.convergent j).pos
  have ht0 : 0 < τ := by linarith
  refine ⟨ha, ht0, hq, hp, ?_, tiny_of_power hq ht
      (fun i ↦ (mem_kimLiaoSubseqSetSup.mp (mem i)).2.le), ?_,
    Eventually.of_forall fun i ↦ super_wide ha ht0 (hp i) (mem i)⟩
  · exact (hq.tendsto_atTop.eventually_ge_atTop 2).mono fun k h ↦
      good_conv α h (mem_kimLiaoSubseqSetSup.mp (mem k)).1
  · filter_upwards [hq.tendsto_atTop.eventually (super_small ha ht 1)] with i h
    simpa using (h (mem i)).le

end

/-! ### Logarithmic growth in the two regimes -/

section

open Real

namespace Sparse
variable {q : ℕ → ℕ} (A : Sparse α τ q)
def subLog (α τ : ℝ) (q : ℕ → ℕ) (k : ℕ) :=
  log ((q k : ℝ) ^ (1 + 1 / τ) * ∏ i ∈ Finset.range k, (q i : ℝ) ^ (1 / τ) * err α (q i))

def supLog (α τ : ℝ) (q : ℕ → ℕ) (k : ℕ) :=
  -log (∏ i ∈ Finset.range k, (q i : ℝ) * err α (q i) ^ (1 / τ))

include A

theorem sub_scales : Scales (fun i ↦ rad α τ (q i)) (fun i ↦ (q (i + 1) : ℝ)⁻¹)
    (fun i ↦ τ / (τ + 1) * subLog α τ q i) := by
  have hp (i : ℕ) : (0 : ℝ) < q i := by exact_mod_cast A.den_pos i
  have ht := A.pos
  refine ⟨fun i ↦ rad_pos A.irr (A.den_pos i), fun i ↦ inv_pos.mpr (hp _), A.fast, ?_, ?_⟩
  · filter_upwards [A.far, A.wide, (tendsto_add_atTop_nat 1).eventually A.narrow]
      with i hi hw hn
    have h := hi (i + 1) i.lt_succ_self
    change (q (i + 1) : ℝ) * rad α τ (q (i + 1)) ≤ 1 at hn
    have he : (q (i + 1) : ℝ)⁻¹ ≤ 2 * err α (q i) := by
      rw [inv_le_iff_one_le_mul₀ (hp _)]
      linarith
    exact ⟨by linarith [err_pos A.irr (A.den_pos i)], by
      rw [← div_eq_mul_inv, le_div_iff₀ (hp _)]
      linarith⟩
  intro i
  have he := err_pos A.irr (A.den_pos i)
  have hl := log_scale A.irr ht (A.den_pos i)
  let W := ∏ j ∈ Finset.range i, (q j : ℝ) ^ (1 / τ) * err α (q j)
  have hW : 0 < W := Finset.prod_pos fun j _ ↦
    mul_pos (rpow_pos_of_pos (hp _) _) (err_pos A.irr (A.den_pos j))
  unfold subLog
  rw [Finset.prod_range_succ]
  change τ / (τ+1) * log ((q (i+1) : ℝ) ^ (1+1/τ) * (W * ((q i : ℝ) ^ (1/τ) * err α (q i)))) =
    τ / (τ + 1) * log ((q i : ℝ) ^ (1 + 1 / τ) * W) + _ - _
  rw [log_mul (rpow_pos_of_pos (hp _) _).ne' (by have := hp i; positivity),
    log_mul hW.ne' (by have := hp i; positivity), log_mul (rpow_pos_of_pos (hp _) _).ne' he.ne',
    log_mul (rpow_pos_of_pos (hp _) _).ne' hW.ne', log_inv,
    log_rpow (hp _), log_rpow (hp _), log_rpow (hp _)]
  field_simp
  linarith [congrArg (fun x : ℝ ↦ τ * x) hl]

theorem sup_scales : Scales (fun i ↦ rad α τ (q i)) (fun i ↦ err α (q i))
    (fun i ↦ τ / (τ + 1) * supLog α τ q i) := by
  have hp (i : ℕ) : (0 : ℝ) < q i := by exact_mod_cast A.den_pos i
  have ht := A.pos
  refine ⟨fun i ↦ rad_pos A.irr (A.den_pos i), fun i ↦ err_pos A.irr (A.den_pos i), A.fast, ?_, ?_⟩
  · filter_upwards [A.gap_antitone, A.wide] with i hi hw
    exact ⟨by linarith [rad_pos (τ := τ) A.irr (A.den_pos i)], (hi _ i.lt_succ_self).2⟩
  intro i
  have he := err_pos A.irr (A.den_pos i)
  have hl := log_scale A.irr ht (A.den_pos i)
  have hW : 0 < ∏ j ∈ Finset.range i, (q j : ℝ) * err α (q j) ^ (1 / τ) :=
    Finset.prod_pos fun j _ ↦ mul_pos (hp j) (rpow_pos_of_pos (err_pos A.irr (A.den_pos j)) _)
  unfold supLog
  rw [Finset.prod_range_succ, log_mul hW.ne' (by have := hp i; positivity),
    log_mul (hp _).ne' (by positivity), log_rpow he]
  field_simp
  linarith [congrArg (fun x : ℝ ↦ τ * x) hl]

theorem ratio (L : ℕ → ℝ) :
    Scales.value (fun i ↦ rad α τ (q i)) (fun i ↦ τ / (τ + 1) * L i) =
    liminf (fun i ↦ ENNReal.ofReal (L i / log ((q i : ℝ) * (err α (q i))⁻¹))) atTop := by
  unfold Scales.value
  congr 1
  funext i
  have hq := A.den_pos i
  have he := err_pos A.irr hq
  have ht := A.pos
  rw [log_rad A.irr ht hq, log_mul (by positivity) (by positivity), log_inv,
    ← sub_eq_add_neg, ← mul_neg, neg_sub, mul_div_mul_left _ _ (by positivity : τ / (τ + 1) ≠ 0)]

end Sparse

end

/-! ### Covers by rational grids -/

section

open Real
variable {n m : ℕ} {y : ℝ}

theorem rational_hit {a : ℚ} (ha : |(a.den : ℝ) * α - a.num| = err α a.den)
    (hn : 0 < a.den) (n : ℕ) (y : ℝ) :
    ∃ p l : ℤ, (n : ℝ) * a - l = (p : ℝ) / a.den ∧
      |(n : ℝ) * α - l - y| = distInt (n * α - y) ∧
      |(p : ℝ) / a.den - y| ≤ distInt (n * α - y) + n * err α a.den / a.den := by
  let l := round (n * α - y)
  have hp : (0 : ℝ) < a.den := by exact_mod_cast hn
  refine ⟨n * a.num - l * a.den, l, ?_, ?_, ?_⟩
  · push_cast; rw [Rat.cast_def]; field_simp
  · simp only [distInt_def, l, sub_right_comm]
  · rw [rat_error] at ha
    have h : |(n : ℝ) * α - l - y| = distInt (n * α - y) := by
      simp only [distInt_def, l, sub_right_comm]
    rw [← h, ← ha, mul_left_comm (n : ℝ), mul_div_cancel_left₀ _ hp.ne']
    push_cast
    rw [show ((n : ℝ) * a.num - l * a.den) / a.den - y =
      (n * α - l - y) - n * (α - a) by rw [Rat.cast_def]; field_simp; ring]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, Nat.abs_cast]

def lattice (q : ℕ) : Set ℝ := range fun p : ℤ ↦ (p : ℝ) / q

theorem lattice_sep {q : ℕ} (_hq : 0 < q) :
    ∀ x ∈ lattice q, ∀ z ∈ lattice q, x ≠ z → (q : ℝ)⁻¹ ≤ |x - z| := by
  rintro _ ⟨p, rfl⟩ _ ⟨s, rfl⟩ h
  have hne : p ≠ s := by rintro rfl; contradiction
  rw [← sub_div, abs_div, Nat.abs_cast, ← one_div]
  exact div_le_div_of_nonneg_right (int_gap hne) (Nat.cast_nonneg _)

/-- At the ceiling of the balancing time a uniform hit lies near the rational grid. -/
theorem grid_net {q : ℕ → ℕ} (A : Sparse α τ q) (hy : y ∈ uniformInhomApproxSet α τ) :
    ∀ᶠ i in atTop, ∃ z ∈ lattice (q i), |y - z| ≤ 3 * rad α τ (q i) := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp hy.2
  have ht := (tendsto_time A.irr A.pos).comp A.mono.tendsto_atTop
  filter_upwards [A.good, ht.eventually_ge_atTop (N : ℝ), ht.eventually_ge_atTop 1]
    with i hg hn h1
  let T := time α τ (q i)
  let Q := ⌈T⌉₊
  have htq : T ≤ (Q : ℝ) := Nat.le_ceil _
  have h2 : (Q : ℝ) ≤ 2 * T := by
    have h := Nat.ceil_lt_add_one (show 0 ≤ T from (time_pos A.irr (A.den_pos i)).le)
    linarith [show (Q : ℝ) < T + 1 from h, show 1 ≤ T from h1]
  have hnq : N ≤ Q := by exact_mod_cast (show (N : ℝ) ≤ Q from le_trans hn htq)
  obtain ⟨n, _, hn', hd⟩ := hN Q hnq
  obtain ⟨a, ha, he⟩ := hg
  have hce : |(a.den : ℝ) * α - a.num| = err α a.den := by rw [ha]; exact he
  obtain ⟨p, _, _, _, hb⟩ := rational_hit hce a.pos n y
  rw [ha] at hb
  refine ⟨_, ⟨p, rfl⟩, ?_⟩
  change |y - (p : ℝ) / (q i)| ≤ _
  rw [abs_sub_comm]
  have h0 : 0 < T := time_pos A.irr (A.den_pos _)
  have hl : distInt (n * α - y) ≤ rad α τ (q i) :=
    hd.le.trans (Real.rpow_le_rpow_of_nonpos h0 htq (neg_nonpos.mpr A.pos.le))
  have hd' : (n : ℝ) * err α (q i) / (q i) ≤ 2 * rad α τ (q i) := by
    apply (div_le_iff₀ (show (0 : ℝ) < q i by exact_mod_cast A.den_pos i)).mpr
    have hle := mul_le_mul_of_nonneg_right ((Nat.cast_le.mpr hn').trans h2)
      (err_pos A.irr (A.den_pos i)).le
    dsimp [T] at hle
    linarith [balance A.irr A.pos (A.den_pos i)]
  linarith

end

/-! ### A one-sided shift for positive hitting times -/

section

open Real

def drift (α : ℝ) (n : ℕ) := α - (round (n * α) : ℝ) / n

def shift (α τ : ℝ) (n : ℕ) := time α τ n / 16 * drift α n

def aligned (α τ : ℝ) (n : ℕ) (y : ℝ) : Prop :=
  ∃ p : ℤ, |y - (p / (n : ℝ) + shift α τ n)| ≤ rad α τ n / 64

/-- The translated interval can be traversed in the positive time direction. -/
theorem aligned_parameter (ha : Irrational α) (ht : 0 < τ)
    {n : ℕ} (hn : 0 < n) {y : ℝ} (hy : aligned α τ n y) :
    ∃ (p : ℤ) (u : ℝ), 0 ≤ u ∧ u ≤ time α τ n / 4 ∧
      y = (p : ℝ) / n + u * drift α n := by
  obtain ⟨p, hp⟩ := hy
  have hq : (0 : ℝ) < n := by positivity
  have he : (n : ℝ) * |drift α n| = err α n := by
    rw [← abs_of_pos hq, ← abs_mul]
    unfold drift err
    rw [mul_sub, mul_div_cancel₀ _ hq.ne', distInt_def]
  have hd : 0 < |drift α n| := pos_of_mul_pos_right (he.symm ▸ err_pos ha hn) hq.le
  have hr : time α τ n * |drift α n| = rad α τ n := by
    apply mul_left_cancel₀ hq.ne'
    rw [mul_left_comm, he, balance ha ht hn]
  let u := (y - (p : ℝ) / n) / drift α n
  have hu : u * drift α n = y - (p : ℝ) / n :=
    div_mul_cancel₀ _ (abs_pos.mp hd)
  have hb : |u - time α τ n / 16| ≤ time α τ n / 64 := by
    apply le_of_mul_le_mul_right _ hd
    rw [← abs_mul, sub_mul, hu, sub_sub, ← shift]
    exact hp.trans_eq (by rw [← hr]; ring)
  have hx := abs_le.mp hb
  have hpos : 0 < time α τ n := time_pos ha hn
  exact ⟨p, u, by linarith, by linarith, by linarith⟩

theorem along_grid (ha : Irrational α) (ht : 0 < τ) (h1 : τ < 1)
    {y : ℝ} {Q : ℕ} (hQ : 2 < Q) (a : ℚ) (hd : a.den ≤ Q)
    (he : |(a.den : ℝ) * α - a.num| ≤ (Q : ℝ)⁻¹)
    (hb : 4 * a.den < time α τ a.den)
    (hy : aligned α τ a.den y) :
    ∃ n : ℕ, 1 ≤ n ∧ n ≤ Q ∧ distInt (n * α - y) < (Q : ℝ) ^ (-τ) := by
  obtain ⟨p, u, hu, hu', rfl⟩ := aligned_parameter ha ht a.pos hy
  obtain ⟨n, hn, hn', l, hl⟩ := grid a p
  have hp : (0 : ℝ) < a.den := by exact_mod_cast a.pos
  have hQ' : (2 : ℝ) < Q := by exact_mod_cast hQ
  have he' : |(a.den : ℝ) * α - a.num| < 1 / 2 :=
    he.trans_lt (by rw [← one_div]; gcongr)
  have heq : round (a.den * α) = a.num := by
    by_contra hne
    have h := abs_sub ((a.den : ℝ) * α - a.num) (a.den * α - round (a.den * α))
    rw [show (a.den : ℝ) * α - a.num - (a.den * α - round (a.den * α)) =
      (round (a.den * α) : ℝ) - a.num by ring] at h
    linarith [int_gap hne, abs_sub_round ((a.den : ℝ) * α)]
  have hd' : drift α a.den = α - a := by unfold drift; rw [heq, Rat.cast_def]
  have h₀ : err α a.den = a.den * |drift α a.den| := by
    unfold err
    rw [distInt_def, heq, rat_error, hd']
  have hs : time α τ a.den * |drift α a.den| = rad α τ a.den := by
    apply mul_left_cancel₀ hp.ne'
    rw [mul_left_comm, ← h₀, balance ha ht a.pos]
  have he₁ : (a.den : ℝ) * |drift α a.den| < (Q : ℝ) ^ (-τ) := by
    rw [hd', ← rat_error]
    apply he.trans_lt
    rw [← rpow_neg_one]
    exact rpow_lt_rpow_of_exponent_lt (by linarith) (by linarith)
  have bound (b : ℕ) :
      distInt (((n + b * a.den : ℕ) : ℝ) * α - (p / (a.den : ℝ) + u * drift α a.den)) ≤
        |(n : ℝ) + b * a.den - u| * |drift α a.den| := by
    refine (distInt_le_abs_sub_int _ (l + b * a.num)).trans_eq ?_
    rw [← abs_mul, ← hl, hd']
    congr 1
    push_cast
    rw [Rat.cast_def]
    field_simp
    ring
  have hnR : (n : ℝ) ≤ a.den := by exact_mod_cast hn'
  by_cases h : (Q : ℝ) ≤ time α τ a.den
  · refine ⟨n, hn, hn'.trans hd, ?_⟩
    have hsmall := bound 0
    simp only [Nat.cast_zero, zero_mul, add_zero] at hsmall
    have hT : 0 < time α τ a.den := time_pos ha a.pos
    have hR : 0 < rad α τ a.den := rad_pos ha a.pos
    have hv : |(n : ℝ) - u| ≤ time α τ a.den / 4 :=
      abs_le.mpr ⟨by linarith [Nat.cast_nonneg (α := ℝ) n], by linarith⟩
    refine (hsmall.trans (mul_le_mul_of_nonneg_right hv (abs_nonneg _))).trans_lt ?_
    exact lt_of_lt_of_le (show _ < rad α τ a.den by linarith)
      (rpow_le_rpow_of_nonpos (by linarith) h (by linarith))
  · let b := ⌊u / a.den⌋₊
    have hlo : (b : ℝ) * a.den ≤ u := (le_div_iff₀ hp).mp (Nat.floor_le (by positivity))
    have hhi : u < ((b : ℝ) + 1) * a.den := (div_lt_iff₀ hp).mp (Nat.lt_floor_add_one _)
    refine ⟨n + b * a.den, by omega, ?_, (bound b).trans_lt ?_⟩
    · have hbq : (n : ℝ) + b * a.den ≤ Q := by linarith
      exact_mod_cast hbq
    · have hv : |(n : ℝ) + b * a.den - u| ≤ a.den :=
        abs_le.mpr ⟨by linarith [Nat.cast_nonneg (α := ℝ) n], by linarith⟩
      exact (mul_le_mul_of_nonneg_right hv (abs_nonneg _)).trans_lt he₁

theorem conv_large {a : ℚ} (ha : |α - a| < 1 / (2 * (a.den : ℝ) ^ 2)) (hn : 2 ≤ a.den) :
    ∃ j : ℕ, 1 ≤ j ∧ a.den = (α.convergent j).den := by
  obtain ⟨j, hj⟩ := exists_rat_eq_convergent ha
  refine ⟨j, ?_, by rw [hj]⟩
  by_contra! hz
  rw [hj, show j = 0 by omega, convergent_zero] at hn
  simp at hn

theorem sub_inside (ha : Irrational α) (ht : 0 < τ) (h1 : τ < 1) {y : ℝ}
    (hy : y ∈ Ico (0 : ℝ) 1)
    (hal : ∀ᶠ n : ℕ in atTop, n ∈ kimLiaoSubseqSetSub α τ → aligned α τ n y) :
    y ∈ uniformInhomApproxSet α τ := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp
    ((hal.and (sub_small ha ht h1 4)).and (eventually_ge_atTop 2))
  have hlim : Tendsto (fun Q : ℕ ↦ (Q : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_natCast_atTop_atTop.inv_tendsto_atTop
  refine ⟨hy, ?_⟩
  filter_upwards [eventually_large ha hlim N, pow_dom (C := 2) h1, eventually_gt_atTop 2,
    pow_dom (C := 2) (show (-1 : ℝ) < -τ by linarith)] with Q hbig hQ' hQ hinv
  have h0 : (0 : ℝ) < Q := by positivity
  obtain ⟨a, hd, he⟩ := dirichlet_rat α (show 0 < Q by omega)
  have hp : (0 : ℝ) < a.den := by exact_mod_cast a.pos
  have he' := (distInt_le_abs_sub_int _ a.num).trans he
  obtain ⟨⟨hal', hb⟩, ha2⟩ := hN _ (hbig _ a.pos he')
  rcases le_or_gt ((Q : ℝ) ^ τ) (a.den : ℝ) with h | h
  · obtain ⟨n, hn, hnQ, hle⟩ := coarse_hit (by omega) hd he y
    refine ⟨n, hn, hnQ, hle.trans_lt ?_⟩
    rw [rpow_neg_one] at hinv
    have hv := one_div_le_one_div_of_le (by positivity) h
    rw [one_div ((Q : ℝ) ^ τ), ← rpow_neg h0.le] at hv
    rw [show (1 : ℝ) / 2 / a.den = 1 / a.den / 2 by ring]
    linarith
  · rw [rpow_one] at hQ'
    have hc : |α - a| < 1 / (2 * (a.den : ℝ) ^ 2) := by
      rw [rat_error] at he
      have hl : 2 * (a.den : ℝ) < Q := by linarith
      have hi : (Q : ℝ)⁻¹ < (2 * (a.den : ℝ))⁻¹ := by gcongr
      have hmul := he.trans_lt hi
      field_simp at hmul ⊢
      linarith
    have hm : a.den ∈ kimLiaoSubseqSetSub α τ := by
      rw [mem_kimLiaoSubseqSetSub]
      refine ⟨conv_large hc ha2, ?_⟩
      refine (mul_le_mul_of_nonneg_left (rpow_le_rpow (distInt_nonneg _) he' ht.le)
        hp.le).trans_lt ?_
      rw [inv_rpow h0.le, ← div_eq_mul_inv, div_lt_one (by positivity)]
      exact h
    exact along_grid ha ht h1 hQ a hd he (hb hm).2.1 (hal' hm)

end

/-! ### The subcritical construction -/

section

open Real Scales
variable {q : ℕ → ℕ}

theorem digit_dist {m : ℕ} {i j : Fin m} (h : i ≠ j) {d : ℝ} (hd : 0 < d) (z : ℝ) :
    d ≤ |(z + i.val * d) - (z + j.val * d)| := by
  have hn : (i.val : ℤ) ≠ j.val := by exact_mod_cast (show i.val ≠ j.val from
    fun e ↦ h (Fin.ext e))
  have hc := int_gap hn
  push_cast at hc
  rw [show (z + i.val * d) - (z + j.val * d) = ((i.val : ℝ) - j.val) * d by ring,
    abs_mul, abs_of_pos hd]
  exact le_mul_of_one_le_left hd.le hc

def window (x r : ℝ) : Prop := ∀ y, |y - x| ≤ r / 64 → y ∈ Ico (0 : ℝ) 1

theorem window.move {x y r t : ℝ} (h : window x r)
    (hs : |y - x| + t / 64 ≤ r / 64) : window y t := by
  intro z hz
  apply h
  exact (abs_sub_le _ y _).trans (by linarith)

theorem sub_tree (A : Sparse α τ q) (h1 : τ < 1) (mem : ∀ i, q i ∈ kimLiaoSubseqSetSub α τ)
    (all : ∀ n ∈ kimLiaoSubseqSetSub α τ, ∃ i, q i = n) :
    Scales.value (fun k ↦ rad α τ (q k)) (fun k ↦ τ / (τ + 1) * Sparse.subLog α τ q k) ≤
      dimH (uniformInhomApproxSet α τ) := by
  classical
  let r := fun i ↦ rad α τ (q i)
  let g := fun i ↦ (q (i + 1) : ℝ)⁻¹
  have D : Scales r g _ := A.sub_scales
  have hp (i : ℕ) : (0 : ℝ) < q i := by exact_mod_cast A.den_pos i
  have act : ∀ᶠ i in atTop, active r g i := by
    filter_upwards [A.far, A.mono.tendsto_atTop.eventually (sub_small A.irr A.pos h1 8192)]
      with i h h'
    have hr : 8192 * err α (q i) < r i := (h' (mem i)).2.2
    unfold active g
    rw [← div_eq_mul_inv, div_le_iff₀ (hp _)]
    linarith [h _ i.lt_succ_self, mul_lt_mul_of_pos_right hr (hp (i + 1))]
  obtain ⟨N, hN⟩ := eventually_atTop.mp ((act.and A.narrow).and
    ((A.mono.tendsto_atTop.eventually_ge_atTop 8).and (D.small 1 one_pos)))
  refine D.lower (N := N) ?_ ?_
  · intro i j hi hij
    have hm := Nat.cast_le (α := ℝ) |>.mpr (A.mono.monotone (show i + 1 ≤ j from hij))
    have hne := (hN j (by omega)).1.2
    have hj : r j ≤ (q j : ℝ)⁻¹ := by
      rw [← one_div, le_div_iff₀ (hp _), mul_comm]; exact hne
    unfold g
    have hgap : (q j : ℝ)⁻¹ ≤ (q (i + 1) : ℝ)⁻¹ := by
      rw [← one_div, ← one_div]
      exact one_div_le_one_div_of_le (hp _) hm
    refine ⟨?_, hj.trans (hgap.trans ?_)⟩
    · rw [← one_div, ← one_div]
      exact one_div_le_one_div_of_le (hp _) (hm.trans (Nat.cast_le.mpr (A.mono.monotone j.le_succ)))
    · linarith [inv_pos.mpr (hp (i + 1))]
  intro K e
  have kn (n) := ((e.2 _).mp ⟨n, rfl⟩).1
  have ks (n) : K (n + 1) = K n + 1 := by
    obtain ⟨j,hj⟩ := (e.2 (K n+1)).mpr ⟨by have := kn n; omega, (hN _ (by have := kn n; omega)).1.1⟩
    have hl := e.1.lt_iff_lt.mp (show K n < K j by omega)
    exact le_antisymm ((e.1.monotone (show n + 1 ≤ j by omega)).trans_eq hj)
      (e.1 n.lt_succ_self)
  let P := fun n ↦ {x : ℝ | window x (r (K n)) ∧
    ∃ p : ℤ, x = (p : ℝ) / q (K n) + shift α τ (q (K n))}
  have close (n : ℕ) (x : ℝ) :
      ∃ p : ℤ, |(p : ℝ) / q (K n) + shift α τ (q (K n)) - x| ≤ (q (K n) : ℝ)⁻¹ := by
    let a := shift α τ (q (K n))
    let Q : ℝ := q (K n)
    have hQ : 0 < Q := hp _
    refine ⟨round (Q * (x - a)), ?_⟩
    change |(round (Q * (x - a)) : ℝ) / Q + a - x| ≤ Q⁻¹
    rw [show (round (Q * (x - a)) : ℝ) / Q + a - x =
      -(Q * (x - a) - round (Q * (x - a))) / Q by field_simp; ring,
      abs_div, abs_neg, abs_of_pos hQ, ← one_div]
    exact div_le_div_of_nonneg_right ((abs_sub_round _).trans (by norm_num)) hQ.le
  refine ⟨⟨P, ?_, ?_, ?_⟩⟩
  · obtain ⟨p, hp'⟩ := close 0 (1 / 2)
    obtain ⟨h8, h₁⟩ := (hN _ (kn 0)).2
    have hh : (q (K 0) : ℝ)⁻¹ ≤ 1 / 8 := by
      rw [← one_div]; gcongr; exact_mod_cast h8
    refine ⟨(p : ℝ) / q (K 0) + shift α τ (q (K 0)), ?_, p, rfl⟩
    intro y hy
    obtain ⟨hl, hu⟩ := abs_le.mp hp'
    obtain ⟨hl', hu'⟩ := abs_le.mp hy
    constructor <;> linarith
  · rintro n x ⟨hw, _⟩
    obtain ⟨p, hp'⟩ := close (n + 1) x
    let z := (p : ℝ) / q (K (n + 1)) + shift α τ (q (K (n + 1)))
    have hg : g (K n) = (q (K (n + 1)) : ℝ)⁻¹ := by rw [ks]
    have hz : |z - x| ≤ g (K n) := by rw [hg]; exact hp'
    have hg' := D.gap_pos (K n)
    have hc : 4096 * g (K n) ≤ r (K n) := (hN _ (kn n)).1.1
    have hr : r (K (n + 1)) ≤ g (K n) := by
      rw [hg, ← one_div, le_div_iff₀ (hp _), mul_comm]
      exact (hN _ (kn (n + 1))).1.2
    refine ⟨fun j ↦ z + j.val * g (K n), ?_, fun i j h ↦ digit_dist h hg' z⟩
    intro j
    have hj := mul_le_mul_of_nonneg_right
      (Nat.cast_le (α := ℝ) |>.mpr j.isLt.le) hg'.le
    have hb := (D.branch_bounds (hN _ (kn n)).1.1).2.1
    have hpj := mul_nonneg (Nat.cast_nonneg (α := ℝ) j.val) hg'.le
    have hm : |z + j.val * g (K n) - x| + r (K (n + 1)) / 64 ≤ r (K n) / 64 := by
      rw [← le_sub_iff_add_le, abs_le]
      obtain ⟨hl, hu⟩ := abs_le.mp hz
      constructor <;> linarith
    refine ⟨⟨hw.move hm, p + j.val, ?_⟩, hm⟩
    unfold z
    push_cast
    rw [hg, div_eq_mul_inv, div_eq_mul_inv]
    ring
  · intro y hy
    apply sub_inside A.irr A.pos h1
    · obtain ⟨x, ⟨hw, _⟩, hyx⟩ := hy 0
      exact hw _ hyx
    filter_upwards [eventually_ge_atTop (q N)] with k hk h
    obtain ⟨i, rfl⟩ := all k h
    have hi := A.mono.le_iff_le.mp hk
    obtain ⟨n, rfl⟩ := (e.2 i).mpr ⟨hi, (hN i hi).1.1⟩
    obtain ⟨x, ⟨_, p, rfl⟩, hyx⟩ := hy n
    exact ⟨p, hyx⟩

/-- Subcritical dimension formula in terms of the selected denominators. -/
public theorem sub_formula (ha : Irrational α) (ht : 0 < τ) (h1 : τ < 1)
    (hw : (ENNReal.ofReal τ)⁻¹ < simultaneousExponent ![α]) :
    dimH (uniformInhomApproxSet α τ) =
      Filter.liminf (fun k : ℕ ↦ ENNReal.ofReal
        (Real.log ((kimLiaoSubseqSub α τ k : ℝ) ^ (1 + 1 / τ) *
            ∏ j ∈ Finset.range k,
              (kimLiaoSubseqSub α τ j : ℝ) ^ (1 / τ) *
                Real.distInt ((kimLiaoSubseqSub α τ j : ℝ) * α)) /
          Real.log ((kimLiaoSubseqSub α τ k : ℝ) *
            (Real.distInt ((kimLiaoSubseqSub α τ k : ℝ) * α))⁻¹)))
        Filter.atTop := by
  change dimH (uniformInhomApproxSet α τ) = liminf (fun i ↦ ENNReal.ofReal
      (Sparse.subLog α τ (kimLiaoSubseqSub α τ) i /
        log ((kimLiaoSubseqSub α τ i : ℝ) * (err α (kimLiaoSubseqSub α τ i))⁻¹))) atTop
  classical
  let q := kimLiaoSubseqSub α τ
  have mem := kimLiaoSubseqSub_mem ha ht hw
  have A := sub_data ha ht h1 (strictMono_kimLiaoSubseqSub ha ht hw) mem
  rw [← A.ratio]
  apply le_antisymm
  · refine A.sub_scales.upper (S := uniformInhomApproxSet α τ) (fun _ hx ↦ hx.1)
      (fun i ↦ lattice (q i)) ?_ ?_
    · exact fun _ hx ↦ (grid_net A hx).mono fun i hi ↦ by
        obtain ⟨x, h, hh⟩ := hi
        exact ⟨x, h, by linarith [rad_pos (τ := τ) ha (A.den_pos i)]⟩
    · exact Eventually.of_forall fun i ↦ lattice_sep (A.den_pos (i + 1))
  · exact sub_tree A h1 mem fun n hn ↦
      ⟨_, (kimLiaoSubseqSub_def α τ _).trans
        (Nat.nth_count (p := (· ∈ kimLiaoSubseqSetSub α τ)) hn)⟩

end

/-! ### Comparing hits at two earlier times -/

section

open Real

theorem small_bound (ht : 1 < τ) :
    ∀ᶠ n : ℕ in atTop, 8 * (n : ℝ) * ((n : ℝ) / 3) ^ (-τ) < 1 := by
  filter_upwards [pow_dom (C := 8 * (3 : ℝ) ^ τ) ht, eventually_gt_atTop 0] with n h hn
  have hp : (0 : ℝ) < n := by positivity
  rw [rpow_one] at h
  rw [rpow_neg (by positivity), div_rpow hp.le (by norm_num)]
  field_simp
  linarith

/-- Two comparisons force the same reduced rational by an integer determinant bound. -/
theorem record_scale (ha : Irrational α) (ht : 1 < τ) :
    ∀ᶠ n : ℕ in atTop, ∀ d b : ℕ, 0 < d → d < n → n ≤ 2 * b → b ≤ n →
      err α d < 2 * ((n : ℝ) - 1) ^ (-τ) →
      err α b < 2 * ((n : ℝ) / 3) ^ (-τ) →
      ∃ q ∈ kimLiaoSubseqSetSup α τ, q < n ∧ (n : ℝ) ≤ 12 * time α τ q := by
  have ht0 : 0 < τ := by linarith
  have hz : Tendsto (fun n : ℕ ↦ 2 * ((n : ℝ) / 3) ^ (-τ)) atTop (𝓝 0) := by
    simpa using ((tendsto_rpow_neg_atTop ht0).comp
      ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_div_const (by norm_num : (0 : ℝ)<3))).const_mul
        (2 : ℝ)
  filter_upwards [small_bound ht, eventually_ge_atTop 4, eventually_large ha hz 2]
    with n hs hn hlarge d b hd hdn hbn hbn' h₁ h₂
  have hn4 : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have hn' : (0 : ℝ) < n := by positivity
  have hd' : (0 : ℝ) < d := by positivity
  let a := Rat.divInt (round (d * α)) (d : ℤ)
  have hq : (0 : ℝ) < a.den := by exact_mod_cast a.pos
  have hqd : a.den ≤ d := Nat.le_of_dvd hd (by
    exact_mod_cast Rat.den_dvd (round ((d : ℝ) * α)) (d : ℤ))
  have hqn : (a.den : ℝ) ≤ (n : ℝ) - 1 := by
    have : (a.den : ℝ) + 1 ≤ n := by exact_mod_cast (show a.den + 1 ≤ n by omega)
    linarith
  have he : |(a.den : ℝ) * α - a.num| ≤ err α d := by
    rw [rat_error]
    refine (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hqd) (abs_nonneg _)).trans_eq ?_
    rw [← abs_of_pos hd', ← abs_mul]
    unfold a err
    rw [Rat.cast_divInt, mul_sub, distInt_def]
    push_cast
    rw [mul_div_cancel₀ _ hd'.ne']
  have h₃ := h₁.trans_le (mul_le_mul_of_nonneg_left
    (rpow_le_rpow_of_nonpos (by positivity : (0 : ℝ)<n / 3)
      (by linarith : (n : ℝ) / 3 ≤ n - 1) (neg_nonpos.mpr ht0.le)) (by norm_num))
  have hr : err α a.den ≤ |(a.den : ℝ) * α - a.num| := distInt_le_abs_sub_int _ _
  have hl := hlarge _ a.pos ((hr.trans he).trans h₃.le)
  have hc : |α - a| < 1 / (2 * (a.den : ℝ) ^ 2) := by
    have hh : 2 * (a.den : ℝ) * |(a.den : ℝ) * α - a.num| < 1 := by
      have h₄ := mul_lt_mul_of_pos_left (he.trans_lt h₃) hq
      linarith [mul_le_mul_of_nonneg_right (show (a.den : ℝ) ≤ n by linarith)
        (by positivity : 0 ≤ ((n : ℝ) / 3) ^ (-τ)), Real.rpow_pos_of_pos (by positivity :
          (0 : ℝ)<n / 3) (-τ)]
    rw [rat_error] at hh
    field_simp
    linarith
  refine ⟨a.den, mem_kimLiaoSubseqSetSup.mpr ⟨conv_large hc hl, ?_⟩, by omega, ?_⟩
  · have h := (hr.trans he).trans_lt (h₁.trans_le (mul_le_mul_of_nonneg_left
      (rpow_le_rpow_of_nonpos hq hqn (neg_nonpos.mpr ht0.le)) (by norm_num)))
    rw [rpow_neg hq.le, ← div_eq_mul_inv, lt_div_iff₀ (by positivity)] at h
    rw [mul_comm]
    exact h
  let p := round ((b : ℝ) * α)
  have hd : |(b : ℝ) * α - p| = err α b := (distInt_def _).symm
  have eq : (a.den : ℤ) * p = (b : ℤ) * a.num := by
    by_contra hne
    have h := determinant hne α
    rw [hd] at h
    have h₄ := mul_le_mul (show (a.den : ℝ) ≤ n by linarith) h₂.le
      (distInt_nonneg _) hn'.le
    have h₅ := mul_le_mul (Nat.cast_le (α := ℝ) |>.mpr hbn') (he.trans h₃.le)
      (abs_nonneg _) hn'.le
    linarith [mul_pos hn' (rpow_pos_of_pos (by positivity : (0 : ℝ)<n / 3) (-τ))]
  have eq' : (a.den : ℝ) * err α b = b * |(a.den : ℝ) * α - a.num| := by
    have hh : (a.den : ℝ) * p = (b : ℝ) * a.num := by exact_mod_cast eq
    rw [← hd]
    rw [← abs_of_pos hq, ← abs_mul, abs_of_pos hq,
      ← abs_of_nonneg (Nat.cast_nonneg (α := ℝ) b), ← abs_mul, Nat.abs_cast]
    congr 1
    linarith
  have hpos := err_pos ha a.pos
  have hbnR : (n : ℝ) ≤ 2 * b := by exact_mod_cast hbn
  have key : (n : ℝ) * err α a.den ≤ 4 * a.den * ((n : ℝ) / 3) ^ (-τ) := by
    have h₄ := mul_le_mul hbnR hr hpos.le (by positivity)
    linarith [mul_lt_mul_of_pos_left h₂ hq]
  have hi : ((n : ℝ) / 12) ^ (τ + 1) ≤ (a.den : ℝ) / err α a.den := by
    rw [rpow_add (by positivity), rpow_one, le_div_iff₀ hpos]
    have hh := rpow_le_rpow (by positivity : (0 : ℝ) ≤ n / 12)
      (by linarith : (n : ℝ) / 12 ≤ n / 3) ht0.le
    rw [rpow_neg (by positivity), ← div_eq_mul_inv, le_div_iff₀ (by positivity)] at key
    linarith [mul_le_mul_of_nonneg_right hh (mul_pos hn' hpos).le]
  have hc' := rpow_le_rpow (by positivity) hi (by positivity : (0 : ℝ) ≤ 1 / (τ + 1))
  rw [← rpow_mul (by positivity), one_div, mul_inv_cancel₀ (by positivity), rpow_one] at hc'
  unfold time
  rw [one_div]
  linarith

theorem record_exists (ha : Irrational α) (ht : 1 < τ) {y : ℝ}
    (hy : y ∈ uniformInhomApproxSet α τ) :
    ∀ᶠ n : ℕ in atTop, distInt (n * α - y) < (n : ℝ) ^ (-τ) →
      ∃ q ∈ kimLiaoSubseqSetSup α τ, q < n ∧ (n : ℝ) ≤ 12 * time α τ q := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp hy.2
  filter_upwards [record_scale ha ht, eventually_ge_atTop (2 * N + 4)] with n h hn hd
  have h3 : (3 : ℝ) ≤ n := by exact_mod_cast (show 3 ≤ n by omega)
  obtain ⟨i, hi, hi', hi''⟩ := hN (n - 1) (by omega)
  obtain ⟨j, hj, hj', hj''⟩ := hN (n / 2) (by omega)
  have hcut : (n : ℝ) / 3 ≤ ((n / 2 : ℕ) : ℝ) := by
    have : (n : ℝ) ≤ 3 * ((n / 2 : ℕ) : ℝ) := by exact_mod_cast (show n ≤ 3 * (n / 2) by omega)
    linarith
  apply h (n - i) (n - j) (by omega) (by omega) (by omega) (by omega)
  · rw [Nat.cast_sub (show 1 ≤ n by omega), Nat.cast_one] at hi''
    have hl := hd.trans_le (rpow_le_rpow_of_nonpos (by linarith : (0 : ℝ)<n - 1)
      (by linarith : (n : ℝ) - 1 ≤ n) (by linarith))
    exact (close_diff (α:=α) (y:=y) (by omega : i ≤ n)).trans_lt (by linarith)
  · have hl := hd.trans_le (rpow_le_rpow_of_nonpos (by linarith : (0 : ℝ)<n / 3)
      (by linarith : (n : ℝ) / 3 ≤ n) (by linarith))
    have hr := hj''.trans_le (rpow_le_rpow_of_nonpos (by linarith) hcut (by linarith))
    exact (close_diff (α:=α) (y:=y) (by omega : j ≤ n)).trans_lt (by linarith)

variable {q : ℕ → ℕ}

theorem time_le (ha : Irrational α) (ht : 0 < τ) {m n : ℕ}
    (hm : 0 < m) (hle : m ≤ n) (he : err α n ≤ err α m) :
    time α τ m ≤ time α τ n := by
  have hp := err_pos ha (hm.trans_le hle)
  unfold time
  exact rpow_le_rpow (div_nonneg (by positivity) (err_pos ha hm).le)
    (by gcongr) (by positivity)

theorem earlier (A : Sparse α τ q) :
    ∀ᶠ i in atTop, ∀ j ≤ i, time α τ (q j) ≤ time α τ (q i) := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp A.gap_antitone
  have h : ∀ᶠ i in atTop, ∀ j ∈ Iio N, time α τ (q j) ≤ time α τ (q i) :=
    (eventually_all_finite (finite_Iio N)).mpr fun j _ ↦
      ((tendsto_time A.irr A.pos).comp A.mono.tendsto_atTop).eventually_ge_atTop _
  filter_upwards [h] with i hi j hj
  by_cases h' : j < N
  · exact hi j h'
  rcases hj.eq_or_lt with rfl|hij
  · exact le_rfl
  exact time_le A.irr A.pos (A.den_pos j) (A.mono.monotone hij.le) (hN j (by omega) i hij).1

/-- Bound the last relevant hit before the next selected denominator. -/
theorem last_hit (A : Sparse α τ q) (ht : 1 < τ) {y : ℝ}
    (hy : y ∈ uniformInhomApproxSet α τ)
    (all : ∀ n ∈ kimLiaoSubseqSetSup α τ, ∃ i, q i = n) :
    ∀ᶠ k in atTop, ∃ n : ℕ, (n : ℝ) ≤ 12 * time α τ (q k) ∧
      distInt (n * α - y) < ((q (k + 1) : ℝ) / 3) ^ (-τ) := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp (record_exists A.irr ht hy)
  obtain ⟨M, hM⟩ := eventually_atTop.mp hy.2
  filter_upwards [earlier A, A.mono.tendsto_atTop.eventually_ge_atTop (M + 3),
    ((tendsto_time A.irr A.pos).comp A.mono.tendsto_atTop).eventually_ge_atTop (N : ℝ)]
    with k h hk hk'
  have hi : q k < q (k + 1) := A.mono k.lt_succ_self
  obtain ⟨n, hn, hn', hd⟩ := hM (q (k + 1) - 1) (by omega)
  have hp : (0 : ℝ) < n := by positivity
  refine ⟨n, ?_, hd.trans_le (rpow_le_rpow_of_nonpos (by have := A.den_pos (k + 1); positivity)
    ?_ (by linarith))⟩
  · by_cases hnN : n < N
    · have hle : (n : ℝ) ≤ time α τ (q k) := (Nat.cast_le.mpr hnN.le).trans hk'
      linarith
    obtain ⟨m, hm, hm', he⟩ := hN n (le_of_not_gt hnN)
      (hd.trans_le (rpow_le_rpow_of_nonpos hp (Nat.cast_le.mpr hn') (by linarith)))
    obtain ⟨j, rfl⟩ := all m hm
    have hj := A.mono.lt_iff_lt.mp (show q j < q (k + 1) by omega)
    linarith [h j (by omega)]
  · have h3 : (3 : ℝ) ≤ q (k + 1) := by exact_mod_cast (show 3 ≤ q (k + 1) by omega)
    rw [Nat.cast_sub (by omega), Nat.cast_one]
    linarith

end

/-! ### The supercritical construction -/

section

open Real Scales

variable {q : ℕ → ℕ}

theorem super_far (A : Sparse α τ q) (ht : 1 < τ)
    (mem : ∀ i, q i ∈ kimLiaoSubseqSetSup α τ) :
    ∀ᶠ i in atTop, ∀ j > i, 32 * time α τ (q i) ≤ q j ∧
      16 * time α τ (q i) ≤ time α τ (q j) := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp A.time_bound
  filter_upwards [A.far, A.mono.tendsto_atTop.eventually (super_small A.irr ht 64),
    eventually_ge_atTop N] with i hi he hn j hj
  have hh : 32 * time α τ (q i) ≤ q j := by
    apply le_of_mul_le_mul_right _ (err_pos A.irr (A.den_pos i))
    linarith [balance A.irr A.pos (A.den_pos i), he (mem i), hi j hj]
  exact ⟨hh, by linarith [hN j (by omega)]⟩

theorem sup_tree (A : Sparse α τ q) (ht : 1 < τ)
    (mem : ∀ i, q i ∈ kimLiaoSubseqSetSup α τ) :
    Scales.value (fun k ↦ rad α τ (q k)) (fun k ↦ τ / (τ + 1) * Sparse.supLog α τ q k) ≤
      dimH (uniformInhomApproxSet α τ) := by
  classical
  let r := fun i ↦ rad α τ (q i)
  let g := fun i ↦ err α (q i)
  let t := fun i ↦ time α τ (q i)
  have D : Scales r g _ := A.sup_scales
  have tlim : Tendsto t atTop atTop := (tendsto_time A.irr A.pos).comp A.mono.tendsto_atTop
  have hα : 0 < Int.fract α := (Int.fract_nonneg α).lt_of_ne' fun h ↦
    A.irr.ne_rat (⌊α⌋ : ℚ) (by push_cast; exact sub_eq_zero.mp h)
  obtain ⟨N, hN⟩ := eventually_atTop.mp ((A.gap_antitone.and (super_far A ht mem)).and
    ((tlim.eventually_ge_atTop 16).and (D.small (min (Int.fract α) (1 - Int.fract α))
      (lt_min hα (sub_pos.mpr (Int.fract_lt_one _))))))
  refine D.lower (N := N) (fun i j hi hj ↦ (hN i hi).1.1 j hj) ?_
  intro K e
  have kn (n) := ((e.2 _).mp ⟨n, rfl⟩).1
  let P := fun n ↦ {x : ℝ | window x (r (K n)) ∧
    ∃ (a : ℕ) (p : ℤ), 1 ≤ a ∧ (a : ℝ) ≤ t (K n) / 16 ∧
      (∀ j, n = j + 1 → (a : ℝ) ≤ t (K j)) ∧ x = a * α - p}
  refine ⟨⟨P, ?_, ?_, ?_⟩⟩
  · refine ⟨Int.fract α, ?_, 1, ⌊α⌋, le_rfl, ?_, by simp, by rw [Nat.cast_one, one_mul]; rfl⟩
    · intro y hy
      have h := (hN _ (kn 0)).2.2
      have hu := h.trans_le (min_le_left _ _)
      have hl := h.trans_le (min_le_right _ _)
      have := abs_le.mp hy
      constructor <;> linarith [D.rad_pos (K 0)]
    · push_cast
      linarith [(hN _ (kn 0)).2.1]
  · rintro n x ⟨hw, a, p, ha, ha', _, hx⟩
    let i := K n
    let j := K (n + 1)
    have hij : i < j := e.1 n.lt_succ_self
    obtain ⟨⟨hgap, hfar⟩, _, _⟩ := hN i (kn n)
    have hr : r j ≤ 8 * g i := (hgap j hij).2
    have htime : 16 * t i ≤ t j := (hfar j hij).2
    have hp : 0 < t i := time_pos A.irr (A.den_pos i)
    have hq : (0 : ℝ) < q i := by exact_mod_cast A.den_pos i
    have hg := D.gap_pos i
    have hs := (e.2 i).mp ⟨n, rfl⟩
    have hc : 4096 * g i ≤ r i := hs.2
    let z : ℤ := round (q i * α)
    let d : ℝ := q i * α - z
    have he : |d| = g i := (distInt_def _).symm
    refine ⟨fun l ↦ x + l.val * d, ?_, ?_⟩
    · intro l
      have hl := (mul_le_mul_of_nonneg_right (Nat.cast_le (α:=ℝ) |>.mpr l.isLt.le)
        hg.le).trans (D.branch_bounds hs.2).2.1
      have hm : |x + l.val * d - x| + r j / 64 ≤ r i / 64 := by
        rw [add_sub_cancel_left, abs_mul, Nat.abs_cast, he]
        linarith
      have htq : (l.val : ℝ) * q i ≤ t i / 1024 := by
        apply le_of_mul_le_mul_right _ hg
        have eq : t i * g i = q i * r i := balance A.irr A.pos (A.den_pos i)
        linarith [mul_le_mul_of_nonneg_left hl hq.le]
      have hle : ((a + l.val * q i : ℕ) : ℝ) ≤ t i := by
        push_cast
        change (a : ℝ) ≤ t i / 16 at ha'
        linarith
      refine ⟨⟨hw.move hm, a + l.val * q i, p + l.val * z, by omega, ?_, ?_, ?_⟩, hm⟩
      · change _ ≤ t j / 16
        linarith
      · intro k hk
        rw [show k = n by omega]
        exact hle
      · unfold d
        rw [hx]
        push_cast
        ring
    · intro u v h
      have hn : (u.val : ℤ) ≠ v.val := by
        exact_mod_cast (show u.val ≠ v.val from fun hh ↦ h (Fin.ext hh))
      have h' := int_gap hn
      push_cast at h'
      rw [show x + u.val * d - (x + v.val * d) = ((u.val : ℝ) - v.val) * d by ring, abs_mul, he]
      exact le_mul_of_one_le_left hg.le h'
  · intro y hy
    refine ⟨?_, ?_⟩
    · obtain ⟨x, ⟨hw, _⟩, h⟩ := hy 0
      exact hw y h
    filter_upwards [eventually_gt_atTop 0, (tendsto_natCast_atTop_atTop
      (R:=ℝ)).eventually_ge_atTop (t (K 0))] with Q hQ hQ'
    have hex : ∃ n : ℕ, (Q : ℝ) < t (K n) :=
      ((tlim.comp e.1.tendsto_atTop).eventually_gt_atTop (Q : ℝ)).exists
    let n := Nat.find hex
    have hn : (Q : ℝ) < t (K n) := Nat.find_spec hex
    obtain ⟨x, ⟨_, a, p, ha, _, hp, hx⟩, hd⟩ := hy n
    have hn0 : n ≠ 0 := by rintro h; rw [h] at hn; linarith
    have hprev : t (K (n - 1)) ≤ Q :=
      le_of_not_gt (Nat.find_min hex (show n - 1 < n by omega))
    have hle := (hp (n - 1) (by omega)).trans hprev
    refine ⟨a, ha, by exact_mod_cast hle, (distInt_le_abs_sub_int _ p).trans_lt ?_⟩
    rw [sub_right_comm, ← hx, abs_sub_comm]
    have hr : r (K n) ≤ (Q : ℝ) ^ (-τ) :=
      rpow_le_rpow_of_nonpos (by positivity) hn.le (neg_nonpos.mpr A.pos.le)
    linarith [D.rad_pos (K n)]

end

/-! ### Separated orbit centers and the supercritical formula -/

section

open Real
variable {q : ℕ → ℕ}

/-- Distinct short orbit segments are separated by the current return error. -/
theorem orbit_sep (ha : Irrational α) {m d : ℕ} (hm : 0 < m) (hd : 0 < d)
    (hg : Good α m) (hp : ((d : ℝ) + m) * err α m ≤ 1) :
    err α m ≤ err α d := by
  obtain ⟨a, rfl, he⟩ := hg
  let p := round ((d : ℝ) * α)
  have hq : (0 : ℝ) < a.den := by positivity
  by_contra! h
  have herr : |(d : ℝ) * α - p| = err α d := (distInt_def _).symm
  have heq : (a.den : ℤ) * p = d * a.num := by
    by_contra hne
    have hb := determinant hne α
    rw [he, herr] at hb
    linarith [mul_lt_mul_of_pos_left h hq]
  have hl : a.den ≤ d := by
    have hv := a.isCoprime_num_den.symm.dvd_of_dvd_mul_left
      (show (a.den : ℤ) ∣ a.num * d by rw [mul_comm, ← heq]; exact dvd_mul_right _ _)
    exact Nat.le_of_dvd hd (by exact_mod_cast hv)
  have hh : (a.den : ℝ) * err α d = d * err α a.den := by
    have heq' : (a.den : ℝ) * p = d * a.num := by exact_mod_cast heq
    rw [← he, ← herr]
    rw [← abs_of_pos hq, ← abs_mul, abs_of_pos hq,
      ← abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) d), ← abs_mul, Nat.abs_cast]
    congr 1
    linarith
  exact (mul_lt_mul_of_pos_left h hq).not_ge
    ((mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hl) (err_pos ha hm).le).trans_eq hh.symm)

def centers (α t : ℝ) : Set ℝ := {x | ∃ (n : ℕ) (p : ℤ), (n : ℝ) ≤ 12 * t ∧ x = n * α - p}

theorem centers_sep (A : Sparse α τ q) (ht : 1 < τ)
    (mem : ∀ i, q i ∈ kimLiaoSubseqSetSup α τ) :
    ∀ᶠ i in atTop, ∀ x ∈ centers α (time α τ (q i)),
      ∀ z ∈ centers α (time α τ (q i)), x ≠ z → err α (q i) ≤ |x - z| := by
  filter_upwards [A.good, A.time_bound, A.mono.tendsto_atTop.eventually
    (super_small A.irr ht 64)] with i hi hb hs
  have ht' : 0 < time α τ (q i) := time_pos A.irr (A.den_pos _)
  have hh : (12 * time α τ (q i) + q i) * err α (q i) ≤ 1 := by
    have h' := hs (mem i)
    linarith [balance A.irr A.pos (A.den_pos i),
      mul_le_mul_of_nonneg_right hb (err_pos A.irr (A.den_pos i)).le,
      mul_pos ht' (err_pos A.irr (A.den_pos i))]
  have sep (n m : ℕ) (p l : ℤ) (hn : (n : ℝ) ≤ 12 * time α τ (q i)) (hm : m < n) :
      err α (q i) ≤ |(n * α - p) - (m * α - l)| := by
    have hle := (Nat.cast_le (α:=ℝ) |>.mpr (Nat.sub_le n m)).trans hn
    refine (orbit_sep A.irr (A.den_pos _) (Nat.sub_pos_of_lt hm) hi
      ((mul_le_mul_of_nonneg_right (add_le_add_left hle _)
        (err_pos A.irr (A.den_pos i)).le).trans hh)).trans
      ((distInt_le_abs_sub_int _ (p - l)).trans_eq ?_)
    rw [Nat.cast_sub hm.le, Int.cast_sub]
    congr 1; ring
  rintro _ ⟨n, p, hn, rfl⟩ _ ⟨m, l, hm, rfl⟩ h
  rcases lt_trichotomy m n with hmn|rfl|hmn
  · exact sep n m p l hn hmn
  · have hv : l ≠ p := by rintro rfl; contradiction
    rw [show (m : ℝ) * α - p - (m * α - l) = (l : ℝ) - p by ring]
    exact (distInt_le_half _).trans ((by norm_num : (1 : ℝ) / 2 ≤ 1).trans (int_gap hv))
  · rw [abs_sub_comm]
    exact sep m n l p hm hmn

theorem lift_grid {m n : ℕ} {y : ℝ} (hm : 0 < m) (hg : Good α m)
    (hn : 2 * n ≤ m) (hnear : distInt (n * α - y) < ((m : ℝ) / 3) ^ (-τ))
    (hT : 8 * (m : ℝ) * ((m : ℝ) / 3) ^ (-τ) < 1)
    (hw : err α m ≤ 2 * rad α τ m) (hs : 64 * m * rad α τ m < 1)
    (hnet : ∃ z ∈ lattice m, |y - z| ≤ 3 * rad α τ m) :
    ∃ p : ℤ, |y - (n * α - p)| ≤ 4 * rad α τ m := by
  obtain ⟨a, rfl, he⟩ := hg
  have hp : (0 : ℝ) < a.den := by positivity
  obtain ⟨l, p, hl, _, hb⟩ := rational_hit he hm n y
  have herr : (n : ℝ) * err α a.den / a.den ≤ rad α τ a.den := by
    rw [div_le_iff₀ hp]
    have hh : 2 * (n : ℝ) ≤ a.den := by exact_mod_cast hn
    have h0 := show 0 ≤ err α a.den from distInt_nonneg _
    linarith [mul_le_mul_of_nonneg_left hw hp.le, mul_le_mul_of_nonneg_right hh h0]
  obtain ⟨z, hz, hy⟩ := hnet
  let w := (l : ℝ) / a.den
  have hdiff : w = z := by
    by_contra h
    have hd := lattice_sep hm w ⟨l, rfl⟩ z hz h
    have hu : |w - z| < ((a.den : ℝ) / 3) ^ (-τ) + 4 * rad α τ a.den :=
      (abs_sub_le w y z).trans_lt (by unfold w; linarith)
    have hm' := mul_lt_mul_of_pos_left (hd.trans_lt hu) hp
    rw [mul_inv_cancel₀ hp.ne'] at hm'
    linarith [mul_pos hp (rpow_pos_of_pos (by positivity : (0 : ℝ)<a.den / 3) (-τ))]
  refine ⟨p, (abs_sub_le y z _).trans ?_⟩
  have heq : |z - (n * α - p)| = (n : ℝ) * err α a.den / a.den := by
    rw [← hdiff]
    unfold w
    rw [← hl, ← he, rat_error, mul_left_comm (n : ℝ), mul_div_cancel_left₀ _ hp.ne',
      show (n:ℝ)*a-p-(n*α-p) = n*((a:ℝ)-α) by ring, abs_mul, Nat.abs_cast, abs_sub_comm]
  linarith

/-- Supercritical dimension formula in terms of the selected denominators. -/
public theorem sup_formula (ha : Irrational α) (ht : 1 < τ)
    (hw : ENNReal.ofReal τ < simultaneousExponent ![α]) :
    dimH (uniformInhomApproxSet α τ) =
      Filter.liminf (fun k : ℕ ↦ ENNReal.ofReal
        (-Real.log (∏ j ∈ Finset.range k,
            (kimLiaoSubseqSup α τ j : ℝ) *
              Real.distInt ((kimLiaoSubseqSup α τ j : ℝ) * α) ^ (1 / τ)) /
          Real.log ((kimLiaoSubseqSup α τ k : ℝ) *
            (Real.distInt ((kimLiaoSubseqSup α τ k : ℝ) * α))⁻¹)))
        Filter.atTop := by
  change dimH (uniformInhomApproxSet α τ) = liminf (fun i ↦ ENNReal.ofReal
      (Sparse.supLog α τ (kimLiaoSubseqSup α τ) i /
        log ((kimLiaoSubseqSup α τ i : ℝ) * (err α (kimLiaoSubseqSup α τ i))⁻¹))) atTop
  classical
  let q := kimLiaoSubseqSup α τ
  have mem := kimLiaoSubseqSup_mem ha hw
  have A : Sparse α τ q := sup_data ha ht (strictMono_kimLiaoSubseqSup ha hw) mem
  have all : ∀ n ∈ kimLiaoSubseqSetSup α τ, ∃ i, q i = n :=
    fun n hn ↦ ⟨_, (kimLiaoSubseqSup_def α τ _).trans
      (Nat.nth_count (p := (· ∈ kimLiaoSubseqSetSup α τ)) hn)⟩
  rw [← A.ratio]
  refine le_antisymm ?_ (sup_tree A ht mem)
  let T := fun k : ℕ ↦ centers α (time α τ (q (k - 1)))
  refine A.sup_scales.upper (S := uniformInhomApproxSet α τ) (fun _ hx ↦ hx.1) T ?_ ?_
  · intro y hy
    have ev := last_hit A ht hy all
    obtain ⟨N, hN⟩ := eventually_atTop.mp (ev.and (super_far A ht mem))
    filter_upwards [eventually_gt_atTop N, A.good, A.wide, grid_net A hy,
      A.mono.tendsto_atTop.eventually (small_bound ht),
      A.mono.tendsto_atTop.eventually (super_small ha ht 64)] with k hk hg hw' hn hs hu
    have he : k - 1 + 1 = k := by omega
    obtain ⟨hh, hf⟩ := hN (k - 1) (by omega)
    rw [he] at hh
    obtain ⟨n, htn, hd⟩ := hh
    have hfar := (hf k (by omega)).1
    have ht' : 0 < time α τ (q (k - 1)) := time_pos ha (A.den_pos _)
    have hle : 2 * n ≤ q k := by
      exact_mod_cast (show 2 * (n : ℝ) ≤ q k by linarith)
    obtain ⟨p, hp⟩ := lift_grid (A.den_pos k) hg hle hd hs hw' (hu (mem k)) hn
    exact ⟨_, ⟨n, p, htn, rfl⟩, hp⟩
  · simpa only [T, Nat.add_sub_cancel] using centers_sep A ht mem

end

-- A Liouville number in the unit interval realizes the hypotheses with τ = 2.
example : ∃ α τ : ℝ, α ∈ Ico (0 : ℝ) 1 ∧ Irrational α ∧
    1 < simultaneousExponent ![α] ∧ 0 < τ ∧ 1 < τ ∧
    ENNReal.ofReal τ < simultaneousExponent ![α] := by
  obtain ⟨α, ha, hl⟩ := dense_liouville.inter_open_nonempty (Ioo (0 : ℝ) 1)
    isOpen_Ioo (nonempty_Ioo.mpr zero_lt_one)
  have h : Liouville α := hl
  have hw := le_simultaneousExponent_of_infinite
    ((h.liouvilleWith 5).simultaneous_infinite (w := 3) (by norm_num))
  refine ⟨α, 2, Ioo_subset_Ico_self ha, h.irrational, lt_of_lt_of_le ?_ hw, by norm_num,
    by norm_num, lt_of_lt_of_le ?_ hw⟩
  · norm_num
  · exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mpr (by norm_num)

end PaperLib.KimLiao
