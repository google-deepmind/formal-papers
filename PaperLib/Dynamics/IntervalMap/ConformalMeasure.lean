module

public import PaperLib.Dynamics.IntervalMap.TransferOperator

import Mathlib.Analysis.BoundedVariation
import Mathlib.Analysis.Normed.Module.WeakDual
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.MeasureTheory.Integral.RieszMarkovKakutani.Compact

/-!
# Continuous Extension and Patterson–Sullivan Conformal Measures on $[0, 1)$

Under standard Lean axioms, continuous extension of bounded-variation functions on $[0, 1)$ and
Patterson–Sullivan
construction of non-atomic conformal eigenmeasures for piecewise strictly monotone interval maps
`Dynamics.IsPiecewiseMonotoneWith T b`:
1. Continuous extension `Dynamics.exists_continuousOn_Icc_of_continuousOn_Ico_boundedVariationOn`
   of a continuous bounded-variation function on $[0, 1)$ to $[0, 1]$.
2. Patterson–Sullivan non-atomic Borel probability conformal eigenmeasure
   `Dynamics.IsPiecewiseMonotoneWith.exists_conformal_eigenmeasure` for topologically exact
   piecewise strictly monotone maps under the gap `potentialTopRate T φ < transferVolRate T φ`.
3. Positive witness `Dynamics.exists_conformal_eigenmeasure_betaMap_two_zero` for `betaMap 2`.

## Main declarations

* `Dynamics.exists_continuousOn_Icc_of_continuousOn_Ico_boundedVariationOn`: continuous extension
  of continuous bounded-variation functions from $[0, 1)$ to $[0, 1]$.
* `Dynamics.IsPiecewiseMonotoneWith.exists_conformal_eigenmeasure`: Patterson–Sullivan non-atomic
  conformal eigenmeasure with eigenvalue `transferVolRate T φ` and full open-interval support.
* `Dynamics.exists_conformal_eigenmeasure_betaMap_two_zero`: non-vacuity witness for `betaMap 2`
  with zero potential.
-/

@[expose] public section

namespace Dynamics

section PattersonSullivan
open Filter Function MeasureTheory Set Topology

private lemma rpow_pow_inv_cancel {x : ℝ} (hx : 0 ≤ x) {n : ℕ} (hn : n ≠ 0) :
    (x ^ n) ^ ((n : ℝ)⁻¹) = x := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hx, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hn),
    Real.rpow_one]

private lemma setIntegral_Ico_const (r : ℝ) : ∫ _x in Ico (0 : ℝ) 1, r = r := by
  rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Ico, sub_zero,
    ENNReal.ofReal_one, ENNReal.toReal_one, one_mul]

/-- Any continuous function `φ` of bounded variation on $[0, 1)$ extends to a continuous function
`φ'` on $[0, 1]$ agreeing with `φ` on $[0, 1)$. -/
theorem exists_continuousOn_Icc_of_continuousOn_Ico_boundedVariationOn {φ : ℝ → ℝ}
    (hcont : ContinuousOn φ (Ico (0 : ℝ) 1)) (hbv : BoundedVariationOn φ (Ico (0 : ℝ) 1)) :
    ∃ φ' : ℝ → ℝ, ContinuousOn φ' (Icc (0 : ℝ) 1) ∧ EqOn φ' φ (Ico (0 : ℝ) 1) := by
  classical
  obtain ⟨L, hL⟩ := hbv.exists_tendsto_left 1
  rw [inter_eq_left.mpr fun (_ : ℝ) (hx : _ ∈ Ico (0 : ℝ) 1) ↦ hx.2] at hL
  let φ' : ℝ → ℝ := fun x ↦ if x = 1 then L else φ x
  have heq : EqOn φ' φ (Ico (0 : ℝ) 1) := fun _ hx ↦ ite_eq_right_iff.mpr fun h ↦ absurd h hx.2.ne
  refine ⟨φ', fun x hx ↦ ?_, heq⟩
  rcases eq_or_lt_of_le hx.2 with rfl | hx1
  · have hins : Icc (0 : ℝ) 1 = insert 1 (Ico (0 : ℝ) 1) := by
      ext y; simp only [mem_Icc, mem_insert_iff, mem_Ico]; constructor
      · exact fun ⟨h0, h1⟩ ↦ (eq_or_lt_of_le h1).imp id fun h ↦ ⟨h0, h⟩
      · rintro (rfl | ⟨h0, h1⟩) <;> [exact ⟨zero_le_one, le_rfl⟩; exact ⟨h0, h1.le⟩]
    rw [hins, continuousWithinAt_insert_self, ContinuousWithinAt, show φ' 1 = L by simp [φ']]
    exact hL.congr' (eventually_nhdsWithin_of_forall fun _ hy ↦ (heq hy).symm)
  · have hsub : Icc (0 : ℝ) 1 ∩ Iio 1 = Ico (0 : ℝ) 1 := by
      ext y; exact ⟨fun ⟨⟨h0, _⟩, h1⟩ ↦ ⟨h0, h1⟩, fun ⟨h0, h1⟩ ↦ ⟨⟨h0, h1.le⟩, h1⟩⟩
    have hcw := (hcont x ⟨hx.1, hx1⟩).congr heq (heq ⟨hx.1, hx1⟩)
    rwa [← hsub, continuousWithinAt_inter (isOpen_Iio.mem_nhds hx1)] at hcw

private lemma exists_patterson_small_term {c a : ℕ → ℝ} {lam : ℝ}
    (hc_nn : ∀ n, 0 ≤ c n) (hc0 : c 0 = 1) (ha_pos : ∀ n, 0 < a n) (ha0 : a 0 = 1)
    (ha_ratio : Tendsto (fun n ↦ a (n + 1) / a n) atTop (nhds 1)) (hlam : 0 < lam)
    (hbdd : IsBoundedUnder (· ≤ ·) atTop (fun n : ℕ ↦ (c n) ^ ((n : ℝ)⁻¹)))
    (hlim : Filter.limsup (fun n : ℕ ↦ (c n) ^ ((n : ℝ)⁻¹)) atTop = lam)
    {δ : ℝ} (hδ : 0 < δ) (M₀ : ℕ) :
    ∃ M ≥ max M₀ 1, a M * lam⁻¹ ^ M * c M <
      δ * ∑ n ∈ Finset.range M, a n * lam⁻¹ ^ n * c n := by
  let d : ℕ → ℝ := fun n ↦ a n * lam⁻¹ ^ n * c n
  let S : ℕ → ℝ := fun M ↦ ∑ n ∈ Finset.range M, d n
  have hd_nn : ∀ n, 0 ≤ d n := fun n ↦
    mul_nonneg (mul_nonneg (ha_pos n).le (by positivity)) (hc_nn n)
  have hS_ge1 : ∀ M ≥ 1, 1 ≤ S M := fun M hM ↦
    (by simp [d, ha0, hc0] : d 0 = 1) ▸
      Finset.single_le_sum (fun n _ ↦ hd_nn n) (Finset.mem_range.mpr (by omega : 0 < M))
  by_contra hall; push Not at hall
  let N₀ := max M₀ 1
  have hS_grow : ∀ m, (1 + δ) ^ m ≤ S (N₀ + m) := fun m ↦ by
    induction m with
    | zero => simpa using hS_ge1 N₀ (le_max_right _ _)
    | succ m ih =>
      have hstep := hall (N₀ + m) (by omega)
      rw [show N₀ + (m + 1) = N₀ + m + 1 by omega, show S (N₀ + m + 1) =
        S (N₀ + m) + d (N₀ + m) from Finset.sum_range_succ d _, pow_succ]; nlinarith
  let q : ℝ := 1 + δ / 2; let η : ℝ := Real.sqrt q
  have hq1 : 1 < q := by dsimp [q]; linarith
  have hη1 : 1 < η := by simpa using Real.sqrt_lt_sqrt zero_le_one hq1
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp (ha_ratio.eventually (Iio_mem_nhds hη1))
  have ha_le : ∀ n ≥ N₁, a n ≤ (a N₁ / η ^ N₁) * η ^ n := fun n hn ↦ by
    induction n, hn using Nat.le_induction with
    | base => rw [div_mul_cancel₀ _ (pow_pos (by linarith) N₁).ne']
    | succ m hm ih =>
      have h1 := (div_le_iff₀ (ha_pos m)).mp (hN₁ m hm).le
      rw [pow_succ]; nlinarith [ih, show 0 < η by linarith]
  obtain ⟨N₂, hN₂⟩ := eventually_atTop.mp
    (eventually_lt_of_limsup_lt (hlim.symm ▸ (lt_mul_iff_one_lt_left hlam).mpr hη1) hbdd)
  let C₁ := a N₁ / η ^ N₁
  have hdn_le : ∀ n ≥ max (max N₀ N₁) (max N₂ 1), d n ≤ C₁ * q ^ n := fun n hn ↦ by
    have hcn : c n ≤ (η * lam) ^ n := by
      have hp := Real.rpow_le_rpow (Real.rpow_nonneg (hc_nn n) _)
        (hlim ▸ hN₂ n (by omega)).le (Nat.cast_nonneg n)
      rwa [← Real.rpow_mul (hc_nn n),
        inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (by omega)), Real.rpow_one, Real.rpow_natCast] at hp
    have hprod : η ^ n * lam⁻¹ ^ n * (η * lam) ^ n = q ^ n := by
      rw [← mul_pow, ← mul_pow, show η * lam⁻¹ * (η * lam) = η * η by field_simp [hlam.ne'],
        Real.mul_self_sqrt (by linarith)]
    have hη0 : 0 < η := by linarith
    have haN₁ : 0 < a N₁ := ha_pos N₁
    have h2 : 0 ≤ C₁ * η ^ n * lam⁻¹ ^ n := by dsimp only [C₁]; positivity
    exact (mul_le_mul (mul_le_mul_of_nonneg_right (ha_le n (by omega)) (by positivity)) hcn
      (hc_nn n) h2).trans_eq (by rw [← hprod]; ring)
  have hgt : 1 < (1 + δ) / q := (one_lt_div (by linarith : 0 < q)).mpr (by dsimp [q]; linarith)
  obtain ⟨n, hn⟩ := ((tendsto_pow_atTop_atTop_of_one_lt hgt).eventually_gt_atTop
    (C₁ * (1 + δ) ^ N₀ / δ)).exists_forall_of_atTop
  let m := max n (max (max N₀ N₁) (max N₂ 1))
  have hN₀m : N₀ ≤ m := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_right _ _))
  have hlow : δ * (1 + δ) ^ (m - N₀) ≤ d m :=
    (mul_le_mul_of_nonneg_left (by simpa only [Nat.add_sub_cancel' hN₀m] using hS_grow (m - N₀))
      hδ.le).trans (hall m hN₀m)
  have hup := hdn_le m (le_max_right _ _)
  have hpow_eq : (1 + δ) ^ m = (1 + δ) ^ N₀ * (1 + δ) ^ (m - N₀) := by
    rw [← pow_add, Nat.add_sub_cancel' hN₀m]
  have hmul_le : ((1 + δ) / q) ^ m ≤ C₁ * (1 + δ) ^ N₀ / δ := by
    rw [div_pow, div_le_div_iff₀ (pow_pos (by linarith) m) hδ]
    have h1 : δ * (1 + δ) ^ m ≤ (1 + δ) ^ N₀ * (C₁ * q ^ m) := by
      rw [hpow_eq]; nlinarith [pow_pos (by linarith : (0 : ℝ) < 1 + δ) N₀]
    linarith
  linarith [hn m (le_max_left _ _)]

private lemma exists_patterson_partial_sums {c : ℕ → ℝ} (hc_nn : ∀ n, 0 ≤ c n) (hc0 : c 0 = 1)
    {M_c : ℝ} (hMc : ∀ n, c n ≤ M_c ^ n) (hMc1 : 1 ≤ M_c) {lam : ℝ} (hlam : 0 < lam)
    (hlim : Filter.limsup (fun n : ℕ ↦ (c n) ^ ((n : ℝ)⁻¹)) atTop = lam) :
    ∃ (a : ℕ → ℝ) (N : ℕ → ℕ), (∀ n, 0 < a n) ∧ a 0 = 1 ∧
      Tendsto (fun n ↦ a (n + 1) / a n) atTop (nhds 1) ∧ (∀ j, 1 ≤ N j) ∧
      Tendsto N atTop atTop ∧
      Tendsto (fun j ↦ ∑ n ∈ Finset.range (N j), a n * lam⁻¹ ^ n * c n) atTop atTop ∧
      Tendsto (fun j ↦ (a (N j) * lam⁻¹ ^ (N j) * c (N j)) /
        ∑ n ∈ Finset.range (N j), a n * lam⁻¹ ^ n * c n) atTop (nhds 0) := by
  classical
  have hbdd : IsBoundedUnder (· ≤ ·) atTop (fun n : ℕ ↦ (c n) ^ ((n : ℝ)⁻¹)) :=
    isBoundedUnder_of ⟨M_c, fun n ↦ by
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · simpa using hMc1
      · exact (Real.rpow_le_rpow (hc_nn n) (hMc n) (by positivity)).trans_eq
          (rpow_pow_inv_cancel (by linarith) hn.ne')⟩
  have hcob : IsCoboundedUnder (· ≤ ·) atTop (fun n : ℕ ↦ (c n) ^ ((n : ℝ)⁻¹)) :=
    isCoboundedUnder_le_of_le atTop fun n ↦ Real.rpow_nonneg (hc_nn n) _
  let st : ℕ → ℕ × ℝ := Nat.rec (0, 1) fun n p ↦
    let k' := if 1 ≤ p.2 * lam⁻¹ ^ n * c n then p.1 + 1 else p.1
    (k', p.2 * (1 + 1 / ((k' : ℝ) + 1)))
  let k := fun n ↦ (st n).1; let a := fun n ↦ (st n).2
  have hk_step : ∀ n, k (n + 1) = if 1 ≤ a n * lam⁻¹ ^ n * c n then k n + 1 else k n := fun _ ↦ rfl
  have ha_step : ∀ n, a (n + 1) = a n * (1 + 1 / ((k (n + 1) : ℝ) + 1)) := fun _ ↦ rfl
  have ha_pos : ∀ n, 0 < a n := fun n ↦ by
    induction n with
    | zero => exact zero_lt_one
    | succ _ ih => rw [ha_step]; exact mul_pos ih (by positivity)
  have hk_mono : Monotone k := monotone_nat_of_le_succ fun n ↦ by rw [hk_step]; split_ifs <;> omega
  have hk_tend : Tendsto k atTop atTop := by
    rw [tendsto_atTop_atTop]; intro K
    suffices ∃ n, K ≤ k n from let ⟨n, hn⟩ := this; ⟨n, fun _ hm ↦ hn.trans (hk_mono hm)⟩
    induction K with
    | zero => exact ⟨0, Nat.zero_le _⟩
    | succ K ih =>
      obtain ⟨m, hm⟩ := ih; by_contra hno; push Not at hno
      have hk_eq : ∀ n ≥ m, k n = K := fun n hn ↦
        le_antisymm (Nat.lt_succ_iff.mp (hno n)) (hm.trans (hk_mono hn))
      let r : ℝ := 1 + 1 / ((K : ℝ) + 1); let θ : ℝ := (1 + r) / 2
      have hr1 : 1 < r := by
        dsimp [r]; linarith [div_pos zero_lt_one (by positivity : (0 : ℝ) < K + 1)]
      have hθ1 : 1 < θ := by dsimp [θ]; linarith
      have hθr : θ < r := by dsimp [θ]; linarith
      have ha_geom : ∀ d, a (m + d) = a m * r ^ d := fun d ↦ by
        induction d with
        | zero => simp
        | succ d ihd =>
          rw [show m + (d + 1) = m + d + 1 by omega, ha_step, hk_eq (m + d + 1) (by omega),
            ihd, pow_succ]; ring
      have htend : Tendsto (fun n : ℕ ↦ (a m / r ^ m) * (r / θ) ^ n) atTop atTop :=
        Tendsto.const_mul_atTop (div_pos (ha_pos m) (pow_pos (by linarith) m))
          (tendsto_pow_atTop_atTop_of_one_lt ((one_lt_div (by linarith)).mpr hθr))
      obtain ⟨N₁, hN₁⟩ := (htend.eventually_ge_atTop 1).exists_forall_of_atTop
      obtain ⟨n, hn_ge, hn_gt⟩ :=
        (frequently_atTop.mp (frequently_lt_of_lt_limsup hcob (hlim.symm ▸ div_lt_self hlam hθ1)))
          (max (m + 1) N₁)
      have hmn : m ≤ n := by have := le_max_left (m + 1) N₁; omega
      have hcn : (lam / θ) ^ n ≤ c n := by
        rw [hlim] at hn_gt
        have hp := Real.rpow_le_rpow (by positivity) hn_gt.le (Nat.cast_nonneg n)
        rwa [← Real.rpow_mul (hc_nn n),
          inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (by have := le_max_left (m + 1) N₁; omega)),
          Real.rpow_one, Real.rpow_natCast] at hp
      have hge1 : 1 ≤ a n * lam⁻¹ ^ n * c n := by
        have han : a n = (a m / r ^ m) * r ^ n := by
          have := ha_geom (n - m); rw [Nat.add_sub_cancel' hmn] at this
          rw [this, div_mul_eq_mul_div, eq_div_iff (pow_pos (by linarith) m).ne', mul_assoc,
            ← pow_add, Nat.sub_add_cancel hmn]
        have heq : (a m / r ^ m) * (r / θ) ^ n = a n * lam⁻¹ ^ n * (lam / θ) ^ n := by
          rw [han, mul_assoc (_ * r ^ n), ← mul_pow, show lam⁻¹ * (lam / θ) = θ⁻¹ by
            field_simp [hlam.ne'], mul_assoc (a m / r ^ m), ← mul_pow, div_eq_mul_inv r θ]
        exact (hN₁ n ((le_max_right _ _).trans hn_ge)).trans (heq.trans_le
          (mul_le_mul_of_nonneg_left hcn (mul_nonneg (ha_pos n).le (by positivity))))
      have hk_inc : k (n + 1) = K + 1 := by
        rw [hk_step, ite_eq_left_iff.mpr (fun h ↦ absurd hge1 h), hk_eq n hmn]
      have := hno (n + 1); omega
  have ha_ratio : Tendsto (fun n ↦ a (n + 1) / a n) atTop (nhds 1) := by
    have ht : Tendsto (fun n : ℕ ↦ (1 : ℝ) + 1 / ((k (n + 1) : ℝ) + 1)) atTop (nhds (1 + 0)) :=
      (tendsto_const_nhds (x := (1 : ℝ))).add
        ((tendsto_one_div_add_atTop_nhds_zero_nat.comp (hk_tend.comp (tendsto_add_atTop_nat 1))
          ).congr fun _ ↦ rfl)
    rw [add_zero] at ht
    exact ht.congr fun n ↦ by rw [ha_step, mul_div_cancel_left₀ _ (ha_pos n).ne']
  let d : ℕ → ℝ := fun n ↦ a n * lam⁻¹ ^ n * c n
  let S : ℕ → ℝ := fun M ↦ ∑ n ∈ Finset.range M, d n
  have hd_nn : ∀ n, 0 ≤ d n := fun n ↦
    mul_nonneg (mul_nonneg (ha_pos n).le (by positivity)) (hc_nn n)
  have hS_ge1 : ∀ M ≥ 1, 1 ≤ S M := fun M hM ↦
    (by simp [d, a, st, hc0] : d 0 = 1) ▸
      Finset.single_le_sum (fun n _ ↦ hd_nn n) (Finset.mem_range.mpr (by omega : 0 < M))
  have hS_tend : Tendsto S atTop atTop := by
    have hk_sum : ∀ M, (k M : ℝ) ≤ S M := fun M ↦ by
      induction M with
      | zero => simp [k, st, S]
      | succ M ih =>
        dsimp only [S] at ih ⊢; rw [Finset.sum_range_succ, hk_step]
        have := hd_nn M; split_ifs with h <;> [push_cast; skip] <;> linarith
    exact tendsto_atTop_mono hk_sum (tendsto_natCast_atTop_atTop.comp hk_tend)
  choose N hN using fun j : ℕ ↦
    exists_patterson_small_term hc_nn hc0 ha_pos rfl ha_ratio hlam hbdd hlim
      (by positivity : 0 < 1 / ((j : ℝ) + 1)) (j + 1)
  have hN_ge : ∀ j, j + 1 ≤ N j := fun j ↦ (le_max_left (j + 1) 1).trans (hN j).1
  have hN_tend : Tendsto N atTop atTop :=
    tendsto_atTop_mono (fun j ↦ (Nat.le_succ j).trans (hN_ge j)) tendsto_id
  refine ⟨a, N, ha_pos, rfl, ha_ratio, fun j ↦ (Nat.succ_pos j).trans_le (hN_ge j), hN_tend,
    hS_tend.comp hN_tend, squeeze_zero (fun j ↦ div_nonneg (hd_nn _)
      (zero_le_one.trans (hS_ge1 _ ((Nat.succ_pos j).trans_le (hN_ge j)))))
      (fun j ↦ (div_le_iff₀ (lt_of_lt_of_le zero_lt_one
        (hS_ge1 _ ((Nat.succ_pos j).trans_le (hN_ge j))))).mpr (hN j).2.le)
      tendsto_one_div_add_atTop_nhds_zero_nat⟩

private lemma isOpen_openBranchImage {T : ℝ → ℝ} {N : ℕ} {b : Fin (N + 1) → ℝ}
    (hd : IsPiecewiseMonotoneWith T b) (i : Fin N) : IsOpen (openBranchImage T b i) := by
  have hmono : ∀ {f : ℝ → ℝ} {a c : ℝ}, ContinuousOn f (Ioo a c) → StrictMonoOn f (Ioo a c) →
      IsOpen (f '' Ioo a c) := fun {f a c} hc hm ↦ Metric.isOpen_iff.mpr fun _ ⟨x, hx, heq⟩ ↦ by
    subst heq; let x₁ := (a + x) / 2; let x₂ := (x + c) / 2
    have hx₁ : x₁ ∈ Ioo a c := ⟨by dsimp [x₁]; linarith [hx.1, hx.2],
      by dsimp [x₁]; linarith [hx.1, hx.2]⟩
    have hx₂ : x₂ ∈ Ioo a c := ⟨by dsimp [x₂]; linarith [hx.1, hx.2],
      by dsimp [x₂]; linarith [hx.1, hx.2]⟩
    have hsub : Icc x₁ x₂ ⊆ Ioo a c := fun _ hz ↦ ⟨hx₁.1.trans_le hz.1, hz.2.trans_lt hx₂.2⟩
    have h1 := hm hx₁ hx (by dsimp [x₁]; linarith [hx.1])
    have h2 := hm hx hx₂ (by dsimp [x₂]; linarith [hx.2])
    refine ⟨min (f x - f x₁) (f x₂ - f x), lt_min (by linarith) (by linarith), fun z hz ↦ ?_⟩
    rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hz
    obtain ⟨w, hw, rfl⟩ := intermediate_value_Icc (by dsimp [x₁, x₂]; linarith [hx.1, hx.2])
      (hc.mono hsub) ⟨by linarith [min_le_left (f x - f x₁) (f x₂ - f x)],
        by linarith [min_le_right (f x - f x₁) (f x₂ - f x)]⟩
    exact ⟨w, hsub hw, rfl⟩
  rcases hd.strictMonoOn_or_strictAntiOn_openBranch i with hinc | hdec
  · exact hmono (hd.continuousOn_openBranch i) hinc
  · have h := hmono (hd.continuousOn_openBranch i).neg hdec.neg
    have heq : openBranchImage T b i = Neg.neg ⁻¹' ((fun x ↦ -T x) '' openBranch b i) := by
      ext y; simp only [mem_openBranchImage_iff, mem_preimage, mem_image]
      exact ⟨fun ⟨x, hx, hxy⟩ ↦ ⟨x, hx, by linarith⟩, fun ⟨x, hx, hxy⟩ ↦ ⟨x, hx, by linarith⟩⟩
    rw [heq]; exact h.preimage continuous_neg

private lemma continuousOn_branchInv {T : ℝ → ℝ} {N : ℕ} {b : Fin (N + 1) → ℝ}
    (hd : IsPiecewiseMonotoneWith T b) (i : Fin N) :
    ContinuousOn (branchInv T b i) (openBranchImage T b i) := by
  have hmono : ∀ {f g : ℝ → ℝ} {a c : ℝ}, StrictMonoOn f (Ioo a c) →
      (∀ y ∈ f '' Ioo a c, g y ∈ Ioo a c ∧ f (g y) = y) → ContinuousOn g (f '' Ioo a c) :=
    fun {f g a c} hinc hinv y hy ↦ Metric.continuousWithinAt_iff.mpr fun ε hε ↦ by
      let x := g y; have ⟨hx, hfx⟩ := hinv y hy
      let x₁ := max (x - ε / 2) ((a + x) / 2); let x₂ := min (x + ε / 2) ((x + c) / 2)
      have hx₁_lt : x₁ < x := max_lt (by linarith) (by linarith [hx.1])
      have hx₂_gt : x < x₂ := lt_min (by linarith) (by linarith [hx.2])
      have hx₁ : x₁ ∈ Ioo a c :=
        ⟨lt_of_lt_of_le (by linarith [hx.1]) (le_max_right _ _), hx₁_lt.trans hx.2⟩
      have hx₂ : x₂ ∈ Ioo a c :=
        ⟨hx.1.trans hx₂_gt, lt_of_le_of_lt (min_le_right _ _) (by linarith [hx.2])⟩
      have h1 : f x₁ < y := hfx ▸ hinc hx₁ hx hx₁_lt
      have h2 : y < f x₂ := hfx ▸ hinc hx hx₂ hx₂_gt
      refine ⟨min (y - f x₁) (f x₂ - y), lt_min (by linarith) (by linarith), fun z hz hd' ↦ ?_⟩
      rw [Real.dist_eq, abs_lt] at hd' ⊢; have ⟨hgz, hfgz⟩ := hinv z hz
      have hzx₁ : x₁ < g z := by
        by_contra hle; push Not at hle; have := hinc.monotoneOn hgz hx₁ hle
        rw [hfgz] at this; linarith [min_le_left (y - f x₁) (f x₂ - y)]
      have hzx₂ : g z < x₂ := by
        by_contra hle; push Not at hle; have := hinc.monotoneOn hx₂ hgz hle
        rw [hfgz] at this; linarith [min_le_right (y - f x₁) (f x₂ - y)]
      exact ⟨by linarith [le_max_left (x - ε / 2) ((a + x) / 2)],
        by linarith [min_le_left (x + ε / 2) ((x + c) / 2)]⟩
  rcases hd.strictMonoOn_or_strictAntiOn_openBranch i with hinc | hdec
  · exact hmono hinc fun y hy ↦ ⟨branchInv_mem_openBranch i hy, branchInv_right_inv i hy⟩
  · have h := hmono (g := fun y ↦ branchInv T b i (-y)) hdec.neg fun y ⟨x, hx, hxy⟩ ↦ by
      have hy' : -y ∈ openBranchImage T b i := ⟨x, hx, by linarith⟩
      exact ⟨branchInv_mem_openBranch i hy', by rw [branchInv_right_inv i hy', neg_neg]⟩
    have hmaps : MapsTo Neg.neg (openBranchImage T b i) ((fun x ↦ -T x) '' openBranch b i) :=
      fun _ ⟨x, hx, hxy⟩ ↦ ⟨x, hx, by simp [hxy]⟩
    exact (h.comp continuous_neg.continuousOn hmaps).congr fun _ _ ↦ by simp

private lemma exists_preimage_ball_ncard_le_three {T : ℝ → ℝ} {N : ℕ} {b : Fin (N + 1) → ℝ}
    (hd : IsPiecewiseMonotoneWith T b) {n : ℕ} (hn : 0 < n) (y : ℝ) :
    ∃ δ > 0, ∀ z ∈ Ico (0 : ℝ) 1,
      {x ∈ Ico (0 : ℝ) 1 | (T^[n]) x = z ∧ |x - y| < δ}.ncard ≤ 3 := by
  classical
  let B : Set ℝ := ⋃ k : Fin n, ⋃ i : Fin N, {x ∈ Ico (0 : ℝ) 1 | (T^[k.val]) x = b i.castSucc}
  have hE_fin : (B \ {y}).Finite := (finite_iUnion fun k : Fin n ↦ finite_iUnion fun i : Fin N ↦
    hd.finite_preimage_iterate_Ico k.val (b i.castSucc)).subset sdiff_subset
  obtain ⟨δ, hδ_pos, hδ_disj⟩ : ∃ δ > 0, ∀ e ∈ B, e ≠ y → δ ≤ |e - y| := by
    by_cases hne : (B \ {y}).Nonempty
    · let S := hE_fin.toFinset.image fun e ↦ |e - y|
      have hS_ne : S.Nonempty := let ⟨e, he⟩ := hne
        ⟨|e - y|, Finset.mem_image.mpr ⟨e, hE_fin.mem_toFinset.mpr he, rfl⟩⟩
      refine ⟨S.min' hS_ne, ?_, fun e heB hey ↦ Finset.min'_le S |e - y|
        (Finset.mem_image.mpr ⟨e, hE_fin.mem_toFinset.mpr ⟨heB, hey⟩, rfl⟩)⟩
      obtain ⟨e, he, heq⟩ := Finset.mem_image.mp (Finset.min'_mem S hS_ne)
      exact heq ▸ abs_pos.mpr (sub_ne_zero.mpr (hE_fin.mem_toFinset.mp he).2)
    · exact ⟨1, zero_lt_one, fun e heB hey ↦
        absurd (show e ∈ B \ {y} from ⟨heB, hey⟩) (by simp [not_nonempty_iff_eq_empty.mp hne])⟩
  have hsub_le1 : ∀ z, ∀ J : Set ℝ, Convex ℝ J → J ⊆ Ico (0 : ℝ) 1 → Disjoint J B →
      {x ∈ J | (T^[n]) x = z}.ncard ≤ 1 := fun z J hJc hJs hJd ↦ by
    rcases J.eq_empty_or_nonempty with rfl | hJne
    · simp
    · obtain ⟨u₀, hu₀⟩ := hd.subset_openCylinder_of_disjoint hn hJc hJs hJne fun x hxJ k i hbp ↦
        disjoint_left.mp hJd hxJ (mem_iUnion.mpr ⟨k, mem_iUnion.mpr ⟨i, hJs hxJ, hbp⟩⟩)
      have hsub : {x ∈ J | (T^[n]) x = z}.Subsingleton := fun _ h1 _ h2 ↦
        hd.injOn_iterate_openCylinder n u₀ (hu₀ h1.1) (hu₀ h2.1) (h1.2.trans h2.2.symm)
      rcases hsub.eq_empty_or_singleton with h | ⟨_, h⟩ <;> rw [h] <;> simp
  refine ⟨δ, hδ_pos, fun z _ ↦ ?_⟩
  let J₁ := Ico (0 : ℝ) 1 ∩ Ioo (y - δ) y; let J₂ := Ico (0 : ℝ) 1 ∩ Ioo y (y + δ)
  have h1 := hsub_le1 z J₁ ((convex_Ico 0 1).inter (convex_Ioo _ _)) inter_subset_left
    (disjoint_left.mpr fun x hxJ hxB ↦ by
      have hle := hδ_disj x hxB hxJ.2.2.ne
      rw [abs_of_neg (sub_neg.mpr hxJ.2.2)] at hle; linarith [hxJ.2.1])
  have h2 := hsub_le1 z J₂ ((convex_Ico 0 1).inter (convex_Ioo _ _)) inter_subset_left
    (disjoint_left.mpr fun x hxJ hxB ↦ by
      have hle := hδ_disj x hxB hxJ.2.1.ne'
      rw [abs_of_pos (sub_pos.mpr hxJ.2.1)] at hle; linarith [hxJ.2.2])
  have hS : {x ∈ Ico (0 : ℝ) 1 | (T^[n]) x = z ∧ |x - y| < δ} ⊆
      ({x ∈ J₁ | (T^[n]) x = z} ∪ {x ∈ J₂ | (T^[n]) x = z}) ∪ {y} := fun x ⟨hxI, hxz, hxd⟩ ↦ by
    rw [abs_lt] at hxd; rcases lt_trichotomy x y with hlt | rfl | hgt
    · exact Or.inl (Or.inl ⟨⟨hxI, by linarith, hlt⟩, hxz⟩)
    · exact Or.inr rfl
    · exact Or.inl (Or.inr ⟨⟨hxI, hgt, by linarith⟩, hxz⟩)
  have hf1 : {x ∈ J₁ | (T^[n]) x = z}.Finite :=
    (hd.finite_preimage_iterate_Ico n z).subset fun _ hx ↦ ⟨hx.1.1, hx.2⟩
  have hf2 : {x ∈ J₂ | (T^[n]) x = z}.Finite :=
    (hd.finite_preimage_iterate_Ico n z).subset fun _ hx ↦ ⟨hx.1.1, hx.2⟩
  have := (ncard_le_ncard hS ((hf1.union hf2).union (finite_singleton y))).trans
    ((ncard_union_le _ _).trans (Nat.add_le_add_right (ncard_union_le _ _) _))
  rw [ncard_singleton] at this; omega

private noncomputable def extIcc (f : C(Icc (0 : ℝ) 1, ℝ)) : ℝ → ℝ :=
  fun x ↦ f (Set.projIcc (0 : ℝ) 1 zero_le_one x)

private lemma continuous_extIcc (f : C(Icc (0 : ℝ) 1, ℝ)) : Continuous (extIcc f) :=
  f.continuous.comp continuous_projIcc

private lemma abs_extIcc_le (f : C(Icc (0 : ℝ) 1, ℝ)) (x : ℝ) : |extIcc f x| ≤ ‖f‖ := by
  dsimp only [extIcc]; simpa only [Real.norm_eq_abs] using ContinuousMap.norm_coe_le_norm f _

private lemma iterate_intervalTransferOp_add {T : ℝ → ℝ} {N : ℕ} {b : Fin (N + 1) → ℝ}
    (hd : IsPiecewiseMonotoneWith T b) (φ : ℝ → ℝ) (k : ℕ) (w₁ w₂ : ℝ → ℝ) :
    (intervalTransferOp T φ)^[k] (w₁ + w₂) =
      (intervalTransferOp T φ)^[k] w₁ + (intervalTransferOp T φ)^[k] w₂ := by
  induction k with
  | zero => rfl
  | succ _ ih =>
    ext x; simp only [Function.iterate_succ_apply', Pi.add_apply, ih]
    exact intervalTransferOp_add (hd.finite_preimage_Ico x)

private lemma iterate_intervalTransferOp_smul (T φ : ℝ → ℝ) (r : ℝ) (k : ℕ) (w : ℝ → ℝ) :
    (intervalTransferOp T φ)^[k] (r • w) = r • (intervalTransferOp T φ)^[k] w := by
  induction k with
  | zero => rfl
  | succ _ ih =>
    ext x; simp only [Function.iterate_succ_apply', Pi.smul_apply, smul_eq_mul, ih]
    exact intervalTransferOp_smul T φ r _ x

private lemma iterate_intervalTransferOp_congr_Ico (T φ : ℝ → ℝ) (k : ℕ) {w₁ w₂ : ℝ → ℝ}
    (h12 : EqOn w₁ w₂ (Ico (0 : ℝ) 1)) :
    EqOn ((intervalTransferOp T φ)^[k] w₁) ((intervalTransferOp T φ)^[k] w₂) (Ico 0 1) := by
  induction k with
  | zero => exact h12
  | succ _ ih =>
    intro x _; rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact intervalTransferOp_congr_Ico (fun _ _ ↦ rfl) ih x

private lemma patterson_cluster_upper_bound {c a : ℕ → ℝ} {Nk : ℕ → ℕ} {lam : ℝ}
    {I : ℕ → C(Icc (0 : ℝ) 1, ℝ) → ℝ} {Λ : ℕ → WeakDual ℝ C(Icc (0 : ℝ) 1, ℝ)}
    {L : WeakDual ℝ C(Icc (0 : ℝ) 1, ℝ)}
    (hc_nn : ∀ n, 0 ≤ c n) (ha_pos : ∀ n, 0 < a n)
    (ha_ratio : Tendsto (fun n ↦ a (n + 1) / a n) atTop (nhds 1)) (hlam : 0 < lam)
    (hNk_tend : Tendsto Nk atTop atTop)
    (hS_tend : Tendsto (fun j ↦ ∑ n ∈ Finset.range (Nk j), a n * lam⁻¹ ^ n * c n) atTop atTop)
    (hS_ge1 : ∀ j, 1 ≤ ∑ n ∈ Finset.range (Nk j), a n * lam⁻¹ ^ n * c n)
    (hI_bd : ∀ n (f : C(Icc (0 : ℝ) 1, ℝ)), |I n f| ≤ ‖f‖ * c n)
    (hL_le : ∀ (f : C(Icc (0 : ℝ) 1, ℝ)) (C : ℝ), (∀ᶠ j in atTop, Λ j f ≤ C) → L f ≤ C)
    (hΛ_apply : ∀ j (f : C(Icc (0 : ℝ) 1, ℝ)), Λ j f =
      (∑ n ∈ Finset.range (Nk j), a n * lam⁻¹ ^ n * c n)⁻¹ *
        ∑ n ∈ Finset.range (Nk j), a n * lam⁻¹ ^ n * I n f)
    {n : ℕ} {M : ℝ} {f : C(Icc (0 : ℝ) 1, ℝ)} (hM : 0 ≤ M) (htail : ∀ m, I (m + n) f ≤ M * c m) :
    L f ≤ M * lam⁻¹ ^ n := by
  let d : ℕ → ℝ := fun k ↦ a k * lam⁻¹ ^ k * c k
  let S : ℕ → ℝ := fun K ↦ ∑ k ∈ Finset.range K, d k
  have hd_nn : ∀ k, 0 ≤ d k := fun k ↦
    mul_nonneg (mul_nonneg (ha_pos k).le (by positivity)) (hc_nn k)
  have hS_inv : ∀ K : ℝ, Tendsto (fun j ↦ K / S (Nk j)) atTop (nhds 0) := fun K ↦ by
    have h1 : Tendsto (fun j ↦ K * (S (Nk j))⁻¹) atTop (nhds (K * 0)) :=
      (tendsto_const_nhds (x := K)).mul ((tendsto_inv_atTop_zero.comp hS_tend).congr fun _ ↦ rfl)
    simpa only [div_eq_mul_inv, mul_zero] using h1
  have ha_sh : ∀ q, Tendsto (fun m ↦ a (m + q) / a m) atTop (nhds 1) := fun q ↦ by
    induction q with
    | zero => exact tendsto_const_nhds.congr fun m ↦ (div_self (ha_pos m).ne').symm
    | succ q ih =>
      have hm := (ha_ratio.comp (tendsto_add_atTop_nat q)).mul ih; rw [one_mul] at hm
      refine hm.congr fun m ↦ ?_; dsimp only [Function.comp_def]
      rw [show m + (q + 1) = m + q + 1 by omega]
      field_simp [(ha_pos (m + q)).ne', (ha_pos m).ne']
  refine le_of_forall_pos_le_add fun ε hε ↦ hL_le f (M * lam⁻¹ ^ n + ε) ?_
  let η := ε / (2 * (M * lam⁻¹ ^ n + 1)); have hη : 0 < η := by positivity
  obtain ⟨m₀, hm₀⟩ := eventually_atTop.mp
    ((ha_sh n).eventually (Iio_mem_nhds (show (1 : ℝ) < 1 + η by linarith)))
  let K := ∑ k ∈ Finset.range (m₀ + n), a k * lam⁻¹ ^ k * (‖f‖ * c k)
  filter_upwards [hNk_tend.eventually_ge_atTop (m₀ + n),
    (hS_inv K).eventually (Iic_mem_nhds (half_pos hε))] with j hjN hKs
  rw [hΛ_apply j f]
  have hSp : 0 < S (Nk j) := lt_of_lt_of_le zero_lt_one (hS_ge1 j)
  have hsp : ∑ k ∈ Finset.range (Nk j), a k * lam⁻¹ ^ k * I k f =
      (∑ k ∈ Finset.range (m₀ + n), a k * lam⁻¹ ^ k * I k f) +
      ∑ m ∈ Finset.range (Nk j - (m₀ + n)),
        a (m₀ + n + m) * lam⁻¹ ^ (m₀ + n + m) * I (m₀ + n + m) f := by
    rw [← Finset.sum_range_add, Nat.add_sub_cancel' hjN]
  have h1 : ∑ k ∈ Finset.range (m₀ + n), a k * lam⁻¹ ^ k * I k f ≤ K :=
    Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left ((le_abs_self _).trans (hI_bd k f))
      (mul_nonneg (ha_pos k).le (by positivity))
  have h2 : ∑ m ∈ Finset.range (Nk j - (m₀ + n)),
      a (m₀ + n + m) * lam⁻¹ ^ (m₀ + n + m) * I (m₀ + n + m) f ≤
      (1 + η) * lam⁻¹ ^ n * M * S (Nk j) := by
    calc _ ≤ ∑ m ∈ Finset.range (Nk j - (m₀ + n)),
            (1 + η) * lam⁻¹ ^ n * M * d (m₀ + m) := Finset.sum_le_sum fun m _ ↦ by
          have hrat := (div_le_iff₀ (ha_pos (m₀ + m))).mp (hm₀ (m₀ + m) (by omega)).le
          rw [show m₀ + n + m = m₀ + m + n by omega, pow_add]
          calc a (m₀ + m + n) * (lam⁻¹ ^ (m₀ + m) * lam⁻¹ ^ n) * I (m₀ + m + n) f
              ≤ a (m₀ + m + n) * (lam⁻¹ ^ (m₀ + m) * lam⁻¹ ^ n) * (M * c (m₀ + m)) :=
                mul_le_mul_of_nonneg_left (htail (m₀ + m))
                  (mul_nonneg (ha_pos _).le (by positivity))
            _ ≤ ((1 + η) * a (m₀ + m)) * (lam⁻¹ ^ (m₀ + m) * lam⁻¹ ^ n) * (M * c (m₀ + m)) :=
                mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hrat (by positivity))
                  (mul_nonneg hM (hc_nn _))
            _ = (1 + η) * lam⁻¹ ^ n * M * d (m₀ + m) := by dsimp [d]; ring
      _ = (1 + η) * lam⁻¹ ^ n * M * ∑ m ∈ Finset.range (Nk j - (m₀ + n)), d (m₀ + m) := by
          rw [Finset.mul_sum]
      _ ≤ (1 + η) * lam⁻¹ ^ n * M * S (Nk j) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          have := Finset.sum_range_add d m₀ (Nk j - (m₀ + n))
          have := Finset.sum_nonneg fun k (_ : k ∈ Finset.range m₀) ↦ hd_nn k
          have := Finset.sum_le_sum_of_subset_of_nonneg
            (Finset.range_mono (by omega : m₀ + (Nk j - (m₀ + n)) ≤ Nk j)) (fun k _ _ ↦ hd_nn k)
          dsimp [S]; linarith
  have hsum_le : ∑ k ∈ Finset.range (Nk j), a k * lam⁻¹ ^ k * I k f ≤
      K + (1 + η) * lam⁻¹ ^ n * M * S (Nk j) := by linarith
  have htot : (S (Nk j))⁻¹ * ∑ k ∈ Finset.range (Nk j), a k * lam⁻¹ ^ k * I k f ≤
      K / S (Nk j) + (1 + η) * lam⁻¹ ^ n * M :=
    (mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.mpr hSp.le)).trans_eq (by
      rw [mul_add, ← div_eq_inv_mul, mul_comm ((1 + η) * lam⁻¹ ^ n * M), ← mul_assoc,
        inv_mul_cancel₀ hSp.ne', one_mul])
  have hfrac : η * (lam⁻¹ ^ n * M) ≤ ε / 2 := by
    dsimp only [η]
    rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) zero_lt_two]; nlinarith
  linarith

private lemma patterson_cluster_conformal_eq {c a : ℕ → ℝ} {Nk : ℕ → ℕ} {lam : ℝ}
    {I : ℕ → C(Icc (0 : ℝ) 1, ℝ) → ℝ} {Λ : ℕ → WeakDual ℝ C(Icc (0 : ℝ) 1, ℝ)}
    {L : WeakDual ℝ C(Icc (0 : ℝ) 1, ℝ)}
    (hc_nn : ∀ n, 0 ≤ c n) (ha_pos : ∀ n, 0 < a n) (ha0 : a 0 = 1)
    (ha_ratio : Tendsto (fun n ↦ a (n + 1) / a n) atTop (nhds 1)) (hlam : 0 < lam)
    (hNk1 : ∀ j, 1 ≤ Nk j) (hNk_tend : Tendsto Nk atTop atTop)
    (hS_tend : Tendsto (fun j ↦ ∑ n ∈ Finset.range (Nk j), a n * lam⁻¹ ^ n * c n) atTop atTop)
    (hS_ge1 : ∀ j, 1 ≤ ∑ n ∈ Finset.range (Nk j), a n * lam⁻¹ ^ n * c n)
    (hdS_zero : Tendsto (fun j ↦ (a (Nk j) * lam⁻¹ ^ (Nk j) * c (Nk j)) /
      ∑ n ∈ Finset.range (Nk j), a n * lam⁻¹ ^ n * c n) atTop (nhds 0))
    (hI_bd : ∀ n (f : C(Icc (0 : ℝ) 1, ℝ)), |I n f| ≤ ‖f‖ * c n)
    (hL_cl : ClusterPt L (Filter.map Λ atTop))
    (hΛ_apply : ∀ j (f : C(Icc (0 : ℝ) 1, ℝ)), Λ j f =
      (∑ n ∈ Finset.range (Nk j), a n * lam⁻¹ ^ n * c n)⁻¹ *
        ∑ n ∈ Finset.range (Nk j), a n * lam⁻¹ ^ n * I n f)
    {g h : C(Icc (0 : ℝ) 1, ℝ)} (hIg : ∀ m, I m h = I (m + 1) g) :
    L h = lam * L g := by
  let d : ℕ → ℝ := fun k ↦ a k * lam⁻¹ ^ k * c k
  let S : ℕ → ℝ := fun K ↦ ∑ k ∈ Finset.range K, d k
  have hd_nn : ∀ k, 0 ≤ d k := fun k ↦
    mul_nonneg (mul_nonneg (ha_pos k).le (by positivity)) (hc_nn k)
  have hS_inv : ∀ K : ℝ, Tendsto (fun j ↦ K / S (Nk j)) atTop (nhds 0) := fun K ↦ by
    have h1 : Tendsto (fun j ↦ K * (S (Nk j))⁻¹) atTop (nhds (K * 0)) :=
      (tendsto_const_nhds (x := K)).mul ((tendsto_inv_atTop_zero.comp hS_tend).congr fun _ ↦ rfl)
    simpa only [div_eq_mul_inv, mul_zero] using h1
  have hdiff : Tendsto (fun j ↦ lam⁻¹ * Λ j h - Λ j g) atTop (nhds 0) := by
    rw [Metric.tendsto_nhds]; intro ε hε
    have hinv : Tendsto (fun m ↦ a m / a (m + 1)) atTop (nhds 1) := by
      simpa only [inv_one] using
        ((tendsto_inv₀ one_ne_zero).comp ha_ratio).congr fun m ↦ inv_div (a (m + 1)) (a m)
    let η := ε / (3 * (‖g‖ + 1)); have hη : 0 < η := by positivity
    obtain ⟨M₀, hM₀⟩ := eventually_atTop.mp (hinv.eventually (Metric.ball_mem_nhds 1 hη))
    let K₀ := ‖g‖ * c 0 +
      ∑ m ∈ Finset.range M₀, |a m - a (m + 1)| * lam⁻¹ ^ (m + 1) * (‖g‖ * c (m + 1))
    have hd_bd : Tendsto (fun j ↦ (1 + η) * ‖g‖ * (d (Nk j) / S (Nk j))) atTop (nhds 0) := by
      simpa only [mul_zero] using (tendsto_const_nhds (x := (1 + η) * ‖g‖)).mul hdS_zero
    filter_upwards [hNk_tend.eventually_ge_atTop (M₀ + 1),
      (hS_inv K₀).eventually (Iio_mem_nhds (by linarith : 0 < ε / 3)),
      hd_bd.eventually (Iio_mem_nhds (by linarith : 0 < ε / 3))] with j hjN hKs hds
    rw [Real.dist_eq, sub_zero]
    have hSp : 0 < S (Nk j) := lt_of_lt_of_le zero_lt_one (hS_ge1 j)
    let P := Nk j - 1; have hP : P + 1 = Nk j := Nat.sub_add_cancel (hNk1 j)
    have hsub : lam⁻¹ * (∑ m ∈ Finset.range (Nk j), a m * lam⁻¹ ^ m * I m h) -
        ∑ k ∈ Finset.range (Nk j), a k * lam⁻¹ ^ k * I k g =
        a P * lam⁻¹ ^ (Nk j) * I (Nk j) g - a 0 * lam⁻¹ ^ 0 * I 0 g +
        ∑ m ∈ Finset.range P, (a m - a (m + 1)) * lam⁻¹ ^ (m + 1) * I (m + 1) g := by
      have h1 : lam⁻¹ * ∑ m ∈ Finset.range (Nk j), a m * lam⁻¹ ^ m * I m h =
          ∑ m ∈ Finset.range P, a m * lam⁻¹ ^ (m + 1) * I (m + 1) g +
          a P * lam⁻¹ ^ (Nk j) * I (Nk j) g := by
        rw [← hP, Finset.sum_range_succ, mul_add, Finset.mul_sum]; congr 1
        · exact Finset.sum_congr rfl fun m _ ↦ by rw [hIg m, pow_succ]; ring
        · rw [hIg P, pow_succ]; ring
      have h2 : ∑ k ∈ Finset.range (Nk j), a k * lam⁻¹ ^ k * I k g =
          a 0 * lam⁻¹ ^ 0 * I 0 g +
          ∑ m ∈ Finset.range P, a (m + 1) * lam⁻¹ ^ (m + 1) * I (m + 1) g := by
        rw [← hP, Finset.sum_range_succ', add_comm]
      have h3 : ∑ m ∈ Finset.range P, a m * lam⁻¹ ^ (m + 1) * I (m + 1) g -
          ∑ m ∈ Finset.range P, a (m + 1) * lam⁻¹ ^ (m + 1) * I (m + 1) g =
          ∑ m ∈ Finset.range P, (a m - a (m + 1)) * lam⁻¹ ^ (m + 1) * I (m + 1) g := by
        rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
      linarith
    have hterm_P : |a P * lam⁻¹ ^ (Nk j) * I (Nk j) g| ≤ (1 + η) * ‖g‖ * d (Nk j) := by
      have hrat := Metric.mem_ball.mp (hM₀ P (by omega)); rw [Real.dist_eq, abs_lt] at hrat
      have hap : a P ≤ (1 + η) * a (Nk j) :=
        (div_le_iff₀ (ha_pos (Nk j))).mp (by rw [← hP]; linarith)
      rw [abs_mul, abs_of_nonneg (mul_nonneg (ha_pos P).le (by positivity))]
      exact (mul_le_mul (mul_le_mul_of_nonneg_right hap (by positivity)) (hI_bd _ g)
        (abs_nonneg _) (mul_nonneg (mul_nonneg (by linarith) (ha_pos _).le) (by positivity))
        ).trans_eq (by dsimp [d]; ring)
    have hterm_0 : |a 0 * lam⁻¹ ^ 0 * I 0 g| ≤ ‖g‖ * c 0 := by
      rw [ha0, pow_zero, one_mul, one_mul]; exact hI_bd 0 g
    have hsum_P : |∑ m ∈ Finset.range P, (a m - a (m + 1)) * lam⁻¹ ^ (m + 1) * I (m + 1) g| ≤
        (∑ m ∈ Finset.range M₀, |a m - a (m + 1)| * lam⁻¹ ^ (m + 1) * (‖g‖ * c (m + 1))) +
        η * ‖g‖ * S (Nk j) := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      rw [show P = M₀ + (P - M₀) by omega, Finset.sum_range_add]
      refine add_le_add (Finset.sum_le_sum fun m _ ↦ by
        rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : 0 ≤ lam⁻¹ ^ (m + 1))]
        exact mul_le_mul_of_nonneg_left (hI_bd _ g)
          (mul_nonneg (abs_nonneg _) (by positivity))) ?_
      calc _ ≤ ∑ m ∈ Finset.range (P - M₀), η * ‖g‖ * d (M₀ + m + 1) :=
            Finset.sum_le_sum fun m _ ↦ by
              have hrat := Metric.mem_ball.mp (hM₀ (M₀ + m) (by omega))
              rw [Real.dist_eq] at hrat; have hp := ha_pos (M₀ + m + 1)
              have hab : |a (M₀ + m) - a (M₀ + m + 1)| ≤ η * a (M₀ + m + 1) :=
                (div_le_iff₀ hp).mp (by
                  rw [← abs_of_pos hp, ← abs_div, sub_div, abs_of_pos hp, div_self hp.ne']
                  exact hrat.le)
              rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : 0 ≤ lam⁻¹ ^ (M₀ + m + 1))]
              exact (mul_le_mul (mul_le_mul_of_nonneg_right hab (by positivity)) (hI_bd _ g)
                (abs_nonneg _) (mul_nonneg (mul_nonneg hη.le hp.le) (by positivity))).trans_eq
                (by dsimp [d]; ring)
        _ = η * ‖g‖ * ∑ m ∈ Finset.range (P - M₀), d (M₀ + 1 + m) := by
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun m _ ↦ by rw [show M₀ + m + 1 = M₀ + 1 + m by omega]
        _ ≤ η * ‖g‖ * S (Nk j) := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            have := Finset.sum_range_add d (M₀ + 1) (P - M₀)
            have := Finset.sum_nonneg fun k (_ : k ∈ Finset.range (M₀ + 1)) ↦ hd_nn k
            have := Finset.sum_le_sum_of_subset_of_nonneg
              (Finset.range_mono (by omega : M₀ + 1 + (P - M₀) ≤ Nk j)) (fun k _ _ ↦ hd_nn k)
            dsimp [S]; linarith
    have htot : |lam⁻¹ * Λ j h - Λ j g| ≤
        K₀ / S (Nk j) + (1 + η) * ‖g‖ * (d (Nk j) / S (Nk j)) + η * ‖g‖ := by
      have heq : lam⁻¹ * Λ j h - Λ j g = (S (Nk j))⁻¹ *
          (lam⁻¹ * (∑ m ∈ Finset.range (Nk j), a m * lam⁻¹ ^ m * I m h) -
            ∑ k ∈ Finset.range (Nk j), a k * lam⁻¹ ^ k * I k g) := by
        rw [hΛ_apply j h, hΛ_apply j g]; dsimp only [S, d]; ring
      rw [heq, abs_mul, abs_of_pos (inv_pos.mpr hSp), hsub]
      have htri : |a P * lam⁻¹ ^ (Nk j) * I (Nk j) g - a 0 * lam⁻¹ ^ 0 * I 0 g +
          ∑ m ∈ Finset.range P, (a m - a (m + 1)) * lam⁻¹ ^ (m + 1) * I (m + 1) g| ≤
          K₀ + (1 + η) * ‖g‖ * d (Nk j) + η * ‖g‖ * S (Nk j) := by
        have := abs_add_le (a P * lam⁻¹ ^ (Nk j) * I (Nk j) g - a 0 * lam⁻¹ ^ 0 * I 0 g)
          (∑ m ∈ Finset.range P, (a m - a (m + 1)) * lam⁻¹ ^ (m + 1) * I (m + 1) g)
        have := abs_sub (a P * lam⁻¹ ^ (Nk j) * I (Nk j) g) (a 0 * lam⁻¹ ^ 0 * I 0 g)
        dsimp only [K₀]; linarith
      exact (mul_le_mul_of_nonneg_left htri (inv_nonneg.mpr hSp.le)).trans_eq (by
        field_simp [hSp.ne'])
    have hηg : η * ‖g‖ ≤ ε / 3 := by
      dsimp only [η]; rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith [norm_nonneg g]
    linarith
  have hcont : Continuous (fun μ : WeakDual ℝ C(Icc (0 : ℝ) 1, ℝ) ↦ lam⁻¹ * μ h - μ g) :=
    (continuous_const.mul (WeakDual.continuous_eval continuous_id h)).sub
      (WeakDual.continuous_eval continuous_id g)
  have heq0 : lam⁻¹ * L h = L g :=
    sub_eq_zero.mp (eq_of_nhds_neBot ((hL_cl.map hcont.continuousAt tendsto_map).mono hdiff))
  calc L h = lam * (lam⁻¹ * L h) := by rw [← mul_assoc, mul_inv_cancel₀ hlam.ne', one_mul]
    _ = lam * L g := by rw [heq0]

private lemma patterson_cluster_measure {T : ℝ → ℝ} {N : ℕ} {b : Fin (N + 1) → ℝ}
    (hd : IsPiecewiseMonotoneWith T b) {φ₀ : ℝ → ℝ} (hφ₀_cont : Continuous φ₀)
    {c_hi : ℝ} (hhi : ∀ x ∈ Ico (0 : ℝ) 1, φ₀ x ≤ c_hi) (hlam : 0 < transferVolRate T φ₀) :
    ∃ ν : Measure (Icc (0 : ℝ) 1), IsProbabilityMeasure ν ∧
      (∀ (n : ℕ) (M : ℝ) (f : C(Icc (0 : ℝ) 1, ℝ)), 0 ≤ M →
        (∀ z ∈ Ico (0 : ℝ) 1, (intervalTransferOp T φ₀)^[n] (extIcc f) z ≤ M) →
        ∫ x, f x ∂ν ≤ M * (transferVolRate T φ₀)⁻¹ ^ n) ∧
      (∀ g h : C(Icc (0 : ℝ) 1, ℝ),
        (∀ z ∈ Ico (0 : ℝ) 1, extIcc h z = intervalTransferOp T φ₀ (extIcc g) z) →
        ∫ x, h x ∂ν = transferVolRate T φ₀ * ∫ x, g x ∂ν) := by
  classical
  let lam := transferVolRate T φ₀; let c := transferVolGrowth T φ₀
  let M_c := max 1 ((2 * N : ℝ) * Real.exp c_hi)
  have hc_nn : ∀ n, 0 ≤ c n := fun n ↦ setIntegral_nonneg measurableSet_Ico fun _ hx ↦
    hd.iterate_intervalTransferOp_nonneg φ₀ (fun _ _ ↦ zero_le_one) n hx
  have h1_int : ∀ n, IntegrableOn ((intervalTransferOp T φ₀)^[n] 1) (Ico (0 : ℝ) 1) volume :=
    fun n ↦ hd.integrableOn_iterate_intervalTransferOp (w := 1) hφ₀_cont.measurable
      measurable_const hhi (C := 1) (fun _ _ ↦ by simp) n
  have hMc : ∀ n, c n ≤ M_c ^ n := fun n ↦ by
    rw [← setIntegral_Ico_const (M_c ^ n)]
    exact setIntegral_mono_on (h1_int n) (integrableOn_const measure_Ico_lt_top.ne)
      measurableSet_Ico fun _ hx ↦ (hd.iterate_intervalTransferOp_one_le hhi n hx).trans
        (pow_le_pow_left₀ (by positivity) (le_max_right _ _) n)
  obtain ⟨a, Nk, ha_pos, ha0, ha_ratio, hNk1, hNk_tend, hS_tend, hdS_zero⟩ :=
    exists_patterson_partial_sums hc_nn (transferVolGrowth_zero T φ₀) hMc (le_max_left _ _) hlam rfl
  let I : ℕ → C(Icc (0 : ℝ) 1, ℝ) → ℝ := fun n f ↦
    ∫ x in Ico (0 : ℝ) 1, (intervalTransferOp T φ₀)^[n] (extIcc f) x
  have hI_int : ∀ n (f : C(Icc (0 : ℝ) 1, ℝ)),
      IntegrableOn ((intervalTransferOp T φ₀)^[n] (extIcc f)) (Ico (0 : ℝ) 1) volume := fun n f ↦
    hd.integrableOn_iterate_intervalTransferOp hφ₀_cont.measurable
      (continuous_extIcc f).measurable hhi (fun x _ ↦ abs_extIcc_le f x) n
  have hI_bd : ∀ n (f : C(Icc (0 : ℝ) 1, ℝ)), |I n f| ≤ ‖f‖ * c n := fun n f ↦
    abs_integral_le_integral_abs.trans ((setIntegral_mono_on (hI_int n f).abs
      ((h1_int n).const_mul ‖f‖) measurableSet_Ico fun _ hx ↦
        hd.abs_iterate_intervalTransferOp_le φ₀ (fun y _ ↦ abs_extIcc_le f y) n hx
      ).trans_eq (integral_const_mul _ _))
  have hI_add : ∀ n (f g : C(Icc (0 : ℝ) 1, ℝ)), I n (f + g) = I n f + I n g := fun n f g ↦
    (setIntegral_congr_fun measurableSet_Ico fun x _ ↦ by
      change (intervalTransferOp T φ₀)^[n] (extIcc f + extIcc g) x = _
      rw [iterate_intervalTransferOp_add hd φ₀ n]; rfl).trans
      (integral_add (hI_int n f) (hI_int n g))
  have hI_smul : ∀ n (r : ℝ) (f : C(Icc (0 : ℝ) 1, ℝ)), I n (r • f) = r * I n f := fun n r f ↦
    (setIntegral_congr_fun measurableSet_Ico fun x _ ↦ by
      change (intervalTransferOp T φ₀)^[n] (r • extIcc f) x = _
      rw [iterate_intervalTransferOp_smul T φ₀ r n]; rfl).trans (integral_const_mul r _)
  let d : ℕ → ℝ := fun n ↦ a n * lam⁻¹ ^ n * c n
  let S : ℕ → ℝ := fun M ↦ ∑ n ∈ Finset.range M, d n
  have hd_nn : ∀ n, 0 ≤ d n := fun n ↦
    mul_nonneg (mul_nonneg (ha_pos n).le (by positivity)) (hc_nn n)
  have hS_ge1 : ∀ j, 1 ≤ S (Nk j) := fun j ↦
    (by simp [d, ha0, c, transferVolGrowth_zero] : d 0 = 1) ▸
      Finset.single_le_sum (fun n _ ↦ hd_nn n) (Finset.mem_range.mpr (hNk1 j))
  let Λ : ℕ → WeakDual ℝ C(Icc (0 : ℝ) 1, ℝ) := fun j ↦
    StrongDual.toWeakDual <| LinearMap.mkContinuous
      { toFun := fun f ↦ (S (Nk j))⁻¹ * ∑ n ∈ Finset.range (Nk j), a n * lam⁻¹ ^ n * I n f
        map_add' := fun f g ↦ by simp only [hI_add, mul_add, Finset.sum_add_distrib]
        map_smul' := fun r f ↦ by
          simp only [hI_smul, RingHom.id_apply, smul_eq_mul]
          rw [show ∑ n ∈ Finset.range (Nk j), a n * lam⁻¹ ^ n * (r * I n f) =
            r * ∑ n ∈ Finset.range (Nk j), a n * lam⁻¹ ^ n * I n f by
              rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring]; ring }
      1 fun f ↦ by
        change |(S (Nk j))⁻¹ * ∑ n ∈ Finset.range (Nk j), a n * lam⁻¹ ^ n * I n f| ≤ 1 * ‖f‖
        have hSp : 0 < S (Nk j) := lt_of_lt_of_le zero_lt_one (hS_ge1 j)
        rw [one_mul, abs_mul, abs_of_pos (inv_pos.mpr hSp)]
        have hsum : |∑ n ∈ Finset.range (Nk j), a n * lam⁻¹ ^ n * I n f| ≤ ‖f‖ * S (Nk j) := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans ?_; rw [Finset.mul_sum]
          refine Finset.sum_le_sum fun n _ ↦ ?_
          rw [abs_mul, abs_of_nonneg (mul_nonneg (ha_pos n).le (by positivity))]
          exact (mul_le_mul_of_nonneg_left (hI_bd n f)
            (mul_nonneg (ha_pos n).le (by positivity))).trans_eq (by dsimp [d]; ring)
        exact (mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hSp.le)).trans_eq
          (by rw [mul_comm ‖f‖, ← mul_assoc, inv_mul_cancel₀ hSp.ne', one_mul])
  obtain ⟨L, _, hL_cl⟩ := (WeakDual.isCompact_closedBall (0 : StrongDual ℝ C(Icc (0 : ℝ) 1, ℝ)) 1
    ).exists_clusterPt (f := Filter.map Λ atTop) (Filter.le_principal_iff.mpr <|
      Filter.mem_map.mpr <| Filter.univ_mem' fun j ↦ by
        simp only [mem_preimage, Metric.mem_closedBall, dist_zero_right, Λ,
          StrongDual.toStrongDual_toWeakDual]
        exact LinearMap.mkContinuous_norm_le _ zero_le_one _)
  have hL_le : ∀ (f : C(Icc (0 : ℝ) 1, ℝ)) (C : ℝ), (∀ᶠ j in atTop, Λ j f ≤ C) → L f ≤ C :=
    fun f C hev ↦ by
      by_contra hlt; push Not at hlt
      obtain ⟨j, hj1, hj2⟩ := ((Filter.frequently_map.mp (Filter.frequently_map.mp
        (clusterPt_iff_frequently.mp
          (hL_cl.map (WeakDual.continuous_eval continuous_id f).continuousAt
            tendsto_map) (Ioi C) (isOpen_Ioi.mem_nhds hlt)))).and_eventually hev).exists
      linarith [show C < Λ j f from hj1]
  have hL1 : L 1 = 1 := by
    have h1 : ∀ j, Λ j 1 = 1 := fun j ↦ inv_mul_cancel₀ (lt_of_lt_of_le zero_lt_one (hS_ge1 j)).ne'
    exact le_antisymm (hL_le 1 1 (Eventually.of_forall fun j ↦ (h1 j).le))
      (neg_le_neg_iff.mp (map_neg L 1 ▸
        hL_le (-1) (-1) (Eventually.of_forall fun j ↦ by simp [h1 j])))
  have hL_nn : ∀ f : C(Icc (0 : ℝ) 1, ℝ), 0 ≤ f → 0 ≤ L f := fun f hf ↦ by
    have := hL_le (-f) 0 (Eventually.of_forall fun j ↦ by
      rw [map_neg, neg_nonpos]
      exact mul_nonneg (inv_nonneg.mpr (zero_le_one.trans (hS_ge1 j)))
        (Finset.sum_nonneg fun n _ ↦ mul_nonneg (mul_nonneg (ha_pos n).le (by positivity))
          (setIntegral_nonneg measurableSet_Ico fun _ hx ↦
            hd.iterate_intervalTransferOp_nonneg φ₀ (fun _ _ ↦ hf _) n hx)))
    rw [map_neg] at this; linarith
  obtain ⟨ν, hν_prob, _, hν_int⟩ := LinearMap.exists_isProbabilityMeasure_integral_eq_div
    (WeakDual.toStrongDual L).toLinearMap (by simpa using hL1.symm ▸ zero_lt_one) hL_nn
  have hν_eq : ∀ f : C(Icc (0 : ℝ) 1, ℝ), ∫ x, f x ∂ν = L f := fun f ↦ by simpa [hL1] using hν_int f
  refine ⟨ν, hν_prob, fun n M f hM hbound ↦ ?_, fun g h hgh ↦ ?_⟩
  · rw [hν_eq f]
    refine patterson_cluster_upper_bound hc_nn ha_pos ha_ratio hlam hNk_tend hS_tend hS_ge1 hI_bd
      hL_le (fun _ _ ↦ rfl) hM fun m ↦ ?_
    refine (setIntegral_mono_on (hI_int (m + n) f) ((h1_int m).const_mul M) measurableSet_Ico
      fun x hx ↦ ?_).trans_eq (integral_const_mul _ _)
    rw [Function.iterate_add_apply, hd.iterate_intervalTransferOp φ₀ _ m hx,
      hd.iterate_intervalTransferOp φ₀ 1 m hx,
      finsum_mem_eq_finite_toFinset_sum _ (hd.finite_preimage_iterate_Ico m x),
      finsum_mem_eq_finite_toFinset_sum _ (hd.finite_preimage_iterate_Ico m x), Finset.mul_sum]
    exact Finset.sum_le_sum fun y hy ↦ by
      rw [Pi.one_apply, mul_one, mul_comm M]
      exact mul_le_mul_of_nonneg_left
        (hbound y ((hd.finite_preimage_iterate_Ico m x).mem_toFinset.mp hy).1) (Real.exp_nonneg _)
  · rw [hν_eq h, hν_eq g]
    exact patterson_cluster_conformal_eq hc_nn ha_pos ha0 ha_ratio hlam hNk1 hNk_tend hS_tend hS_ge1
      hdS_zero hI_bd hL_cl (fun _ _ ↦ rfl) fun m ↦
        setIntegral_congr_fun measurableSet_Ico fun _ hx ↦ by
          rw [Function.iterate_succ_apply]; exact iterate_intervalTransferOp_congr_Ico T φ₀ m hgh hx

private lemma patterson_measure_nonAtomic {T : ℝ → ℝ} {N : ℕ} {b : Fin (N + 1) → ℝ}
    (hd : IsPiecewiseMonotoneWith T b) {φ₀ : ℝ → ℝ} {c_hi : ℝ}
    (hhi : ∀ x ∈ Ico (0 : ℝ) 1, φ₀ x ≤ c_hi) (hlam : 0 < transferVolRate T φ₀)
    (hlt₀ : potentialTopRate T φ₀ < transferVolRate T φ₀) {ν_Icc : Measure (Icc (0 : ℝ) 1)}
    [IsProbabilityMeasure ν_Icc]
    (hν_bound : ∀ (n : ℕ) (M : ℝ) (f : C(Icc (0 : ℝ) 1, ℝ)), 0 ≤ M →
      (∀ z ∈ Ico (0 : ℝ) 1, (intervalTransferOp T φ₀)^[n] (extIcc f) z ≤ M) →
      ∫ x, f x ∂ν_Icc ≤ M * (transferVolRate T φ₀)⁻¹ ^ n)
    (y : Icc (0 : ℝ) 1) : ν_Icc {y} = 0 := by
  classical
  let lam := transferVolRate T φ₀
  have hbdd : BddAbove (φ₀ '' Ico (0 : ℝ) 1) := ⟨c_hi, by rintro _ ⟨x, hx, rfl⟩; exact hhi x hx⟩
  obtain ⟨m₀, hm₀1, hm₀_lt⟩ := (potentialTopRate_lt_iff hd.mapsTo_Ico hbdd hlam).mp hlt₀
  let θ := potentialTopGrowth T φ₀ m₀ / lam ^ m₀
  have hθ_nn : 0 ≤ θ :=
    div_nonneg (potentialTopGrowth_pos hd.mapsTo_Ico hbdd m₀).le (by positivity)
  have hθ_lt : θ < 1 := (div_lt_one (pow_pos hlam m₀)).mpr hm₀_lt
  have hmul : ∀ q, potentialTopGrowth T φ₀ (q * m₀) ≤ potentialTopGrowth T φ₀ m₀ ^ q := fun q ↦ by
    induction q with
    | zero => simp
    | succ k ih =>
      rw [Nat.succ_mul, pow_succ]
      exact (potentialTopGrowth_add_le hd.mapsTo_Ico hbdd (k * m₀) m₀).trans
        (mul_le_mul_of_nonneg_right ih (potentialTopGrowth_pos hd.mapsTo_Ico hbdd m₀).le)
  have hle_q : ∀ q ≥ 1, (ν_Icc {y}).toReal ≤ 3 * θ ^ q := fun q hq1 ↦ by
    let n := q * m₀; obtain ⟨δ, hδ_pos, hδ_card⟩ :=
      exists_preimage_ball_ncard_le_three hd
        (Nat.mul_pos (by omega : 0 < q) (by omega : 0 < m₀)) y.val
    let f : C(Icc (0 : ℝ) 1, ℝ) := ⟨fun x ↦ max 0 (1 - |x.val - y.val| / δ),
      continuous_const.max (continuous_const.sub
        (((continuous_subtypeVal.sub continuous_const).abs).div_const δ))⟩
    have hsup : ∀ z ∈ Ico (0 : ℝ) 1,
        (intervalTransferOp T φ₀)^[n] (extIcc f) z ≤ 3 * potentialTopGrowth T φ₀ n :=
      fun z hz ↦ by
      rw [hd.iterate_intervalTransferOp φ₀ (extIcc f) n hz,
        finsum_mem_eq_finite_toFinset_sum _ (hd.finite_preimage_iterate_Ico n z)]
      let A := (hd.finite_preimage_iterate_Ico n z).toFinset.filter fun x ↦ |x - y.val| < δ
      rw [← Finset.sum_subset (Finset.filter_subset (fun x ↦ |x - y.val| < δ) _) fun x hx hxA ↦ by
        have hge : δ ≤ |x - y.val| := by
          rw [Finset.mem_filter] at hxA; push Not at hxA; exact hxA hx
        have h1 : 1 ≤ |x - y.val| / δ := (one_le_div hδ_pos).mpr hge
        have hxI := ((hd.finite_preimage_iterate_Ico n z).mem_toFinset.mp hx).1
        simp [extIcc, f, projIcc_of_mem zero_le_one (Ico_subset_Icc_self hxI),
          max_eq_left (sub_nonpos.mpr h1)]]
      have hcard : A.card ≤ 3 := by
        rw [← ncard_coe_finset A]
        have hfin3 : {x ∈ Ico (0 : ℝ) 1 | (T^[n]) x = z ∧ |x - y.val| < δ}.Finite :=
          (hd.finite_preimage_iterate_Ico n z).subset fun _ hx ↦ ⟨hx.1, hx.2.1⟩
        exact (ncard_le_ncard (fun x hx ↦ by
          simp only [Finset.mem_coe, Finset.mem_filter, Set.Finite.mem_toFinset,
            mem_ofPred_eq, A] at hx; exact ⟨hx.1.1, hx.1.2, hx.2⟩) hfin3).trans (hδ_card z hz)
      calc ∑ x ∈ A, Real.exp (∑ k ∈ Finset.range n, φ₀ ((T^[k]) x)) * extIcc f x
          ≤ ∑ _x ∈ A, potentialTopGrowth T φ₀ n := Finset.sum_le_sum fun x hx ↦ by
            have hxI := ((hd.finite_preimage_iterate_Ico n z).mem_toFinset.mp
              (Finset.mem_filter.mp hx).1).1
            have hle1 : extIcc f x ≤ 1 :=
              max_le zero_le_one (sub_le_self 1 (div_nonneg (abs_nonneg _) hδ_pos.le))
            exact (mul_le_mul_of_nonneg_left hle1 (Real.exp_nonneg _)).trans
              (by rw [mul_one]; exact exp_birkhoff_le_potentialTopGrowth hd.mapsTo_Ico hbdd n hxI)
        _ ≤ 3 * potentialTopGrowth T φ₀ n := by
            rw [Finset.sum_const, nsmul_eq_mul]
            exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard)
              (potentialTopGrowth_pos hd.mapsTo_Ico hbdd n).le
    have hmeas_le : (ν_Icc {y}).toReal ≤ ∫ x, f x ∂ν_Icc := by
      rw [← Measure.real, ← integral_indicator_one (measurableSet_singleton y)]
      exact integral_mono (Integrable.indicator (integrable_const 1) (measurableSet_singleton y))
        (f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
        fun x ↦ by by_cases hx : x = y <;> simp [hx, f]
    calc (ν_Icc {y}).toReal ≤ (3 * potentialTopGrowth T φ₀ (q * m₀)) * lam⁻¹ ^ (q * m₀) :=
          hmeas_le.trans (hν_bound n _ f
            (mul_nonneg (by norm_num) (potentialTopGrowth_pos hd.mapsTo_Ico hbdd n).le) hsup)
      _ ≤ (3 * potentialTopGrowth T φ₀ m₀ ^ q) * (lam⁻¹ ^ m₀) ^ q := by
          rw [show lam⁻¹ ^ (q * m₀) = (lam⁻¹ ^ m₀) ^ q by rw [mul_comm, pow_mul]]
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hmul q) (by norm_num))
            (by positivity)
      _ = 3 * θ ^ q := by dsimp only [θ]; rw [div_pow, inv_pow, div_eq_mul_inv]; ring
  have h0 : (ν_Icc {y}).toReal ≤ 0 := ge_of_tendsto
    (by simpa only [mul_zero] using
      (tendsto_const_nhds (x := (3 : ℝ))).mul (tendsto_pow_atTop_nhds_zero_of_lt_one hθ_nn hθ_lt))
    (eventually_atTop.mpr ⟨1, hle_q⟩)
  exact ((ENNReal.toReal_eq_zero_iff _).mp (le_antisymm h0 ENNReal.toReal_nonneg)).resolve_right
    (measure_ne_top ν_Icc _)

private lemma patterson_branch_continuous_test {T : ℝ → ℝ} {N : ℕ} {b : Fin (N + 1) → ℝ}
    (hd : IsPiecewiseMonotoneWith T b) {φ₀ : ℝ → ℝ} (hφ₀_cont : Continuous φ₀)
    {ν_Icc : Measure (Icc (0 : ℝ) 1)} {ν_real : Measure ℝ}
    (hν_real_Ico : ν_real (Ico (0 : ℝ) 1)ᶜ = 0)
    (hint_Icc : ∀ f : C(Icc (0 : ℝ) 1, ℝ), ∫ x, extIcc f x ∂ν_real = ∫ x, f x ∂ν_Icc)
    (hν_conf : ∀ g h : C(Icc (0 : ℝ) 1, ℝ),
      (∀ z ∈ Ico (0 : ℝ) 1, extIcc h z = intervalTransferOp T φ₀ (extIcc g) z) →
      ∫ x, h x ∂ν_Icc = transferVolRate T φ₀ * ∫ x, g x ∂ν_Icc)
    (i : Fin N) {u v : ℝ} (huv_sub : Icc u v ⊆ openBranch b i)
    (g : C(Icc (0 : ℝ) 1, ℝ)) (hsupp : ∀ x ∈ Ico (0 : ℝ) 1, x ∉ Icc u v → extIcc g x = 0) :
    ∫ z in openBranchImage T b i,
      Real.exp (φ₀ (branchInv T b i z)) * extIcc g (branchInv T b i z) ∂ν_real =
    transferVolRate T φ₀ * ∫ x in openBranch b i, extIcc g x ∂ν_real := by
  classical
  have hbi_meas : MeasurableSet (openBranch b i) := isOpen_Ioo.measurableSet
  let hfn : ℝ → ℝ := (openBranchImage T b i).indicator
    (fun z ↦ Real.exp (φ₀ (branchInv T b i z)) * extIcc g (branchInv T b i z))
  have hhfn_cont : Continuous hfn := continuous_iff_continuousAt.mpr fun z ↦ by
    by_cases hz : z ∈ openBranchImage T b i
    · exact (((Real.continuous_exp.comp_continuousOn (hφ₀_cont.comp_continuousOn
          (continuousOn_branchInv hd i))).mul ((continuous_extIcc g).comp_continuousOn
          (continuousOn_branchInv hd i))).continuousAt
        ((isOpen_openBranchImage hd i).mem_nhds hz)).congr
        (Filter.eventually_of_mem ((isOpen_openBranchImage hd i).mem_nhds hz) fun w hw ↦
          (indicator_of_mem hw _).symm)
    · have hcl := (isCompact_Icc.image_of_continuousOn
        ((hd.continuousOn_openBranch i).mono huv_sub)).isClosed
      exact continuousAt_const.congr (Filter.eventually_of_mem
        (hcl.isOpen_compl.mem_nhds fun hm ↦ hz (image_mono huv_sub hm)) fun w hw ↦ by
          dsimp only [hfn]
          by_cases hwi : w ∈ openBranchImage T b i
          · rw [indicator_of_mem hwi, hsupp _
              (hd.openBranch_subset_Ico i (branchInv_mem_openBranch i hwi))
              (fun hm ↦ hw ⟨_, hm, branchInv_right_inv i hwi⟩), mul_zero]
          · exact (indicator_of_notMem hwi _).symm)
  let hC : C(Icc (0 : ℝ) 1, ℝ) := ⟨fun x ↦ hfn x.val, hhfn_cont.comp continuous_subtypeVal⟩
  have hhC : ∀ z ∈ Ico (0 : ℝ) 1, extIcc hC z = intervalTransferOp T φ₀ (extIcc g) z :=
    fun z hz ↦ by
      simp only [extIcc, hC, ContinuousMap.coe_mk, projIcc_of_mem zero_le_one
        (Ico_subset_Icc_self hz)]
      rw [hd.intervalTransferOp_eq_ambient_branch_sum φ₀ (extIcc g) z, Finset.sum_eq_zero
        fun j _ ↦ by
          have hnot : b j.castSucc ∉ Icc u v := fun hm ↦ by
            by_cases hji : j = i
            · subst hji; linarith [(huv_sub hm).1]
            · exact disjoint_left.mp (hd.pairwise_disjoint_branchAtom hji)
                (mem_branchAtom_iff.mpr ⟨le_rfl, hd.strictMono_breakpoint j.castSucc_lt_succ⟩)
                (openBranch_subset_branchAtom b i (huv_sub hm))
          by_cases hzm : z ∈ ({T (b j.castSucc)} : Set ℝ)
          · simp [hzm, hsupp _ (hd.breakpoint_castSucc_mem_Ico j) hnot]
          · simp [hzm], zero_add, Finset.sum_eq_single i (fun j _ hji ↦ by
        by_cases hzj : z ∈ openBranchImage T b j
        · rw [indicator_of_mem hzj, hsupp _
            (hd.openBranch_subset_Ico j (branchInv_mem_openBranch j hzj)) (fun hm ↦
              disjoint_left.mp (hd.pairwise_disjoint_branchAtom hji)
                (openBranch_subset_branchAtom b j (branchInv_mem_openBranch j hzj))
                (openBranch_subset_branchAtom b i (huv_sub hm))), mul_zero]
        · exact indicator_of_notMem hzj _) (fun hi ↦ absurd (Finset.mem_univ i) hi)]
  have hconf := hν_conf g hC hhC; rw [← hint_Icc hC, ← hint_Icc g] at hconf
  have hae1 : (fun z ↦ (openBranchImage T b i).indicator
      (fun u ↦ Real.exp (φ₀ (branchInv T b i u)) * extIcc g (branchInv T b i u)) z) =ᵐ[ν_real]
      extIcc hC := by
    filter_upwards [mem_ae_iff.mpr hν_real_Ico] with z hz
    simp only [extIcc, hC, ContinuousMap.coe_mk, projIcc_of_mem zero_le_one
      (Ico_subset_Icc_self hz), hfn]
  have hae2 : (openBranch b i).indicator (extIcc g) =ᵐ[ν_real] extIcc g := by
    filter_upwards [mem_ae_iff.mpr hν_real_Ico] with x hx
    by_cases hxi : x ∈ openBranch b i
    · exact indicator_of_mem hxi _
    · rw [indicator_of_notMem hxi, hsupp x hx fun hm ↦ hxi (huv_sub hm)]
  rw [← integral_indicator (hd.measurableSet_openBranchImage i),
    ← integral_indicator hbi_meas, integral_congr_ae hae1, integral_congr_ae hae2, hconf]

private lemma patterson_branch_measure_eq_Ioo {T : ℝ → ℝ} {N : ℕ} {b : Fin (N + 1) → ℝ}
    (hd : IsPiecewiseMonotoneWith T b) {φ₀ : ℝ → ℝ} (hφ₀_cont : Continuous φ₀) {c_hi : ℝ}
    (hhi : ∀ x ∈ Ico (0 : ℝ) 1, φ₀ x ≤ c_hi) (hlam : 0 < transferVolRate T φ₀)
    {ν_Icc : Measure (Icc (0 : ℝ) 1)} {ν_real : Measure ℝ} [IsProbabilityMeasure ν_real]
    (hν_real_Ico : ν_real (Ico (0 : ℝ) 1)ᶜ = 0)
    (hint_Icc : ∀ f : C(Icc (0 : ℝ) 1, ℝ), ∫ x, extIcc f x ∂ν_real = ∫ x, f x ∂ν_Icc)
    (hν_conf : ∀ g h : C(Icc (0 : ℝ) 1, ℝ),
      (∀ z ∈ Ico (0 : ℝ) 1, extIcc h z = intervalTransferOp T φ₀ (extIcc g) z) →
      ∫ x, h x ∂ν_Icc = transferVolRate T φ₀ * ∫ x, g x ∂ν_Icc)
    (i : Fin N)
    [IsFiniteMeasure (Measure.map (branchInv T b i)
      ((ν_real.restrict (openBranchImage T b i)).withDensity
        (fun z ↦ ENNReal.ofReal (Real.exp (φ₀ (branchInv T b i z))))))]
    {u v : ℝ} (hu : b i.castSucc < u) (hv : v < b i.succ) :
    Measure.map (branchInv T b i)
      ((ν_real.restrict (openBranchImage T b i)).withDensity
        (fun z ↦ ENNReal.ofReal (Real.exp (φ₀ (branchInv T b i z))))) (Ioo u v) =
    (ENNReal.ofReal (transferVolRate T φ₀) • ν_real.restrict (openBranch b i)) (Ioo u v) := by
  classical
  let lam := transferVolRate T φ₀
  have hbi_meas : MeasurableSet (openBranch b i) := isOpen_Ioo.measurableSet
  let ρ := (ν_real.restrict (openBranchImage T b i)).withDensity
    (fun z ↦ ENNReal.ofReal (Real.exp (φ₀ (branchInv T b i z))))
  let μ₁ := Measure.map (branchInv T b i) ρ
  let μ₂ := ENNReal.ofReal lam • ν_real.restrict (openBranch b i)
  have : IsFiniteMeasure μ₂ := ⟨by
    simp only [μ₂, smul_apply, smul_eq_mul]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)⟩
  have huv_sub : Icc u v ⊆ openBranch b i := fun _ hx ↦ ⟨hu.trans_le hx.1, hx.2.trans_lt hv⟩
  let g : ℕ → C(Icc (0 : ℝ) 1, ℝ) := fun k ↦
    ⟨fun x ↦ min 1 (((k : ℝ) + 1) * max 0 (min (x.val - u) (v - x.val))),
      continuous_const.min (continuous_const.mul (continuous_const.max
        ((continuous_subtypeVal.sub continuous_const).min
          (continuous_const.sub continuous_subtypeVal))))⟩
  have hg_nn : ∀ k x, 0 ≤ extIcc (g k) x := fun k x ↦ le_min zero_le_one (by positivity)
  have hg_le1 : ∀ k x, extIcc (g k) x ≤ 1 := fun k x ↦ min_le_left _ _
  have hg_zero : ∀ k x, x ∈ Ico (0 : ℝ) 1 → x ∉ Ioo u v → extIcc (g k) x = 0 :=
    fun k x hx hxu ↦ by
      have hle0 : min (x - u) (v - x) ≤ 0 := by
        rw [mem_Ioo, not_and_or, not_lt, not_lt] at hxu
        rcases hxu with h1 | h2
        · exact (min_le_left _ _).trans (by linarith)
        · exact (min_le_right _ _).trans (by linarith)
      simp only [extIcc, g, ContinuousMap.coe_mk, projIcc_of_mem zero_le_one
        (Ico_subset_Icc_self hx), max_eq_left hle0, mul_zero, min_eq_right zero_le_one]
  have hg_tend : ∀ x ∈ Ico (0 : ℝ) 1,
      Tendsto (fun k ↦ extIcc (g k) x) atTop (nhds ((Ioo u v).indicator 1 x)) := fun x hx ↦ by
    by_cases hxu : x ∈ Ioo u v
    · rw [indicator_of_mem hxu, Pi.one_apply]
      have hpos : 0 < min (x - u) (v - x) := lt_min (by linarith [hxu.1]) (by linarith [hxu.2])
      refine tendsto_const_nhds.congr' ?_
      filter_upwards
        [tendsto_natCast_atTop_atTop.eventually_ge_atTop (1 / min (x - u) (v - x))] with k hk
      have h1 : 1 ≤ ((k : ℝ) + 1) * min (x - u) (v - x) := by
        have := (div_le_iff₀ hpos).mp hk; nlinarith
      simp only [extIcc, g, ContinuousMap.coe_mk, projIcc_of_mem zero_le_one
        (Ico_subset_Icc_self hx), max_eq_right hpos.le, min_eq_left h1]
    · rw [indicator_of_notMem hxu]
      exact tendsto_const_nhds.congr fun k ↦ (hg_zero k x hx hxu).symm
  have ht_lhs := tendsto_integral_of_dominated_convergence
    (μ := ν_real.restrict (openBranchImage T b i))
    (F := fun k z ↦ Real.exp (φ₀ (branchInv T b i z)) * extIcc (g k) (branchInv T b i z))
    (f := fun z ↦ Real.exp (φ₀ (branchInv T b i z)) * (Ioo u v).indicator 1 (branchInv T b i z))
    (fun _ ↦ Real.exp c_hi)
    (fun k ↦ ((Real.continuous_exp.measurable.comp (hφ₀_cont.measurable.comp
      (hd.measurable_branchInv i))).mul ((continuous_extIcc (g k)).measurable.comp
      (hd.measurable_branchInv i))).aestronglyMeasurable) (integrable_const _)
    (fun k ↦ ae_restrict_of_forall_mem (hd.measurableSet_openBranchImage i) fun z hz ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), abs_of_nonneg (hg_nn k _)]
      exact (mul_le_mul_of_nonneg_left (hg_le1 k _) (Real.exp_nonneg _)).trans
        (by rw [mul_one]; exact Real.exp_le_exp.mpr
              (hhi _ (hd.openBranch_subset_Ico i (branchInv_mem_openBranch i hz)))))
    (ae_restrict_of_forall_mem (hd.measurableSet_openBranchImage i) fun z hz ↦
      tendsto_const_nhds.mul (hg_tend _ (hd.openBranch_subset_Ico i
        (branchInv_mem_openBranch i hz))))
  have ht_rhs := (tendsto_const_nhds (x := lam)).mul (tendsto_integral_of_dominated_convergence
    (μ := ν_real.restrict (openBranch b i)) (fun _ ↦ (1 : ℝ))
    (fun k ↦ (continuous_extIcc (g k)).measurable.aestronglyMeasurable) (integrable_const 1)
    (fun k ↦ ae_restrict_of_forall_mem hbi_meas fun x _ ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (hg_nn k x)]; exact hg_le1 k x)
    (ae_restrict_of_forall_mem hbi_meas fun x hx ↦
      hg_tend x (hd.openBranch_subset_Ico i hx)))
  have hint_eq := tendsto_nhds_unique (ht_lhs.congr fun k ↦
    patterson_branch_continuous_test hd hφ₀_cont hν_real_Ico hint_Icc hν_conf i huv_sub (g k)
      fun x hx hnot ↦ hg_zero k x hx fun hm ↦ hnot ⟨hm.1.le, hm.2.le⟩) ht_rhs
  have h1_val : (μ₁ (Ioo u v)).toReal = ∫ z in openBranchImage T b i,
      Real.exp (φ₀ (branchInv T b i z)) * (Ioo u v).indicator 1 (branchInv T b i z) ∂ν_real := by
    rw [← Measure.real, ← integral_indicator_one (μ := μ₁) isOpen_Ioo.measurableSet]
    dsimp only [μ₁, ρ]
    have hdens_meas : Measurable (fun z ↦ ENNReal.ofReal (Real.exp (φ₀ (branchInv T b i z)))) :=
      ENNReal.measurable_ofReal.comp (Real.continuous_exp.measurable.comp
        (hφ₀_cont.measurable.comp (hd.measurable_branchInv i)))
    have hm1 : AEStronglyMeasurable (fun x : ℝ ↦ (Ioo u v).indicator (1 : ℝ → ℝ) x)
        (Measure.map (branchInv T b i) ((ν_real.restrict (openBranchImage T b i)).withDensity
          (fun z ↦ ENNReal.ofReal (Real.exp (φ₀ (branchInv T b i z)))))) :=
      ((measurable_const (a := (1 : ℝ))).indicator isOpen_Ioo.measurableSet).aestronglyMeasurable
    rw [integral_map (hd.measurable_branchInv i).aemeasurable hm1,
      integral_withDensity_eq_integral_toReal_smul hdens_meas
        (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
    exact setIntegral_congr_fun (hd.measurableSet_openBranchImage i) fun z _ ↦ by
      rw [ENNReal.toReal_ofReal (Real.exp_nonneg _), smul_eq_mul]
  have h2_val : (μ₂ (Ioo u v)).toReal =
      lam * ∫ x in openBranch b i, (Ioo u v).indicator 1 x ∂ν_real := by
    rw [integral_indicator_one isOpen_Ioo.measurableSet, Measure.real]
    simp only [μ₂, lam, smul_apply, smul_eq_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal hlam.le]
  exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top μ₁ _) (measure_ne_top μ₂ _)).mp
    (by rw [h1_val, h2_val, hint_eq])

private lemma patterson_branch_measure_eq {T : ℝ → ℝ} {N : ℕ} {b : Fin (N + 1) → ℝ}
    (hd : IsPiecewiseMonotoneWith T b) {φ₀ : ℝ → ℝ} (hφ₀_cont : Continuous φ₀) {c_hi : ℝ}
    (hhi : ∀ x ∈ Ico (0 : ℝ) 1, φ₀ x ≤ c_hi) (hlam : 0 < transferVolRate T φ₀)
    {ν_Icc : Measure (Icc (0 : ℝ) 1)} {ν_real : Measure ℝ} [IsProbabilityMeasure ν_real]
    (hν_real_na : ∀ y : ℝ, ν_real {y} = 0) (hν_real_Ico : ν_real (Ico (0 : ℝ) 1)ᶜ = 0)
    (hint_Icc : ∀ f : C(Icc (0 : ℝ) 1, ℝ), ∫ x, extIcc f x ∂ν_real = ∫ x, f x ∂ν_Icc)
    (hν_conf : ∀ g h : C(Icc (0 : ℝ) 1, ℝ),
      (∀ z ∈ Ico (0 : ℝ) 1, extIcc h z = intervalTransferOp T φ₀ (extIcc g) z) →
      ∫ x, h x ∂ν_Icc = transferVolRate T φ₀ * ∫ x, g x ∂ν_Icc)
    (i : Fin N) :
    Measure.map (branchInv T b i)
      ((ν_real.restrict (openBranchImage T b i)).withDensity
        (fun z ↦ ENNReal.ofReal (Real.exp (φ₀ (branchInv T b i z))))) =
    ENNReal.ofReal (transferVolRate T φ₀) • ν_real.restrict (openBranch b i) := by
  classical
  let lam := transferVolRate T φ₀
  have hbi_meas : MeasurableSet (openBranch b i) := isOpen_Ioo.measurableSet
  let ρ := (ν_real.restrict (openBranchImage T b i)).withDensity
    (fun z ↦ ENNReal.ofReal (Real.exp (φ₀ (branchInv T b i z))))
  let μ₁ := Measure.map (branchInv T b i) ρ
  let μ₂ := ENNReal.ofReal lam • ν_real.restrict (openBranch b i)
  have hρ_fin : IsFiniteMeasure ρ := ⟨by
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    exact (lintegral_mono_ae (ae_restrict_of_forall_mem (hd.measurableSet_openBranchImage i)
      fun z hz ↦ ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr
        (hhi _ (hd.openBranch_subset_Ico i (branchInv_mem_openBranch i hz)))))).trans_lt (by
        rw [lintegral_const]
        exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _))⟩
  have : IsFiniteMeasure μ₁ := Measure.isFiniteMeasure_map ρ (branchInv T b i)
  have : IsFiniteMeasure μ₂ := ⟨by
    simp only [μ₂, smul_apply, smul_eq_mul]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)⟩
  have hμ₁_na : ∀ y : ℝ, μ₁ {y} = 0 := fun y ↦ by
    have hnull : ν_real (branchInv T b i ⁻¹' {y} ∩ openBranchImage T b i) = 0 :=
      measure_mono_null (fun z ⟨hz1, hz2⟩ ↦ by
        rw [mem_singleton_iff]; rw [mem_preimage, mem_singleton_iff] at hz1
        rw [← hz1, branchInv_right_inv i hz2]) (hν_real_na (T y))
    rw [Measure.map_apply (hd.measurable_branchInv i) (measurableSet_singleton y),
      withDensity_apply _ ((hd.measurable_branchInv i) (measurableSet_singleton y)),
      Measure.restrict_restrict ((hd.measurable_branchInv i) (measurableSet_singleton y)),
      Measure.restrict_eq_zero.mpr hnull, lintegral_zero_measure]
  have hμ₂_na : ∀ y : ℝ, μ₂ {y} = 0 := fun y ↦ by
    simp [μ₂, Measure.restrict_apply (measurableSet_singleton y),
      measure_mono_null inter_subset_left (hν_real_na y)]
  have hμ₁_supp : μ₁ (openBranch b i)ᶜ = 0 := by
    rw [Measure.map_apply (hd.measurable_branchInv i) hbi_meas.compl,
      withDensity_apply _ ((hd.measurable_branchInv i) hbi_meas.compl),
      Measure.restrict_restrict ((hd.measurable_branchInv i) hbi_meas.compl),
      show branchInv T b i ⁻¹' (openBranch b i)ᶜ ∩ openBranchImage T b i = ∅ from
        eq_empty_iff_forall_notMem.mpr fun z ⟨hz1, hz2⟩ ↦ hz1 (branchInv_mem_openBranch i hz2),
      Measure.restrict_empty, lintegral_zero_measure]
  have hμ₂_supp : μ₂ (openBranch b i)ᶜ = 0 := by
    rw [smul_apply, Measure.restrict_apply hbi_meas.compl, compl_inter_self, measure_empty,
      smul_zero]
  refine Measure.ext_of_Iic μ₁ μ₂ fun t ↦ ?_
  have hsplit : ∀ (μ : Measure ℝ), μ (openBranch b i)ᶜ = 0 →
      μ (Iic t) = μ (Iic t ∩ openBranch b i) := fun μ hsupp ↦ by
    have := measure_inter_add_sdiff (μ := μ) (Iic t) hbi_meas
    rw [Set.sdiff_eq, measure_mono_null inter_subset_right hsupp, add_zero] at this
    exact this.symm
  rw [hsplit μ₁ hμ₁_supp, hsplit μ₂ hμ₂_supp]
  by_cases ht : t ≤ b i.castSucc
  · rw [show Iic t ∩ openBranch b i = ∅ from eq_empty_iff_forall_notMem.mpr fun _ ⟨h1, h2⟩ ↦ by
      linarith [mem_Iic.mp h1, (mem_openBranch_iff.mp h2).1], measure_empty, measure_empty]
  · push Not at ht; let v := min t (b i.succ)
    have hv_gt : b i.castSucc < v := lt_min ht (hd.strictMono_breakpoint i.castSucc_lt_succ)
    have heq_Ioo : ∀ (μ : Measure ℝ), μ {t} = 0 →
        μ (Iic t ∩ openBranch b i) = μ (Ioo (b i.castSucc) v) := fun μ hna ↦
      le_antisymm ((measure_mono (s := Iic t ∩ openBranch b i) (t := Ioo (b i.castSucc) v ∪ {t})
        fun x ⟨h1, h2⟩ ↦ (eq_or_lt_of_le (mem_Iic.mp h1)).elim
          (fun e ↦ Or.inr e) (fun hlt' ↦ Or.inl ⟨(mem_openBranch_iff.mp h2).1,
            lt_min hlt' (mem_openBranch_iff.mp h2).2⟩)).trans
        ((measure_union_le _ _).trans_eq (by rw [hna, add_zero])))
        (measure_mono fun _ hx ↦ ⟨(hx.2.trans_le (min_le_left _ _)).le, hx.1,
          hx.2.trans_le (min_le_right _ _)⟩)
    rw [heq_Ioo μ₁ (hμ₁_na t), heq_Ioo μ₂ (hμ₂_na t)]
    let δ : ℕ → ℝ := fun k ↦ (v - b i.castSucc) / (3 * ((k : ℝ) + 1))
    have hδ_pos : ∀ k, 0 < δ k := fun k ↦ div_pos (by linarith) (by positivity)
    have hmono : Monotone fun k ↦ Ioo (b i.castSucc + δ k) (v - δ k) := fun m n hmn ↦
      have hle : δ n ≤ δ m := div_le_div_of_nonneg_left (by linarith) (by positivity) (by gcongr)
      fun _ hx ↦ ⟨by linarith [hx.1], by linarith [hx.2]⟩
    have hunion : (⋃ k : ℕ, Ioo (b i.castSucc + δ k) (v - δ k)) = Ioo (b i.castSucc) v := by
      ext x; simp only [mem_iUnion, mem_Ioo]
      refine ⟨fun ⟨k, h1, h2⟩ ↦ ⟨by linarith [hδ_pos k], by linarith [hδ_pos k]⟩,
        fun ⟨h1, h2⟩ ↦ ?_⟩
      obtain ⟨k, hk⟩ := exists_nat_gt ((v - b i.castSucc) / (3 * min (x - b i.castSucc) (v - x)))
      have hmin : 0 < min (x - b i.castSucc) (v - x) := lt_min (by linarith) (by linarith)
      have hδlt : δ k < min (x - b i.castSucc) (v - x) := by
        rw [div_lt_iff₀ (by positivity : (0 : ℝ) < 3 * (k + 1))]
        have := (div_lt_iff₀ (by positivity : (0 : ℝ) < 3 * min (x - b i.castSucc) (v - x))).mp hk
        nlinarith
      exact ⟨k, by linarith [hδlt.trans_le (min_le_left _ _)],
        by linarith [hδlt.trans_le (min_le_right _ _)]⟩
    exact tendsto_nhds_unique
      ((hunion ▸ tendsto_measure_iUnion_atTop (μ := μ₁) hmono).congr fun k ↦
        patterson_branch_measure_eq_Ioo hd hφ₀_cont hhi hlam hν_real_Ico hint_Icc hν_conf i
          (by linarith [hδ_pos k]) (lt_of_lt_of_le (by linarith [hδ_pos k]) (min_le_right _ _)))
      (hunion ▸ tendsto_measure_iUnion_atTop (μ := μ₂) hmono)

private lemma patterson_borel_conformality {T : ℝ → ℝ} {N : ℕ} {b : Fin (N + 1) → ℝ}
    (hd : IsPiecewiseMonotoneWith T b) {φ φ₀ : ℝ → ℝ} (hφ₀_cont : Continuous φ₀) {c_hi : ℝ}
    (hhi : ∀ x ∈ Ico (0 : ℝ) 1, φ₀ x ≤ c_hi) (hlam : 0 < transferVolRate T φ₀)
    (hL_eq : ∀ w x, intervalTransferOp T φ₀ w x = intervalTransferOp T φ w x)
    (hvol_eq : transferVolRate T φ₀ = transferVolRate T φ)
    {ν_real : Measure ℝ} [IsProbabilityMeasure ν_real] {ν : Measure (Set.Ico (0 : ℝ) 1)}
    (hmap_ν : Measure.map (Subtype.val : Set.Ico (0 : ℝ) 1 → ℝ) ν = ν_real)
    (hν_real_na : ∀ y : ℝ, ν_real {y} = 0) (hν_real_Ico : ν_real (Ico (0 : ℝ) 1)ᶜ = 0)
    (hbranch_eq : ∀ i : Fin N,
      Measure.map (branchInv T b i)
        ((ν_real.restrict (openBranchImage T b i)).withDensity
          (fun z ↦ ENNReal.ofReal (Real.exp (φ₀ (branchInv T b i z))))) =
      ENNReal.ofReal (transferVolRate T φ₀) • ν_real.restrict (openBranch b i))
    {w : ℝ → ℝ} (hw : Measurable w) (hwb : ∃ C, ∀ x ∈ Ico (0 : ℝ) 1, |w x| ≤ C) :
    ∫ x : Set.Ico (0 : ℝ) 1, intervalTransferOp T φ w x.val ∂ν =
      transferVolRate T φ * ∫ x : Set.Ico (0 : ℝ) 1, w x.val ∂ν := by
  let lam := transferVolRate T φ₀
  obtain ⟨C, hC⟩ := hwb
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC 0 ⟨le_rfl, zero_lt_one⟩)
  rw [← hvol_eq, show (fun x : Set.Ico (0 : ℝ) 1 ↦ intervalTransferOp T φ w x.val) =
      fun x ↦ intervalTransferOp T φ₀ w x.val from funext fun x ↦ (hL_eq w x.val).symm,
    ← integral_map (μ := ν) measurable_subtypeVal.aemeasurable
      (hd.measurable_intervalTransferOp hφ₀_cont.measurable hw).aestronglyMeasurable,
    ← integral_map (μ := ν) measurable_subtypeVal.aemeasurable hw.aestronglyMeasurable, hmap_ν]
  have hw_ae : ∀ᵐ x ∂ν_real, ‖w x‖ ≤ C := by
    filter_upwards [mem_ae_iff.mpr hν_real_Ico] with x hx
    rw [Real.norm_eq_abs]; exact hC x hx
  have hw_int : Integrable w ν_real := Integrable.mono' (integrable_const C)
    hw.aestronglyMeasurable hw_ae
  have hbi_int : ∀ i : Fin N, Integrable (fun z ↦ (openBranchImage T b i).indicator
      (fun u ↦ Real.exp (φ₀ (branchInv T b i u)) * w (branchInv T b i u)) z) ν_real := fun i ↦
    Integrable.mono' (integrable_const (Real.exp c_hi * C))
      (((Real.continuous_exp.measurable.comp (hφ₀_cont.measurable.comp
        (hd.measurable_branchInv i))).mul (hw.comp (hd.measurable_branchInv i))).indicator
        (hd.measurableSet_openBranchImage i)).aestronglyMeasurable
      (Eventually.of_forall fun z ↦ by
        by_cases hz : z ∈ openBranchImage T b i
        · rw [indicator_of_mem hz, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
          have hy := hd.openBranch_subset_Ico i (branchInv_mem_openBranch i hz)
          exact mul_le_mul (Real.exp_le_exp.mpr (hhi _ hy)) (hC _ hy) (abs_nonneg _)
            (Real.exp_nonneg _)
        · rw [indicator_of_notMem hz, norm_zero]; positivity)
  have hbranch_int : ∀ i : Fin N,
      ∫ z in openBranchImage T b i,
        Real.exp (φ₀ (branchInv T b i z)) * w (branchInv T b i z) ∂ν_real =
      lam * ∫ x in openBranch b i, w x ∂ν_real := fun i ↦ by
    have hdens_meas : Measurable (fun z ↦ ENNReal.ofReal (Real.exp (φ₀ (branchInv T b i z)))) :=
      ENNReal.measurable_ofReal.comp (Real.continuous_exp.measurable.comp
        (hφ₀_cont.measurable.comp (hd.measurable_branchInv i)))
    have h1 := congr_arg (fun μ ↦ ∫ x, w x ∂μ) (hbranch_eq i)
    rw [integral_map (hd.measurable_branchInv i).aemeasurable hw.aestronglyMeasurable,
      integral_withDensity_eq_integral_toReal_smul hdens_meas
        (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top),
      integral_smul_measure, ENNReal.toReal_ofReal hlam.le, smul_eq_mul] at h1
    rw [← h1]
    exact setIntegral_congr_fun (hd.measurableSet_openBranchImage i) fun z _ ↦ by
      rw [ENNReal.toReal_ofReal (Real.exp_nonneg _), smul_eq_mul]
  have hbp_null : ν_real (⋃ i : Fin N, ({T (b i.castSucc)} : Set ℝ)) = 0 :=
    measure_iUnion_null fun i ↦ hν_real_na (T (b i.castSucc))
  have hae_L : intervalTransferOp T φ₀ w =ᵐ[ν_real] fun z ↦ ∑ i : Fin N,
      (openBranchImage T b i).indicator
        (fun u ↦ Real.exp (φ₀ (branchInv T b i u)) * w (branchInv T b i u)) z := by
    have hae_bp : ∀ᵐ z ∂ν_real, z ∉ ⋃ i : Fin N, ({T (b i.castSucc)} : Set ℝ) := by
      rw [ae_iff]; simpa only [not_not, ofPred_mem_eq] using hbp_null
    filter_upwards [hae_bp] with z hz
    rw [hd.intervalTransferOp_eq_ambient_branch_sum φ₀ w z, Finset.sum_eq_zero fun i _ ↦
      indicator_of_notMem (fun hm ↦ hz (mem_iUnion.mpr ⟨i, hm⟩)) _, zero_add]
  have hUnion : ν_real (⋃ i : Fin N, openBranch b i)ᶜ = 0 :=
    measure_mono_null (fun x hx ↦ by
      by_cases hxI : x ∈ Ico (0 : ℝ) 1
      · obtain ⟨i, hi⟩ := mem_iUnion.mp (hd.iUnion_branchAtom.symm ▸ hxI)
        rcases eq_or_lt_of_le (mem_branchAtom_iff.mp hi).1 with hbp | hgt
        · exact Or.inr (mem_iUnion.mpr ⟨i, hbp.symm⟩)
        · exact False.elim (hx (mem_iUnion.mpr ⟨i, mem_openBranch_iff.mpr
            ⟨hgt, (mem_branchAtom_iff.mp hi).2⟩⟩))
      · exact Or.inl hxI)
      (measure_union_null hν_real_Ico (measure_iUnion_null fun i ↦ hν_real_na _))
  calc ∫ x, intervalTransferOp T φ₀ w x ∂ν_real
      = ∫ z, ∑ i : Fin N, (openBranchImage T b i).indicator
          (fun u ↦ Real.exp (φ₀ (branchInv T b i u)) * w (branchInv T b i u)) z ∂ν_real :=
        integral_congr_ae hae_L
    _ = ∑ i : Fin N, ∫ z in openBranchImage T b i,
          Real.exp (φ₀ (branchInv T b i z)) * w (branchInv T b i z) ∂ν_real := by
        rw [integral_finsetSum _ fun i _ ↦ hbi_int i]
        exact Finset.sum_congr rfl fun i _ ↦ integral_indicator (hd.measurableSet_openBranchImage i)
    _ = lam * ∑ i : Fin N, ∫ x in openBranch b i, w x ∂ν_real := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ hbranch_int i
    _ = lam * ∫ x, w x ∂ν_real := by
        rw [← integral_biUnion_finset Finset.univ (s := openBranch b)
          (fun _ _ ↦ isOpen_Ioo.measurableSet)
          (fun i _ j _ hij ↦ (hd.pairwise_disjoint_branchAtom hij).mono
            (openBranch_subset_branchAtom b i) (openBranch_subset_branchAtom b j))
          (fun _ _ ↦ hw_int.integrableOn),
          show (⋃ i ∈ (Finset.univ : Finset (Fin N)), openBranch b i) =
            ⋃ i : Fin N, openBranch b i by simp,
          Measure.restrict_eq_self_of_ae_mem (mem_ae_iff.mpr hUnion)]

private lemma patterson_pos_measure_Ioo {T : ℝ → ℝ} {N : ℕ} {b : Fin (N + 1) → ℝ}
    (hd : IsPiecewiseMonotoneWith T b) (hex : IsTopologicallyExactOn T (Ico (0 : ℝ) 1))
    {φ φ₀ : ℝ → ℝ} (hφ₀_cont : Continuous φ₀) {c_lo c_hi : ℝ}
    (hlo : ∀ x ∈ Ico (0 : ℝ) 1, c_lo ≤ φ₀ x) (hhi : ∀ x ∈ Ico (0 : ℝ) 1, φ₀ x ≤ c_hi)
    (hLit_eq : ∀ n w, (intervalTransferOp T φ₀)^[n] w = (intervalTransferOp T φ)^[n] w)
    (hvol_eq : transferVolRate T φ₀ = transferVolRate T φ) (hlam : 0 < transferVolRate T φ₀)
    {ν : Measure (Set.Ico (0 : ℝ) 1)} [IsProbabilityMeasure ν]
    (hconf_ν : ∀ w : ℝ → ℝ, Measurable w → (∃ C, ∀ x ∈ Ico (0 : ℝ) 1, |w x| ≤ C) →
      ∫ x : Set.Ico (0 : ℝ) 1, intervalTransferOp T φ w x.val ∂ν =
        transferVolRate T φ * ∫ x : Set.Ico (0 : ℝ) 1, w x.val ∂ν)
    {a c : ℝ} (ha : 0 ≤ a) (hac : a < c) (hc : c ≤ 1) :
    0 < ν (Subtype.val ⁻¹' Ioo a c) := by
  let lam := transferVolRate T φ₀
  have hconf_it : ∀ (n : ℕ) (w : ℝ → ℝ), Measurable w →
      (∃ C, ∀ x ∈ Ico (0 : ℝ) 1, |w x| ≤ C) →
      ∫ x : Set.Ico (0 : ℝ) 1, (intervalTransferOp T φ)^[n] w x.val ∂ν =
        lam ^ n * ∫ x : Set.Ico (0 : ℝ) 1, w x.val ∂ν := fun n ↦ by
    induction n with
    | zero => intro _ _ _; simp
    | succ k ih =>
      intro w hw ⟨C, hC⟩
      have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC 0 ⟨le_rfl, zero_lt_one⟩)
      have hmeas_k : Measurable ((intervalTransferOp T φ)^[k] w) := by
        rw [← hLit_eq]
        exact hd.measurable_iterate_intervalTransferOp hφ₀_cont.measurable hw k
      rw [show (fun x : Set.Ico (0 : ℝ) 1 ↦ (intervalTransferOp T φ)^[k + 1] w x.val) =
          fun x ↦ intervalTransferOp T φ ((intervalTransferOp T φ)^[k] w) x.val from
        funext fun x ↦ Function.iterate_succ_apply' _ k w ▸ rfl,
        hconf_ν _ hmeas_k ⟨C * ((2 * N : ℝ) * Real.exp c_hi) ^ k, fun x hx ↦ by
            rw [← hLit_eq]
            exact (hd.abs_iterate_intervalTransferOp_le φ₀ hC k hx).trans
              (mul_le_mul_of_nonneg_left (hd.iterate_intervalTransferOp_one_le hhi k hx) hC0)⟩,
        ← hvol_eq, ih w hw ⟨C, hC⟩, pow_succ']; ring
  have hsub : Ioo a c ⊆ Ico (0 : ℝ) 1 := fun _ hx ↦ ⟨ha.trans hx.1.le, hx.2.trans_le hc⟩
  obtain ⟨n, hn⟩ := (isTopologicallyExactOn_iff.mp hex) (Ioo a c)
    ⟨Ioo a c, isOpen_Ioo, inter_eq_left.mpr hsub⟩ ⟨(a + c) / 2, by linarith, by linarith⟩
  let w : ℝ → ℝ := (Ioo a c).indicator 1
  have hw_meas : Measurable w := measurable_const.indicator isOpen_Ioo.measurableSet
  have hw_bdd : ∃ C, ∀ x ∈ Ico (0 : ℝ) 1, |w x| ≤ C := ⟨1, fun x _ ↦ by
    by_cases hx : x ∈ Ioo a c <;> simp [w, hx]⟩
  have hmeas_n : Measurable (fun x : Set.Ico (0 : ℝ) 1 ↦ (intervalTransferOp T φ)^[n] w x.val) := by
    rw [show (fun x : Set.Ico (0 : ℝ) 1 ↦ (intervalTransferOp T φ)^[n] w x.val) =
        fun x ↦ (intervalTransferOp T φ₀)^[n] w x.val from
      funext fun x ↦ (congrFun (hLit_eq n w) x.val).symm]
    exact (hd.measurable_iterate_intervalTransferOp hφ₀_cont.measurable hw_meas n).comp
      measurable_subtypeVal
  have hint_pos : Real.exp c_lo ^ n ≤ lam ^ n * (ν (Subtype.val ⁻¹' Ioo a c)).toReal := by
    rw [show Real.exp c_lo ^ n = ∫ _x : Set.Ico (0 : ℝ) 1, Real.exp c_lo ^ n ∂ν by
        simp [integral_const],
      show (ν (Subtype.val ⁻¹' Ioo a c)).toReal = ∫ x : Set.Ico (0 : ℝ) 1, w x.val ∂ν by
        rw [show (fun x : Set.Ico (0 : ℝ) 1 ↦ w x.val) =
          (Subtype.val ⁻¹' Ioo a c).indicator (1 : Set.Ico (0 : ℝ) 1 → ℝ) from
            funext fun x ↦ by by_cases hx : x.val ∈ Ioo a c <;> simp [w, hx],
          integral_indicator_one (isOpen_Ioo.measurableSet.preimage measurable_subtypeVal),
          Measure.real], ← hconf_it n w hw_meas hw_bdd]
    refine integral_mono (integrable_const _) (Integrable.mono'
      (integrable_const (((2 * N : ℝ) * Real.exp c_hi) ^ n)) hmeas_n.aestronglyMeasurable
      (Eventually.of_forall fun x ↦ by
        rw [← hLit_eq, Real.norm_eq_abs]
        exact (hd.abs_iterate_intervalTransferOp_le φ₀ (C := 1) (fun y _ ↦ by
          by_cases hy : y ∈ Ioo a c <;> simp [w, hy]) n x.property).trans
          (by rw [one_mul]; exact hd.iterate_intervalTransferOp_one_le hhi n x.property))) fun x ↦
              ?_
    rw [← hLit_eq, hd.iterate_intervalTransferOp φ₀ w n x.property,
      finsum_mem_eq_finite_toFinset_sum _ (hd.finite_preimage_iterate_Ico n x.val)]
    obtain ⟨y, hyac, hyx⟩ := hn x.property
    exact (show Real.exp c_lo ^ n ≤ Real.exp (∑ k ∈ Finset.range n, φ₀ ((T^[k]) y)) * w y by
      dsimp only [w]
      rw [indicator_of_mem hyac, Pi.one_apply, mul_one, ← Real.exp_natCast_mul]
      exact Real.exp_le_exp.mpr ((by simp : (n : ℝ) * c_lo = ∑ _k ∈ Finset.range n, c_lo) ▸
        Finset.sum_le_sum fun k _ ↦ hlo _ (hd.mapsTo_Ico.iterate k (hsub hyac)))).trans
      (Finset.single_le_sum
        (f := fun u ↦ Real.exp (∑ k ∈ Finset.range n, φ₀ ((T^[k]) u)) * w u)
        (fun u _ ↦ mul_nonneg (Real.exp_nonneg _) (by by_cases hu : u ∈ Ioo a c <;> simp [w, hu]))
        ((hd.finite_preimage_iterate_Ico n x.val).mem_toFinset.mpr ⟨hsub hyac, hyx⟩))
  exact (ENNReal.toReal_pos_iff.mp (by nlinarith [pow_pos (Real.exp_pos c_lo) n, pow_pos hlam n])).1

/-- Patterson–Sullivan construction of a non-atomic Borel probability eigenmeasure $\nu$ on
$[0, 1)$ for `intervalTransferOp T φ` with eigenvalue `transferVolRate T φ`,
full Borel conformality, and positive measure on every nonempty open subinterval. -/
theorem IsPiecewiseMonotoneWith.exists_conformal_eigenmeasure {T : ℝ → ℝ} {N : ℕ}
    {b : Fin (N + 1) → ℝ} (hd : IsPiecewiseMonotoneWith T b)
    (hex : IsTopologicallyExactOn T (Ico (0 : ℝ) 1)) {φ : ℝ → ℝ}
    (hφ_cont : ContinuousOn φ (Icc (0 : ℝ) 1))
    (hlt : potentialTopRate T φ < transferVolRate T φ) :
    ∃ ν : Measure (Set.Ico (0 : ℝ) 1), IsProbabilityMeasure ν ∧
      (∀ y : Set.Ico (0 : ℝ) 1, ν {y} = 0) ∧
      (∀ w : ℝ → ℝ, Measurable w → (∃ C, ∀ x ∈ Ico (0 : ℝ) 1, |w x| ≤ C) →
        ∫ x : Set.Ico (0 : ℝ) 1, intervalTransferOp T φ w x.val ∂ν =
          transferVolRate T φ * ∫ x : Set.Ico (0 : ℝ) 1, w x.val ∂ν) ∧
      (∀ a c : ℝ, 0 ≤ a → a < c → c ≤ 1 → 0 < ν (Subtype.val ⁻¹' Ioo a c)) := by
  classical
  let φ₀ : ℝ → ℝ := fun x ↦ φ (Set.projIcc (0 : ℝ) 1 zero_le_one x)
  have hφ₀_cont : Continuous φ₀ := hφ_cont.comp_continuous
    (continuous_subtypeVal.comp continuous_projIcc) fun x ↦ (projIcc
        (0 : ℝ) 1 zero_le_one x).property
  have hφ₀_eq : EqOn φ₀ φ (Ico (0 : ℝ) 1) := fun x hx ↦ by
    simp only [φ₀, projIcc_of_mem zero_le_one (Ico_subset_Icc_self hx)]
  obtain ⟨x_lo, _, hx_lo⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr zero_le_one)
    hφ₀_cont.continuousOn
  obtain ⟨x_hi, _, hx_hi⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr zero_le_one)
    hφ₀_cont.continuousOn
  let c_lo := φ₀ x_lo; let c_hi := φ₀ x_hi
  have hlo : ∀ x ∈ Ico (0 : ℝ) 1, c_lo ≤ φ₀ x := fun _ hx ↦ hx_lo (Ico_subset_Icc_self hx)
  have hhi : ∀ x ∈ Ico (0 : ℝ) 1, φ₀ x ≤ c_hi := fun _ hx ↦ hx_hi (Ico_subset_Icc_self hx)
  have hL_eq : ∀ w x, intervalTransferOp T φ₀ w x = intervalTransferOp T φ w x :=
    fun w x ↦ intervalTransferOp_congr_Ico hφ₀_eq (fun _ _ ↦ rfl) x
  have hLit_eq : ∀ n w, (intervalTransferOp T φ₀)^[n] w = (intervalTransferOp T φ)^[n] w :=
    fun n ↦ by
    induction n with
    | zero => intro _; rfl
    | succ _ ih =>
      intro w; ext x; rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, hL_eq]
  have htop_eq : potentialTopRate T φ₀ = potentialTopRate T φ := by
    simp only [potentialTopRate_def, potentialTopGrowth_def]
    congr 1; ext n; congr 1
    have hset : (fun x ↦ Real.exp (∑ k ∈ Finset.range n, φ₀ ((T^[k]) x))) '' Ico (0 : ℝ) 1 =
        (fun x ↦ Real.exp (∑ k ∈ Finset.range n, φ ((T^[k]) x))) '' Ico (0 : ℝ) 1 := by
      ext y; constructor
      · rintro ⟨x, hx, rfl⟩
        exact ⟨x, hx, by
          dsimp only; congr 1
          exact Finset.sum_congr rfl fun k _ ↦ (hφ₀_eq (hd.mapsTo_Ico.iterate k hx)).symm⟩
      · rintro ⟨x, hx, rfl⟩
        exact ⟨x, hx, by
          dsimp only; congr 1
          exact Finset.sum_congr rfl fun k _ ↦ hφ₀_eq (hd.mapsTo_Ico.iterate k hx)⟩
    rw [hset]
  have hvol_eq : transferVolRate T φ₀ = transferVolRate T φ := by
    simp only [transferVolRate_def, transferVolGrowth_def, hLit_eq]
  let lam := transferVolRate T φ₀
  have hlam : 0 < lam := hd.transferVolRate_pos_of_isTopologicallyExactOn hex hφ₀_cont.measurable
    hlo hhi
  have hlt₀ : potentialTopRate T φ₀ < lam := by rwa [← htop_eq, ← hvol_eq] at hlt
  obtain ⟨ν_Icc, hν_Icc_prob, hν_bound, hν_conf⟩ := patterson_cluster_measure hd hφ₀_cont hhi hlam
  have hν_Icc_na : ∀ y : Icc (0 : ℝ) 1, ν_Icc {y} = 0 :=
    patterson_measure_nonAtomic hd hhi hlam hlt₀ hν_bound
  let ν_real : Measure ℝ := Measure.map (Subtype.val : Icc (0 : ℝ) 1 → ℝ) ν_Icc
  have : IsProbabilityMeasure ν_real := ⟨by
    rw [Measure.map_apply measurable_subtypeVal MeasurableSet.univ, preimage_univ, measure_univ]⟩
  have hν_real_na : ∀ y : ℝ, ν_real {y} = 0 := fun y ↦ by
    rw [Measure.map_apply measurable_subtypeVal (measurableSet_singleton y)]
    by_cases hy : y ∈ Icc (0 : ℝ) 1
    · rw [show (Subtype.val ⁻¹' {y} : Set (Icc (0 : ℝ) 1)) = {⟨y, hy⟩} by ext ⟨z, _⟩; simp,
        hν_Icc_na]
    · rw [show (Subtype.val ⁻¹' {y} : Set (Icc (0 : ℝ) 1)) = ∅ by
        ext ⟨z, hz⟩; exact ⟨fun h ↦ hy (h ▸ hz), False.elim⟩, measure_empty]
  have hν_real_Ico : ν_real (Ico (0 : ℝ) 1)ᶜ = 0 := by
    have hIcc_c : ν_real (Icc (0 : ℝ) 1)ᶜ = 0 := by
      rw [Measure.map_apply measurable_subtypeVal measurableSet_Icc.compl,
        show (Subtype.val ⁻¹' (Icc (0 : ℝ) 1)ᶜ : Set (Icc (0 : ℝ) 1)) = ∅ by
          ext ⟨x, hx⟩; simp, measure_empty]
    exact measure_mono_null (fun x hx ↦ by
      by_cases h : x ∈ Icc (0 : ℝ) 1
      · exact Or.inr (le_antisymm h.2 (not_lt.mp fun hlt ↦ hx ⟨h.1, hlt⟩))
      · exact Or.inl h) (measure_union_null hIcc_c (hν_real_na 1))
  let ν : Measure (Set.Ico (0 : ℝ) 1) := Measure.comap Subtype.val ν_real
  have hmap_ν : Measure.map (Subtype.val : Set.Ico (0 : ℝ) 1 → ℝ) ν = ν_real := by
    rw [(MeasurableEmbedding.subtypeVal measurableSet_Ico).map_comap, Subtype.range_coe,
      Measure.restrict_eq_self_of_ae_mem (mem_ae_iff.mpr hν_real_Ico)]
  have hν_prob : IsProbabilityMeasure ν := ⟨by
    have := Measure.map_apply (μ := ν) measurable_subtypeVal MeasurableSet.univ
    rw [hmap_ν, measure_univ, preimage_univ] at this; exact this.symm⟩
  have hν_na : ∀ y : Set.Ico (0 : ℝ) 1, ν {y} = 0 := fun y ↦ by
    have := Measure.map_apply (μ := ν) measurable_subtypeVal (measurableSet_singleton y.val)
    rw [hmap_ν, hν_real_na, show Subtype.val ⁻¹' {y.val} = ({y} : Set (Ico (0 : ℝ) 1)) by
      ext z; simp [Subtype.ext_iff]] at this
    exact this.symm
  have hint_Icc : ∀ f : C(Icc (0 : ℝ) 1, ℝ), ∫ x, extIcc f x ∂ν_real = ∫ x, f x ∂ν_Icc := fun f ↦ by
    rw [integral_map measurable_subtypeVal.aemeasurable (continuous_extIcc f).aestronglyMeasurable]
    exact integral_congr_ae (Eventually.of_forall fun ⟨x, hx⟩ ↦ by
      simp only [extIcc, projIcc_of_mem zero_le_one hx])
  have hbranch_eq := fun i ↦
    patterson_branch_measure_eq hd hφ₀_cont hhi hlam hν_real_na hν_real_Ico hint_Icc hν_conf i
  have hconf_ν : ∀ w : ℝ → ℝ, Measurable w → (∃ C, ∀ x ∈ Ico (0 : ℝ) 1, |w x| ≤ C) →
      ∫ x : Set.Ico (0 : ℝ) 1, intervalTransferOp T φ w x.val ∂ν =
        transferVolRate T φ * ∫ x : Set.Ico (0 : ℝ) 1, w x.val ∂ν := fun w hw hwb ↦
    patterson_borel_conformality hd hφ₀_cont hhi hlam hL_eq hvol_eq hmap_ν hν_real_na hν_real_Ico
      hbranch_eq hw hwb
  exact ⟨ν, hν_prob, hν_na, hconf_ν, fun _ _ ha hac hc ↦
    patterson_pos_measure_Ioo hd hex hφ₀_cont hlo hhi hLit_eq hvol_eq hlam hconf_ν ha hac hc⟩

/-- Positive witness: `betaMap 2` with zero potential admits a non-atomic conformal probability
eigenmeasure with eigenvalue `transferVolRate (betaMap 2) 0` and positive open-interval mass. -/
theorem exists_conformal_eigenmeasure_betaMap_two_zero :
    ∃ ν : Measure (Set.Ico (0 : ℝ) 1), IsProbabilityMeasure ν ∧
      (∀ y : Set.Ico (0 : ℝ) 1, ν {y} = 0) ∧
      (∀ w : ℝ → ℝ, Measurable w → (∃ C, ∀ x ∈ Ico (0 : ℝ) 1, |w x| ≤ C) →
        ∫ x : Set.Ico (0 : ℝ) 1, intervalTransferOp (betaMap 2) 0 w x.val ∂ν =
          transferVolRate (betaMap 2) 0 * ∫ x : Set.Ico (0 : ℝ) 1, w x.val ∂ν) ∧
      (∀ a c : ℝ, 0 ≤ a → a < c → c ≤ 1 → 0 < ν (Subtype.val ⁻¹' Ioo a c)) :=
  (isPiecewiseMonotoneWith_betaMap (by norm_num : (0 : ℝ) < 2)).exists_conformal_eigenmeasure
    (isTopologicallyExactOn_betaMap (by norm_num : (1 : ℝ) < 2))
    continuousOn_const potentialTopRate_lt_transferVolRate_betaMap_two_zero

end PattersonSullivan

end Dynamics
