module

public import PaperLib.Analysis.SpecialFunctions.GammaChoosePos

/-!
# Continuous-Parameter Maddah-Ali--Niesen Coded Caching Rate

This module develops the continuous-parameter Maddah-Ali--Niesen coded caching rate
`PaperLib.InformationTheory.continuousMNRate`, together with its continuity, antitonicity in the
cache-sharing parameter `t`, monotonicity and concavity in the demand parameter `m`, peak-rate
closed forms and hyperbolic lower bound, and integer specialization theorems.

Using `Real.gammaChoosePos`, `PaperLib.InformationTheory.continuousMNRate K m t` extends the
symmetric Maddah-Ali--Niesen rate $R(t) = \bigl(\binom{K}{t+1} - \binom{K - m}{t+1}\bigr) /
\binom{K}{t}$ from integer parameters $K, m, t \in \mathbb{N}$ to real
$(K, m, t) \in \mathbb{R}^3$ by linear interpolation on $(0, 1]$ and $[K - 1, K)$ and the
Gamma-binomial quotient on $(1, K - 1)$.

## Main definitions

* `PaperLib.InformationTheory.continuousMNRate`: continuous-parameter extension of the
  Maddah-Ali--Niesen coded caching rate function.

## Main results

* `PaperLib.InformationTheory.continuousMNRate_def`,
  `PaperLib.InformationTheory.continuousMNRate_of_nonpos`,
  `PaperLib.InformationTheory.continuousMNRate_zero_right`,
  `PaperLib.InformationTheory.continuousMNRate_of_ge`,
  `PaperLib.InformationTheory.continuousMNRate_self_right`,
  `PaperLib.InformationTheory.continuousMNRate_zero_mid`,
  `PaperLib.InformationTheory.continuousMNRate_natCast`.
* `PaperLib.InformationTheory.continuousMNRate_peak_of_le_one`,
  `PaperLib.InformationTheory.continuousMNRate_peak_eq_div`,
  `PaperLib.InformationTheory.continuousMNRate_peak_of_ge_sub_one`,
  `PaperLib.InformationTheory.continuousMNRate_peak_of_one_lt`,
  `PaperLib.InformationTheory.continuousMNRate_peak_ge_div`,
  `PaperLib.InformationTheory.continuousMNRate_peak_antitoneOn`,
  `PaperLib.InformationTheory.continuousMNRate_peak_antitone`.
* `PaperLib.InformationTheory.continuousMNRate_continuousOn_right`,
  `PaperLib.InformationTheory.continuousMNRate_antitoneOn_right`,
  `PaperLib.InformationTheory.continuousMNRate_antitone_right_of_nat`,
  `PaperLib.InformationTheory.continuousMNRate_monotone_mid`,
  `PaperLib.InformationTheory.continuousMNRate_concave_mid`.
* Non-vacuity and sharpness witnesses:
  `PaperLib.InformationTheory.continuousMNRate_four_four_two`,
  `PaperLib.InformationTheory.continuousMNRate_four_two_one`,
  `PaperLib.InformationTheory.not_antitoneOn_continuousMNRate_peak_three_halves`.

## References

* A. El Gamal and Y.-H. Kim, *Network Information Theory*, Cambridge University Press, 2011
  (DOI: 10.1017/CBO9781139030687, ISBN: 978-1-107-00873-1).
* S. P. Boyd and L. Vandenberghe, *Convex Optimization*, Cambridge University Press, 2004
  (DOI: 10.1017/cbo9780511804441, ISBN: 978-0-521-83378-3).
* M. A. Maddah-Ali and U. Niesen, "Fundamental Limits of Caching," *IEEE Transactions on
  Information Theory*, 2014 (DOI: 10.1109/TIT.2014.2306938).
* Q. Yu, M. A. Maddah-Ali, and A. S. Avestimehr, "The Exact Rate-Memory Tradeoff for Caching With
  Uncoded Prefetching," *IEEE Transactions on Information Theory*, 2018
  (DOI: 10.1109/tit.2017.2785237).
* Ciyuan Zhang, Su Wang, Vaneet Aggarwal, Borja Peleato, *Coded Caching with Heterogeneous User
  Profiles*, arXiv:2201.10646 (2022) (source licensed under CC BY 4.0).
-/

public section

open Filter Set
open scoped Topology

namespace PaperLib.InformationTheory

/-! ### Continuous-parameter Maddah-Ali--Niesen coded caching rate -/

/-- Continuous-parameter Maddah-Ali--Niesen coded caching rate $R_{\mathrm{MN}}(K, m, t)$ for
real user count $K$, cache parameter $m$, and subpacketization-degree parameter $t$: equals $m$ for
$t \le 0$, $0$ for $t \ge K$, linear interpolation on $(0, 1]$ and $[K - 1, K)$, and the
Gamma-binomial quotient on $(1, K - 1)$. -/
@[expose] noncomputable def continuousMNRate (K m t : ℝ) : ℝ :=
  if t ≤ 0 then m
  else if K ≤ t then 0
  else if t ≤ 1 then
    m * (1 - t) + ((Real.gammaChoosePos K 2 - Real.gammaChoosePos (K - m) 2) / K) * t
  else if K - 1 ≤ t then
    (K - t) *
      ((Real.gammaChoosePos K K - Real.gammaChoosePos (K - m) K) / Real.gammaChoosePos K (K - 1))
  else
    (Real.gammaChoosePos K (t + 1) - Real.gammaChoosePos (K - m) (t + 1)) /
      Real.gammaChoosePos K t

/-- Definitional unfolding of `PaperLib.InformationTheory.continuousMNRate`. -/
theorem continuousMNRate_def (K m t : ℝ) :
    continuousMNRate K m t =
      if t ≤ 0 then m
      else if K ≤ t then 0
      else if t ≤ 1 then
        m * (1 - t) + ((Real.gammaChoosePos K 2 - Real.gammaChoosePos (K - m) 2) / K) * t
      else if K - 1 ≤ t then
        (K - t) *
          ((Real.gammaChoosePos K K - Real.gammaChoosePos (K - m) K) /
            Real.gammaChoosePos K (K - 1))
      else
        (Real.gammaChoosePos K (t + 1) - Real.gammaChoosePos (K - m) (t + 1)) /
          Real.gammaChoosePos K t :=
  rfl

/-- For `t ≤ 0`, `continuousMNRate K m t = m`. -/
theorem continuousMNRate_of_nonpos {K m t : ℝ} (ht : t ≤ 0) :
    continuousMNRate K m t = m := by
  rw [continuousMNRate_def]
  simp only [ht, ↓reduceIte]

/-- Evaluation at `t = 0`: `continuousMNRate K m 0 = m`. -/
@[simp, grind =]
theorem continuousMNRate_zero_right (K m : ℝ) : continuousMNRate K m 0 = m :=
  continuousMNRate_of_nonpos le_rfl

/-- For `0 < t` and `K ≤ t`, `continuousMNRate K m t = 0`. -/
theorem continuousMNRate_of_ge {K m t : ℝ} (ht0 : 0 < t) (htK : K ≤ t) :
    continuousMNRate K m t = 0 := by
  rw [continuousMNRate_def]
  simp only [not_le.mpr ht0, htK, ↓reduceIte]

/-- Evaluation at `t = K` for `0 < K`: `continuousMNRate K m K = 0`. -/
theorem continuousMNRate_self_right {K : ℝ} (hK : 0 < K) (m : ℝ) :
    continuousMNRate K m K = 0 :=
  continuousMNRate_of_ge hK le_rfl

/-- Zero cache size: `continuousMNRate K 0 t = 0` unconditionally for all `K, t : ℝ`. -/
@[simp, grind =]
theorem continuousMNRate_zero_mid (K t : ℝ) : continuousMNRate K 0 t = 0 := by
  rw [continuousMNRate_def]
  split_ifs <;> simp

private lemma continuousMNRate_of_pos_le_one {K m t : ℝ} (ht0 : 0 < t) (htK : t < K)
    (ht1 : t ≤ 1) :
    continuousMNRate K m t =
      m * (1 - t) + ((Real.gammaChoosePos K 2 - Real.gammaChoosePos (K - m) 2) / K) * t := by
  rw [continuousMNRate_def]
  simp only [not_le.mpr ht0, not_le.mpr htK, ht1, ↓reduceIte]

private lemma continuousMNRate_of_one_lt_ge_sub_one {K m t : ℝ} (htK : t < K) (ht1 : 1 < t)
    (htsub : K - 1 ≤ t) :
    continuousMNRate K m t =
      (K - t) *
        ((Real.gammaChoosePos K K - Real.gammaChoosePos (K - m) K) /
          Real.gammaChoosePos K (K - 1)) := by
  rw [continuousMNRate_def]
  simp only [not_le.mpr (by linarith : 0 < t), not_le.mpr htK, not_le.mpr ht1, htsub, ↓reduceIte]

private lemma continuousMNRate_of_one_lt_lt_sub_one {K m t : ℝ} (ht1 : 1 < t)
    (htsub : t < K - 1) :
    continuousMNRate K m t =
      (Real.gammaChoosePos K (t + 1) - Real.gammaChoosePos (K - m) (t + 1)) /
        Real.gammaChoosePos K t := by
  rw [continuousMNRate_def]
  simp only [not_le.mpr (by linarith : 0 < t), not_le.mpr (by linarith : t < K),
    not_le.mpr ht1, not_le.mpr htsub, ↓reduceIte]

private lemma gammaChoosePos_sub_one {K : ℝ} (hK : 1 ≤ K) :
    Real.gammaChoosePos K (K - 1) = K := by
  rw [Real.gammaChoosePos_eq_gammaChoose (by linarith) (by linarith),
    Real.gammaChoose_sub K 1, Real.gammaChoose_one_right_of_nonneg (by linarith)]

/-- Compatibility with the discrete Maddah-Ali--Niesen rate on `ℕ`: for `1 ≤ K`, `m ≤ K`, and
`t ≤ K`, `continuousMNRate K m t` equals
`((K.choose (t + 1) : ℝ) - ((K - m).choose (t + 1) : ℝ)) / (K.choose t : ℝ)`. -/
theorem continuousMNRate_natCast {K m t : ℕ} (hK : 1 ≤ K) (hm : m ≤ K) (ht : t ≤ K) :
    continuousMNRate (K : ℝ) (m : ℝ) (t : ℝ) =
      ((K.choose (t + 1) : ℝ) - ((K - m).choose (t + 1) : ℝ)) / (K.choose t : ℝ) := by
  have hKm : ((K - m : ℕ) : ℝ) = (K : ℝ) - (m : ℝ) := Nat.cast_sub hm
  rcases eq_or_ne t 0 with rfl | ht0
  · rw [Nat.cast_zero, continuousMNRate_zero_right, zero_add, Nat.choose_zero_right, Nat.cast_one,
      div_one, Nat.choose_one_right, Nat.choose_one_right, hKm]
    ring
  rcases eq_or_lt_of_le ht with rfl | htK
  · have hKpos : (0 : ℝ) < (t : ℝ) := by exact_mod_cast hK
    rw [continuousMNRate_self_right hKpos, Nat.choose_eq_zero_of_lt (Nat.lt_succ_self t),
      Nat.choose_eq_zero_of_lt (by omega : t - m < t + 1), Nat.cast_zero, sub_self, zero_div]
  have ht0_r : (0 : ℝ) < (t : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero ht0
  have htK_r : (t : ℝ) < (K : ℝ) := by exact_mod_cast htK
  rcases eq_or_ne t 1 with rfl | ht1
  · rw [Nat.cast_one] at htK_r
    rw [Nat.cast_one, continuousMNRate_of_pos_le_one zero_lt_one htK_r le_rfl, sub_self, mul_zero,
      zero_add, mul_one, ← hKm, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num,
      Real.gammaChoosePos_natCast, Real.gammaChoosePos_natCast, Nat.choose_one_right,
      show (1 : ℕ) + 1 = 2 by rfl]
  have ht1_r : (1 : ℝ) < (t : ℝ) := by exact_mod_cast (by omega : 1 < t)
  rcases eq_or_ne t (K - 1) with rfl | htKm1
  · have hle : (K : ℝ) - 1 ≤ ((K - 1 : ℕ) : ℝ) := by rw [Nat.cast_sub hK, Nat.cast_one]
    rw [continuousMNRate_of_one_lt_ge_sub_one htK_r ht1_r hle, Nat.cast_sub hK, Nat.cast_one,
      show (K : ℝ) - ((K : ℝ) - 1) = 1 by ring, one_mul, show K - 1 + 1 = K by omega, ← hKm,
      ← Nat.cast_one, ← Nat.cast_sub hK, Real.gammaChoosePos_natCast, Real.gammaChoosePos_natCast,
      Real.gammaChoosePos_natCast]
  have hlt : (t : ℝ) < (K : ℝ) - 1 := by
    have h1 : (t : ℝ) < ((K - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : t < K - 1)
    rwa [Nat.cast_sub hK, Nat.cast_one] at h1
  rw [continuousMNRate_of_one_lt_lt_sub_one ht1_r hlt, ← hKm,
    show (t : ℝ) + 1 = ((t + 1 : ℕ) : ℝ) by push_cast; ring, Real.gammaChoosePos_natCast,
    Real.gammaChoosePos_natCast, Real.gammaChoosePos_natCast]

/-- Peak coded caching rate on `[0, 1]`: for `1 ≤ K` and `0 ≤ t ≤ 1`,
`continuousMNRate K K t = K - (K + 1) / 2 * t`. -/
theorem continuousMNRate_peak_of_le_one {K t : ℝ} (hK : 1 ≤ K) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    continuousMNRate K K t = K - (K + 1) / 2 * t := by
  rcases ht0.eq_or_lt with rfl | ht_pos
  · rw [continuousMNRate_zero_right]; ring
  rcases eq_or_lt_of_le hK with rfl | hKgt
  · rcases ht1.eq_or_lt with rfl | ht_lt
    · rw [continuousMNRate_self_right zero_lt_one]; ring
    · rw [continuousMNRate_of_pos_le_one ht_pos ht_lt ht1, sub_self,
        show Real.gammaChoosePos 1 2 = 0 from Real.gammaChoosePos_of_le (by norm_num),
        show Real.gammaChoosePos 0 2 = 0 from Real.gammaChoosePos_of_le (by norm_num)]
      ring
  · have htK : t < K := ht1.trans_lt hKgt
    rw [continuousMNRate_of_pos_le_one ht_pos htK ht1, sub_self,
      show Real.gammaChoosePos 0 2 = 0 from Real.gammaChoosePos_of_le (by norm_num)]
    have hK2 : Real.gammaChoosePos K 2 = (K - 1) / 2 * K := by
      rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.gammaChoosePos_add_one_right zero_le_one hK,
        Real.gammaChoosePos_one_right (by linarith)]
    rw [hK2, sub_zero, mul_div_cancel_right₀ _ (by linarith)]
    ring

/-- Peak coded caching rate on `[1, K - 1]`: for `1 ≤ t` and `t ≤ K - 1`,
`continuousMNRate K K t = (K - t) / (t + 1)`. -/
theorem continuousMNRate_peak_eq_div {K t : ℝ} (ht1 : 1 ≤ t) (htK : t ≤ K - 1) :
    continuousMNRate K K t = (K - t) / (t + 1) := by
  have hK2 : 2 ≤ K := by linarith
  rcases ht1.eq_or_lt with rfl | ht1_lt
  · rw [continuousMNRate_peak_of_le_one (by linarith) zero_le_one le_rfl]
    ring
  rcases htK.eq_or_lt with rfl | htK_lt
  · rw [continuousMNRate_of_one_lt_ge_sub_one (by linarith) ht1_lt le_rfl, sub_self,
      Real.gammaChoosePos_self (by linarith),
      show Real.gammaChoosePos 0 K = 0 from Real.gammaChoosePos_of_le (by linarith), sub_zero,
      gammaChoosePos_sub_one (by linarith)]
    rw [show K - 1 + 1 = K by ring]
    ring
  · rw [continuousMNRate_of_one_lt_lt_sub_one ht1_lt htK_lt, sub_self,
      show Real.gammaChoosePos 0 (t + 1) = 0 from Real.gammaChoosePos_of_le (by linarith), sub_zero,
      Real.gammaChoosePos_add_one_right (by linarith) (by linarith),
      mul_div_cancel_right₀ _ (Real.gammaChoosePos_pos (by linarith) (by linarith)).ne']

/-- Peak coded caching rate on `[K - 1, K]` for `K = 1 ∨ 2 ≤ K`:
`continuousMNRate K K t = (K - t) / K`. -/
theorem continuousMNRate_peak_of_ge_sub_one {K t : ℝ} (hK : K = 1 ∨ 2 ≤ K)
    (ht1 : K - 1 ≤ t) (htK : t ≤ K) :
    continuousMNRate K K t = (K - t) / K := by
  have hK_pos : 0 < K := by rcases hK with rfl | h <;> linarith
  rcases htK.eq_or_lt with rfl | htK_lt
  · rw [continuousMNRate_self_right hK_pos, sub_self, zero_div]
  rcases hK with rfl | hK2
  · rw [continuousMNRate_peak_of_le_one le_rfl (by linarith) htK_lt.le]
    ring
  · have ht_ge1 : 1 ≤ t := by linarith
    rcases ht_ge1.eq_or_lt with rfl | ht_gt1
    · have hK_eq2 : K = 2 := by linarith
      subst hK_eq2
      rw [continuousMNRate_peak_of_le_one (by norm_num) zero_le_one le_rfl]
      norm_num
    · rw [continuousMNRate_of_one_lt_ge_sub_one htK_lt ht_gt1 ht1, sub_self,
        Real.gammaChoosePos_self hK_pos.le,
        show Real.gammaChoosePos 0 K = 0 from Real.gammaChoosePos_of_le (by linarith), sub_zero,
        gammaChoosePos_sub_one (by linarith)]
      ring

/-- Peak coded caching rate on `(1, K]` for all `1 ≤ K` when `1 < t` and `K - 1 ≤ t ≤ K`. -/
theorem continuousMNRate_peak_of_one_lt {K t : ℝ} (hK : 1 ≤ K) (ht1 : 1 < t)
    (htsub : K - 1 ≤ t) (htK : t ≤ K) :
    continuousMNRate K K t = (K - t) / K := by
  rcases htK.eq_or_lt with rfl | htK_lt
  · rw [continuousMNRate_self_right (by linarith), sub_self, zero_div]
  · rw [continuousMNRate_of_one_lt_ge_sub_one htK_lt ht1 htsub, sub_self,
      Real.gammaChoosePos_self (by linarith),
      show Real.gammaChoosePos 0 K = 0 from Real.gammaChoosePos_of_le (by linarith), sub_zero,
      gammaChoosePos_sub_one hK]
    ring

/-- Global hyperbolic lower bound on the peak coded caching rate: for all `1 ≤ K` and `0 ≤ t ≤ K`,
`(K - t) / (t + 1) ≤ continuousMNRate K K t`. -/
theorem continuousMNRate_peak_ge_div {K t : ℝ} (hK : 1 ≤ K) (ht0 : 0 ≤ t) (htK : t ≤ K) :
    (K - t) / (t + 1) ≤ continuousMNRate K K t := by
  rcases le_or_gt t 1 with ht1 | ht1
  · rw [continuousMNRate_peak_of_le_one hK ht0 ht1, ← sub_nonneg]
    have hdiff : K - (K + 1) / 2 * t - (K - t) / (t + 1) =
        t * (1 - t) * (K + 1) / (2 * (t + 1)) := by
      have ht_ne : t + 1 ≠ 0 := by linarith
      field_simp [ht_ne]
      ring
    rw [hdiff]
    have _h1 : 0 ≤ 1 - t := sub_nonneg.mpr ht1
    positivity
  · rcases le_or_gt t (K - 1) with htKm1 | htKm1
    · rw [continuousMNRate_peak_eq_div ht1.le htKm1]
    · rw [continuousMNRate_peak_of_one_lt hK ht1 htKm1.le htK]
      have hK_lt : K < t + 1 := by linarith
      have hKt_nn : 0 ≤ K - t := sub_nonneg.mpr htK
      exact div_le_div_of_nonneg_left hKt_nn (by linarith) hK_lt.le

private lemma antitoneOn_Icc_join {f : ℝ → ℝ} {a b c : ℝ} (hab : a ≤ b) (hbc : b ≤ c)
    (h1 : AntitoneOn f (Icc a b)) (h2 : AntitoneOn f (Icc b c)) :
    AntitoneOn f (Icc a c) := by
  intro x hx y hy hxy
  rcases le_or_gt y b with hyb | hyb
  · exact h1 ⟨hx.1, hyb.trans' hxy⟩ ⟨hx.1.trans hxy, hyb⟩ hxy
  · rcases le_or_gt b x with hbx | hbx
    · exact h2 ⟨hbx, hy.2.trans' hxy⟩ ⟨hbx.trans hxy, hy.2⟩ hxy
    · exact (h2 ⟨le_rfl, hbc⟩ ⟨hyb.le, hy.2⟩ hyb.le).trans
        (h1 ⟨hx.1, hbx.le⟩ ⟨hab, le_rfl⟩ hbx.le)

/-- Antitonicity of the peak coded caching rate on `[0, K]` when `K = 1 ∨ 2 ≤ K`. -/
theorem continuousMNRate_peak_antitoneOn {K : ℝ} (hK : K = 1 ∨ 2 ≤ K) :
    AntitoneOn (continuousMNRate K K) (Icc 0 K) := by
  rcases hK with rfl | hK2
  · intro x hx y hy hxy
    rw [continuousMNRate_peak_of_le_one le_rfl hx.1 hx.2,
      continuousMNRate_peak_of_le_one le_rfl hy.1 hy.2]
    nlinarith
  · have h01 : AntitoneOn (continuousMNRate K K) (Icc 0 1) := by
      intro x hx y hy hxy
      rw [continuousMNRate_peak_of_le_one (by linarith) hx.1 hx.2,
        continuousMNRate_peak_of_le_one (by linarith) hy.1 hy.2]
      nlinarith
    have h1Km1 : AntitoneOn (continuousMNRate K K) (Icc 1 (K - 1)) := by
      intro x hx y hy hxy
      rw [continuousMNRate_peak_eq_div hx.1 hx.2, continuousMNRate_peak_eq_div hy.1 hy.2,
        div_le_div_iff₀ (by linarith [hy.1]) (by linarith [hx.1])]
      nlinarith [hx.1, hy.1, hx.2, hy.2]
    have hKm1K : AntitoneOn (continuousMNRate K K) (Icc (K - 1) K) := by
      intro x hx y hy hxy
      rw [continuousMNRate_peak_of_ge_sub_one (Or.inr hK2) hx.1 hx.2,
        continuousMNRate_peak_of_ge_sub_one (Or.inr hK2) hy.1 hy.2]
      exact div_le_div_of_nonneg_right (by linarith) (by linarith)
    exact antitoneOn_Icc_join zero_le_one (by linarith) h01
      (antitoneOn_Icc_join (by linarith) (by linarith) h1Km1 hKm1K)

/-- Global antitonicity of the peak coded caching rate on `ℝ` when `K = 1 ∨ 2 ≤ K`. -/
theorem continuousMNRate_peak_antitone {K : ℝ} (hK : K = 1 ∨ 2 ≤ K) :
    Antitone (continuousMNRate K K) := by
  have hK_pos : 0 < K := by rcases hK with rfl | h <;> linarith
  have hOn := continuousMNRate_peak_antitoneOn hK
  have hval_le_K {t : ℝ} (ht0 : 0 ≤ t) (htK : t ≤ K) : continuousMNRate K K t ≤ K := by
    simpa only [continuousMNRate_zero_right] using hOn ⟨le_rfl, hK_pos.le⟩ ⟨ht0, htK⟩ ht0
  have hval_nn {t : ℝ} (ht0 : 0 ≤ t) (htK : t ≤ K) : 0 ≤ continuousMNRate K K t := by
    simpa only [continuousMNRate_self_right hK_pos] using hOn ⟨ht0, htK⟩ ⟨hK_pos.le, le_rfl⟩ htK
  intro x y hxy
  rcases le_or_gt x 0 with hx0 | hx0
  · rw [continuousMNRate_of_nonpos hx0]
    rcases le_or_gt y 0 with hy0 | hy0
    · rw [continuousMNRate_of_nonpos hy0]
    · rcases le_or_gt y K with hyK | hyK
      · exact hval_le_K hy0.le hyK
      · rw [continuousMNRate_of_ge hy0 hyK.le]
        exact hK_pos.le
  · rcases le_or_gt K y with hyK | hyK
    · rw [continuousMNRate_of_ge (hx0.trans_le hxy) hyK]
      rcases le_or_gt x K with hxK | hxK
      · exact hval_nn hx0.le hxK
      · rw [continuousMNRate_of_ge hx0 hxK.le]
    · exact hOn ⟨hx0.le, hxy.trans hyK.le⟩ ⟨(hx0.trans_le hxy).le, hyK.le⟩ hxy

/-! ### Continuity and antitonicity in `t` for real demand parameters -/

private lemma continuousMNRate_eq_branch5 {K m t : ℝ} (hK : 2 ≤ K) (ht1 : 1 ≤ t)
    (htK : t ≤ K - 1) :
    continuousMNRate K m t =
      (Real.gammaChoosePos K (t + 1) - Real.gammaChoosePos (K - m) (t + 1)) /
        Real.gammaChoosePos K t := by
  rcases ht1.eq_or_lt with rfl | ht1_lt
  · rw [continuousMNRate_of_pos_le_one zero_lt_one (by linarith) le_rfl,
      Real.gammaChoosePos_one_right (by linarith)]
    norm_num
  · rcases htK.eq_or_lt with rfl | htK_lt
    · rw [continuousMNRate_of_one_lt_ge_sub_one (by linarith) ht1_lt le_rfl,
        show K - (K - 1) = 1 by ring, one_mul, show K - 1 + 1 = K by ring]
    · exact continuousMNRate_of_one_lt_lt_sub_one ht1_lt htK_lt

private lemma continuousMNRate_one_eq {m t : ℝ} (hm0 : 0 ≤ m) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    continuousMNRate 1 m t = m * (1 - t) := by
  rcases ht0.eq_or_lt with rfl | ht_pos
  · rw [continuousMNRate_zero_right]; ring
  rcases ht1.eq_or_lt with rfl | ht_lt
  · rw [continuousMNRate_self_right zero_lt_one, sub_self, mul_zero]
  · rw [continuousMNRate_of_pos_le_one ht_pos ht_lt ht1,
      Real.gammaChoosePos_of_le (by norm_num : (1 : ℝ) ≤ 2 - 1),
      Real.gammaChoosePos_of_le (by linarith : 1 - m ≤ 2 - 1), sub_zero, zero_div, zero_mul,
      add_zero]

private lemma eqOn_continuousMNRate_Icc_zero_one {K m : ℝ} (hK : 2 ≤ K) :
    EqOn (continuousMNRate K m)
      (fun t ↦ m * (1 - t) + ((Real.gammaChoosePos K 2 - Real.gammaChoosePos (K - m) 2) / K) * t)
      (Icc 0 1) := by
  intro t ht
  dsimp only
  rcases ht.1.eq_or_lt with rfl | ht_pos
  · rw [continuousMNRate_zero_right]; ring
  · exact continuousMNRate_of_pos_le_one ht_pos (by linarith [ht.2]) ht.2

private lemma eqOn_continuousMNRate_Icc_sub_one {K m : ℝ} (hK : 2 ≤ K) :
    EqOn (continuousMNRate K m)
      (fun t ↦ (K - t) *
        ((Real.gammaChoosePos K K - Real.gammaChoosePos (K - m) K) /
          Real.gammaChoosePos K (K - 1)))
      (Icc (K - 1) K) := by
  intro t ht
  dsimp only
  rcases ht.2.eq_or_lt with rfl | ht_lt
  · rw [continuousMNRate_self_right (by linarith), sub_self, zero_mul]
  · rcases (show (1 : ℝ) ≤ t by linarith [ht.1]).eq_or_lt with rfl | ht_gt1
    · have hK2 : K = 2 := by linarith [ht.1]
      subst hK2
      rw [continuousMNRate_of_pos_le_one zero_lt_one (by norm_num) le_rfl,
        show (2 : ℝ) - 1 = 1 by norm_num, Real.gammaChoosePos_one_right (by norm_num)]
      ring
    · exact continuousMNRate_of_one_lt_ge_sub_one ht_lt ht_gt1 ht.1

/-- Continuity of `t ↦ continuousMNRate K m t` on `[0, K]` when `K = 1 ∨ 2 ≤ K` and `0 ≤ m`. -/
theorem continuousMNRate_continuousOn_right {K m : ℝ} (hK : K = 1 ∨ 2 ≤ K) (hm0 : 0 ≤ m) :
    ContinuousOn (continuousMNRate K m) (Icc 0 K) := by
  rcases hK with rfl | hK2
  · exact (continuous_const.mul (continuous_const.sub continuous_id)).continuousOn.congr
      fun t ht ↦ continuousMNRate_one_eq hm0 ht.1 ht.2
  · have hc01 : ContinuousOn (continuousMNRate K m) (Icc 0 1) :=
      (by fun_prop : Continuous fun t : ℝ ↦ m * (1 - t) +
        ((Real.gammaChoosePos K 2 - Real.gammaChoosePos (K - m) 2) / K) * t).continuousOn.congr
        (eqOn_continuousMNRate_Icc_zero_one hK2)
    have hc_mid : ContinuousOn (continuousMNRate K m) (Icc 1 (K - 1)) := by
      have hc_num1 : ContinuousOn (fun t : ℝ ↦ Real.gammaChoosePos K (t + 1)) (Icc 1 (K - 1)) :=
        Real.continuousOn_gammaChoosePos_prod.comp
          (by fun_prop : Continuous fun t : ℝ ↦ (K, t + 1)).continuousOn
          fun t ht ↦ ⟨trivial, mem_Ioi.mpr (by linarith [ht.1])⟩
      have hc_num2 :
          ContinuousOn (fun t : ℝ ↦ Real.gammaChoosePos (K - m) (t + 1)) (Icc 1 (K - 1)) :=
        Real.continuousOn_gammaChoosePos_prod.comp
          (by fun_prop : Continuous fun t : ℝ ↦ (K - m, t + 1)).continuousOn
          fun t ht ↦ ⟨trivial, mem_Ioi.mpr (by linarith [ht.1])⟩
      have hc_den : ContinuousOn (fun t : ℝ ↦ Real.gammaChoosePos K t) (Icc 1 (K - 1)) :=
        Real.continuousOn_gammaChoosePos_prod.comp
          (by fun_prop : Continuous fun t : ℝ ↦ (K, t)).continuousOn
          fun t ht ↦ ⟨trivial, mem_Ioi.mpr (by linarith [ht.1])⟩
      refine ((hc_num1.sub hc_num2).div hc_den fun t ht ↦
        (Real.gammaChoosePos_pos (by linarith [ht.1]) (by linarith [ht.2])).ne').congr ?_
      intro t ht
      exact continuousMNRate_eq_branch5 hK2 ht.1 ht.2
    have hc_hi : ContinuousOn (continuousMNRate K m) (Icc (K - 1) K) :=
      (by fun_prop : Continuous fun t : ℝ ↦ (K - t) *
        ((Real.gammaChoosePos K K - Real.gammaChoosePos (K - m) K) /
          Real.gammaChoosePos K (K - 1))).continuousOn.congr
        (eqOn_continuousMNRate_Icc_sub_one hK2)
    have hc0Km1 : ContinuousOn (continuousMNRate K m) (Icc 0 (K - 1)) := by
      rw [← Icc_union_Icc_eq_Icc zero_le_one (by linarith : (1 : ℝ) ≤ K - 1)]
      exact ContinuousOn.union_of_isClosed hc01 hc_mid isClosed_Icc isClosed_Icc
    rw [← Icc_union_Icc_eq_Icc (by linarith : (0 : ℝ) ≤ K - 1) (by linarith : K - 1 ≤ K)]
    exact ContinuousOn.union_of_isClosed hc0Km1 hc_hi isClosed_Icc isClosed_Icc

private lemma hasDerivAt_digamma_of_pos {x : ℝ} (hx : 0 < x) :
    HasDerivAt Real.digamma (Real.polygamma 1 x) x := by
  have hreg : ∀ k : ℕ, x + k ≠ 0 := fun k _ ↦ by linarith [Nat.cast_nonneg (α := ℝ) k]
  have hdiff : DifferentiableAt ℝ Real.digamma x := by
    simpa only [funext Real.polygamma_zero] using Real.differentiableAt_polygamma 0 hreg
  simpa only [Real.polygamma_one] using hdiff.hasDerivAt

private lemma two_mul_polygamma_one_add_mul_polygamma_two_nonneg {y : ℝ} (hy : 0 < y) :
    0 ≤ 2 * Real.polygamma 1 y + y * Real.polygamma 2 y := by
  have hs1 := (Real.hasSum_polygamma_of_pos (le_refl 1) hy).mul_left 2
  have hs2 := (Real.hasSum_polygamma_of_pos (by omega : 1 ≤ 2) hy).mul_left y
  refine (hs1.add hs2).nonneg fun k ↦ ?_
  have hyk : 0 < y + (k : ℝ) := by positivity
  have hterm : 2 * ((-1 : ℝ) ^ (1 + 1) * ((1 : ℕ).factorial : ℝ) / (y + (k : ℝ)) ^ (1 + 1)) +
      y * ((-1 : ℝ) ^ (2 + 1) * ((2 : ℕ).factorial : ℝ) / (y + (k : ℝ)) ^ (2 + 1)) =
      2 * (k : ℝ) / (y + (k : ℝ)) ^ 3 := by
    rw [Nat.factorial_one, Nat.factorial_two]
    field_simp [hyk.ne']
    ring
  rw [hterm]
  positivity

private lemma mul_digamma_sub_ge_mul_polygamma_one {y c : ℝ} (hy : 0 < y) (hyc : y ≤ c) :
    (c - y) * y * Real.polygamma 1 y ≤ c * (Real.digamma c - Real.digamma y) := by
  let fc : ℝ → ℝ := fun z ↦
    c * (Real.digamma c - Real.digamma z) - z * (c - z) * Real.polygamma 1 z
  have hdf {z : ℝ} (hz : 0 < z) :
      HasDerivAt fc (-(c - z) * (2 * Real.polygamma 1 z + z * Real.polygamma 2 z)) z := by
    have hd_dig : HasDerivAt Real.digamma (Real.polygamma 1 z) z :=
      hasDerivAt_digamma_of_pos hz
    have hreg : ∀ k : ℕ, z + k ≠ 0 := fun k _ ↦ by linarith [Nat.cast_nonneg (α := ℝ) k]
    have hd_pg : HasDerivAt (Real.polygamma 1) (Real.polygamma 2 z) z := by
      simpa only [Real.polygamma_succ 1 z] using (Real.differentiableAt_polygamma 1 hreg).hasDerivAt
    have hd1 : HasDerivAt (fun w ↦ c * (Real.digamma c - Real.digamma w))
        (c * (0 - Real.polygamma 1 z)) z :=
      ((hasDerivAt_const z (Real.digamma c)).sub hd_dig).const_mul c
    have hd_pol : HasDerivAt (fun w ↦ w * (c - w)) (1 * (c - z) + z * (0 - 1)) z :=
      (hasDerivAt_id' z).mul ((hasDerivAt_const z c).sub (hasDerivAt_id' z))
    convert hd1.sub (hd_pol.mul hd_pg) using 1
    ring
  have hanti : AntitoneOn fc (Icc y c) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc y c)
      (fun z hz ↦ (hdf (hy.trans_le hz.1)).continuousAt.continuousWithinAt)
      (fun z hz ↦
        (hdf (hy.trans_le (interior_subset hz).1)).differentiableAt.differentiableWithinAt)
      fun z hz ↦ ?_
    have hz_mem : z ∈ Icc y c := interior_subset hz
    have hz_pos : 0 < z := hy.trans_le hz_mem.1
    rw [(hdf hz_pos).deriv]
    exact mul_nonpos_of_nonpos_of_nonneg (by linarith [hz_mem.2])
      (two_mul_polygamma_one_add_mul_polygamma_two_nonneg hz_pos)
  have hle := hanti ⟨le_rfl, hyc⟩ ⟨hyc, le_rfl⟩ hyc
  dsimp only [fc] at hle
  linarith

private lemma antitoneOn_continuousMNRate_mid_of_lt {K m : ℝ} (hK : 2 ≤ K) (hm0 : 0 < m)
    (hmK : m ≤ K) :
    AntitoneOn (continuousMNRate K m) (Icc 1 (K - 1)) := by
  let a : ℝ := K - m
  have _ha0 : 0 ≤ a := by dsimp [a]; linarith
  have haK : a < K := by dsimp [a]; linarith
  let b₀ : ℝ := min a (K - 1)
  have h_hi : AntitoneOn (continuousMNRate K m) (Icc (max 1 a) (K - 1)) := by
    have hform : EqOn (continuousMNRate K m) (fun t ↦ (K - t) / (t + 1))
        (Icc (max 1 a) (K - 1)) := by
      intro t ht
      have ht1 : 1 ≤ t := (le_max_left 1 a).trans ht.1
      have hta : a ≤ t := (le_max_right 1 a).trans ht.1
      rw [continuousMNRate_eq_branch5 hK ht1 ht.2,
        show K - m = a from rfl, Real.gammaChoosePos_of_le (by linarith : a ≤ (t + 1) - 1),
        sub_zero, Real.gammaChoosePos_add_one_right (by linarith) (by linarith [ht.2]),
        mul_div_cancel_right₀ _ (Real.gammaChoosePos_pos (by linarith) (by linarith [ht.2])).ne']
    intro x hx y hy hxy
    rw [hform hx, hform hy, div_le_div_iff₀ (by linarith [hy.1, le_max_left (1 : ℝ) a])
      (by linarith [hx.1, le_max_left (1 : ℝ) a])]
    nlinarith [hx.1, hy.1, hx.2, hy.2, le_max_left (1 : ℝ) a]
  rcases le_or_gt b₀ 1 with hb₀ | hb₀
  · rcases le_or_gt a 1 with ha1 | ha1
    · rwa [max_eq_left ha1] at h_hi
    · have hK2 : K ≤ 2 := by
        have h := (min_le_iff.mp hb₀).resolve_left ha1.not_ge
        linarith
      intro x hx y hy _
      have hxy : x = y := by linarith [hx.1, hx.2, hy.1, hy.2]
      rw [hxy]
  · have ha1 : 1 < a := lt_of_lt_of_le hb₀ (min_le_left _ _)
    have hKm1 : 1 < K - 1 := lt_of_lt_of_le hb₀ (min_le_right _ _)
    have h_lo : AntitoneOn (continuousMNRate K m) (Icc 1 b₀) := by
      have hcont : ContinuousOn (continuousMNRate K m) (Icc 1 b₀) :=
        (continuousMNRate_continuousOn_right (Or.inr hK) hm0.le).mono fun t ht ↦
          ⟨by linarith [ht.1], ht.2.trans ((min_le_right _ _).trans (by linarith))⟩
      let L : ℝ → ℝ := fun x ↦
        Real.log (Real.Gamma (a + 1)) - Real.log (Real.Gamma (K + 1)) +
          Real.log (Real.Gamma (K - x)) - Real.log (Real.Gamma (a - x))
      let F : ℝ → ℝ := fun x ↦ (K - x) / (x + 1) * (1 - Real.exp (L x))
      have heq_Ioo : EqOn (continuousMNRate K m) F (Ioo 1 b₀) := by
        intro x hx
        have hxa : x < a := hx.2.trans_le (min_le_left _ _)
        have hxKm1 : x < K - 1 := hx.2.trans_le (min_le_right _ _)
        rw [continuousMNRate_of_one_lt_lt_sub_one hx.1 hxKm1, show K - m = a from rfl]
        have hKt_pos : 0 < Real.gammaChoosePos K x :=
          Real.gammaChoosePos_pos (by linarith [hx.1]) (by linarith)
        rw [sub_div, Real.gammaChoosePos_add_one_right (by linarith [hx.1]) (by linarith),
          mul_div_cancel_right₀ _ hKt_pos.ne']
        rw [Real.gammaChoosePos_eq_gammaChoose (by linarith [hx.1]) (by linarith),
          Real.gammaChoosePos_eq_gammaChoose (by linarith [hx.1]) (by linarith),
          Real.gammaChoose_def, Real.gammaChoose_def,
          show x + 1 + 1 = (x + 1) + 1 by ring,
          Real.Gamma_add_one (s := x + 1) (by linarith [hx.1]),
          show a - (x + 1) + 1 = a - x by ring,
          show K - x + 1 = (K - x) + 1 by ring,
          Real.Gamma_add_one (s := K - x) (by linarith)]
        have hGa : 0 < Real.Gamma (a + 1) := Real.Gamma_pos_of_pos (by linarith)
        have hGK : 0 < Real.Gamma (K + 1) := Real.Gamma_pos_of_pos (by linarith)
        have hGKx : 0 < Real.Gamma (K - x) := Real.Gamma_pos_of_pos (by linarith)
        have hGax : 0 < Real.Gamma (a - x) := Real.Gamma_pos_of_pos (by linarith)
        have hGx : 0 < Real.Gamma (x + 1) := Real.Gamma_pos_of_pos (by linarith [hx.1])
        have hexpL : Real.exp (L x) =
            Real.Gamma (a + 1) * Real.Gamma (K - x) /
              (Real.Gamma (K + 1) * Real.Gamma (a - x)) := by
          dsimp [L]
          rw [Real.exp_sub, Real.exp_add, Real.exp_sub, Real.exp_log hGa, Real.exp_log hGK,
            Real.exp_log hGKx, Real.exp_log hGax]
          field_simp [hGK.ne', hGax.ne']
        dsimp [F]
        rw [hexpL]
        have hx1_ne : x + 1 ≠ 0 := by linarith [hx.1]
        field_simp [hx1_ne, hGK.ne', hGax.ne', hGx.ne', hGKx.ne']
      have hdF {t : ℝ} (ht : t ∈ Ioo 1 b₀) :
          HasDerivAt (continuousMNRate K m)
            (-(K + 1) / (t + 1) ^ 2 * (1 - Real.exp (L t)) +
              (K - t) / (t + 1) *
                (Real.exp (L t) * (Real.digamma (K - t) - Real.digamma (a - t)))) t := by
        have hta : t < a := ht.2.trans_le (min_le_left _ _)
        have hd_rat : HasDerivAt (fun x ↦ (K - x) / (x + 1)) (-(K + 1) / (t + 1) ^ 2) t := by
          convert ((hasDerivAt_const t K).sub (hasDerivAt_id' t)).div
            ((hasDerivAt_id' t).add_const 1) (by linarith [ht.1]) using 1
          dsimp
          ring
        have hregK : ∀ n : ℕ, K - t ≠ -(n : ℝ) := fun n _ ↦ by linarith [Nat.cast_nonneg (α := ℝ) n]
        have hrega : ∀ n : ℕ, a - t ≠ -(n : ℝ) := fun n _ ↦ by linarith [Nat.cast_nonneg (α := ℝ) n]
        have hd_GK : HasDerivAt (fun x ↦ Real.log (Real.Gamma (K - x)))
            (-Real.digamma (K - t)) t := by
          simpa only [Function.comp_def, zero_sub, mul_neg, mul_one] using
            (Real.hasDerivAt_log_Gamma hregK).comp t
              ((hasDerivAt_const t K).sub (hasDerivAt_id' t))
        have hd_Ga : HasDerivAt (fun x ↦ Real.log (Real.Gamma (a - x)))
            (-Real.digamma (a - t)) t := by
          simpa only [Function.comp_def, zero_sub, mul_neg, mul_one] using
            (Real.hasDerivAt_log_Gamma hrega).comp t
              ((hasDerivAt_const t a).sub (hasDerivAt_id' t))
        have hd_L : HasDerivAt L (-Real.digamma (K - t) + Real.digamma (a - t)) t := by
          convert ((hasDerivAt_const t
            (Real.log (Real.Gamma (a + 1)) - Real.log (Real.Gamma (K + 1)))).add hd_GK).sub
            hd_Ga using 1
          ring
        have hd_one_sub : HasDerivAt (fun x ↦ 1 - Real.exp (L x))
            (Real.exp (L t) * (Real.digamma (K - t) - Real.digamma (a - t))) t := by
          convert (hasDerivAt_const t 1).sub hd_L.exp using 1
          ring
        have hev : F =ᶠ[𝓝 t] continuousMNRate K m := by
          filter_upwards [isOpen_Ioo.mem_nhds ht] with x hx
          exact (heq_Ioo hx).symm
        exact (hd_rat.mul hd_one_sub).congr_of_eventuallyEq hev.symm
      refine antitoneOn_of_deriv_nonpos (convex_Icc 1 b₀) hcont
        (fun t ht ↦ by
          rw [interior_Icc] at ht
          exact (hdF ht).differentiableAt.differentiableWithinAt)
        fun t ht ↦ ?_
      rw [interior_Icc] at ht
      rw [(hdF ht).deriv]
      have hta : t < a := ht.2.trans_le (min_le_left _ _)
      let invG : ℝ → ℝ := fun u ↦ Real.exp (Real.log (Real.Gamma (K + 1)) -
        Real.log (Real.Gamma (K - t)) + Real.log (Real.Gamma (u - t)) -
        Real.log (Real.Gamma (u + 1)))
      let J : ℝ → ℝ := fun u ↦
        (K + 1) * (invG u - 1) - (K - t) * (t + 1) * (Real.digamma (K - t) - Real.digamma (u - t))
      have hdJ {u : ℝ} (hu : t < u) (_huK : u ≤ K) :
          HasDerivAt J (-(K + 1) * invG u * (Real.digamma (u + 1) - Real.digamma (u - t)) +
            (K - t) * (t + 1) * Real.polygamma 1 (u - t)) u := by
        have hreg1 : ∀ n : ℕ, u - t ≠ -(n : ℝ) := fun n _ ↦ by linarith [Nat.cast_nonneg (α := ℝ) n]
        have hreg2 : ∀ n : ℕ, u + 1 ≠ -(n : ℝ) := fun n _ ↦ by
          linarith [ht.1, hu, Nat.cast_nonneg (α := ℝ) n]
        have hd_ut : HasDerivAt (fun w ↦ Real.log (Real.Gamma (w - t)))
            (Real.digamma (u - t)) u := by
          simpa only [Function.comp_def, mul_one] using
            (Real.hasDerivAt_log_Gamma hreg1).comp u ((hasDerivAt_id' u).sub_const t)
        have hd_u1 : HasDerivAt (fun w ↦ Real.log (Real.Gamma (w + 1)))
            (Real.digamma (u + 1)) u := by
          simpa only [Function.comp_def, mul_one] using
            (Real.hasDerivAt_log_Gamma hreg2).comp u ((hasDerivAt_id' u).add_const 1)
        have hd_invG : HasDerivAt invG
            (invG u * (Real.digamma (u - t) - Real.digamma (u + 1))) u := by
          have hd_in : HasDerivAt (fun w ↦ Real.log (Real.Gamma (K + 1)) -
              Real.log (Real.Gamma (K - t)) + Real.log (Real.Gamma (w - t)) -
              Real.log (Real.Gamma (w + 1)))
              (Real.digamma (u - t) - Real.digamma (u + 1)) u := by
            convert ((hasDerivAt_const u
              (Real.log (Real.Gamma (K + 1)) - Real.log (Real.Gamma (K - t)))).add hd_ut).sub
              hd_u1 using 1
            ring
          simpa only [invG] using hd_in.exp
        have hd_dig : HasDerivAt (fun w ↦ Real.digamma (w - t)) (Real.polygamma 1 (u - t)) u := by
          simpa only [Function.comp_def, mul_one] using
            (hasDerivAt_digamma_of_pos (by linarith)).comp u ((hasDerivAt_id' u).sub_const t)
        convert ((hd_invG.sub (hasDerivAt_const u 1)).const_mul (K + 1)).sub
          (((hasDerivAt_const u (Real.digamma (K - t))).sub hd_dig).const_mul
            ((K - t) * (t + 1))) using 1
        ring
      have hJ_anti : AntitoneOn J (Icc a K) := by
        refine antitoneOn_of_deriv_nonpos (convex_Icc a K)
          (fun u hu ↦ (hdJ (hta.trans_le hu.1) hu.2).continuousAt.continuousWithinAt)
          (fun u hu ↦ (hdJ (hta.trans_le (interior_subset hu).1)
            (interior_subset hu).2).differentiableAt.differentiableWithinAt)
          fun u hu ↦ ?_
        have hu_mem : u ∈ Icc a K := interior_subset hu
        have hu_gt : t < u := hta.trans_le hu_mem.1
        rw [(hdJ hu_gt hu_mem.2).deriv]
        have hinvG_ge : (K - t) / (u - t) ≤ invG u := by
          have hmono := Real.monotone_gammaChoosePos (b := t) (by linarith [ht.1]) hu_mem.2
          have hu_pos : 0 < Real.gammaChoosePos u t :=
            Real.gammaChoosePos_pos (by linarith [ht.1]) (by linarith)
          have h1 : 1 ≤ Real.gammaChoosePos K t / Real.gammaChoosePos u t :=
            (one_le_div hu_pos).mpr hmono
          have hGK : 0 < Real.Gamma (K + 1) := Real.Gamma_pos_of_pos (by linarith)
          have hGKt : 0 < Real.Gamma (K - t) := Real.Gamma_pos_of_pos (by linarith [hu_mem.2])
          have hGut : 0 < Real.Gamma (u - t) := Real.Gamma_pos_of_pos (by linarith)
          have hGu : 0 < Real.Gamma (u + 1) := Real.Gamma_pos_of_pos (by linarith [ht.1])
          have hGt : 0 < Real.Gamma (t + 1) := Real.Gamma_pos_of_pos (by linarith [ht.1])
          have hinvG_eq : invG u =
              (K - t) / (u - t) * (Real.gammaChoosePos K t / Real.gammaChoosePos u t) := by
            dsimp [invG]
            rw [Real.exp_sub, Real.exp_add, Real.exp_sub, Real.exp_log hGK, Real.exp_log hGKt,
              Real.exp_log hGut, Real.exp_log hGu,
              Real.gammaChoosePos_eq_gammaChoose (by linarith [ht.1]) (by linarith [hu_mem.2]),
              Real.gammaChoosePos_eq_gammaChoose (by linarith [ht.1]) (by linarith),
              Real.gammaChoose_def, Real.gammaChoose_def,
              show K - t + 1 = (K - t) + 1 by ring,
              Real.Gamma_add_one (s := K - t) (by linarith [hu_mem.2]),
              show u - t + 1 = (u - t) + 1 by ring,
              Real.Gamma_add_one (s := u - t) (by linarith)]
            have hut_ne : u - t ≠ 0 := by linarith
            have hKt_ne : K - t ≠ 0 := by linarith [hu_mem.2]
            field_simp [hGKt.ne', hGu.ne', hGt.ne', hGut.ne', hut_ne, hKt_ne]
          rw [hinvG_eq]
          exact le_mul_of_one_le_right (div_nonneg (by linarith [hu_mem.2]) (by linarith)) h1
        have hdig_pos : 0 ≤ Real.digamma (u + 1) - Real.digamma (u - t) :=
          sub_nonneg.mpr (Real.strictMonoOn_digamma_Ioi.monotoneOn
            (mem_Ioi.mpr (by linarith)) (mem_Ioi.mpr (by linarith [ht.1, hu_gt]))
            (by linarith [ht.1]))
        have hstep1 : (K - t) / (u - t) * (u + 1) *
            (Real.digamma (u + 1) - Real.digamma (u - t)) ≤
            (K + 1) * invG u * (Real.digamma (u + 1) - Real.digamma (u - t)) := by
          refine mul_le_mul_of_nonneg_right ?_ hdig_pos
          calc
            (K - t) / (u - t) * (u + 1)
              ≤ invG u * (u + 1) := mul_le_mul_of_nonneg_right hinvG_ge (by linarith [ht.1])
            _ ≤ invG u * (K + 1) := mul_le_mul_of_nonneg_left (by linarith [hu_mem.2])
                (Real.exp_pos _).le
            _ = (K + 1) * invG u := mul_comm _ _
        have hstep2 := mul_digamma_sub_ge_mul_polygamma_one (y := u - t) (c := u + 1)
          (by linarith) (by linarith [ht.1])
        rw [show u + 1 - (u - t) = t + 1 by ring] at hstep2
        have hstep3 : (K - t) * (t + 1) * Real.polygamma 1 (u - t) ≤
            (K - t) / (u - t) * (u + 1) * (Real.digamma (u + 1) - Real.digamma (u - t)) := by
          have hut_pos : 0 < u - t := by linarith
          have h := mul_le_mul_of_nonneg_left hstep2
            (div_nonneg (by linarith [hu_mem.2] : 0 ≤ K - t) hut_pos.le)
          have hsimp : (K - t) / (u - t) * ((t + 1) * (u - t) * Real.polygamma 1 (u - t)) =
              (K - t) * (t + 1) * Real.polygamma 1 (u - t) := by
            field_simp [hut_pos.ne']
          rwa [hsimp, ← mul_assoc] at h
        linarith
      have hJK : J K = 0 := by
        dsimp [J, invG]
        have hzero : Real.log (Real.Gamma (K + 1)) - Real.log (Real.Gamma (K - t)) +
            Real.log (Real.Gamma (K - t)) - Real.log (Real.Gamma (K + 1)) = 0 := by ring
        rw [hzero, Real.exp_zero, sub_self, mul_zero, sub_self, mul_zero, sub_zero]
      have hJa_ge : 0 ≤ J a := by
        rw [← hJK]
        exact hJ_anti ⟨le_rfl, haK.le⟩ ⟨haK.le, le_rfl⟩ haK.le
      have hprod : invG a * Real.exp (L t) = 1 := by
        dsimp [invG, L]
        rw [← Real.exp_add]
        convert Real.exp_zero
        ring
      have hnum_ge : 0 ≤ Real.exp (L t) * J a :=
        mul_nonneg (Real.exp_pos _).le hJa_ge
      have hrewrite : -(K + 1) / (t + 1) ^ 2 * (1 - Real.exp (L t)) +
          (K - t) / (t + 1) * (Real.exp (L t) * (Real.digamma (K - t) - Real.digamma (a - t))) =
          -(Real.exp (L t) * J a) / (t + 1) ^ 2 := by
        have ht1_ne : t + 1 ≠ 0 := by linarith [ht.1]
        have hexpJ : Real.exp (L t) * J a =
            (K + 1) * (1 - Real.exp (L t)) -
              (K - t) * (t + 1) *
                (Real.exp (L t) * (Real.digamma (K - t) - Real.digamma (a - t))) := by
          dsimp [J]
          calc
            Real.exp (L t) * ((K + 1) * (invG a - 1) -
                (K - t) * (t + 1) * (Real.digamma (K - t) - Real.digamma (a - t)))
              = (K + 1) * (invG a * Real.exp (L t) - Real.exp (L t)) -
                  (K - t) * (t + 1) *
                    (Real.exp (L t) * (Real.digamma (K - t) - Real.digamma (a - t))) := by ring
            _ = (K + 1) * (1 - Real.exp (L t)) -
                  (K - t) * (t + 1) *
                    (Real.exp (L t) * (Real.digamma (K - t) - Real.digamma (a - t))) := by
                  rw [hprod]
        rw [hexpJ]
        field_simp [ht1_ne]
        ring
      rw [hrewrite]
      exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hnum_ge) (sq_nonneg _)
    rcases le_or_gt a (K - 1) with haKm1 | haKm1
    · have hb₀_eq : b₀ = a := min_eq_left haKm1
      have hmax_eq : max 1 a = a := max_eq_right ha1.le
      rw [hb₀_eq] at h_lo
      rw [hmax_eq] at h_hi
      exact antitoneOn_Icc_join ha1.le haKm1 h_lo h_hi
    · dsimp [b₀] at h_lo
      rwa [min_eq_right haKm1.le] at h_lo

/-- Antitonicity of `t ↦ continuousMNRate K m t` on `[0, K]` for real parameters `K`
(`K = 1 ∨ 2 ≤ K`) and `m ∈ [0, K]`. -/
theorem continuousMNRate_antitoneOn_right {K m : ℝ} (hK : K = 1 ∨ 2 ≤ K) (hm0 : 0 ≤ m)
    (hmK : m ≤ K) :
    AntitoneOn (continuousMNRate K m) (Icc 0 K) := by
  rcases hm0.eq_or_lt with rfl | hm_pos
  · intro x _ y _ _
    simp only [continuousMNRate_zero_mid, le_refl]
  rcases hK with rfl | hK2
  · intro x hx y hy hxy
    rw [continuousMNRate_one_eq hm_pos.le hx.1 hx.2,
      continuousMNRate_one_eq hm_pos.le hy.1 hy.2]
    nlinarith
  · let a : ℝ := K - m
    have h01 : AntitoneOn (continuousMNRate K m) (Icc 0 1) := by
      let c₁ : ℝ := m - (Real.gammaChoosePos K 2 - Real.gammaChoosePos a 2) / K
      have hK2_val : Real.gammaChoosePos K 2 = (K - 1) / 2 * K := by
        rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.gammaChoosePos_add_one_right zero_le_one
          (by linarith), Real.gammaChoosePos_one_right (by linarith)]
      have hc₁_nn : 0 ≤ c₁ := by
        dsimp [c₁]
        rw [sub_nonneg, div_le_iff₀ (by linarith), hK2_val]
        rcases le_or_gt a 1 with ha1 | ha1
        · rw [Real.gammaChoosePos_of_le (by linarith : a ≤ 2 - 1), sub_zero]
          have _hma : m = K - a := by dsimp [a]; ring
          nlinarith
        · have ha2_val : Real.gammaChoosePos a 2 = (a - 1) / 2 * a := by
            rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.gammaChoosePos_add_one_right zero_le_one
              ha1.le, Real.gammaChoosePos_one_right (by linarith)]
          rw [ha2_val]
          have _hma : m = K - a := by dsimp [a]; ring
          nlinarith
      intro x hx y hy hxy
      rw [eqOn_continuousMNRate_Icc_zero_one hK2 hx, eqOn_continuousMNRate_Icc_zero_one hK2 hy]
      dsimp only
      have hrew (t : ℝ) : m * (1 - t) +
          ((Real.gammaChoosePos K 2 - Real.gammaChoosePos (K - m) 2) / K) * t = m - c₁ * t := by
        dsimp [c₁, a]; ring
      rw [hrew x, hrew y]
      nlinarith
    have hKm1K : AntitoneOn (continuousMNRate K m) (Icc (K - 1) K) := by
      let c₂ : ℝ :=
        (Real.gammaChoosePos K K - Real.gammaChoosePos (K - m) K) /
          Real.gammaChoosePos K (K - 1)
      have hc₂_nn : 0 ≤ c₂ :=
        div_nonneg (sub_nonneg.mpr (Real.monotone_gammaChoosePos (by linarith) (by linarith)))
          (Real.gammaChoosePos_pos (by linarith) (by linarith)).le
      intro x hx y hy hxy
      rw [eqOn_continuousMNRate_Icc_sub_one hK2 hx, eqOn_continuousMNRate_Icc_sub_one hK2 hy]
      exact mul_le_mul_of_nonneg_right (by linarith) hc₂_nn
    exact antitoneOn_Icc_join zero_le_one (by linarith) h01
      (antitoneOn_Icc_join (by linarith) (by linarith)
        (antitoneOn_continuousMNRate_mid_of_lt hK2 hm_pos hmK) hKm1K)

/-- Antitonicity of `t ↦ continuousMNRate K m t` on `[0, K]` for integer parameters `K, m : ℕ`
with `1 ≤ K` and `m ≤ K`. -/
theorem continuousMNRate_antitone_right_of_nat {K m : ℕ} (hK : 1 ≤ K) (hm : m ≤ K) :
    AntitoneOn (continuousMNRate (K : ℝ) (m : ℝ)) (Icc 0 (K : ℝ)) := by
  have hK' : (K : ℝ) = 1 ∨ 2 ≤ (K : ℝ) := by
    rcases eq_or_lt_of_le hK with rfl | hgt
    · exact Or.inl Nat.cast_one
    · exact Or.inr (by exact_mod_cast hgt)
  exact continuousMNRate_antitoneOn_right hK' (Nat.cast_nonneg m) (by exact_mod_cast hm)

/-! ### Monotonicity and concavity in the cache parameter `m` -/

private lemma affine_sub_gammaChoosePos_monotone_concave {c₀ c₁ c₂ K b : ℝ}
    (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂) (hb : 1 ≤ b) :
    Monotone (fun m : ℝ ↦ c₀ + c₁ * m - c₂ * Real.gammaChoosePos (K - m) b) ∧
      ConcaveOn ℝ univ (fun m : ℝ ↦ c₀ + c₁ * m - c₂ * Real.gammaChoosePos (K - m) b) := by
  have hcomp_anti : Antitone (fun m : ℝ ↦ Real.gammaChoosePos (K - m) b) :=
    fun x y hxy ↦ Real.monotone_gammaChoosePos (by linarith) (by linarith : K - y ≤ K - x)
  have hmono : Monotone (fun m : ℝ ↦ c₀ + c₁ * m - c₂ * Real.gammaChoosePos (K - m) b) := by
    intro x y hxy
    have h1 : c₁ * x ≤ c₁ * y := mul_le_mul_of_nonneg_left hxy hc₁
    have h2 : c₂ * Real.gammaChoosePos (K - y) b ≤ c₂ * Real.gammaChoosePos (K - x) b :=
      mul_le_mul_of_nonneg_left (hcomp_anti hxy) hc₂
    linarith
  have hconv_comp : ConvexOn ℝ univ (fun m : ℝ ↦ Real.gammaChoosePos (K - m) b) := by
    refine ⟨convex_univ, fun x _ y _ a b' ha hb' hab' ↦ ?_⟩
    simpa only [smul_eq_mul, show K - (a * x + b' * y) = a * (K - x) + b' * (K - y) by
      linear_combination -K * hab'] using
      (Real.convexOn_gammaChoosePos hb).2 (mem_univ (K - x)) (mem_univ (K - y)) ha hb' hab'
  have hconc_lin : ConcaveOn ℝ univ (fun m : ℝ ↦ c₀ + c₁ * m) := by
    refine ⟨convex_univ, fun x _ y _ a b' _ _ hab' ↦ ?_⟩
    simp only [smul_eq_mul]
    have h1 : a * (c₀ + c₁ * x) + b' * (c₀ + c₁ * y) = c₀ * (a + b') + c₁ * (a * x + b' * y) := by
      ring
    rw [h1, hab', mul_one]
  exact ⟨hmono, hconc_lin.sub (hconv_comp.smul hc₂)⟩

private lemma continuousMNRate_mid_aux {K t : ℝ} (hK : 1 ≤ K) (ht0 : 0 ≤ t) (htK : t ≤ K) :
    Monotone (fun m ↦ continuousMNRate K m t) ∧
      ConcaveOn ℝ univ (fun m ↦ continuousMNRate K m t) := by
  rcases ht0.eq_or_lt with rfl | ht_pos
  · simp_rw [continuousMNRate_zero_right]
    refine ⟨monotone_id, ⟨convex_univ, fun x _ y _ a b _ _ _ ↦ by simp⟩⟩
  rcases htK.eq_or_lt with rfl | ht_lt
  · simp_rw [continuousMNRate_self_right (by linarith)]
    exact ⟨monotone_const, concaveOn_const 0 convex_univ⟩
  rcases le_or_gt t 1 with ht1 | ht1
  · have hform : (fun m ↦ continuousMNRate K m t) = fun m ↦
        (t / K) * Real.gammaChoosePos K 2 + (1 - t) * m -
          (t / K) * Real.gammaChoosePos (K - m) 2 := by
      ext m
      rw [continuousMNRate_of_pos_le_one ht_pos ht_lt ht1]
      ring
    rw [hform]
    exact affine_sub_gammaChoosePos_monotone_concave (sub_nonneg.mpr ht1) (by positivity)
      (by norm_num)
  · rcases le_or_gt (K - 1) t with htKm1 | htKm1
    · have hKm1_pos : 0 < Real.gammaChoosePos K (K - 1) :=
        Real.gammaChoosePos_pos (by linarith) (by linarith)
      let d := (K - t) / Real.gammaChoosePos K (K - 1)
      have hform : (fun m ↦ continuousMNRate K m t) = fun m ↦
          d * Real.gammaChoosePos K K + 0 * m - d * Real.gammaChoosePos (K - m) K := by
        ext m
        rw [continuousMNRate_of_one_lt_ge_sub_one ht_lt ht1 htKm1]
        dsimp [d]
        ring
      rw [hform]
      exact affine_sub_gammaChoosePos_monotone_concave le_rfl (div_nonneg (by linarith) hKm1_pos.le)
        hK
    · have hKt_pos : 0 < Real.gammaChoosePos K t :=
        Real.gammaChoosePos_pos (by linarith) (by linarith)
      let d := (Real.gammaChoosePos K t)⁻¹
      have hform : (fun m ↦ continuousMNRate K m t) = fun m ↦
          d * Real.gammaChoosePos K (t + 1) + 0 * m - d * Real.gammaChoosePos (K - m) (t + 1) := by
        ext m
        rw [continuousMNRate_of_one_lt_lt_sub_one ht1 htKm1]
        dsimp [d]
        ring
      rw [hform]
      exact affine_sub_gammaChoosePos_monotone_concave le_rfl (inv_nonneg.mpr hKt_pos.le)
        (by linarith)

/-- Monotonicity of `m ↦ continuousMNRate K m t` on `[0, K]` for `1 ≤ K` and `0 ≤ t ≤ K`. -/
theorem continuousMNRate_monotone_mid {K t : ℝ} (hK : 1 ≤ K) (ht0 : 0 ≤ t) (htK : t ≤ K) :
    MonotoneOn (fun m ↦ continuousMNRate K m t) (Icc 0 K) :=
  (continuousMNRate_mid_aux hK ht0 htK).1.monotoneOn _

/-- Concavity of `m ↦ continuousMNRate K m t` on `[0, K]` for `1 ≤ K` and `0 ≤ t ≤ K`. -/
theorem continuousMNRate_concave_mid {K t : ℝ} (hK : 1 ≤ K) (ht0 : 0 ≤ t) (htK : t ≤ K) :
    ConcaveOn ℝ (Icc 0 K) (fun m ↦ continuousMNRate K m t) :=
  (continuousMNRate_mid_aux hK ht0 htK).2.subset (subset_univ _) (convex_Icc 0 K)

/-! ### Non-vacuity and sharpness witnesses for `PaperLib.InformationTheory.continuousMNRate` -/

/-- Non-vacuity benchmark evaluation: `continuousMNRate 4 4 2 = 2 / 3`. -/
theorem continuousMNRate_four_four_two : continuousMNRate 4 4 2 = 2 / 3 := by
  have h := continuousMNRate_natCast (K := 4) (m := 4) (t := 2)
    (by norm_num) (by norm_num) (by norm_num)
  norm_num [Nat.choose] at h
  exact h

/-- Non-vacuity benchmark evaluation: `continuousMNRate 4 2 1 = 5 / 4`. -/
theorem continuousMNRate_four_two_one : continuousMNRate 4 2 1 = 5 / 4 := by
  have h := continuousMNRate_natCast (K := 4) (m := 2) (t := 1)
    (by norm_num) (by norm_num) (by norm_num)
  norm_num [Nat.choose] at h
  exact h

/-- Sharpness witness for `PaperLib.InformationTheory.continuousMNRate_peak_antitoneOn`: for
`K = 3 / 2` (inside `(1, 2)`), `continuousMNRate (3 / 2) (3 / 2)` increases from `1 / 4` at `t = 1`
to `7 / 24` at `t = 17 / 16`. -/
theorem not_antitoneOn_continuousMNRate_peak_three_halves :
    ¬ AntitoneOn (continuousMNRate (3 / 2) (3 / 2)) (Icc 0 (3 / 2)) := by
  intro hanti
  have h1 : continuousMNRate (3 / 2) (3 / 2) 1 = 1 / 4 := by
    rw [continuousMNRate_peak_of_le_one (by norm_num) zero_le_one le_rfl]
    norm_num
  have h2 : continuousMNRate (3 / 2) (3 / 2) (17 / 16) = 7 / 24 := by
    rw [continuousMNRate_peak_of_one_lt (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
    norm_num
  have hle := hanti ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩
    (by norm_num : (1 : ℝ) ≤ 17 / 16)
  rw [h1, h2] at hle
  norm_num at hle

end PaperLib.InformationTheory
