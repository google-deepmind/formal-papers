module

public import PaperLib.Analysis.SpecialFunctions.GeneralizedTrig.Basic

import TauCeti.Analysis.SpecialFunctions.Beta.Basic

/-!
# Generalized Period Duplication and Reflection Identities

Duality, period duplication, reflection identities, and quarter-period bounds for the
two-parameter generalized trigonometric constants $\pi_{p,q}$ and functions $\sin_{p,q}$,
$\cos_{p,q}$ on conjugate parameter pairs $(p, q)$ and $(q^*, p^*)$.

## Main declarations

* `GeneralizedTrig.mul_piPQFinite_eq_dual`: dual period identity
  $q \pi_{p,q} = p^* \pi_{q^*,p^*}$ for $1 < p, q$.
* `GeneralizedTrig.piPQFinite_two_eq_two_rpow_mul`, `GeneralizedTrig.piPQFinite_two_div_eq`,
  `GeneralizedTrig.piPQFinite_half_eq_of_two_lt`, `GeneralizedTrig.piPQ_two_div_eq`,
  `GeneralizedTrig.piPQ_half_div_two_eq`: finite and extended-real Legendre period duplication
  identities relating $\pi_{2,q}$ to $\pi_{q^*,q}$ and $\pi_{2q/(q+2),q}$ to $\pi_{q/2,q}$.
* `GeneralizedTrig.sinPQ_piPQFinite_div_two_mul_eq_cosPQ_rpow`,
  `GeneralizedTrig.cosPQ_piPQFinite_div_two_mul_eq_sinPQ_rpow`:
  reflection formulas relating $\sin_{p,q}$ and $\cos_{p,q}$ to $\cos_{q^*,p^*}$ and
  $\sin_{q^*,p^*}$.
* `GeneralizedTrig.sinPQ_conjExponent_piPQFinite_div_four_rpow`,
  `GeneralizedTrig.cosPQ_conjExponent_piPQFinite_div_four_rpow`,
  `GeneralizedTrig.sinPQ_conjExponent_rpow_lt_half`, `GeneralizedTrig.piPQFinite_div_two_rpow_lt`,
  `GeneralizedTrig.two_rpow_mul_mem_Ico`:
  quarter-period identities and half-period bounds for $(q^*, q)$.

## References

* Hiroki Miyakawa, Shingo Takeuchi, *Applications of a duality between generalized trigonometric
  and hyperbolic functions*, arXiv:2011.06834 (2020) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter Real Set TauCeti.Manifold

namespace GeneralizedTrig

/-! ### Dual period identity -/

/-- Dual generalized half-period identity `q * piPQFinite p q = conjExponent p * piPQFinite
(conjExponent q) (conjExponent p)` for `1 < p` and `1 < q`. -/
theorem mul_piPQFinite_eq_dual {p q : ℝ} (hp : 1 < p) (hq : 1 < q) :
    q * piPQFinite p q = conjExponent p * piPQFinite (conjExponent q) (conjExponent p) := by
  have hp' := Real.HolderConjugate.conjExponent hp
  have hq' := Real.HolderConjugate.conjExponent hq
  have h1p : 1 / conjExponent p = 1 - 1 / p := by simpa [one_div] using hp'.one_sub_inv.symm
  have h1q : 1 - 1 / conjExponent q = 1 / q := by simpa [one_div] using hq'.symm.one_sub_inv
  rw [piPQFinite_def, piPQFinite_def, h1p, h1q, ProbabilityTheory.beta_comm (1 - 1 / p) (1 / q)]
  rw [← mul_assoc, ← mul_assoc, mul_div_cancel₀ _ hq'.ne_zero,
    mul_div_cancel₀ _ hp'.symm.ne_zero]

/-! ### Period duplication formulas -/

/-- Legendre duplication identity `piPQFinite 2 q = 2 ^ (2 / q - 1) * piPQFinite (conjExponent q) q`
for `1 < q`. -/
theorem piPQFinite_two_eq_two_rpow_mul {q : ℝ} (hq : 1 < q) :
    piPQFinite 2 q = (2 : ℝ) ^ (2 / q - 1) * piPQFinite (conjExponent q) q := by
  have hq' := Real.HolderConjugate.conjExponent hq
  have h1q : 1 - 1 / conjExponent q = 1 / q := by simpa [one_div] using hq'.symm.one_sub_inv
  rw [piPQFinite_def, piPQFinite_def, h1q, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num,
    ProbabilityTheory.beta_one_half_left_eq_two_rpow_mul_beta_self (1 / q),
    show 2 * (1 / q) - 1 = 2 / q - 1 by ring]
  ring

/-- Rescaled period identity `piPQFinite 2 q / 2 ^ (2 / q + 1) = piPQFinite (conjExponent q) q / 4`
for `1 < q`. -/
theorem piPQFinite_two_div_eq {q : ℝ} (hq : 1 < q) :
    piPQFinite 2 q / (2 : ℝ) ^ (2 / q + 1) = piPQFinite (conjExponent q) q / 4 := by
  rw [piPQFinite_two_eq_two_rpow_mul hq, mul_div_right_comm, ← rpow_sub two_pos,
    show 2 / q - 1 - (2 / q + 1) = (-2 : ℝ) by ring, rpow_neg zero_le_two,
    show (2 : ℝ) ^ (2 : ℝ) = 4 by norm_num]
  ring

/-- Legendre duplication identity `piPQFinite (q / 2) q = piPQFinite (2 * q / (q + 2)) q /
2 ^ (2 / q)` for `2 < q`. -/
theorem piPQFinite_half_eq_of_two_lt {q : ℝ} (hq : 2 < q) :
    piPQFinite (q / 2) q = piPQFinite (2 * q / (q + 2)) q / (2 : ℝ) ^ (2 / q) := by
  have hq0 : 0 < q := by linarith
  have h1q0 : 0 < 1 - 1 / q := sub_pos.mpr ((div_lt_one hq0).mpr (one_lt_two.trans hq))
  have hdup := Real.Gamma_mul_Gamma_add_half (1 / 2 - 1 / q)
  rw [show (1 / 2 - 1 / q) + 1 / 2 = 1 - 1 / q by ring,
    show 2 * (1 / 2 - 1 / q) = 1 - 2 / q by ring,
    show 1 - (1 - 2 / q) = 2 / q by ring, ← Real.Gamma_one_half_eq] at hdup
  rw [piPQFinite_def, piPQFinite_def,
    show 1 - 1 / (q / 2) = 1 - 2 / q by field_simp [hq0.ne'],
    show 1 - 1 / (2 * q / (q + 2)) = 1 / 2 - 1 / q by field_simp [hq0.ne']; ring,
    ProbabilityTheory.beta, ProbabilityTheory.beta,
    show 1 - 2 / q + 1 / q = 1 - 1 / q by ring,
    show 1 / 2 - 1 / q + 1 / q = 1 / 2 by ring]
  have hG1 : Gamma (1 - 1 / q) ≠ 0 := (Gamma_pos_of_pos h1q0).ne'
  have hG2 : Gamma (1 / 2) ≠ 0 := (Gamma_pos_of_pos (by norm_num)).ne'
  have h2p : (2 : ℝ) ^ (2 / q) ≠ 0 := (rpow_pos_of_pos two_pos _).ne'
  rw [mul_div_assoc', mul_div_assoc', div_div, div_eq_div_iff hG1 (mul_ne_zero hG2 h2p)]
  linear_combination -(2 / q * Gamma (1 / q)) * hdup

/-- Extended-real period identity `piPQ 2 q / 2 ^ (2 / q + 1) = piPQ (conjExponent q) q / 4`
for `1 < q`. -/
theorem piPQ_two_div_eq {q : ℝ} (hq : 1 < q) :
    piPQ 2 q / (((2 : ℝ) ^ (2 / q + 1) : ℝ) : EReal) = piPQ (conjExponent q) q / 4 := by
  have hq' := (Real.HolderConjugate.conjExponent hq).symm.lt
  rw [piPQ_of_one_lt q one_lt_two, piPQ_of_one_lt q hq',
    ← EReal.coe_div, show (4 : EReal) = ((4 : ℝ) : EReal) from rfl, ← EReal.coe_div,
    piPQFinite_two_div_eq hq]

/-- Extended-real period duplication identity `piPQ (2 * q / (q + 2)) q / 2 ^ (2 / q + 1) =
piPQ (q / 2) q / 2` for `1 < q`, covering both finite (`2 < q`) and infinite (`1 < q ≤ 2`)
regimes. -/
theorem piPQ_half_div_two_eq {q : ℝ} (hq : 1 < q) :
    piPQ (2 * q / (q + 2)) q / (((2 : ℝ) ^ (2 / q + 1) : ℝ) : EReal) = piPQ (q / 2) q / 2 := by
  have hq2 : 0 < q + 2 := by linarith
  by_cases hle : q ≤ 2
  · have h1 : 2 * q / (q + 2) ≤ 1 := (div_le_one hq2).mpr (by linarith)
    have h2 : q / 2 ≤ 1 := by linarith
    have hpow : (0 : EReal) < (((2 : ℝ) ^ (2 / q + 1) : ℝ) : EReal) :=
      EReal.coe_pos.mpr (rpow_pos_of_pos two_pos _)
    rw [piPQ_of_le_one q h1, piPQ_div_two_of_le_one q h2,
      EReal.top_div_of_pos_ne_top hpow (EReal.coe_ne_top _)]
  · have hlt : 2 < q := lt_of_not_ge hle
    have h1 : 1 < 2 * q / (q + 2) := (one_lt_div hq2).mpr (by linarith)
    have h2 : 1 < q / 2 := by linarith
    rw [piPQ_of_one_lt q h1, piPQ_of_one_lt q h2,
      ← EReal.coe_div, show (2 : EReal) = ((2 : ℝ) : EReal) from rfl, ← EReal.coe_div,
      piPQFinite_half_eq_of_two_lt hlt, div_div, ← rpow_add_one two_ne_zero]

/-! ### Reflection identities -/

private lemma sinPQ_piPQFinite_div_two_mul_eq_cosPQ_rpow_Icc {p q z : ℝ}
    (hp : 1 < p) (hq : 1 < q) (hz : z ∈ Icc (0 : ℝ) 1) :
    sinPQ p q (piPQFinite p q / 2 * z) =
      cosPQ (conjExponent q) (conjExponent p)
        (piPQFinite (conjExponent q) (conjExponent p) / 2 * (1 - z)) ^ (conjExponent q - 1) := by
  have hp' := Real.HolderConjugate.conjExponent hp
  have hq' := Real.HolderConjugate.conjExponent hq
  have hq0 : 0 < q := zero_lt_one.trans hq
  have hp_star : 1 < conjExponent p := hp'.symm.lt
  have hq_star : 1 < conjExponent q := hq'.symm.lt
  have hp_star0 : 0 < conjExponent p := zero_lt_one.trans hp_star
  have hq_star0 : 0 < conjExponent q := zero_lt_one.trans hq_star
  let T : ℝ := piPQFinite p q / 2
  let T' : ℝ := piPQFinite (conjExponent q) (conjExponent p) / 2
  have hT : 0 < T := half_pos (piPQFinite_pos hp hq0)
  have hT' : 0 < T' := half_pos (piPQFinite_pos hq_star hp_star0)
  have hratio : q / conjExponent p * T = T' := by
    have hmul := mul_piPQFinite_eq_dual hp hq
    have : q / conjExponent p * (piPQFinite p q / 2) =
        piPQFinite (conjExponent q) (conjExponent p) / 2 := by
      field_simp [hp_star0.ne']; linarith
    exact this
  let y : ℝ → ℝ := fun x ↦ T' - q / conjExponent p * x
  let u : ℝ → ℝ := fun x ↦ cosPQ (conjExponent q) (conjExponent p) (y x) ^ (conjExponent q - 1)
  have hy_0 : y 0 = T' := by simp [y]
  have hy_T : y T = 0 := by simp [y, hratio]
  have hu_0 : u 0 = 0 := by
    simp only [u, hy_0, T', cosPQ_piPQFinite_div_two hq_star hp_star0]
    exact zero_rpow hq'.symm.sub_one_pos.ne'
  have hu_T : u T = 1 := by
    simp only [u, hy_T, cosPQ_zero hq_star0 hp_star0, one_rpow]
  have hy_Ioo : ∀ x ∈ Ioo 0 T, y x ∈ Ioo 0 T' := fun x hx ↦
    ⟨by have : q / conjExponent p * x < q / conjExponent p * T :=
          mul_lt_mul_of_pos_left hx.2 (div_pos hq0 hp_star0)
        dsimp [y]; linarith,
     by have : 0 < q / conjExponent p * x := mul_pos (div_pos hq0 hp_star0) hx.1
        dsimp [y]; linarith⟩
  have hy_abs : ∀ x ∈ Ioo 0 T,
      ((|y x| : ℝ) : EReal) < piPQ (conjExponent q) (conjExponent p) / 2 := fun x hx ↦
    coe_lt_piPQ_div_two_iff.mpr fun _ ↦ abs_lt.mpr
      ⟨by change -T' < y x; linarith [(hy_Ioo x hx).1], (hy_Ioo x hx).2⟩
  have hu_Ioo : ∀ x ∈ Ioo 0 T, u x ∈ Ioo (0 : ℝ) 1 := fun x hx ↦ by
    have hc_pos : 0 < cosPQ (conjExponent q) (conjExponent p) (y x) :=
      cosPQ_pos_of_abs_lt hq_star0 hp_star0 (hy_abs x hx)
    have hs_pos : 0 < sinPQ (conjExponent q) (conjExponent p) (y x) :=
      sinPQ_pos_of_mem_halfPeriod hq_star0 hp_star0 (hy_Ioo x hx).1
        (coe_lt_piPQ_div_two_iff.mpr fun _ ↦ (hy_Ioo x hx).2)
    have hpyth := cosPQ_rpow_add_sinPQ_rpow hq_star0 hp_star0 (hy_Ioo x hx).1.le
      (coe_lt_piPQ_div_two_iff.mpr fun _ ↦ (hy_Ioo x hx).2)
    have hsp_pos : 0 < sinPQ (conjExponent q) (conjExponent p) (y x) ^ conjExponent p :=
      rpow_pos_of_pos hs_pos _
    have huq : u x ^ q = cosPQ (conjExponent q) (conjExponent p) (y x) ^ conjExponent q := by
      dsimp [u]
      rw [← rpow_mul hc_pos.le, hq'.symm.sub_one_mul_conj]
    have hu_pos : 0 < u x := rpow_pos_of_pos hc_pos _
    have hu_lt1 : u x < 1 := by
      by_contra hge; push Not at hge
      have : 1 ≤ u x ^ q := one_le_rpow hge hq0.le
      linarith
    exact ⟨hu_pos, hu_lt1⟩
  have hu_Icc : ∀ x ∈ Icc 0 T, u x ∈ Icc (-1 : ℝ) 1 := fun x hx ↦ by
    rcases eq_or_lt_of_le hx.1 with rfl | hx0; · rw [hu_0]; norm_num
    rcases eq_or_lt_of_le hx.2 with rfl | hxT; · rw [hu_T]; norm_num
    have hmem := hu_Ioo x ⟨hx0, hxT⟩
    exact ⟨by linarith [hmem.1], hmem.2.le⟩
  have hu_cont : Continuous u := by
    have hy_cont : Continuous y := continuous_const.sub (continuous_const.mul continuous_id)
    exact ((continuous_cosPQ hq_star hp_star0).comp hy_cont).rpow_const fun _ ↦
      Or.inr hq'.symm.sub_one_pos.le
  have harcsin_eq : ∀ x ∈ Icc 0 T, arcsinPQ p q (u x) = x := fun x hx ↦ by
    rcases eq_or_lt_of_le hx.1 with rfl | hx0; · simp [hu_0]
    have hdiff : ∀ t ∈ Ioo 0 x, HasDerivAt (fun s ↦ arcsinPQ p q (u s) - s) 0 t := fun t ht ↦ by
      have ht_T : t ∈ Ioo 0 T := ⟨ht.1, ht.2.trans_le hx.2⟩
      have hc_pos : 0 < cosPQ (conjExponent q) (conjExponent p) (y t) :=
        cosPQ_pos_of_abs_lt hq_star0 hp_star0 (hy_abs t ht_T)
      have hs_pos : 0 < sinPQ (conjExponent q) (conjExponent p) (y t) :=
        sinPQ_pos_of_mem_halfPeriod hq_star0 hp_star0 (hy_Ioo t ht_T).1
          (coe_lt_piPQ_div_two_iff.mpr fun _ ↦ (hy_Ioo t ht_T).2)
      have hpyth := cosPQ_rpow_add_sinPQ_rpow hq_star0 hp_star0 (hy_Ioo t ht_T).1.le
        (coe_lt_piPQ_div_two_iff.mpr fun _ ↦ (hy_Ioo t ht_T).2)
      have hy_deriv : HasDerivAt y (-(q / conjExponent p)) t :=
        ((hasDerivAt_const t T').sub ((hasDerivAt_id t).const_mul (q / conjExponent p))).congr_deriv
          (by ring)
      have hc_deriv : HasDerivAt (fun s ↦ cosPQ (conjExponent q) (conjExponent p) (y s))
          (-(conjExponent p / conjExponent q) *
              cosPQ (conjExponent q) (conjExponent p) (y t) ^ (2 - conjExponent q) *
              sinPQ (conjExponent q) (conjExponent p) (y t) ^ (conjExponent p - 1) *
            (-(q / conjExponent p))) t := by
        have hcos := (hasDerivAt_cosPQ_of_abs_lt hq_star0 hp_star (hy_abs t ht_T)).comp t hy_deriv
        rwa [signedPower_of_nonneg hp_star hs_pos.le] at hcos
      have hu_deriv_raw := (hasDerivAt_rpow_const (p := conjExponent q - 1)
        (Or.inl hc_pos.ne')).comp t hc_deriv
      have hu_deriv : HasDerivAt u (sinPQ (conjExponent q) (conjExponent p) (y t) ^
          (conjExponent p - 1)) t := by
        refine hu_deriv_raw.congr_deriv ?_
        have hcc : cosPQ (conjExponent q) (conjExponent p) (y t) ^ (conjExponent q - 1 - 1) *
            cosPQ (conjExponent q) (conjExponent p) (y t) ^ (2 - conjExponent q) = 1 := by
          rw [← rpow_add hc_pos, show conjExponent q - 1 - 1 + (2 - conjExponent q) = 0 by ring,
            rpow_zero]
        have hcoef : (conjExponent q - 1) * (conjExponent p / conjExponent q) *
            (q / conjExponent p) = 1 := by
          have := hq'.symm.sub_one_mul_conj
          field_simp [hq_star0.ne', hp_star0.ne']
          linear_combination this
        calc (conjExponent q - 1) *
              cosPQ (conjExponent q) (conjExponent p) (y t) ^ (conjExponent q - 1 - 1) *
              (-(conjExponent p / conjExponent q) *
                cosPQ (conjExponent q) (conjExponent p) (y t) ^ (2 - conjExponent q) *
                sinPQ (conjExponent q) (conjExponent p) (y t) ^ (conjExponent p - 1) *
                (-(q / conjExponent p)))
          _ = ((conjExponent q - 1) * (conjExponent p / conjExponent q) *
                (q / conjExponent p)) *
              (cosPQ (conjExponent q) (conjExponent p) (y t) ^ (conjExponent q - 1 - 1) *
                cosPQ (conjExponent q) (conjExponent p) (y t) ^ (2 - conjExponent q)) *
              sinPQ (conjExponent q) (conjExponent p) (y t) ^ (conjExponent p - 1) := by ring
          _ = sinPQ (conjExponent q) (conjExponent p) (y t) ^ (conjExponent p - 1) := by
              rw [hcoef, hcc, one_mul, one_mul]
      have hu_mem : u t ∈ Ioo (-1 : ℝ) 1 :=
        ⟨by linarith [(hu_Ioo t ht_T).1], (hu_Ioo t ht_T).2⟩
      have h1_eq : 1 - |u t| ^ q =
          sinPQ (conjExponent q) (conjExponent p) (y t) ^ conjExponent p := by
        rw [abs_of_pos (hu_Ioo t ht_T).1]
        dsimp [u]
        rw [← rpow_mul hc_pos.le, hq'.symm.sub_one_mul_conj]
        linarith
      have harc_deriv := ((hasDerivAt_arcsinPQ p hq0 hu_mem).comp t hu_deriv).sub (hasDerivAt_id t)
      refine harc_deriv.congr_deriv ?_
      rw [h1_eq, ← rpow_mul hs_pos.le, show conjExponent p * -(1 / p) = -(conjExponent p / p) by
          ring, hp'.symm.div_conj_eq_sub_one, ← rpow_add hs_pos, neg_add_cancel, rpow_zero,
        sub_self]
    obtain ⟨_, _, hξ⟩ := exists_hasDerivAt_eq_slope (fun s ↦ arcsinPQ p q (u s) - s)
      (fun _ ↦ 0) hx0
      (((continuousOn_arcsinPQ_Icc hp hq0).comp (hu_cont.continuousOn (s := Icc 0 x))
        fun t ht ↦ hu_Icc t ⟨ht.1, ht.2.trans hx.2⟩).sub continuousOn_id)
      hdiff
    have h0 : arcsinPQ p q (u 0) - 0 = 0 := by simp [hu_0]
    linarith [(div_eq_zero_iff.mp hξ.symm).resolve_right (sub_ne_zero.mpr hx0.ne')]
  have hx_mem : T * z ∈ Icc 0 T := ⟨mul_nonneg hT.le hz.1, mul_le_of_le_one_right hT.le hz.2⟩
  have hsin_eq : sinPQ p q (T * z) = u (T * z) := by
    have h := sinPQ_arcsinPQ_of_one_lt hp hq0 (hu_Icc (T * z) hx_mem)
    rwa [harcsin_eq (T * z) hx_mem] at h
  have hy_val : y (T * z) = T' * (1 - z) := by
    dsimp [y]
    rw [show q / conjExponent p * (T * z) = (q / conjExponent p * T) * z by ring, hratio]
    ring
  rw [show piPQFinite p q / 2 * z = T * z from rfl, hsin_eq]
  dsimp [u]
  rw [hy_val]

/-- Edmunds-Gurka-Lang / Kobayashi-Takeuchi reflection identity for `sinPQ p q` on `[0, 2]`:
`sinPQ p q (piPQFinite p q / 2 * z) = cosPQ (conjExponent q) (conjExponent p)
(piPQFinite (conjExponent q) (conjExponent p) / 2 * (1 - z)) ^ (conjExponent q - 1)`
for `1 < p`, `1 < q`, and `z ∈ [0, 2]`. -/
theorem sinPQ_piPQFinite_div_two_mul_eq_cosPQ_rpow {p q z : ℝ} (hp : 1 < p) (hq : 1 < q)
    (hz : z ∈ Icc (0 : ℝ) 2) :
    sinPQ p q (piPQFinite p q / 2 * z) =
      cosPQ (conjExponent q) (conjExponent p)
        (piPQFinite (conjExponent q) (conjExponent p) / 2 * (1 - z)) ^ (conjExponent q - 1) := by
  rcases le_or_gt z 1 with hle | hgt
  · exact sinPQ_piPQFinite_div_two_mul_eq_cosPQ_rpow_Icc hp hq ⟨hz.1, hle⟩
  · have h2z : 2 - z ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hz.2], by linarith⟩
    have hq0 : 0 < q := zero_lt_one.trans hq
    have hp_star := (Real.HolderConjugate.conjExponent hp).symm.lt
    have hq_star := (Real.HolderConjugate.conjExponent hq).symm.lt
    rw [show piPQFinite p q / 2 * z = piPQFinite p q - piPQFinite p q / 2 * (2 - z) by ring,
      sinPQ_piPQFinite_sub hp hq0,
      sinPQ_piPQFinite_div_two_mul_eq_cosPQ_rpow_Icc hp hq h2z,
      show piPQFinite (conjExponent q) (conjExponent p) / 2 * (1 - (2 - z)) =
        -(piPQFinite (conjExponent q) (conjExponent p) / 2 * (1 - z)) by ring,
      cosPQ_neg (zero_lt_one.trans hq_star) (zero_lt_one.trans hp_star)]

/-- Complementary reflection identity for `cosPQ p q` on `[0, 1]`:
`cosPQ p q (piPQFinite p q / 2 * z) = sinPQ (conjExponent q) (conjExponent p)
(piPQFinite (conjExponent q) (conjExponent p) / 2 * (1 - z)) ^ (conjExponent p - 1)`
for `1 < p`, `1 < q`, and `z ∈ [0, 1]`. -/
theorem cosPQ_piPQFinite_div_two_mul_eq_sinPQ_rpow {p q z : ℝ} (hp : 1 < p) (hq : 1 < q)
    (hz : z ∈ Icc (0 : ℝ) 1) :
    cosPQ p q (piPQFinite p q / 2 * z) =
      sinPQ (conjExponent q) (conjExponent p)
        (piPQFinite (conjExponent q) (conjExponent p) / 2 * (1 - z)) ^ (conjExponent p - 1) := by
  have hp' := Real.HolderConjugate.conjExponent hp
  have hq' := Real.HolderConjugate.conjExponent hq
  have hq0 : 0 < q := zero_lt_one.trans hq
  have h1z : 1 - z ∈ Icc (0 : ℝ) 2 := ⟨by linarith [hz.2], by linarith [hz.1]⟩
  have hsin := sinPQ_piPQFinite_div_two_mul_eq_cosPQ_rpow hq'.symm.lt hp'.symm.lt h1z
  rw [hq'.symm.conjExponent_eq, hp'.symm.conjExponent_eq, sub_sub_cancel] at hsin
  have hcos_nonneg : 0 ≤ cosPQ p q (piPQFinite p q / 2 * z) := by
    rcases eq_or_lt_of_le hz.2 with rfl | hlt
    · rw [mul_one, cosPQ_piPQFinite_div_two hp hq0]
    · have hT : 0 < piPQFinite p q / 2 := half_pos (piPQFinite_pos hp hq0)
      exact (cosPQ_pos_of_mem_Ioo hp hq0 ⟨by nlinarith [hz.1], by nlinarith⟩).le
  have hexp : (p - 1) * (conjExponent p - 1) = 1 := by
    rw [← hp'.div_conj_eq_sub_one, ← hp'.symm.div_conj_eq_sub_one]
    field_simp [hp'.ne_zero, hp'.symm.ne_zero]
  rw [hsin, ← rpow_mul hcos_nonneg, hexp, rpow_one]

/-! ### Quarter-period identities and bounds for `(conjExponent q, q)` -/

private lemma sinPQ_conjExponent_piPQFinite_div_four_eq {q : ℝ} (hq : 1 < q) :
    sinPQ (conjExponent q) q (piPQFinite (conjExponent q) q / 4) ^ q =
      cosPQ (conjExponent q) q (piPQFinite (conjExponent q) q / 4) ^ conjExponent q := by
  have hq' := Real.HolderConjugate.conjExponent hq
  have hq_star := hq'.symm.lt
  have hq0 : 0 < q := zero_lt_one.trans hq
  have href := sinPQ_piPQFinite_div_two_mul_eq_cosPQ_rpow hq_star hq (z := 1 / 2) (by norm_num)
  rw [hq'.symm.conjExponent_eq,
    show piPQFinite (conjExponent q) q / 2 * (1 / 2) = piPQFinite (conjExponent q) q / 4 by ring,
    show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num,
    show piPQFinite (conjExponent q) q / 2 * (1 / 2) = piPQFinite (conjExponent q) q / 4 by ring]
    at href
  have hT := piPQFinite_pos hq_star hq0
  have hc_pos : 0 < cosPQ (conjExponent q) q (piPQFinite (conjExponent q) q / 4) :=
    cosPQ_pos_of_mem_Ioo hq_star hq0 ⟨by linarith, by linarith⟩
  rw [href, ← rpow_mul hc_pos.le, hq'.symm.sub_one_mul_conj]

/-- Quarter-period evaluation `sinPQ (conjExponent q) q (piPQFinite (conjExponent q) q / 4) ^ q =
1 / 2` for `1 < q`. -/
theorem sinPQ_conjExponent_piPQFinite_div_four_rpow {q : ℝ} (hq : 1 < q) :
    sinPQ (conjExponent q) q (piPQFinite (conjExponent q) q / 4) ^ q = 1 / 2 := by
  have hq' := Real.HolderConjugate.conjExponent hq
  have hq_star := hq'.symm.lt
  have hq0 : 0 < q := zero_lt_one.trans hq
  have hT := piPQFinite_pos hq_star hq0
  have hpyth := cosPQ_rpow_add_sinPQ_rpow (zero_lt_one.trans hq_star) hq0
    (show 0 ≤ piPQFinite (conjExponent q) q / 4 by linarith)
    (coe_lt_piPQ_div_two_iff.mpr fun _ ↦ by linarith)
  linarith [sinPQ_conjExponent_piPQFinite_div_four_eq hq]

/-- Quarter-period evaluation `cosPQ (conjExponent q) q (piPQFinite (conjExponent q) q / 4) ^
conjExponent q = 1 / 2` for `1 < q`. -/
theorem cosPQ_conjExponent_piPQFinite_div_four_rpow {q : ℝ} (hq : 1 < q) :
    cosPQ (conjExponent q) q (piPQFinite (conjExponent q) q / 4) ^ conjExponent q = 1 / 2 := by
  linarith [sinPQ_conjExponent_piPQFinite_div_four_eq hq,
    sinPQ_conjExponent_piPQFinite_div_four_rpow hq]

/-- Quarter-period threshold bounds `sinPQ (conjExponent q) q x ^ q < 1 / 2` and
`1 / 2 < cosPQ (conjExponent q) q x ^ conjExponent q` for `1 < q` and
`0 ≤ x < piPQFinite (conjExponent q) q / 4`. -/
theorem sinPQ_conjExponent_rpow_lt_half {q x : ℝ} (hq : 1 < q) (hx0 : 0 ≤ x)
    (hx : x < piPQFinite (conjExponent q) q / 4) :
    sinPQ (conjExponent q) q x ^ q < 1 / 2 ∧
      1 / 2 < cosPQ (conjExponent q) q x ^ conjExponent q := by
  have hq' := Real.HolderConjugate.conjExponent hq
  have hq_star := hq'.symm.lt
  have hq_star0 : 0 < conjExponent q := zero_lt_one.trans hq_star
  have hq0 : 0 < q := zero_lt_one.trans hq
  have hT := piPQFinite_pos hq_star hq0
  have hx_abs : ((|x| : ℝ) : EReal) < piPQ (conjExponent q) q / 2 :=
    coe_lt_piPQ_div_two_iff.mpr fun _ ↦ by rw [abs_of_nonneg hx0]; linarith
  have hq4_abs : ((|piPQFinite (conjExponent q) q / 4| : ℝ) : EReal) <
      piPQ (conjExponent q) q / 2 :=
    coe_lt_piPQ_div_two_iff.mpr fun _ ↦ by rw [abs_of_nonneg (by linarith)]; linarith
  have hsin_lt : sinPQ (conjExponent q) q x <
      sinPQ (conjExponent q) q (piPQFinite (conjExponent q) q / 4) :=
    strictMonoOn_sinPQ_halfPeriod hq_star0 hq0 hx_abs hq4_abs hx
  have hsin_nonneg : 0 ≤ sinPQ (conjExponent q) q x :=
    (sinPQ_mem_Ico_of_mem_halfPeriod hq_star0 hq0 hx0
      (coe_lt_piPQ_div_two_iff.mpr fun _ ↦ by linarith)).1
  have hsin_pow : sinPQ (conjExponent q) q x ^ q < 1 / 2 := by
    rw [← sinPQ_conjExponent_piPQFinite_div_four_rpow hq]
    exact rpow_lt_rpow hsin_nonneg hsin_lt hq0
  have hpyth := cosPQ_rpow_add_sinPQ_rpow hq_star0 hq0 hx0
    (coe_lt_piPQ_div_two_iff.mpr fun _ ↦ by linarith)
  exact ⟨hsin_pow, by linarith⟩

/-- Rescaled quarter-period comparison `2 ^ (2 / q) * x < piPQFinite 2 q / 2` for `1 < q` and
`x < piPQFinite (conjExponent q) q / 4`. -/
theorem piPQFinite_div_two_rpow_lt {q x : ℝ} (hq : 1 < q)
    (hx : x < piPQFinite (conjExponent q) q / 4) :
    (2 : ℝ) ^ (2 / q) * x < piPQFinite 2 q / 2 := by
  have hpow : (0 : ℝ) < (2 : ℝ) ^ (2 / q) := rpow_pos_of_pos two_pos _
  have hmul : (2 : ℝ) ^ (2 / q) * x <
      (2 : ℝ) ^ (2 / q) * (piPQFinite (conjExponent q) q / 4) :=
    mul_lt_mul_of_pos_left hx hpow
  have heq : (2 : ℝ) ^ (2 / q) * (piPQFinite (conjExponent q) q / 4) = piPQFinite 2 q / 2 := by
    rw [← piPQFinite_two_div_eq hq, rpow_add_one two_ne_zero]
    field_simp [hpow.ne']
  exact hmul.trans_eq heq

/-- Rescaled quarter-period membership `2 ^ (2 / q) * x ∈ Ico 0 (piPQFinite 2 q / 2)` for
`1 < q` and `x ∈ Ico 0 (piPQFinite (conjExponent q) q / 4)`. -/
theorem two_rpow_mul_mem_Ico {q x : ℝ} (hq : 1 < q)
    (hx : x ∈ Ico (0 : ℝ) (piPQFinite (conjExponent q) q / 4)) :
    (2 : ℝ) ^ (2 / q) * x ∈ Ico (0 : ℝ) (piPQFinite 2 q / 2) :=
  ⟨mul_nonneg (rpow_nonneg zero_le_two _) hx.1, piPQFinite_div_two_rpow_lt hq hx.2⟩

end GeneralizedTrig

end
