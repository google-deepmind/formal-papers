module

public import PaperLib.Analysis.SpecialFunctions.GeneralizedTrig.Reflection

/-!
# Trigonometric Multiple-Angle Formulas via Parameter Rescaling

Trigonometric multiple-angle formulas of Takeuchi (`J. Math. Anal. Appl.` 2016, Theorem 1.1) for
the two-parameter generalized trigonometric functions $\sin_{p,q}$ and $\cos_{p,q}$, together with
inverted quarter-period identities.

## Main declarations

* `GeneralizedTrig.sinPQ_two_rpow_mul`, `GeneralizedTrig.cosPQ_two_rpow_mul`:
  trigonometric multiple-angle identities on `[0, \pi_{q^*,q}/4)`.
* `GeneralizedTrig.sinPQ_conjExponent_div_two_rpow_rpow`,
  `GeneralizedTrig.cosPQ_conjExponent_div_two_rpow_rpow`:
  inverted quarter-period identities on `[0, \pi_{2,q}/2)`.

## References

* Hiroki Miyakawa, Shingo Takeuchi, *Applications of a duality between generalized trigonometric
  and hyperbolic functions*, arXiv:2011.06834 (2020) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter Real Set TauCeti.Manifold

namespace GeneralizedTrig

/-! ### Domain and algebraic helpers -/

private lemma lt_piPQ_conjExponent_div_two {q x : ℝ} (hq : 1 < q)
    (hx : x < piPQFinite (conjExponent q) q / 4) :
    (x : EReal) < piPQ (conjExponent q) q / 2 := by
  have hq0 : 0 < q := zero_lt_one.trans hq
  have hq_star := (Real.HolderConjugate.conjExponent hq).symm.lt
  have hT := piPQFinite_pos hq_star hq0
  exact coe_lt_piPQ_div_two_iff.mpr fun _ ↦ by linarith

private lemma two_rpow_mul_rpow {q : ℝ} (hq : q ≠ 0) :
    ((2 : ℝ) ^ (2 / q)) ^ q = 4 := by
  rw [← rpow_mul zero_le_two, div_mul_cancel₀ _ hq, show (2 : ℝ) ^ (2 : ℝ) = 4 by norm_num]

private lemma sinPQ_conjExponent_rpow_add_cosPQ_rpow {q x : ℝ} (hq : 1 < q)
    (hx : x ∈ Ico (0 : ℝ) (piPQFinite (conjExponent q) q / 4)) :
    cosPQ (conjExponent q) q x ^ conjExponent q + sinPQ (conjExponent q) q x ^ q = 1 :=
  cosPQ_rpow_add_sinPQ_rpow (Real.HolderConjugate.conjExponent hq).symm.pos
    (zero_lt_one.trans hq) hx.1 (lt_piPQ_conjExponent_div_two hq hx.2)

/-! ### Trigonometric multiple-angle formulas and inverted helpers -/

/-- Trigonometric multiple-angle formula for sine:
`sinPQ 2 q (2 ^ (2 / q) * x) = 2 ^ (2 / q) * sinPQ (conjExponent q) q x *
cosPQ (conjExponent q) q x ^ (conjExponent q - 1)` for `1 < q` and
`x ∈ [0, piPQFinite (conjExponent q) q / 4)`. -/
theorem sinPQ_two_rpow_mul {q x : ℝ} (hq : 1 < q)
    (hx : x ∈ Ico (0 : ℝ) (piPQFinite (conjExponent q) q / 4)) :
    sinPQ 2 q ((2 : ℝ) ^ (2 / q) * x) =
      (2 : ℝ) ^ (2 / q) * sinPQ (conjExponent q) q x *
        cosPQ (conjExponent q) q x ^ (conjExponent q - 1) := by
  have hq' := Real.HolderConjugate.conjExponent hq
  have hq0 : 0 < q := zero_lt_one.trans hq
  have hq_star := hq'.symm.lt
  have hq_star0 : 0 < conjExponent q := hq'.symm.pos
  let u : ℝ → ℝ := fun t ↦
    (2 : ℝ) ^ (2 / q) * sinPQ (conjExponent q) q t *
      cosPQ (conjExponent q) q t ^ (conjExponent q - 1)
  have hu0 : u 0 = 0 := by simp [u, sinPQ_zero hq_star0 hq0]
  rcases eq_or_lt_of_le hx.1 with rfl | hx0
  · simp [sinPQ_zero hq_star0 hq0, sinPQ_zero zero_lt_two hq0]
  have h_mem_half : ∀ t ∈ Icc 0 x, (t : EReal) < piPQ (conjExponent q) q / 2 := fun t ht ↦
    lt_piPQ_conjExponent_div_two hq (lt_of_le_of_lt ht.2 hx.2)
  have h_abs_half : ∀ t ∈ Icc 0 x, ((|t| : ℝ) : EReal) < piPQ (conjExponent q) q / 2 :=
    fun t ht ↦ by rw [abs_of_nonneg ht.1]; exact h_mem_half t ht
  have hs_nonneg : ∀ t ∈ Icc 0 x, 0 ≤ sinPQ (conjExponent q) q t := fun t ht ↦
    (sinPQ_mem_Ico_of_mem_halfPeriod hq_star0 hq0 ht.1 (h_mem_half t ht)).1
  have hc_pos : ∀ t ∈ Icc 0 x, 0 < cosPQ (conjExponent q) q t := fun t ht ↦
    cosPQ_pos_of_abs_lt hq_star0 hq0 (h_abs_half t ht)
  have hu_prop : ∀ t ∈ Icc 0 x, 0 ≤ u t ∧
      1 - u t ^ q =
        (cosPQ (conjExponent q) q t ^ conjExponent q - sinPQ (conjExponent q) q t ^ q) ^ 2 ∧
      0 < cosPQ (conjExponent q) q t ^ conjExponent q - sinPQ (conjExponent q) q t ^ q :=
    fun t ht ↦ by
      have hs0 := hs_nonneg t ht
      have hc0 := hc_pos t ht
      have hpyth := cosPQ_rpow_add_sinPQ_rpow hq_star0 hq0 ht.1 (h_mem_half t ht)
      have hlt := sinPQ_conjExponent_rpow_lt_half hq ht.1 (lt_of_le_of_lt ht.2 hx.2)
      have hu_nonneg : 0 ≤ u t :=
        mul_nonneg (mul_nonneg (rpow_nonneg zero_le_two _) hs0) (rpow_nonneg hc0.le _)
      have huq : u t ^ q =
          4 * sinPQ (conjExponent q) q t ^ q * cosPQ (conjExponent q) q t ^ conjExponent q := by
        dsimp [u]
        rw [mul_rpow (mul_nonneg (rpow_nonneg zero_le_two _) hs0) (rpow_nonneg hc0.le _),
          mul_rpow (rpow_nonneg zero_le_two _) hs0, two_rpow_mul_rpow hq0.ne',
          ← rpow_mul hc0.le, hq'.symm.sub_one_mul_conj]
      refine ⟨hu_nonneg, ?_, by linarith [hlt.1, hlt.2]⟩
      rw [huq]
      have hdiff_sq :
          (cosPQ (conjExponent q) q t ^ conjExponent q - sinPQ (conjExponent q) q t ^ q) ^ 2 =
            (cosPQ (conjExponent q) q t ^ conjExponent q + sinPQ (conjExponent q) q t ^ q) ^ 2 -
              4 * sinPQ (conjExponent q) q t ^ q * cosPQ (conjExponent q) q t ^ conjExponent q := by
        ring
      rw [hdiff_sq, hpyth, one_pow]
  have hu_Ioo : ∀ t ∈ Icc 0 x, u t ∈ Ioo (-1 : ℝ) 1 := fun t ht ↦ by
    obtain ⟨hu0', h1u, hdiff_pos⟩ := hu_prop t ht
    have hlt1 : u t < 1 := by
      by_contra hge; push Not at hge
      have : 1 ≤ u t ^ q := one_le_rpow hge hq0.le
      linarith [sq_pos_of_pos hdiff_pos]
    exact ⟨by linarith, hlt1⟩
  have hu_Icc : ∀ t ∈ Icc 0 x, u t ∈ Icc (-1 : ℝ) 1 :=
    fun t ht ↦ Ioo_subset_Icc_self (hu_Ioo t ht)
  have hu_cont : Continuous u :=
    ((continuous_const.mul (continuous_sinPQ hq_star hq0)).mul
      ((continuous_cosPQ hq_star hq0).rpow_const fun _ ↦ Or.inr hq'.symm.sub_one_pos.le))
  have harc_diff : ∀ t ∈ Ioo 0 x,
      HasDerivAt (fun r ↦ arcsinPQ 2 q (u r) - (2 : ℝ) ^ (2 / q) * r) 0 t := fun t ht ↦ by
    have ht_cc : t ∈ Icc 0 x := Ioo_subset_Icc_self ht
    have hc0 := hc_pos t ht_cc
    have hs0 := hs_nonneg t ht_cc
    have hs_pos : 0 < sinPQ (conjExponent q) q t :=
      sinPQ_pos_of_mem_halfPeriod hq_star0 hq0 ht.1 (h_mem_half t ht_cc)
    have hcos_d : HasDerivAt (cosPQ (conjExponent q) q)
        (-(q / conjExponent q) * cosPQ (conjExponent q) q t ^ (2 - conjExponent q) *
          sinPQ (conjExponent q) q t ^ (q - 1)) t := by
      have hd := hasDerivAt_cosPQ_of_abs_lt hq_star0 hq (h_abs_half t ht_cc)
      rwa [signedPower_of_nonneg hq hs0] at hd
    have hcos_pow_d : HasDerivAt (fun r ↦ cosPQ (conjExponent q) q r ^ (conjExponent q - 1))
        (-(sinPQ (conjExponent q) q t ^ (q - 1))) t := by
      refine ((hasDerivAt_rpow_const (p := conjExponent q - 1)
        (Or.inl hc0.ne')).comp t hcos_d).congr_deriv ?_
      have hcc : cosPQ (conjExponent q) q t ^ (conjExponent q - 1 - 1) *
          cosPQ (conjExponent q) q t ^ (2 - conjExponent q) = 1 := by
        rw [← rpow_add hc0, show conjExponent q - 1 - 1 + (2 - conjExponent q) = 0 by ring,
          rpow_zero]
      have hcoef : (conjExponent q - 1) * (q / conjExponent q) = 1 := by
        have := hq'.symm.sub_one_mul_conj
        field_simp [hq_star0.ne']
        exact this
      calc (conjExponent q - 1) * cosPQ (conjExponent q) q t ^ (conjExponent q - 1 - 1) *
            (-(q / conjExponent q) * cosPQ (conjExponent q) q t ^ (2 - conjExponent q) *
              sinPQ (conjExponent q) q t ^ (q - 1))
        _ = -(((conjExponent q - 1) * (q / conjExponent q)) *
            (cosPQ (conjExponent q) q t ^ (conjExponent q - 1 - 1) *
              cosPQ (conjExponent q) q t ^ (2 - conjExponent q)) *
            sinPQ (conjExponent q) q t ^ (q - 1)) := by ring
        _ = -(sinPQ (conjExponent q) q t ^ (q - 1)) := by rw [hcoef, hcc, one_mul, one_mul]
    have hsin_d := hasDerivAt_sinPQ hq_star hq0 t
    have hu_d : HasDerivAt u ((2 : ℝ) ^ (2 / q) *
        (cosPQ (conjExponent q) q t ^ conjExponent q - sinPQ (conjExponent q) q t ^ q)) t := by
      have hu_prod := ((hsin_d.const_mul ((2 : ℝ) ^ (2 / q))).mul hcos_pow_d)
      refine hu_prod.congr_deriv ?_
      have hcpow : cosPQ (conjExponent q) q t *
          cosPQ (conjExponent q) q t ^ (conjExponent q - 1) =
          cosPQ (conjExponent q) q t ^ conjExponent q := by
        conv_lhs => lhs; rw [← rpow_one (cosPQ (conjExponent q) q t)]
        rw [← rpow_add hc0, add_sub_cancel]
      have hspow : sinPQ (conjExponent q) q t * sinPQ (conjExponent q) q t ^ (q - 1) =
          sinPQ (conjExponent q) q t ^ q := by
        conv_lhs => lhs; rw [← rpow_one (sinPQ (conjExponent q) q t)]
        rw [← rpow_add hs_pos, add_sub_cancel]
      calc (2 : ℝ) ^ (2 / q) * cosPQ (conjExponent q) q t *
              cosPQ (conjExponent q) q t ^ (conjExponent q - 1) +
            (2 : ℝ) ^ (2 / q) * sinPQ (conjExponent q) q t *
              (-(sinPQ (conjExponent q) q t ^ (q - 1)))
        _ = (2 : ℝ) ^ (2 / q) * (cosPQ (conjExponent q) q t *
              cosPQ (conjExponent q) q t ^ (conjExponent q - 1) -
              sinPQ (conjExponent q) q t * sinPQ (conjExponent q) q t ^ (q - 1)) := by ring
        _ = (2 : ℝ) ^ (2 / q) *
              (cosPQ (conjExponent q) q t ^ conjExponent q -
                sinPQ (conjExponent q) q t ^ q) := by rw [hcpow, hspow]
    obtain ⟨hu0', h1u, hdiff_pos⟩ := hu_prop t ht_cc
    have harc_d := ((hasDerivAt_arcsinPQ 2 hq0 (hu_Ioo t ht_cc)).comp t hu_d).sub
      ((hasDerivAt_id t).const_mul ((2 : ℝ) ^ (2 / q)))
    refine harc_d.congr_deriv ?_
    rw [abs_of_nonneg hu0', h1u, ← rpow_natCast, ← rpow_mul hdiff_pos.le,
      show ((2 : ℕ) : ℝ) * -(1 / 2) = -1 by norm_num, rpow_neg_one,
      mul_left_comm, inv_mul_cancel₀ hdiff_pos.ne', mul_one, sub_self]
  obtain ⟨_, _, hξ⟩ := exists_hasDerivAt_eq_slope
    (fun r ↦ arcsinPQ 2 q (u r) - (2 : ℝ) ^ (2 / q) * r)
    (fun _ ↦ 0) hx0
    (((continuousOn_arcsinPQ_Icc one_lt_two hq0).comp (hu_cont.continuousOn (s := Icc 0 x))
      hu_Icc).sub (continuousOn_const.mul continuousOn_id))
    harc_diff
  have harc_x : arcsinPQ 2 q (u x) = (2 : ℝ) ^ (2 / q) * x := by
    have h0 : arcsinPQ 2 q (u 0) - (2 : ℝ) ^ (2 / q) * 0 = 0 := by simp [hu0]
    linarith [(div_eq_zero_iff.mp hξ.symm).resolve_right (sub_ne_zero.mpr hx0.ne')]
  have hres := sinPQ_arcsinPQ_of_one_lt one_lt_two hq0 (hu_Icc x ⟨hx0.le, le_rfl⟩)
  rwa [harc_x] at hres

/-- Trigonometric multiple-angle formula for cosine:
`cosPQ 2 q (2 ^ (2 / q) * x) = cosPQ (conjExponent q) q x ^ conjExponent q -
sinPQ (conjExponent q) q x ^ q` for `1 < q` and `x ∈ [0, piPQFinite (conjExponent q) q / 4)`. -/
theorem cosPQ_two_rpow_mul {q x : ℝ} (hq : 1 < q)
    (hx : x ∈ Ico (0 : ℝ) (piPQFinite (conjExponent q) q / 4)) :
    cosPQ 2 q ((2 : ℝ) ^ (2 / q) * x) =
      cosPQ (conjExponent q) q x ^ conjExponent q - sinPQ (conjExponent q) q x ^ q := by
  have hq' := Real.HolderConjugate.conjExponent hq
  have hq0 : 0 < q := zero_lt_one.trans hq
  have hq_star0 : 0 < conjExponent q := hq'.symm.pos
  have hz_mem := two_rpow_mul_mem_Ico hq hx
  have hz_half : (((2 : ℝ) ^ (2 / q) * x : ℝ) : EReal) < piPQ 2 q / 2 :=
    coe_lt_piPQ_div_two_iff.mpr fun _ ↦ hz_mem.2
  have hcos_pos : 0 < cosPQ 2 q ((2 : ℝ) ^ (2 / q) * x) :=
    cosPQ_pos_of_mem_Ioo one_lt_two hq0 ⟨by linarith [hz_mem.1, piPQFinite_pos one_lt_two hq0],
      hz_mem.2⟩
  have hpyth2 := cosPQ_rpow_add_sinPQ_rpow zero_lt_two hq0 hz_mem.1 hz_half
  have hpyth_star := sinPQ_conjExponent_rpow_add_cosPQ_rpow hq hx
  have hx_star := lt_piPQ_conjExponent_div_two hq hx.2
  have hs0 : 0 ≤ sinPQ (conjExponent q) q x :=
    (sinPQ_mem_Ico_of_mem_halfPeriod hq_star0 hq0 hx.1 hx_star).1
  have hc0 : 0 < cosPQ (conjExponent q) q x :=
    cosPQ_pos_of_abs_lt hq_star0 hq0 (by rwa [abs_of_nonneg hx.1])
  have hsinq : sinPQ 2 q ((2 : ℝ) ^ (2 / q) * x) ^ q =
      4 * sinPQ (conjExponent q) q x ^ q * cosPQ (conjExponent q) q x ^ conjExponent q := by
    rw [sinPQ_two_rpow_mul hq hx,
      mul_rpow (mul_nonneg (rpow_nonneg zero_le_two _) hs0) (rpow_nonneg hc0.le _),
      mul_rpow (rpow_nonneg zero_le_two _) hs0, two_rpow_mul_rpow hq0.ne',
      ← rpow_mul hc0.le, hq'.symm.sub_one_mul_conj]
  have hsq : cosPQ 2 q ((2 : ℝ) ^ (2 / q) * x) ^ (2 : ℝ) =
      (cosPQ (conjExponent q) q x ^ conjExponent q - sinPQ (conjExponent q) q x ^ q) ^ (2 : ℝ) := by
    rw [rpow_two] at hpyth2
    calc cosPQ 2 q ((2 : ℝ) ^ (2 / q) * x) ^ (2 : ℝ)
        = cosPQ 2 q ((2 : ℝ) ^ (2 / q) * x) ^ 2 := rpow_two _
      _ = 1 - 4 * sinPQ (conjExponent q) q x ^ q * cosPQ (conjExponent q) q x ^ conjExponent q := by
          linarith
      _ = (cosPQ (conjExponent q) q x ^ conjExponent q + sinPQ (conjExponent q) q x ^ q) ^ 2 -
            4 * sinPQ (conjExponent q) q x ^ q * cosPQ (conjExponent q) q x ^ conjExponent q := by
          rw [hpyth_star, one_pow]
      _ = (cosPQ (conjExponent q) q x ^ conjExponent q - sinPQ (conjExponent q) q x ^ q) ^ 2 := by
          ring
      _ = (cosPQ (conjExponent q) q x ^ conjExponent q - sinPQ (conjExponent q) q x ^ q) ^
            (2 : ℝ) := (rpow_two _).symm
  have hlt := sinPQ_conjExponent_rpow_lt_half hq hx.1 hx.2
  exact (rpow_left_inj hcos_pos.le (by linarith [hlt.1, hlt.2]) two_ne_zero).mp hsq

private lemma div_two_rpow_mem_Ico {q x : ℝ} (hq : 1 < q)
    (hx : x ∈ Ico (0 : ℝ) (piPQFinite 2 q / 2)) :
    x / (2 : ℝ) ^ (2 / q) ∈ Ico (0 : ℝ) (piPQFinite (conjExponent q) q / 4) := by
  have hpow : (0 : ℝ) < (2 : ℝ) ^ (2 / q) := rpow_pos_of_pos two_pos _
  refine ⟨div_nonneg hx.1 hpow.le, ?_⟩
  rw [← piPQFinite_two_div_eq hq, rpow_add_one two_ne_zero, div_lt_iff₀ hpow]
  calc x = x * 1 := (mul_one x).symm
    _ < (piPQFinite 2 q / 2) * 1 := by linarith [hx.2]
    _ = piPQFinite 2 q / ((2 : ℝ) ^ (2 / q) * 2) * (2 : ℝ) ^ (2 / q) := by field_simp [hpow.ne']

/-- Inverted quarter-period sine identity:
`sinPQ (conjExponent q) q (x / 2 ^ (2 / q)) ^ q = (1 - cosPQ 2 q x) / 2` for `1 < q` and
`x ∈ [0, piPQFinite 2 q / 2)`. -/
theorem sinPQ_conjExponent_div_two_rpow_rpow {q x : ℝ} (hq : 1 < q)
    (hx : x ∈ Ico (0 : ℝ) (piPQFinite 2 q / 2)) :
    sinPQ (conjExponent q) q (x / (2 : ℝ) ^ (2 / q)) ^ q = (1 - cosPQ 2 q x) / 2 := by
  have hpow : (0 : ℝ) < (2 : ℝ) ^ (2 / q) := rpow_pos_of_pos two_pos _
  have hy_mem := div_two_rpow_mem_Ico hq hx
  have hcos := cosPQ_two_rpow_mul hq hy_mem
  rw [mul_div_cancel₀ x hpow.ne'] at hcos
  linarith [sinPQ_conjExponent_rpow_add_cosPQ_rpow hq hy_mem]

/-- Inverted quarter-period cosine identity:
`cosPQ (conjExponent q) q (x / 2 ^ (2 / q)) ^ conjExponent q = (1 + cosPQ 2 q x) / 2` for
`1 < q` and `x ∈ [0, piPQFinite 2 q / 2)`. -/
theorem cosPQ_conjExponent_div_two_rpow_rpow {q x : ℝ} (hq : 1 < q)
    (hx : x ∈ Ico (0 : ℝ) (piPQFinite 2 q / 2)) :
    cosPQ (conjExponent q) q (x / (2 : ℝ) ^ (2 / q)) ^ conjExponent q = (1 + cosPQ 2 q x) / 2 := by
  have hpow : (0 : ℝ) < (2 : ℝ) ^ (2 / q) := rpow_pos_of_pos two_pos _
  have hy_mem := div_two_rpow_mem_Ico hq hx
  have hcos := cosPQ_two_rpow_mul hq hy_mem
  rw [mul_div_cancel₀ x hpow.ne'] at hcos
  linarith [sinPQ_conjExponent_rpow_add_cosPQ_rpow hq hy_mem]

end GeneralizedTrig

end
