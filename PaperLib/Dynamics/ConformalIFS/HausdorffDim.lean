module

public import PaperLib.Dynamics.ConformalIFS.Pressure

import PaperLib.MeasureTheory.Geometric.PointwiseFrostman

/-!
# Hausdorff Dimension Formula for Conformal IFS

This module proves the Mauldin–Urbański Bowen-type Hausdorff dimension formula for countable
conformal iterated function systems (CIFSs) on finite-dimensional real inner product spaces,
Moran's dimension equation for similarity CIFSs, and middle-thirds Cantor witnesses.

## Main declarations

- `Dynamics.IsConformalIFS.dimH_limitSet_eq_sInf_cifsPressure_le_zero`: Mauldin–Urbański
  Theorem 3.15 (`dimH h.limitSet = inf { t ≥ 0 : P(t) ≤ 0 }`).
- `Dynamics.IsConformalIFS.cifsFinitenessParam_le_dimH`: finiteness parameter bound
  `cifsFinitenessParam S V ≤ dimH h.limitSet`.
- `Dynamics.IsConformalIFS.cifsPressure_dimH_le_zero`: pressure at `dimH` is nonpositive.
- `Dynamics.IsConformalIFS.cifsPressure_eq_zero_of_lt_dimH`: pressure vanishes at `dimH` whenever
  `cifsFinitenessParam S V < dimH h.limitSet`.
- `Dynamics.IsConformalIFS.dimH_limitSet_eq_of_similarity_tsum_eq_one`: Moran's equation for
  similarity CIFSs.
- `Dynamics.dimH_cantor_limitSet_eq`, `Dynamics.dimH_cantor_limitSet_lt_one`: exact dimension and
  strict-inequality non-vacuity witnesses for the middle-thirds Cantor CIFS.

## References

* Jiangtao Li, *Rational deformations of the set of multiple zeta-star values*, arXiv:2309.10259
  (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Set Filter Metric MeasureTheory
open scoped ENNReal NNReal Topology

namespace Dynamics

/-! ### Section 1: Private Pressure and Summability Helpers -/

section PressureHelpers

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {ι : Type*}
  {S : ι → E → E} {V : Set E}

private lemma summable_rpow_of_cifsPressureSum_lt_top {n : ℕ} {s : ℝ}
    (hs : cifsPressureSum S V n s < ⊤) :
    Summable fun w : {w : Word ι // w.length = n} ↦ derivSupNorm S V w.val ^ s := by
  let f : {w : Word ι // w.length = n} → ℝ≥0 :=
    fun w ↦ ⟨derivSupNorm S V w.val ^ s, Real.rpow_nonneg (derivSupNorm_nonneg _ _ _) s⟩
  have hcoe : (∑' w, (f w : ℝ≥0∞)) ≠ ∞ := by
    rw [show (fun w ↦ (f w : ℝ≥0∞)) = _ from funext fun w ↦
      (ENNReal.ofReal_eq_coe_nnreal (Real.rpow_nonneg (derivSupNorm_nonneg _ _ _) s)).symm]
    exact hs.ne
  exact NNReal.summable_coe.mpr (ENNReal.tsum_coe_ne_top_iff_summable.mp hcoe)

private lemma toReal_cifsPressureSum_eq_tsum {n : ℕ} {s : ℝ}
    (hsum : Summable fun w : {w : Word ι // w.length = n} ↦ derivSupNorm S V w.val ^ s) :
    (cifsPressureSum S V n s).toReal =
      ∑' w : {w : Word ι // w.length = n}, derivSupNorm S V w.val ^ s := by
  rw [cifsPressureSum_def, ← ENNReal.ofReal_tsum_of_nonneg
    (fun w ↦ Real.rpow_nonneg (derivSupNorm_nonneg _ _ _) s) hsum,
    ENNReal.toReal_ofReal (tsum_nonneg fun w ↦ Real.rpow_nonneg (derivSupNorm_nonneg _ _ _) s)]

end PressureHelpers

section MauldinUrbanskiDimH

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {ι : Type*} {S : ι → E → E} {X V : Set E}

private lemma derivSupNorm_le_one (h : IsConformalIFS S X V) (w : Word ι) :
    derivSupNorm S V w ≤ 1 := by
  obtain ⟨ξ, hξ, hξ_lt⟩ := h.contraction_lt_one
  exact (h.derivSupNorm_le_pow hξ.1.le (fun i y hy ↦ (hξ_lt i y hy).le) w).trans
    (pow_le_one₀ hξ.1.le hξ.2.le)

private lemma summable_rpow_of_le [Nontrivial E] (h : IsConformalIFS S X V) {n : ℕ}
    {t₁ t₂ : ℝ} (ht : t₁ ≤ t₂)
    (hs : Summable fun w : {w : Word ι // w.length = n} ↦ derivSupNorm S V w.val ^ t₁) :
    Summable fun w : {w : Word ι // w.length = n} ↦ derivSupNorm S V w.val ^ t₂ :=
  hs.of_nonneg_of_le (fun _ ↦ Real.rpow_nonneg (derivSupNorm_nonneg _ _ _) t₂) fun w ↦
    Real.rpow_le_rpow_of_exponent_ge (h.derivSupNorm_pos w.val) (derivSupNorm_le_one h w.val) ht

private lemma exists_tendsto_log_div_pos [Nontrivial E] (h : IsConformalIFS S X V)
    {t : ℝ} (h1lt : cifsPressureSum S V 1 t < ⊤) (hP : 0 < cifsPressure S V t) :
    ∃ L : ℝ, 0 < L ∧ Tendsto
      (fun n : ℕ ↦ Real.log (cifsPressureSum S V n t).toReal / (n : ℝ)) atTop (𝓝 L) := by
  have hlt_top := (h.cifsPressure_lt_top_iff_cifsPressureSum_one_lt_top t).mpr h1lt
  have hne_bot : cifsPressure S V t ≠ ⊥ := (EReal.bot_lt_coe 0 |>.trans hP).ne'
  have htend := h.tendsto_cifsPressure t
  lift cifsPressure S V t to ℝ using ⟨hlt_top.ne, hne_bot⟩ with L hL_eq
  refine ⟨L, EReal.coe_lt_coe_iff.mp hP, EReal.tendsto_coe.mp (htend.congr' ?_)⟩
  filter_upwards [eventually_ge_atTop 1] with n _
  simp [(h.cifsPressureSum_pos n t).ne', (h.cifsPressureSum_lt_top_of_one_lt_top h1lt n).ne]

private lemma cifsPressure_ge_of_bdp [Nontrivial E] (h : IsConformalIFS S X V)
    {K : ℝ} (hK : 0 < K)
    (hbdp : ∀ w : Word ι, ∀ x ∈ V, ∀ y ∈ V,
      ‖fderiv ℝ (wordMap S w) y‖ ≤ K * ‖fderiv ℝ (wordMap S w) x‖)
    {t : ℝ} (ht : 0 ≤ t) (h1 : cifsPressureSum S V 1 t < ⊤) {n : ℕ} (hn : 1 ≤ n) :
    ((Real.log (K ^ (-t)) / (n : ℝ) +
        Real.log (cifsPressureSum S V n t).toReal / (n : ℝ) : ℝ) : EReal) ≤
      cifsPressure S V t := by
  have hfin : ∀ k, cifsPressureSum S V k t ≠ ⊤ :=
    fun k ↦ (h.cifsPressureSum_lt_top_of_one_lt_top h1 k).ne
  have hpos : ∀ k, 0 < (cifsPressureSum S V k t).toReal :=
    fun k ↦ ENNReal.toReal_pos (h.cifsPressureSum_pos k t).ne' (hfin k)
  have hkn : ∀ k : ℕ, 1 ≤ k →
      ENNReal.ofReal ((K ^ (-t)) ^ (k - 1)) * (cifsPressureSum S V n t) ^ k ≤
        cifsPressureSum S V (k * n) t := fun k hk ↦ by
    obtain ⟨m, rfl⟩ : ∃ m : ℕ, k = m + 1 := ⟨k - 1, by omega⟩
    induction m with
    | zero => simp
    | succ m ih =>
      have hih := ih (by omega); simp only [Nat.add_sub_cancel] at hih ⊢
      rw [show ENNReal.ofReal ((K ^ (-t)) ^ (m + 1)) * cifsPressureSum S V n t ^ (m + 1 + 1) =
          ENNReal.ofReal (K ^ (-t)) * ((ENNReal.ofReal ((K ^ (-t)) ^ m) *
            cifsPressureSum S V n t ^ (m + 1)) * cifsPressureSum S V n t) by
        rw [pow_succ' (K ^ (-t)), pow_succ _ (m + 1),
          ENNReal.ofReal_mul (Real.rpow_nonneg hK.le (-t))]; ring]
      exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hih zero_le) zero_le).trans
        (by simpa [Nat.succ_mul] using h.le_cifsPressureSum_add hK hbdp ((m + 1) * n) n ht)
  have hsub := (h.tendsto_cifsPressure t).comp (tendsto_atTop_atTop_of_monotone
    (fun _ _ hij ↦ Nat.mul_le_mul_right n hij) fun b ↦ ⟨b, Nat.le_mul_of_pos_right b hn⟩)
  have hle_k : ∀ᶠ k : ℕ in atTop,
      (((((k - 1 : ℕ) : ℝ) / ((k : ℝ) * (n : ℝ)) * Real.log (K ^ (-t)) +
          Real.log (cifsPressureSum S V n t).toReal / (n : ℝ) : ℝ)) : EReal) ≤
        if cifsPressureSum S V (k * n) t = ⊤ then (⊤ : EReal)
        else if cifsPressureSum S V (k * n) t = 0 then (⊥ : EReal)
        else ((Real.log (cifsPressureSum S V (k * n) t).toReal /
          ((k * n : ℕ) : ℝ) : ℝ) : EReal) := by
    filter_upwards [eventually_ge_atTop 1] with k hk
    simp only [(h.cifsPressureSum_pos (k * n) t).ne', hfin (k * n), ↓reduceIte,
      EReal.coe_le_coe_iff]
    have htr : (K ^ (-t)) ^ (k - 1) * (cifsPressureSum S V n t).toReal ^ k ≤
        (cifsPressureSum S V (k * n) t).toReal := by
      have h1' := ENNReal.toReal_mono (hfin (k * n)) (hkn k hk)
      rwa [ENNReal.toReal_mul, ENNReal.toReal_pow,
        ENNReal.toReal_ofReal (pow_nonneg (Real.rpow_nonneg hK.le (-t)) _)] at h1'
    have hlog := Real.log_le_log
      (mul_pos (pow_pos (Real.rpow_pos_of_pos hK (-t)) _) (pow_pos (hpos n) k)) htr
    rw [Real.log_mul (pow_pos (Real.rpow_pos_of_pos hK (-t)) _).ne' (pow_pos (hpos n) k).ne',
      Real.log_pow, Real.log_pow, le_div_iff₀ (Nat.cast_pos.mpr (Nat.mul_pos hk hn))] at *
    have hmul_eq : (((k - 1 : ℕ) : ℝ) / ((k : ℝ) * (n : ℝ)) * Real.log (K ^ (-t)) +
        Real.log (cifsPressureSum S V n t).toReal / (n : ℝ)) * ((k * n : ℕ) : ℝ) =
        ↑(k - 1) * Real.log (K ^ (-t)) + ↑k * Real.log (cifsPressureSum S V n t).toReal := by
      push_cast; field_simp [(Nat.cast_ne_zero.mpr (by omega) : (k : ℝ) ≠ 0),
        (Nat.cast_ne_zero.mpr (by omega) : (n : ℝ) ≠ 0)]
    linarith
  have hratio : Tendsto (fun k : ℕ ↦ ((k - 1 : ℕ) : ℝ) / (k : ℝ)) atTop (𝓝 1) := by
    have ht1 : Tendsto (fun k : ℕ ↦ 1 - (1 : ℝ) / (k : ℝ)) atTop (𝓝 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub
        ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop tendsto_natCast_atTop_atTop)
    exact ht1.congr' (by filter_upwards [eventually_ge_atTop 1] with k hk
                         rw [Nat.cast_sub hk, Nat.cast_one, sub_div,
                           div_self (Nat.cast_ne_zero.mpr (by omega))])
  exact le_of_tendsto_of_tendsto (continuous_coe_real_ereal.continuousAt.tendsto.comp (by
    simpa [div_div, div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using
      ((hratio.div_const (n : ℝ)).mul_const (Real.log (K ^ (-t)))).add
        (tendsto_const_nhds (x := Real.log (cifsPressureSum S V n t).toReal / (n : ℝ)))))
    hsub hle_k

/-! ### Section 2: Mauldin–Urbański Theorem 3.15 (`dimH h.limitSet`) -/

private lemma continuousOn_tsum_rpow [Nontrivial E] (h : IsConformalIFS S X V)
    {n : ℕ} {t₀ : ℝ}
    (hsum : Summable fun w : {w : Word ι // w.length = n} ↦ derivSupNorm S V w.val ^ t₀) :
    ContinuousOn (fun r : ℝ ↦ ∑' w : {w : Word ι // w.length = n}, derivSupNorm S V w.val ^ r)
      (Ici t₀) := by
  refine continuousOn_tsum (fun w ↦ (Real.continuous_const_rpow
    (h.derivSupNorm_pos w.val).ne').continuousOn) hsum fun w r hr ↦ ?_
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (derivSupNorm_nonneg _ _ _) r)]
  exact Real.rpow_le_rpow_of_exponent_ge (h.derivSupNorm_pos w.val) (derivSupNorm_le_one h w.val) hr

private lemma dimH_limitSet_le_of_cifsPressure_le_zero [Nontrivial E] (h : IsConformalIFS S X V)
    {t : ℝ≥0} (ht : cifsPressure S V t ≤ 0) : dimH h.limitSet ≤ (t : ℝ≥0∞) := by
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
  let t' : ℝ≥0 := t + ε
  have hPt'_neg : cifsPressure S V t' < 0 :=
    (h.cifsPressure_strictAnti_of_lt_top (by simp [t', NNReal.coe_pos.mpr hε] : (t : ℝ) < t')
      (ht.trans_lt (EReal.coe_lt_top 0))).trans_le ht
  have hsum_lt := h.tsum_cifsPressureSum_lt_top_of_pressure_lt_zero hPt'_neg
  have hfin : ∀ n, cifsPressureSum S V n t' ≠ ⊤ := fun n ↦
    ((le_tsum (fun k : ℕ ↦ cifsPressureSum S V k t') n).trans_lt hsum_lt).ne
  have htend0 : Tendsto (fun n : ℕ ↦ cifsPressureSum S V n t') atTop (𝓝 0) := by
    have hnn : Summable fun n : ℕ ↦ (cifsPressureSum S V n t').toNNReal :=
      ENNReal.tsum_coe_ne_top_iff_summable.mp
        (by simp_rw [fun n ↦ ENNReal.coe_toNNReal (hfin n)]; exact hsum_lt.ne)
    have h0 := (ENNReal.continuous_ofReal.tendsto 0).comp
      (NNReal.summable_coe.mpr hnn).tendsto_atTop_zero
    rw [ENNReal.ofReal_zero] at h0
    exact h0.congr fun n ↦ by simp [ENNReal.ofReal_coe_nnreal, ENNReal.coe_toNNReal (hfin n)]
  have _ : Countable ι := h.countable_index
  obtain ⟨C_d, _, ξ, hξI, hdiam_pow⟩ := h.exists_diam_wordMap_le_pow
  obtain ⟨D₁, hD₁, hdiam_X⟩ := h.exists_diam_image_X_bounds
  have hD₁p := zero_lt_one.trans_le hD₁
  have h0 : Tendsto (fun n : ℕ ↦ C_d * ξ ^ n) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := C_d)).mul
      (tendsto_pow_atTop_nhds_zero_of_lt_one hξI.1.le hξI.2)
  have hr_n : Tendsto (fun n : ℕ ↦ ENNReal.ofReal (C_d * ξ ^ n)) atTop (𝓝 0) := by
    simpa [Function.comp_def, ENNReal.ofReal_zero] using
      (ENNReal.continuous_ofReal.tendsto 0).comp h0
  let cov : ∀ n : ℕ, {w : Word ι // w.length = n} → Set E := fun _ w ↦ wordMap S w.val '' X
  have hμH_le := MeasureTheory.Measure.hausdorffMeasure_le_liminf_tsum (t' : ℝ) h.limitSet
    (fun n ↦ ENNReal.ofReal (C_d * ξ ^ n)) hr_n cov (Eventually.of_forall fun n w ↦ by
      rw [← ENNReal.ofReal_toReal (h.isCompact_wordMap_image_X w.val).isBounded.ediam_ne_top]
      exact ENNReal.ofReal_le_ofReal (by have hdp := hdiam_pow w.val; rwa [w.property] at hdp))
    (Eventually.of_forall fun n x hx ↦ by
      rw [IsConformalIFS.limitSet_def] at hx; obtain ⟨ω, rfl⟩ := hx
      exact mem_iUnion.mpr
        ⟨⟨seqRestrict ω n, length_seqRestrict ω n⟩, h.codingMap_mem_wordMap_image ω n⟩)
  have hsum_le : ∀ n : ℕ,
      ∑' w : {w : Word ι // w.length = n}, ediam (cov n w) ^ (t' : ℝ) ≤
        ENNReal.ofReal (D₁ ^ (t' : ℝ)) * cifsPressureSum S V n t' := fun n ↦ by
    rw [cifsPressureSum_def, ← ENNReal.tsum_mul_left]; refine tsum_le_tsum fun w ↦ ?_
    rw [← ENNReal.ofReal_toReal (h.isCompact_wordMap_image_X w.val).isBounded.ediam_ne_top]
    refine (ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal (hdiam_X w.val).2)
      t'.coe_nonneg).trans_eq ?_
    rw [ENNReal.ofReal_rpow_of_nonneg (mul_nonneg hD₁p.le (derivSupNorm_nonneg _ _ _))
      t'.coe_nonneg, Real.mul_rpow hD₁p.le (derivSupNorm_nonneg _ _ _),
      ENNReal.ofReal_mul (Real.rpow_nonneg hD₁p.le _)]
  have htend_rhs : Tendsto (fun n : ℕ ↦
      ENNReal.ofReal (D₁ ^ (t' : ℝ)) * cifsPressureSum S V n t') atTop (𝓝 0) := by
    simpa [mul_zero] using ENNReal.Tendsto.const_mul htend0 (Or.inr ENNReal.ofReal_ne_top)
  have hμH0 : μH[(t' : ℝ)] h.limitSet = 0 := nonpos_iff_eq_zero.mp (hμH_le.trans_eq
    (nonpos_iff_eq_zero.mp ((Filter.liminf_le_liminf
      (Eventually.of_forall hsum_le)).trans_eq htend_rhs.liminf_eq)))
  calc dimH h.limitSet ≤ (t' : ℝ≥0∞) := dimH_le_of_hausdorffMeasure_ne_top (by simp [hμH0])
    _ = (t : ℝ≥0∞) + (ε : ℝ≥0∞) := by simp [t']

section LowerBoundHelpers

section FlatBlock

variable {ι : Type*} {N : ℕ} (W : Finset {w : Word ι // w.length = N})

private def flatBlock (b : Word W) : Word ι := b.flatMap fun a ↦ a.val.val

private lemma flatBlock_cons (a : W) (b : Word W) :
    flatBlock W (a :: b) = a.val.val ++ flatBlock W b := rfl

private lemma length_flatBlock (b : Word W) : (flatBlock W b).length = b.length * N := by
  induction b with
  | nil => simp [flatBlock]
  | cons a u ih =>
    rw [flatBlock_cons, List.length_append, List.length_cons, a.val.property, ih]; ring

private lemma getElem_flatBlock (b : Word W) {q r : ℕ} (hq : q < b.length) (hr : r < N) :
    (flatBlock W b)[q * N + r]'(by rw [length_flatBlock]; nlinarith) =
      (b[q]'hq).val.val[r]'((b[q]'hq).val.property.symm ▸ hr) := by
  induction b generalizing q with
  | nil => simp at hq
  | cons a u ih => cases q with
    | zero =>
      simp only [flatBlock_cons, Nat.zero_mul, Nat.zero_add, List.getElem_cons_zero]
      exact List.getElem_append_left (by rw [a.val.property]; exact hr)
    | succ q' =>
      have hlen := a.val.property; simp only [flatBlock_cons, List.getElem_cons_succ]
      rw [List.getElem_append_right (by rw [hlen, Nat.succ_mul]; omega)]
      convert ih (Nat.lt_of_succ_lt_succ hq) using 2; rw [hlen, Nat.succ_mul]; omega

private lemma flatBlock_isPrefix_iff (hN : 0 < N) (b₁ b₂ : Word W) :
    flatBlock W b₁ <+: flatBlock W b₂ ↔ b₁ <+: b₂ := by
  constructor
  · induction b₁ generalizing b₂ with
    | nil => intro _; exact List.nil_prefix
    | cons a₁ u₁ ih =>
      intro hp; cases b₂ with
      | nil => have hlen := hp.length_le; simp [length_flatBlock, Nat.succ_mul] at hlen; omega
      | cons a₂ u₂ =>
        rcases hp with ⟨t, ht⟩; rw [flatBlock_cons, flatBlock_cons, List.append_assoc] at ht
        obtain ⟨ha_eq, hu_eq⟩ := List.append_inj ht (by rw [a₁.val.property, a₂.val.property])
        have ha : a₁ = a₂ := Subtype.ext (Subtype.ext ha_eq); subst ha
        exact List.cons_prefix_cons.mpr ⟨rfl, ih u₂ ⟨t, hu_eq⟩⟩
  · rintro ⟨t, rfl⟩; simp [flatBlock, List.flatMap_append, List.prefix_append]

private lemma flatBlock_injective (hN : 0 < N) : Function.Injective (flatBlock W) :=
  fun b₁ b₂ h ↦
    ((flatBlock_isPrefix_iff W hN b₁ b₂).mp (h ▸ List.prefix_refl _)).eq_of_length_le
      ((flatBlock_isPrefix_iff W hN b₂ b₁).mp (h ▸ List.prefix_refl _)).length_le

end FlatBlock

private lemma getElem_seqRestrict {α : Type*} (f : ℕ → α) (m j : ℕ) (hj : j < m) :
    (seqRestrict f m)[j]'((length_seqRestrict f m).symm ▸ hj) = f j := by
  induction m generalizing f j with
  | zero => exact (Nat.not_lt_zero j hj).elim
  | succ m ih => cases j with
    | zero => rfl
    | succ j' =>
      simpa [seqRestrict_succ, seqShift_apply] using ih (seqShift f) j' (Nat.lt_of_succ_lt_succ hj)

private lemma wordProd_div_const {α : Type*} (f : α → ℝ) (c : ℝ) (b : Word α) :
    wordProd (fun a ↦ f a / c) b = wordProd f b / c ^ b.length := by
  induction b with
  | nil => simp [wordProd_nil]
  | cons a u ih =>
    rw [wordProd_cons, wordProd_cons, List.length_cons, pow_succ', ih, div_mul_div_comm]

private lemma wordProd_rpow_nonneg {α : Type*} (f : α → ℝ) (hf : ∀ a, 0 ≤ f a) (t : ℝ)
    (b : Word α) : wordProd f b ^ t = wordProd (fun a ↦ f a ^ t) b := by
  induction b with
  | nil => simp [wordProd_nil]
  | cons a u ih =>
    rw [wordProd_cons, wordProd_cons, Real.mul_rpow (hf a) (wordProd_nonneg hf u), ih]

private lemma wordProd_derivSupNorm_le_flatBlock [Nontrivial E] (h : IsConformalIFS S X V)
    {K : ℝ} (hK : 1 ≤ K) (hbdp : ∀ w : Word ι, ∀ x ∈ V, ∀ y ∈ V,
      ‖fderiv ℝ (wordMap S w) y‖ ≤ K * ‖fderiv ℝ (wordMap S w) x‖)
    {N : ℕ} (W : Finset {w : Word ι // w.length = N}) (b : Word W) :
    (K⁻¹) ^ b.length * wordProd (fun a : W ↦ derivSupNorm S V a.val.val) b ≤
      derivSupNorm S V (flatBlock W b) := by
  have hKpos := zero_lt_one.trans_le hK
  induction b with
  | nil => simp [flatBlock, derivSupNorm_nil S h.nonempty_V, wordProd_nil]
  | cons a u ih =>
    rw [flatBlock_cons, List.length_cons, pow_succ', wordProd_cons]
    calc (K⁻¹ * (K⁻¹) ^ u.length) *
          (derivSupNorm S V a.val.val * wordProd (fun a : W ↦ derivSupNorm S V a.val.val) u)
        = K⁻¹ * derivSupNorm S V a.val.val *
            ((K⁻¹) ^ u.length * wordProd (fun a : W ↦ derivSupNorm S V a.val.val) u) := by ring
      _ ≤ K⁻¹ * derivSupNorm S V a.val.val * derivSupNorm S V (flatBlock W u) := by
          have := derivSupNorm_nonneg S V a.val.val; gcongr
      _ ≤ derivSupNorm S V (a.val.val ++ flatBlock W u) :=
          h.le_derivSupNorm_append hKpos hbdp a.val.val (flatBlock W u)

private lemma wordProd_p_le_derivSupNorm_flatBlock [Nontrivial E] (h : IsConformalIFS S X V)
    {K SW t : ℝ} (hK : 1 ≤ K) (ht : 0 ≤ t) (hSW_gt : K ^ t < SW)
    (hbdp : ∀ w : Word ι, ∀ x ∈ V, ∀ y ∈ V,
      ‖fderiv ℝ (wordMap S w) y‖ ≤ K * ‖fderiv ℝ (wordMap S w) x‖)
    {N : ℕ} (W : Finset {w : Word ι // w.length = N}) (b : Word W) :
    wordProd (fun a : W ↦ derivSupNorm S V a.val.val ^ t / SW) b ≤
      derivSupNorm S V (flatBlock W b) ^ t := by
  have hKpos := zero_lt_one.trans_le hK; have hKt_pos := Real.rpow_pos_of_pos hKpos t
  rw [wordProd_div_const, ← wordProd_rpow_nonneg _ (fun a : W ↦ derivSupNorm_nonneg S V a.val.val),
    div_le_iff₀ (pow_pos (hKt_pos.trans hSW_gt) b.length), mul_comm _ (SW ^ b.length)]
  have hnn_k := pow_nonneg (inv_nonneg.mpr hKpos.le) b.length
  have hnn_w := wordProd_nonneg (fun x : W ↦ derivSupNorm_nonneg S V x.val.val) b
  have hr := Real.rpow_le_rpow (mul_nonneg hnn_k hnn_w)
    (wordProd_derivSupNorm_le_flatBlock h hK hbdp W b) ht
  rw [Real.mul_rpow hnn_k hnn_w] at hr
  have hKpow : ((K⁻¹) ^ b.length) ^ t = (K ^ (-t)) ^ b.length := by
    rw [← Real.rpow_natCast (K⁻¹) b.length, ← Real.rpow_mul (inv_nonneg.mpr hKpos.le),
      Real.inv_rpow hKpos.le, ← Real.rpow_neg hKpos.le, ← Real.rpow_natCast (K ^ (-t)) b.length,
      ← Real.rpow_mul hKpos.le]; congr 1; ring
  have hinv : (K ^ (-t)) ^ b.length * (K ^ t) ^ b.length = 1 := by
    rw [← mul_pow, Real.rpow_neg hKpos.le, inv_mul_cancel₀ hKt_pos.ne', one_pow]
  have hr' := mul_le_mul_of_nonneg_left (hKpow ▸ hr) (pow_nonneg hKt_pos.le b.length)
  rw [← mul_assoc, mul_comm ((K ^ t) ^ b.length), hinv, one_mul] at hr'
  exact hr'.trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hKt_pos.le hSW_gt.le b.length)
    (Real.rpow_nonneg (derivSupNorm_nonneg S V _) t))

private lemma exists_block_finset_gt [Nontrivial E] (h : IsConformalIFS S X V)
    {K t : ℝ} (hK : 0 < K) (hP : 0 < cifsPressure S V t) :
    ∃ (N : ℕ) (W : Finset {w : Word ι // w.length = N}),
      1 ≤ N ∧ W.Nonempty ∧ K ^ t < ∑ w ∈ W, derivSupNorm S V w.val ^ t := by
  have hKt_pos := Real.rpow_pos_of_pos hK t
  have extract : ∀ {N : ℕ}, 1 ≤ N → ENNReal.ofReal (K ^ t) < cifsPressureSum S V N t →
      ∃ (N' : ℕ) (W : Finset {w : Word ι // w.length = N'}), 1 ≤ N' ∧ W.Nonempty ∧
        K ^ t < ∑ w ∈ W, derivSupNorm S V w.val ^ t := fun hN hlt ↦ by
    rw [cifsPressureSum_def, tsum_eq_iSup_sum] at hlt; obtain ⟨W, hW⟩ := lt_iSup_iff.mp hlt
    rw [← ENNReal.ofReal_sum_of_nonneg
      (fun w _ ↦ Real.rpow_nonneg (derivSupNorm_nonneg _ _ _) t)] at hW
    have hW_gt := (ENNReal.ofReal_lt_ofReal_iff_of_nonneg hKt_pos.le).mp hW
    have hWne : W.Nonempty := by
      by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty.mp hemp, Finset.sum_empty] at hW_gt
      linarith
    exact ⟨_, W, hN, hWne, hW_gt⟩
  by_cases h1 : cifsPressureSum S V 1 t = ⊤
  · exact extract le_rfl (h1 ▸ ENNReal.ofReal_lt_top)
  · have h1lt := lt_top_iff_ne_top.mpr h1
    obtain ⟨L, hL0, hL⟩ := exists_tendsto_log_div_pos h h1lt hP
    have hdiff : Tendsto (fun n : ℕ ↦ Real.log (cifsPressureSum S V n t).toReal / (n : ℝ) -
        Real.log (K ^ t) / (n : ℝ)) atTop (𝓝 L) := by
      simpa using hL.sub (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
    obtain ⟨N, hN_gt, hN1⟩ :=
      ((hdiff.eventually (lt_mem_nhds hL0)).and (eventually_ge_atTop 1)).exists
    have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN1
    have hlog_gt : Real.log (K ^ t) < Real.log (cifsPressureSum S V N t).toReal := by
      have := mul_pos hN_pos hN_gt
      have hsub' : (N : ℝ) * (Real.log (cifsPressureSum S V N t).toReal / (N : ℝ) -
          Real.log (K ^ t) / (N : ℝ)) = Real.log (cifsPressureSum S V N t).toReal -
          Real.log (K ^ t) := by field_simp [hN_pos.ne']
      linarith
    have htr_gt := (Real.log_lt_log_iff hKt_pos (ENNReal.toReal_pos (h.cifsPressureSum_pos N t).ne'
      (h.cifsPressureSum_lt_top_of_one_lt_top h1lt N).ne)).mp hlog_gt
    exact extract hN1 (by
      rw [← ENNReal.ofReal_toReal (h.cifsPressureSum_lt_top_of_one_lt_top h1lt N).ne]
      exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg hKt_pos.le).mpr htr_gt)

end LowerBoundHelpers

private lemma ofReal_le_dimH_limitSet_of_cifsPressure_pos [Nontrivial E]
    (h : IsConformalIFS S X V) {t : ℝ} (ht : 0 < t) (hP : 0 < cifsPressure S V t) :
    ENNReal.ofReal t ≤ dimH h.limitSet := by
  classical
  obtain ⟨K, hK1, hbdp⟩ := h.bdp; have hK := zero_lt_one.trans_le hK1
  obtain ⟨N, W, hN1, hWne, hSW_gt⟩ := exists_block_finset_gt h hK hP
  let SW : ℝ := ∑ w ∈ W, derivSupNorm S V w.val ^ t
  have hSW_pos := (Real.rpow_pos_of_pos hK t).trans hSW_gt
  let A := ↥W; have _ : Nonempty A := hWne.to_subtype
  let _ : TopologicalSpace A := ⊥; have _ : DiscreteTopology A := ⟨rfl⟩
  let _ : MeasurableSpace A := ⊤; have _ : DiscreteMeasurableSpace A := ⟨fun _ ↦ trivial⟩
  let _ : TopologicalSpace ι := ⊥; have _ : DiscreteTopology ι := ⟨rfl⟩
  let p : A → ℝ := fun a ↦ derivSupNorm S V a.val.val ^ t / SW
  have hp0 : ∀ a : A, 0 ≤ p a := fun a ↦
    div_nonneg (Real.rpow_nonneg (derivSupNorm_nonneg S V a.val.val) t) hSW_pos.le
  have hp1 : ∑ a : A, p a = 1 := by
    dsimp [p]; rw [← Finset.sum_div, Finset.sum_coe_sort W (fun w ↦ derivSupNorm S V w.val ^ t),
      div_self hSW_pos.ne']
  let ν : Measure (ℕ → A) := bernoulliSymMeasure p
  let unpack : (ℕ → A) → (ℕ → ι) := fun ω k ↦
    (ω (k / N)).val.val[k % N]'(by rw [(ω (k / N)).val.property]; exact Nat.mod_lt k hN1)
  have hunpack_cont : Continuous unpack := continuous_pi fun k ↦ by
    change Continuous ((fun a : A ↦
        a.val.val[k % N]'(by rw [a.val.property]; exact Nat.mod_lt k hN1)) ∘
      fun ω : ℕ → A ↦ ω (k / N))
    exact continuous_of_discreteTopology.comp (continuous_apply (k / N))
  let φ : (ℕ → A) → E := h.codingMap ∘ unpack
  have hφ_cont := h.continuous_codingMap.comp hunpack_cont; let μ : Measure E := ν.map φ
  have hν_prob : IsProbabilityMeasure ν := ⟨by
    simpa [wordProd_nil, show PiNat.wordCylinder ([] : Word A) = univ by ext; simp] using
      bernoulliSymMeasure_wordCylinder hp0 hp1 []⟩
  have hμ_limitSet : μ h.limitSet ≠ 0 := fun h0 ↦ one_ne_zero <| by
    have h1 : μ (range φ) = 1 := by
      rw [Measure.map_apply hφ_cont.measurable (isCompact_range hφ_cont).isClosed.measurableSet,
        preimage_range, measure_univ]
    exact h1 ▸ measure_mono_null (by rintro _ ⟨ω, rfl⟩; exact mem_range_self (unpack ω)) h0
  obtain ⟨D₁, hD₁, hdiam_X⟩ := h.exists_diam_image_X_bounds
  have hD₁p := zero_lt_one.trans_le hD₁
  obtain ⟨M, _, hoverlap⟩ := h.exists_bounded_overlap
  obtain ⟨C_d, _, ξ, hξI, hdiam_pow⟩ := h.exists_diam_wordMap_le_pow
  let c_min : ℝ :=
    W.attach.inf' (Finset.attach_nonempty_iff.mpr hWne) fun w ↦ derivSupNorm S V w.val.val
  have hc_min : 0 < c_min := (Finset.lt_inf'_iff _).mpr fun w _ ↦ h.derivSupNorm_pos w.val.val
  let c_scale : ℝ := min (1 / 2) (D₁⁻¹ * D₁⁻¹ * K⁻¹ * c_min / 2)
  have hc_scale_pos : 0 < c_scale := lt_min (by norm_num) (by positivity)
  let M_tot : ℕ := Nat.ceil ((1 + 2 / c_scale) ^ Module.finrank ℝ E * (M : ℝ))
  let C_final : ℝ := (M_tot : ℝ) * (D₁ / 2) ^ t + 1
  refine ofReal_le_dimH_of_eventually_measure_ball_le_mul hμ_limitSet fun z _ ↦
    ⟨C_final, by positivity, ?_⟩
  filter_upwards [Ioo_mem_nhdsGT h.diam_X_pos] with r ⟨hr0, _⟩
  let S_set : Set (Word A) :=
    {b : Word A | (ball z r ∩ (wordMap S (flatBlock W b) '' X)).Nonempty ∧
      diam (wordMap S (flatBlock W b) '' X) < r / 2 ∧
      (∀ b', b' <+: b → b' ≠ b →
        r / 2 ≤ diam (wordMap S (flatBlock W b') '' X)) ∧ b ≠ []}
  have hseq_eq : ∀ (ω : ℕ → A) (k : ℕ),
      seqRestrict (unpack ω) (k * N) = flatBlock W (seqRestrict ω k) := fun ω k ↦ by
    refine List.ext_getElem (by rw [length_seqRestrict, length_flatBlock, length_seqRestrict])
      fun j hj1 hj2 ↦ ?_
    have hj : j < k * N := by rwa [length_seqRestrict] at hj1
    rw [getElem_seqRestrict (unpack ω) (k * N) j hj]
    have hdiv := Nat.div_lt_of_lt_mul (by rwa [mul_comm] : j < N * k)
    have hmod := Nat.mod_lt j hN1
    have hget := getElem_flatBlock W (seqRestrict ω k) (by rwa [length_seqRestrict]) hmod
    have hget_rhs : (flatBlock W (seqRestrict ω k))[j]'hj2 =
        ((seqRestrict ω k)[j / N]'(by rwa [length_seqRestrict])).val.val[j % N]'(by
          rw [((seqRestrict ω k)[j / N]'(by rwa [length_seqRestrict])).val.property]
          exact hmod) := by
      convert hget using 2; rw [mul_comm, Nat.div_add_mod]
    rw [hget_rhs]; simp [unpack, getElem_seqRestrict ω k (j / N) hdiv]
  have hcov : φ ⁻¹' ball z r ⊆ ⋃ b ∈ S_set, PiNat.wordCylinder b := fun ω hω ↦ by
    have hex_m :
        ∃ m : ℕ, diam (wordMap S (flatBlock W (seqRestrict ω (m + 1))) '' X) < r / 2 := by
      have hp : Tendsto (fun m : ℕ ↦ C_d * ξ ^ ((m + 1) * N)) atTop (𝓝 0) := by
        simpa [mul_zero] using (tendsto_const_nhds (x := C_d)).mul
          ((tendsto_pow_atTop_nhds_zero_of_lt_one hξI.1.le hξI.2).comp
            (tendsto_atTop_atTop_of_monotone
              (fun _ _ hij ↦ Nat.mul_le_mul_right N (Nat.succ_le_succ hij))
              fun b ↦ ⟨b, (Nat.le_succ b).trans (Nat.le_mul_of_pos_right (b + 1) hN1)⟩))
      obtain ⟨m, hm⟩ := (hp.eventually (gt_mem_nhds (half_pos hr0))).exists
      exact ⟨m, (hdiam_pow _).trans_lt
        (by simpa [length_flatBlock, length_seqRestrict] using hm)⟩
    let k := Nat.find hex_m; let b := seqRestrict ω (k + 1)
    have hb_ne : b ≠ [] := fun h0 ↦ by simpa [b] using congrArg List.length h0
    have hb_nonempty : (ball z r ∩ (wordMap S (flatBlock W b) '' X)).Nonempty :=
      ⟨φ ω, hω, by
        change h.codingMap (unpack ω) ∈ wordMap S (flatBlock W (seqRestrict ω (k + 1))) '' X
        rw [← hseq_eq ω (k + 1)]
        exact h.codingMap_mem_wordMap_image (unpack ω) ((k + 1) * N)⟩
    have hb_pref :
        ∀ b', b' <+: b → b' ≠ b → r / 2 ≤ diam (wordMap S (flatBlock W b') '' X) := by
      intro b' hb' hne
      have hlen_lt : b'.length < k + 1 := by
        by_contra hge; push Not at hge
        exact hne (hb'.eq_of_length_le (by simpa [b, length_seqRestrict] using hge))
      rcases hb' with ⟨t, ht⟩
      have htr := wordTruncate_seqRestrict (ω := ω) (Nat.le_of_lt hlen_lt)
      rw [wordTruncate_def] at htr
      rw [(by rw [← ht, List.take_left] : b.take b'.length = b').symm.trans htr]
      cases hlen : b'.length with
      | zero =>
        simp only [seqRestrict_zero, flatBlock, List.flatMap_nil, wordMap_nil, image_id]; linarith
      | succ m => exact not_lt.mp (Nat.find_min hex_m (by omega))
    exact mem_biUnion ⟨hb_nonempty, Nat.find_spec hex_m, hb_pref, hb_ne⟩
      (PiNat.mem_wordCylinder_iff.mpr fun j hj ↦
        (getElem_seqRestrict ω (k + 1) j (by rwa [length_seqRestrict] at hj)).symm)
  have hpair_S : S_set.Pairwise fun b₁ b₂ ↦ ¬ b₁ <+: b₂ ∧ ¬ b₂ <+: b₁ :=
    fun _ hb₁ _ hb₂ hne ↦ ⟨fun hp ↦ by linarith [hb₁.2.1, hb₂.2.2.1 _ hp hne],
      fun hp ↦ by linarith [hb₂.2.1, hb₁.2.2.1 _ hp hne.symm]⟩
  have hdiam_low : ∀ b ∈ S_set, c_scale * r ≤ diam (wordMap S (flatBlock W b) '' X) := by
    intro b hb; rcases b.eq_nil_or_concat' with rfl | ⟨u, a, rfl⟩
    · exact absurd rfl hb.2.2.2
    have hu_diam := hb.2.2.1 u (List.prefix_append u [a]) fun h0 ↦ by
      simpa using congrArg List.length h0
    have hu_dsn : D₁⁻¹ * (r / 2) ≤ derivSupNorm S V (flatBlock W u) := by
      have h1 := hu_diam.trans (hdiam_X (flatBlock W u)).2
      rwa [← div_le_iff₀' hD₁p, div_eq_inv_mul] at h1
    have ha_ge : c_min ≤ derivSupNorm S V a.val.val :=
      Finset.inf'_le (fun w : {x // x ∈ W} ↦ derivSupNorm S V w.val.val) (Finset.mem_attach W a)
    have hdsn_b :
        K⁻¹ * (D₁⁻¹ * (r / 2)) * c_min ≤ derivSupNorm S V (flatBlock W (u ++ [a])) := by
      rw [show flatBlock W (u ++ [a]) = flatBlock W u ++ a.val.val by
        simp [flatBlock, List.flatMap_append]]
      exact (mul_le_mul (mul_le_mul_of_nonneg_left hu_dsn (inv_nonneg.mpr hK.le)) ha_ge hc_min.le
        (mul_nonneg (inv_nonneg.mpr hK.le) (derivSupNorm_nonneg _ _ _))).trans
        (h.le_derivSupNorm_append hK hbdp (flatBlock W u) a.val.val)
    exact ((mul_le_mul_of_nonneg_right (min_le_right _ _) hr0.le).trans_eq (by ring)).trans
      ((mul_le_mul_of_nonneg_left hdsn_b (inv_nonneg.mpr hD₁p.le)).trans
        (hdiam_X (flatBlock W (u ++ [a]))).1)
  have hfin_card : ∀ F : Finset (Word A), (F : Set (Word A)) ⊆ S_set → F.card ≤ M_tot := by
    intro F hFS
    let r_nn : ℝ≥0 := Real.toNNReal r; let ε_nn : ℝ≥0 := Real.toNNReal (c_scale * r)
    obtain ⟨C, _, hC_cov, hC_card⟩ := TauCeti.exists_finset_isCover_of_subset_closedBall
      (Real.toNNReal_pos.mpr (mul_pos hc_scale_pos hr0)).ne'
      (Subset.rfl : closedBall z r_nn ⊆ closedBall z r_nn)
    have hF_sub : F ⊆ C.biUnion fun c ↦ F.filter fun b ↦
        (ball c (2 * c_scale * r) ∩ (wordMap S (flatBlock W b) '' X)).Nonempty := fun b hb ↦ by
      obtain ⟨y, hy_ball, hy_im⟩ := (hFS hb).1
      obtain ⟨c, hcC, hyc⟩ := hC_cov (by
        rw [mem_closedBall, Real.coe_toNNReal r hr0.le]; exact (mem_ball.mp hy_ball).le)
      refine Finset.mem_biUnion.mpr ⟨c, hcC, Finset.mem_filter.mpr ⟨hb, y, ?_, hy_im⟩⟩
      rw [mem_ball]
      have hed := (ENNReal.toReal_le_toReal (edist_ne_top y c) ENNReal.coe_ne_top).mpr hyc
      rw [edist_dist, ENNReal.toReal_ofReal dist_nonneg, ENNReal.coe_toReal,
        Real.coe_toNNReal _ (mul_pos hc_scale_pos hr0).le] at hed
      linarith [mul_pos hc_scale_pos hr0]
    have hFc_le : ∀ c ∈ C, (F.filter fun b ↦
        (ball c (2 * c_scale * r) ∩ (wordMap S (flatBlock W b) '' X)).Nonempty).card ≤ M := by
      intro c _; let Fc := F.filter fun b ↦
        (ball c (2 * c_scale * r) ∩ (wordMap S (flatBlock W b) '' X)).Nonempty
      rw [← Finset.card_image_of_injective Fc (flatBlock_injective W hN1)]
      refine hoverlap c (by positivity : 0 < 2 * c_scale * r) (Fc.image (flatBlock W)) ?_ ?_
      · simp only [Finset.coe_image]; rintro _ ⟨b₁, hb₁, rfl⟩ _ ⟨b₂, hb₂, rfl⟩ hne
        rw [flatBlock_isPrefix_iff W hN1, flatBlock_isPrefix_iff W hN1]
        exact hpair_S (hFS (Finset.mem_filter.mp hb₁).1) (hFS (Finset.mem_filter.mp hb₂).1)
          fun h_eq ↦ hne (congrArg (flatBlock W) h_eq)
      · simp only [Finset.mem_image]; rintro _ ⟨b, hb, rfl⟩
        have hbF := Finset.mem_filter.mp hb
        exact ⟨hbF.2, by linarith [hdiam_low b (hFS hbF.1)]⟩
    rw [show (1 + 2 * (r_nn : ℝ) / (ε_nn : ℝ)) = 1 + 2 / c_scale by
      rw [Real.coe_toNNReal r hr0.le, Real.coe_toNNReal _ (mul_pos hc_scale_pos hr0).le]
      field_simp [hr0.ne', hc_scale_pos.ne']] at hC_card
    have h1 : F.card ≤ C.card * M :=
      (Finset.card_le_card hF_sub).trans (Finset.card_biUnion_le.trans
        ((Finset.sum_le_card_nsmul C _ M hFc_le).trans_eq (smul_eq_mul _ _)))
    exact_mod_cast ((show (F.card : ℝ) ≤ (C.card : ℝ) * (M : ℝ) by exact_mod_cast h1).trans
      (mul_le_mul_of_nonneg_right hC_card (Nat.cast_nonneg M))).trans (Nat.le_ceil _)
  have hS_fin : S_set.Finite := by
    by_contra hinf; obtain ⟨F, hFS, _⟩ := Set.Infinite.exists_subset_card_eq hinf (M_tot + 1)
    linarith [hfin_card F hFS]
  have hterm_le : ∀ b ∈ hS_fin.toFinset,
      ν (PiNat.wordCylinder b) ≤ ENNReal.ofReal ((D₁ / 2) ^ t * r ^ t) := fun b hb ↦ by
    have hdsn_le : derivSupNorm S V (flatBlock W b) ≤ D₁ * (r / 2) :=
      (div_le_iff₀' hD₁p).mp (by
        rw [div_eq_inv_mul]
        exact (hdiam_X (flatBlock W b)).1.trans (hS_fin.mem_toFinset.mp hb).2.1.le)
    have hpow_le : derivSupNorm S V (flatBlock W b) ^ t ≤ (D₁ / 2) ^ t * r ^ t :=
      (Real.rpow_le_rpow (derivSupNorm_nonneg _ _ _) hdsn_le ht.le).trans_eq (by
        rw [show D₁ * (r / 2) = (D₁ / 2) * r by ring, Real.mul_rpow (by positivity) hr0.le])
    rw [bernoulliSymMeasure_wordCylinder hp0 hp1 b]
    exact ENNReal.ofReal_le_ofReal
      ((wordProd_p_le_derivSupNorm_flatBlock h hK1 ht.le hSW_gt hbdp W b).trans hpow_le)
  calc μ (ball z r)
      = ν (φ ⁻¹' ball z r) := Measure.map_apply hφ_cont.measurable isOpen_ball.measurableSet
    _ ≤ ν (⋃ b ∈ hS_fin.toFinset, PiNat.wordCylinder b) :=
        measure_mono (hcov.trans fun ω hω ↦ by
          simp only [mem_iUnion, hS_fin.mem_toFinset] at hω ⊢; exact hω)
    _ ≤ ∑ b ∈ hS_fin.toFinset, ν (PiNat.wordCylinder b) := measure_biUnion_finset_le _ _
    _ ≤ ∑ _b ∈ hS_fin.toFinset, ENNReal.ofReal ((D₁ / 2) ^ t * r ^ t) :=
        Finset.sum_le_sum hterm_le
    _ ≤ (M_tot : ℝ≥0∞) * ENNReal.ofReal ((D₁ / 2) ^ t * r ^ t) := by
        rw [Finset.sum_const, nsmul_eq_mul]; gcongr; exact hfin_card hS_fin.toFinset (by simp)
    _ ≤ ENNReal.ofReal (C_final * r ^ t) := by
        rw [← ENNReal.ofReal_natCast M_tot, ← ENNReal.ofReal_mul (Nat.cast_nonneg M_tot)]
        refine ENNReal.ofReal_le_ofReal ?_
        have hr_pow : 0 ≤ r ^ t := (Real.rpow_pos_of_pos hr0 t).le
        dsimp [C_final]; nlinarith [mul_le_mul_of_nonneg_right (le_refl (M_tot : ℝ)) hr_pow]

/-- **Mauldin–Urbański Theorem 3.15**: for any conformal IFS on a nontrivial finite-dimensional
real inner product space, the Hausdorff dimension of the limit set equals
`⨅ (t : ℝ≥0) (_ : cifsPressure S V t ≤ 0), (t : ℝ≥0∞)`. -/
theorem IsConformalIFS.dimH_limitSet_eq_sInf_cifsPressure_le_zero [Nontrivial E]
    (h : IsConformalIFS S X V) :
    dimH h.limitSet = ⨅ (t : ℝ≥0) (_ : cifsPressure S V t ≤ 0), (t : ℝ≥0∞) := by
  refine le_antisymm (le_iInf₂ fun t ht ↦ dimH_limitSet_le_of_cifsPressure_le_zero h ht) ?_
  by_contra hlt; push Not at hlt
  obtain ⟨t, ht_dim, ht_inf⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hlt
  have ht_pos : (0 : ℝ) < (t : ℝ) := NNReal.coe_pos.mpr
    (ENNReal.coe_lt_coe.mp (by simpa only [ENNReal.coe_zero] using (zero_le.trans_lt ht_dim)))
  have hP_pos : 0 < cifsPressure S V (t : ℝ) := by
    by_contra hle; push Not at hle; exact ht_inf.not_ge (iInf₂_le t hle)
  have h_le := ofReal_le_dimH_limitSet_of_cifsPressure_pos h ht_pos hP_pos
  rw [ENNReal.ofReal_coe_nnreal] at h_le; exact ht_dim.not_ge h_le

/-- The finiteness parameter `cifsFinitenessParam S V` is bounded above by `dimH h.limitSet`. -/
theorem IsConformalIFS.cifsFinitenessParam_le_dimH [Nontrivial E] (h : IsConformalIFS S X V) :
    cifsFinitenessParam S V ≤ dimH h.limitSet := by
  rw [cifsFinitenessParam_def, h.dimH_limitSet_eq_sInf_cifsPressure_le_zero]
  exact iInf₂_mono' fun t ht ↦ ⟨t, ht.trans_lt (EReal.coe_lt_top 0), le_rfl⟩

private lemma toReal_dimH_coe (h : IsConformalIFS S X V) :
    (Real.toNNReal (dimH h.limitSet).toReal : ℝ≥0∞) = dimH h.limitSet := by
  rw [← ENNReal.ofReal_coe_nnreal, Real.coe_toNNReal _ ENNReal.toReal_nonneg,
    ENNReal.ofReal_toReal (Real.dimH_ne_top h.limitSet)]

/-- Topological pressure at the Hausdorff dimension is nonpositive:
`cifsPressure S V (dimH h.limitSet).toReal ≤ 0`. -/
theorem IsConformalIFS.cifsPressure_dimH_le_zero [Nontrivial E] (h : IsConformalIFS S X V) :
    cifsPressure S V (dimH h.limitSet).toReal ≤ 0 := by
  let s : ℝ := (dimH h.limitSet).toReal; have hs_nn : 0 ≤ s := ENNReal.toReal_nonneg
  by_contra hgt; push Not at hgt
  obtain ⟨K, hK1, hbdp⟩ := h.bdp; have hK := zero_lt_one.trans_le hK1
  have hex_pos : ∃ t : ℝ≥0, s < (t : ℝ) ∧ 0 < cifsPressure S V (t : ℝ) := by
    by_cases h1 : cifsPressureSum S V 1 s = ⊤
    · let M : ℝ := K ^ (s + 1) + 1
      have hlt : ENNReal.ofReal M < cifsPressureSum S V 1 s := h1 ▸ ENNReal.ofReal_lt_top
      rw [cifsPressureSum_def, tsum_eq_iSup_sum] at hlt; obtain ⟨F, hF⟩ := lt_iSup_iff.mp hlt
      have hcont : Continuous fun r : ℝ ↦
          ∑ w ∈ F, ENNReal.ofReal (derivSupNorm S V w.val ^ r) :=
        continuous_finsetSum _ fun w _ ↦ ENNReal.continuous_ofReal.comp
          (Real.continuous_const_rpow (h.derivSupNorm_pos w.val).ne')
      obtain ⟨δ, hδ_pos, hδ⟩ :=
        Metric.mem_nhds_iff.mp (hcont.continuousAt.eventually (lt_mem_nhds hF))
      let r : ℝ := s + min (1 / 2) (δ / 2)
      have hrs : s < r := by
        dsimp [r]; linarith [lt_min (by norm_num : (0 : ℝ) < 1 / 2) (half_pos hδ_pos)]
      have hr_gt : ENNReal.ofReal (K ^ r) < cifsPressureSum S V 1 r := by
        have hK_le : ENNReal.ofReal (K ^ r) < ENNReal.ofReal M :=
          (ENNReal.ofReal_lt_ofReal_iff (by positivity : 0 < M)).mpr (by
            have := Real.rpow_le_rpow_of_exponent_le hK1
              (show r ≤ s + 1 by dsimp [r]; linarith [min_le_left (1 / 2 : ℝ) (δ / 2)])
            dsimp [M]; linarith)
        have hr_ball : r ∈ ball s δ := by
          rw [mem_ball, Real.dist_eq, abs_of_pos (sub_pos.mpr hrs)]
          dsimp [r]; linarith [min_le_right (1 / 2 : ℝ) (δ / 2), half_lt_self hδ_pos]
        exact hK_le.trans
          ((hδ hr_ball).trans_le (by rw [cifsPressureSum_def]; exact sum_le_tsum F))
      have hPr : 0 < cifsPressure S V r := by
        by_cases hr_top : cifsPressureSum S V 1 r = ⊤
        · have hP_top : cifsPressure S V r = ⊤ := eq_top_iff.mpr (not_lt.mp fun hlt' ↦
            hr_top.not_lt ((h.cifsPressure_lt_top_iff_cifsPressureSum_one_lt_top r).mp hlt'))
          rw [hP_top]; exact EReal.coe_lt_top 0
        · have hge := cifsPressure_ge_of_bdp h hK hbdp (hs_nn.trans hrs.le)
            (lt_top_iff_ne_top.mpr hr_top) le_rfl
          have htr_gt : K ^ r < (cifsPressureSum S V 1 r).toReal := by
            have := ENNReal.toReal_strict_mono hr_top hr_gt
            rwa [ENNReal.toReal_ofReal (Real.rpow_pos_of_pos hK r).le] at this
          have hlog_pos : 0 < Real.log (K ^ (-r)) / ((1 : ℕ) : ℝ) +
              Real.log (cifsPressureSum S V 1 r).toReal / ((1 : ℕ) : ℝ) := by
            simp only [Nat.cast_one, div_one, Real.rpow_neg hK.le, Real.log_inv]
            linarith [Real.log_lt_log (Real.rpow_pos_of_pos hK r) htr_gt]
          exact (EReal.coe_lt_coe_iff.mpr hlog_pos).trans_le hge
      exact ⟨Real.toNNReal r, by rwa [Real.coe_toNNReal r (hs_nn.trans hrs.le)],
        by rwa [Real.coe_toNNReal r (hs_nn.trans hrs.le)]⟩
    · have h1lt := lt_top_iff_ne_top.mpr h1
      obtain ⟨L, hL0, hL⟩ := exists_tendsto_log_div_pos h h1lt hgt
      obtain ⟨n, hval_s, hn1⟩ := (((by simpa using
        (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop).add hL :
          Tendsto (fun n : ℕ ↦ Real.log (K ^ (-s)) / (n : ℝ) +
            Real.log (cifsPressureSum S V n s).toReal / (n : ℝ)) atTop (𝓝 L)).eventually
        (lt_mem_nhds hL0)).and (eventually_ge_atTop 1)).exists
      have hsum_s := summable_rpow_of_cifsPressureSum_lt_top
        (h.cifsPressureSum_lt_top_of_one_lt_top h1lt n)
      have hsum_s_pos : 0 < ∑' w : {w : Word ι // w.length = n}, derivSupNorm S V w.val ^ s := by
        rw [← toReal_cifsPressureSum_eq_tsum hsum_s]
        exact ENNReal.toReal_pos (h.cifsPressureSum_pos n s).ne'
          (h.cifsPressureSum_lt_top_of_one_lt_top h1lt n).ne
      have hcont : ContinuousWithinAt (fun r : ℝ ↦ Real.log (K ^ (-r)) / (n : ℝ) +
          Real.log (∑' w : {w : Word ι // w.length = n}, derivSupNorm S V w.val ^ r) / (n : ℝ))
          (Ici s) s :=
        ((((Real.continuous_const_rpow hK.ne').comp continuous_neg).continuousAt.log
          (Real.rpow_pos_of_pos hK (-s)).ne').div_const (n : ℝ)).continuousWithinAt.add
          ((((continuousOn_tsum_rpow h hsum_s) s self_mem_Ici).log hsum_s_pos.ne').div_const _)
      rw [toReal_cifsPressureSum_eq_tsum hsum_s] at hval_s
      obtain ⟨δ, _, hδ⟩ := Metric.eventually_nhds_iff.mp
        (eventually_nhdsWithin_iff.mp (hcont.eventually (lt_mem_nhds hval_s)))
      let r : ℝ := s + δ / 2; have hrs : s < r := by dsimp [r]; linarith
      have hval_r := hδ (by rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hrs)]; dsimp [r]; linarith)
        hrs.le
      rw [← toReal_cifsPressureSum_eq_tsum (summable_rpow_of_le h hrs.le hsum_s)] at hval_r
      have hPr : 0 < cifsPressure S V r := (EReal.coe_lt_coe_iff.mpr hval_r).trans_le
        (cifsPressure_ge_of_bdp h hK hbdp (hs_nn.trans hrs.le)
          ((h.cifsPressureSum_antitone_in_t 1 hrs.le).trans_lt h1lt) hn1)
      exact ⟨Real.toNNReal r, by rwa [Real.coe_toNNReal r (hs_nn.trans hrs.le)],
        by rwa [Real.coe_toNNReal r (hs_nn.trans hrs.le)]⟩
  obtain ⟨t, hst, ht_pos⟩ := hex_pos
  have hle_t : (t : ℝ≥0∞) ≤ dimH h.limitSet := by
    rw [h.dimH_limitSet_eq_sInf_cifsPressure_le_zero]; refine le_iInf₂ fun r hr ↦ ?_
    rw [ENNReal.coe_le_coe]; by_contra hlt_r; push Not at hlt_r
    exact (lt_of_le_of_lt hr (ht_pos.trans_le (h.cifsPressure_antitone hlt_r.le))).false
  have hlt_dim : dimH h.limitSet < (t : ℝ≥0∞) := by
    rw [← toReal_dimH_coe h, ENNReal.coe_lt_coe, ← NNReal.coe_lt_coe,
      Real.coe_toNNReal s hs_nn]; exact hst
  exact hlt_dim.not_ge hle_t

/-- Whenever the finiteness parameter is strictly below the Hausdorff dimension
(`cifsFinitenessParam S V < dimH h.limitSet`), the topological pressure vanishes at
`dimH h.limitSet`: `cifsPressure S V (dimH h.limitSet).toReal = 0`. -/
theorem IsConformalIFS.cifsPressure_eq_zero_of_lt_dimH [Nontrivial E] (h : IsConformalIFS S X V)
    (hlt : cifsFinitenessParam S V < dimH h.limitSet) :
    cifsPressure S V (dimH h.limitSet).toReal = 0 := by
  refine le_antisymm h.cifsPressure_dimH_le_zero ?_
  let s : ℝ := (dimH h.limitSet).toReal; have hs_nn : 0 ≤ s := ENNReal.toReal_nonneg
  rw [cifsFinitenessParam_def, iInf_lt_iff] at hlt
  obtain ⟨t₀, ht₀⟩ := hlt; rw [iInf_lt_iff] at ht₀
  obtain ⟨ht₀_lt_top, ht₀_dim⟩ := ht₀
  have ht₀_s : (t₀ : ℝ) < s := by
    rwa [← toReal_dimH_coe h, ENNReal.coe_lt_coe, ← NNReal.coe_lt_coe,
      Real.coe_toNNReal s hs_nn] at ht₀_dim
  have ht₀_1lt := (h.cifsPressure_lt_top_iff_cifsPressureSum_one_lt_top _).mp ht₀_lt_top
  have hs_1lt := (h.cifsPressureSum_antitone_in_t 1 ht₀_s.le).trans_lt ht₀_1lt
  by_contra hs_neg; push Not at hs_neg
  obtain ⟨n, hn_neg_e, hn1⟩ := (((h.tendsto_cifsPressure s).eventually
    (gt_mem_nhds hs_neg)).and (eventually_ge_atTop 1)).exists
  have hn_neg : Real.log (cifsPressureSum S V n s).toReal / (n : ℝ) < 0 := by
    simp only [(h.cifsPressureSum_lt_top_of_one_lt_top hs_1lt n).ne,
      (h.cifsPressureSum_pos n s).ne', ↓reduceIte, ← EReal.coe_zero,
      EReal.coe_lt_coe_iff] at hn_neg_e
    exact hn_neg_e
  have hsum_t₀ := summable_rpow_of_cifsPressureSum_lt_top
    (h.cifsPressureSum_lt_top_of_one_lt_top ht₀_1lt n)
  have hsum_s := summable_rpow_of_le h ht₀_s.le hsum_t₀
  have hsum_s_pos : 0 < ∑' w : {w : Word ι // w.length = n}, derivSupNorm S V w.val ^ s := by
    rw [← toReal_cifsPressureSum_eq_tsum hsum_s]
    exact ENNReal.toReal_pos (h.cifsPressureSum_pos n s).ne'
      (h.cifsPressureSum_lt_top_of_one_lt_top hs_1lt n).ne
  have hcont : ContinuousWithinAt (fun r : ℝ ↦
      Real.log (∑' w : {w : Word ι // w.length = n}, derivSupNorm S V w.val ^ r) / (n : ℝ))
      (Ici (t₀ : ℝ)) s :=
    (((continuousOn_tsum_rpow h hsum_t₀ s ht₀_s.le).log hsum_s_pos.ne').div_const (n : ℝ))
  rw [toReal_cifsPressureSum_eq_tsum hsum_s] at hn_neg
  obtain ⟨δ, _, hδ⟩ := Metric.eventually_nhds_iff.mp
    (eventually_nhdsWithin_iff.mp (hcont.eventually (gt_mem_nhds hn_neg)))
  let r : ℝ := max (t₀ : ℝ) (s - δ / 2)
  have hr_ge : (t₀ : ℝ) ≤ r := le_max_left _ _
  have hr_lt : r < s := max_lt ht₀_s (by linarith)
  have hval_r := hδ (by
    rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hr_lt), neg_sub]
    linarith [le_max_right (t₀ : ℝ) (s - δ / 2)]) hr_ge
  rw [← toReal_cifsPressureSum_eq_tsum (summable_rpow_of_le h hr_ge hsum_t₀)] at hval_r
  have hPr : cifsPressure S V r ≤ 0 := (h.cifsPressure_le_div (t₀.coe_nonneg.trans hr_ge)
    ((h.cifsPressureSum_antitone_in_t 1 hr_ge).trans_lt ht₀_1lt) hn1).trans
    (EReal.coe_le_coe_iff.mpr hval_r.le)
  have hdim_le : dimH h.limitSet ≤ (Real.toNNReal r : ℝ≥0∞) := by
    rw [h.dimH_limitSet_eq_sInf_cifsPressure_le_zero]
    exact iInf₂_le (Real.toNNReal r) (by rwa [Real.coe_toNNReal r (t₀.coe_nonneg.trans hr_ge)])
  have hdim_gt : (Real.toNNReal r : ℝ≥0∞) < dimH h.limitSet := by
    rw [← toReal_dimH_coe h, ENNReal.coe_lt_coe, ← NNReal.coe_lt_coe,
      Real.coe_toNNReal r (t₀.coe_nonneg.trans hr_ge), Real.coe_toNNReal s hs_nn]; exact hr_lt
  exact hdim_gt.not_ge hdim_le

end MauldinUrbanskiDimH

/-! ### Section 3: Similarity CIFS Specialization and Non-Vacuity Witnesses -/

section SimilarityDimH

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {ι : Type*} {S : ι → E → E} {X V : Set E}

/-- Moran's dimension equation for a similarity CIFS: if `‖fderiv ℝ (S i) x‖ = c i` on `V`,
`0 ≤ t`, and `∑' i : ι, c i ^ t = 1`, then `dimH h.limitSet = ENNReal.ofReal t`. -/
theorem IsConformalIFS.dimH_limitSet_eq_of_similarity_tsum_eq_one [Nontrivial E]
    (h : IsConformalIFS S X V) {c : ι → ℝ}
    (hsim : ∀ i : ι, ∀ x ∈ V, ‖fderiv ℝ (S i) x‖ = c i) {t : ℝ} (ht : 0 ≤ t)
    (hsum : ∑' i : ι, c i ^ t = 1) : dimH h.limitSet = ENNReal.ofReal t := by
  have hs : Summable fun i : ι ↦ c i ^ t := by
    by_contra hns; rw [tsum_eq_zero_of_not_summable hns] at hsum; exact zero_ne_one hsum
  have hPt : cifsPressure S V t = 0 := by
    rw [h.cifsPressure_eq_log_tsum_of_similarity_summable hsim hs, hsum, Real.log_one,
      EReal.coe_zero]
  let t_nn : ℝ≥0 := Real.toNNReal t; have ht_coe : (t_nn : ℝ) = t := Real.coe_toNNReal t ht
  rw [h.dimH_limitSet_eq_sInf_cifsPressure_le_zero]
  suffices hinf :
      (⨅ (r : ℝ≥0) (_ : cifsPressure S V r ≤ 0), (r : ℝ≥0∞)) = (t_nn : ℝ≥0∞) by
    rw [hinf, ← ENNReal.ofReal_coe_nnreal, ht_coe]
  refine le_antisymm (iInf₂_le t_nn (by rw [ht_coe, hPt])) (le_iInf₂ fun r hr ↦ ?_)
  rw [ENNReal.coe_le_coe]; by_contra hlt_r; push Not at hlt_r
  have hr_lt_t : (r : ℝ) < t := ht_coe ▸ NNReal.coe_lt_coe.mpr hlt_r
  have hP_r : 0 < cifsPressure S V (r : ℝ) := by
    by_cases htop : cifsPressure S V (r : ℝ) = ⊤
    · rw [htop]; exact EReal.coe_lt_top 0
    · rw [← hPt]; exact h.cifsPressure_strictAnti_of_lt_top hr_lt_t (lt_top_iff_ne_top.mpr htop)
  exact (hr.trans_lt hP_r).false

end SimilarityDimH

section NonVacuity

private lemma fderiv_cantor_norm (b : Bool) (x : ℝ) :
    ‖fderiv ℝ (fun y : ℝ ↦ if b then y / 3 + 2 / 3 else y / 3) x‖ = (3⁻¹ : ℝ) := by
  have hSf : HasFDerivAt (fun y : ℝ ↦ if b then y / 3 + 2 / 3 else y / 3)
      ((3⁻¹ : ℝ) • ContinuousLinearMap.id ℝ ℝ) x :=
    (((hasFDerivAt_id x).const_smul (3⁻¹ : ℝ)).add_const
      (if b then (2 / 3 : ℝ) else 0)).congr_of_eventuallyEq
      (Eventually.of_forall fun y ↦ by cases b <;> simp [div_eq_inv_mul])
  rw [hSf.fderiv, norm_smul, ContinuousLinearMap.norm_id, mul_one,
    Real.norm_of_nonneg (by norm_num)]

/-- Hausdorff dimension of the middle-thirds Cantor limit set equals `log 2 / log 3`. -/
theorem dimH_cantor_limitSet_eq :
    dimH isConformalIFS_cantor.limitSet = ENNReal.ofReal (Real.log 2 / Real.log 3) := by
  have hlog3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  refine isConformalIFS_cantor.dimH_limitSet_eq_of_similarity_tsum_eq_one
    (c := fun _ : Bool ↦ (3⁻¹ : ℝ)) (fun b x _ ↦ fderiv_cantor_norm b x)
    (div_nonneg (Real.log_nonneg (by norm_num)) hlog3.le) ?_
  rw [tsum_fintype, Fintype.sum_bool, ← two_mul, Real.inv_rpow (by norm_num),
    Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 3), mul_div_cancel₀ _ hlog3.ne',
    Real.exp_log (by norm_num)]; norm_num

/-- Strict-inequality non-vacuity witness: the middle-thirds Cantor limit set has Hausdorff
dimension strictly less than `1`. -/
theorem dimH_cantor_limitSet_lt_one : dimH isConformalIFS_cantor.limitSet < 1 := by
  rw [dimH_cantor_limitSet_eq, ← ENNReal.ofReal_one]
  exact (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mpr
    ((div_lt_one (Real.log_pos (by norm_num))).mpr (Real.log_lt_log (by norm_num) (by norm_num)))

end NonVacuity

end Dynamics
