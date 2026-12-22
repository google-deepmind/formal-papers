module

public import PaperLib.Analysis.FiniteFieldRestriction.VarietyRestriction
public import PaperLib.Analysis.FiniteFieldRestriction.ParaboloidEnergy

import Mathlib.Tactic.Positivity

/-!
# High-Dimensional Paraboloid Fourier Extension and Bourgain Endpoint Bounds

Fourier extension bounds on the paraboloid
$P_{m + 1} = \{(\xi, \xi \cdot \xi) : \xi \in F^m\} \subset F^m \times F$ over finite fields
$F$ of odd characteristic across all dimensions $d = m + 1 \ge 2$, proved under standard Lean
axioms:

* **2D sharp $L^2 \to L^4$ extension (`m = 1`, `d = 2`)**:
  `paraboloidExt_dim_two_four_le` ($R^*_{P_2}(2 \to 4) \le 2^{1/4}$).
* **General odd-dimensional Stein--Tomas extension (`m ≥ 1`)**:
  `paraboloidExt_odd_dim_stein_tomas_le` proving $R^*_{P_{m + 1}}(2 \to r) \le \sqrt{2}$ for every
  $r \ge (2(m + 1) + 2)/m$ via `VarietyRestriction.extensionBestConst_two_le_stein_tomas`.
* **Six-dimensional paraboloid extension (`m = 5`, `d = 6`)**:
  `paraboloidExt_dim_six_8_3_add_le` proving $R^*_{P_6}(2 \to 8/3 + \varepsilon) \le C_\varepsilon$
  for every $\varepsilon > 0$ via restricted-type bounds and epsilon-removal.
* **Bourgain dyadic level-set endpoint engine (zero $\varepsilon$ loss)**:
  - `paraboloidExt_dim_four_28_9_le`: sharp $L^2(P_4, d\sigma) \to L^{28/9}(F^3 \times F)$
    extension in dimension $4$ ($m = 3$).
  - `paraboloidExt_high_dim_endpoint_le`, `paraboloidExt_even_dim_ge_eight_le`,
    `paraboloidExt_dim_4l_add_3_not_isSquare_le`: endpoint
    $L^2(P_{m + 1}, d\sigma) \to L^{(2(m + 1) + 4)/(m + 1)}(F^m \times F)$ extension for all
    $m \ge 6$ when $m$ is odd (all even dimensions $d \ge 8$) or $m \equiv 2 \pmod{4}$ with
    $-1 \notin (F^\times)^2$ (dimensions $d = 4\ell + 3 \ge 7$ with $-1$ non-square).
* **Nontrivial `ZMod 3` witnesses** in dimensions $d = 2, 4, 6, 7, 8$.

## Main declarations

* `FiniteFieldRestriction.paraboloidExt_dim_two_four_le`: $d = 2$, $r = 4$ extension bound.
* `FiniteFieldRestriction.paraboloidExt_odd_dim_stein_tomas_le`: general Stein--Tomas bound for
  $r \ge (2(m + 1) + 2)/m$.
* `FiniteFieldRestriction.paraboloidExt_dim_six_8_3_add_le`: $d = 6$, $r = 8/3 + \varepsilon$
  extension bound.
* `FiniteFieldRestriction.paraboloidExt_dim_four_28_9_le`: $d = 4$, $r = 28/9$ endpoint extension
  bound.
* `FiniteFieldRestriction.paraboloidExt_high_dim_endpoint_le`,
  `FiniteFieldRestriction.paraboloidExt_even_dim_ge_eight_le`,
  `FiniteFieldRestriction.paraboloidExt_dim_4l_add_3_not_isSquare_le`: high-dimensional endpoint
  extension bounds for $d \ge 8$ even and $d = 4\ell + 3 \ge 7$ ($-1 \notin (F^\times)^2$).
* `FiniteFieldRestriction.paraboloidExt_zmod3_dim2_four_le`,
  `FiniteFieldRestriction.paraboloidExt_zmod3_dim4_28_9_le`,
  `FiniteFieldRestriction.paraboloidExt_zmod3_dim6_8_3_add_le`,
  `FiniteFieldRestriction.paraboloidExt_zmod3_dim7_18_7_le`,
  `FiniteFieldRestriction.paraboloidExt_zmod3_dim7_8_3_le`,
  `FiniteFieldRestriction.paraboloidExt_zmod3_dim8_5_2_le`: `ZMod 3` witnesses.

## Source correspondence

* Literature: G. Mockenhaupt and T. Tao (2004), *Duke Math. J.* 121(1), 35--74; A. Iosevich,
  D. Koh, and M. Lewko (2020), *J. Funct. Anal.* 278(11), 108450; D. Koh, T. Pham, and L. A.
  Vinh (2021), *J. Funct. Anal.* 281(8), 109137.

## References

* Doowon Koh, *Restriction estimates for the flat disks over finite fields*, arXiv:2208.07784
  (2022) (source licensed under CC BY 4.0).
-/

public section

open scoped BigOperators

namespace FiniteFieldRestriction

private lemma ringChar_ne_two_of_not_isSquare {F : Type*} [Ring F]
    (hns : ¬ IsSquare (-1 : F)) : ringChar F ≠ 2 := by
  intro h2
  have htwo : (2 : F) = 0 := by
    rw [← Nat.cast_two, CharP.cast_eq_zero_iff F (ringChar F) 2, h2]
  have hneg : (-1 : F) = 1 :=
    (eq_neg_of_add_eq_zero_left (one_add_one_eq_two.trans htwo)).symm
  exact hns ⟨1, by rw [hneg, mul_one]⟩

private lemma holderConjugate_div_sub_one {r : ℝ} (hr : 1 < r) :
    r.HolderConjugate (r / (r - 1)) := by
  rw [Real.holderConjugate_iff]
  refine ⟨hr, ?_⟩
  have hr0 : r ≠ 0 := (lt_trans zero_lt_one hr).ne'
  have hr1 : r - 1 ≠ 0 := sub_ne_zero.mpr hr.ne'
  field_simp [hr0, hr1]
  ring

private lemma le_ite_of_support {α : Type*} [DecidableEq α] {G : Finset α} {M : ℝ}
    {g : α → ℂ} (hsupp : ∀ x ∉ G, g x = 0) (hbound : ∀ x ∈ G, ‖g x‖ ≤ M) (x : α) :
    ‖g x‖ ≤ if x ∈ G then M else 0 := by
  split_ifs with hx
  · exact hbound x hx
  · simp [hsupp x hx]

private lemma two_rpow_le_two {p : ℝ} (hp : p ≤ 1) : (2 : ℝ) ^ p ≤ 2 :=
  (Real.rpow_le_rpow_of_exponent_le (by norm_num) hp).trans_eq (Real.rpow_one 2)

private lemma rpow_two_mul_le {X p : ℝ} (hX : 0 ≤ X) (hp1 : p ≤ 1) :
    (2 * X) ^ p ≤ 2 * X ^ p := by
  rw [Real.mul_rpow (by norm_num) hX]
  exact mul_le_mul_of_nonneg_right (two_rpow_le_two hp1) (Real.rpow_nonneg hX p)

/-! ### 1. Exact 2D Fourth-Moment and General Stein--Tomas Extension Bounds -/

section DimTwoAndSteinTomas

/-- Exact $L^2 \to L^4$ Fourier extension inequality on the 2-dimensional paraboloid
$P_2 = \{((u, u^2)) : u \in F\} \subset F^1 \times F$ over any finite field of odd
characteristic: $\|(f\,d\sigma)^\vee\|_{L^4(F^1 \times F)} \le 2^{1/4}\,\|f\|_{L^2(P_2, d\sigma)}$.
-/
theorem paraboloidExt_dim_two_four_le {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (hF : ringChar F ≠ 2) {e : AddChar F ℂ} (he : e.IsPrimitive)
    (f : (Fin 1 → F) × F → ℂ) :
    ffLpNorm 4 (paraboloidExt e f) ≤ (2 : ℝ) ^ (1 / 4 : ℝ) * paraboloidLpNorm 2 f :=
  ffLpNorm_four_paraboloidExt_dim_two_le hF he f

/-- General Stein--Tomas $L^2(P_{m + 1}, d\sigma) \to L^r(F^m \times F)$ Fourier extension bound
over any finite field of odd characteristic for $m \ge 1$ and $r \ge (2(m + 1) + 2)/m$, with
uniform constant $\sqrt{2}$. -/
theorem paraboloidExt_odd_dim_stein_tomas_le {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {m : ℕ} (hm : 1 ≤ m) (hF : ringChar F ≠ 2) {e : AddChar F ℂ} (he : e.IsPrimitive)
    {r : ℝ} (hr : ((2 * (m + 1) + 2 : ℕ) : ℝ) / (m : ℝ) ≤ r)
    (f : (Fin m → F) × F → ℂ) :
    ffLpNorm r (paraboloidExt e f) ≤ Real.sqrt 2 * paraboloidLpNorm 2 f := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one hm)
  have hr2 : 2 ≤ r := by
    have h2 : (2 : ℝ) ≤ ((2 * (m + 1) + 2 : ℕ) : ℝ) / (m : ℝ) := by
      rw [le_div_iff₀ hm_pos]
      push_cast
      linarith
    exact h2.trans hr
  have hr1 : 1 ≤ r := one_le_two.trans hr2
  have hV_card : (1 : ℝ) * (Fintype.card F : ℝ) ^ (m : ℝ) ≤
      ((paraboloidFinset F m).card : ℝ) := by
    rw [card_paraboloidFinset, Nat.cast_pow, Real.rpow_natCast, one_mul]
  have hK_bound : ∀ v : Fin (m + 1) → F, v ≠ 0 →
      ‖varietyExt e (paraboloidFinset F m) 1 v‖ ≤
        (1 : ℝ) * (Fintype.card F : ℝ) ^ (-(m : ℝ) / 2) := by
    intro v hv
    let x := (coordSplitEquiv F m).symm v
    have hx : x ≠ 0 := by
      intro hx0
      apply hv
      rw [← (coordSplitEquiv F m).apply_symm_apply v]
      change coordSplitEquiv F m x = 0
      rw [hx0]
      ext i
      exact Fin.lastCases (by simp [coordSplitEquiv_apply])
        (fun j ↦ by simp [coordSplitEquiv_apply]) i
    have heq : varietyExt e (paraboloidFinset F m) 1 v = paraboloidKernel e x := by
      rw [paraboloidKernel_of_ne_zero e hx]
      have h1 := varietyExt_paraboloidFinset_eq e (1 : (Fin m → F) × F → ℂ) x
      change varietyExt e (paraboloidFinset F m) 1 (coordSplitEquiv F m x) =
          paraboloidExt e 1 x at h1
      simpa only [x, Equiv.apply_symm_apply] using h1
    rw [heq, one_mul]
    rcases x with ⟨u, t⟩
    by_cases ht : t = 0
    · subst ht
      rw [paraboloidKernel_of_snd_eq_zero he u, norm_zero]
      exact Real.rpow_nonneg (Nat.cast_nonneg _) _
    · exact (norm_paraboloidKernel_of_snd_ne_zero hF he u ht).le
  have hr_exp : 2 + 4 * (((m + 1 : ℕ) : ℝ) - (m : ℝ)) / (m : ℝ) ≤ r := by
    refine le_trans ?_ hr
    have hid : 2 + 4 * (((m + 1 : ℕ) : ℝ) - (m : ℝ)) / (m : ℝ) =
        ((2 * (m + 1) + 2 : ℕ) : ℝ) / (m : ℝ) := by
      push_cast
      field_simp [hm_pos.ne']
      ring
    exact hid.le
  have hst := extensionBestConst_two_le_stein_tomas (n := m + 1) he
    (paraboloidFinset_nonempty F m) (s := (m : ℝ)) (k := (m : ℝ)) (cV := 1) (CK := 1)
    (Nat.cast_le.mpr (Nat.le_succ m)) hm_pos one_pos one_pos hV_card hK_bound
    (r := ENNReal.ofReal r) (ENNReal.ofReal_le_ofReal hr_exp)
  have h11 : (1 : ℝ) + max (1⁻¹ : ℝ) 1 = 2 := by norm_num
  rw [h11] at hst
  have h2_eq : (2 : ENNReal) = ENNReal.ofReal 2 := by norm_num
  rw [h2_eq] at hst
  exact (extensionBestConst_paraboloidFinset_le_iff e (p := 2) (r := r) (C := Real.sqrt 2)
    (by norm_num) hr1 (Real.sqrt_nonneg 2)).mp hst f

end DimTwoAndSteinTomas

/-! ### 2. Six-Dimensional Paraboloid Extension (`r = 8 / 3 + ε`) -/

section DimSix

private lemma paraboloidLpNorm_two_ffFourier_dim_six_restricted {F : Type*} [Field F] [Fintype F]
    [DecidableEq F] (hF : ringChar F ≠ 2) {e : AddChar F ℂ} (he : e.IsPrimitive)
    {G : Finset ((Fin 5 → F) × F)} {M : ℝ} (hM : 0 ≤ M) {g : (Fin 5 → F) × F → ℂ}
    (hg : ∀ x, ‖g x‖ ≤ if x ∈ G then M else 0) :
    paraboloidLpNorm 2 (ffFourier e g) ≤ 5 * M * (G.card : ℝ) ^ (5 / 8 : ℝ) := by
  set q : ℝ := (Fintype.card F : ℝ)
  set cG : ℝ := (G.card : ℝ)
  have hq_pos : 0 < q := Nat.cast_pos.mpr Fintype.card_pos
  have h2_18_le : (2 : ℝ) ^ (1 / 8 : ℝ) ≤ 2 := two_rpow_le_two (by norm_num)
  by_cases hcG0 : G.card = 0
  · have hzero : g = 0 := by
      ext x
      have hnx : ‖g x‖ ≤ 0 := by simpa [Finset.card_eq_zero.mp hcG0] using hg x
      exact norm_eq_zero.mp (le_antisymm hnx (norm_nonneg _))
    rw [hzero, show ffFourier e (0 : (Fin 5 → F) × F → ℂ) = 0 by ext ξ; simp,
      paraboloidLpNorm_zero (by norm_num)]
    positivity
  have hcG1 : 1 ≤ cG := Nat.one_le_cast.mpr (Nat.pos_of_ne_zero hcG0)
  have hcG_pos : 0 < cG := lt_of_lt_of_le zero_lt_one hcG1
  by_cases hsmall : cG ≤ q ^ (4 : ℝ)
  · have hsl := paraboloidLpNorm_two_ffFourier_le_slice_energy (m := 5) (by norm_num) hF
      (Or.inl (by decide)) he hM hg
    have hq5 : (5 - ((5 : ℕ) : ℝ)) / 16 = 0 := by norm_num
    have hq1 : (-((5 - 1 : ℕ) : ℝ)) / 8 = -1 / 2 := by norm_num
    rw [hq5, hq1, Real.rpow_zero, one_mul] at hsl
    change paraboloidLpNorm 2 (ffFourier e g) ≤
      M * cG ^ (1 / 2 : ℝ) + (2 : ℝ) ^ (1 / 8 : ℝ) * M *
        (q ^ (-1 / 2 : ℝ) * cG ^ (3 / 4 : ℝ) + cG ^ (5 / 8 : ℝ)) at hsl
    have hc12 : cG ^ (1 / 2 : ℝ) ≤ cG ^ (5 / 8 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hcG1 (by norm_num)
    have hq_le : cG ^ (1 / 8 : ℝ) ≤ q ^ (1 / 2 : ℝ) := by
      calc cG ^ (1 / 8 : ℝ) ≤ (q ^ (4 : ℝ)) ^ (1 / 8 : ℝ) :=
            Real.rpow_le_rpow hcG_pos.le hsmall (by norm_num)
        _ = q ^ (1 / 2 : ℝ) := by rw [← Real.rpow_mul hq_pos.le]; norm_num
    have ht1 : q ^ (-1 / 2 : ℝ) * cG ^ (3 / 4 : ℝ) ≤ cG ^ (5 / 8 : ℝ) := by
      calc q ^ (-1 / 2 : ℝ) * cG ^ (3 / 4 : ℝ)
          = q ^ (-1 / 2 : ℝ) * (cG ^ (1 / 8 : ℝ) * cG ^ (5 / 8 : ℝ)) := by
            congr 1; rw [← Real.rpow_add hcG_pos]; norm_num
        _ ≤ q ^ (-1 / 2 : ℝ) * (q ^ (1 / 2 : ℝ) * cG ^ (5 / 8 : ℝ)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hq_le (by positivity))
              (by positivity)
        _ = (q ^ (-1 / 2 : ℝ) * q ^ (1 / 2 : ℝ)) * cG ^ (5 / 8 : ℝ) := by ring
        _ = cG ^ (5 / 8 : ℝ) := by
            rw [← Real.rpow_add hq_pos, show (-1 / 2 : ℝ) + 1 / 2 = 0 by norm_num, Real.rpow_zero,
              one_mul]
    have h2m : (2 : ℝ) ^ (1 / 8 : ℝ) * M ≤ 2 * M := mul_le_mul_of_nonneg_right h2_18_le hM
    calc paraboloidLpNorm 2 (ffFourier e g)
        ≤ M * cG ^ (1 / 2 : ℝ) + (2 : ℝ) ^ (1 / 8 : ℝ) * M *
            (q ^ (-1 / 2 : ℝ) * cG ^ (3 / 4 : ℝ) + cG ^ (5 / 8 : ℝ)) := hsl
      _ ≤ M * cG ^ (5 / 8 : ℝ) + 2 * M * (cG ^ (5 / 8 : ℝ) + cG ^ (5 / 8 : ℝ)) :=
          add_le_add (mul_le_mul_of_nonneg_left hc12 hM)
            (mul_le_mul h2m (add_le_add ht1 le_rfl) (by positivity) (by positivity))
      _ = 5 * M * cG ^ (5 / 8 : ℝ) := by ring
  · have hbig : q ^ (4 : ℝ) < cG := not_le.mp hsmall
    have hp := paraboloidLpNorm_two_ffFourier_le (m := 5) he g
    have hg2 : ffLpNorm 2 g ≤ M * cG ^ (1 / 2 : ℝ) :=
      ffLpNorm_le_of_support_bound (by norm_num) hM hg
    have hq_le : q ^ (1 / 2 : ℝ) ≤ cG ^ (1 / 8 : ℝ) := by
      calc q ^ (1 / 2 : ℝ) = (q ^ (4 : ℝ)) ^ (1 / 8 : ℝ) := by
            rw [← Real.rpow_mul hq_pos.le]; norm_num
        _ ≤ cG ^ (1 / 8 : ℝ) := Real.rpow_le_rpow (by positivity) hbig.le (by norm_num)
    calc paraboloidLpNorm 2 (ffFourier e g)
        ≤ q ^ (1 / 2 : ℝ) * (M * cG ^ (1 / 2 : ℝ)) :=
          hp.trans (mul_le_mul_of_nonneg_left hg2 (by positivity))
      _ ≤ cG ^ (1 / 8 : ℝ) * (M * cG ^ (1 / 2 : ℝ)) :=
          mul_le_mul_of_nonneg_right hq_le (by positivity)
      _ = M * cG ^ (5 / 8 : ℝ) := by
          rw [mul_left_comm, ← Real.rpow_add hcG_pos]; norm_num
      _ ≤ 5 * M * cG ^ (5 / 8 : ℝ) := by
          have hnn : 0 ≤ M * cG ^ (5 / 8 : ℝ) := by positivity
          nlinarith

/-- Six-dimensional paraboloid Fourier extension bound ($d = 6$, $m = 5$): for every
$\varepsilon > 0$, there exists a field-independent constant $C_\varepsilon > 0$ such that
$\|(f\,d\sigma)^\vee\|_{L^{8 / 3 + \varepsilon}(F^5 \times F)} \le
C_\varepsilon\,\|f\|_{L^2(P_6, d\sigma)}$ uniformly over all finite fields of odd characteristic.
-/
theorem paraboloidExt_dim_six_8_3_add_le {ε : ℝ} (hε : 0 < ε) :
    ∃ C_ε > (0 : ℝ), ∀ {F : Type*} [Field F] [Fintype F] [DecidableEq F],
      ringChar F ≠ 2 → ∀ {e : AddChar F ℂ}, e.IsPrimitive →
      ∀ f : (Fin 5 → F) × F → ℂ,
        ffLpNorm (8 / 3 + ε) (paraboloidExt e f) ≤ C_ε * paraboloidLpNorm 2 f := by
  set r : ℝ := 8 / 3 + ε
  set r' : ℝ := r / (r - 1)
  have hr1 : 1 < r := by dsimp only [r]; linarith
  have hsub_pos : 0 < r - 1 := sub_pos.mpr hr1
  have hr'1 : 1 ≤ r' := by
    dsimp only [r']
    exact (one_le_div hsub_pos).mpr (by dsimp only [r]; linarith)
  have hr's₀ : r' < 8 / 5 := by
    dsimp only [r']
    rw [div_lt_iff₀ hsub_pos]
    dsimp only [r]
    linarith
  have hr'2 : r' < 2 := by linarith
  refine ⟨epsRemovalConst (8 / 5) r' 10, epsRemovalConst_pos hr'1 hr's₀ hr'2 (by norm_num), ?_⟩
  intro F _ _ _ hF e he f
  refine paraboloidExt_le_of_eps_bound (m := 5) (by norm_num) hF he
    (holderConjugate_div_sub_one hr1) hr'1 hr's₀ hr'2 (fun _ ↦ 10) (fun _ _ ↦ by norm_num)
    (fun δ hδ G g hsupp hbound ↦ ?_) f
  have hq1 : (1 : ℝ) ≤ Fintype.card F := Nat.one_le_cast.mpr Fintype.card_pos
  have hqδ : 1 ≤ (Fintype.card F : ℝ) ^ δ := Real.one_le_rpow hq1 hδ.le
  have hres := paraboloidLpNorm_two_ffFourier_dim_six_restricted hF he (by norm_num : (0 : ℝ) ≤ 2)
    (le_ite_of_support hsupp (fun x hx ↦ (hbound x hx).2))
  have hid : (1 : ℝ) / (8 / 5 : ℝ) = 5 / 8 := by norm_num
  rw [hid]
  calc paraboloidLpNorm 2 (ffFourier e g)
      ≤ 10 * (G.card : ℝ) ^ (5 / 8 : ℝ) := hres.trans_eq (by ring)
    _ ≤ 10 * (Fintype.card F : ℝ) ^ δ * (G.card : ℝ) ^ (5 / 8 : ℝ) := by
        rw [mul_assoc (10 : ℝ)]
        exact mul_le_mul_of_nonneg_left
          (le_mul_of_one_le_left (Real.rpow_nonneg (Nat.cast_nonneg _) _) hqδ) (by norm_num)

end DimSix

/-! ### 3. Bourgain Dyadic Level-Set Endpoint Engine -/

section BourgainDyadicEngine

private lemma geom_sum_rpow_le {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (N : ℕ) :
    ∑ d ∈ Finset.range N, ρ ^ d ≤ (1 - ρ)⁻¹ := by
  rw [← one_div, le_div_iff₀ (sub_pos.mpr hρ1)]
  linarith [geom_sum_mul ρ N, pow_nonneg hρ0 N]

private lemma sum_two_zpow_neg_le_of_le {S : Finset ℕ} {B : ℝ} (hB : 0 ≤ B)
    (hS : ∀ k ∈ S, (2 : ℝ) ^ (-(k : ℤ)) ≤ B) :
    ∑ k ∈ S, (2 : ℝ) ^ (-(k : ℤ)) ≤ 2 * B := by
  by_cases hne : S.Nonempty
  · set k₀ := S.min' hne
    have hk₀ : k₀ ∈ S := Finset.min'_mem S hne
    set N := S.max' hne - k₀ + 1
    have hsub : S.image (· - k₀) ⊆ Finset.range N := by
      intro d hd
      rcases Finset.mem_image.mp hd with ⟨k, hk, rfl⟩
      have hmin : k₀ ≤ k := Finset.min'_le S k hk
      have hmax : k ≤ S.max' hne := Finset.le_max' S k hk
      exact Finset.mem_range.mpr (by omega)
    have hinj : Set.InjOn (· - k₀) S := fun a ha b hb hab ↦ by
      have ha' : k₀ ≤ a := Finset.min'_le S a ha
      have hb' : k₀ ≤ b := Finset.min'_le S b hb
      dsimp only at hab
      omega
    have hterm : ∀ k ∈ S,
        (2 : ℝ) ^ (-(k : ℤ)) = (2 : ℝ) ^ (-(k₀ : ℤ)) * (1 / 2 : ℝ) ^ (k - k₀) := fun k hk ↦ by
      have hle : k₀ ≤ k := Finset.min'_le S k hk
      rw [zpow_neg, zpow_neg, zpow_natCast, zpow_natCast, one_div, ← inv_pow, ← inv_pow,
        ← pow_add, Nat.add_sub_of_le hle]
    calc ∑ k ∈ S, (2 : ℝ) ^ (-(k : ℤ))
        = ∑ k ∈ S, (2 : ℝ) ^ (-(k₀ : ℤ)) * (1 / 2 : ℝ) ^ (k - k₀) :=
          Finset.sum_congr rfl hterm
      _ = (2 : ℝ) ^ (-(k₀ : ℤ)) * ∑ k ∈ S, (1 / 2 : ℝ) ^ (k - k₀) := by
          rw [← Finset.mul_sum]
      _ = (2 : ℝ) ^ (-(k₀ : ℤ)) * ∑ d ∈ S.image (· - k₀), (1 / 2 : ℝ) ^ d := by
          rw [Finset.sum_image hinj]
      _ ≤ (2 : ℝ) ^ (-(k₀ : ℤ)) * ∑ d ∈ Finset.range N, (1 / 2 : ℝ) ^ d :=
          mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity)
            (zpow_nonneg (by norm_num) _)
      _ ≤ (2 : ℝ) ^ (-(k₀ : ℤ)) * (1 - (1 / 2 : ℝ))⁻¹ :=
          mul_le_mul_of_nonneg_left (geom_sum_rpow_le (by norm_num) (by norm_num) N)
            (zpow_nonneg (by norm_num) _)
      _ = 2 * (2 : ℝ) ^ (-(k₀ : ℤ)) := by norm_num; ring
      _ ≤ 2 * B := by linarith [hS k₀ hk₀]
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.sum_empty]
    linarith

private lemma sum_two_pow_rpow_le_of_le {S : Finset ℕ} {α T : ℝ}
    (hα : 0 < α) (hT : 0 < T) (hS : ∀ j ∈ S, (2 : ℝ) ^ j ≤ T) :
    ∑ j ∈ S, ((2 : ℝ) ^ j) ^ α ≤ (1 - (2 : ℝ) ^ (-α))⁻¹ * T ^ α := by
  have hρ0 : 0 ≤ (2 : ℝ) ^ (-α) := Real.rpow_nonneg (by norm_num) _
  have hρ1 : (2 : ℝ) ^ (-α) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (neg_lt_zero.mpr hα)
  by_cases hne : S.Nonempty
  · set j₁ := S.max' hne
    have hj₁ : j₁ ∈ S := Finset.max'_mem S hne
    set N := j₁ - S.min' hne + 1
    have hsub : S.image (j₁ - ·) ⊆ Finset.range N := by
      intro d hd
      rcases Finset.mem_image.mp hd with ⟨j, hj, rfl⟩
      have hmin : S.min' hne ≤ j := Finset.min'_le S j hj
      have hmax : j ≤ j₁ := Finset.le_max' S j hj
      exact Finset.mem_range.mpr (by omega)
    have hinj : Set.InjOn (j₁ - ·) S := fun a ha b hb hab ↦ by
      have ha' : a ≤ j₁ := Finset.le_max' S a ha
      have hb' : b ≤ j₁ := Finset.le_max' S b hb
      dsimp only at hab
      omega
    have hterm : ∀ j ∈ S,
        ((2 : ℝ) ^ j) ^ α = ((2 : ℝ) ^ j₁) ^ α * ((2 : ℝ) ^ (-α)) ^ (j₁ - j) := fun j hj ↦ by
      have hle : j ≤ j₁ := Finset.le_max' S j hj
      rw [← Real.rpow_natCast (2 : ℝ) j, ← Real.rpow_mul (by norm_num),
        ← Real.rpow_natCast (2 : ℝ) j₁, ← Real.rpow_mul (by norm_num),
        ← Real.rpow_natCast ((2 : ℝ) ^ (-α)) (j₁ - j), ← Real.rpow_mul (by positivity),
        ← Real.rpow_add (by norm_num)]
      congr 1
      rw [Nat.cast_sub hle]
      ring
    have hmax_le : ((2 : ℝ) ^ j₁) ^ α ≤ T ^ α :=
      Real.rpow_le_rpow (pow_nonneg (by norm_num) _) (hS j₁ hj₁) hα.le
    calc ∑ j ∈ S, ((2 : ℝ) ^ j) ^ α
        = ((2 : ℝ) ^ j₁) ^ α * ∑ j ∈ S, ((2 : ℝ) ^ (-α)) ^ (j₁ - j) := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl hterm
      _ = ((2 : ℝ) ^ j₁) ^ α * ∑ d ∈ S.image (j₁ - ·), ((2 : ℝ) ^ (-α)) ^ d := by
          rw [Finset.sum_image hinj]
      _ ≤ ((2 : ℝ) ^ j₁) ^ α * ∑ d ∈ Finset.range N, ((2 : ℝ) ^ (-α)) ^ d :=
          mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ pow_nonneg hρ0 _)
            (Real.rpow_nonneg (pow_nonneg (by norm_num) _) _)
      _ ≤ ((2 : ℝ) ^ j₁) ^ α * (1 - (2 : ℝ) ^ (-α))⁻¹ :=
          mul_le_mul_of_nonneg_left (geom_sum_rpow_le hρ0 hρ1 N)
            (Real.rpow_nonneg (pow_nonneg (by norm_num) _) _)
      _ ≤ T ^ α * (1 - (2 : ℝ) ^ (-α))⁻¹ :=
          mul_le_mul_of_nonneg_right hmax_le (inv_nonneg.mpr (sub_pos.mpr hρ1).le)
      _ = (1 - (2 : ℝ) ^ (-α))⁻¹ * T ^ α := mul_comm _ _
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.sum_empty]
    exact mul_nonneg (inv_nonneg.mpr (sub_pos.mpr hρ1).le) (Real.rpow_nonneg hT.le _)

private lemma sum_two_pow_rpow_le_of_ge {S : Finset ℕ} {β T : ℝ}
    (hβ : β < 0) (hT : 0 < T) (hS : ∀ j ∈ S, T ≤ (2 : ℝ) ^ j) :
    ∑ j ∈ S, ((2 : ℝ) ^ j) ^ β ≤ (1 - (2 : ℝ) ^ β)⁻¹ * T ^ β := by
  have hρ0 : 0 ≤ (2 : ℝ) ^ β := Real.rpow_nonneg (by norm_num) _
  have hρ1 : (2 : ℝ) ^ β < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) hβ
  by_cases hne : S.Nonempty
  · set j₀ := S.min' hne
    have hj₀ : j₀ ∈ S := Finset.min'_mem S hne
    set N := S.max' hne - j₀ + 1
    have hsub : S.image (· - j₀) ⊆ Finset.range N := by
      intro d hd
      rcases Finset.mem_image.mp hd with ⟨j, hj, rfl⟩
      have hmin : j₀ ≤ j := Finset.min'_le S j hj
      have hmax : j ≤ S.max' hne := Finset.le_max' S j hj
      exact Finset.mem_range.mpr (by omega)
    have hinj : Set.InjOn (· - j₀) S := fun a ha b hb hab ↦ by
      have ha' : j₀ ≤ a := Finset.min'_le S a ha
      have hb' : j₀ ≤ b := Finset.min'_le S b hb
      dsimp only at hab
      omega
    have hterm : ∀ j ∈ S,
        ((2 : ℝ) ^ j) ^ β = ((2 : ℝ) ^ j₀) ^ β * ((2 : ℝ) ^ β) ^ (j - j₀) := fun j hj ↦ by
      have hle : j₀ ≤ j := Finset.min'_le S j hj
      rw [← Real.rpow_natCast (2 : ℝ) j, ← Real.rpow_mul (by norm_num),
        ← Real.rpow_natCast (2 : ℝ) j₀, ← Real.rpow_mul (by norm_num),
        ← Real.rpow_natCast ((2 : ℝ) ^ β) (j - j₀), ← Real.rpow_mul (by positivity),
        ← Real.rpow_add (by norm_num)]
      congr 1
      rw [Nat.cast_sub hle]
      ring
    have hmin_le : ((2 : ℝ) ^ j₀) ^ β ≤ T ^ β :=
      Real.rpow_le_rpow_of_nonpos hT (hS j₀ hj₀) hβ.le
    calc ∑ j ∈ S, ((2 : ℝ) ^ j) ^ β
        = ((2 : ℝ) ^ j₀) ^ β * ∑ j ∈ S, ((2 : ℝ) ^ β) ^ (j - j₀) := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl hterm
      _ = ((2 : ℝ) ^ j₀) ^ β * ∑ d ∈ S.image (· - j₀), ((2 : ℝ) ^ β) ^ d := by
          rw [Finset.sum_image hinj]
      _ ≤ ((2 : ℝ) ^ j₀) ^ β * ∑ d ∈ Finset.range N, ((2 : ℝ) ^ β) ^ d :=
          mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ pow_nonneg hρ0 _)
            (Real.rpow_nonneg (pow_nonneg (by norm_num) _) _)
      _ ≤ ((2 : ℝ) ^ j₀) ^ β * (1 - (2 : ℝ) ^ β)⁻¹ :=
          mul_le_mul_of_nonneg_left (geom_sum_rpow_le hρ0 hρ1 N)
            (Real.rpow_nonneg (pow_nonneg (by norm_num) _) _)
      _ ≤ T ^ β * (1 - (2 : ℝ) ^ β)⁻¹ :=
          mul_le_mul_of_nonneg_right hmin_le (inv_nonneg.mpr (sub_pos.mpr hρ1).le)
      _ = (1 - (2 : ℝ) ^ β)⁻¹ * T ^ β := mul_comm _ _
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.sum_empty]
    exact mul_nonneg (inv_nonneg.mpr (sub_pos.mpr hρ1).le) (Real.rpow_nonneg hT.le _)

private lemma paraboloidLpNorm_two_ffFourier_le_ffLpNorm_one
    {F : Type*} [CommRing F] [Fintype F] [DecidableEq F] {m : ℕ}
    (e : AddChar F ℂ) (g : (Fin m → F) × F → ℂ) :
    paraboloidLpNorm 2 (ffFourier e g) ≤ ffLpNorm 1 g := by
  have hcard_pos : (0 : ℝ) < Fintype.card F := Nat.cast_pos.mpr Fintype.card_pos
  have hpt : ∀ ξ : (Fin m → F) × F, ‖ffFourier e g ξ‖ ≤ ffLpNorm 1 g := fun ξ ↦ by
    rw [ffFourier_def, ffLpNorm_one]
    calc ‖∑ x : (Fin m → F) × F, g x * e (-(dotProdExt x ξ))‖
        ≤ ∑ x : (Fin m → F) × F, ‖g x * e (-(dotProdExt x ξ))‖ := norm_sum_le _ _
      _ = ∑ x : (Fin m → F) × F, ‖g x‖ :=
          Finset.sum_congr rfl fun x _ ↦ by rw [norm_mul, norm_addChar_eq_one, mul_one]
  have hsq : paraboloidLpNorm 2 (ffFourier e g) ^ 2 ≤ ffLpNorm 1 g ^ 2 := by
    rw [paraboloidLpNorm_two_sq]
    calc (Fintype.card F : ℝ) ^ (-(m : ℝ)) * ∑ ξ ∈ paraboloid F m, ‖ffFourier e g ξ‖ ^ 2
        ≤ (Fintype.card F : ℝ) ^ (-(m : ℝ)) * ∑ _ξ ∈ paraboloid F m, ffLpNorm 1 g ^ 2 :=
          mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum fun ξ _ ↦ pow_le_pow_left₀ (norm_nonneg _) (hpt ξ) 2)
            (Real.rpow_nonneg hcard_pos.le _)
      _ = (Fintype.card F : ℝ) ^ (-(m : ℝ)) *
            ((Fintype.card F : ℝ) ^ (m : ℝ) * ffLpNorm 1 g ^ 2) := by
          rw [Finset.sum_const, card_paraboloid, nsmul_eq_mul, Nat.cast_pow, Real.rpow_natCast]
      _ = ffLpNorm 1 g ^ 2 := by
          rw [← mul_assoc, ← Real.rpow_add hcard_pos, neg_add_cancel, Real.rpow_zero, one_mul]
  nlinarith [paraboloidLpNorm_nonneg 2 (ffFourier e g), ffLpNorm_nonneg 1 g]

private lemma paraboloidLpNorm_two_ffFourier_le_of_dyadic_scale
    {F : Type*} [CommRing F] [Fintype F] [DecidableEq F] {m : ℕ}
    (e : AddChar F ℂ) {s : ℝ} (hs : 0 < s) (Ψ : ℕ → ℝ) (hΨ_nn : ∀ j, 0 ≤ Ψ j)
    {C_res : ℝ}
    (hC_res : 1 + ∑ j ∈ Finset.range (Nat.log 2 (Fintype.card F ^ (m + 1)) + 1),
        4 * ((2 : ℝ) ^ j) ^ (-(1 / s)) * Ψ j ≤ C_res)
    (hpiece : ∀ (A : Finset ((Fin m → F) × F)) (M : ℝ) (h : (Fin m → F) × F → ℂ),
      0 ≤ M → (∀ x, ‖h x‖ ≤ if x ∈ A then M else 0) → A.Nonempty →
      paraboloidLpNorm 2 (ffFourier e h) ≤ M * Ψ (Nat.log 2 A.card))
    (g : (Fin m → F) × F → ℂ) :
    paraboloidLpNorm 2 (ffFourier e g) ≤ C_res * ffLpNorm s g := by
  classical
  by_cases hg0 : g = 0
  · subst hg0
    rw [show ffFourier e (0 : (Fin m → F) × F → ℂ) = 0 by ext ξ; simp,
      paraboloidLpNorm_zero (by norm_num), ffLpNorm_zero hs.ne', mul_zero]
  have hng_pos : 0 < ffLpNorm s g :=
    lt_of_le_of_ne (ffLpNorm_nonneg s g)
      (Ne.symm (mt (ffLpNorm_eq_zero_iff hs g).mp hg0))
  set f : (Fin m → F) × F → ℂ := ((ffLpNorm s g)⁻¹ : ℂ) • g
  have hnf : ffLpNorm s f = 1 := by
    rw [ffLpNorm_smul hs, norm_inv, Complex.norm_real, Real.norm_of_nonneg hng_pos.le,
      inv_mul_cancel₀ hng_pos.ne']
  have hf_le1 : ∀ x, ‖f x‖ ≤ 1 := fun x ↦ hnf ▸ norm_le_ffLpNorm hs f x
  set K : ℕ := Nat.log 2 (Fintype.card F ^ (m + 1)) + 1
  let A : ℕ → Finset ((Fin m → F) × F) := fun k ↦
    Finset.univ.filter fun x ↦
      (2 : ℝ) ^ (-((k + 1 : ℕ) : ℤ)) < ‖f x‖ ∧ ‖f x‖ ≤ (2 : ℝ) ^ (-(k : ℤ))
  let piece : ℕ → (Fin m → F) × F → ℂ := fun k x ↦ if x ∈ A k then f x else 0
  let tail : (Fin m → F) × F → ℂ := fun x ↦
    if ‖f x‖ ≤ (2 : ℝ) ^ (-(K : ℤ)) then f x else 0
  have hdecomp : f = (∑ k ∈ Finset.range K, piece k) + tail := by
    ext x
    rw [Pi.add_apply, Finset.sum_apply]
    by_cases hx : ‖f x‖ ≤ (2 : ℝ) ^ (-(K : ℤ))
    · have htail : tail x = f x := ite_eq_left_iff.mpr fun h ↦ absurd hx h
      have hsum0 : ∑ k ∈ Finset.range K, piece k x = 0 := by
        refine Finset.sum_eq_zero fun k hk ↦ ?_
        have hk1 : k + 1 ≤ K := Finset.mem_range.mp hk
        have hpow_le : (2 : ℝ) ^ (-(K : ℤ)) ≤ (2 : ℝ) ^ (-((k + 1 : ℕ) : ℤ)) := by
          rw [zpow_neg, zpow_neg, zpow_natCast, zpow_natCast]
          exact inv_anti₀ (by positivity) (pow_le_pow_right₀ (by norm_num) hk1)
        have hnot : x ∉ A k := by
          simp only [A, Finset.mem_filter, Finset.mem_univ, true_and, not_and]
          intro hlt
          exfalso
          linarith
        exact ite_eq_right_iff.mpr fun hmem ↦ absurd hmem hnot
      rw [htail, hsum0, zero_add]
    · have htail : tail x = 0 := ite_eq_right_iff.mpr fun h ↦ absurd h hx
      have hgt : (2 : ℝ) ^ (-(K : ℤ)) < ‖f x‖ := lt_of_not_ge hx
      have hK_eq : (-((K - 1 + 1 : ℕ) : ℤ)) = -(K : ℤ) := by omega
      have hex : ∃ j : ℕ, (2 : ℝ) ^ (-((j + 1 : ℕ) : ℤ)) < ‖f x‖ :=
        ⟨K - 1, by rw [hK_eq]; exact hgt⟩
      let k₀ := Nat.find hex
      have hk₀_lt : k₀ < K := by
        have hle : k₀ ≤ K - 1 := Nat.find_min' hex (by rw [hK_eq]; exact hgt)
        omega
      have hk₀_lo : (2 : ℝ) ^ (-((k₀ + 1 : ℕ) : ℤ)) < ‖f x‖ := Nat.find_spec hex
      have hk₀_hi : ‖f x‖ ≤ (2 : ℝ) ^ (-(k₀ : ℤ)) := by
        cases hk : k₀ with
        | zero => simpa using hf_le1 x
        | succ j => exact not_lt.mp (Nat.find_min hex (show j < k₀ by omega))
      have huniq : ∀ k, x ∈ A k ↔ k = k₀ := fun k ↦ by
        simp only [A, Finset.mem_filter, Finset.mem_univ, true_and]
        refine ⟨fun ⟨hlo, hhi⟩ ↦ by_contra fun hne ↦ ?_,
          fun h ↦ h ▸ ⟨hk₀_lo, hk₀_hi⟩⟩
        rcases lt_or_gt_of_ne hne with hlt | hgt'
        · have : (2 : ℝ) ^ (-(k₀ : ℤ)) ≤ (2 : ℝ) ^ (-((k + 1 : ℕ) : ℤ)) := by
            rw [zpow_neg, zpow_neg, zpow_natCast, zpow_natCast]
            exact inv_anti₀ (by positivity) (pow_le_pow_right₀ (by norm_num) hlt)
          linarith
        · have : (2 : ℝ) ^ (-(k : ℤ)) ≤ (2 : ℝ) ^ (-((k₀ + 1 : ℕ) : ℤ)) := by
            rw [zpow_neg, zpow_neg, zpow_natCast, zpow_natCast]
            exact inv_anti₀ (by positivity) (pow_le_pow_right₀ (by norm_num) hgt')
          linarith
      have hsum_k₀ : ∑ k ∈ Finset.range K, piece k x = f x := by
        rw [Finset.sum_eq_single k₀]
        · exact ite_eq_left_iff.mpr fun h ↦ absurd ((huniq k₀).mpr rfl) h
        · intro k _ hk
          exact ite_eq_right_iff.mpr fun hmem ↦ absurd ((huniq k).mp hmem) hk
        · intro hk; exact absurd (Finset.mem_range.mpr hk₀_lt) hk
      rw [hsum_k₀, htail, add_zero]
  have htail_le : paraboloidLpNorm 2 (ffFourier e tail) ≤ 1 := by
    refine (paraboloidLpNorm_two_ffFourier_le_ffLpNorm_one e tail).trans ?_
    rw [ffLpNorm_one]
    calc ∑ x : (Fin m → F) × F, ‖tail x‖
        ≤ ∑ _x : (Fin m → F) × F, (2 : ℝ) ^ (-(K : ℤ)) := by
          refine Finset.sum_le_sum fun x _ ↦ ?_
          dsimp only [tail]
          split_ifs with h
          · exact h
          · rw [norm_zero]; exact zpow_nonneg (by norm_num) _
      _ = ((Fintype.card F ^ (m + 1) : ℕ) : ℝ) * (2 : ℝ) ^ (-(K : ℤ)) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fun,
            Fintype.card_fin, pow_succ, nsmul_eq_mul]
      _ ≤ 1 := by
          rw [zpow_neg, zpow_natCast, ← div_eq_mul_inv, div_le_one (by positivity)]
          exact_mod_cast (Nat.lt_pow_succ_log_self (by decide : 1 < 2) _).le
  have hpiece_empty : ∀ k, ¬ (A k).Nonempty →
      paraboloidLpNorm 2 (ffFourier e (piece k)) = 0 := fun k hne ↦ by
    have hemp : A k = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
    have hp0 : piece k = 0 := by ext x; simp [piece, hemp]
    rw [hp0, show ffFourier e (0 : (Fin m → F) × F → ℂ) = 0 by ext ξ; simp,
      paraboloidLpNorm_zero (by norm_num)]
  have hmaps : ∀ k ∈ (Finset.range K).filter (fun k ↦ (A k).Nonempty),
      Nat.log 2 (A k).card ∈ Finset.range K := fun k _ ↦ by
    have hcard_le : (A k).card ≤ Fintype.card F ^ (m + 1) := by
      calc (A k).card ≤ Fintype.card ((Fin m → F) × F) := Finset.card_le_univ _
        _ = Fintype.card F ^ (m + 1) := by
            simp [Fintype.card_prod, pow_succ]
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.log_mono_right hcard_le))
  have hfib_sum :
      ∑ k ∈ Finset.range K, paraboloidLpNorm 2 (ffFourier e (piece k)) =
        ∑ j ∈ Finset.range K,
          ∑ k ∈ ((Finset.range K).filter (fun k ↦ (A k).Nonempty)).filter
              (fun k ↦ Nat.log 2 (A k).card = j),
            paraboloidLpNorm 2 (ffFourier e (piece k)) := by
    have hfilt : ∑ k ∈ Finset.range K, paraboloidLpNorm 2 (ffFourier e (piece k)) =
        ∑ k ∈ (Finset.range K).filter (fun k ↦ (A k).Nonempty),
          paraboloidLpNorm 2 (ffFourier e (piece k)) := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      by_cases hne : (A k).Nonempty
      · exact (ite_eq_left_iff.mpr fun h ↦ absurd hne h).symm
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hne, hpiece_empty k hne]
    rw [hfilt, ← Finset.sum_fiberwise_of_maps_to hmaps]
  have hgroup_le : ∀ j ∈ Finset.range K,
      ∑ k ∈ ((Finset.range K).filter (fun k ↦ (A k).Nonempty)).filter
          (fun k ↦ Nat.log 2 (A k).card = j),
        paraboloidLpNorm 2 (ffFourier e (piece k)) ≤
          4 * ((2 : ℝ) ^ j) ^ (-(1 / s)) * Ψ j := by
    intro j _
    set Sj := ((Finset.range K).filter (fun k ↦ (A k).Nonempty)).filter
      (fun k ↦ Nat.log 2 (A k).card = j)
    have hk_bound : ∀ k ∈ Sj, (2 : ℝ) ^ (-(k : ℤ)) ≤ 2 * ((2 : ℝ) ^ j) ^ (-(1 / s)) := by
      intro k hk
      have hk_mem := Finset.mem_filter.mp hk
      have hne : (A k).Nonempty := (Finset.mem_filter.mp hk_mem.1).2
      have hj_eq : Nat.log 2 (A k).card = j := hk_mem.2
      have h2j_le : (2 : ℝ) ^ j ≤ ((A k).card : ℝ) := by
        rw [← hj_eq]
        exact_mod_cast Nat.pow_log_le_self 2 (Finset.card_ne_zero.mpr hne)
      have hcheb : ((A k).card : ℝ) * ((2 : ℝ) ^ (-((k + 1 : ℕ) : ℤ))) ^ s ≤ 1 := by
        calc ((A k).card : ℝ) * ((2 : ℝ) ^ (-((k + 1 : ℕ) : ℤ))) ^ s
            = ∑ _x ∈ A k, ((2 : ℝ) ^ (-((k + 1 : ℕ) : ℤ))) ^ s := by
              rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ ∑ x ∈ A k, ‖f x‖ ^ s := Finset.sum_le_sum fun x hx ↦
              Real.rpow_le_rpow (zpow_nonneg (by norm_num) _)
                (Finset.mem_filter.mp hx).2.1.le hs.le
          _ ≤ ∑ x : (Fin m → F) × F, ‖f x‖ ^ s :=
              Finset.sum_le_univ_sum_of_nonneg fun x ↦ Real.rpow_nonneg (norm_nonneg (f x)) s
          _ = 1 := by rw [← ffLpNorm_rpow hs.ne' f, hnf, Real.one_rpow]
      have h2j_cheb : (2 : ℝ) ^ j * ((2 : ℝ) ^ (-((k + 1 : ℕ) : ℤ))) ^ s ≤ 1 :=
        (mul_le_mul_of_nonneg_right h2j_le (Real.rpow_nonneg (zpow_nonneg (by norm_num) _) _)).trans
          hcheb
      have hrpow_le :
          ((2 : ℝ) ^ j) ^ (1 / s) * (2 : ℝ) ^ (-((k + 1 : ℕ) : ℤ)) ≤ 1 := by
        have h1 := Real.rpow_le_rpow (by positivity) h2j_cheb (one_div_pos.mpr hs).le
        rw [Real.one_rpow, Real.mul_rpow (pow_nonneg (by norm_num) _)
            (Real.rpow_nonneg (zpow_nonneg (by norm_num) _) _),
          ← Real.rpow_mul (zpow_nonneg (by norm_num) _), mul_one_div_cancel hs.ne',
          Real.rpow_one] at h1
        exact h1
      have h2j_pos : (0 : ℝ) < (2 : ℝ) ^ j := pow_pos (by norm_num) j
      have hk1_le : (2 : ℝ) ^ (-((k + 1 : ℕ) : ℤ)) ≤ ((2 : ℝ) ^ j) ^ (-(1 / s)) := by
        rw [Real.rpow_neg h2j_pos.le, inv_eq_one_div, le_div_iff₀ (Real.rpow_pos_of_pos h2j_pos _),
          mul_comm]
        exact hrpow_le
      have hdouble : (2 : ℝ) ^ (-(k : ℤ)) = 2 * (2 : ℝ) ^ (-((k + 1 : ℕ) : ℤ)) := by
        rw [zpow_neg, zpow_neg, zpow_natCast, zpow_natCast, pow_succ']
        field_simp
      linarith
    have hterm_le : ∀ k ∈ Sj,
        paraboloidLpNorm 2 (ffFourier e (piece k)) ≤ (2 : ℝ) ^ (-(k : ℤ)) * Ψ j := by
      intro k hk
      have hk_mem := Finset.mem_filter.mp hk
      have hne : (A k).Nonempty := (Finset.mem_filter.mp hk_mem.1).2
      have hj_eq : Nat.log 2 (A k).card = j := hk_mem.2
      have hbound : ∀ x, ‖piece k x‖ ≤ if x ∈ A k then (2 : ℝ) ^ (-(k : ℤ)) else 0 := fun x ↦ by
        dsimp only [piece]
        split_ifs with hx
        · exact (Finset.mem_filter.mp hx).2.2
        · rw [norm_zero]
      have hp := hpiece (A k) ((2 : ℝ) ^ (-(k : ℤ))) (piece k) (zpow_nonneg (by norm_num) _)
        hbound hne
      rwa [hj_eq] at hp
    calc ∑ k ∈ Sj, paraboloidLpNorm 2 (ffFourier e (piece k))
        ≤ ∑ k ∈ Sj, (2 : ℝ) ^ (-(k : ℤ)) * Ψ j := Finset.sum_le_sum hterm_le
      _ = (∑ k ∈ Sj, (2 : ℝ) ^ (-(k : ℤ))) * Ψ j := by rw [← Finset.sum_mul]
      _ ≤ (2 * (2 * ((2 : ℝ) ^ j) ^ (-(1 / s)))) * Ψ j :=
          mul_le_mul_of_nonneg_right
            (sum_two_zpow_neg_le_of_le (by positivity) hk_bound) (hΨ_nn j)
      _ = 4 * ((2 : ℝ) ^ j) ^ (-(1 / s)) * Ψ j := by ring
  have hf_bound : paraboloidLpNorm 2 (ffFourier e f) ≤ C_res := by
    have hff : ffFourier e f = (∑ k ∈ Finset.range K, ffFourier e (piece k)) +
        ffFourier e tail := by
      ext ξ
      rw [hdecomp, ffFourier_add, ffFourier_sum, Pi.add_apply, Finset.sum_apply]
    calc paraboloidLpNorm 2 (ffFourier e f)
        ≤ paraboloidLpNorm 2 (∑ k ∈ Finset.range K, ffFourier e (piece k)) +
            paraboloidLpNorm 2 (ffFourier e tail) := by
          rw [hff]; exact paraboloidLpNorm_two_add_le _ _
      _ ≤ (∑ k ∈ Finset.range K, paraboloidLpNorm 2 (ffFourier e (piece k))) + 1 :=
          add_le_add (paraboloidLpNorm_two_sum_le _ _) htail_le
      _ = 1 + ∑ j ∈ Finset.range K,
            ∑ k ∈ ((Finset.range K).filter (fun k ↦ (A k).Nonempty)).filter
                (fun k ↦ Nat.log 2 (A k).card = j),
              paraboloidLpNorm 2 (ffFourier e (piece k)) := by rw [hfib_sum, add_comm]
      _ ≤ 1 + ∑ j ∈ Finset.range K, 4 * ((2 : ℝ) ^ j) ^ (-(1 / s)) * Ψ j :=
          add_le_add le_rfl (Finset.sum_le_sum hgroup_le)
      _ ≤ C_res := hC_res
  let c : ℂ := ((ffLpNorm s g : ℝ) : ℂ)
  have hg_eq : g = c • f := by
    ext x
    simp only [c, f, Pi.smul_apply, smul_eq_mul, ← mul_assoc, ← Complex.ofReal_inv,
      ← Complex.ofReal_mul, mul_inv_cancel₀ hng_pos.ne', Complex.ofReal_one, one_mul]
  have hnorm_g : paraboloidLpNorm 2 (ffFourier e g) =
      ffLpNorm s g * paraboloidLpNorm 2 (ffFourier e f) := by
    have hff_smul : ffFourier e (c • f) = c • ffFourier e f := by
      ext ξ; exact ffFourier_smul e c f ξ
    conv_lhs => rw [hg_eq, hff_smul]
    rw [paraboloidLpNorm_two_smul]
    simp only [c, Complex.norm_real, Real.norm_of_nonneg hng_pos.le]
  rw [hnorm_g, mul_comm]
  exact mul_le_mul_of_nonneg_right hf_bound hng_pos.le

end BourgainDyadicEngine

/-! ### 4. Four-Dimensional Endpoint Extension (`r = 28 / 9`) -/

section DimFourEndpoint

/-- Sharp four-dimensional paraboloid Fourier extension bound ($d = 4$, $m = 3$, zero
$\varepsilon$ loss): there exists a field-independent constant $C > 0$ such that
$\|(f\,d\sigma)^\vee\|_{L^{28 / 9}(F^3 \times F)} \le C\,\|f\|_{L^2(P_4, d\sigma)}$
uniformly over all finite fields of odd characteristic. -/
theorem paraboloidExt_dim_four_28_9_le :
    ∃ C > (0 : ℝ), ∀ {F : Type*} [Field F] [Fintype F] [DecidableEq F],
      ringChar F ≠ 2 → ∀ {e : AddChar F ℂ}, e.IsPrimitive →
      ∀ f : (Fin 3 → F) × F → ℂ,
        ffLpNorm (28 / 9) (paraboloidExt e f) ≤ C * paraboloidLpNorm 2 f := by
  let C : ℝ :=
    1 + 24 * (1 - (2 : ℝ) ^ (-(5 / 28 : ℝ)))⁻¹ +
      8 * (1 - (2 : ℝ) ^ (-(9 / 28 : ℝ)))⁻¹ +
      16 * (1 - (2 : ℝ) ^ (-(1 / 14 : ℝ)))⁻¹ +
      16 * (1 - (2 : ℝ) ^ (-(3 / 56 : ℝ)))⁻¹
  have hd5 : 0 < 1 - (2 : ℝ) ^ (-(5 / 28 : ℝ)) :=
    sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num))
  have hd9 : 0 < 1 - (2 : ℝ) ^ (-(9 / 28 : ℝ)) :=
    sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num))
  have hd14 : 0 < 1 - (2 : ℝ) ^ (-(1 / 14 : ℝ)) :=
    sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num))
  have hd56 : 0 < 1 - (2 : ℝ) ^ (-(3 / 56 : ℝ)) :=
    sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num))
  have hC_pos : 0 < C := by dsimp only [C]; positivity
  have hconj : ((28 / 9 : ℝ)).HolderConjugate (28 / 19) := by
    rw [Real.holderConjugate_iff]; constructor <;> norm_num
  refine ⟨C, hC_pos, fun {F} _ _ _ hF {e} he ↦
    (paraboloidExt_bound_iff_ffFourier_bound e hconj hC_pos.le).mpr fun g ↦ ?_⟩
  set q : ℝ := (Fintype.card F : ℝ)
  have hq_pos : 0 < q := Nat.cast_pos.mpr Fintype.card_pos
  have hq1 : 1 ≤ q := Nat.one_le_cast.mpr Fintype.card_pos
  let Ψ : ℕ → ℝ := fun j ↦
    let X : ℝ := (2 : ℝ) ^ j
    if X ≤ q ^ (7 / 3 : ℝ) then
      2 * X ^ (1 / 2 : ℝ) + 2 * q ^ (-3 / 4 : ℝ) * X
    else if X ≤ q ^ (3 : ℝ) then
      2 * X ^ (1 / 2 : ℝ) + 4 * q ^ (-1 / 4 : ℝ) * X ^ (3 / 4 : ℝ) +
        4 * q ^ (1 / 8 : ℝ) * X ^ (5 / 8 : ℝ)
    else
      2 * q ^ (1 / 2 : ℝ) * X ^ (1 / 2 : ℝ)
  have hΨ_nn : ∀ j, 0 ≤ Ψ j := fun j ↦ by dsimp only [Ψ]; split_ifs <;> positivity
  have hpiece : ∀ (A : Finset ((Fin 3 → F) × F)) (M : ℝ) (h : (Fin 3 → F) × F → ℂ),
      0 ≤ M → (∀ x, ‖h x‖ ≤ if x ∈ A then M else 0) → A.Nonempty →
      paraboloidLpNorm 2 (ffFourier e h) ≤ M * Ψ (Nat.log 2 A.card) := by
    intro A M h hM hh _
    set j := Nat.log 2 A.card
    set X : ℝ := (2 : ℝ) ^ j
    have hX_nn : 0 ≤ X := by positivity
    have hA_le : (A.card : ℝ) ≤ 2 * X := by
      have hle : A.card ≤ 2 * 2 ^ j := by
        simpa [pow_succ'] using (Nat.lt_pow_succ_log_self (by decide : 1 < 2) A.card).le
      simpa only [X, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using
        (Nat.cast_le (α := ℝ)).mpr hle
    have hc12 : (A.card : ℝ) ^ (1 / 2 : ℝ) ≤ 2 * X ^ (1 / 2 : ℝ) :=
      (Real.rpow_le_rpow (Nat.cast_nonneg _) hA_le (by norm_num)).trans
        (rpow_two_mul_le hX_nn (by norm_num))
    have hc34 : (A.card : ℝ) ^ (3 / 4 : ℝ) ≤ 2 * X ^ (3 / 4 : ℝ) :=
      (Real.rpow_le_rpow (Nat.cast_nonneg _) hA_le (by norm_num)).trans
        (rpow_two_mul_le hX_nn (by norm_num))
    have hc58 : (A.card : ℝ) ^ (5 / 8 : ℝ) ≤ 2 * X ^ (5 / 8 : ℝ) :=
      (Real.rpow_le_rpow (Nat.cast_nonneg _) hA_le (by norm_num)).trans
        (rpow_two_mul_le hX_nn (by norm_num))
    have h2_18 : (2 : ℝ) ^ (1 / 8 : ℝ) ≤ 2 := two_rpow_le_two (by norm_num)
    dsimp only [Ψ]
    change paraboloidLpNorm 2 (ffFourier e h) ≤ M *
      if X ≤ q ^ (7 / 3 : ℝ) then
        2 * X ^ (1 / 2 : ℝ) + 2 * q ^ (-3 / 4 : ℝ) * X
      else if X ≤ q ^ (3 : ℝ) then
        2 * X ^ (1 / 2 : ℝ) + 4 * q ^ (-1 / 4 : ℝ) * X ^ (3 / 4 : ℝ) +
          4 * q ^ (1 / 8 : ℝ) * X ^ (5 / 8 : ℝ)
      else
        2 * q ^ (1 / 2 : ℝ) * X ^ (1 / 2 : ℝ)
    split_ifs with h1 h2
    · have hst := paraboloidLpNorm_two_ffFourier_le_add_ffLpNorm_one (m := 3) hF he h
      rw [show -((3 : ℕ) : ℝ) / 4 = -3 / 4 by norm_num] at hst
      have hh2 : ffLpNorm 2 h ≤ M * (2 * X ^ (1 / 2 : ℝ)) :=
        (ffLpNorm_le_of_support_bound (by norm_num) hM hh).trans
          (mul_le_mul_of_nonneg_left hc12 hM)
      have hh1 : ffLpNorm 1 h ≤ M * (2 * X) := by
        have h1 := ffLpNorm_le_of_support_bound (r := 1) (by norm_num) hM hh
        rw [div_one, Real.rpow_one] at h1
        exact h1.trans (mul_le_mul_of_nonneg_left hA_le hM)
      have hmul := mul_le_mul_of_nonneg_left hh1 (Real.rpow_nonneg hq_pos.le (-3 / 4 : ℝ))
      linarith
    · have hsl := paraboloidLpNorm_two_ffFourier_le_slice_energy (m := 3) (by norm_num) hF
        (Or.inl (by decide)) he hM hh
      rw [show (-((3 - 1 : ℕ) : ℝ)) / 8 = -1 / 4 by norm_num,
        show (5 - ((3 : ℕ) : ℝ)) / 16 = 1 / 8 by norm_num] at hsl
      have h2m : (2 : ℝ) ^ (1 / 8 : ℝ) * M ≤ 2 * M := mul_le_mul_of_nonneg_right h2_18 hM
      have hm1 : M * (A.card : ℝ) ^ (1 / 2 : ℝ) ≤ M * (2 * X ^ (1 / 2 : ℝ)) :=
        mul_le_mul_of_nonneg_left hc12 hM
      have hm2 : q ^ (-1 / 4 : ℝ) * (A.card : ℝ) ^ (3 / 4 : ℝ) ≤
          2 * q ^ (-1 / 4 : ℝ) * X ^ (3 / 4 : ℝ) := by
        have := mul_le_mul_of_nonneg_left hc34 (Real.rpow_nonneg hq_pos.le (-1 / 4 : ℝ))
        linarith
      have hm3 : q ^ (1 / 8 : ℝ) * (A.card : ℝ) ^ (5 / 8 : ℝ) ≤
          2 * q ^ (1 / 8 : ℝ) * X ^ (5 / 8 : ℝ) := by
        have := mul_le_mul_of_nonneg_left hc58 (Real.rpow_nonneg hq_pos.le (1 / 8 : ℝ))
        linarith
      have hsum_nn : 0 ≤ q ^ (-1 / 4 : ℝ) * (A.card : ℝ) ^ (3 / 4 : ℝ) +
          q ^ (1 / 8 : ℝ) * (A.card : ℝ) ^ (5 / 8 : ℝ) := by positivity
      have hmid : (2 : ℝ) ^ (1 / 8 : ℝ) * M *
            (q ^ (-1 / 4 : ℝ) * (A.card : ℝ) ^ (3 / 4 : ℝ) +
              q ^ (1 / 8 : ℝ) * (A.card : ℝ) ^ (5 / 8 : ℝ)) ≤
          2 * M * (2 * q ^ (-1 / 4 : ℝ) * X ^ (3 / 4 : ℝ) +
            2 * q ^ (1 / 8 : ℝ) * X ^ (5 / 8 : ℝ)) :=
        mul_le_mul h2m (add_le_add hm2 hm3) hsum_nn (by positivity)
      linarith
    · have hp := paraboloidLpNorm_two_ffFourier_le (m := 3) he h
      have hh2 : ffLpNorm 2 h ≤ M * (2 * X ^ (1 / 2 : ℝ)) :=
        (ffLpNorm_le_of_support_bound (by norm_num) hM hh).trans
          (mul_le_mul_of_nonneg_left hc12 hM)
      exact (hp.trans (mul_le_mul_of_nonneg_left hh2 (by positivity))).trans_eq (by ring)
  set K : ℕ := Nat.log 2 (Fintype.card F ^ (3 + 1)) + 1
  set J₁ := (Finset.range K).filter fun j ↦ (2 : ℝ) ^ j ≤ q ^ (7 / 3 : ℝ)
  set J₂ := (Finset.range K).filter fun j ↦ ¬ (2 : ℝ) ^ j ≤ q ^ (7 / 3 : ℝ) ∧
    (2 : ℝ) ^ j ≤ q ^ (3 : ℝ)
  set J₃ := (Finset.range K).filter fun j ↦ ¬ (2 : ℝ) ^ j ≤ q ^ (7 / 3 : ℝ) ∧
    ¬ (2 : ℝ) ^ j ≤ q ^ (3 : ℝ)
  let t₁ : ℕ → ℝ := fun j ↦
    8 * ((2 : ℝ) ^ j) ^ (-(5 / 28 : ℝ)) + 8 * q ^ (-3 / 4 : ℝ) * ((2 : ℝ) ^ j) ^ (9 / 28 : ℝ)
  let t₂ : ℕ → ℝ := fun j ↦
    8 * ((2 : ℝ) ^ j) ^ (-(5 / 28 : ℝ)) +
      16 * q ^ (-1 / 4 : ℝ) * ((2 : ℝ) ^ j) ^ (1 / 14 : ℝ) +
      16 * q ^ (1 / 8 : ℝ) * ((2 : ℝ) ^ j) ^ (-(3 / 56 : ℝ))
  let t₃ : ℕ → ℝ := fun j ↦ 8 * q ^ (1 / 2 : ℝ) * ((2 : ℝ) ^ j) ^ (-(5 / 28 : ℝ))
  have hterm_le : ∀ j ∈ Finset.range K,
      4 * ((2 : ℝ) ^ j) ^ (-(1 / (28 / 19 : ℝ))) * Ψ j ≤
        (if j ∈ J₁ then t₁ j else 0) + (if j ∈ J₂ then t₂ j else 0) +
          (if j ∈ J₃ then t₃ j else 0) := by
    intro j hj
    have h2j_pos : (0 : ℝ) < (2 : ℝ) ^ j := pow_pos (by norm_num) j
    have hs_exp : -(1 / (28 / 19 : ℝ)) = -(19 / 28 : ℝ) := by norm_num
    rw [hs_exp]
    dsimp only [Ψ]
    by_cases h1 : (2 : ℝ) ^ j ≤ q ^ (7 / 3 : ℝ)
    · have hj1 : j ∈ J₁ := Finset.mem_filter.mpr ⟨hj, h1⟩
      have hj2 : j ∉ J₂ := fun h ↦ (Finset.mem_filter.mp h).2.1 h1
      have hj3 : j ∉ J₃ := fun h ↦ (Finset.mem_filter.mp h).2.1 h1
      rw [ite_eq_left_iff.mpr fun h ↦ absurd h1 h, ite_eq_left_iff.mpr fun h ↦ absurd hj1 h,
        ite_eq_right_iff.mpr fun h ↦ absurd h hj2, ite_eq_right_iff.mpr fun h ↦ absurd h hj3,
        add_zero, add_zero]
      dsimp only [t₁]
      have ha : ((2 : ℝ) ^ j) ^ (-(19 / 28 : ℝ)) * ((2 : ℝ) ^ j) ^ (1 / 2 : ℝ) =
          ((2 : ℝ) ^ j) ^ (-(5 / 28 : ℝ)) := by
        rw [← Real.rpow_add h2j_pos]; norm_num
      have hb : ((2 : ℝ) ^ j) ^ (-(19 / 28 : ℝ)) * ((2 : ℝ) ^ j) =
          ((2 : ℝ) ^ j) ^ (9 / 28 : ℝ) := by
        nth_rw 2 [← Real.rpow_one ((2 : ℝ) ^ j)]
        rw [← Real.rpow_add h2j_pos]; norm_num
      calc 4 * ((2 : ℝ) ^ j) ^ (-(19 / 28 : ℝ)) *
              (2 * ((2 : ℝ) ^ j) ^ (1 / 2 : ℝ) + 2 * q ^ (-3 / 4 : ℝ) * (2 : ℝ) ^ j)
          = 8 * (((2 : ℝ) ^ j) ^ (-(19 / 28 : ℝ)) * ((2 : ℝ) ^ j) ^ (1 / 2 : ℝ)) +
              8 * q ^ (-3 / 4 : ℝ) * (((2 : ℝ) ^ j) ^ (-(19 / 28 : ℝ)) * (2 : ℝ) ^ j) := by ring
        _ = 8 * ((2 : ℝ) ^ j) ^ (-(5 / 28 : ℝ)) +
              8 * q ^ (-3 / 4 : ℝ) * ((2 : ℝ) ^ j) ^ (9 / 28 : ℝ) := by rw [ha, hb]
        _ ≤ _ := le_rfl
    · by_cases h2 : (2 : ℝ) ^ j ≤ q ^ (3 : ℝ)
      · have hj1 : j ∉ J₁ := fun h ↦ h1 (Finset.mem_filter.mp h).2
        have hj2 : j ∈ J₂ := Finset.mem_filter.mpr ⟨hj, h1, h2⟩
        have hj3 : j ∉ J₃ := fun h ↦ (Finset.mem_filter.mp h).2.2 h2
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h h1, ite_eq_left_iff.mpr fun h ↦ absurd h2 h,
          ite_eq_right_iff.mpr fun h ↦ absurd h hj1, ite_eq_left_iff.mpr fun h ↦ absurd hj2 h,
          ite_eq_right_iff.mpr fun h ↦ absurd h hj3, zero_add, add_zero]
        dsimp only [t₂]
        have ha : ((2 : ℝ) ^ j) ^ (-(19 / 28 : ℝ)) * ((2 : ℝ) ^ j) ^ (1 / 2 : ℝ) =
            ((2 : ℝ) ^ j) ^ (-(5 / 28 : ℝ)) := by
          rw [← Real.rpow_add h2j_pos]; norm_num
        have hb : ((2 : ℝ) ^ j) ^ (-(19 / 28 : ℝ)) * ((2 : ℝ) ^ j) ^ (3 / 4 : ℝ) =
            ((2 : ℝ) ^ j) ^ (1 / 14 : ℝ) := by
          rw [← Real.rpow_add h2j_pos]; norm_num
        have hc : ((2 : ℝ) ^ j) ^ (-(19 / 28 : ℝ)) * ((2 : ℝ) ^ j) ^ (5 / 8 : ℝ) =
            ((2 : ℝ) ^ j) ^ (-(3 / 56 : ℝ)) := by
          rw [← Real.rpow_add h2j_pos]; norm_num
        calc 4 * ((2 : ℝ) ^ j) ^ (-(19 / 28 : ℝ)) *
                (2 * ((2 : ℝ) ^ j) ^ (1 / 2 : ℝ) +
                  4 * q ^ (-1 / 4 : ℝ) * ((2 : ℝ) ^ j) ^ (3 / 4 : ℝ) +
                  4 * q ^ (1 / 8 : ℝ) * ((2 : ℝ) ^ j) ^ (5 / 8 : ℝ))
            = 8 * (((2 : ℝ) ^ j) ^ (-(19 / 28 : ℝ)) * ((2 : ℝ) ^ j) ^ (1 / 2 : ℝ)) +
                16 * q ^ (-1 / 4 : ℝ) *
                  (((2 : ℝ) ^ j) ^ (-(19 / 28 : ℝ)) * ((2 : ℝ) ^ j) ^ (3 / 4 : ℝ)) +
                16 * q ^ (1 / 8 : ℝ) *
                  (((2 : ℝ) ^ j) ^ (-(19 / 28 : ℝ)) * ((2 : ℝ) ^ j) ^ (5 / 8 : ℝ)) := by ring
          _ = _ := by rw [ha, hb, hc]
          _ ≤ _ := le_rfl
      · have hj1 : j ∉ J₁ := fun h ↦ h1 (Finset.mem_filter.mp h).2
        have hj2 : j ∉ J₂ := fun h ↦ h2 (Finset.mem_filter.mp h).2.2
        have hj3 : j ∈ J₃ := Finset.mem_filter.mpr ⟨hj, h1, h2⟩
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h h1, ite_eq_right_iff.mpr fun h ↦ absurd h h2,
          ite_eq_right_iff.mpr fun h ↦ absurd h hj1, ite_eq_right_iff.mpr fun h ↦ absurd h hj2,
          ite_eq_left_iff.mpr fun h ↦ absurd hj3 h, zero_add, zero_add]
        dsimp only [t₃]
        have ha : ((2 : ℝ) ^ j) ^ (-(19 / 28 : ℝ)) * ((2 : ℝ) ^ j) ^ (1 / 2 : ℝ) =
            ((2 : ℝ) ^ j) ^ (-(5 / 28 : ℝ)) := by
          rw [← Real.rpow_add h2j_pos]; norm_num
        calc 4 * ((2 : ℝ) ^ j) ^ (-(19 / 28 : ℝ)) *
                (2 * q ^ (1 / 2 : ℝ) * ((2 : ℝ) ^ j) ^ (1 / 2 : ℝ))
            = 8 * q ^ (1 / 2 : ℝ) *
                (((2 : ℝ) ^ j) ^ (-(19 / 28 : ℝ)) * ((2 : ℝ) ^ j) ^ (1 / 2 : ℝ)) := by ring
          _ = _ := by rw [ha]
          _ ≤ _ := le_rfl
  have hsumJ₁ : ∑ j ∈ J₁, t₁ j ≤
      8 * (1 - (2 : ℝ) ^ (-(5 / 28 : ℝ)))⁻¹ +
        8 * (1 - (2 : ℝ) ^ (-(9 / 28 : ℝ)))⁻¹ := by
    dsimp only [t₁]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    have ha : ∑ j ∈ J₁, ((2 : ℝ) ^ j) ^ (-(5 / 28 : ℝ)) ≤
        (1 - (2 : ℝ) ^ (-(5 / 28 : ℝ)))⁻¹ := by
      simpa using sum_two_pow_rpow_le_of_ge (S := J₁) (β := -(5 / 28 : ℝ)) (T := 1)
        (by norm_num) one_pos fun j _ ↦ one_le_pow₀ (by norm_num)
    have hb : ∑ j ∈ J₁, ((2 : ℝ) ^ j) ^ (9 / 28 : ℝ) ≤
        (1 - (2 : ℝ) ^ (-(9 / 28 : ℝ)))⁻¹ * q ^ (3 / 4 : ℝ) := by
      have h := sum_two_pow_rpow_le_of_le (S := J₁) (α := 9 / 28) (T := q ^ (7 / 3 : ℝ))
        (by norm_num) (by positivity) fun j hj ↦ (Finset.mem_filter.mp hj).2
      rw [← Real.rpow_mul hq_pos.le, show (7 / 3 : ℝ) * (9 / 28 : ℝ) = 3 / 4 by norm_num] at h
      exact h
    have hb_mul : 8 * q ^ (-3 / 4 : ℝ) * ∑ j ∈ J₁, ((2 : ℝ) ^ j) ^ (9 / 28 : ℝ) ≤
        8 * (1 - (2 : ℝ) ^ (-(9 / 28 : ℝ)))⁻¹ := by
      calc 8 * q ^ (-3 / 4 : ℝ) * ∑ j ∈ J₁, ((2 : ℝ) ^ j) ^ (9 / 28 : ℝ)
          ≤ 8 * q ^ (-3 / 4 : ℝ) * ((1 - (2 : ℝ) ^ (-(9 / 28 : ℝ)))⁻¹ * q ^ (3 / 4 : ℝ)) :=
            mul_le_mul_of_nonneg_left hb (by positivity)
        _ = 8 * (1 - (2 : ℝ) ^ (-(9 / 28 : ℝ)))⁻¹ * (q ^ (-3 / 4 : ℝ) * q ^ (3 / 4 : ℝ)) := by
            ring
        _ = 8 * (1 - (2 : ℝ) ^ (-(9 / 28 : ℝ)))⁻¹ := by
            rw [← Real.rpow_add hq_pos, show (-3 / 4 : ℝ) + 3 / 4 = 0 by norm_num,
              Real.rpow_zero, mul_one]
    linarith [mul_le_mul_of_nonneg_left ha (by norm_num : (0 : ℝ) ≤ 8)]
  have hsumJ₂ : ∑ j ∈ J₂, t₂ j ≤
      8 * (1 - (2 : ℝ) ^ (-(5 / 28 : ℝ)))⁻¹ +
        16 * (1 - (2 : ℝ) ^ (-(1 / 14 : ℝ)))⁻¹ +
        16 * (1 - (2 : ℝ) ^ (-(3 / 56 : ℝ)))⁻¹ := by
    dsimp only [t₂]
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      ← Finset.mul_sum]
    have ha : ∑ j ∈ J₂, ((2 : ℝ) ^ j) ^ (-(5 / 28 : ℝ)) ≤
        (1 - (2 : ℝ) ^ (-(5 / 28 : ℝ)))⁻¹ := by
      simpa using sum_two_pow_rpow_le_of_ge (S := J₂) (β := -(5 / 28 : ℝ)) (T := 1)
        (by norm_num) one_pos fun j _ ↦ one_le_pow₀ (by norm_num)
    have hb : ∑ j ∈ J₂, ((2 : ℝ) ^ j) ^ (1 / 14 : ℝ) ≤
        (1 - (2 : ℝ) ^ (-(1 / 14 : ℝ)))⁻¹ * q ^ (3 / 14 : ℝ) := by
      have h := sum_two_pow_rpow_le_of_le (S := J₂) (α := 1 / 14) (T := q ^ (3 : ℝ))
        (by norm_num) (by positivity) fun j hj ↦ (Finset.mem_filter.mp hj).2.2
      rw [← Real.rpow_mul hq_pos.le, show (3 : ℝ) * (1 / 14 : ℝ) = 3 / 14 by norm_num] at h
      exact h
    have hb_mul : 16 * q ^ (-1 / 4 : ℝ) * ∑ j ∈ J₂, ((2 : ℝ) ^ j) ^ (1 / 14 : ℝ) ≤
        16 * (1 - (2 : ℝ) ^ (-(1 / 14 : ℝ)))⁻¹ := by
      have hq_le1 : q ^ (-1 / 4 : ℝ) * q ^ (3 / 14 : ℝ) ≤ 1 := by
        rw [← Real.rpow_add hq_pos]
        exact Real.rpow_le_one_of_one_le_of_nonpos hq1 (by norm_num)
      calc 16 * q ^ (-1 / 4 : ℝ) * ∑ j ∈ J₂, ((2 : ℝ) ^ j) ^ (1 / 14 : ℝ)
          ≤ 16 * q ^ (-1 / 4 : ℝ) * ((1 - (2 : ℝ) ^ (-(1 / 14 : ℝ)))⁻¹ * q ^ (3 / 14 : ℝ)) :=
            mul_le_mul_of_nonneg_left hb (by positivity)
        _ = 16 * (1 - (2 : ℝ) ^ (-(1 / 14 : ℝ)))⁻¹ *
              (q ^ (-1 / 4 : ℝ) * q ^ (3 / 14 : ℝ)) := by ring
        _ ≤ 16 * (1 - (2 : ℝ) ^ (-(1 / 14 : ℝ)))⁻¹ * 1 :=
            mul_le_mul_of_nonneg_left hq_le1 (by positivity)
        _ = 16 * (1 - (2 : ℝ) ^ (-(1 / 14 : ℝ)))⁻¹ := mul_one _
    have hc : ∑ j ∈ J₂, ((2 : ℝ) ^ j) ^ (-(3 / 56 : ℝ)) ≤
        (1 - (2 : ℝ) ^ (-(3 / 56 : ℝ)))⁻¹ * q ^ (-1 / 8 : ℝ) := by
      have h := sum_two_pow_rpow_le_of_ge (S := J₂) (β := -(3 / 56 : ℝ)) (T := q ^ (7 / 3 : ℝ))
        (by norm_num) (by positivity) fun j hj ↦ (not_le.mp (Finset.mem_filter.mp hj).2.1).le
      rw [← Real.rpow_mul hq_pos.le, show (7 / 3 : ℝ) * (-(3 / 56 : ℝ)) = -1 / 8 by norm_num] at h
      exact h
    have hc_mul : 16 * q ^ (1 / 8 : ℝ) * ∑ j ∈ J₂, ((2 : ℝ) ^ j) ^ (-(3 / 56 : ℝ)) ≤
        16 * (1 - (2 : ℝ) ^ (-(3 / 56 : ℝ)))⁻¹ := by
      calc 16 * q ^ (1 / 8 : ℝ) * ∑ j ∈ J₂, ((2 : ℝ) ^ j) ^ (-(3 / 56 : ℝ))
          ≤ 16 * q ^ (1 / 8 : ℝ) * ((1 - (2 : ℝ) ^ (-(3 / 56 : ℝ)))⁻¹ * q ^ (-1 / 8 : ℝ)) :=
            mul_le_mul_of_nonneg_left hc (by positivity)
        _ = 16 * (1 - (2 : ℝ) ^ (-(3 / 56 : ℝ)))⁻¹ * (q ^ (1 / 8 : ℝ) * q ^ (-1 / 8 : ℝ)) := by
            ring
        _ = 16 * (1 - (2 : ℝ) ^ (-(3 / 56 : ℝ)))⁻¹ := by
            rw [← Real.rpow_add hq_pos, show (1 / 8 : ℝ) + -1 / 8 = 0 by norm_num,
              Real.rpow_zero, mul_one]
    linarith [mul_le_mul_of_nonneg_left ha (by norm_num : (0 : ℝ) ≤ 8)]
  have hsumJ₃ : ∑ j ∈ J₃, t₃ j ≤ 8 * (1 - (2 : ℝ) ^ (-(5 / 28 : ℝ)))⁻¹ := by
    dsimp only [t₃]
    rw [← Finset.mul_sum]
    have ha : ∑ j ∈ J₃, ((2 : ℝ) ^ j) ^ (-(5 / 28 : ℝ)) ≤
        (1 - (2 : ℝ) ^ (-(5 / 28 : ℝ)))⁻¹ * q ^ (-15 / 28 : ℝ) := by
      have h := sum_two_pow_rpow_le_of_ge (S := J₃) (β := -(5 / 28 : ℝ)) (T := q ^ (3 : ℝ))
        (by norm_num) (by positivity) fun j hj ↦ (not_le.mp (Finset.mem_filter.mp hj).2.2).le
      rw [← Real.rpow_mul hq_pos.le, show (3 : ℝ) * (-(5 / 28 : ℝ)) = -15 / 28 by norm_num] at h
      exact h
    have hq_le1 : q ^ (1 / 2 : ℝ) * q ^ (-15 / 28 : ℝ) ≤ 1 := by
      rw [← Real.rpow_add hq_pos]
      exact Real.rpow_le_one_of_one_le_of_nonpos hq1 (by norm_num)
    calc 8 * q ^ (1 / 2 : ℝ) * ∑ j ∈ J₃, ((2 : ℝ) ^ j) ^ (-(5 / 28 : ℝ))
        ≤ 8 * q ^ (1 / 2 : ℝ) * ((1 - (2 : ℝ) ^ (-(5 / 28 : ℝ)))⁻¹ * q ^ (-15 / 28 : ℝ)) :=
          mul_le_mul_of_nonneg_left ha (by positivity)
      _ = 8 * (1 - (2 : ℝ) ^ (-(5 / 28 : ℝ)))⁻¹ * (q ^ (1 / 2 : ℝ) * q ^ (-15 / 28 : ℝ)) := by
          ring
      _ ≤ 8 * (1 - (2 : ℝ) ^ (-(5 / 28 : ℝ)))⁻¹ * 1 :=
          mul_le_mul_of_nonneg_left hq_le1 (by positivity)
      _ = 8 * (1 - (2 : ℝ) ^ (-(5 / 28 : ℝ)))⁻¹ := mul_one _
  have hC_res : 1 + ∑ j ∈ Finset.range K,
      4 * ((2 : ℝ) ^ j) ^ (-(1 / (28 / 19 : ℝ))) * Ψ j ≤ C := by
    have hsplit : ∑ j ∈ Finset.range K, 4 * ((2 : ℝ) ^ j) ^ (-(1 / (28 / 19 : ℝ))) * Ψ j ≤
        (∑ j ∈ J₁, t₁ j) + (∑ j ∈ J₂, t₂ j) + (∑ j ∈ J₃, t₃ j) := by
      calc ∑ j ∈ Finset.range K, 4 * ((2 : ℝ) ^ j) ^ (-(1 / (28 / 19 : ℝ))) * Ψ j
          ≤ ∑ j ∈ Finset.range K, ((if j ∈ J₁ then t₁ j else 0) +
              (if j ∈ J₂ then t₂ j else 0) + (if j ∈ J₃ then t₃ j else 0)) :=
            Finset.sum_le_sum hterm_le
        _ = (∑ j ∈ Finset.range K, if j ∈ J₁ then t₁ j else 0) +
              (∑ j ∈ Finset.range K, if j ∈ J₂ then t₂ j else 0) +
              (∑ j ∈ Finset.range K, if j ∈ J₃ then t₃ j else 0) := by
            simp_rw [Finset.sum_add_distrib]
        _ = (∑ j ∈ J₁, t₁ j) + (∑ j ∈ J₂, t₂ j) + (∑ j ∈ J₃, t₃ j) := by
            rw [Finset.sum_ite_mem, Finset.sum_ite_mem, Finset.sum_ite_mem,
              Finset.inter_eq_right.mpr (Finset.filter_subset _ _),
              Finset.inter_eq_right.mpr (Finset.filter_subset _ _),
              Finset.inter_eq_right.mpr (Finset.filter_subset _ _)]
    dsimp only [C]
    linarith
  exact paraboloidLpNorm_two_ffFourier_le_of_dyadic_scale e (s := 28 / 19) (by norm_num) Ψ hΨ_nn
    hC_res hpiece g

end DimFourEndpoint

/-! ### 5. High-Dimensional Endpoint Extension (`m ≥ 6`, `d ≥ 8` even and `d = 4l + 3`) -/

section HighDimEndpoint

/-- High-dimensional Bourgain endpoint Fourier extension bound (zero $\varepsilon$ loss): for
every $m \ge 6$, there exists a constant $C > 0$ depending only on $m$ such that whenever
$\mathrm{char}(F) \neq 2$ and either $m$ is odd or $m \equiv 2 \pmod{4}$ with
$-1 \notin (F^\times)^2$, every $f : F^m \times F \to \mathbb{C}$ satisfies
$\|(f\,d\sigma)^\vee\|_{L^{(2(m + 1) + 4)/(m + 1)}(F^m \times F)} \le
C\,\|f\|_{L^2(P_{m + 1}, d\sigma)}$. -/
theorem paraboloidExt_high_dim_endpoint_le (m : ℕ) (hm : 6 ≤ m) :
    ∃ C > (0 : ℝ), ∀ {F : Type*} [Field F] [Fintype F] [DecidableEq F],
      ringChar F ≠ 2 → (Odd m ∨ (m % 4 = 2 ∧ ¬ IsSquare (-1 : F))) →
      ∀ {e : AddChar F ℂ}, e.IsPrimitive →
      ∀ f : (Fin m → F) × F → ℂ,
        ffLpNorm ((2 * ((m : ℝ) + 1) + 4) / ((m : ℝ) + 1)) (paraboloidExt e f) ≤
          C * paraboloidLpNorm 2 f := by
  have hm1 : 1 ≤ m := by omega
  have hm_ge6 : (6 : ℝ) ≤ m := by exact_mod_cast hm
  set α₁ : ℝ := 1 / ((m : ℝ) + 3)
  set α₂ : ℝ := ((m : ℝ) - 1) / (4 * ((m : ℝ) + 3))
  set α₃ : ℝ := ((m : ℝ) - 5) / (8 * ((m : ℝ) + 3))
  have hα₁_pos : 0 < α₁ := by dsimp only [α₁]; positivity
  have hα₂_pos : 0 < α₂ := by
    dsimp only [α₂]
    have hnum2 : 0 < (m : ℝ) - 1 := by linarith
    positivity
  have hα₃_pos : 0 < α₃ := by
    dsimp only [α₃]
    have hnum : 0 < (m : ℝ) - 5 := by linarith
    positivity
  have hd1 : 0 < 1 - (2 : ℝ) ^ (-α₁) :=
    sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (neg_lt_zero.mpr hα₁_pos))
  have hd2 : 0 < 1 - (2 : ℝ) ^ (-α₂) :=
    sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (neg_lt_zero.mpr hα₂_pos))
  have hd3 : 0 < 1 - (2 : ℝ) ^ (-α₃) :=
    sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (neg_lt_zero.mpr hα₃_pos))
  let C : ℝ :=
    1 + 16 * (1 - (2 : ℝ) ^ (-α₁))⁻¹ + 16 * (1 - (2 : ℝ) ^ (-α₂))⁻¹ +
      16 * (1 - (2 : ℝ) ^ (-α₃))⁻¹
  have hC_pos : 0 < C := by dsimp only [C]; positivity
  set r : ℝ := (2 * ((m : ℝ) + 1) + 4) / ((m : ℝ) + 1)
  set s : ℝ := (2 * (m : ℝ) + 6) / ((m : ℝ) + 5)
  have hm1_pos : (0 : ℝ) < (m : ℝ) + 1 := by linarith
  have hm5_pos : (0 : ℝ) < (m : ℝ) + 5 := by linarith
  have hs_pos : 0 < s := by dsimp only [s]; positivity
  have hconj : r.HolderConjugate s := by
    rw [Real.holderConjugate_iff]
    refine ⟨?_, ?_⟩
    · dsimp only [r]
      rw [one_lt_div hm1_pos]
      linarith
    · dsimp only [r, s]
      have h2m6 : (2 * (m : ℝ) + 6) ≠ 0 := by linarith
      field_simp [hm1_pos.ne', hm5_pos.ne', h2m6]
      ring
  refine ⟨C, hC_pos, fun {F} _ _ _ hF hcond {e} he ↦
    (paraboloidExt_bound_iff_ffFourier_bound e hconj hC_pos.le).mpr fun g ↦ ?_⟩
  set q : ℝ := (Fintype.card F : ℝ)
  have hq_pos : 0 < q := Nat.cast_pos.mpr Fintype.card_pos
  set T : ℝ := q ^ (((m : ℝ) + 3) / 2)
  have hT_pos : 0 < T := by dsimp only [T]; positivity
  let Ψ : ℕ → ℝ := fun j ↦
    let X : ℝ := (2 : ℝ) ^ j
    if X ≤ T then
      2 * X ^ (1 / 2 : ℝ) +
        4 * q ^ (-((m - 1 : ℕ) : ℝ) / 8) * X ^ (3 / 4 : ℝ) +
        4 * q ^ ((5 - (m : ℝ)) / 16) * X ^ (5 / 8 : ℝ)
    else
      2 * q ^ (1 / 2 : ℝ) * X ^ (1 / 2 : ℝ)
  have hΨ_nn : ∀ j, 0 ≤ Ψ j := fun j ↦ by dsimp only [Ψ]; split_ifs <;> positivity
  have hpiece : ∀ (A : Finset ((Fin m → F) × F)) (M : ℝ) (h : (Fin m → F) × F → ℂ),
      0 ≤ M → (∀ x, ‖h x‖ ≤ if x ∈ A then M else 0) → A.Nonempty →
      paraboloidLpNorm 2 (ffFourier e h) ≤ M * Ψ (Nat.log 2 A.card) := by
    intro A M h hM hh _
    set j := Nat.log 2 A.card
    set X : ℝ := (2 : ℝ) ^ j
    have hX_nn : 0 ≤ X := by positivity
    have hA_le : (A.card : ℝ) ≤ 2 * X := by
      have hle : A.card ≤ 2 * 2 ^ j := by
        simpa [pow_succ'] using (Nat.lt_pow_succ_log_self (by decide : 1 < 2) A.card).le
      simpa only [X, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using
        (Nat.cast_le (α := ℝ)).mpr hle
    have hc12 : (A.card : ℝ) ^ (1 / 2 : ℝ) ≤ 2 * X ^ (1 / 2 : ℝ) :=
      (Real.rpow_le_rpow (Nat.cast_nonneg _) hA_le (by norm_num)).trans
        (rpow_two_mul_le hX_nn (by norm_num))
    have hc34 : (A.card : ℝ) ^ (3 / 4 : ℝ) ≤ 2 * X ^ (3 / 4 : ℝ) :=
      (Real.rpow_le_rpow (Nat.cast_nonneg _) hA_le (by norm_num)).trans
        (rpow_two_mul_le hX_nn (by norm_num))
    have hc58 : (A.card : ℝ) ^ (5 / 8 : ℝ) ≤ 2 * X ^ (5 / 8 : ℝ) :=
      (Real.rpow_le_rpow (Nat.cast_nonneg _) hA_le (by norm_num)).trans
        (rpow_two_mul_le hX_nn (by norm_num))
    have h2_18 : (2 : ℝ) ^ (1 / 8 : ℝ) ≤ 2 := two_rpow_le_two (by norm_num)
    dsimp only [Ψ]
    change paraboloidLpNorm 2 (ffFourier e h) ≤ M *
      if X ≤ T then
        2 * X ^ (1 / 2 : ℝ) +
          4 * q ^ (-((m - 1 : ℕ) : ℝ) / 8) * X ^ (3 / 4 : ℝ) +
          4 * q ^ ((5 - (m : ℝ)) / 16) * X ^ (5 / 8 : ℝ)
      else
        2 * q ^ (1 / 2 : ℝ) * X ^ (1 / 2 : ℝ)
    split_ifs with h1
    · have hsl := paraboloidLpNorm_two_ffFourier_le_slice_energy hm1 hF hcond he hM hh
      have h2m : (2 : ℝ) ^ (1 / 8 : ℝ) * M ≤ 2 * M := mul_le_mul_of_nonneg_right h2_18 hM
      have hm1' : M * (A.card : ℝ) ^ (1 / 2 : ℝ) ≤ M * (2 * X ^ (1 / 2 : ℝ)) :=
        mul_le_mul_of_nonneg_left hc12 hM
      have hm2 : q ^ (-((m - 1 : ℕ) : ℝ) / 8) * (A.card : ℝ) ^ (3 / 4 : ℝ) ≤
          2 * q ^ (-((m - 1 : ℕ) : ℝ) / 8) * X ^ (3 / 4 : ℝ) := by
        have := mul_le_mul_of_nonneg_left hc34
          (Real.rpow_nonneg hq_pos.le (-((m - 1 : ℕ) : ℝ) / 8))
        linarith
      have hm3 : q ^ ((5 - (m : ℝ)) / 16) * (A.card : ℝ) ^ (5 / 8 : ℝ) ≤
          2 * q ^ ((5 - (m : ℝ)) / 16) * X ^ (5 / 8 : ℝ) := by
        have := mul_le_mul_of_nonneg_left hc58
          (Real.rpow_nonneg hq_pos.le ((5 - (m : ℝ)) / 16))
        linarith
      have hsum_nn : 0 ≤ q ^ (-((m - 1 : ℕ) : ℝ) / 8) * (A.card : ℝ) ^ (3 / 4 : ℝ) +
          q ^ ((5 - (m : ℝ)) / 16) * (A.card : ℝ) ^ (5 / 8 : ℝ) := by positivity
      have hmid : (2 : ℝ) ^ (1 / 8 : ℝ) * M *
            (q ^ (-((m - 1 : ℕ) : ℝ) / 8) * (A.card : ℝ) ^ (3 / 4 : ℝ) +
              q ^ ((5 - (m : ℝ)) / 16) * (A.card : ℝ) ^ (5 / 8 : ℝ)) ≤
          2 * M * (2 * q ^ (-((m - 1 : ℕ) : ℝ) / 8) * X ^ (3 / 4 : ℝ) +
            2 * q ^ ((5 - (m : ℝ)) / 16) * X ^ (5 / 8 : ℝ)) :=
        mul_le_mul h2m (add_le_add hm2 hm3) hsum_nn (by positivity)
      linarith
    · have hp := paraboloidLpNorm_two_ffFourier_le (m := m) he h
      have hh2 : ffLpNorm 2 h ≤ M * (2 * X ^ (1 / 2 : ℝ)) :=
        (ffLpNorm_le_of_support_bound (by norm_num) hM hh).trans
          (mul_le_mul_of_nonneg_left hc12 hM)
      exact (hp.trans (mul_le_mul_of_nonneg_left hh2 (by positivity))).trans_eq (by ring)
  set K : ℕ := Nat.log 2 (Fintype.card F ^ (m + 1)) + 1
  set J₁ := (Finset.range K).filter fun j ↦ (2 : ℝ) ^ j ≤ T
  set J₂ := (Finset.range K).filter fun j ↦ ¬ (2 : ℝ) ^ j ≤ T
  let t₁ : ℕ → ℝ := fun j ↦
    8 * ((2 : ℝ) ^ j) ^ (-α₁) +
      16 * q ^ (-((m - 1 : ℕ) : ℝ) / 8) * ((2 : ℝ) ^ j) ^ α₂ +
      16 * q ^ ((5 - (m : ℝ)) / 16) * ((2 : ℝ) ^ j) ^ α₃
  let t₂ : ℕ → ℝ := fun j ↦ 8 * q ^ (1 / 2 : ℝ) * ((2 : ℝ) ^ j) ^ (-α₁)
  have hs_exp : -(1 / s) = -(((m : ℝ) + 5) / (2 * (m : ℝ) + 6)) := by
    dsimp only [s]; rw [one_div_div]
  have hm3_ne : ((m : ℝ) + 3) ≠ 0 := by linarith
  have hexp_a : -(1 / s) + 1 / 2 = -α₁ := by
    rw [hs_exp]; dsimp only [α₁]; field_simp [hm3_ne]; ring
  have hexp_b : -(1 / s) + 3 / 4 = α₂ := by
    rw [hs_exp]; dsimp only [α₂]; field_simp [hm3_ne]; ring
  have hexp_c : -(1 / s) + 5 / 8 = α₃ := by
    rw [hs_exp]; dsimp only [α₃]; field_simp [hm3_ne]; ring
  have hterm_le : ∀ j ∈ Finset.range K,
      4 * ((2 : ℝ) ^ j) ^ (-(1 / s)) * Ψ j ≤
        (if j ∈ J₁ then t₁ j else 0) + (if j ∈ J₂ then t₂ j else 0) := by
    intro j hj
    have h2j_pos : (0 : ℝ) < (2 : ℝ) ^ j := pow_pos (by norm_num) j
    have ha : ((2 : ℝ) ^ j) ^ (-(1 / s)) * ((2 : ℝ) ^ j) ^ (1 / 2 : ℝ) =
        ((2 : ℝ) ^ j) ^ (-α₁) := by
      rw [← Real.rpow_add h2j_pos, hexp_a]
    dsimp only [Ψ]
    by_cases h1 : (2 : ℝ) ^ j ≤ T
    · have hj1 : j ∈ J₁ := Finset.mem_filter.mpr ⟨hj, h1⟩
      have hj2 : j ∉ J₂ := fun h ↦ (Finset.mem_filter.mp h).2 h1
      rw [ite_eq_left_iff.mpr fun h ↦ absurd h1 h, ite_eq_left_iff.mpr fun h ↦ absurd hj1 h,
        ite_eq_right_iff.mpr fun h ↦ absurd h hj2, add_zero]
      dsimp only [t₁]
      have hb : ((2 : ℝ) ^ j) ^ (-(1 / s)) * ((2 : ℝ) ^ j) ^ (3 / 4 : ℝ) =
          ((2 : ℝ) ^ j) ^ α₂ := by
        rw [← Real.rpow_add h2j_pos, hexp_b]
      have hc : ((2 : ℝ) ^ j) ^ (-(1 / s)) * ((2 : ℝ) ^ j) ^ (5 / 8 : ℝ) =
          ((2 : ℝ) ^ j) ^ α₃ := by
        rw [← Real.rpow_add h2j_pos, hexp_c]
      calc 4 * ((2 : ℝ) ^ j) ^ (-(1 / s)) *
              (2 * ((2 : ℝ) ^ j) ^ (1 / 2 : ℝ) +
                4 * q ^ (-((m - 1 : ℕ) : ℝ) / 8) * ((2 : ℝ) ^ j) ^ (3 / 4 : ℝ) +
                4 * q ^ ((5 - (m : ℝ)) / 16) * ((2 : ℝ) ^ j) ^ (5 / 8 : ℝ))
          = 8 * (((2 : ℝ) ^ j) ^ (-(1 / s)) * ((2 : ℝ) ^ j) ^ (1 / 2 : ℝ)) +
              16 * q ^ (-((m - 1 : ℕ) : ℝ) / 8) *
                (((2 : ℝ) ^ j) ^ (-(1 / s)) * ((2 : ℝ) ^ j) ^ (3 / 4 : ℝ)) +
              16 * q ^ ((5 - (m : ℝ)) / 16) *
                (((2 : ℝ) ^ j) ^ (-(1 / s)) * ((2 : ℝ) ^ j) ^ (5 / 8 : ℝ)) := by ring
        _ = _ := by rw [ha, hb, hc]
        _ ≤ _ := le_rfl
    · have hj1 : j ∉ J₁ := fun h ↦ h1 (Finset.mem_filter.mp h).2
      have hj2 : j ∈ J₂ := Finset.mem_filter.mpr ⟨hj, h1⟩
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h h1, ite_eq_right_iff.mpr fun h ↦ absurd h hj1,
        ite_eq_left_iff.mpr fun h ↦ absurd hj2 h, zero_add]
      dsimp only [t₂]
      calc 4 * ((2 : ℝ) ^ j) ^ (-(1 / s)) *
              (2 * q ^ (1 / 2 : ℝ) * ((2 : ℝ) ^ j) ^ (1 / 2 : ℝ))
          = 8 * q ^ (1 / 2 : ℝ) *
              (((2 : ℝ) ^ j) ^ (-(1 / s)) * ((2 : ℝ) ^ j) ^ (1 / 2 : ℝ)) := by ring
        _ = _ := by rw [ha]
        _ ≤ _ := le_rfl
  have hsumJ₁ : ∑ j ∈ J₁, t₁ j ≤
      8 * (1 - (2 : ℝ) ^ (-α₁))⁻¹ +
        16 * (1 - (2 : ℝ) ^ (-α₂))⁻¹ +
        16 * (1 - (2 : ℝ) ^ (-α₃))⁻¹ := by
    dsimp only [t₁]
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      ← Finset.mul_sum]
    have ha : ∑ j ∈ J₁, ((2 : ℝ) ^ j) ^ (-α₁) ≤ (1 - (2 : ℝ) ^ (-α₁))⁻¹ := by
      simpa using sum_two_pow_rpow_le_of_ge (S := J₁) (β := -α₁) (T := 1)
        (neg_lt_zero.mpr hα₁_pos) one_pos fun j _ ↦ one_le_pow₀ (by norm_num)
    have hb_cancel : -((m - 1 : ℕ) : ℝ) / 8 + ((m : ℝ) + 3) / 2 * α₂ = 0 := by
      rw [Nat.cast_sub hm1]
      dsimp only [α₂]
      field_simp [hm3_ne]
      ring
    have hb : ∑ j ∈ J₁, ((2 : ℝ) ^ j) ^ α₂ ≤ (1 - (2 : ℝ) ^ (-α₂))⁻¹ * T ^ α₂ :=
      sum_two_pow_rpow_le_of_le hα₂_pos hT_pos fun j hj ↦ (Finset.mem_filter.mp hj).2
    have hb_mul : 16 * q ^ (-((m - 1 : ℕ) : ℝ) / 8) * ∑ j ∈ J₁, ((2 : ℝ) ^ j) ^ α₂ ≤
        16 * (1 - (2 : ℝ) ^ (-α₂))⁻¹ := by
      calc 16 * q ^ (-((m - 1 : ℕ) : ℝ) / 8) * ∑ j ∈ J₁, ((2 : ℝ) ^ j) ^ α₂
          ≤ 16 * q ^ (-((m - 1 : ℕ) : ℝ) / 8) * ((1 - (2 : ℝ) ^ (-α₂))⁻¹ * T ^ α₂) :=
            mul_le_mul_of_nonneg_left hb (by positivity)
        _ = 16 * (1 - (2 : ℝ) ^ (-α₂))⁻¹ * (q ^ (-((m - 1 : ℕ) : ℝ) / 8) * T ^ α₂) := by ring
        _ = 16 * (1 - (2 : ℝ) ^ (-α₂))⁻¹ := by
            dsimp only [T]
            rw [← Real.rpow_mul hq_pos.le, ← Real.rpow_add hq_pos, hb_cancel, Real.rpow_zero,
              mul_one]
    have hc_cancel : (5 - (m : ℝ)) / 16 + ((m : ℝ) + 3) / 2 * α₃ = 0 := by
      dsimp only [α₃]
      field_simp [hm3_ne]
      ring
    have hc : ∑ j ∈ J₁, ((2 : ℝ) ^ j) ^ α₃ ≤ (1 - (2 : ℝ) ^ (-α₃))⁻¹ * T ^ α₃ :=
      sum_two_pow_rpow_le_of_le hα₃_pos hT_pos fun j hj ↦ (Finset.mem_filter.mp hj).2
    have hc_mul : 16 * q ^ ((5 - (m : ℝ)) / 16) * ∑ j ∈ J₁, ((2 : ℝ) ^ j) ^ α₃ ≤
        16 * (1 - (2 : ℝ) ^ (-α₃))⁻¹ := by
      calc 16 * q ^ ((5 - (m : ℝ)) / 16) * ∑ j ∈ J₁, ((2 : ℝ) ^ j) ^ α₃
          ≤ 16 * q ^ ((5 - (m : ℝ)) / 16) * ((1 - (2 : ℝ) ^ (-α₃))⁻¹ * T ^ α₃) :=
            mul_le_mul_of_nonneg_left hc (by positivity)
        _ = 16 * (1 - (2 : ℝ) ^ (-α₃))⁻¹ * (q ^ ((5 - (m : ℝ)) / 16) * T ^ α₃) := by ring
        _ = 16 * (1 - (2 : ℝ) ^ (-α₃))⁻¹ := by
            dsimp only [T]
            rw [← Real.rpow_mul hq_pos.le, ← Real.rpow_add hq_pos, hc_cancel, Real.rpow_zero,
              mul_one]
    linarith [mul_le_mul_of_nonneg_left ha (by norm_num : (0 : ℝ) ≤ 8)]
  have hsumJ₂ : ∑ j ∈ J₂, t₂ j ≤ 8 * (1 - (2 : ℝ) ^ (-α₁))⁻¹ := by
    dsimp only [t₂]
    rw [← Finset.mul_sum]
    have ha : ∑ j ∈ J₂, ((2 : ℝ) ^ j) ^ (-α₁) ≤ (1 - (2 : ℝ) ^ (-α₁))⁻¹ * T ^ (-α₁) :=
      sum_two_pow_rpow_le_of_ge (neg_lt_zero.mpr hα₁_pos) hT_pos fun j hj ↦
        (not_le.mp (Finset.mem_filter.mp hj).2).le
    have hcancel : 1 / 2 + ((m : ℝ) + 3) / 2 * (-α₁) = 0 := by
      dsimp only [α₁]
      field_simp [hm3_ne]
      ring
    calc 8 * q ^ (1 / 2 : ℝ) * ∑ j ∈ J₂, ((2 : ℝ) ^ j) ^ (-α₁)
        ≤ 8 * q ^ (1 / 2 : ℝ) * ((1 - (2 : ℝ) ^ (-α₁))⁻¹ * T ^ (-α₁)) :=
          mul_le_mul_of_nonneg_left ha (by positivity)
      _ = 8 * (1 - (2 : ℝ) ^ (-α₁))⁻¹ * (q ^ (1 / 2 : ℝ) * T ^ (-α₁)) := by ring
      _ = 8 * (1 - (2 : ℝ) ^ (-α₁))⁻¹ := by
          dsimp only [T]
          rw [← Real.rpow_mul hq_pos.le, ← Real.rpow_add hq_pos, hcancel, Real.rpow_zero, mul_one]
  have hC_res : 1 + ∑ j ∈ Finset.range K, 4 * ((2 : ℝ) ^ j) ^ (-(1 / s)) * Ψ j ≤ C := by
    have hsplit : ∑ j ∈ Finset.range K, 4 * ((2 : ℝ) ^ j) ^ (-(1 / s)) * Ψ j ≤
        (∑ j ∈ J₁, t₁ j) + (∑ j ∈ J₂, t₂ j) := by
      calc ∑ j ∈ Finset.range K, 4 * ((2 : ℝ) ^ j) ^ (-(1 / s)) * Ψ j
          ≤ ∑ j ∈ Finset.range K,
              ((if j ∈ J₁ then t₁ j else 0) + (if j ∈ J₂ then t₂ j else 0)) :=
            Finset.sum_le_sum hterm_le
        _ = (∑ j ∈ Finset.range K, if j ∈ J₁ then t₁ j else 0) +
              (∑ j ∈ Finset.range K, if j ∈ J₂ then t₂ j else 0) := by
            rw [Finset.sum_add_distrib]
        _ = (∑ j ∈ J₁, t₁ j) + (∑ j ∈ J₂, t₂ j) := by
            rw [Finset.sum_ite_mem, Finset.sum_ite_mem,
              Finset.inter_eq_right.mpr (Finset.filter_subset _ _),
              Finset.inter_eq_right.mpr (Finset.filter_subset _ _)]
    dsimp only [C]
    linarith
  exact paraboloidLpNorm_two_ffFourier_le_of_dyadic_scale e hs_pos Ψ hΨ_nn hC_res hpiece g

/-- Even-dimensional Bourgain endpoint Fourier extension bound for all even $d \ge 8$: there exists
a constant $C > 0$ depending only on $d$ such that
$\|(f\,d\sigma)^\vee\|_{L^{(2 d + 4)/d}(F^{d - 1} \times F)} \le C\,\|f\|_{L^2(P_d, d\sigma)}$
uniformly over all finite fields of odd characteristic. -/
theorem paraboloidExt_even_dim_ge_eight_le {d : ℕ} (hd8 : 8 ≤ d) (hd : Even d) :
    ∃ C > (0 : ℝ), ∀ {F : Type*} [Field F] [Fintype F] [DecidableEq F],
      ringChar F ≠ 2 → ∀ {e : AddChar F ℂ}, e.IsPrimitive →
      ∀ f : (Fin (d - 1) → F) × F → ℂ,
        ffLpNorm ((2 * (d : ℝ) + 4) / (d : ℝ)) (paraboloidExt e f) ≤
          C * paraboloidLpNorm 2 f := by
  have hm6 : 6 ≤ d - 1 := by omega
  have hodd : Odd (d - 1) := by
    obtain ⟨k, rfl⟩ := hd
    exact ⟨k - 1, by omega⟩
  obtain ⟨C, hC, hbound⟩ := paraboloidExt_high_dim_endpoint_le (d - 1) hm6
  have hd_cast : ((d - 1 : ℕ) : ℝ) + 1 = (d : ℝ) := by
    rw [Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one, sub_add_cancel]
  refine ⟨C, hC, fun {F} _ _ _ hF {e} he f ↦ ?_⟩
  simpa only [hd_cast] using hbound hF (Or.inl hodd) he f

/-- Odd-dimensional Bourgain endpoint Fourier extension bound in dimensions $d = 4\ell + 3 \ge 7$
($\ell \ge 1$) when $-1$ is not a square in $F$: there exists a constant $C > 0$ depending only on
$\ell$ such that
$\|(f\,d\sigma)^\vee\|_{L^{(2(4\ell + 3) + 4)/(4\ell + 3)}(F^{4\ell + 2} \times F)} \le
C\,\|f\|_{L^2(P_{4\ell + 3}, d\sigma)}$. -/
theorem paraboloidExt_dim_4l_add_3_not_isSquare_le {l : ℕ} (hl : 1 ≤ l) :
    ∃ C > (0 : ℝ), ∀ {F : Type*} [Field F] [Fintype F] [DecidableEq F],
      ¬ IsSquare (-1 : F) → ∀ {e : AddChar F ℂ}, e.IsPrimitive →
      ∀ f : (Fin (4 * l + 2) → F) × F → ℂ,
        ffLpNorm ((2 * ((4 * l + 3 : ℕ) : ℝ) + 4) / ((4 * l + 3 : ℕ) : ℝ))
            (paraboloidExt e f) ≤
          C * paraboloidLpNorm 2 f := by
  have hm6 : 6 ≤ 4 * l + 2 := by omega
  have hmod : (4 * l + 2) % 4 = 2 := by omega
  obtain ⟨C, hC, hbound⟩ := paraboloidExt_high_dim_endpoint_le (4 * l + 2) hm6
  have hcast : ((4 * l + 2 : ℕ) : ℝ) + 1 = ((4 * l + 3 : ℕ) : ℝ) := by
    push_cast; ring
  refine ⟨C, hC, fun {F} _ _ _ hns {e} he f ↦ ?_⟩
  simpa only [hcast] using
    hbound (ringChar_ne_two_of_not_isSquare hns) (Or.inr ⟨hmod, hns⟩) he f

end HighDimEndpoint

/-! ### 6. Nontrivial Extension Witnesses over `ZMod 3` -/

section Witnesses

private lemma zmod3_ringChar_ne_two : ringChar (ZMod 3) ≠ 2 := by
  rw [ZMod.ringChar_zmod_n]; decide

private lemma zmod3_not_isSquare_neg_one : ¬ IsSquare (-1 : ZMod 3) := by
  rintro ⟨x, hx⟩
  revert hx
  fin_cases x <;> decide

/-- Active 2D witness instantiating `paraboloidExt_dim_two_four_le` over $\mathbb{F}_3$. -/
theorem paraboloidExt_zmod3_dim2_four_le (f : (Fin 1 → ZMod 3) × ZMod 3 → ℂ) :
    ffLpNorm 4 (paraboloidExt (ZMod.stdAddChar (N := 3)) f) ≤
      (2 : ℝ) ^ (1 / 4 : ℝ) * paraboloidLpNorm 2 f :=
  paraboloidExt_dim_two_four_le zmod3_ringChar_ne_two (ZMod.isPrimitive_stdAddChar 3) f

/-- Active 4D witness instantiating `paraboloidExt_dim_four_28_9_le` at $r = 28 / 9$ over
$\mathbb{F}_3$. -/
theorem paraboloidExt_zmod3_dim4_28_9_le :
    ∃ C > (0 : ℝ), ∀ f : (Fin 3 → ZMod 3) × ZMod 3 → ℂ,
      ffLpNorm (28 / 9) (paraboloidExt (ZMod.stdAddChar (N := 3)) f) ≤
        C * paraboloidLpNorm 2 f := by
  obtain ⟨C, hC, hbound⟩ := paraboloidExt_dim_four_28_9_le
  exact ⟨C, hC, fun f ↦ hbound zmod3_ringChar_ne_two (ZMod.isPrimitive_stdAddChar 3) f⟩

/-- Active 6D witness instantiating `paraboloidExt_dim_six_8_3_add_le` at $r = 3$ ($\varepsilon =
1 / 3$) over $\mathbb{F}_3$. -/
theorem paraboloidExt_zmod3_dim6_8_3_add_le :
    ∃ C > (0 : ℝ), ∀ f : (Fin 5 → ZMod 3) × ZMod 3 → ℂ,
      ffLpNorm 3 (paraboloidExt (ZMod.stdAddChar (N := 3)) f) ≤
        C * paraboloidLpNorm 2 f := by
  obtain ⟨C, hC, hbound⟩ := paraboloidExt_dim_six_8_3_add_le (ε := 1 / 3) (by norm_num)
  refine ⟨C, hC, fun f ↦ ?_⟩
  have h := hbound zmod3_ringChar_ne_two (ZMod.isPrimitive_stdAddChar 3) f
  rwa [show (8 / 3 + 1 / 3 : ℝ) = 3 by norm_num] at h

/-- Active 7D elliptic witness instantiating `paraboloidExt_dim_4l_add_3_not_isSquare_le` at
$\ell = 1$ ($d = 7$, $r = 18 / 7$) over $\mathbb{F}_3$. -/
theorem paraboloidExt_zmod3_dim7_18_7_le :
    ∃ C > (0 : ℝ), ∀ f : (Fin 6 → ZMod 3) × ZMod 3 → ℂ,
      ffLpNorm (18 / 7) (paraboloidExt (ZMod.stdAddChar (N := 3)) f) ≤
        C * paraboloidLpNorm 2 f := by
  obtain ⟨C, hC, hbound⟩ := paraboloidExt_dim_4l_add_3_not_isSquare_le (l := 1) (by norm_num)
  refine ⟨C, hC, fun f ↦ ?_⟩
  have h := hbound zmod3_not_isSquare_neg_one (ZMod.isPrimitive_stdAddChar 3) f
  refine le_trans (le_of_eq ?_) h
  norm_num

/-- Active 7D Stein--Tomas witness instantiating `paraboloidExt_odd_dim_stein_tomas_le` at $m = 6$
($d = 7$, $r = 8 / 3$) over $\mathbb{F}_3$. -/
theorem paraboloidExt_zmod3_dim7_8_3_le (f : (Fin 6 → ZMod 3) × ZMod 3 → ℂ) :
    ffLpNorm (8 / 3) (paraboloidExt (ZMod.stdAddChar (N := 3)) f) ≤
      Real.sqrt 2 * paraboloidLpNorm 2 f :=
  paraboloidExt_odd_dim_stein_tomas_le (m := 6) (by norm_num) zmod3_ringChar_ne_two
    (ZMod.isPrimitive_stdAddChar 3) (r := 8 / 3) (by norm_num) f

/-- Active 8D witness instantiating `paraboloidExt_even_dim_ge_eight_le` at $d = 8$ ($r = 5 / 2$)
over $\mathbb{F}_3$. -/
theorem paraboloidExt_zmod3_dim8_5_2_le :
    ∃ C > (0 : ℝ), ∀ f : (Fin 7 → ZMod 3) × ZMod 3 → ℂ,
      ffLpNorm (5 / 2) (paraboloidExt (ZMod.stdAddChar (N := 3)) f) ≤
        C * paraboloidLpNorm 2 f := by
  obtain ⟨C, hC, hbound⟩ := paraboloidExt_even_dim_ge_eight_le (d := 8) (by norm_num) (by decide)
  refine ⟨C, hC, fun f ↦ ?_⟩
  have h := hbound zmod3_ringChar_ne_two (ZMod.isPrimitive_stdAddChar 3) f
  refine le_trans (le_of_eq ?_) h
  norm_num

end Witnesses

end FiniteFieldRestriction
