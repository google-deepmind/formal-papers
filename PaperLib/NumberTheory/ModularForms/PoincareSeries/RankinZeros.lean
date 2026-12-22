module

public import PaperLib.NumberTheory.ModularForms.PoincareSeries.ArcTailBound
public import TauCeti.NumberTheory.ModularForms.LevelOne.ValenceFormula

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

/-!
# Rankin's Unit-Arc Zero Localization and Displacement Criterion for Poincaré Series

Using the cosine decomposition $H_{k,m}(\theta) = 2\cos b_{k,m}(\theta) + T_{k,m}(\theta)$
(`PaperLib.ModularForm.poincareArcH_eq_two_mul_cos_add_poincareArcT`), the uniform error dominance
$|T_{k,m}(\theta)| < 2$ (`PaperLib.ModularForm.abs_poincareArcT_lt_two`), and the level-one valence
formula (`TauCeti.ModularForm.valence_formula`) applied to the weight-$(k - 12m)$ holomorphic
modular form $\Delta^{-m} G_k(\cdot, m)$ (`PaperLib.ModularForm.discriminantPowMulPoincare`), this
module proves R. A. Rankin's zero-localization theorem for nonpositive-index level-one Poincaré
series $G_k(z, m)$ ($k \ge 4$ even, $m \le 0$, with $m \le -1$ or $k \ge 10$):

1. **Alternating signs and existence of $m(k) - m$ open-arc zeros**:
   At the $m(k) - m + 1$ sign points $\beta_{k,m}^{(0)} < \cdots < \beta_{k,m}^{(m(k)-m)}$ in
   $[\pi/2, 2\pi/3]$, $H_{k,m}(\beta_{k,m}^{(j)})$ has the sign of
   $(-1)^{(k + r_k)/4 + j}$, yielding by the intermediate value theorem at least one zero of
   $H_{k,m}$ in each open interval $(\beta_{k,m}^{(i-1)}, \beta_{k,m}^{(i)}) \subset
   (\pi/2, 2\pi/3)$ for $1 \le i \le m(k) - m$.
2. **Valence-formula upper bound and exact zero classification**:
   Applying `TauCeti.ModularForm.valence_formula` to `discriminantPowMulPoincare` together with
   `PaperLib.ModularForm.six_mul_add_four_mul_ge_rankinRemainder` bounds the total non-elliptic
   vanishing order by $m(k) - m$. Equality forces every open-arc zero to be simple, establishes
   uniqueness of the zero $\tilde\alpha_{k,m}^{(i)} \in (\beta_{k,m}^{(i-1)}, \beta_{k,m}^{(i)})$
   (`PaperLib.ModularForm.poincareZero`), proves that all zeros of $G_k(z, m)$ in the standard
   fundamental domain $\mathcal{F}$ lie on the closed unit-circle arc
   $\{e^{i\theta} : \theta \in [\pi/2, 2\pi/3]\}$, and identifies the open-arc zeros in
   $(\pi/2, 2\pi/3)$ exactly with $\tilde\alpha_{k,m}^{(1)} < \cdots <
   \tilde\alpha_{k,m}^{(m(k)-m)}$.
3. **Symmetric sign-preservation displacement criterion and cosine lower bound**:
   Whenever $\delta > 0$ satisfies $\alpha_{k,m}^{(i)} \pm \delta \in
   (\beta_{k,m}^{(i-1)}, \beta_{k,m}^{(i)})$ and
   $|T_{k,m}(\alpha_{k,m}^{(i)} \pm \delta)| < |2\cos b_{k,m}(\alpha_{k,m}^{(i)} \pm \delta)|$,
   the unique zero $\tilde\alpha_{k,m}^{(i)}$ lies within distance $\delta$ of
   $\alpha_{k,m}^{(i)}$. For $0 < \delta \le \pi / (3(k - 4m\pi))$ and $m < 0$, the main term
   satisfies $|2\cos b_{k,m}(\alpha_{k,m}^{(i)} \pm \delta)| >
   \frac{3\delta}{\pi}(k - 2\sqrt{3}\,m\pi)$.

## Main declarations

* `PaperLib.ModularForm.poincareArcH_poincareSignPoint_mul_pos`,
  `PaperLib.ModularForm.poincareArcH_poincareSignPoint_mul_lt_zero`,
  `PaperLib.ModularForm.exists_poincareArcH_eq_zero_in_Ioo_signPoint`: alternating signs at sign
  points and existence of a zero in each open bracketing interval.
* `PaperLib.ModularForm.sum_orderOfVanishingAt_canonicalReps_discriminantPowMulPoincare_le`: valence
  formula upper bound on non-elliptic vanishing orders.
* `PaperLib.ModularForm.existsUnique_poincareArcH_eq_zero_in_Ioo_signPoint`,
  `PaperLib.ModularForm.poincareZero`, `PaperLib.ModularForm.poincareZero_mem_Ioo_signPoint`,
  `PaperLib.ModularForm.poincareZero_mem_Ioo`, `PaperLib.ModularForm.poincareArcH_poincareZero`,
  `PaperLib.ModularForm.poincareSeries_unitCircleUHP_poincareZero`,
  `PaperLib.ModularForm.poincareZero_strictMono`,
  `PaperLib.ModularForm.poincareZero_eq_of_mem_Ioo_signPoint`,
  `PaperLib.ModularForm.existsUnique_poincareZero_of_poincareArcH_eq_zero`,
  `PaperLib.ModularForm.poincareSeries_unitCircleUHP_eq_zero_iff_exists_poincareZero`,
  `PaperLib.ModularForm.orderOfVanishingAt_discriminantPowMulPoincare_poincareZero`,
  `PaperLib.ModularForm.exists_theta_Icc_of_poincareSeries_eq_zero_of_mem_fd_left`: Rankin's exact
  zero-localization and simplicity theorem on the unit-circle arc.
* `PaperLib.ModularForm.three_mul_div_pi_lt_abs_two_mul_cos_poincarePhase_add`,
  `PaperLib.ModularForm.three_mul_div_pi_lt_abs_two_mul_cos_poincarePhase_sub`,
  `PaperLib.ModularForm.abs_poincareBaselineZero_sub_poincareZero_lt`,
  `PaperLib.ModularForm.abs_poincareBaselineZero_sub_poincareZero_le`: symmetric cosine lower bound
  and sign-preservation displacement criterion.

## References

* Divyanshu Kala, *On the monomials of Poincaré Series of negative index*, arXiv:2609.28350
  (2026) (source licensed under CC BY 4.0).
-/

public section

open Complex Filter Function Set
open UpperHalfPlane hiding I
open scoped BigOperators Manifold MatrixGroups Modular ModularForm Real Topology

namespace PaperLib.ModularForm

/-! ### 1. Alternating Signs at Sign Points and Existence of Open-Arc Zeros -/

/-- At each sign point $\beta_{k,m}^{(j)}$ ($0 \le j \le m(k) - m$), $H_{k,m}(\beta_{k,m}^{(j)})$
has the strict sign $(-1)^{(k + r_k)/4 + j}$. -/
theorem poincareArcH_poincareSignPoint_mul_pos {k m j : ℤ} (heven : Even k) (hk : 4 ≤ k)
    (hm : m ≤ 0) (hkm : m ≤ -1 ∨ 10 ≤ k) (hj₁ : 0 ≤ j) (hj₂ : j ≤ rankinQuotient k - m) :
    0 < (-1 : ℝ) ^ ((k + weightModFour k) / 4 + j) *
      poincareArcH k m (poincareSignPoint k m j) := by
  have hmem := poincareSignPoint_mem_Icc (m := m) heven hj₁ hj₂
  have hIoo : poincareSignPoint k m j ∈ Set.Ioo 0 Real.pi :=
    ⟨by linarith [hmem.1, Real.pi_pos], by linarith [hmem.2, Real.pi_pos]⟩
  rw [poincareArcH_eq_two_mul_cos_add_poincareArcT (by omega) heven m hIoo,
    cos_poincarePhase_poincareSignPoint heven hj₁ hj₂]
  set s : ℝ := (-1 : ℝ) ^ ((k + weightModFour k) / 4 + j)
  have hs_sq : s * s = 1 := by
    dsimp only [s]; rw [← zpow_add₀ (by norm_num : (-1 : ℝ) ≠ 0)]
    have hev : Even (((k + weightModFour k) / 4 + j) + ((k + weightModFour k) / 4 + j)) :=
      ⟨(k + weightModFour k) / 4 + j, rfl⟩
    exact hev.neg_one_zpow
  have hs_abs : |s| = 1 := by dsimp only [s]; rw [abs_zpow, abs_neg, abs_one, one_zpow]
  have hT := abs_poincareArcT_lt_two heven hk hm hkm hmem
  have hprod : |s * poincareArcT k m (poincareSignPoint k m j)| < 2 := by
    rw [abs_mul, hs_abs, one_mul]; exact hT
  have hlt := (abs_lt.mp hprod).1
  calc 0 < 2 + s * poincareArcT k m (poincareSignPoint k m j) := by linarith
    _ = 2 * (s * s) + s * poincareArcT k m (poincareSignPoint k m j) := by rw [hs_sq, mul_one]
    _ = s * (2 * s + poincareArcT k m (poincareSignPoint k m j)) := by ring

/-- Consecutive sign points $\beta_{k,m}^{(i-1)}$ and $\beta_{k,m}^{(i)}$ ($1 \le i \le m(k) - m$)
produce strictly opposite signs of $H_{k,m}$. -/
theorem poincareArcH_poincareSignPoint_mul_lt_zero {k m i : ℤ} (heven : Even k) (hk : 4 ≤ k)
    (hm : m ≤ 0) (hkm : m ≤ -1 ∨ 10 ≤ k) (hi₁ : 1 ≤ i) (hi₂ : i ≤ rankinQuotient k - m) :
    poincareArcH k m (poincareSignPoint k m (i - 1)) *
      poincareArcH k m (poincareSignPoint k m i) < 0 := by
  have h1 := poincareArcH_poincareSignPoint_mul_pos heven hk hm hkm (j := i - 1)
    (by omega) (by omega)
  have h2 := poincareArcH_poincareSignPoint_mul_pos heven hk hm hkm (j := i) (by omega) hi₂
  have hmul : 0 < ((-1 : ℝ) ^ ((k + weightModFour k) / 4 + (i - 1)) *
        poincareArcH k m (poincareSignPoint k m (i - 1))) *
      ((-1 : ℝ) ^ ((k + weightModFour k) / 4 + i) *
        poincareArcH k m (poincareSignPoint k m i)) := mul_pos h1 h2
  have hsign : (-1 : ℝ) ^ ((k + weightModFour k) / 4 + (i - 1)) *
      (-1 : ℝ) ^ ((k + weightModFour k) / 4 + i) = -1 := by
    rw [← zpow_add₀ (by norm_num : (-1 : ℝ) ≠ 0)]
    have hodd : Odd (((k + weightModFour k) / 4 + (i - 1)) + ((k + weightModFour k) / 4 + i)) :=
      ⟨(k + weightModFour k) / 4 + i - 1, by omega⟩
    exact hodd.neg_one_zpow
  have hrew : ((-1 : ℝ) ^ ((k + weightModFour k) / 4 + (i - 1)) *
        poincareArcH k m (poincareSignPoint k m (i - 1))) *
      ((-1 : ℝ) ^ ((k + weightModFour k) / 4 + i) *
        poincareArcH k m (poincareSignPoint k m i)) =
      -(poincareArcH k m (poincareSignPoint k m (i - 1)) *
        poincareArcH k m (poincareSignPoint k m i)) := by
    calc _ = ((-1 : ℝ) ^ ((k + weightModFour k) / 4 + (i - 1)) *
            (-1 : ℝ) ^ ((k + weightModFour k) / 4 + i)) *
          (poincareArcH k m (poincareSignPoint k m (i - 1)) *
            poincareArcH k m (poincareSignPoint k m i)) := by ring
      _ = _ := by rw [hsign]; ring
  linarith

/-- Existence of at least one zero of $H_{k,m}$ in each open bracketing interval
$(\beta_{k,m}^{(i-1)}, \beta_{k,m}^{(i)})$ for $1 \le i \le m(k) - m$. -/
theorem exists_poincareArcH_eq_zero_in_Ioo_signPoint {k m i : ℤ} (heven : Even k) (hk : 4 ≤ k)
    (hm : m ≤ 0) (hkm : m ≤ -1 ∨ 10 ≤ k) (hi₁ : 1 ≤ i) (hi₂ : i ≤ rankinQuotient k - m) :
    ∃ θ ∈ Set.Ioo (poincareSignPoint k m (i - 1)) (poincareSignPoint k m i),
      poincareArcH k m θ = 0 := by
  set a := poincareSignPoint k m (i - 1)
  set b := poincareSignPoint k m i
  have hab : a < b := poincareSignPoint_strictMono heven (by omega) hm (by omega) hi₂ (by omega)
  have ha_mem := poincareSignPoint_mem_Icc (m := m) heven (j := i - 1) (by omega) (by omega)
  have hb_mem := poincareSignPoint_mem_Icc (m := m) heven (j := i) (by omega) hi₂
  have hcont : ContinuousOn (poincareArcH k m) (Set.Icc a b) :=
    (continuousOn_poincareArcH_Icc (by omega) m).mono fun θ hθ ↦
      ⟨ha_mem.1.trans hθ.1, hθ.2.trans hb_mem.2⟩
  have hprod := poincareArcH_poincareSignPoint_mul_lt_zero heven hk hm hkm hi₁ hi₂
  have hmem0 : (0 : ℝ) ∈ Set.Icc (poincareArcH k m a) (poincareArcH k m b) ∨
      (0 : ℝ) ∈ Set.Icc (poincareArcH k m b) (poincareArcH k m a) := by
    rcases lt_or_gt_of_ne (left_ne_zero_of_mul hprod.ne) with ha_neg | ha_pos
    · have hb_pos : 0 < poincareArcH k m b := by nlinarith
      exact Or.inl ⟨ha_neg.le, hb_pos.le⟩
    · have hb_neg : poincareArcH k m b < 0 := by nlinarith
      exact Or.inr ⟨hb_neg.le, ha_pos.le⟩
  obtain ⟨θ, hθ_Icc, hθ_zero⟩ : ∃ θ ∈ Set.Icc a b, poincareArcH k m θ = 0 := by
    rcases hmem0 with h | h
    · exact intermediate_value_Icc hab.le hcont h
    · exact intermediate_value_Icc' hab.le hcont h
  refine ⟨θ, ⟨lt_of_le_of_ne hθ_Icc.1 ?_, lt_of_le_of_ne hθ_Icc.2 ?_⟩, hθ_zero⟩
  · intro heq; rw [← heq] at hθ_zero; exact left_ne_zero_of_mul hprod.ne hθ_zero
  · intro heq; rw [heq] at hθ_zero; exact right_ne_zero_of_mul hprod.ne hθ_zero

/-! ### 2. Valence Formula Upper Bound and Exact Zero Localization -/

/-- Applying `TauCeti.ModularForm.valence_formula` to `discriminantPowMulPoincare` bounds the sum
of vanishing orders over all non-elliptic canonical representatives by $m(k) - m$. -/
theorem sum_orderOfVanishingAt_canonicalReps_discriminantPowMulPoincare_le
    {k m : ℤ} (heven : Even k) (hk : 4 ≤ k) (hm : m ≤ 0) :
    ∑ p ∈ TauCeti.ModularForm.canonicalReps (discriminantPowMulPoincare (by omega) heven hm),
        TauCeti.orderOfVanishingAt (discriminantPowMulPoincare (by omega) heven hm) p ≤
      rankinQuotient k - m := by
  set f := discriminantPowMulPoincare (by omega) heven hm
  have hval := TauCeti.ModularForm.valence_formula f
    (discriminantPowMulPoincare_ne_zero (by omega) heven hm)
  rw [qExpansionOrderAtCusp_discriminantPowMulPoincare (by omega) heven hm,
    TauCeti.ModularForm.finsum_orderOfVanishingOnOrbit_eq_sum_canonicalReps f] at hval
  set S : ℤ := ∑ p ∈ TauCeti.ModularForm.canonicalReps f, TauCeti.orderOfVanishingAt f p
  set a : ℤ := TauCeti.orderOfVanishingAt (⇑f) UpperHalfPlane.I
  set b : ℤ := TauCeti.orderOfVanishingAt (⇑f) UpperHalfPlane.ρ
  have hC : ((12 * S + 6 * a + 4 * b : ℤ) : ℂ) = ((k - 12 * m : ℤ) : ℂ) := by
    push_cast at hval ⊢; linear_combination 12 * hval
  have hZ : 12 * S + 6 * a + 4 * b = k - 12 * m := by exact_mod_cast hC
  have ha : 0 ≤ a := TauCeti.orderOfVanishingAt_nonneg f.holo' UpperHalfPlane.I
  have hb : 0 ≤ b := TauCeti.orderOfVanishingAt_nonneg f.holo' UpperHalfPlane.ρ
  have hdecomp := twelve_mul_rankinQuotient_add_rankinRemainder k
  have hdvd : 12 ∣ 6 * a + 4 * b - rankinRemainder k :=
    ⟨rankinQuotient k - m - S, by linarith⟩
  have hrem := six_mul_add_four_mul_ge_rankinRemainder heven ha hb hdvd
  omega

private lemma unitCircleUHP_mem_canonicalReps_of_poincareArcH_eq_zero
    {k m : ℤ} (heven : Even k) (hk : 4 ≤ k) (hm : m ≤ 0)
    {θ : ℝ} (hθ : θ ∈ Set.Ioo (Real.pi / 2) (2 * Real.pi / 3)) (hH : poincareArcH k m θ = 0) :
    unitCircleUHP θ ∈
      TauCeti.ModularForm.canonicalReps (discriminantPowMulPoincare (by omega) heven hm) := by
  set f := discriminantPowMulPoincare (by omega) heven hm
  have hIcc : θ ∈ Set.Icc (Real.pi / 2) (2 * Real.pi / 3) := ⟨hθ.1.le, hθ.2.le⟩
  have hIoo : θ ∈ Set.Ioo 0 Real.pi :=
    ⟨by linarith [hθ.1, Real.pi_pos], by linarith [hθ.2, Real.pi_pos]⟩
  have hG : poincareSeries k m (unitCircleUHP θ) = 0 :=
    (poincareArcH_eq_zero_iff heven m hIoo).mp hH
  have hf0 : f (unitCircleUHP θ) = 0 :=
    (discriminantPowMulPoincare_eq_zero_iff (by omega) heven hm (unitCircleUHP θ)).mpr hG
  have hord_pos : 0 < TauCeti.orderOfVanishingAt (⇑f) (unitCircleUHP θ) :=
    (TauCeti.orderOfVanishingAt_pos_iff f.holo'
      (discriminantPowMulPoincare_ne_zero (by omega) heven hm)).mpr hf0
  rw [TauCeti.ModularForm.mem_canonicalReps, TauCeti.ModularForm.mem_fdZeros]
  refine ⟨⟨unitCircleUHP_mem_fd hIcc, hord_pos.ne'⟩, Or.inr (Or.inr ⟨?_, ?_, ?_⟩)⟩
  · intro heq
    have hp : unitCircleUHP θ = unitCircleUHP (2 * Real.pi / 3) := by
      rw [unitCircleUHP_two_pi_div_three]; exact UpperHalfPlane.ext heq
    exact hθ.2.ne (unitCircleUHP_injOn_Icc hIcc ⟨by linarith [Real.pi_pos], le_rfl⟩ hp)
  · exact norm_coe_unitCircleUHP hIoo
  · change (unitCircleUHP θ).re < 0
    rw [re_unitCircleUHP hIoo, ← Real.cos_pi_div_two]
    exact Real.strictAntiOn_cos ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
      ⟨hIoo.1.le, hIoo.2.le⟩ hθ.1

private lemma canonicalReps_exact_classification
    {k m : ℤ} (heven : Even k) (hk : 4 ≤ k) (hm : m ≤ 0) (hkm : m ≤ -1 ∨ 10 ≤ k) :
    let f := discriminantPowMulPoincare (by omega) heven hm
    ∃ θ : ℤ → ℝ,
      (∀ i ∈ Set.Icc 1 (rankinQuotient k - m),
        θ i ∈ Set.Ioo (poincareSignPoint k m (i - 1)) (poincareSignPoint k m i) ∧
        poincareArcH k m (θ i) = 0) ∧
      (∀ p, p ∈ TauCeti.ModularForm.canonicalReps f ↔
        ∃ i ∈ Set.Icc 1 (rankinQuotient k - m), unitCircleUHP (θ i) = p) ∧
      ∀ p ∈ TauCeti.ModularForm.canonicalReps f, TauCeti.orderOfVanishingAt (⇑f) p = 1 := by
  classical
  intro f
  let θ : ℤ → ℝ := fun i ↦
    if h : 1 ≤ i ∧ i ≤ rankinQuotient k - m then
      Classical.choose (exists_poincareArcH_eq_zero_in_Ioo_signPoint heven hk hm hkm h.1 h.2)
    else 0
  have hθ_spec : ∀ i ∈ Set.Icc 1 (rankinQuotient k - m),
      θ i ∈ Set.Ioo (poincareSignPoint k m (i - 1)) (poincareSignPoint k m i) ∧
      poincareArcH k m (θ i) = 0 := fun i hi ↦ by
    simp only [θ, hi.1, hi.2, and_self, ↓reduceDIte]
    exact Classical.choose_spec
      (exists_poincareArcH_eq_zero_in_Ioo_signPoint heven hk hm hkm hi.1 hi.2)
  set I : Finset ℤ := Finset.Icc 1 (rankinQuotient k - m)
  set S : Finset ℍ := I.image (fun i ↦ unitCircleUHP (θ i))
  have hsub : S ⊆ TauCeti.ModularForm.canonicalReps f := by
    intro p hp
    rcases Finset.mem_image.mp hp with ⟨i, hi, rfl⟩
    have hi' : i ∈ Set.Icc 1 (rankinQuotient k - m) := Finset.mem_Icc.mp hi
    have hsp := hθ_spec i hi'
    exact unitCircleUHP_mem_canonicalReps_of_poincareArcH_eq_zero heven hk hm
      (Ioo_poincareSignPoint_subset_Ioo heven hi'.1 hi'.2 hsp.1) hsp.2
  have hinj : Set.InjOn (fun i ↦ unitCircleUHP (θ i)) (I : Set ℤ) := by
    intro i₁ hi₁ i₂ hi₂ heq
    have hi₁' : i₁ ∈ Set.Icc 1 (rankinQuotient k - m) := Finset.mem_Icc.mp hi₁
    have hi₂' : i₂ ∈ Set.Icc 1 (rankinQuotient k - m) := Finset.mem_Icc.mp hi₂
    have h1 := hθ_spec i₁ hi₁'
    have h2 := hθ_spec i₂ hi₂'
    have hθeq : θ i₁ = θ i₂ := unitCircleUHP_injOn
      (Set.Ioo_subset_Ioo (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
        (Ioo_poincareSignPoint_subset_Ioo heven hi₁'.1 hi₁'.2 h1.1))
      (Set.Ioo_subset_Ioo (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
        (Ioo_poincareSignPoint_subset_Ioo heven hi₂'.1 hi₂'.2 h2.1)) heq
    by_contra hne
    exact Set.disjoint_left.mp (disjoint_Ioo_poincareSignPoint heven (by omega) hm hi₁' hi₂' hne)
      h1.1 (hθeq ▸ h2.1)
  have hN_nonneg : 0 ≤ rankinQuotient k - m := by
    have := rankinQuotient_nonneg heven hk; omega
  have hcardS : (S.card : ℤ) = rankinQuotient k - m := by
    rw [Finset.card_image_of_injOn hinj, Int.card_Icc]; omega
  have hpos_ord : ∀ p ∈ TauCeti.ModularForm.canonicalReps f,
      1 ≤ TauCeti.orderOfVanishingAt (⇑f) p := fun p hp ↦ by
    have hne : TauCeti.orderOfVanishingAt (⇑f) p ≠ 0 :=
      (TauCeti.ModularForm.mem_fdZeros.mp (TauCeti.ModularForm.mem_canonicalReps.mp hp).1).2
    have hnn : 0 ≤ TauCeti.orderOfVanishingAt (⇑f) p :=
      TauCeti.orderOfVanishingAt_nonneg f.holo' p
    omega
  have hsum_le := sum_orderOfVanishingAt_canonicalReps_discriminantPowMulPoincare_le heven hk hm
  have hsum_S_ge : rankinQuotient k - m ≤ ∑ p ∈ S, TauCeti.orderOfVanishingAt (⇑f) p := by
    calc rankinQuotient k - m = ∑ _p ∈ S, (1 : ℤ) := by simp [hcardS]
      _ ≤ ∑ p ∈ S, TauCeti.orderOfVanishingAt (⇑f) p :=
          Finset.sum_le_sum fun p hp ↦ hpos_ord p (hsub hp)
  have hsum_compl_nonneg : 0 ≤ ∑ p ∈ TauCeti.ModularForm.canonicalReps f \ S,
      TauCeti.orderOfVanishingAt (⇑f) p :=
    Finset.sum_nonneg fun p hp ↦ by linarith [hpos_ord p (Finset.mem_sdiff.mp hp).1]
  have hsplit : ∑ p ∈ S, TauCeti.orderOfVanishingAt (⇑f) p +
      ∑ p ∈ TauCeti.ModularForm.canonicalReps f \ S, TauCeti.orderOfVanishingAt (⇑f) p =
      ∑ p ∈ TauCeti.ModularForm.canonicalReps f, TauCeti.orderOfVanishingAt (⇑f) p := by
    rw [add_comm]; exact Finset.sum_sdiff hsub
  have : ∑ p ∈ TauCeti.ModularForm.canonicalReps f \ S,
      TauCeti.orderOfVanishingAt (⇑f) p = 0 := by linarith
  have hS_eq : TauCeti.ModularForm.canonicalReps f = S := by
    refine Finset.Subset.antisymm (fun p hp ↦ ?_) hsub
    by_contra hpS
    have hmem : p ∈ TauCeti.ModularForm.canonicalReps f \ S := Finset.mem_sdiff.mpr ⟨hp, hpS⟩
    have hge1 := hpos_ord p hp
    have hle0 : TauCeti.orderOfVanishingAt (⇑f) p ≤ 0 := by
      have hsingle := Finset.single_le_sum (f := fun q ↦ TauCeti.orderOfVanishingAt (⇑f) q)
        (fun q hq ↦ by linarith [hpos_ord q (Finset.mem_sdiff.mp hq).1]) hmem
      linarith
    omega
  have hsum_S_eq : ∑ p ∈ S, TauCeti.orderOfVanishingAt (⇑f) p = ∑ _p ∈ S, (1 : ℤ) := by
    simp only [Finset.sum_const, nsmul_eq_mul, mul_one, hcardS]; linarith
  have hord_one : ∀ p ∈ TauCeti.ModularForm.canonicalReps f,
      TauCeti.orderOfVanishingAt (⇑f) p = 1 := by
    rw [hS_eq]
    intro p hp
    have hle := Finset.sum_eq_sum_iff_of_le (s := S) (fun q hq ↦ hpos_ord q (hS_eq ▸ hq))
    exact (hle.mp hsum_S_eq.symm p hp).symm
  have hreps_iff : ∀ p, p ∈ TauCeti.ModularForm.canonicalReps f ↔
      ∃ i ∈ Set.Icc 1 (rankinQuotient k - m), unitCircleUHP (θ i) = p := fun p ↦ by
    rw [hS_eq, Finset.mem_image]
    simp only [I, Finset.mem_Icc, Set.mem_Icc]
  exact ⟨θ, hθ_spec, hreps_iff, hord_one⟩

/-- **Rankin's uniqueness theorem on bracketing intervals**: for even $k \ge 4$, $m \le 0$ with
$m \le -1$ or $k \ge 10$, and $1 \le i \le m(k) - m$, $H_{k,m}$ has a unique zero in
$(\beta_{k,m}^{(i-1)}, \beta_{k,m}^{(i)})$. -/
theorem existsUnique_poincareArcH_eq_zero_in_Ioo_signPoint {k m i : ℤ} (heven : Even k)
    (hk : 4 ≤ k) (hm : m ≤ 0) (hkm : m ≤ -1 ∨ 10 ≤ k) (hi₁ : 1 ≤ i)
    (hi₂ : i ≤ rankinQuotient k - m) :
    ∃! θ : ℝ, θ ∈ Set.Ioo (poincareSignPoint k m (i - 1)) (poincareSignPoint k m i) ∧
      poincareArcH k m θ = 0 := by
  classical
  obtain ⟨θ₀, hθ₀_spec, hreps_iff, _⟩ := canonicalReps_exact_classification heven hk hm hkm
  refine ⟨θ₀ i, hθ₀_spec i ⟨hi₁, hi₂⟩, fun θ ⟨hθ_mem, hθ_zero⟩ ↦ ?_⟩
  have hmem_reps := unitCircleUHP_mem_canonicalReps_of_poincareArcH_eq_zero heven hk hm
    (Ioo_poincareSignPoint_subset_Ioo heven hi₁ hi₂ hθ_mem) hθ_zero
  rcases (hreps_iff _).mp hmem_reps with ⟨j, hj', heq⟩
  have hθj := hθ₀_spec j hj'
  have hθ_eq : θ₀ j = θ := unitCircleUHP_injOn
    (Set.Ioo_subset_Ioo (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
      (Ioo_poincareSignPoint_subset_Ioo heven hj'.1 hj'.2 hθj.1))
    (Set.Ioo_subset_Ioo (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
      (Ioo_poincareSignPoint_subset_Ioo heven hi₁ hi₂ hθ_mem)) heq
  have hji : j = i := by
    by_contra hne
    exact Set.disjoint_left.mp
      (disjoint_Ioo_poincareSignPoint heven (by omega) hm hj' ⟨hi₁, hi₂⟩ hne)
      hθj.1 (hθ_eq.symm ▸ hθ_mem)
  rw [← hji, hθ_eq]

/-- The canonical $i$-th open-arc zero $\tilde\alpha_{k,m}^{(i)} \in
(\beta_{k,m}^{(i-1)}, \beta_{k,m}^{(i)}) \subset (\pi/2, 2\pi/3)$ of $H_{k,m}$ (equivalently
$G_k(e^{i\theta}, m)$) for $1 \le i \le m(k) - m$, defaulting to $0$ outside the valid parameter
range. -/
noncomputable def poincareZero (k m i : ℤ) : ℝ :=
  @dite _ _ (Classical.propDecidable _)
    (fun h : ∃! θ : ℝ, θ ∈ Set.Ioo (poincareSignPoint k m (i - 1)) (poincareSignPoint k m i) ∧
        poincareArcH k m θ = 0 ↦ Classical.choose h)
    (fun _ ↦ 0)

theorem poincareZero_def (k m i : ℤ) :
    poincareZero k m i =
      @dite _ _ (Classical.propDecidable _)
        (fun h : ∃! θ : ℝ, θ ∈ Set.Ioo (poincareSignPoint k m (i - 1)) (poincareSignPoint k m i) ∧
            poincareArcH k m θ = 0 ↦ Classical.choose h)
        (fun _ ↦ 0) := by rfl

private lemma poincareZero_spec {k m i : ℤ} (heven : Even k) (hk : 4 ≤ k) (hm : m ≤ 0)
    (hkm : m ≤ -1 ∨ 10 ≤ k) (hi₁ : 1 ≤ i) (hi₂ : i ≤ rankinQuotient k - m) :
    poincareZero k m i ∈ Set.Ioo (poincareSignPoint k m (i - 1)) (poincareSignPoint k m i) ∧
      poincareArcH k m (poincareZero k m i) = 0 := by
  have hu := existsUnique_poincareArcH_eq_zero_in_Ioo_signPoint heven hk hm hkm hi₁ hi₂
  simp only [poincareZero_def, hu, ↓reduceDIte]
  exact (Classical.choose_spec hu).1

/-- For $1 \le i \le m(k) - m$, $\tilde\alpha_{k,m}^{(i)}$ lies in the $i$-th open sign-point
interval $(\beta_{k,m}^{(i-1)}, \beta_{k,m}^{(i)})$. -/
theorem poincareZero_mem_Ioo_signPoint {k m i : ℤ} (heven : Even k) (hk : 4 ≤ k) (hm : m ≤ 0)
    (hkm : m ≤ -1 ∨ 10 ≤ k) (hi₁ : 1 ≤ i) (hi₂ : i ≤ rankinQuotient k - m) :
    poincareZero k m i ∈ Set.Ioo (poincareSignPoint k m (i - 1)) (poincareSignPoint k m i) :=
  (poincareZero_spec heven hk hm hkm hi₁ hi₂).1

/-- For $1 \le i \le m(k) - m$, $\tilde\alpha_{k,m}^{(i)} \in (\pi/2, 2\pi/3)$. -/
theorem poincareZero_mem_Ioo {k m i : ℤ} (heven : Even k) (hk : 4 ≤ k) (hm : m ≤ 0)
    (hkm : m ≤ -1 ∨ 10 ≤ k) (hi₁ : 1 ≤ i) (hi₂ : i ≤ rankinQuotient k - m) :
    poincareZero k m i ∈ Set.Ioo (Real.pi / 2) (2 * Real.pi / 3) :=
  Ioo_poincareSignPoint_subset_Ioo heven hi₁ hi₂
    (poincareZero_mem_Ioo_signPoint heven hk hm hkm hi₁ hi₂)

/-- `poincareArcH k m` vanishes at `poincareZero k m i`. -/
@[simp]
theorem poincareArcH_poincareZero {k m i : ℤ} (heven : Even k) (hk : 4 ≤ k) (hm : m ≤ 0)
    (hkm : m ≤ -1 ∨ 10 ≤ k) (hi₁ : 1 ≤ i) (hi₂ : i ≤ rankinQuotient k - m) :
    poincareArcH k m (poincareZero k m i) = 0 :=
  (poincareZero_spec heven hk hm hkm hi₁ hi₂).2

/-- `poincareSeries k m` vanishes at `unitCircleUHP (poincareZero k m i)`. -/
@[simp]
theorem poincareSeries_unitCircleUHP_poincareZero {k m i : ℤ} (heven : Even k) (hk : 4 ≤ k)
    (hm : m ≤ 0) (hkm : m ≤ -1 ∨ 10 ≤ k) (hi₁ : 1 ≤ i) (hi₂ : i ≤ rankinQuotient k - m) :
    poincareSeries k m (unitCircleUHP (poincareZero k m i)) = 0 := by
  have hmem := poincareZero_mem_Ioo heven hk hm hkm hi₁ hi₂
  have hIoo : poincareZero k m i ∈ Set.Ioo 0 Real.pi :=
    ⟨by linarith [hmem.1, Real.pi_pos], by linarith [hmem.2, Real.pi_pos]⟩
  exact (poincareArcH_eq_zero_iff heven m hIoo).mp
    (poincareArcH_poincareZero heven hk hm hkm hi₁ hi₂)

/-- Uniqueness characterization: any zero of $H_{k,m}$ inside
$(\beta_{k,m}^{(i-1)}, \beta_{k,m}^{(i)})$ equals `poincareZero k m i`. -/
theorem poincareZero_eq_of_mem_Ioo_signPoint {k m i : ℤ} (heven : Even k) (hk : 4 ≤ k)
    (hm : m ≤ 0) (hkm : m ≤ -1 ∨ 10 ≤ k) (hi₁ : 1 ≤ i) (hi₂ : i ≤ rankinQuotient k - m)
    {θ : ℝ} (hθ : θ ∈ Set.Ioo (poincareSignPoint k m (i - 1)) (poincareSignPoint k m i))
    (hH : poincareArcH k m θ = 0) :
    θ = poincareZero k m i := by
  have hu := existsUnique_poincareArcH_eq_zero_in_Ioo_signPoint heven hk hm hkm hi₁ hi₂
  have h1 := poincareZero_spec heven hk hm hkm hi₁ hi₂
  exact hu.unique ⟨hθ, hH⟩ h1

/-- Strict ordering $\tilde\alpha_{k,m}^{(i_1)} < \tilde\alpha_{k,m}^{(i_2)}$ for
$1 \le i_1 < i_2 \le m(k) - m$. -/
theorem poincareZero_strictMono {k m : ℤ} (heven : Even k) (hk : 4 ≤ k) (hm : m ≤ 0)
    (hkm : m ≤ -1 ∨ 10 ≤ k) {i₁ i₂ : ℤ} (hi₁ : 1 ≤ i₁) (hi₂ : i₂ ≤ rankinQuotient k - m)
    (hii : i₁ < i₂) :
    poincareZero k m i₁ < poincareZero k m i₂ := by
  have h1 := (poincareZero_mem_Ioo_signPoint heven hk hm hkm hi₁ (by omega)).2
  have h2 := (poincareZero_mem_Ioo_signPoint heven hk hm hkm (by omega) hi₂).1
  have hmid : poincareSignPoint k m i₁ ≤ poincareSignPoint k m (i₂ - 1) :=
    poincareSignPoint_mono heven (by omega) hm (by omega) (by omega) (by omega)
  linarith

/-- Monotonicity $\tilde\alpha_{k,m}^{(i_1)} \le \tilde\alpha_{k,m}^{(i_2)}$ for
$1 \le i_1 \le i_2 \le m(k) - m$. -/
theorem poincareZero_mono {k m : ℤ} (heven : Even k) (hk : 4 ≤ k) (hm : m ≤ 0)
    (hkm : m ≤ -1 ∨ 10 ≤ k) {i₁ i₂ : ℤ} (hi₁ : 1 ≤ i₁) (hi₂ : i₂ ≤ rankinQuotient k - m)
    (hii : i₁ ≤ i₂) :
    poincareZero k m i₁ ≤ poincareZero k m i₂ := by
  rcases eq_or_lt_of_le hii with rfl | hlt
  · exact le_rfl
  · exact (poincareZero_strictMono heven hk hm hkm hi₁ hi₂ hlt).le

/-- Complete classification of open-arc zeros of $H_{k,m}$: every zero in $(\pi/2, 2\pi/3)$ equals
`poincareZero k m i` for a unique $i \in [1, m(k) - m]$. -/
theorem existsUnique_poincareZero_of_poincareArcH_eq_zero {k m : ℤ} (heven : Even k) (hk : 4 ≤ k)
    (hm : m ≤ 0) (hkm : m ≤ -1 ∨ 10 ≤ k) {θ : ℝ}
    (hθ : θ ∈ Set.Ioo (Real.pi / 2) (2 * Real.pi / 3)) (hH : poincareArcH k m θ = 0) :
    ∃! i : ℤ, i ∈ Set.Icc 1 (rankinQuotient k - m) ∧ θ = poincareZero k m i := by
  classical
  obtain ⟨θ₀, hθ₀_spec, hreps_iff, _⟩ := canonicalReps_exact_classification heven hk hm hkm
  have hmem := unitCircleUHP_mem_canonicalReps_of_poincareArcH_eq_zero heven hk hm hθ hH
  rcases (hreps_iff _).mp hmem with ⟨i, hi', heq⟩
  have hθi := hθ₀_spec i hi'
  have hθ_eq_θi : θ = θ₀ i := (unitCircleUHP_injOn
    (Set.Ioo_subset_Ioo (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
      (Ioo_poincareSignPoint_subset_Ioo heven hi'.1 hi'.2 hθi.1))
    (Set.Ioo_subset_Ioo (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos]) hθ) heq).symm
  have hθi_eq : θ₀ i = poincareZero k m i :=
    poincareZero_eq_of_mem_Ioo_signPoint heven hk hm hkm hi'.1 hi'.2 hθi.1 hθi.2
  refine ⟨i, ⟨hi', hθ_eq_θi.trans hθi_eq⟩, fun j ⟨hj, hθj⟩ ↦ ?_⟩
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have := poincareZero_strictMono heven hk hm hkm hj.1 hi'.2 hlt; linarith
  · have := poincareZero_strictMono heven hk hm hkm hi'.1 hj.2 hgt; linarith

/-- Complete classification of open-arc zeros of $G_k(e^{i\theta}, m)$ for
$\theta \in (\pi/2, 2\pi/3)$. -/
theorem poincareSeries_unitCircleUHP_eq_zero_iff_exists_poincareZero {k m : ℤ} (heven : Even k)
    (hk : 4 ≤ k) (hm : m ≤ 0) (hkm : m ≤ -1 ∨ 10 ≤ k) {θ : ℝ}
    (hθ : θ ∈ Set.Ioo (Real.pi / 2) (2 * Real.pi / 3)) :
    poincareSeries k m (unitCircleUHP θ) = 0 ↔
      ∃ i ∈ Set.Icc 1 (rankinQuotient k - m), θ = poincareZero k m i := by
  have hIoo : θ ∈ Set.Ioo 0 Real.pi :=
    ⟨by linarith [hθ.1, Real.pi_pos], by linarith [hθ.2, Real.pi_pos]⟩
  rw [← poincareArcH_eq_zero_iff heven m hIoo]
  constructor
  · intro hH
    obtain ⟨i, hi, _⟩ := existsUnique_poincareZero_of_poincareArcH_eq_zero heven hk hm hkm hθ hH
    exact ⟨i, hi⟩
  · rintro ⟨i, hi, rfl⟩
    exact poincareArcH_poincareZero heven hk hm hkm hi.1 hi.2

/-- Every open-arc zero `unitCircleUHP (poincareZero k m i)` is simple for
`discriminantPowMulPoincare`. -/
theorem orderOfVanishingAt_discriminantPowMulPoincare_poincareZero {k m i : ℤ} (heven : Even k)
    (hk : 4 ≤ k) (hm : m ≤ 0) (hkm : m ≤ -1 ∨ 10 ≤ k) (hi₁ : 1 ≤ i)
    (hi₂ : i ≤ rankinQuotient k - m) :
    TauCeti.orderOfVanishingAt (discriminantPowMulPoincare (by omega) heven hm)
      (unitCircleUHP (poincareZero k m i)) = 1 := by
  obtain ⟨_, _, _, hord_one⟩ := canonicalReps_exact_classification heven hk hm hkm
  exact hord_one _ (unitCircleUHP_mem_canonicalReps_of_poincareArcH_eq_zero heven hk hm
    (poincareZero_mem_Ioo heven hk hm hkm hi₁ hi₂)
    (poincareArcH_poincareZero heven hk hm hkm hi₁ hi₂))

/-- Every zero of $G_k(z, m)$ in the standard closed fundamental domain $\mathcal{D}$ lies on the
unit circle $|z| = 1$. -/
theorem norm_eq_one_of_poincareSeries_eq_zero_of_mem_fd {k m : ℤ} (heven : Even k) (hk : 4 ≤ k)
    (hm : m ≤ 0) (hkm : m ≤ -1 ∨ 10 ≤ k) {z : ℍ} (hz : z ∈ ModularGroup.fd)
    (hG : poincareSeries k m z = 0) :
    ‖(z : ℂ)‖ = 1 := by
  classical
  set f := discriminantPowMulPoincare (by omega) heven hm
  have hnorm_ge : (1 : ℝ) ≤ ‖(z : ℂ)‖ := by
    have h1 := hz.1; rw [Complex.normSq_eq_norm_sq] at h1; nlinarith [norm_nonneg (z : ℂ)]
  by_contra hne
  have hgt : (1 : ℝ) < ‖(z : ℂ)‖ := lt_of_le_of_ne hnorm_ge (Ne.symm hne)
  obtain ⟨θ₀, hθ₀_spec, hreps_iff, _⟩ := canonicalReps_exact_classification heven hk hm hkm
  have hre_abs : |(z : ℂ).re| ≤ 1 / 2 := hz.2
  have hf0 : f z = 0 := (discriminantPowMulPoincare_eq_zero_iff (by omega) heven hm z).mpr hG
  have hord_ne : TauCeti.orderOfVanishingAt (⇑f) z ≠ 0 :=
    TauCeti.orderOfVanishingAt_ne_zero_of_eq_zero f.holo'
      (discriminantPowMulPoincare_ne_zero (by omega) heven hm) hf0
  have hmem_rep : ∃ p ∈ TauCeti.ModularForm.canonicalReps f, 1 < ‖(p : ℂ)‖ := by
    by_cases hre_lt : |(z : ℂ).re| < 1 / 2
    · refine ⟨z, ?_, hgt⟩
      rw [TauCeti.ModularForm.mem_canonicalReps, TauCeti.ModularForm.mem_fdZeros]
      exact ⟨⟨hz, hord_ne⟩, Or.inl ⟨hgt, hre_lt⟩⟩
    · rcases eq_or_eq_neg_of_abs_eq (le_antisymm hre_abs (not_lt.mp hre_lt)) with hpos | hneg
      · set w : ℍ := (-1 : ℝ) +ᵥ z
        have hw_re : (w : ℂ).re = -(1 / 2 : ℝ) := by
          change (-1 : ℝ) + (z : ℂ).re = -(1 / 2 : ℝ); linarith
        have hw_im : (w : ℂ).im = (z : ℂ).im := by simp [w]
        have hw_norm : ‖(w : ℂ)‖ = ‖(z : ℂ)‖ := by
          rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), ← Complex.normSq_eq_norm_sq,
            ← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.normSq_apply,
            hw_re, hpos, hw_im]; ring
        have hw_fd : w ∈ ModularGroup.fd := by
          refine ⟨?_, ?_⟩
          · rw [Complex.normSq_eq_norm_sq, hw_norm]; nlinarith [norm_nonneg (z : ℂ)]
          · change |(w : ℂ).re| ≤ 1 / 2; rw [hw_re]; norm_num
        have hw_ord : TauCeti.orderOfVanishingAt (⇑f) w ≠ 0 := by
          have hord_eq : TauCeti.orderOfVanishingAt (⇑f) w = TauCeti.orderOfVanishingAt (⇑f) z := by
            rw [← TauCeti.ModularForm.orderOfVanishingOnOrbit_mk f w,
              ← TauCeti.ModularForm.orderOfVanishingOnOrbit_mk f z]
            have horb := TauCeti.ModularGroup.orbit_mk_int_vadd (-1 : ℤ) z
            simpa [w] using congrArg (TauCeti.ModularForm.orderOfVanishingOnOrbit f) horb
          rwa [hord_eq]
        refine ⟨w, ?_, hw_norm.symm ▸ hgt⟩
        rw [TauCeti.ModularForm.mem_canonicalReps, TauCeti.ModularForm.mem_fdZeros]
        exact ⟨⟨hw_fd, hw_ord⟩, Or.inr (Or.inl ⟨hw_re, hw_norm.symm ▸ hgt⟩)⟩
      · refine ⟨z, ?_, hgt⟩
        rw [TauCeti.ModularForm.mem_canonicalReps, TauCeti.ModularForm.mem_fdZeros]
        exact ⟨⟨hz, hord_ne⟩, Or.inr (Or.inl ⟨hneg, hgt⟩)⟩
  obtain ⟨p, hp_mem, hp_gt⟩ := hmem_rep
  rcases (hreps_iff p).mp hp_mem with ⟨i, hi', rfl⟩
  have hIoo : θ₀ i ∈ Set.Ioo 0 Real.pi :=
    Set.Ioo_subset_Ioo (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
      (Ioo_poincareSignPoint_subset_Ioo heven hi'.1 hi'.2 (hθ₀_spec i hi').1)
  rw [norm_coe_unitCircleUHP hIoo] at hp_gt
  exact lt_irrefl 1 hp_gt

/-- **Rankin's full fundamental-domain localization**: every zero of $G_k(z, m)$ in the standard
fundamental domain $\mathcal{F} = \{z \in \mathcal{D} : \mathrm{Re}(z) \le 0\} \cup
\{z \in \mathcal{D} : |z| > 1,\, 0 < \mathrm{Re}(z) < 1/2\}$ lies on the closed unit-circle arc
$A = \{e^{i\theta} : \theta \in [\pi/2, 2\pi/3]\}$. -/
theorem exists_theta_Icc_of_poincareSeries_eq_zero_of_mem_fd_left {k m : ℤ} (heven : Even k)
    (hk : 4 ≤ k) (hm : m ≤ 0) (hkm : m ≤ -1 ∨ 10 ≤ k) {z : ℍ}
    (hz : (z ∈ ModularGroup.fd ∧ z.re ≤ 0) ∨
      (1 < ‖(z : ℂ)‖ ∧ 0 < z.re ∧ z.re < 1 / 2))
    (hG : poincareSeries k m z = 0) :
    ∃ θ ∈ Set.Icc (Real.pi / 2) (2 * Real.pi / 3), z = unitCircleUHP θ := by
  have hz_fd : z ∈ ModularGroup.fd := by
    rcases hz with ⟨hfd, _⟩ | ⟨hgt, hre0, hre1⟩
    · exact hfd
    · refine ⟨by rw [Complex.normSq_eq_norm_sq]; nlinarith, ?_⟩
      change |z.re| ≤ 1 / 2; rw [abs_of_pos hre0]; exact hre1.le
  have hnorm : ‖(z : ℂ)‖ = 1 :=
    norm_eq_one_of_poincareSeries_eq_zero_of_mem_fd heven hk hm hkm hz_fd hG
  have hre_nonpos : z.re ≤ 0 := by
    rcases hz with ⟨_, hle⟩ | ⟨hgt, _, _⟩
    · exact hle
    · linarith
  have hre_ge : -(1 / 2 : ℝ) ≤ z.re := (abs_le.mp hz_fd.2).1
  have hcos_2pi3 : Real.arccos (-(1 / 2 : ℝ)) = 2 * Real.pi / 3 := by
    rw [show -(1 / 2 : ℝ) = Real.cos (2 * Real.pi / 3) by
      rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring,
        Real.cos_pi_sub, Real.cos_pi_div_three]]
    exact Real.arccos_cos (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
  have h1 : Real.pi / 2 ≤ Real.arccos z.re := by
    rw [← Real.arccos_zero]; exact Real.arccos_le_arccos hre_nonpos
  have h2 : Real.arccos z.re ≤ 2 * Real.pi / 3 := by
    rw [← hcos_2pi3]; exact Real.arccos_le_arccos hre_ge
  refine ⟨Real.arccos z.re, ⟨h1, h2⟩, ?_⟩
  have hIoo : Real.arccos z.re ∈ Set.Ioo 0 Real.pi :=
    ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have hre_eq : (z : ℂ).re = (unitCircleUHP (Real.arccos z.re) : ℂ).re := by
    change z.re = (unitCircleUHP (Real.arccos z.re)).re
    rw [re_unitCircleUHP hIoo, Real.cos_arccos (by linarith) (by linarith)]
  have him_sq : (z : ℂ).im ^ 2 = (unitCircleUHP (Real.arccos z.re) : ℂ).im ^ 2 := by
    have hz1 : (z : ℂ).re ^ 2 + (z : ℂ).im ^ 2 = 1 := by
      rw [sq, sq, ← Complex.normSq_apply, Complex.normSq_eq_norm_sq, hnorm, one_pow]
    have hu1 : (unitCircleUHP (Real.arccos z.re) : ℂ).re ^ 2 +
        (unitCircleUHP (Real.arccos z.re) : ℂ).im ^ 2 = 1 := by
      rw [sq, sq, ← Complex.normSq_apply, Complex.normSq_eq_norm_sq,
        norm_coe_unitCircleUHP hIoo, one_pow]
    rw [hre_eq] at hz1; linarith
  have him_eq : (z : ℂ).im = (unitCircleUHP (Real.arccos z.re) : ℂ).im := by
    have hz_im : 0 < (z : ℂ).im := z.im_pos
    have hu_im : 0 < (unitCircleUHP (Real.arccos z.re) : ℂ).im :=
      (unitCircleUHP (Real.arccos z.re)).im_pos
    nlinarith
  exact UpperHalfPlane.ext (Complex.ext hre_eq him_eq)

/-! ### 3. Symmetric Cosine Lower Bound and Sign-Preservation Displacement Criterion -/

private lemma sin_ge_three_div_pi_mul {u : ℝ} (hu0 : 0 ≤ u) (hu : u ≤ Real.pi / 6) :
    (3 / Real.pi) * u ≤ Real.sin u := by
  have : 0 < Real.pi := Real.pi_pos
  rcases eq_or_lt_of_le hu0 with rfl | hu_pos
  · simp
  rcases eq_or_lt_of_le hu with rfl | hu_lt
  · rw [Real.sin_pi_div_six]; field_simp; norm_num
  let g : ℝ → ℝ := fun x ↦ Real.sin x - (3 / Real.pi) * x
  have hg_deriv : ∀ x, HasDerivAt g (Real.cos x - 3 / Real.pi) x := fun x ↦
    (Real.hasDerivAt_sin x).sub (by simpa using (hasDerivAt_id x).const_mul (3 / Real.pi))
  by_contra! hlt
  have hg_neg : g u < 0 := by dsimp only [g]; linarith
  have hg0 : g 0 = 0 := by simp [g]
  have hg6 : g (Real.pi / 6) = 0 := by
    dsimp only [g]; rw [Real.sin_pi_div_six]; field_simp; ring
  obtain ⟨c₁, hc₁_mem, hc₁_eq⟩ := exists_hasDerivAt_eq_slope g (fun x ↦ Real.cos x - 3 / Real.pi)
    hu_pos (fun x _ ↦ (hg_deriv x).continuousAt.continuousWithinAt)
    (fun x _ ↦ hg_deriv x)
  obtain ⟨c₂, hc₂_mem, hc₂_eq⟩ := exists_hasDerivAt_eq_slope g (fun x ↦ Real.cos x - 3 / Real.pi)
    hu_lt (fun x _ ↦ (hg_deriv x).continuousAt.continuousWithinAt)
    (fun x _ ↦ hg_deriv x)
  have h1 : Real.cos c₁ - 3 / Real.pi < 0 := by
    rw [hc₁_eq, hg0, sub_zero, sub_zero]; exact div_neg_of_neg_of_pos hg_neg hu_pos
  have h2 : 0 < Real.cos c₂ - 3 / Real.pi := by
    rw [hc₂_eq, hg6, zero_sub]; exact div_pos (by linarith) (by linarith)
  have hcos_anti : Real.cos c₂ < Real.cos c₁ :=
    Real.strictAntiOn_cos ⟨by linarith [hc₁_mem.1], by linarith [hc₁_mem.2]⟩
      ⟨by linarith [hc₂_mem.1], by linarith [hc₂_mem.2]⟩ (lt_trans hc₁_mem.2 hc₂_mem.1)
  linarith

private lemma poincareBaselineZero_sub_mem_Ioo_signPoint {k m i : ℤ} {δ : ℝ} (heven : Even k)
    (hk : 4 ≤ k) (hm : m < 0) (hi₁ : 1 ≤ i) (hi₂ : i ≤ rankinQuotient k - m) (hδ0 : 0 < δ)
    (hδ : δ ≤ Real.pi / (3 * ((k : ℝ) - 4 * (m : ℝ) * Real.pi))) :
    poincareBaselineZero k m i - δ ∈
      Set.Ioo (poincareSignPoint k m (i - 1)) (poincareSignPoint k m i) := by
  have hkm_pos : 0 < (k : ℝ) - 4 * (m : ℝ) * Real.pi := by
    have hkR : (4 : ℝ) ≤ k := by exact_mod_cast hk
    have hmR : (m : ℝ) < 0 := Int.cast_lt_zero.mpr hm
    nlinarith [Real.pi_pos]
  have hsub_lt := poincarePhase_sub_lt (k := k) (m := m) hm
    (poincareSignPoint_mem_Icc heven (j := i - 1) (by omega) (by omega))
    (poincareBaselineZero_mem_Icc heven hi₁ hi₂)
    (poincareSignPoint_lt_poincareBaselineZero heven (by omega) hm.le hi₁ hi₂)
  rw [poincarePhase_poincareBaselineZero heven hi₁ hi₂,
    poincarePhase_poincareSignPoint heven (by omega) (by omega),
    poincareBaselineTarget_eq_add_pi_div_two heven] at hsub_lt
  have hphase_diff : poincareBaselineZero k m i - poincareSignPoint k m (i - 1) >
      Real.pi / ((k : ℝ) - 4 * (m : ℝ) * Real.pi) := by
    have hidx : (k + weightModFour k) / 4 + (i - 1) = (k + weightModFour k) / 4 + i - 1 := by omega
    rw [hidx] at hsub_lt; push_cast at hsub_lt
    have : Real.pi / 2 < ((k : ℝ) - 4 * (m : ℝ) * Real.pi) / 2 *
        (poincareBaselineZero k m i - poincareSignPoint k m (i - 1)) := by linarith
    rw [gt_iff_lt, div_lt_iff₀ hkm_pos]; linarith
  have hδ_lt : δ < Real.pi / ((k : ℝ) - 4 * (m : ℝ) * Real.pi) := by
    refine lt_of_le_of_lt hδ ?_
    rw [div_lt_div_iff₀ (by positivity) hkm_pos]; nlinarith [Real.pi_pos]
  have hlt_right := poincareBaselineZero_lt_poincareSignPoint heven (by omega) hm.le hi₁ hi₂
  exact ⟨by linarith, by linarith⟩

private lemma poincareBaselineZero_add_mem_Ioo_signPoint {k m i : ℤ} {δ : ℝ} (heven : Even k)
    (hk : 4 ≤ k) (hm : m < 0) (hi₁ : 1 ≤ i) (hi₂ : i ≤ rankinQuotient k - m) (hδ0 : 0 < δ)
    (hδ : δ ≤ Real.pi / (3 * ((k : ℝ) - 4 * (m : ℝ) * Real.pi))) :
    poincareBaselineZero k m i + δ ∈
      Set.Ioo (poincareSignPoint k m (i - 1)) (poincareSignPoint k m i) := by
  have hkm_pos : 0 < (k : ℝ) - 4 * (m : ℝ) * Real.pi := by
    have hkR : (4 : ℝ) ≤ k := by exact_mod_cast hk
    have hmR : (m : ℝ) < 0 := Int.cast_lt_zero.mpr hm
    nlinarith [Real.pi_pos]
  have hsub_lt := poincarePhase_sub_lt (k := k) (m := m) hm
    (poincareBaselineZero_mem_Icc heven hi₁ hi₂)
    (poincareSignPoint_mem_Icc heven (j := i) (by omega) hi₂)
    (poincareBaselineZero_lt_poincareSignPoint heven (by omega) hm.le hi₁ hi₂)
  rw [poincarePhase_poincareBaselineZero heven hi₁ hi₂,
    poincarePhase_poincareSignPoint heven (by omega) hi₂,
    poincareBaselineTarget_eq_add_pi_div_two heven] at hsub_lt
  have hphase_diff : poincareSignPoint k m i - poincareBaselineZero k m i >
      Real.pi / ((k : ℝ) - 4 * (m : ℝ) * Real.pi) := by
    push_cast at hsub_lt
    have : Real.pi / 2 < ((k : ℝ) - 4 * (m : ℝ) * Real.pi) / 2 *
        (poincareSignPoint k m i - poincareBaselineZero k m i) := by linarith
    rw [gt_iff_lt, div_lt_iff₀ hkm_pos]; linarith
  have hδ_lt : δ < Real.pi / ((k : ℝ) - 4 * (m : ℝ) * Real.pi) := by
    refine lt_of_le_of_lt hδ ?_
    rw [div_lt_div_iff₀ (by positivity) hkm_pos]; nlinarith [Real.pi_pos]
  have hlt_left := poincareSignPoint_lt_poincareBaselineZero heven (by omega) hm.le hi₁ hi₂
  exact ⟨by linarith, by linarith⟩

private lemma abs_cos_poincarePhase_eq_sin_abs_diff {k m i : ℤ} (heven : Even k) (hi₁ : 1 ≤ i)
    (hi₂ : i ≤ rankinQuotient k - m) (θ : ℝ) :
    |Real.cos (poincarePhase k m θ)| =
      |Real.sin (poincarePhase k m θ - poincarePhase k m (poincareBaselineZero k m i))| := by
  set u := poincarePhase k m θ - poincarePhase k m (poincareBaselineZero k m i)
  have hrew : poincarePhase k m θ =
      (u + Real.pi / 2) + (((k + weightModFour k) / 4 + i - 1 : ℤ) : ℝ) * Real.pi := by
    dsimp only [u]
    rw [poincarePhase_poincareBaselineZero heven hi₁ hi₂,
      poincareBaselineTarget_eq_add_pi_div_two heven]
    ring
  rw [hrew, Real.cos_add_int_mul_pi, Real.cos_add_pi_div_two, abs_mul, abs_neg, abs_zpow, abs_neg,
    abs_one, one_zpow, one_mul]

/-- Cosine lower bound at $\alpha_{k,m}^{(i)} + \delta$ for $0 < \delta \le \pi / (3(k - 4m\pi))$
and $m < 0$:
$|2 \cos b_{k,m}(\alpha_{k,m}^{(i)} + \delta)| > \frac{3\delta}{\pi}(k - 2\sqrt{3}\,m\pi)$. -/
theorem three_mul_div_pi_lt_abs_two_mul_cos_poincarePhase_add {k m i : ℤ} {δ : ℝ} (heven : Even k)
    (hk : 4 ≤ k) (hm : m < 0) (hi₁ : 1 ≤ i) (hi₂ : i ≤ rankinQuotient k - m) (hδ0 : 0 < δ)
    (hδ : δ ≤ Real.pi / (3 * ((k : ℝ) - 4 * (m : ℝ) * Real.pi))) :
    (3 * δ / Real.pi) * ((k : ℝ) - 2 * Real.sqrt 3 * (m : ℝ) * Real.pi) <
      |2 * Real.cos (poincarePhase k m (poincareBaselineZero k m i + δ))| := by
  have hmem := poincareBaselineZero_add_mem_Ioo_signPoint heven hk hm hi₁ hi₂ hδ0 hδ
  have hIcc : poincareBaselineZero k m i + δ ∈ Set.Icc (Real.pi / 2) (2 * Real.pi / 3) :=
    Set.Ioo_subset_Icc_self (Ioo_poincareSignPoint_subset_Ioo heven hi₁ hi₂ hmem)
  have hα_Icc := poincareBaselineZero_mem_Icc (m := m) heven hi₁ hi₂
  set u := poincarePhase k m (poincareBaselineZero k m i + δ) -
    poincarePhase k m (poincareBaselineZero k m i)
  have hu_lo : ((k : ℝ) / 2 - Real.sqrt 3 * (m : ℝ) * Real.pi) * δ < u := by
    have := lt_poincarePhase_sub (k := k) (m := m) hm hα_Icc hIcc (by linarith)
    simpa [u] using this
  have hu_hi : u ≤ Real.pi / 6 := by
    have hkm_pos : 0 < (k : ℝ) - 4 * (m : ℝ) * Real.pi := by
      have hkR : (4 : ℝ) ≤ k := by exact_mod_cast hk
      have hmR : (m : ℝ) < 0 := Int.cast_lt_zero.mpr hm
      nlinarith [Real.pi_pos]
    have hle := poincarePhase_sub_le (k := k) (m := m) hm.le
      (x := poincareBaselineZero k m i) (y := poincareBaselineZero k m i + δ) (by linarith)
    have : u ≤ ((k : ℝ) - 4 * (m : ℝ) * Real.pi) / 2 * δ := by
      dsimp only [u]; linarith
    have hmul : ((k : ℝ) - 4 * (m : ℝ) * Real.pi) / 2 * δ ≤
        ((k : ℝ) - 4 * (m : ℝ) * Real.pi) / 2 *
          (Real.pi / (3 * ((k : ℝ) - 4 * (m : ℝ) * Real.pi))) :=
      mul_le_mul_of_nonneg_left hδ (by linarith)
    have hsimp : ((k : ℝ) - 4 * (m : ℝ) * Real.pi) / 2 *
        (Real.pi / (3 * ((k : ℝ) - 4 * (m : ℝ) * Real.pi))) = Real.pi / 6 := by
      field_simp; ring
    linarith
  have hu_pos : 0 < u := by
    have hkR : (4 : ℝ) ≤ k := by exact_mod_cast hk
    have hmR : (m : ℝ) < 0 := Int.cast_lt_zero.mpr hm
    have hsqrt_m : Real.sqrt 3 * (m : ℝ) * Real.pi ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonneg_of_nonpos (Real.sqrt_nonneg 3) hmR.le) Real.pi_pos.le
    have hcoef : 0 < (k : ℝ) / 2 - Real.sqrt 3 * (m : ℝ) * Real.pi := by linarith
    exact lt_trans (mul_pos hcoef hδ0) hu_lo
  have hsin_ge := sin_ge_three_div_pi_mul hu_pos.le hu_hi
  have hsin_nonneg : 0 ≤ Real.sin u := le_trans (by positivity) hsin_ge
  rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
    abs_cos_poincarePhase_eq_sin_abs_diff heven hi₁ hi₂, abs_of_nonneg hsin_nonneg]
  have hmul_lt : (3 / Real.pi) * (((k : ℝ) / 2 - Real.sqrt 3 * (m : ℝ) * Real.pi) * δ) <
      (3 / Real.pi) * u := mul_lt_mul_of_pos_left hu_lo (by positivity)
  have hlhs : (3 * δ / Real.pi) * ((k : ℝ) - 2 * Real.sqrt 3 * (m : ℝ) * Real.pi) =
      2 * ((3 / Real.pi) * (((k : ℝ) / 2 - Real.sqrt 3 * (m : ℝ) * Real.pi) * δ)) := by ring
  linarith

/-- Cosine lower bound at $\alpha_{k,m}^{(i)} - \delta$ for $0 < \delta \le \pi / (3(k - 4m\pi))$
and $m < 0$:
$|2 \cos b_{k,m}(\alpha_{k,m}^{(i)} - \delta)| > \frac{3\delta}{\pi}(k - 2\sqrt{3}\,m\pi)$. -/
theorem three_mul_div_pi_lt_abs_two_mul_cos_poincarePhase_sub {k m i : ℤ} {δ : ℝ} (heven : Even k)
    (hk : 4 ≤ k) (hm : m < 0) (hi₁ : 1 ≤ i) (hi₂ : i ≤ rankinQuotient k - m) (hδ0 : 0 < δ)
    (hδ : δ ≤ Real.pi / (3 * ((k : ℝ) - 4 * (m : ℝ) * Real.pi))) :
    (3 * δ / Real.pi) * ((k : ℝ) - 2 * Real.sqrt 3 * (m : ℝ) * Real.pi) <
      |2 * Real.cos (poincarePhase k m (poincareBaselineZero k m i - δ))| := by
  have hmem := poincareBaselineZero_sub_mem_Ioo_signPoint heven hk hm hi₁ hi₂ hδ0 hδ
  have hIcc : poincareBaselineZero k m i - δ ∈ Set.Icc (Real.pi / 2) (2 * Real.pi / 3) :=
    Set.Ioo_subset_Icc_self (Ioo_poincareSignPoint_subset_Ioo heven hi₁ hi₂ hmem)
  have hα_Icc := poincareBaselineZero_mem_Icc (m := m) heven hi₁ hi₂
  set u := poincarePhase k m (poincareBaselineZero k m i) -
    poincarePhase k m (poincareBaselineZero k m i - δ)
  have hu_lo : ((k : ℝ) / 2 - Real.sqrt 3 * (m : ℝ) * Real.pi) * δ < u := by
    have := lt_poincarePhase_sub (k := k) (m := m) hm hIcc hα_Icc (by linarith)
    simpa [u] using this
  have hu_hi : u ≤ Real.pi / 6 := by
    have hkm_pos : 0 < (k : ℝ) - 4 * (m : ℝ) * Real.pi := by
      have hkR : (4 : ℝ) ≤ k := by exact_mod_cast hk
      have hmR : (m : ℝ) < 0 := Int.cast_lt_zero.mpr hm
      nlinarith [Real.pi_pos]
    have hle := poincarePhase_sub_le (k := k) (m := m) hm.le
      (x := poincareBaselineZero k m i - δ) (y := poincareBaselineZero k m i) (by linarith)
    have : u ≤ ((k : ℝ) - 4 * (m : ℝ) * Real.pi) / 2 * δ := by
      dsimp only [u]; linarith
    have hmul : ((k : ℝ) - 4 * (m : ℝ) * Real.pi) / 2 * δ ≤
        ((k : ℝ) - 4 * (m : ℝ) * Real.pi) / 2 *
          (Real.pi / (3 * ((k : ℝ) - 4 * (m : ℝ) * Real.pi))) :=
      mul_le_mul_of_nonneg_left hδ (by linarith)
    have hsimp : ((k : ℝ) - 4 * (m : ℝ) * Real.pi) / 2 *
        (Real.pi / (3 * ((k : ℝ) - 4 * (m : ℝ) * Real.pi))) = Real.pi / 6 := by
      field_simp; ring
    linarith
  have hu_pos : 0 < u := by
    have hkR : (4 : ℝ) ≤ k := by exact_mod_cast hk
    have hmR : (m : ℝ) < 0 := Int.cast_lt_zero.mpr hm
    have hsqrt_m : Real.sqrt 3 * (m : ℝ) * Real.pi ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonneg_of_nonpos (Real.sqrt_nonneg 3) hmR.le) Real.pi_pos.le
    have hcoef : 0 < (k : ℝ) / 2 - Real.sqrt 3 * (m : ℝ) * Real.pi := by linarith
    exact lt_trans (mul_pos hcoef hδ0) hu_lo
  have hsin_ge := sin_ge_three_div_pi_mul hu_pos.le hu_hi
  have hsin_nonneg : 0 ≤ Real.sin u := le_trans (by positivity) hsin_ge
  rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
    abs_cos_poincarePhase_eq_sin_abs_diff heven hi₁ hi₂,
    show poincarePhase k m (poincareBaselineZero k m i - δ) -
      poincarePhase k m (poincareBaselineZero k m i) = -u by dsimp only [u]; ring,
    Real.sin_neg, abs_neg, abs_of_nonneg hsin_nonneg]
  have hmul_lt : (3 / Real.pi) * (((k : ℝ) / 2 - Real.sqrt 3 * (m : ℝ) * Real.pi) * δ) <
      (3 / Real.pi) * u := mul_lt_mul_of_pos_left hu_lo (by positivity)
  have hlhs : (3 * δ / Real.pi) * ((k : ℝ) - 2 * Real.sqrt 3 * (m : ℝ) * Real.pi) =
      2 * ((3 / Real.pi) * (((k : ℝ) / 2 - Real.sqrt 3 * (m : ℝ) * Real.pi) * δ)) := by ring
  linarith

private lemma cos_poincarePhase_mul_lt_zero_of_mem_Ioo_signPoint {k m i : ℤ} {θ₁ θ₂ : ℝ}
    (heven : Even k) (hk : 4 ≤ k) (hm : m ≤ 0) (hi₁ : 1 ≤ i) (hi₂ : i ≤ rankinQuotient k - m)
    (h1 : θ₁ ∈ Set.Ioo (poincareSignPoint k m (i - 1)) (poincareBaselineZero k m i))
    (h2 : θ₂ ∈ Set.Ioo (poincareBaselineZero k m i) (poincareSignPoint k m i)) :
    Real.cos (poincarePhase k m θ₁) * Real.cos (poincarePhase k m θ₂) < 0 := by
  have hIcc1 : θ₁ ∈ Set.Icc (Real.pi / 2) (2 * Real.pi / 3) :=
    Set.Ioo_subset_Icc_self (Ioo_poincareSignPoint_subset_Ioo heven hi₁ hi₂
      ⟨h1.1, lt_trans h1.2 (poincareBaselineZero_lt_poincareSignPoint heven (by omega) hm hi₁ hi₂)⟩)
  have hIcc2 : θ₂ ∈ Set.Icc (Real.pi / 2) (2 * Real.pi / 3) :=
    Set.Ioo_subset_Icc_self (Ioo_poincareSignPoint_subset_Ioo heven hi₁ hi₂
      ⟨lt_trans (poincareSignPoint_lt_poincareBaselineZero heven (by omega) hm hi₁ hi₂) h2.1, h2.2⟩)
  have hsm := strictMonoOn_poincarePhase (k := k) (m := m) (by omega) hm
  have hb1_lo := hsm (poincareSignPoint_mem_Icc heven (j := i - 1) (by omega) (by omega)) hIcc1 h1.1
  have hb1_hi := hsm hIcc1 (poincareBaselineZero_mem_Icc heven hi₁ hi₂) h1.2
  have hb2_lo := hsm (poincareBaselineZero_mem_Icc heven hi₁ hi₂) hIcc2 h2.1
  have hb2_hi := hsm hIcc2 (poincareSignPoint_mem_Icc heven (j := i) (by omega) hi₂) h2.2
  rw [poincarePhase_poincareSignPoint heven (by omega) (by omega)] at hb1_lo
  rw [poincarePhase_poincareBaselineZero heven hi₁ hi₂,
    poincareBaselineTarget_eq_add_pi_div_two heven] at hb1_hi hb2_lo
  rw [poincarePhase_poincareSignPoint heven (by omega) hi₂] at hb2_hi
  set M : ℤ := (k + weightModFour k) / 4 + i - 1
  have hM1 : (k + weightModFour k) / 4 + (i - 1) = M := by omega
  have hM2 : (k + weightModFour k) / 4 + i = M + 1 := by omega
  rw [hM1] at hb1_lo; rw [hM2] at hb2_hi; push_cast at hb2_hi
  set u₁ := poincarePhase k m θ₁ - (M : ℝ) * Real.pi
  set u₂ := poincarePhase k m θ₂ - (M : ℝ) * Real.pi
  have hc1 : Real.cos (poincarePhase k m θ₁) = (-1 : ℝ) ^ M * Real.cos u₁ := by
    rw [show poincarePhase k m θ₁ = u₁ + (M : ℝ) * Real.pi by dsimp only [u₁]; ring,
      Real.cos_add_int_mul_pi, mul_comm]
  have hc2 : Real.cos (poincarePhase k m θ₂) = (-1 : ℝ) ^ M * Real.cos u₂ := by
    rw [show poincarePhase k m θ₂ = u₂ + (M : ℝ) * Real.pi by dsimp only [u₂]; ring,
      Real.cos_add_int_mul_pi, mul_comm]
  have hcos1_pos : 0 < Real.cos u₁ := Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have hcos2_neg : Real.cos u₂ < 0 := by
    have hsin : 0 < Real.sin (u₂ - Real.pi / 2) :=
      Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
    rw [show u₂ = (u₂ - Real.pi / 2) + Real.pi / 2 by ring, Real.cos_add_pi_div_two]
    linarith
  have hs_sq : (-1 : ℝ) ^ M * (-1 : ℝ) ^ M = 1 := by
    rw [← zpow_add₀ (by norm_num : (-1 : ℝ) ≠ 0)]
    have hev : Even (M + M) := ⟨M, rfl⟩
    exact hev.neg_one_zpow
  calc Real.cos (poincarePhase k m θ₁) * Real.cos (poincarePhase k m θ₂)
      = ((-1 : ℝ) ^ M * (-1 : ℝ) ^ M) * (Real.cos u₁ * Real.cos u₂) := by rw [hc1, hc2]; ring
    _ = Real.cos u₁ * Real.cos u₂ := by rw [hs_sq, one_mul]
    _ < 0 := mul_neg_of_pos_of_neg hcos1_pos hcos2_neg

/-- **Symmetric sign-preservation displacement criterion** (strict): if $0 < \delta$ keeps
$\alpha_{k,m}^{(i)} \pm \delta$ inside $(\beta_{k,m}^{(i-1)}, \beta_{k,m}^{(i)})$ and
$|T_{k,m}(\alpha_{k,m}^{(i)} \pm \delta)| < |2\cos b_{k,m}(\alpha_{k,m}^{(i)} \pm \delta)|$, then
$|\alpha_{k,m}^{(i)} - \tilde\alpha_{k,m}^{(i)}| < \delta$. -/
theorem abs_poincareBaselineZero_sub_poincareZero_lt {k m i : ℤ} {δ : ℝ} (heven : Even k)
    (hk : 4 ≤ k) (hm : m ≤ 0) (hkm : m ≤ -1 ∨ 10 ≤ k) (hi₁ : 1 ≤ i)
    (hi₂ : i ≤ rankinQuotient k - m) (hδ0 : 0 < δ)
    (hsub_mem : poincareBaselineZero k m i - δ ∈
      Set.Ioo (poincareSignPoint k m (i - 1)) (poincareSignPoint k m i))
    (hadd_mem : poincareBaselineZero k m i + δ ∈
      Set.Ioo (poincareSignPoint k m (i - 1)) (poincareSignPoint k m i))
    (hT_sub : |poincareArcT k m (poincareBaselineZero k m i - δ)| <
      |2 * Real.cos (poincarePhase k m (poincareBaselineZero k m i - δ))|)
    (hT_add : |poincareArcT k m (poincareBaselineZero k m i + δ)| <
      |2 * Real.cos (poincarePhase k m (poincareBaselineZero k m i + δ))|) :
    |poincareBaselineZero k m i - poincareZero k m i| < δ := by
  set a := poincareBaselineZero k m i - δ
  set b := poincareBaselineZero k m i + δ
  have hIoo_a : a ∈ Set.Ioo 0 Real.pi :=
    Set.Ioo_subset_Ioo (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
      (Ioo_poincareSignPoint_subset_Ioo heven hi₁ hi₂ hsub_mem)
  have hIoo_b : b ∈ Set.Ioo 0 Real.pi :=
    Set.Ioo_subset_Ioo (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
      (Ioo_poincareSignPoint_subset_Ioo heven hi₁ hi₂ hadd_mem)
  have hHa := poincareArcH_eq_two_mul_cos_add_poincareArcT (by omega) heven m hIoo_a
  have hHb := poincareArcH_eq_two_mul_cos_add_poincareArcT (by omega) heven m hIoo_b
  have hcos_mul := cos_poincarePhase_mul_lt_zero_of_mem_Ioo_signPoint heven hk hm hi₁ hi₂
    ⟨hsub_mem.1, by linarith⟩ ⟨by linarith, hadd_mem.2⟩
  have hsame_sign : ∀ x y : ℝ, |y| < |x| → 0 < x * (x + y) := fun x y hxy ↦ by
    have hx_ne : x ≠ 0 := fun hx0 ↦ by rw [hx0, abs_zero] at hxy; linarith [abs_nonneg y]
    rcases lt_or_gt_of_ne hx_ne with hx | hx
    · rw [abs_of_neg hx] at hxy; have hy := (abs_lt.mp hxy).2; nlinarith
    · rw [abs_of_pos hx] at hxy; have hy := (abs_lt.mp hxy).1; nlinarith
  have hsa := hsame_sign _ _ hT_sub
  have hsb := hsame_sign _ _ hT_add
  rw [← hHa] at hsa; rw [← hHb] at hsb
  have hH_mul : poincareArcH k m a * poincareArcH k m b < 0 := by
    have hprod_pos : 0 < (2 * Real.cos (poincarePhase k m a) * poincareArcH k m a) *
        (2 * Real.cos (poincarePhase k m b) * poincareArcH k m b) := mul_pos hsa hsb
    have : (2 * Real.cos (poincarePhase k m a) * poincareArcH k m a) *
        (2 * Real.cos (poincarePhase k m b) * poincareArcH k m b) =
        4 * (Real.cos (poincarePhase k m a) * Real.cos (poincarePhase k m b)) *
        (poincareArcH k m a * poincareArcH k m b) := by ring
    nlinarith
  have hcont : ContinuousOn (poincareArcH k m) (Set.Icc a b) :=
    (continuousOn_poincareArcH_Icc (by omega) m).mono fun θ hθ ↦ by
      have ha_Icc :=
        Set.Ioo_subset_Icc_self (Ioo_poincareSignPoint_subset_Ioo heven hi₁ hi₂ hsub_mem)
      have hb_Icc :=
        Set.Ioo_subset_Icc_self (Ioo_poincareSignPoint_subset_Ioo heven hi₁ hi₂ hadd_mem)
      exact ⟨ha_Icc.1.trans hθ.1, hθ.2.trans hb_Icc.2⟩
  have hmem0 : (0 : ℝ) ∈ Set.Icc (poincareArcH k m a) (poincareArcH k m b) ∨
      (0 : ℝ) ∈ Set.Icc (poincareArcH k m b) (poincareArcH k m a) := by
    rcases lt_or_gt_of_ne (left_ne_zero_of_mul hH_mul.ne) with ha_neg | ha_pos
    · exact Or.inl ⟨ha_neg.le, by nlinarith⟩
    · exact Or.inr ⟨by nlinarith, ha_pos.le⟩
  obtain ⟨θ, hθ_Icc, hθ_zero⟩ : ∃ θ ∈ Set.Icc a b, poincareArcH k m θ = 0 := by
    rcases hmem0 with h | h
    · exact intermediate_value_Icc (by linarith) hcont h
    · exact intermediate_value_Icc' (by linarith) hcont h
  have hθ_Ioo : θ ∈ Set.Ioo a b :=
    ⟨lt_of_le_of_ne hθ_Icc.1 fun h ↦ left_ne_zero_of_mul hH_mul.ne (h ▸ hθ_zero),
      lt_of_le_of_ne hθ_Icc.2 fun h ↦ right_ne_zero_of_mul hH_mul.ne (h.symm ▸ hθ_zero)⟩
  have hθ_sign : θ ∈ Set.Ioo (poincareSignPoint k m (i - 1)) (poincareSignPoint k m i) :=
    ⟨lt_trans hsub_mem.1 hθ_Ioo.1, lt_trans hθ_Ioo.2 hadd_mem.2⟩
  have hθ_eq : θ = poincareZero k m i :=
    poincareZero_eq_of_mem_Ioo_signPoint heven hk hm hkm hi₁ hi₂ hθ_sign hθ_zero
  rw [← hθ_eq, abs_lt]
  exact ⟨by linarith [hθ_Ioo.2], by linarith [hθ_Ioo.1]⟩

/-- Convenience displacement criterion combining
`three_mul_div_pi_lt_abs_two_mul_cos_poincarePhase_*` and
`abs_poincareBaselineZero_sub_poincareZero_lt`: if $0 < \delta \le \pi / (3(k - 4m\pi))$ and
$|T_{k,m}(\alpha_{k,m}^{(i)} \pm \delta)| \le \frac{3\delta}{\pi}(k - 2\sqrt{3}\,m\pi)$, then
$|\alpha_{k,m}^{(i)} - \tilde\alpha_{k,m}^{(i)}| \le \delta$. -/
theorem abs_poincareBaselineZero_sub_poincareZero_le {k m i : ℤ} {δ : ℝ} (heven : Even k)
    (hk : 4 ≤ k) (hm : m < 0) (hi₁ : 1 ≤ i) (hi₂ : i ≤ rankinQuotient k - m) (hδ0 : 0 < δ)
    (hδ : δ ≤ Real.pi / (3 * ((k : ℝ) - 4 * (m : ℝ) * Real.pi)))
    (hT_sub : |poincareArcT k m (poincareBaselineZero k m i - δ)| ≤
      (3 * δ / Real.pi) * ((k : ℝ) - 2 * Real.sqrt 3 * (m : ℝ) * Real.pi))
    (hT_add : |poincareArcT k m (poincareBaselineZero k m i + δ)| ≤
      (3 * δ / Real.pi) * ((k : ℝ) - 2 * Real.sqrt 3 * (m : ℝ) * Real.pi)) :
    |poincareBaselineZero k m i - poincareZero k m i| ≤ δ :=
  (abs_poincareBaselineZero_sub_poincareZero_lt heven hk hm.le (Or.inl (by omega)) hi₁ hi₂ hδ0
    (poincareBaselineZero_sub_mem_Ioo_signPoint heven hk hm hi₁ hi₂ hδ0 hδ)
    (poincareBaselineZero_add_mem_Ioo_signPoint heven hk hm hi₁ hi₂ hδ0 hδ)
    (lt_of_le_of_lt hT_sub
      (three_mul_div_pi_lt_abs_two_mul_cos_poincarePhase_sub heven hk hm hi₁ hi₂ hδ0 hδ))
    (lt_of_le_of_lt hT_add
      (three_mul_div_pi_lt_abs_two_mul_cos_poincarePhase_add heven hk hm hi₁ hi₂ hδ0 hδ))).le

end PaperLib.ModularForm
