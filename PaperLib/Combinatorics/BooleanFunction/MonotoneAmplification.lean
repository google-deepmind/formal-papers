module

public import PaperLib.Combinatorics.BooleanFunction.ProductMeasure

import PaperLib.Combinatorics.BooleanFunction.MonotoneLogSobolev
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Power Amplification, Single-Crossing Monotonicity, and Dictator Rigidity

Threshold-amplification and dictator-rigidity theory for monotone set families
$\mathcal{F} \subseteq \mathcal{P}(X)$ on a finite ground type $X$ under the $p$-biased product
measure $\mu_p$, deduced by integrating the monotone $p$-biased log-Sobolev inequality:

1. **Power amplification and equality rigidity**: for an upward-closed family $\mathcal{F}$ and
   $0 < p < q < 1$, $\mu_p(\mathcal{F})^{\log q / \log p} \le \mu_q(\mathcal{F})$
   (`BooleanFunction.pBiasedMeasure_rpow_le_of_lt`), with equality if and only if
   $\mathcal{F} = \emptyset$ or $\mathcal{F} = \mathcal{U}_S$ is a principal filter
   (`BooleanFunction.pBiasedMeasure_rpow_eq_iff_of_lt`).
2. **Single-crossing monotonicity and dictator rigidity**: $p \le \mu_p(\mathcal{F})$ implies
   $q \le \mu_q(\mathcal{F})$ (`BooleanFunction.le_pBiasedMeasure_of_le_of_lt`), and the two-sided
   sandwich $p \le \mu_p(\mathcal{F})$ and $\mu_q(\mathcal{F}) \le q$ holds only when
   $\mathcal{F} = \mathcal{U}_{\{x\}}$ is a dictator
   (`BooleanFunction.exists_eq_principalUpper_singleton_of_pBiasedMeasure_sandwich`).
3. **Concrete amplification and sharpness witnesses**: majority on `Fin 3`
   (`BooleanFunction.majorityFin3`) exhibits strict amplification from $p = 1/2$ ($\mu_{1/2} = 1/2$)
   to $q = 2/3$ ($\mu_{2/3} = 20/27 > 2/3$), while $\{\emptyset\}$ on `Fin 2` witnesses necessity
   of upward closure (`BooleanFunction.exists_not_le_pBiasedMeasure_of_not_isUpperSet_fin_two`).

## Main declarations

- `BooleanFunction.pBiasedMeasure_rpow_le_of_lt`,
  `BooleanFunction.pBiasedMeasure_rpow_eq_iff_of_lt`,
  `BooleanFunction.le_pBiasedMeasure_of_le_of_lt`,
  `BooleanFunction.exists_eq_principalUpper_singleton_of_pBiasedMeasure_sandwich`
- `BooleanFunction.majorityFin3`, `BooleanFunction.majorityFin3_def`,
  `BooleanFunction.mem_majorityFin3_iff`, `BooleanFunction.isNontrivialUpperSet_majorityFin3`,
  `BooleanFunction.pBiasedMeasure_majorityFin3_half`,
  `BooleanFunction.pBiasedMeasure_majorityFin3_two_thirds`,
  `BooleanFunction.exists_strict_amplification_fin_three`,
  `BooleanFunction.exists_not_le_pBiasedMeasure_of_not_isUpperSet_fin_two`

## References

* Yongjiang Wu, Lihua Feng, *Random partition for Tokushige's $r$-wise intersecting conjecture*,
  arXiv:2606.31075 (2026) (source licensed under CC BY 4.0).
-/

public section

namespace BooleanFunction

/-! ### Power Amplification and Single-Crossing Dictator Rigidity -/

section PowerAmplificationAndDictator

private lemma pBiasedMeasure_mem_Ioo_of_isNontrivialUpperSet {X : Type*} [Fintype X]
    {ℱ : Set (Finset X)} (hℱ : IsNontrivialUpperSet ℱ) {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    pBiasedMeasure t ℱ ∈ Set.Ioo (0 : ℝ) 1 := by
  obtain ⟨A, hA⟩ := hℱ.nonempty
  have hPos : 0 < pBiasedMeasure t ℱ := by
    refine (pBiasedWeight_pos ht A).trans_le ?_
    rw [← pBiasedMeasure_singleton t A]
    exact pBiasedMeasure_mono ⟨ht.1.le, ht.2.le⟩ (Set.singleton_subset_iff.mpr hA)
  have hComplPos : 0 < pBiasedMeasure t ℱᶜ := by
    refine (pBiasedWeight_pos ht (∅ : Finset X)).trans_le ?_
    rw [← pBiasedMeasure_singleton t (∅ : Finset X)]
    exact pBiasedMeasure_mono ⟨ht.1.le, ht.2.le⟩ (Set.singleton_subset_iff.mpr hℱ.empty_notMem)
  rw [pBiasedMeasure_compl] at hComplPos
  exact ⟨hPos, by linarith⟩

private lemma hasDerivAt_log_pBiasedMeasure_div_log {X : Type*} [Fintype X]
    {ℱ : Set (Finset X)} (hℱ : IsNontrivialUpperSet ℱ) {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    HasDerivAt (fun s ↦ Real.log (pBiasedMeasure s ℱ) / Real.log s)
      (((-pBiasedMeasure t ℱ * Real.log (pBiasedMeasure t ℱ)) -
        ((-Real.log t) * t * pBiasedTotalInf t ℱ)) /
        (t * pBiasedMeasure t ℱ * Real.log t ^ 2)) t := by
  have hμ := pBiasedMeasure_mem_Ioo_of_isNontrivialUpperSet hℱ ht
  have hLogt : Real.log t < 0 := Real.log_neg ht.1 ht.2
  have hdNum : HasDerivAt (fun s ↦ Real.log (pBiasedMeasure s ℱ))
      (pBiasedTotalInf t ℱ / pBiasedMeasure t ℱ) t :=
    (hasDerivAt_pBiasedMeasure hℱ.isUpperSet t).log hμ.1.ne'
  have hdDen : HasDerivAt Real.log t⁻¹ t := Real.hasDerivAt_log ht.1.ne'
  refine (hdNum.div hdDen hLogt.ne).congr_deriv ?_
  have htNe : t ≠ 0 := ht.1.ne'
  have hμNe : pBiasedMeasure t ℱ ≠ 0 := hμ.1.ne'
  have hLogNe : Real.log t ≠ 0 := hLogt.ne
  field_simp
  ring

private lemma exists_log_pBiasedMeasure_div_log_slope {X : Type*} [Fintype X]
    {ℱ : Set (Finset X)} (hℱ : IsNontrivialUpperSet ℱ) {p q : ℝ}
    (hp : 0 < p) (hpq : p < q) (hq : q < 1) :
    ∃ c ∈ Set.Ioo p q,
      (((-pBiasedMeasure c ℱ * Real.log (pBiasedMeasure c ℱ)) -
        ((-Real.log c) * c * pBiasedTotalInf c ℱ)) /
        (c * pBiasedMeasure c ℱ * Real.log c ^ 2)) =
        (Real.log (pBiasedMeasure q ℱ) / Real.log q -
          Real.log (pBiasedMeasure p ℱ) / Real.log p) / (q - p) := by
  have hSubIoo : ∀ ⦃s : ℝ⦄, s ∈ Set.Icc p q → s ∈ Set.Ioo (0 : ℝ) 1 :=
    fun _ hs ↦ ⟨hp.trans_le hs.1, hs.2.trans_lt hq⟩
  have hCont : ContinuousOn (fun s ↦ Real.log (pBiasedMeasure s ℱ) / Real.log s)
      (Set.Icc p q) := by
    refine ContinuousOn.div ?_ ?_ (fun s hs ↦ (Real.log_neg (hSubIoo hs).1 (hSubIoo hs).2).ne)
    · exact Real.continuousOn_log.comp (continuous_pBiasedMeasure ℱ).continuousOn fun s hs ↦
        (pBiasedMeasure_mem_Ioo_of_isNontrivialUpperSet hℱ (hSubIoo hs)).1.ne'
    · exact Real.continuousOn_log.mono fun s hs ↦ (hSubIoo hs).1.ne'
  exact exists_hasDerivAt_eq_slope _ _ hpq hCont fun s hs ↦
    hasDerivAt_log_pBiasedMeasure_div_log hℱ ⟨hp.trans hs.1, hs.2.trans hq⟩

/-- **Power amplification for monotone families**: for every upward-closed family
$\mathcal{F} \subseteq \mathcal{P}(X)$ and $0 < p < q < 1$,
$\mu_p(\mathcal{F})^{\log q / \log p} \le \mu_q(\mathcal{F})$. -/
theorem pBiasedMeasure_rpow_le_of_lt {X : Type*} [Fintype X] {ℱ : Set (Finset X)}
    (hℱ : IsUpperSet ℱ) {p q : ℝ} (hp : 0 < p) (hpq : p < q) (hq : q < 1) :
    pBiasedMeasure p ℱ ^ (Real.log q / Real.log p) ≤ pBiasedMeasure q ℱ := by
  have hq0 : 0 < q := hp.trans hpq
  have hp1 : p < 1 := hpq.trans hq
  have hLogp : Real.log p < 0 := Real.log_neg hp hp1
  have hLogq : Real.log q < 0 := Real.log_neg hq0 hq
  have hExpPos : 0 < Real.log q / Real.log p := div_pos_of_neg_of_neg hLogq hLogp
  by_cases hEmp : ℱ = ∅
  · simp [hEmp, Real.zero_rpow hExpPos.ne']
  · by_cases hUniv : ℱ = Set.univ
    · simp [hUniv]
    · have hNt : IsNontrivialUpperSet ℱ :=
        (isNontrivialUpperSet_iff_nonempty_ne_univ ℱ).mpr
          ⟨hℱ, Set.ne_empty_iff_nonempty.mp hEmp, hUniv⟩
      obtain ⟨c, hc, hSlope⟩ := exists_log_pBiasedMeasure_div_log_slope hNt hp hpq hq
      have hcIoo : c ∈ Set.Ioo (0 : ℝ) 1 := ⟨hp.trans hc.1, hc.2.trans hq⟩
      have hμc := pBiasedMeasure_mem_Ioo_of_isNontrivialUpperSet hNt hcIoo
      have hNumLe : (-pBiasedMeasure c ℱ * Real.log (pBiasedMeasure c ℱ)) -
          ((-Real.log c) * c * pBiasedTotalInf c ℱ) ≤ 0 :=
        sub_nonpos.mpr (neg_mul_log_le_neg_log_mul_pBiasedTotalInf hℱ hcIoo)
      have hDenPos : 0 < c * pBiasedMeasure c ℱ * Real.log c ^ 2 :=
        mul_pos (mul_pos hcIoo.1 hμc.1) (sq_pos_of_ne_zero (Real.log_neg hcIoo.1 hcIoo.2).ne)
      have hDerivLe : (((-pBiasedMeasure c ℱ * Real.log (pBiasedMeasure c ℱ)) -
          ((-Real.log c) * c * pBiasedTotalInf c ℱ)) /
          (c * pBiasedMeasure c ℱ * Real.log c ^ 2)) ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg hNumLe hDenPos.le
      rw [hSlope, div_nonpos_iff] at hDerivLe
      have hAntitone : Real.log (pBiasedMeasure q ℱ) / Real.log q ≤
          Real.log (pBiasedMeasure p ℱ) / Real.log p := by
        rcases hDerivLe with ⟨_, hqp⟩ | ⟨hSub, _⟩
        · linarith
        · linarith
      have hμp := pBiasedMeasure_mem_Ioo_of_isNontrivialUpperSet hNt ⟨hp, hp1⟩
      have hμq := pBiasedMeasure_mem_Ioo_of_isNontrivialUpperSet hNt ⟨hq0, hq⟩
      have hLogLe : Real.log q / Real.log p * Real.log (pBiasedMeasure p ℱ) ≤
          Real.log (pBiasedMeasure q ℱ) := by
        have hMul := mul_le_mul_of_nonpos_left hAntitone hLogq.le
        rw [mul_div_cancel₀ _ hLogq.ne] at hMul
        exact (show Real.log q / Real.log p * Real.log (pBiasedMeasure p ℱ) =
          Real.log q * (Real.log (pBiasedMeasure p ℱ) / Real.log p) by ring).trans_le hMul
      rw [Real.rpow_def_of_pos hμp.1, mul_comm]
      exact (Real.exp_le_exp.mpr hLogLe).trans_eq (Real.exp_log hμq.1)

/-- **Equality rigidity for monotone power amplification**: for an upward-closed family
$\mathcal{F} \subseteq \mathcal{P}(X)$ and $0 < p < q < 1$,
$\mu_p(\mathcal{F})^{\log q / \log p} = \mu_q(\mathcal{F})$ if and only if $\mathcal{F} = \emptyset$
or $\mathcal{F} = \mathcal{U}_S$ is a principal filter. -/
theorem pBiasedMeasure_rpow_eq_iff_of_lt {X : Type*} [Fintype X] {ℱ : Set (Finset X)}
    (hℱ : IsUpperSet ℱ) {p q : ℝ} (hp : 0 < p) (hpq : p < q) (hq : q < 1) :
    pBiasedMeasure p ℱ ^ (Real.log q / Real.log p) = pBiasedMeasure q ℱ ↔
      ℱ = ∅ ∨ ∃ S : Finset X, ℱ = principalUpper S := by
  have hq0 : 0 < q := hp.trans hpq
  have hp1 : p < 1 := hpq.trans hq
  have hLogp : Real.log p < 0 := Real.log_neg hp hp1
  have hLogq : Real.log q < 0 := Real.log_neg hq0 hq
  have hExpPos : 0 < Real.log q / Real.log p := div_pos_of_neg_of_neg hLogq hLogp
  refine ⟨fun hEq ↦ ?_, ?_⟩
  · by_cases hEmp : ℱ = ∅
    · exact Or.inl hEmp
    · by_cases hUniv : ℱ = Set.univ
      · refine Or.inr ⟨∅, ?_⟩
        rw [hUniv]; ext A; simp
      · have hNt : IsNontrivialUpperSet ℱ :=
          (isNontrivialUpperSet_iff_nonempty_ne_univ ℱ).mpr
            ⟨hℱ, Set.ne_empty_iff_nonempty.mp hEmp, hUniv⟩
        have hμp := pBiasedMeasure_mem_Ioo_of_isNontrivialUpperSet hNt ⟨hp, hp1⟩
        have hμq := pBiasedMeasure_mem_Ioo_of_isNontrivialUpperSet hNt ⟨hq0, hq⟩
        have hLogEq : Real.log (pBiasedMeasure q ℱ) / Real.log q =
            Real.log (pBiasedMeasure p ℱ) / Real.log p := by
          have hL := congrArg Real.log hEq
          rw [Real.log_rpow hμp.1] at hL
          rw [← hL]
          field_simp [hLogp.ne, hLogq.ne]
        obtain ⟨c, hc, hSlope⟩ := exists_log_pBiasedMeasure_div_log_slope hNt hp hpq hq
        rw [hLogEq, sub_self, zero_div] at hSlope
        have hcIoo : c ∈ Set.Ioo (0 : ℝ) 1 := ⟨hp.trans hc.1, hc.2.trans hq⟩
        have hμc := pBiasedMeasure_mem_Ioo_of_isNontrivialUpperSet hNt hcIoo
        have hDenNe : (c * pBiasedMeasure c ℱ * Real.log c ^ 2) ≠ 0 :=
          (mul_pos (mul_pos hcIoo.1 hμc.1)
            (sq_pos_of_ne_zero (Real.log_neg hcIoo.1 hcIoo.2).ne)).ne'
        have hNumZero : (-pBiasedMeasure c ℱ * Real.log (pBiasedMeasure c ℱ)) -
            ((-Real.log c) * c * pBiasedTotalInf c ℱ) = 0 :=
          (div_eq_zero_iff.mp hSlope).resolve_right hDenNe
        exact (neg_mul_log_eq_neg_log_mul_pBiasedTotalInf_iff hℱ hcIoo).mp (sub_eq_zero.mp hNumZero)
  · rintro (rfl | ⟨S, rfl⟩)
    · simp [Real.zero_rpow hExpPos.ne']
    · rw [pBiasedMeasure_principalUpper, pBiasedMeasure_principalUpper,
        Real.rpow_def_of_pos (pow_pos hp S.card), Real.log_pow,
        show (S.card : ℝ) * Real.log p * (Real.log q / Real.log p) = (S.card : ℝ) * Real.log q by
          rw [mul_assoc, mul_div_cancel₀ _ hLogp.ne],
        ← Real.log_pow, Real.exp_log (pow_pos hq0 S.card)]

private lemma rpow_log_div_log {p q : ℝ} (hp : 0 < p) (hp1 : p < 1) (hq0 : 0 < q) :
    p ^ (Real.log q / Real.log p) = q := by
  have hLogp : Real.log p ≠ 0 := (Real.log_neg hp hp1).ne
  rw [Real.rpow_def_of_pos hp, mul_div_cancel₀ _ hLogp, Real.exp_log hq0]

/-- **Single-crossing lower amplification**: for every upward-closed family
$\mathcal{F} \subseteq \mathcal{P}(X)$ and $0 < p < q < 1$, if $p \le \mu_p(\mathcal{F})$ then
$q \le \mu_q(\mathcal{F})$. -/
theorem le_pBiasedMeasure_of_le_of_lt {X : Type*} [Fintype X] {ℱ : Set (Finset X)}
    (hℱ : IsUpperSet ℱ) {p q : ℝ} (hp : 0 < p) (hpq : p < q) (hq : q < 1)
    (hμp : p ≤ pBiasedMeasure p ℱ) : q ≤ pBiasedMeasure q ℱ := by
  have hq0 : 0 < q := hp.trans hpq
  have hp1 : p < 1 := hpq.trans hq
  have hExpPos : 0 < Real.log q / Real.log p :=
    div_pos_of_neg_of_neg (Real.log_neg hq0 hq) (Real.log_neg hp hp1)
  calc
    q = p ^ (Real.log q / Real.log p) := (rpow_log_div_log hp hp1 hq0).symm
    _ ≤ pBiasedMeasure p ℱ ^ (Real.log q / Real.log p) :=
      Real.rpow_le_rpow hp.le hμp hExpPos.le
    _ ≤ pBiasedMeasure q ℱ := pBiasedMeasure_rpow_le_of_lt hℱ hp hpq hq

/-- **Single-crossing dictator rigidity**: for every upward-closed family
$\mathcal{F} \subseteq \mathcal{P}(X)$ and $0 < p < q < 1$, if $p \le \mu_p(\mathcal{F})$ and
$\mu_q(\mathcal{F}) \le q$, then $\mathcal{F} = \mathcal{U}_{\{x\}}$ for some $x \in X$. -/
theorem exists_eq_principalUpper_singleton_of_pBiasedMeasure_sandwich {X : Type*} [Fintype X]
    {ℱ : Set (Finset X)} (hℱ : IsUpperSet ℱ) {p q : ℝ} (hp : 0 < p) (hpq : p < q)
    (hq : q < 1) (hμp : p ≤ pBiasedMeasure p ℱ) (hμq : pBiasedMeasure q ℱ ≤ q) :
    ∃ x : X, ℱ = principalUpper {x} := by
  have hq0 : 0 < q := hp.trans hpq
  have hp1 : p < 1 := hpq.trans hq
  have hExpPos : 0 < Real.log q / Real.log p :=
    div_pos_of_neg_of_neg (Real.log_neg hq0 hq) (Real.log_neg hp hp1)
  have hpPow : p ^ (Real.log q / Real.log p) = q := rpow_log_div_log hp hp1 hq0
  have hPowLe₁ : q ≤ pBiasedMeasure p ℱ ^ (Real.log q / Real.log p) :=
    hpPow.symm.trans_le (Real.rpow_le_rpow hp.le hμp hExpPos.le)
  have hPowLe₂ := pBiasedMeasure_rpow_le_of_lt hℱ hp hpq hq
  have hRpowEq : pBiasedMeasure p ℱ ^ (Real.log q / Real.log p) = pBiasedMeasure q ℱ := by
    linarith
  have hμpEq : pBiasedMeasure p ℱ = p := by
    rcases hμp.eq_or_lt with hEq | hLt
    · exact hEq.symm
    · have hStrict : q < pBiasedMeasure p ℱ ^ (Real.log q / Real.log p) :=
        hpPow.symm.trans_lt (Real.rpow_lt_rpow hp.le hLt hExpPos)
      linarith
  rcases (pBiasedMeasure_rpow_eq_iff_of_lt hℱ hp hpq hq).mp hRpowEq with rfl | ⟨S, rfl⟩
  · simp only [pBiasedMeasure_empty] at hμpEq
    linarith
  · rw [pBiasedMeasure_principalUpper] at hμpEq
    have hCardOne : S.card = 1 := by
      by_contra hNe
      rcases Nat.eq_zero_or_pos S.card with hZero | hPos
      · rw [hZero, pow_zero] at hμpEq
        linarith
      · have hGe2 : 2 ≤ S.card := by omega
        have hLtPow : p ^ S.card < p ^ 1 := pow_lt_pow_right_of_lt_one₀ hp hp1 (by omega)
        rw [pow_one] at hLtPow
        linarith
    obtain ⟨x, rfl⟩ := Finset.card_eq_one.mp hCardOne
    exact ⟨x, rfl⟩

end PowerAmplificationAndDictator

/-! ### Concrete Amplification and Hypothesis-Sharpness Witnesses -/

section ConcreteWitnesses

/-- The balanced majority family $\{A \subseteq \mathrm{Fin}\,3 \mid 2 \le |A|\}$ on three
coordinates. -/
def majorityFin3 : Set (Finset (Fin 3)) := {A | 2 ≤ A.card}

/-- Definitional unfolding of `BooleanFunction.majorityFin3`. -/
lemma majorityFin3_def : majorityFin3 = {A : Finset (Fin 3) | 2 ≤ A.card} := by rfl

/-- Membership characterization for `BooleanFunction.majorityFin3`. -/
@[simp, grind =] lemma mem_majorityFin3_iff {A : Finset (Fin 3)} :
    A ∈ majorityFin3 ↔ 2 ≤ A.card := by exact Iff.rfl

/-- `BooleanFunction.majorityFin3` is a nontrivial upper set on `Fin 3`. -/
theorem isNontrivialUpperSet_majorityFin3 : IsNontrivialUpperSet majorityFin3 :=
  ⟨fun _ _ hSub hA ↦ le_trans hA (Finset.card_le_card hSub), by simp, by simp⟩

/-- At $p = 1/2$, the majority family on `Fin 3` has exact measure $1/2$. -/
theorem pBiasedMeasure_majorityFin3_half : pBiasedMeasure (1 / 2) majorityFin3 = 1 / 2 := by
  classical
  rw [pBiasedMeasure_half]
  have hCard : (Finset.univ.filter (fun A : Finset (Fin 3) ↦ A ∈ majorityFin3)).card = 4 := by
    rw [Finset.filter_congr (q := fun A : Finset (Fin 3) ↦ 2 ≤ A.card)
      (fun A _ ↦ mem_majorityFin3_iff)]
    decide
  rw [hCard, Fintype.card_fin]
  norm_num

/-- At $q = 2/3$, the majority family on `Fin 3` has exact measure $20/27$. -/
theorem pBiasedMeasure_majorityFin3_two_thirds :
    pBiasedMeasure (2 / 3) majorityFin3 = 20 / 27 := by
  classical
  rw [pBiasedMeasure_def, ← Finset.sum_filter]
  have hFilt : Finset.univ.filter (fun A : Finset (Fin 3) ↦ A ∈ majorityFin3) =
      ({{0, 1}, {0, 2}, {1, 2}, {0, 1, 2}} : Finset (Finset (Fin 3))) := by
    rw [Finset.filter_congr (q := fun A : Finset (Fin 3) ↦ 2 ≤ A.card)
      (fun A _ ↦ mem_majorityFin3_iff)]
    decide
  rw [hFilt]
  simp only [pBiasedWeight_def, Fintype.card_fin]
  repeat rw [Finset.sum_insert (by decide)]
  rw [Finset.sum_singleton]
  have hc1 : ({(0 : Fin 3), 1} : Finset (Fin 3)).card = 2 := by decide
  have hc2 : ({(0 : Fin 3), 2} : Finset (Fin 3)).card = 2 := by decide
  have hc3 : ({(1 : Fin 3), 2} : Finset (Fin 3)).card = 2 := by decide
  have hc4 : ({(0 : Fin 3), 1, 2} : Finset (Fin 3)).card = 3 := by decide
  rw [hc1, hc2, hc3, hc4]
  norm_num

/-- **Strict amplification and dictator-sandwich sharpness on `Fin 3`**: there exists a nontrivial
upper set on `Fin 3` with $\mu_{1/2}(\mathcal{F}) = 1/2$ and $\mu_{2/3}(\mathcal{F}) = 20/27 > 2/3$
that is not a dictator, showing that the upper sandwich hypothesis $\mu_q(\mathcal{F}) \le q$ in
`BooleanFunction.exists_eq_principalUpper_singleton_of_pBiasedMeasure_sandwich` is necessary. -/
theorem exists_strict_amplification_fin_three :
    ∃ ℱ : Set (Finset (Fin 3)),
      IsNontrivialUpperSet ℱ ∧ pBiasedMeasure (1 / 2) ℱ = 1 / 2 ∧
        pBiasedMeasure (2 / 3) ℱ = 20 / 27 ∧ (2 / 3 : ℝ) < pBiasedMeasure (2 / 3) ℱ ∧
        ∀ x : Fin 3, ℱ ≠ principalUpper {x} := by
  refine ⟨majorityFin3, isNontrivialUpperSet_majorityFin3, pBiasedMeasure_majorityFin3_half,
    pBiasedMeasure_majorityFin3_two_thirds, ?_, fun x hEq ↦ ?_⟩
  · rw [pBiasedMeasure_majorityFin3_two_thirds]
    norm_num
  · have hMem : ({x} : Finset (Fin 3)) ∈ majorityFin3 := by rw [hEq]; simp
    simp at hMem

/-- **Monotonicity sharpness for single-crossing amplification on `Fin 2`**: the non-monotone
singleton family $\{\emptyset\}$ on `Fin 2` satisfies $1/4 \le \mu_{1/4}(\{\emptyset\})$ yet
$\mu_{3/4}(\{\emptyset\}) < 3/4$, showing `IsUpperSet` is necessary in
`BooleanFunction.le_pBiasedMeasure_of_le_of_lt`. -/
theorem exists_not_le_pBiasedMeasure_of_not_isUpperSet_fin_two :
    ∃ (ℱ : Set (Finset (Fin 2))) (p q : ℝ),
      0 < p ∧ p < q ∧ q < 1 ∧ p ≤ pBiasedMeasure p ℱ ∧ pBiasedMeasure q ℱ < q := by
  refine ⟨{∅}, 1 / 4, 3 / 4, by norm_num, by norm_num, by norm_num, ?_, ?_⟩
  · rw [pBiasedMeasure_singleton, pBiasedWeight_def, Finset.card_empty, Fintype.card_fin]
    norm_num
  · rw [pBiasedMeasure_singleton, pBiasedWeight_def, Finset.card_empty, Fintype.card_fin]
    norm_num

end ConcreteWitnesses

end BooleanFunction
