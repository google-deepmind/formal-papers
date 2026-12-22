module

public import PaperLib.Analysis.Vilenkin.FejerBoundsExt
public import PaperLib.Analysis.Vilenkin.MartingaleHardy.FejerShells
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.Data.Int.Log
import Mathlib.MeasureTheory.Measure.Continuity

/-!
# Dyadic Stopping-Time Martingale Decomposition for Fejér Maximal Weak-$L_{1/2}$ Bounds

Dyadic level-set stopping-time martingale decomposition and Weisz's
$(H_{1/2}, \mathrm{weak}\text{-}L_{1/2})$ inequality for martingales vanishing at $0$ on bounded
Vilenkin groups (`Vilenkin.fejerMaximal_weakLp_half_of_zero`).

## Main declarations

- `Vilenkin.fejerMaximal_weakLp_half_of_zero`: Weisz's $(H_{1/2}, \mathrm{weak}\text{-}L_{1/2})$
  inequality for martingales $g$ with $g^{(0)} = 0$.

## References

* G. Tutberidze, *Maximal operators of $T$ means with respect to the Vilenkin system*,
  arXiv:2509.19321 (2025) (source licensed under CC BY 4.0).
-/

public section

open ENNReal Filter Finset MeasureTheory Set Topology
open scoped BigOperators ENNReal MeasureTheory NNReal ProbabilityTheory

namespace Vilenkin

open PaperLib.Vilenkin

private lemma rpow_mul_inv_eq' {x : ℝ≥0∞} (hx0 : x ≠ 0) (hxt : x ≠ ⊤) {a b : ℝ} (hb : 0 ≤ b) :
    x ^ (a + b) * (x ^ b)⁻¹ = x ^ a := by
  have hb0 : x ^ b ≠ 0 := (rpow_pos (pos_iff_ne_zero.2 hx0) hxt).ne'
  have hbt : x ^ b ≠ ⊤ := rpow_ne_top_of_nonneg hb hxt
  rw [rpow_add _ _ hx0 hxt, mul_assoc, ENNReal.mul_inv_cancel hb0 hbt, mul_one]

private lemma rpow_cancel_left' {x : ℝ≥0∞} (hx0 : x ≠ 0) (hxt : x ≠ ⊤) {a b : ℝ} (ha : 0 ≤ a) :
    (x ^ (a + b))⁻¹ * x ^ a = (x ^ b)⁻¹ := by
  have ha0 : x ^ a ≠ 0 := (rpow_pos (pos_iff_ne_zero.2 hx0) hxt).ne'
  have hat : x ^ a ≠ ⊤ := rpow_ne_top_of_nonneg ha hxt
  rw [rpow_add _ _ hx0 hxt, ENNReal.mul_inv (Or.inl ha0) (Or.inl hat), mul_comm (x ^ a)⁻¹,
    mul_assoc, ENNReal.inv_mul_cancel ha0 hat, mul_one]

private lemma meas_fejerKernel_sub' (m : ℕ → ℕ) (n : ℕ) (x : Group m) :
    Measurable (fun y : Group m ↦ fejerKernel m n (x - y)) := by
  have heq : (fun y : Group m ↦ fejerKernel m n (x - y)) = fejerKernel m n ∘ (fun y ↦ x + (-y)) :=
    funext fun y ↦ by rw [Function.comp_apply, sub_eq_add_neg]
  rw [heq]
  exact (measurable_fejerKernel m n).comp ((measurable_const_add x).comp measurable_neg)

private lemma sum_rpow_le_sum {ι : Type*} (s : Finset ι) {p : ℝ} (hp : 0 < p) (hp1 : p ≤ 1)
    (u : ι → ℝ≥0∞) : (∑ i ∈ s, u i) ^ p ≤ ∑ i ∈ s, u i ^ p := by
  induction s using cons_induction_on with
  | empty => simp [zero_rpow_of_pos hp]
  | cons a s _ ih =>
    rw [sum_cons, sum_cons]
    exact (rpow_add_le_add_rpow _ _ hp.le hp1).trans (add_le_add le_rfl ih)

private lemma fejerMean_sum {ι : Type*} {m : ℕ → ℕ} (hm : ∀ k, 2 ≤ m k) (s : Finset ι) (n : ℕ)
    (F : ι → Group m → ℂ) (hF : ∀ i ∈ s, Integrable (F i) (haarMeasure m hm)) (x : Group m) :
    fejerMean m hm n (fun y ↦ ∑ i ∈ s, F i y) x = ∑ i ∈ s, fejerMean m hm n (F i) x := by
  have hint_t : ∀ i ∈ s, Integrable (fun y ↦ F i y * fejerKernel m n (x - y)) (haarMeasure m hm) :=
    fun i hi ↦ (hF i hi).mul_bdd (meas_fejerKernel_sub' m n x).aestronglyMeasurable
      (ae_of_all _ fun y ↦ norm_fejerKernel_le m n (x - y))
  rw [fejerMean_eq_integral_fejerKernel hm n (integrable_finsetSum s hF) x]
  simp_rw [sum_mul]
  rw [integral_finsetSum s hint_t]
  exact sum_congr rfl fun i hi ↦ (fejerMean_eq_integral_fejerKernel hm n (hF i hi) x).symm

private lemma exists_exc_set {m : ℕ → ℕ} (hm : ∀ k, 2 ≤ m k) (hbdd : IsBounded m) :
    ∃ Ce : ℝ≥0∞, Ce < ⊤ ∧ ∀ (R : ℕ) (y : Group m) {b : Group m → ℂ} {A : ℝ}, 0 < A →
      Integrable b (haarMeasure m hm) → (∀ w ∉ cylinder m R y, b w = 0) →
      (∫ w, b w ∂haarMeasure m hm = 0) → (∀ w, ‖b w‖ ≤ A) → ∀ {t : ℝ≥0}, 0 < t →
      ∃ E : Set (Group m), MeasurableSet E ∧
        (haarMeasure m hm E ≤
          Ce * ((t : ℝ≥0∞)⁻¹) ^ (1 / 2 : ℝ) *
            ((ENNReal.ofReal A) ^ (1 / 2 : ℝ) * (radix m R : ℝ≥0∞)⁻¹)) ∧
        ∫⁻ x in Eᶜ, (fejerMaximal m hm (fun r ↦ partialSum m hm (radix m r) b) x) ^ (3 / 4 : ℝ)
          ∂haarMeasure m hm ≤
          Ce * (t : ℝ≥0∞) ^ (1 / 4 : ℝ) *
            ((ENNReal.ofReal A) ^ (1 / 2 : ℝ) * (radix m R : ℝ≥0∞)⁻¹) := by
  classical
  let μ := haarMeasure m hm; have hmp : ∀ j, 0 < m j := fun j ↦ lt_of_lt_of_le (by norm_num) (hm j)
  obtain ⟨B, hB⟩ := (isBounded_iff m).1 hbdd
  have hB1 : 1 ≤ (B : ℝ≥0∞) := by
    exact_mod_cast le_trans (by norm_num : 1 ≤ 2) (le_trans (hm 0) (hB 0))
  let Ci : ℝ := fejerL1Const B
  have hCi_pos : 0 < Ci := fejerL1Const_pos (lt_of_lt_of_le (by norm_num) ((hm 0).trans (hB 0)))
  obtain ⟨Ct, hCt_lt, hCt⟩ := setLIntegral_fejerMaximal_rpow_compl_cylinder_le hm hbdd
  let Ca : ℝ≥0∞ := (ENNReal.ofReal Ci) ^ (3 / 4 : ℝ) + Ct
  have hCa_lt : Ca < ⊤ := add_lt_top.2 ⟨rpow_lt_top_of_nonneg (by norm_num) ofReal_ne_top, hCt_lt⟩
  let Ce : ℝ≥0∞ := (B : ℝ≥0∞) + 2 * Ca
  have hCe_lt : Ce < ⊤ := add_lt_top.2 ⟨natCast_lt_top B, mul_lt_top ofNat_ne_top.lt_top hCa_lt⟩
  refine ⟨Ce, hCe_lt, fun R y {b A} hA hb hsupp hmean hbdd_b {t} ht ↦ ?_⟩
  let F : Group m → ℝ≥0∞ := fejerMaximal m hm (fun r ↦ partialSum m hm (radix m r) b)
  let LA : ℝ≥0∞ := ENNReal.ofReal A; let MR : ℝ≥0∞ := (radix m R : ℝ≥0∞)
  let wt : ℝ≥0∞ := LA ^ (1 / 2 : ℝ) * MR⁻¹
  have hLA0 : LA ≠ 0 := (ofReal_pos.2 hA).ne'; have hLAt : LA ≠ ⊤ := ofReal_ne_top
  have hMR0 : MR ≠ 0 := Nat.cast_ne_zero.2 (radix_ne_zero hmp R)
  have hMRt : MR ≠ ⊤ := natCast_ne_top _
  have hMRi0 : MR⁻¹ ≠ 0 := ENNReal.inv_ne_zero.2 hMRt; have hMRit : MR⁻¹ ≠ ⊤ := inv_ne_top.2 hMR0
  have hwt0 : wt ≠ 0 := mul_ne_zero (rpow_pos (pos_iff_ne_zero.2 hLA0) hLAt).ne' hMRi0
  have hwtt : wt ≠ ⊤ := mul_ne_top (rpow_ne_top_of_nonneg (by norm_num) hLAt) hMRit
  have hwt_p : wt ^ (3 / 2 : ℝ) = LA ^ (3 / 4 : ℝ) * (MR⁻¹) ^ (3 / 2 : ℝ) := by
    dsimp only [wt]
    rw [mul_rpow_of_nonneg _ _ (by norm_num), ← rpow_mul,
      show (1 / 2 : ℝ) * (3 / 2 : ℝ) = 3 / 4 by norm_num]
  have h_in : ∫⁻ x in cylinder m R y, F x ^ (3 / 4 : ℝ) ∂μ ≤
      Ca * wt ^ (3 / 2 : ℝ) * MR ^ (1 / 2 : ℝ) := by
    have hpt : ∀ x ∈ cylinder m R y,
        F x ^ (3 / 4 : ℝ) ≤ (ENNReal.ofReal Ci) ^ (3 / 4 : ℝ) * LA ^ (3 / 4 : ℝ) := fun x _ ↦ by
      rw [← mul_rpow_of_nonneg _ _ (by norm_num)]
      refine rpow_le_rpow (iSup_le fun n ↦ ?_) (by norm_num)
      rw [martingaleFejerMean_partialSum_radix hm n hb x, ← ofReal_norm, ← ofReal_mul hCi_pos.le]
      exact ofReal_le_ofReal (norm_fejerMean_le_of_bound hm hB n hb hbdd_b x)
    have hMRc : MR⁻¹ = (MR⁻¹) ^ (3 / 2 : ℝ) * MR ^ (1 / 2 : ℝ) := by
      have h1 := rpow_mul_inv_eq' hMRi0 hMRit (a := 1) (by norm_num : (0 : ℝ) ≤ 1 / 2)
      rw [show (1 : ℝ) + (1 / 2 : ℝ) = 3 / 2 by norm_num, rpow_one, ← inv_rpow, inv_inv] at h1
      exact h1.symm
    exact (((setLIntegral_mono' (measurableSet_cylinder m R y) hpt).trans_eq
      (by rw [setLIntegral_const, haarMeasure_cylinder hm R y])).trans_eq (by
        conv_lhs => rw [hMRc]
        rw [hwt_p]; ring)).trans (mul_le_mul' (mul_le_mul' le_self_add le_rfl) le_rfl)
  have h_out : ∀ K ≤ R, ∫⁻ x in (cylinder m K y)ᶜ, F x ^ (3 / 4 : ℝ) ∂μ ≤
      Ca * wt ^ (3 / 2 : ℝ) * (radix m K : ℝ≥0∞) ^ (1 / 2 : ℝ) := fun K hKR ↦ by
    have hint_le : ∫ w, ‖b w‖ ∂μ ≤ A * (radix m R : ℝ)⁻¹ := by
      have hind : (cylinder m R y).indicator (fun w ↦ ‖b w‖) = fun w ↦ ‖b w‖ :=
        Set.indicator_eq_self.2 fun w hw ↦ by_contra fun hnot ↦ hw (by simp [hsupp w hnot])
      rw [← hind, integral_indicator (measurableSet_cylinder m R y)]
      exact (setIntegral_mono_on hb.integrableOn.norm integrableOn_const
        (measurableSet_cylinder m R y) fun w _ ↦ hbdd_b w).trans_eq
        (by rw [setIntegral_const, smul_eq_mul, haarMeasure_real_cylinder hm R y, mul_comm])
    have hL_le : (MR⁻¹) ^ (3 / 4 : ℝ) * ENNReal.ofReal (∫ w, ‖b w‖ ∂μ) ^ (3 / 4 : ℝ) ≤
        wt ^ (3 / 2 : ℝ) := by
      have h1 : ENNReal.ofReal (∫ w, ‖b w‖ ∂μ) ≤ LA * MR⁻¹ :=
        (ofReal_le_ofReal hint_le).trans_eq (by
          rw [ofReal_mul hA.le, ofReal_inv_of_pos (Nat.cast_pos.2 (radix_pos hmp R)),
            ofReal_natCast])
      exact (mul_le_mul' le_rfl (rpow_le_rpow h1 (by norm_num))).trans_eq (by
        rw [mul_rpow_of_nonneg _ _ (by norm_num), hwt_p, mul_left_comm,
          ← rpow_add _ _ hMRi0 hMRit, show (3 / 4 : ℝ) + (3 / 4 : ℝ) = 3 / 2 by norm_num])
    refine (hCt hKR y hb hsupp hmean).trans ?_
    rw [mul_assoc]
    exact ((mul_le_mul' le_rfl hL_le).trans_eq (by ring)).trans
      (mul_le_mul' (mul_le_mul' le_add_self le_rfl) le_rfl)
  have ht0 : (t : ℝ≥0∞) ≠ 0 := coe_ne_zero.2 ht.ne'; have htt : (t : ℝ≥0∞) ≠ ⊤ := coe_ne_top
  let Q : ℝ≥0∞ := (t : ℝ≥0∞) ^ (1 / 2 : ℝ) * wt⁻¹
  have hQi : Q⁻¹ = ((t : ℝ≥0∞)⁻¹) ^ (1 / 2 : ℝ) * wt := by
    dsimp only [Q]
    rw [ENNReal.mul_inv (Or.inl (rpow_pos (pos_iff_ne_zero.2 ht0) htt).ne')
      (Or.inl (rpow_ne_top_of_nonneg (by norm_num) htt)), inv_inv, inv_rpow]
  have hQp : wt ^ (3 / 2 : ℝ) * Q ^ (1 / 2 : ℝ) = (t : ℝ≥0∞) ^ (1 / 4 : ℝ) * wt := by
    have hQh : Q ^ (1 / 2 : ℝ) = (t : ℝ≥0∞) ^ (1 / 4 : ℝ) * (wt ^ (1 / 2 : ℝ))⁻¹ := by
      dsimp only [Q]
      rw [mul_rpow_of_nonneg _ _ (by norm_num), inv_rpow, ← rpow_mul,
        show (1 / 2 : ℝ) * (1 / 2 : ℝ) = 1 / 4 by norm_num]
    have hcan := rpow_mul_inv_eq' hwt0 hwtt (a := 1) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    rw [show (1 : ℝ) + (1 / 2 : ℝ) = 3 / 2 by norm_num, rpow_one] at hcan
    rw [hQh, show wt ^ (3 / 2 : ℝ) * ((t : ℝ≥0∞) ^ (1 / 4 : ℝ) * (wt ^ (1 / 2 : ℝ))⁻¹) =
      (t : ℝ≥0∞) ^ (1 / 4 : ℝ) * (wt ^ (3 / 2 : ℝ) * (wt ^ (1 / 2 : ℝ))⁻¹) by ring, hcan]
  by_cases hQ1 : (1 : ℝ≥0∞) ≤ Q
  · by_cases hQR : Q < MR
    · have hex : ∃ K : ℕ, Q < (radix m (K + 1) : ℝ≥0∞) :=
        ⟨R, hQR.trans (Nat.cast_lt.2 (radix_strictMono hm (Nat.lt_succ_self R)))⟩
      let K := Nat.find hex; have hK_lt := Nat.find_spec hex
      have hK_le : (radix m K : ℝ≥0∞) ≤ Q := by
        cases hK : K with
        | zero => simpa [radix_zero] using hQ1
        | succ M => exact not_lt.1 (Nat.find_min hex (by omega))
      have hKR : K ≤ R := Nat.find_min' hex
        (hQR.trans (Nat.cast_lt.2 (radix_strictMono hm (Nat.lt_succ_self R))))
      refine ⟨cylinder m K y, measurableSet_cylinder m K y, ?_, ?_⟩
      · rw [haarMeasure_cylinder hm K y]
        have hQB : Q ≤ (B : ℝ≥0∞) * (radix m K : ℝ≥0∞) := hK_lt.le.trans
          (by rw [radix_succ]; exact_mod_cast Nat.mul_le_mul_right _ (hB K))
        have hB0 : (B : ℝ≥0∞) ≠ 0 := (zero_lt_one.trans_le hB1).ne'
        have hBt : (B : ℝ≥0∞) ≠ ⊤ := natCast_ne_top _
        have h1 : (radix m K : ℝ≥0∞)⁻¹ = (B : ℝ≥0∞) * ((B : ℝ≥0∞) * (radix m K : ℝ≥0∞))⁻¹ := by
          rw [ENNReal.mul_inv (Or.inl hB0) (Or.inl hBt), ← mul_assoc,
            ENNReal.mul_inv_cancel hB0 hBt, one_mul]
        rw [h1]
        exact (mul_le_mul' le_self_add (ENNReal.inv_le_inv.2 hQB)).trans_eq (by rw [hQi,
          mul_assoc])
      · exact (((h_out K hKR).trans (mul_le_mul' le_rfl (rpow_le_rpow hK_le
          (by norm_num)))).trans_eq (by rw [mul_assoc, hQp, ← mul_assoc])).trans (mul_le_mul'
          (mul_le_mul' ((one_mul Ca).symm.trans_le ((mul_le_mul' (by norm_num : (1 : ℝ≥0∞) ≤ 2)
          le_rfl).trans le_add_self)) le_rfl) le_rfl)
    · refine ⟨∅, MeasurableSet.empty, by simp, ?_⟩
      rw [compl_empty, show (Set.univ : Set (Group m)) = cylinder m R y ∪ (cylinder m R y)ᶜ from
        (union_compl_self _).symm]
      exact ((((lintegral_union_le _ _ _).trans (add_le_add h_in (h_out R le_rfl))).trans_eq
        (by ring)).trans (mul_le_mul' le_rfl (rpow_le_rpow (not_lt.1 hQR) (by norm_num)))).trans
        ((show 2 * Ca * wt ^ (3 / 2 : ℝ) * Q ^ (1 / 2 : ℝ) =
            2 * Ca * (t : ℝ≥0∞) ^ (1 / 4 : ℝ) * wt by
          rw [show 2 * Ca * wt ^ (3 / 2 : ℝ) * Q ^ (1 / 2 : ℝ) =
            2 * Ca * (wt ^ (3 / 2 : ℝ) * Q ^ (1 / 2 : ℝ)) by ring, hQp]; ring).le.trans
          (mul_le_mul' (mul_le_mul' le_add_self le_rfl) le_rfl))
  · refine ⟨Set.univ, MeasurableSet.univ, ?_, by simp⟩
    rw [measure_univ]
    exact ((show (1 : ℝ≥0∞) = 1 * 1⁻¹ by simp).le.trans (mul_le_mul' (hB1.trans
      le_self_add) (ENNReal.inv_le_inv.2 (not_le.1 hQ1).le))).trans_eq (by rw [hQi, mul_assoc])

private noncomputable def predMaj (m : ℕ → ℕ) (hm : ∀ k, 2 ≤ m k) (g : ℕ → Group m → ℂ) (k : ℕ)
    (x : Group m) : ℝ :=
  Finset.sup' (Finset.range (m k))
    ⟨0, mem_range.2 (lt_of_lt_of_le (by norm_num : (0 : ℕ) < 2) (hm k))⟩
    fun c : ℕ ↦ ‖g (k + 1) (Function.update x k (c : ZMod (m k)))‖

private lemma predMaj_nonneg (m : ℕ → ℕ) (hm : ∀ k, 2 ≤ m k) (g : ℕ → Group m → ℂ) (k : ℕ)
    (x : Group m) : 0 ≤ predMaj m hm g k x :=
  le_trans (norm_nonneg _) (le_sup'
    (fun c : ℕ ↦ ‖g (k + 1) (Function.update x k (c : ZMod (m k)))‖)
    (mem_range.2 (lt_of_lt_of_le (by norm_num : (0 : ℕ) < 2) (hm k))))

private lemma dep_predMaj {m : ℕ → ℕ} (hm : ∀ k, 2 ≤ m k) {g : ℕ → Group m → ℂ} {k : ℕ}
    (hg : DependsOn (g (k + 1)) (Finset.range (k + 1))) :
    DependsOn (predMaj m hm g k) (Finset.range k) := fun _ _ hxy ↦
  sup'_congr (H := ⟨0, mem_range.2 (lt_of_lt_of_le (by norm_num : (0 : ℕ) < 2) (hm k))⟩) rfl
    fun c _ ↦ congrArg norm (hg fun r hr ↦ by
      rcases Nat.lt_succ_iff_lt_or_eq.1 (mem_range.1 (Finset.mem_coe.1 hr)) with hrk | rfl
      · rw [Function.update_of_ne hrk.ne, Function.update_of_ne hrk.ne]
        exact hxy r (Finset.mem_coe.2 (mem_range.2 hrk))
      · rw [Function.update_self, Function.update_self])

private lemma norm_succ_le_predMaj (m : ℕ → ℕ) (hm : ∀ k, 2 ≤ m k) (g : ℕ → Group m → ℂ) (k : ℕ)
    (x : Group m) : ‖g (k + 1) x‖ ≤ predMaj m hm g k x := by
  have : NeZero (m k) := ⟨Nat.ne_of_gt (lt_of_lt_of_le (by norm_num) (hm k))⟩
  have hupd : Function.update x k ((x k).val : ZMod (m k)) = x := by
    ext r; by_cases hr : r = k <;> simp [hr]
  conv_lhs => rw [← hupd]
  exact le_sup' (fun c : ℕ ↦ ‖g (k + 1) (Function.update x k (c : ZMod (m k)))‖)
    (mem_range.2 (ZMod.val_lt (x k)))

private lemma exists_cyl_predMaj {m : ℕ → ℕ} (hm : ∀ k, 2 ≤ m k) {g : ℕ → Group m → ℂ} {k : ℕ}
    (hg : DependsOn (g (k + 1)) (Finset.range (k + 1))) (x : Group m) :
    ∃ y : Group m, cylinder m (k + 1) y ⊆ cylinder m k x ∧
      ∀ z ∈ cylinder m (k + 1) y, ‖g (k + 1) z‖ = predMaj m hm g k x := by
  obtain ⟨c, _, hc⟩ := exists_mem_eq_sup' (s := Finset.range (m k))
    ⟨0, mem_range.2 (lt_of_lt_of_le (by norm_num : (0 : ℕ) < 2) (hm k))⟩
    (fun c : ℕ ↦ ‖g (k + 1) (Function.update x k (c : ZMod (m k)))‖)
  refine ⟨Function.update x k (c : ZMod (m k)), fun z hz r hr ↦ ?_, fun z hz ↦ ?_⟩
  · have hzk := mem_cylinder_iff.1 hz r (Nat.lt_succ_of_lt hr)
    rwa [Function.update_of_ne hr.ne] at hzk
  · dsimp only [predMaj]; rw [hc]
    exact congrArg norm (hg fun r hr ↦ mem_cylinder_iff.1 hz r (mem_range.1 (Finset.mem_coe.1 hr)))

private noncomputable def stopMart (m : ℕ → ℕ) (hm : ∀ k, 2 ≤ m k) (g : ℕ → Group m → ℂ) (j : ℤ) :
    ℕ → Group m → ℂ
  | 0, x => g 0 x
  | n + 1, x =>
    if ∀ r ≤ n, predMaj m hm g r x ≤ (2 : ℝ) ^ j then g (n + 1) x else stopMart m hm g j n x

private lemma norm_stopMart_le {m : ℕ → ℕ} (hm : ∀ k, 2 ≤ m k) {g : ℕ → Group m → ℂ}
    (hg0 : ∀ x, g 0 x = 0) (j : ℤ) (n : ℕ) (x : Group m) :
    ‖stopMart m hm g j n x‖ ≤ (2 : ℝ) ^ j := by
  induction n with
  | zero => simp only [stopMart, hg0 x, norm_zero]; exact (zpow_pos (by norm_num) j).le
  | succ n ih =>
    simp only [stopMart]; split_ifs with h
    · exact (norm_succ_le_predMaj m hm g n x).trans (h n le_rfl)
    · exact ih

private lemma dep_stopMart {m : ℕ → ℕ} (hm : ∀ k, 2 ≤ m k) {g : ℕ → Group m → ℂ}
    (hdep : ∀ n, DependsOn (g n) (Finset.range n)) (j : ℤ) (n : ℕ) :
    DependsOn (stopMart m hm g j n) (Finset.range n) := by
  induction n with
  | zero => exact hdep 0
  | succ n ih =>
    intro x y hxy
    have hxy_n : ∀ r ∈ (Finset.range n : Set ℕ), x r = y r := fun r hr ↦ hxy r
      (Finset.mem_coe.2 (mem_range.2 (Nat.lt_succ_of_lt (mem_range.1 (Finset.mem_coe.1 hr)))))
    have hpred : ∀ r ≤ n, predMaj m hm g r x = predMaj m hm g r y := fun r hr ↦ dep_predMaj hm
      (hdep (r + 1)) fun u hu ↦ hxy_n u (Finset.mem_coe.2 (mem_range.2
        (lt_of_lt_of_le (mem_range.1 (Finset.mem_coe.1 hu)) hr)))
    simp only [stopMart]
    by_cases hx : ∀ r ≤ n, predMaj m hm g r x ≤ (2 : ℝ) ^ j
    · rw [ite_eq_left hx, ite_eq_left fun r hr ↦ (hpred r hr).symm ▸ hx r hr]
      exact hdep (n + 1) hxy
    · rw [ite_eq_right hx, ite_eq_right fun hy' ↦ hx fun r hr ↦ (hpred r hr) ▸ hy' r hr]
      exact ih hxy_n

private lemma mart_stopMart {m : ℕ → ℕ} (hm : ∀ k, 2 ≤ m k) {g : ℕ → Group m → ℂ}
    (hg : Martingale g (cylinderFiltration m) (haarMeasure m hm)) (j : ℤ) :
    Martingale (stopMart m hm g j) (cylinderFiltration m) (haarMeasure m hm) := by
  have hdep : ∀ n, DependsOn (g n) (Finset.range n) := fun n ↦
    (stronglyMeasurable_cylinderFiltration_iff_dependsOn m n (g n)).1 (hg.stronglyMeasurable n)
  refine martingale_cylinderFiltration_of_setIntegral_succ hm (dep_stopMart hm hdep j) fun n z ↦ ?_
  have hpred : ∀ x ∈ cylinder m n z, ∀ r ≤ n, predMaj m hm g r x = predMaj m hm g r z :=
    fun x hx r hr ↦ dep_predMaj hm (hdep (r + 1)) fun u hu ↦ mem_cylinder_iff.1 hx u
      (lt_of_lt_of_le (mem_range.1 (Finset.mem_coe.1 hu)) hr)
  by_cases hz : ∀ r ≤ n, predMaj m hm g r z ≤ (2 : ℝ) ^ j
  · have hcon : Set.EqOn (stopMart m hm g j n) (g n) (cylinder m n z) := fun x hx ↦ by
      induction n with
      | zero => rfl
      | succ k _ =>
        simp only [stopMart]
        rw [ite_eq_left fun r hr ↦ (hpred x hx r (Nat.le_succ_of_le hr)) ▸
          hz r (Nat.le_succ_of_le hr)]
    rw [setIntegral_congr_fun (measurableSet_cylinder m n z) (fun x hx ↦ by
          simp only [stopMart]; rw [ite_eq_left fun r hr ↦ (hpred x hx r hr) ▸ hz r hr]),
      setIntegral_congr_fun (measurableSet_cylinder m n z) hcon]
    exact (hg.setIntegral_eq (Nat.le_succ n) (measurableSet_cylinder_fil m n z)).symm
  · exact setIntegral_congr_fun (measurableSet_cylinder m n z) fun x hx ↦ by
      simp only [stopMart]
      rw [ite_eq_right fun hx'' ↦ hz fun r hr ↦ (hpred x hx r hr).symm ▸ hx'' r hr]

private lemma stopMart_eq_of_le {m : ℕ → ℕ} (hm : ∀ k, 2 ≤ m k) {g : ℕ → Group m → ℂ} (j : ℤ)
    {n : ℕ} {x : Group m} (h : ∀ r < n, predMaj m hm g r x ≤ (2 : ℝ) ^ j) :
    stopMart m hm g j n x = g n x := by
  induction n with
  | zero => rfl
  | succ n _ => simp only [stopMart]; rw [ite_eq_left fun r hr ↦ h r (Nat.lt_succ_of_le hr)]

private lemma sum_Ico_sub_int (F : ℤ → ℂ) {a b : ℤ} (hab : a ≤ b) :
    ∑ j ∈ Finset.Ico a b, (F (j + 1) - F j) = F b - F a := by
  obtain ⟨k, rfl⟩ := Int.exists_add_of_le hab; clear hab
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.cast_succ, ← add_assoc, show Finset.Ico a (a + (k : ℤ) + 1) =
      insert (a + (k : ℤ)) (Finset.Ico a (a + (k : ℤ))) by
        ext z; simp only [Finset.mem_Ico, Finset.mem_insert]; omega, sum_insert (by simp), ih]
    ring

private def embPref (m : ℕ → ℕ) (k : ℕ) (w : ∀ r : Finset.range k, ZMod (m r)) : Group m :=
  Function.updateFinset 0 (Finset.range k) w

private lemma exists_stop_bounds {m : ℕ → ℕ} (hm : ∀ k, 2 ≤ m k) {g : ℕ → Group m → ℂ}
    (hdep : ∀ n, DependsOn (g n) (Finset.range n)) (hg0 : ∀ x, g 0 x = 0) (M : ℕ) :
    ∃ J₁ J₂ : ℤ, J₁ ≤ J₂ ∧ (∀ x, stopMart m hm g J₂ M x = g M x) ∧
      (∀ x, stopMart m hm g J₁ M x = 0) := by
  classical
  rcases eq_or_ne M 0 with rfl | hM0
  · exact ⟨0, 0, le_rfl, fun _ ↦ rfl, hg0⟩
  have : ∀ r, NeZero (m r) := fun r ↦ ⟨Nat.ne_of_gt (lt_of_lt_of_le (by norm_num) (hm r))⟩
  let P := Σ r : ℕ, ∀ u : Finset.range r, ZMod (m u)
  let U : Finset P := (Finset.range M).sigma fun _r ↦ Finset.univ
  have hU : U.Nonempty := ⟨⟨0, fun _ ↦ 0⟩, mem_sigma.2 ⟨mem_range.2 (Nat.pos_of_ne_zero hM0),
    Finset.mem_univ _⟩⟩
  let val : P → ℝ := fun p ↦ predMaj m hm g p.1 (embPref m p.1 p.2)
  let px : ℕ → Group m → P := fun r x ↦ ⟨r, (Finset.range r).restrict x⟩
  have hpm : ∀ {r}, r < M → ∀ x, px r x ∈ U := fun hr _ ↦ mem_sigma.2 ⟨mem_range.2 hr,
    Finset.mem_univ _⟩
  have hpv : ∀ r x, predMaj m hm g r x = val (px r x) := fun r x ↦
    dep_predMaj hm (hdep (r + 1)) fun u hu ↦ by
      simp [px, embPref, Function.updateFinset, mem_range.1 (Finset.mem_coe.1 hu)]
  let Ms : ℝ := ∑ p ∈ U, val p; let J₂ : ℤ := Int.clog 2 Ms
  have htop : ∀ x, stopMart m hm g J₂ M x = g M x := fun x ↦ stopMart_eq_of_le hm J₂ fun r hr ↦ by
    rw [hpv r x]; exact (single_le_sum (fun p _ ↦ predMaj_nonneg m hm g p.1 _) (hpm hr x)).trans
      (Int.self_le_zpow_clog (by norm_num : 1 < 2) Ms)
  let pV : P → ℝ := fun p ↦ if 0 < val p then val p else 1; let δ : ℝ := U.inf' hU pV
  have hδ : 0 < δ :=
    (lt_inf'_iff hU).2 fun p _ ↦ by dsimp only [pV]; split_ifs with h <;> [exact h;
    norm_num]
  let J₁ : ℤ := min J₂ (Int.clog 2 δ - 1)
  have hJ₁ : (2 : ℝ) ^ J₁ < δ := (zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2)
    (min_le_right _ _)).trans_lt (Int.zpow_pred_clog_lt_self (by norm_num : 1 < 2) hδ)
  have h0 : ∀ {r}, r < M → ∀ x, predMaj m hm g r x ≤ (2 : ℝ) ^ J₁ → predMaj m hm g r x = 0 :=
    fun {r} hr x hle ↦ le_antisymm (not_lt.1 fun hp ↦ by
      have hp' : 0 < val (px r x) := by rwa [← hpv r x]
      have hδl : δ ≤ predMaj m hm g r x := by
        rw [hpv r x]; exact (inf'_le pV (hpm hr x)).trans_eq (ite_eq_left hp')
      linarith) (predMaj_nonneg m hm g r x)
  have hbot : ∀ {n}, n ≤ M → ∀ x, stopMart m hm g J₁ n x = 0 := fun {n} ↦ by
    induction n with
    | zero => intro _ x; exact hg0 x
    | succ n ih =>
      intro hn x; simp only [stopMart]; split_ifs with h
      · exact norm_eq_zero.1 (le_antisymm ((norm_succ_le_predMaj m hm g n x).trans (h0
          (Nat.lt_of_succ_le hn) x (h n le_rfl)).le) (norm_nonneg _))
      · exact ih (Nat.le_of_succ_le hn) x
  exact ⟨J₁, J₂, min_le_left _ _, htop, hbot le_rfl⟩

private def stopPred (m : ℕ → ℕ) (hm : ∀ k, 2 ≤ m k) (g : ℕ → Group m → ℂ) (j : ℤ) (k : ℕ)
    (x : Group m) : Prop :=
  (2 : ℝ) ^ j < predMaj m hm g k x ∧ ∀ r < k, predMaj m hm g r x ≤ (2 : ℝ) ^ j

private lemma stopPred_dep {m : ℕ → ℕ} (hm : ∀ k, 2 ≤ m k) {g : ℕ → Group m → ℂ}
    (hdep : ∀ n, DependsOn (g n) (Finset.range n)) (j : ℤ) (k : ℕ) {x y : Group m}
    (hxy : ∀ r < k, x r = y r) : stopPred m hm g j k x ↔ stopPred m hm g j k y := by
  have hp : ∀ r ≤ k, predMaj m hm g r x = predMaj m hm g r y := fun r hr ↦ dep_predMaj hm
    (hdep (r + 1)) fun u hu ↦ hxy u (lt_of_lt_of_le (mem_range.1 (Finset.mem_coe.1 hu)) hr)
  simp only [stopPred, hp k le_rfl]
  exact and_congr Iff.rfl (forall₂_congr fun r hr ↦ by rw [hp r hr.le])

private noncomputable def stopCyl (m : ℕ → ℕ) (hm : ∀ k, 2 ≤ m k) (g : ℕ → Group m → ℂ) (j : ℤ)
    (k : ℕ) : Finset (∀ r : Finset.range k, ZMod (m r)) := by
  classical
  have : ∀ r, NeZero (m r) := fun r ↦ ⟨Nat.ne_of_gt (lt_of_lt_of_le (by norm_num) (hm r))⟩
  exact Finset.univ.filter fun w ↦ stopPred m hm g j k (embPref m k w)

private lemma mem_stopCyl {m : ℕ → ℕ} (hm : ∀ k, 2 ≤ m k) (g : ℕ → Group m → ℂ) (j : ℤ) (k : ℕ)
    (w : ∀ r : Finset.range k, ZMod (m r)) :
    w ∈ stopCyl m hm g j k ↔ stopPred m hm g j k (embPref m k w) := by
  classical
  have : ∀ r, NeZero (m r) := fun r ↦ ⟨Nat.ne_of_gt (lt_of_lt_of_le (by norm_num) (hm r))⟩
  simp [stopCyl]

private lemma stopPred_of_mem {m : ℕ → ℕ} (hm : ∀ k, 2 ≤ m k) {g : ℕ → Group m → ℂ}
    (hdep : ∀ n, DependsOn (g n) (Finset.range n)) (j : ℤ) (k : ℕ)
    {w : ∀ r : Finset.range k, ZMod (m r)} (hw : w ∈ stopCyl m hm g j k) {x : Group m}
    (hx : x ∈ cylinder m k (embPref m k w)) : stopPred m hm g j k x :=
  (stopPred_dep hm hdep j k fun r hr ↦ (mem_cylinder_iff.1 hx r hr).symm).1
    ((mem_stopCyl hm g j k w).1 hw)

private lemma stopMart_sub_zero {m : ℕ → ℕ} (hm : ∀ k, 2 ≤ m k) {g : ℕ → Group m → ℂ}
    (hdep : ∀ n, DependsOn (g n) (Finset.range n)) {j : ℤ} {k n : ℕ}
    {w : ∀ r : Finset.range k, ZMod (m r)} (hw : w ∈ stopCyl m hm g j k) {x : Group m}
    (hx : x ∈ cylinder m k (embPref m k w)) (hnk : n ≤ k) :
    stopMart m hm g (j + 1) n x - stopMart m hm g j n x = 0 := by
  have hs := stopPred_of_mem hm hdep j k hw hx
  have h2j : (2 : ℝ) ^ j ≤ (2 : ℝ) ^ (j + 1) :=
    zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega)
  rw [stopMart_eq_of_le hm (j + 1) (fun r hr ↦ (hs.2 r (lt_of_lt_of_le hr hnk)).trans h2j),
    stopMart_eq_of_le hm j (fun r hr ↦ hs.2 r (lt_of_lt_of_le hr hnk)), sub_self]

private lemma disjoint_stopCyl {m : ℕ → ℕ} (hm : ∀ k, 2 ≤ m k) {g : ℕ → Group m → ℂ}
    (hdep : ∀ n, DependsOn (g n) (Finset.range n)) (j : ℤ) {k₁ k₂ : ℕ}
    {w₁ : ∀ r : Finset.range k₁, ZMod (m r)} {w₂ : ∀ r : Finset.range k₂, ZMod (m r)}
    (hw₁ : w₁ ∈ stopCyl m hm g j k₁) (hw₂ : w₂ ∈ stopCyl m hm g j k₂)
    (hne : (⟨k₁, w₁⟩ : Σ k, ∀ r : Finset.range k, ZMod (m r)) ≠ ⟨k₂, w₂⟩) :
    Disjoint (cylinder m k₁ (embPref m k₁ w₁)) (cylinder m k₂ (embPref m k₂ w₂)) :=
  Set.disjoint_left.2 fun x hx₁ hx₂ ↦ by
    have hs₁ := stopPred_of_mem hm hdep j k₁ hw₁ hx₁
    have hs₂ := stopPred_of_mem hm hdep j k₂ hw₂ hx₂
    rcases lt_trichotomy k₁ k₂ with hlt | rfl | hgt
    · exact (not_lt.2 (hs₂.2 k₁ hlt)) hs₁.1
    · apply hne; congr 1; ext ⟨r, hr⟩
      have he1 : embPref m k₁ w₁ r = w₁ ⟨r, hr⟩ := by simp [embPref, Function.updateFinset, hr]
      have he2 : embPref m k₁ w₂ r = w₂ ⟨r, hr⟩ := by simp [embPref, Function.updateFinset, hr]
      rw [← he1, ← he2, ← mem_cylinder_iff.1 hx₁ r (mem_range.1 hr),
        ← mem_cylinder_iff.1 hx₂ r (mem_range.1 hr)]
    · exact (not_lt.2 (hs₁.2 k₂ hgt)) hs₂.1

private lemma stopMart_sub_sum {m : ℕ → ℕ} (hm : ∀ k, 2 ≤ m k) {g : ℕ → Group m → ℂ}
    (hdep : ∀ n, DependsOn (g n) (Finset.range n)) (j : ℤ) (n : ℕ) (x : Group m) :
    stopMart m hm g (j + 1) n x - stopMart m hm g j n x =
      ∑ k ∈ Finset.range n, ∑ w ∈ stopCyl m hm g j k,
        (cylinder m k (embPref m k w)).indicator
          (fun y ↦ stopMart m hm g (j + 1) n y - stopMart m hm g j n y) x := by
  have h2j : (2 : ℝ) ^ j ≤ (2 : ℝ) ^ (j + 1) :=
    zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega)
  by_cases hex : ∃ k < n, (2 : ℝ) ^ j < predMaj m hm g k x
  · let k₀ := Nat.find hex; have hk₀ := Nat.find_spec hex
    let w₀ : ∀ r : Finset.range k₀, ZMod (m r) := (Finset.range k₀).restrict x
    have hxm : x ∈ cylinder m k₀ (embPref m k₀ w₀) := fun r hr ↦ by
      simp [embPref, Function.updateFinset, mem_range.2 hr, w₀]
    have hw₀ : w₀ ∈ stopCyl m hm g j k₀ := (mem_stopCyl hm g j k₀ w₀).2
      ((stopPred_dep hm hdep j k₀ fun r hr ↦ (mem_cylinder_iff.1 hxm r hr).symm).2
        ⟨hk₀.2, fun r hr ↦ by_contra fun hnot ↦
          Nat.find_min hex hr ⟨hr.trans hk₀.1, not_le.1 hnot⟩⟩)
    rw [Finset.sum_eq_single k₀ (fun k _ hkk₀ ↦ sum_eq_zero fun w hw ↦ indicator_of_notMem
      (Set.disjoint_right.1 (disjoint_stopCyl hm hdep j hw hw₀ fun heq ↦
        hkk₀ (by cases heq; rfl)) hxm) _)
      (fun hnot ↦ absurd (mem_range.2 hk₀.1) hnot)]
    exact ((Finset.sum_eq_single w₀ (fun w hw hww₀ ↦ indicator_of_notMem
      (Set.disjoint_right.1 (disjoint_stopCyl hm hdep j hw hw₀ fun heq ↦
        hww₀ (eq_of_heq (Sigma.ext_iff.1 heq).2)) hxm) _)
      (fun hnot ↦ absurd hw₀ hnot)).trans (indicator_of_mem hxm
      (fun y ↦ stopMart m hm g (j + 1) n y - stopMart m hm g j n y))).symm
  · push Not at hex
    rw [stopMart_eq_of_le hm (j + 1) (fun r hr ↦ (hex r hr).trans h2j),
      stopMart_eq_of_le hm j hex, sub_self]
    refine (sum_eq_zero fun k hk ↦ sum_eq_zero fun w hw ↦ ?_).symm
    by_cases hx : x ∈ cylinder m k (embPref m k w)
    · exact absurd (stopPred_of_mem hm hdep j k hw hx).1 (not_lt.2 (hex k (mem_range.1 hk)))
    · exact indicator_of_notMem hx _

private lemma ofReal_two_zpow (j : ℤ) : ENNReal.ofReal ((2 : ℝ) ^ j) = (2 : ℝ≥0∞) ^ j := by
  rw [show (2 : ℝ) ^ j = (2 : ℝ) ^ (j : ℝ) from (Real.rpow_intCast 2 j).symm,
    ← ofReal_rpow_of_pos (by norm_num : (0 : ℝ) < 2), ofReal_ofNat, rpow_intCast]

private lemma two_zpow_rpow (j : ℤ) (p : ℝ) :
    ((2 : ℝ≥0∞) ^ j) ^ p = ENNReal.ofReal (((2 : ℝ) ^ j) ^ p) := by
  rw [← ofReal_two_zpow j, ofReal_rpow_of_pos (zpow_pos (by norm_num) j)]

private lemma dyadic_tsum_rpow_le {p : ℝ} (hp : 0 < p) (t : ℝ≥0∞) :
    ∑' j : ℤ, (if (2 : ℝ≥0∞) ^ j < t then ((2 : ℝ≥0∞) ^ j) ^ p else 0) ≤
      ENNReal.ofReal ((1 - (2 : ℝ) ^ (-p))⁻¹) * t ^ p := by
  have h2p_lt : (2 : ℝ) ^ (-p) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (neg_lt_zero.2 hp)
  have h2p_nn : 0 ≤ (2 : ℝ) ^ (-p) := Real.rpow_nonneg (by norm_num) _
  have hgp : 0 < (1 - (2 : ℝ) ^ (-p))⁻¹ := inv_pos.2 (sub_pos.2 h2p_lt)
  rcases eq_or_ne t 0 with rfl | ht0; · simp
  rcases eq_or_ne t ⊤ with rfl | ht_top
  · rw [top_rpow_of_pos hp, mul_top (ofReal_pos.2 hgp).ne']; exact le_top
  have hr : 0 < t.toReal := toReal_pos ht0 ht_top
  have hte : t = ENNReal.ofReal t.toReal := (ofReal_toReal ht_top).symm
  let M : ℤ := Int.clog 2 t.toReal - 1
  have hMl : (2 : ℝ) ^ M < t.toReal := Int.zpow_pred_clog_lt_self (by norm_num : 1 < 2) hr
  have hiff : ∀ j : ℤ, ((2 : ℝ≥0∞) ^ j < t) = (j ≤ M) := fun j ↦ propext <| by
    rw [hte, ← ofReal_two_zpow j, ofReal_lt_ofReal_iff hr]
    have hclog : (2 : ℝ) ^ j < t.toReal ↔ j < Int.clog 2 t.toReal :=
      Int.zpow_lt_iff_lt_clog (by norm_num : (1 : ℕ) < 2) hr
    rw [hclog]; dsimp only [M]; omega
  simp_rw [hiff, two_zpow_rpow _ p]; let s : Set ℤ := {j : ℤ | j ≤ M}
  let e : ℕ ≃ s :=
    ⟨fun n ↦ ⟨M - (n : ℤ), Int.sub_le_self M (Int.natCast_nonneg n)⟩,
      fun j ↦ (M - j.val).toNat,
      fun n ↦ by dsimp only; rw [show M - (M - (n : ℤ)) = (n : ℤ) by ring, Int.toNat_natCast],
      fun j ↦ Subtype.ext (by
        dsimp only; rw [Int.toNat_of_nonneg (sub_nonneg.2 j.property)]; ring)⟩
  have hbij : ∑' j : ℤ, (if j ≤ M then ENNReal.ofReal (((2 : ℝ) ^ j) ^ p) else 0) =
      ∑' n : ℕ, ENNReal.ofReal (((2 : ℝ) ^ (M - (n : ℤ))) ^ p) :=
    ((tsum_congr fun j ↦ by by_cases hj : j ≤ M <;> simp [s, hj]).trans
      (tsum_subtype s (fun j ↦ ENNReal.ofReal (((2 : ℝ) ^ j) ^ p))).symm).trans
      (e.tsum_eq (fun j : s ↦ ENNReal.ofReal (((2 : ℝ) ^ j.val) ^ p))).symm
  have h2Mp : (0 : ℝ) < (2 : ℝ) ^ M := zpow_pos (by norm_num) M
  have hreq : ∀ n : ℕ, ((2 : ℝ) ^ (M - (n : ℤ))) ^ p =
      ((2 : ℝ) ^ M) ^ p * ((2 : ℝ) ^ (-p)) ^ n := fun n ↦ by
    have hpow : (2 : ℝ) ^ (M - (n : ℤ)) = (2 : ℝ) ^ M * ((2 : ℝ) ^ (-1 : ℝ)) ^ n := by
      rw [sub_eq_add_neg, zpow_add₀ (by norm_num), zpow_neg, zpow_natCast, ← inv_pow,
        ← Real.rpow_neg_one 2]
    rw [hpow, Real.mul_rpow h2Mp.le (pow_nonneg (Real.rpow_nonneg (by norm_num) _) n),
      ← Real.rpow_natCast ((2 : ℝ) ^ (-1 : ℝ)) n, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
      ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), ← Real.rpow_natCast ((2 : ℝ) ^ (-p)) n,
      ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    congr 2; ring
  rw [hbij]; simp_rw [hreq]
  rw [← ofReal_tsum_of_nonneg (fun n ↦ mul_nonneg (Real.rpow_nonneg h2Mp.le p)
      (pow_nonneg h2p_nn n)) ((summable_geometric_of_lt_one h2p_nn h2p_lt).mul_left _),
    tsum_mul_left, tsum_geometric_of_lt_one h2p_nn h2p_lt, mul_comm, ofReal_mul hgp.le]
  gcongr
  rw [hte, ofReal_rpow_of_pos hr]
  exact ofReal_le_ofReal (Real.rpow_le_rpow h2Mp.le hMl.le hp.le)

private lemma stopCyl_meas_le {m : ℕ → ℕ} (hm : ∀ k, 2 ≤ m k) {B : ℕ} (hB : ∀ k, m k ≤ B)
    {f : ℕ → Group m → ℂ} (hdep : ∀ n, DependsOn (f n) (Finset.range n)) (j : ℤ) :
    (∑' k : ℕ, ∑ w ∈ stopCyl m hm f j k, haarMeasure m hm (cylinder m k (embPref m k w))) ≤
      (B : ℝ≥0∞) * haarMeasure m hm {z : Group m | (2 : ℝ≥0∞) ^ j < martingaleMaximal f z} := by
  let ν := haarMeasure m hm; have hmp : ∀ k, 0 < m k := fun k ↦ lt_of_lt_of_le (by norm_num) (hm k)
  let P := Σ k : ℕ, {w : ∀ r : Finset.range k, ZMod (m r) // w ∈ stopCyl m hm f j k}
  choose yc hy_sub hy_eq using fun p : P ↦ exists_cyl_predMaj hm (hdep (p.1 +
    1)) (embPref m p.1 p.2.val)
  have hy_mem : ∀ p : P, cylinder m (p.1 + 1) (yc p) ⊆
      {z : Group m | (2 : ℝ≥0∞) ^ j < martingaleMaximal f z} := by
    rintro ⟨k, ⟨w, hw⟩⟩ z hz; rw [Set.mem_ofPred_eq]
    have hgt : (2 : ℝ) ^ j < ‖f (k + 1) z‖ := by
      rw [hy_eq ⟨k, ⟨w, hw⟩⟩ z hz]; exact ((mem_stopCyl hm f j k w).1 hw).1
    have hlt : (2 : ℝ≥0∞) ^ j < ‖f (k + 1) z‖ₑ := by
      rw [← ofReal_two_zpow j, ← ofReal_norm]
      exact (ofReal_lt_ofReal_iff ((zpow_pos (by norm_num) j).trans hgt)).2 hgt
    exact hlt.trans_le (le_iSup (fun n ↦ ‖f n z‖ₑ) (k + 1))
  have hy_disj : Pairwise fun p₁ p₂ : P ↦
      Disjoint (cylinder m (p₁.1 + 1) (yc p₁)) (cylinder m (p₂.1 + 1) (yc p₂)) := by
    rintro ⟨k₁, ⟨w₁, hw₁⟩⟩ ⟨k₂, ⟨w₂, hw₂⟩⟩ hne
    exact (disjoint_stopCyl hm hdep j hw₁ hw₂ fun heq ↦ hne (by cases heq; rfl)).mono
      (hy_sub ⟨k₁, ⟨w₁, hw₁⟩⟩) (hy_sub ⟨k₂, ⟨w₂, hw₂⟩⟩)
  have hmc : ∀ p : P,
      ν (cylinder m p.1 (embPref m p.1 p.2.val)) ≤ (B : ℝ≥0∞) * ν (cylinder m (p.1 + 1) (yc p)) :=
    fun ⟨k, ⟨w, _⟩⟩ ↦ by
      rw [haarMeasure_cylinder hm k _, haarMeasure_cylinder hm (k + 1) _, radix_succ, Nat.cast_mul,
        ENNReal.mul_inv (Or.inr (natCast_ne_top _)) (Or.inl (natCast_ne_top _)), ← mul_assoc]
      have hmB : (1 : ℝ≥0∞) ≤ (B : ℝ≥0∞) * (m k : ℝ≥0∞)⁻¹ := by
        rw [← div_eq_mul_inv, ENNReal.le_div_iff_mul_le (Or.inl (Nat.cast_pos.2 (hmp k)).ne')
          (Or.inl (natCast_ne_top _)), one_mul]
        exact Nat.cast_le.2 (hB k)
      exact (one_mul _).symm.trans_le (by gcongr)
  have hsig : (∑' k : ℕ, ∑ w ∈ stopCyl m hm f j k, ν (cylinder m k (embPref m k w))) =
      ∑' p : P, ν (cylinder m p.1 (embPref m p.1 p.2.val)) := by
    rw [tsum_sigma']
    exact tsum_congr fun k ↦ by
      rw [tsum_fintype,
        Finset.sum_coe_sort (stopCyl m hm f j k) (fun w ↦ ν (cylinder m k (embPref m k w)))]
  rw [hsig]
  exact ((tsum_le_tsum hmc).trans_eq (by
    rw [ENNReal.tsum_mul_left, measure_iUnion hy_disj fun _ ↦ measurableSet_cylinder m _ _])).trans
    (mul_le_mul' le_rfl (measure_mono (Set.iUnion_subset hy_mem)))

/-- Weisz's `(H_{1/2}, weak-L_{1/2})` inequality for martingales vanishing at `0` on bounded
Vilenkin groups. -/
theorem fejerMaximal_weakLp_half_of_zero {m : ℕ → ℕ} (hm : ∀ k, 2 ≤ m k) (hbdd : IsBounded m) :
    ∃ C₀ : ℝ≥0∞, C₀ < ⊤ ∧ ∀ {g : ℕ → Group m → ℂ},
      Martingale g (cylinderFiltration m) (haarMeasure m hm) → (∀ x, g 0 x = 0) →
      eWeakLpNorm m hm (1 / 2) (fejerMaximal m hm g) ≤
        C₀ * eMartingaleHardyNorm m hm (1 / 2) g := by
  classical
  let ν := haarMeasure m hm; obtain ⟨B, hB⟩ := (isBounded_iff m).1 hbdd
  obtain ⟨Ce, hCe_lt, hCe⟩ := exists_exc_set hm hbdd
  let Cd : ℝ≥0∞ :=
    (ENNReal.ofReal 3) ^ (1 / 2 : ℝ) * (B : ℝ≥0∞) * ENNReal.ofReal ((1 -
      (2 : ℝ) ^ (-(1 / 2 : ℝ)))⁻¹)
  have hCd_lt : Cd < ⊤ := mul_lt_top
    (mul_lt_top (rpow_lt_top_of_nonneg (by norm_num) ofReal_ne_top) (natCast_lt_top B))
    ofReal_lt_top
  let C₀ : ℝ≥0∞ := (2 * Ce * Cd) ^ (2 : ℝ)
  have hC₀_lt : C₀ < ⊤ :=
    rpow_lt_top_of_nonneg (by norm_num)
      (mul_lt_top (mul_lt_top ofNat_ne_top.lt_top hCe_lt) hCd_lt).ne
  refine ⟨C₀, hC₀_lt, fun {g} hg hg0 ↦ eWeakLpNorm_le_iff.2 fun t ↦ ?_⟩
  rcases eq_or_ne t 0 with rfl | ht_ne; · simp
  have ht : 0 < t := pos_iff_ne_zero.2 ht_ne
  have ht0 : (t : ℝ≥0∞) ≠ 0 := coe_ne_zero.2 ht.ne'; have htt : (t : ℝ≥0∞) ≠ ⊤ := coe_ne_top
  have hdep : ∀ n, DependsOn (g n) (Finset.range n) := fun n ↦
    (stronglyMeasurable_cylinderFiltration_iff_dependsOn m n (g n)).1 (hg.stronglyMeasurable n)
  let S : ℕ → Set (Group m) :=
    fun M ↦ {x : Group m | ∃ N < M, (t : ℝ≥0∞) < ‖martingaleFejerMean m hm N g x‖ₑ}
  have hSm : Monotone S := fun _ _ hM _ ⟨N, hN, hgt⟩ ↦ ⟨N, lt_of_lt_of_le hN hM, hgt⟩
  have hSu : (⋃ M : ℕ, S M) = {x : Group m | (t : ℝ≥0∞) < fejerMaximal m hm g x} := by
    ext x; simp only [mem_iUnion, S, Set.mem_ofPred_eq, fejerMaximal_def, lt_iSup_iff]
    exact ⟨fun ⟨_, N, _, h⟩ ↦ ⟨N, h⟩, fun ⟨N, h⟩ ↦ ⟨N + 1, N, Nat.lt_succ_self N, h⟩⟩
  have hSb : ∀ M : ℕ, ν (S M) ≤
      2 * Ce * Cd * ((t : ℝ≥0∞)⁻¹) ^ (1 / 2 : ℝ) * ∫⁻ z, martingaleMaximal g z ^ (1 / 2 : ℝ) ∂ν :=
    fun M ↦ by
      obtain ⟨J₁, J₂, hJ₁₂, htop, hbot⟩ := exists_stop_bounds hm hdep hg0 M
      let Idx := Σ j : ℤ, Σ k : ℕ, ∀ r : Finset.range k, ZMod (m r)
      let IM : Finset Idx :=
        (Finset.Ico J₁ J₂).sigma fun j ↦ (Finset.range M).sigma fun k ↦ stopCyl m hm g j k
      let bp : Idx → Group m → ℂ := fun i y ↦
        (cylinder m i.2.1 (embPref m i.2.1 i.2.2)).indicator
          (fun z ↦ stopMart m hm g (i.1 + 1) M z - stopMart m hm g i.1 M z) y
      let Ap : Idx → ℝ := fun i ↦ 3 * (2 : ℝ) ^ i.1
      let wp : Idx → ℝ≥0∞ :=
        fun i ↦ (ENNReal.ofReal (Ap i)) ^ (1 / 2 : ℝ) * (radix m i.2.1 : ℝ≥0∞)⁻¹
      let Fp : Idx → Group m → ℝ≥0∞ :=
        fun i ↦ fejerMaximal m hm (fun r ↦ partialSum m hm (radix m r) (bp i))
      have hAp : ∀ i : Idx, 0 < Ap i := fun i ↦ mul_pos (by norm_num) (zpow_pos (by norm_num) i.1)
      have hbb : ∀ i y, ‖bp i y‖ ≤ Ap i := fun i y ↦ by
        dsimp only [bp, Ap]; by_cases hy : y ∈ cylinder m i.2.1 (embPref m i.2.1 i.2.2)
        · rw [indicator_of_mem hy]
          exact (norm_sub_le _ _).trans ((add_le_add (norm_stopMart_le hm hg0 (i.1 + 1) M y)
            (norm_stopMart_le hm hg0 i.1 M y)).trans_eq
            (by rw [zpow_add₀ (by norm_num), zpow_one]; ring))
        · rw [indicator_of_notMem hy, norm_zero]; exact (hAp i).le
      have hbi : ∀ i : Idx, Integrable (bp i) ν := fun i ↦ Integrable.of_bound
        ((((((mart_stopMart hm hg (i.1 + 1)).stronglyMeasurable M).mono
          (cylinderFiltration_le m M)).measurable.sub
          (((mart_stopMart hm hg i.1).stronglyMeasurable M).mono
          (cylinderFiltration_le m M)).measurable).indicator
          (measurableSet_cylinder m i.2.1 _)).aestronglyMeasurable)
        (Ap i) (ae_of_all _ (hbb i))
      have hbm : ∀ i ∈ IM, ∫ w, bp i w ∂ν = 0 := by
        rintro ⟨j, k, w⟩ hi
        obtain ⟨_, hkM_m⟩ := mem_sigma.1 hi; obtain ⟨hkM, hw⟩ := mem_sigma.1 hkM_m
        dsimp only [bp]; rw [integral_indicator (measurableSet_cylinder m k _)]
        have hmeq := ((mart_stopMart hm hg (j + 1)).sub (mart_stopMart hm hg j)).setIntegral_eq
          (mem_range.1 hkM).le (measurableSet_cylinder_fil m k (embPref m k w))
        dsimp only [Pi.sub_apply] at hmeq
        rw [← hmeq]
        exact setIntegral_eq_zero_of_forall_eq_zero fun y hy ↦
          stopMart_sub_zero hm hdep hw hy le_rfl
      have hgM : ∀ y : Group m, ∑ i ∈ IM, bp i y = g M y := fun y ↦ by
        dsimp only [IM, bp]; rw [sum_sigma]
        have hin : ∀ j ∈ Finset.Ico J₁ J₂,
            (∑ p ∈ (Finset.range M).sigma (fun k ↦ stopCyl m hm g j k),
              (cylinder m p.1 (embPref m p.1 p.2)).indicator
                (fun z ↦ stopMart m hm g (j + 1) M z - stopMart m hm g j M z) y) =
            stopMart m hm g (j + 1) M y - stopMart m hm g j M y := fun j _ ↦ by
          rw [sum_sigma, ← stopMart_sub_sum hm hdep j M y]
        rw [sum_congr rfl hin, sum_Ico_sub_int (fun j ↦ stopMart m hm g j M y) hJ₁₂,
          htop y, hbot y, sub_zero]
      have hEx : ∀ i : Idx, ∃ E : Set (Group m), MeasurableSet E ∧
          (i ∈ IM →
            ν E ≤ Ce * ((t : ℝ≥0∞)⁻¹) ^ (1 / 2 : ℝ) * wp i ∧
            ∫⁻ x in Eᶜ, (Fp i x) ^ (3 / 4 : ℝ) ∂ν ≤ Ce * (t : ℝ≥0∞) ^ (1 / 4 : ℝ) * wp i) :=
        fun i ↦ by
          by_cases hi : i ∈ IM
          · obtain ⟨E, hEm, hEu, hEi⟩ := hCe i.2.1 (embPref m i.2.1 i.2.2) (hAp i) (hbi i)
              (fun _ hw ↦ indicator_of_notMem hw _) (hbm i hi) (hbb i) ht
            exact ⟨E, hEm, fun _ ↦ ⟨hEu, hEi⟩⟩
          · exact ⟨∅, MeasurableSet.empty, fun h ↦ absurd h hi⟩
      choose E hEm hEs using hEx; let Ea : Set (Group m) := ⋃ i ∈ IM, E i
      have hEam : MeasurableSet Ea := measurableSet_biUnion IM fun i _ ↦ hEm i
      have hEau : ν Ea ≤ Ce * ((t : ℝ≥0∞)⁻¹) ^ (1 / 2 : ℝ) * ∑ i ∈ IM, wp i :=
        ((measure_biUnion_finset_le IM E).trans (sum_le_sum fun i hi ↦ (hEs i hi).1)).trans_eq
          (by rw [← mul_sum])
      have hSM_pt : ∀ x ∈ S M, (t : ℝ≥0∞) ^ (3 / 4 : ℝ) ≤ ∑ i ∈ IM, (Fp i x) ^ (3 / 4 : ℝ) := by
        rintro x ⟨N, hNM, hgt⟩
        have hmf : martingaleFejerMean m hm N g x = fejerMean m hm N (g M) x := by
          rw [martingaleFejerMean_def, fejerMean_def]; congr 1
          exact sum_congr rfl fun j hj ↦ martingalePartialSum_eq_partialSum hm hg
            (le_trans (lt_trans (mem_range.1 hj) hNM).le
              (le_trans (Nat.lt_pow_self (by norm_num : 1 < 2)).le (two_pow_le_radix hm M))) x
        have hle : (t : ℝ≥0∞) ≤ ∑ i ∈ IM, Fp i x := hgt.le.trans (by
          rw [hmf, show g M = fun y ↦ ∑ i ∈ IM, bp i y from funext fun y ↦ (hgM y).symm,
            fejerMean_sum hm IM N bp (fun i _ ↦ hbi i) x]
          refine (eNorm_sum_le IM _).trans (sum_le_sum fun i _ ↦ ?_)
          dsimp only [Fp]; rw [← martingaleFejerMean_partialSum_radix hm N (hbi i) x,
            fejerMaximal_def]
          exact le_iSup
            (fun n ↦ ‖martingaleFejerMean m hm n (fun r ↦ partialSum m hm (radix m r) (bp i)) x‖ₑ)
            N)
        exact (rpow_le_rpow hle (by norm_num)).trans
          (sum_rpow_le_sum IM (by norm_num) (by norm_num) (fun i ↦ Fp i x))
      have hFm : ∀ i : Idx, Measurable (fun x ↦ (Fp i x) ^ (3 / 4 : ℝ)) := fun i ↦ by
        rw [show Fp i = fun x ↦ ⨆ n : ℕ, ‖fejerMean m hm n (bp i) x‖ₑ from funext fun x ↦ by
          dsimp only [Fp]; rw [fejerMaximal_def]
          exact iSup_congr fun n ↦ by rw [martingaleFejerMean_partialSum_radix hm n (hbi i) x]]
        exact (Measurable.iSup fun n ↦ (measurable_fejerMean m hm n (bp i)).eNorm).pow_const _
      have hSMm : MeasurableSet (S M) := by
        rw [show S M = ⋃ N ∈ Finset.range M,
          {x : Group m | (t : ℝ≥0∞) < ‖martingaleFejerMean m hm N g x‖ₑ} by ext x; simp [S]]
        refine measurableSet_biUnion (Finset.range M) fun N _ ↦ ?_
        rw [show martingaleFejerMean m hm N g = fejerMean m hm N (g N) from funext fun x ↦ by
          rw [martingaleFejerMean_def, fejerMean_def]; congr 1
          exact sum_congr rfl fun j hj ↦ martingalePartialSum_eq_partialSum hm hg
            (le_trans (mem_range.1 hj).le
              (le_trans (Nat.lt_pow_self (by norm_num : 1 < 2)).le (two_pow_le_radix hm N))) x]
        exact measurableSet_lt measurable_const (measurable_fejerMean m hm N (g N)).eNorm
      have hdiff : ν (S M \ Ea) ≤ Ce * ((t : ℝ≥0∞)⁻¹) ^ (1 / 2 : ℝ) * ∑ i ∈ IM, wp i := by
        have h1 : (t : ℝ≥0∞) ^ (3 / 4 : ℝ) * ν (S M \ Ea) ≤
            Ce * (t : ℝ≥0∞) ^ (1 / 4 : ℝ) * ∑ i ∈ IM, wp i :=
          (((setLIntegral_const _ _).symm.trans_le ((setLIntegral_mono' (hSMm.diff hEam) fun x hx ↦
            hSM_pt x hx.1).trans (lintegral_mono_set fun _ hx ↦ hx.2))).trans_eq
            (lintegral_finsetSum IM fun i _ ↦ hFm i)).trans
            ((sum_le_sum fun i hi ↦ (lintegral_mono_set
              (Set.compl_subset_compl.2 (Set.subset_biUnion_of_mem hi))).trans
              (hEs i hi).2).trans_eq (mul_sum _ _ _).symm)
        have ht34_0 : (t : ℝ≥0∞) ^ (3 / 4 : ℝ) ≠ 0 := (rpow_pos (pos_iff_ne_zero.2 ht0) htt).ne'
        have ht34_t : (t : ℝ≥0∞) ^ (3 / 4 : ℝ) ≠ ⊤ := rpow_ne_top_of_nonneg (by norm_num) htt
        have htc : ((t : ℝ≥0∞) ^ (3 / 4 : ℝ))⁻¹ * (t : ℝ≥0∞) ^ (1 / 4 : ℝ) =
            ((t : ℝ≥0∞)⁻¹) ^ (1 / 2 : ℝ) := by
          have h := rpow_cancel_left' ht0 htt (b := 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 4)
          rw [show (1 / 4 : ℝ) + (1 / 2 : ℝ) = 3 / 4 by norm_num] at h; rw [h, inv_rpow]
        exact (((by rw [← mul_assoc, ENNReal.inv_mul_cancel ht34_0 ht34_t, one_mul] :
          ν (S M \ Ea) = ((t : ℝ≥0∞) ^ (3 / 4 : ℝ))⁻¹ *
            ((t : ℝ≥0∞) ^ (3 / 4 : ℝ) * ν (S M \ Ea))).le.trans
          (mul_le_mul' le_rfl h1)).trans_eq (by rw [← htc]; ring))
      have hwt_sum : ∑ i ∈ IM, wp i ≤ Cd * ∫⁻ z, martingaleMaximal g z ^ (1 / 2 : ℝ) ∂ν := by
        have hw_eq : ∀ i : Idx, wp i =
            (ENNReal.ofReal 3) ^ (1 / 2 : ℝ) * ((2 : ℝ≥0∞) ^ i.1) ^ (1 / 2 : ℝ) *
              ν (cylinder m i.2.1 (embPref m i.2.1 i.2.2)) := fun ⟨j, k, w⟩ ↦ by
          dsimp only [wp, Ap, ν]
          rw [haarMeasure_cylinder hm k _, ofReal_mul (by norm_num : (0 : ℝ) ≤ 3),
            mul_rpow_of_nonneg _ _ (by norm_num), ofReal_two_zpow j]
        have hmaxm : Measurable (martingaleMaximal g) := Measurable.iSup fun n ↦
          ((hg.stronglyMeasurable n).mono (cylinderFiltration_le m n)).measurable.eNorm
        have hshm : ∀ j : ℤ, Measurable (fun z : Group m ↦
            if (2 : ℝ≥0∞) ^ j < martingaleMaximal g z
            then ((2 : ℝ≥0∞) ^ j) ^ (1 / 2 : ℝ) else 0) := fun j ↦
          Measurable.ite (measurableSet_lt measurable_const hmaxm)
            measurable_const measurable_const
        calc ∑ i ∈ IM, wp i
            = ∑ j ∈ Finset.Ico J₁ J₂,
                (ENNReal.ofReal 3) ^ (1 / 2 : ℝ) * ((2 : ℝ≥0∞) ^ j) ^ (1 / 2 : ℝ) *
                  (∑ k ∈ Finset.range M, ∑ w ∈ stopCyl m hm g j k,
                    ν (cylinder m k (embPref m k w))) := by
              dsimp only [IM]; rw [sum_sigma]; refine sum_congr rfl fun j _ ↦ ?_
              rw [sum_sigma, mul_sum]; refine sum_congr rfl fun k _ ↦ ?_
              rw [mul_sum]; exact sum_congr rfl fun w _ ↦ hw_eq ⟨j, k, w⟩
          _ ≤ ∑' j : ℤ, (ENNReal.ofReal 3) ^ (1 / 2 : ℝ) * ((2 : ℝ≥0∞) ^ j) ^ (1 / 2 : ℝ) *
                ((B : ℝ≥0∞) * ν {z : Group m | (2 : ℝ≥0∞) ^ j < martingaleMaximal g z}) :=
              (sum_le_sum fun j _ ↦ mul_le_mul' le_rfl ((sum_le_tsum (Finset.range M)).trans
                (stopCyl_meas_le hm hB hdep j))).trans (sum_le_tsum (Finset.Ico J₁ J₂))
          _ = (ENNReal.ofReal 3) ^ (1 / 2 : ℝ) * (B : ℝ≥0∞) *
                ∑' j : ℤ, ∫⁻ z, (if (2 : ℝ≥0∞) ^ j < martingaleMaximal g z
                  then ((2 : ℝ≥0∞) ^ j) ^ (1 / 2 : ℝ) else 0) ∂ν := by
              rw [← ENNReal.tsum_mul_left]; refine tsum_congr fun j ↦ ?_
              have hl : ((2 : ℝ≥0∞) ^ j) ^ (1 / 2 : ℝ) *
                    ν {z : Group m | (2 : ℝ≥0∞) ^ j < martingaleMaximal g z} =
                  ∫⁻ z, (if (2 : ℝ≥0∞) ^ j < martingaleMaximal g z
                    then ((2 : ℝ≥0∞) ^ j) ^ (1 / 2 : ℝ) else 0) ∂ν := by
                rw [← setLIntegral_const,
                  ← lintegral_indicator (measurableSet_lt measurable_const hmaxm)]
                exact lintegral_congr fun z ↦ by simp [indicator_apply]
              rw [← hl]; ring
          _ = (ENNReal.ofReal 3) ^ (1 / 2 : ℝ) * (B : ℝ≥0∞) *
                ∫⁻ z, ∑' j : ℤ, (if (2 : ℝ≥0∞) ^ j < martingaleMaximal g z
                  then ((2 : ℝ≥0∞) ^ j) ^ (1 / 2 : ℝ) else 0) ∂ν := by
              rw [lintegral_tsum fun j ↦ (hshm j).aemeasurable]
          _ ≤ Cd * ∫⁻ z, martingaleMaximal g z ^ (1 / 2 : ℝ) ∂ν :=
              (mul_le_mul' le_rfl (lintegral_mono fun z ↦
                dyadic_tsum_rpow_le (by norm_num) _)).trans_eq
                (by rw [lintegral_const_mul _ (hmaxm.pow_const (1 / 2 : ℝ)), ← mul_assoc])
      have hsub : S M ⊆ Ea ∪ (S M \ Ea) := fun x hx ↦ by
        by_cases hxE : x ∈ Ea
        · exact Or.inl hxE
        · exact Or.inr ⟨hx, hxE⟩
      have h1 : ν (S M) ≤ 2 * Ce * ((t : ℝ≥0∞)⁻¹) ^ (1 / 2 : ℝ) * ∑ i ∈ IM, wp i :=
        ((measure_mono hsub).trans (measure_union_le _ _)).trans
          ((add_le_add hEau hdiff).trans_eq (by ring))
      exact (h1.trans (mul_le_mul' le_rfl hwt_sum)).trans_eq (by ring)
  have hmu : ν {x : Group m | (t : ℝ≥0∞) < fejerMaximal m hm g x} ≤
      2 * Ce * Cd * ((t : ℝ≥0∞)⁻¹) ^ (1 / 2 : ℝ) * ∫⁻ z,
        martingaleMaximal g z ^ (1 / 2 : ℝ) ∂ν := by
    rw [← hSu, hSm.measure_iUnion]; exact iSup_le hSb
  rw [eMartingaleHardyNorm_def, show (1 / (1 / 2 : ℝ)) = (2 : ℝ) by norm_num]
  have hstep := mul_le_mul' (a := (t : ℝ≥0∞)) le_rfl (rpow_le_rpow hmu (by norm_num : (0 : ℝ) ≤ 2))
  refine hstep.trans_eq ?_; dsimp only [C₀]
  rw [mul_rpow_of_nonneg _ _ (by norm_num), mul_rpow_of_nonneg _ _ (by norm_num),
    ← rpow_mul, show (1 / 2 : ℝ) * (2 : ℝ) = 1 by norm_num, rpow_one]
  rw [show (t : ℝ≥0∞) * ((2 * Ce * Cd) ^ (2 : ℝ) * (t : ℝ≥0∞)⁻¹ *
      (∫⁻ z, martingaleMaximal g z ^ (1 / 2 : ℝ) ∂ν) ^ (2 : ℝ)) =
    (2 * Ce * Cd) ^ (2 : ℝ) * ((t : ℝ≥0∞) * (t : ℝ≥0∞)⁻¹) *
      (∫⁻ z, martingaleMaximal g z ^ (1 / 2 : ℝ) ∂ν) ^ (2 : ℝ) by ring,
    ENNReal.mul_inv_cancel ht0 htt, mul_one]

end Vilenkin
