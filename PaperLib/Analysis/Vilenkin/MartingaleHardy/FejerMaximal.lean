module

public import PaperLib.Analysis.Vilenkin.MartingaleHardy.Atomic
public import PaperLib.Analysis.Vilenkin.MartingaleHardy.FejerShells
public import PaperLib.Analysis.Vilenkin.MartingaleHardy.StoppingMartingale

/-!
# Weisz's $(H_{1/2}, \mathrm{weak}\text{-}L_{1/2})$ Theorem for Vilenkin–Fejér Maximal Operators

Weisz's $(H_{1/2}, \mathrm{weak}\text{-}L_{1/2})$ boundedness theorem for the Vilenkin--Fejér
maximal operator `Vilenkin.fejerMaximal` on bounded Vilenkin groups
(`Vilenkin.fejerMaximal_weakLp_half_le`).

## Main declarations

- `Vilenkin.fejerMaximal_weakLp_half_le`: Weisz's $(H_{1/2}, \mathrm{weak}\text{-}L_{1/2})$ theorem
  for all martingales $f \in H_{1/2}(G_m)$ on bounded Vilenkin groups.

## References

* G. Tutberidze, *Maximal operators of $T$ means with respect to the Vilenkin system*,
  arXiv:2509.19321 (2025) (source licensed under CC BY 4.0).
-/

public section

open ENNReal Filter Finset MeasureTheory Set Topology
open scoped BigOperators ENNReal MeasureTheory NNReal ProbabilityTheory

namespace Vilenkin

open PaperLib.Vilenkin

/-- Weisz's `(H_{1/2}, weak-L_{1/2})` theorem for the Vilenkin--Fejér maximal operator on bounded
Vilenkin groups: there exists `C < ⊤` such that
`eWeakLpNorm m hm (1 / 2) (fejerMaximal m hm f) ≤ C * eMartingaleHardyNorm m hm (1 / 2) f`
for every `f ∈ H_{1/2}(G_m)`. -/
theorem fejerMaximal_weakLp_half_le {m : ℕ → ℕ} (hm : ∀ k, 2 ≤ m k) (hbdd : IsBounded m) :
    ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ {f : ℕ → Group m → ℂ}, MemMartingaleHardy m hm (1 / 2) f →
      eWeakLpNorm m hm (1 / 2) (fejerMaximal m hm f) ≤
        C * eMartingaleHardyNorm m hm (1 / 2) f := by
  let ν := haarMeasure m hm
  obtain ⟨B, hB⟩ := (isBounded_iff m).1 hbdd
  obtain ⟨C₀, hC₀_lt, hC₀⟩ := fejerMaximal_weakLp_half_of_zero hm hbdd
  let Ci : ℝ := fejerL1Const B
  have hCi_pos : 0 < Ci := fejerL1Const_pos (lt_of_lt_of_le (by norm_num) ((hm 0).trans (hB 0)))
  let C : ℝ≥0∞ := 8 * ENNReal.ofReal Ci + 16 * C₀
  have hC_lt : C < ⊤ := add_lt_top.2 ⟨mul_lt_top ofNat_ne_top.lt_top ofReal_lt_top,
    mul_lt_top ofNat_ne_top.lt_top hC₀_lt⟩
  refine ⟨C, hC_lt, fun {f} ⟨_, hf, _⟩ ↦ eWeakLpNorm_le_iff.2 fun t ↦ ?_⟩
  let c₀ : ℂ := f 0 0
  have hf0 : ∀ x, f 0 x = c₀ := fun x ↦
    ((stronglyMeasurable_cylinderFiltration_iff_dependsOn m 0 (f 0)).1
      (hf.stronglyMeasurable 0)) (by simp)
  let g : ℕ → Group m → ℂ := fun n x ↦ f n x - c₀
  have hg : Martingale g (cylinderFiltration m) ν :=
    hf.sub (martingale_const (cylinderFiltration m) ν c₀)
  have hg0 : ∀ x, g 0 x = 0 := fun x ↦ sub_eq_zero.2 (hf0 x)
  have hmax : ∀ x, fejerMaximal m hm f x ≤ ENNReal.ofReal Ci * ‖c₀‖ₑ + fejerMaximal m hm g x :=
    fun x ↦ iSup_le fun n ↦ by
      have hnr : n ≤ radix m n :=
        le_trans (Nat.lt_pow_self (by norm_num : 1 < 2)).le (two_pow_le_radix hm n)
      have hmf : martingaleFejerMean m hm n f x = fejerMean m hm n (f n) x := by
        rw [martingaleFejerMean_def, fejerMean_def]; congr 1
        exact sum_congr rfl fun j hj ↦
          martingalePartialSum_eq_partialSum hm hf (le_trans (mem_range.1 hj).le hnr) x
      have hmg : martingaleFejerMean m hm n g x = fejerMean m hm n (g n) x := by
        rw [martingaleFejerMean_def, fejerMean_def]; congr 1
        exact sum_congr rfl fun j hj ↦
          martingalePartialSum_eq_partialSum hm hg (le_trans (mem_range.1 hj).le hnr) x
      have hadd : fejerMean m hm n (f n) x =
          fejerMean m hm n (fun _ ↦ c₀) x + fejerMean m hm n (g n) x := by
        have hp : fejerMean m hm n (fun y ↦ c₀ + g n y) x =
            fejerMean m hm n (fun _ ↦ c₀) x + fejerMean m hm n (g n) x :=
          fejerMean_add hm n (integrable_const c₀) (hg.integrable n) x
        simpa [g] using hp
      rw [hmf, hadd, ← hmg]
      refine (eNorm_add_le _ _).trans (add_le_add ?_ (by
        rw [fejerMaximal_def]; exact le_iSup (fun k ↦ ‖martingaleFejerMean m hm k g x‖ₑ) n))
      rw [← ofReal_norm, ← ofReal_norm, ← ofReal_mul hCi_pos.le]
      exact ofReal_le_ofReal (norm_fejerMean_le_of_bound hm hB n (integrable_const c₀)
        (fun _ ↦ le_rfl) x)
  have h12 : (1 / (1 / 2 : ℝ)) = (2 : ℝ) := by norm_num
  let t2 : ℝ≥0 := t / 2
  have ht_eq : (t : ℝ≥0∞) = 2 * (t2 : ℝ≥0∞) := by
    dsimp only [t2]
    rw [coe_div (by norm_num : (2 : ℝ≥0) ≠ 0), coe_ofNat,
      ENNReal.mul_div_cancel (by norm_num) (by norm_num)]
  have hsub : {x : Group m | (t : ℝ≥0∞) < fejerMaximal m hm f x} ⊆
      {x : Group m | (t2 : ℝ≥0∞) < ENNReal.ofReal Ci * ‖c₀‖ₑ} ∪
        {x : Group m | (t2 : ℝ≥0∞) < fejerMaximal m hm g x} := fun x hx ↦ by
    have hlt : (t2 : ℝ≥0∞) + (t2 : ℝ≥0∞) < ENNReal.ofReal Ci * ‖c₀‖ₑ + fejerMaximal m hm g x := by
      rw [← two_mul, ← ht_eq]; exact lt_of_lt_of_le hx (hmax x)
    by_contra hnot
    rw [Set.mem_union, Set.mem_ofPred_eq, Set.mem_ofPred_eq, not_or, not_lt, not_lt] at hnot
    exact (not_le.2 hlt) (add_le_add hnot.1 hnot.2)
  let A := ν {x : Group m | (t2 : ℝ≥0∞) < ENNReal.ofReal Ci * ‖c₀‖ₑ}
  let B₀ := ν {x : Group m | (t2 : ℝ≥0∞) < fejerMaximal m hm g x}
  have hmu_sq : ν {x : Group m | (t : ℝ≥0∞) < fejerMaximal m hm f x} ^ (2 : ℝ) ≤
      4 * A ^ (2 : ℝ) + 4 * B₀ ^ (2 : ℝ) := by
    have h2 : ((2 : ℝ≥0∞) * max A B₀) ^ (2 : ℝ) = 4 * max A B₀ ^ (2 : ℝ) := by
      rw [mul_rpow_of_nonneg _ _ (by norm_num), rpow_two]; norm_num
    refine ((rpow_le_rpow (((measure_mono hsub).trans (measure_union_le _ _)).trans
      ((add_le_add (le_max_left A B₀) (le_max_right A B₀)).trans_eq (two_mul _).symm))
      (by norm_num)).trans_eq h2).trans ?_
    rcases max_cases A B₀ with ⟨h, _⟩ | ⟨h, _⟩
    · rw [h]; exact le_self_add
    · rw [h]; exact le_add_self
  have hAt : (t2 : ℝ≥0∞) * A ^ (2 : ℝ) ≤ ENNReal.ofReal Ci * eMartingaleHardyNorm m hm (1 / 2) f :=
    by
      by_cases hlt : (t2 : ℝ≥0∞) < ENNReal.ofReal Ci * ‖c₀‖ₑ
      · have hc0 : ‖c₀‖ₑ ^ (1 / 2 : ℝ) ≤ ∫⁻ x, martingaleMaximal f x ^ (1 / 2 : ℝ) ∂ν := by
          rw [show ‖c₀‖ₑ ^ (1 / 2 : ℝ) = ∫⁻ _x, ‖c₀‖ₑ ^ (1 / 2 : ℝ) ∂ν by
            rw [lintegral_const, measure_univ, mul_one]]
          exact lintegral_mono fun x ↦
            rpow_le_rpow (hf0 x ▸ le_iSup (fun n ↦ ‖f n x‖ₑ) 0) (by norm_num)
        have hA1 : A ^ (2 : ℝ) ≤ 1 :=
          (rpow_le_rpow (measure_mono (Set.subset_univ _)) (by norm_num)).trans_eq (by simp)
        have hc0_eq : ‖c₀‖ₑ = (‖c₀‖ₑ ^ (1 / 2 : ℝ)) ^ (2 : ℝ) := by rw [← rpow_mul]; norm_num
        refine ((mul_le_mul' hlt.le hA1).trans_eq (by rw [mul_one, hc0_eq])).trans ?_
        rw [eMartingaleHardyNorm_def, h12]
        exact mul_le_mul' le_rfl (rpow_le_rpow hc0 (by norm_num))
      · have hA0 : A = 0 := by
          dsimp only [A]
          rw [show {x : Group m | (t2 : ℝ≥0∞) < ENNReal.ofReal Ci * ‖c₀‖ₑ} = ∅ by
            ext x; simp [hlt], measure_empty]
        simp [hA0]
  have hgh : eMartingaleHardyNorm m hm (1 / 2) g ≤ 2 * eMartingaleHardyNorm m hm (1 / 2) f := by
    have hgm : ∀ x, martingaleMaximal g x ≤ 2 * martingaleMaximal f x := fun x ↦ iSup_le fun n ↦ by
      have h1 : ‖g n x‖ₑ ≤ ‖f n x‖ₑ + ‖c₀‖ₑ := by
        rw [← ofReal_norm, ← ofReal_norm, ← ofReal_norm,
          ← ofReal_add (norm_nonneg _) (norm_nonneg _)]
        exact ofReal_le_ofReal (norm_sub_le _ _)
      exact (h1.trans (add_le_add (le_iSup (fun k ↦ ‖f k x‖ₑ) n)
        (hf0 x ▸ le_iSup (fun k ↦ ‖f k x‖ₑ) 0))).trans_eq (two_mul _).symm
    have hmf : Measurable (martingaleMaximal f) := Measurable.iSup fun n ↦
      ((hf.stronglyMeasurable n).mono (cylinderFiltration_le m n)).measurable.eNorm
    have hli : ∫⁻ x, martingaleMaximal g x ^ (1 / 2 : ℝ) ∂ν ≤
        (2 : ℝ≥0∞) ^ (1 / 2 : ℝ) * ∫⁻ x, martingaleMaximal f x ^ (1 / 2 : ℝ) ∂ν :=
      (lintegral_mono fun x ↦ (rpow_le_rpow (hgm x) (by norm_num)).trans_eq
        (mul_rpow_of_nonneg 2 (martingaleMaximal f x) (by norm_num))).trans_eq
        (lintegral_const_mul _ (hmf.pow_const (1 / 2 : ℝ)))
    rw [eMartingaleHardyNorm_def, eMartingaleHardyNorm_def, h12]
    exact (rpow_le_rpow hli (by norm_num)).trans_eq (by
      rw [mul_rpow_of_nonneg _ _ (by norm_num), ← rpow_mul,
        show (1 / 2 : ℝ) * (2 : ℝ) = 1 by norm_num, rpow_one])
  have hBt : (t2 : ℝ≥0∞) * B₀ ^ (2 : ℝ) ≤ 2 * C₀ * eMartingaleHardyNorm m hm (1 / 2) f := by
    have hBl : (t2 : ℝ≥0∞) * B₀ ^ (2 : ℝ) ≤ eWeakLpNorm m hm (1 / 2) (fejerMaximal m hm g) := by
      simpa only [B₀, h12] using le_eWeakLpNorm m hm (1 / 2) (fejerMaximal m hm g) t2
    exact (hBl.trans ((hC₀ hg hg0).trans (mul_le_mul' le_rfl hgh))).trans_eq (by ring)
  rw [h12]
  have hstep : (t : ℝ≥0∞) * ν {x : Group m | (t : ℝ≥0∞) < fejerMaximal m hm f x} ^ (2 : ℝ) ≤
      8 * ((t2 : ℝ≥0∞) * A ^ (2 : ℝ)) + 8 * ((t2 : ℝ≥0∞) * B₀ ^ (2 : ℝ)) := by
    refine (mul_le_mul' (a := (t : ℝ≥0∞)) le_rfl hmu_sq).trans_eq ?_; rw [ht_eq]; ring
  refine (hstep.trans (add_le_add (mul_le_mul' le_rfl hAt) (mul_le_mul' le_rfl hBt))).trans_eq ?_
  dsimp only [C]; ring

end Vilenkin
