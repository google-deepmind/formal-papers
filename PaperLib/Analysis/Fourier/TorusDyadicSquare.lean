module

public import PaperLib.Analysis.Fourier.VectorTorusTransference

import PaperLib.Analysis.Fourier.UniformTorusMihlin

import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.MeanInequalities
import TauCeti.Analysis.Calculus.BumpFunction.LittlewoodPaley
import TauCeti.Analysis.Normed.Module.RademacherSum.Kahane
import TauCeti.Data.ENNReal.Inv
import TauCeti.MeasureTheory.Function.Lp.Duality

/-!
# Signed Dyadic Segments and Sharp 1D Littlewood--Paley Equivalence on $\mathbb{T}^1$

Defines `signedSegIcc n` (`signedSegLo`, `signedSegHi`, `mem_signedSegIcc`,
`disjoint_signedSegIcc`) and proves `exists_eLpNorm_sharpDyadicSquare_1D_le` and
`exists_eLpNorm_le_sharpDyadicSquare_1D` on `UnitAddTorus (Fin 1)` uniformly in `H : Type u`
for $1 < p < \infty$, under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## References

* Moritz Moeller, *Gelfand and sampling numbers of weighted Wiener spaces*, arXiv:2611.12558
  (2026) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open MeasureTheory Complex Filter
open scoped BigOperators ContDiff ENNReal InnerProductSpace NNReal Topology

namespace UnitAddTorus

/-! ### 1. Smooth 1D Littlewood--Paley Square-Function Bound -/

section SmoothLP1D

private lemma memLp_compact {E : Type*} [NormedAddCommGroup E] {f : UnitAddTorus (Fin 1) → E}
    (hf : Continuous f) (p : ℝ≥0∞) : MemLp f p volume :=
  hf.memLp_of_hasCompactSupport (.of_compactSpace _)

private lemma integrable_compact {E : Type*} [NormedAddCommGroup E] {f : UnitAddTorus (Fin 1) → E}
    (hf : Continuous f) : Integrable f volume :=
  hf.integrable_of_hasCompactSupport (.of_compactSpace _)

private lemma continuous_sum_vectorTrigPoly {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
    (S : Finset ℤ) (s : ℤ → Finset (Fin 1 → ℤ)) (c : ℤ → (Fin 1 → ℤ) → H) :
    Continuous (fun x : UnitAddTorus (Fin 1) ↦ ∑ n ∈ S, vectorTrigPoly (s n) (c n) x) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [continuous_const]
  | insert a _ ha ih =>
      simp_rw [Finset.sum_insert ha]; exact (continuous_vectorTrigPoly (s a) (c a)).add ih

private lemma continuous_sqrt_sum_vectorTrigPoly {H : Type*} [NormedAddCommGroup H]
    [NormedSpace ℂ H] (S : Finset ℤ) (s : ℤ → Finset (Fin 1 → ℤ))
    (c : ℤ → (Fin 1 → ℤ) → H) :
    Continuous (fun x : UnitAddTorus (Fin 1) ↦
      √(∑ n ∈ S, ‖vectorTrigPoly (s n) (c n) x‖ ^ 2)) := by
  classical
  refine Continuous.sqrt ?_
  induction S using Finset.induction_on with
  | empty => simp [continuous_const]
  | insert a _ ha ih =>
      simp_rw [Finset.sum_insert ha]
      exact ((continuous_vectorTrigPoly (s a) (c a)).norm.pow 2).add ih

private def lpBump1D : ContDiffBump (0 : EuclideanSpace ℝ (Fin 1)) :=
    ⟨1, 2, zero_lt_one, one_lt_two⟩

private def rademacherSymbol1D (T : Finset ℤ) (ε : T → ℤˣ) (ξ : EuclideanSpace ℝ (Fin 1)) : ℂ :=
  ∑ m : T, ((ε m : ℤ) : ℂ) * (lpBump1D.littlewoodPaley m.val ξ : ℂ)

private lemma rademacherSymbol1D_zero (T : Finset ℤ) (ε : T →
    ℤˣ) : rademacherSymbol1D T ε 0 = 0 := by
  have hz (m : ℤ) : lpBump1D.littlewoodPaley m 0 = 0 := lpBump1D.littlewoodPaley_eq_zero_of_norm_le
    (by rw [norm_zero]; exact mul_nonneg (zpow_nonneg zero_le_two _) lpBump1D.rIn_pos.le)
  simp only [rademacherSymbol1D, hz, Complex.ofReal_zero, mul_zero, Finset.sum_const_zero]

private lemma contDiff_rademacherSymbol1D (T : Finset ℤ) (ε : T → ℤˣ) :
    ContDiff ℝ ∞ (rademacherSymbol1D T ε) :=
  ContDiff.sum fun m _ ↦ contDiff_const.mul
    (Complex.ofRealCLM.contDiff.comp (lpBump1D.contDiff_littlewoodPaley m.val))

private lemma exists_mihlin_rademacherSymbol1D :
    ∃ A : ℝ≥0, 0 < A ∧ ∀ (T : Finset ℤ) (ε : T → ℤˣ) (k : ℕ), k ≤ 1 →
      ∀ ξ : EuclideanSpace ℝ (Fin 1), ξ ≠ 0 →
        ‖iteratedFDeriv ℝ k (rademacherSymbol1D T ε) ξ‖ ≤ (A : ℝ) / ‖ξ‖ ^ k := by
  obtain ⟨B₀, _, hBD₀⟩ := lpBump1D.exists_norm_iteratedFDeriv_littlewoodPaley_le 0
  obtain ⟨B₁, hB₁, hBD₁⟩ := lpBump1D.exists_norm_iteratedFDeriv_littlewoodPaley_le 1
  let M : ℝ := max 1 (max B₀ (4 * B₁))
  have hMB₀ : B₀ ≤ M := (le_max_left _ _).trans (le_max_right _ _)
  have hMB₁ : 4 * B₁ ≤ M := (le_max_right _ _).trans (le_max_right _ _)
  have hMpos : 0 < 3 * M := by linarith [le_max_left 1 (max B₀ (4 * B₁))]
  let A : ℝ≥0 := ⟨3 * M, hMpos.le⟩
  refine ⟨A, by exact_mod_cast hMpos, fun T ε k hk ξ hξ ↦ ?_⟩
  have hξ_pos : 0 < ‖ξ‖ := norm_pos_iff.2 hξ
  obtain ⟨m₀, hm₀_lo, hm₀_hi⟩ := exists_mem_Ico_zpow hξ_pos one_lt_two
  let term (u : ℤˣ) (m : ℤ) (η : EuclideanSpace ℝ (Fin 1)) : ℂ :=
    ((u : ℤ) : ℂ) * (lpBump1D.littlewoodPaley m η : ℂ)
  have hsum : iteratedFDeriv ℝ k (rademacherSymbol1D T ε) ξ =
      ∑ m : T, iteratedFDeriv ℝ k (term (ε m) m.val) ξ :=
    (show iteratedFDeriv ℝ k (fun η ↦ ∑ m : T, term (ε m) m.val η) ξ = _ from
      iteratedFDeriv_fun_sum_apply fun m _ ↦ (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp
        (lpBump1D.contDiff_littlewoodPaley m.val))).contDiffAt.of_le (mod_cast le_top))
  have hnorm_term (u : ℤˣ) (m : ℤ) :
      ‖iteratedFDeriv ℝ k (term u m) ξ‖ = ‖iteratedFDeriv ℝ k (lpBump1D.littlewoodPaley m) ξ‖ := by
    have heq : term u m = fun η ↦ ((u : ℤ) : ℂ) • (Complex.ofRealCLM ∘
        lpBump1D.littlewoodPaley m) η := by ext η; simp [term, smul_eq_mul]
    rw [heq, iteratedFDeriv_const_smul_apply' ((Complex.ofRealCLM.contDiff.comp
        (lpBump1D.contDiff_littlewoodPaley m)).contDiffAt.of_le (mod_cast le_top)), norm_smul,
      show ‖((u : ℤ) : ℂ)‖ = 1 by rcases Int.units_eq_one_or u with rfl | rfl <;> simp, one_mul,
      show (⇑Complex.ofRealCLM ∘ lpBump1D.littlewoodPaley m) =
        ⇑Complex.ofRealLI ∘ lpBump1D.littlewoodPaley m from rfl]
    exact Complex.ofRealLI.norm_iteratedFDeriv_comp_left
      (lpBump1D.contDiff_littlewoodPaley (n := (⊤ : ℕ∞)) m).contDiffAt (mod_cast le_top)
  have hzero_out (m : ℤ) (hm : m ∉ Finset.Icc (m₀ - 1) (m₀ + 1)) :
      ‖iteratedFDeriv ℝ k (lpBump1D.littlewoodPaley m) ξ‖ = 0 := by
    have hnot : ξ ∉ tsupport (lpBump1D.littlewoodPaley m) := fun hmem ↦ by
      have hsub := lpBump1D.tsupport_littlewoodPaley_subset m hmem
      have h1 : m - 1 < m₀ + 1 := (zpow_lt_zpow_iff_right₀ one_lt_two).1 <| (show (2 : ℝ) ^ (m - 1)
          = (2 : ℝ) ^ (m - 1) * lpBump1D.rIn by simp [lpBump1D]).symm ▸ hsub.1.trans_lt hm₀_hi
      have h2 : m₀ ≤ m + 1 := (zpow_le_zpow_iff_right₀ one_lt_two).1 <|
        hm₀_lo.trans (hsub.2.trans_eq (by simp [lpBump1D, zpow_add_one₀]))
      exact hm (Finset.mem_Icc.2 ⟨by omega, by omega⟩)
    have hit : iteratedFDeriv ℝ k (lpBump1D.littlewoodPaley m) ξ = 0 := by
      rw [(Filter.EventuallyEq.iteratedFDeriv ℝ
        (notMem_tsupport_iff_eventuallyEq.1 hnot) k).eq_of_nhds]
      rcases k with rfl | k; · simp
      · rw [show (0 : EuclideanSpace ℝ (Fin 1) → ℝ) = fun _ ↦ 0 from rfl,
          iteratedFDeriv_const_of_ne (Nat.succ_ne_zero k)]; rfl
    rw [hit, norm_zero]
  have hbd_in (m : ℤ) (hm : m ∈ Finset.Icc (m₀ - 1) (m₀ + 1)) :
      ‖iteratedFDeriv ℝ k (lpBump1D.littlewoodPaley m) ξ‖ ≤ M / ‖ξ‖ ^ k := by
    rw [Finset.mem_Icc] at hm
    rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hk with rfl | rfl
    · simpa only [pow_zero, div_one] using (hBD₀ m ξ).trans (by simpa using hMB₀)
    · have hξ_le : ‖ξ‖ ≤ 4 * (2 : ℝ) ^ m := hm₀_hi.le.trans ((zpow_le_zpow_right₀ one_le_two
        (by omega : m₀ + 1 ≤ m + 2)).trans_eq (by rw [zpow_add₀ two_ne_zero]; norm_num; ring))
      have hinv : B₁ / (2 : ℝ) ^ m ≤ 4 * B₁ / ‖ξ‖ := by
        rw [div_le_div_iff₀ (zpow_pos two_pos _) hξ_pos]; nlinarith [hB₁]
      simpa only [pow_one] using (by simpa using hBD₁ m ξ : _ ≤ B₁ / (2 : ℝ) ^ m).trans
        (hinv.trans (div_le_div_of_nonneg_right hMB₁ hξ_pos.le))
  rw [hsum]
  calc ‖∑ m : T, iteratedFDeriv ℝ k (term (ε m) m.val) ξ‖
      ≤ ∑ m ∈ T, ‖iteratedFDeriv ℝ k (lpBump1D.littlewoodPaley m) ξ‖ :=
        (norm_sum_le _ _).trans_eq <| by
          rw [← Finset.sum_coe_sort T fun m ↦ ‖iteratedFDeriv ℝ k (lpBump1D.littlewoodPaley m) ξ‖]
          exact Finset.sum_congr rfl fun m _ ↦ hnorm_term (ε m) m.val
    _ = ∑ m ∈ T.filter (· ∈ Finset.Icc (m₀ - 1) (m₀ + 1)),
          ‖iteratedFDeriv ℝ k (lpBump1D.littlewoodPaley m) ξ‖ :=
        (Finset.sum_filter_of_ne fun m _ hne ↦ by_contra fun hm ↦ hne (hzero_out m hm)).symm
    _ ≤ ∑ _m ∈ Finset.Icc (m₀ - 1) (m₀ + 1), M / ‖ξ‖ ^ k :=
        (Finset.sum_le_sum fun m hm ↦ hbd_in m (Finset.mem_filter.1 hm).2).trans
          (Finset.sum_le_sum_of_subset_of_nonneg (fun _ hm ↦ (Finset.mem_filter.1 hm).2)
            fun _ _ _ ↦ by positivity)
    _ = (A : ℝ) / ‖ξ‖ ^ k := by
        rw [Finset.sum_const, Int.card_Icc, show m₀ + 1 + 1 - (m₀ - 1) = (3 : ℤ) by omega]
        change (3 : ℕ) • (M / ‖ξ‖ ^ k) = (3 * M) / ‖ξ‖ ^ k; norm_num; ring

private lemma integral_norm_rpow_eq {E : Type*} [NormedAddCommGroup E]
    {f : UnitAddTorus (Fin 1) → E} (hf : Continuous f) {p : ℝ≥0∞} (hp0 : p ≠ 0)
    (hp_top : p ≠ (∞ : ℝ≥0∞)) :
    (∫ x : UnitAddTorus (Fin 1), ‖f x‖ ^ p.toReal) = (eLpNorm f p volume).toReal ^ p.toReal := by
  have hr_pos : 0 < p.toReal := ENNReal.toReal_pos hp0 hp_top
  have hof : ENNReal.ofReal (∫ x : UnitAddTorus (Fin 1), ‖f x‖ ^ p.toReal) =
      eLpNorm f p volume ^ p.toReal := by
    rw [ofReal_integral_eq_lintegral_ofReal (integrable_compact (hf.norm.rpow_const fun _ ↦
        Or.inr hr_pos.le)) (.of_forall fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _),
      eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp_top hf.aestronglyMeasurable, one_div,
      ← ENNReal.rpow_mul, inv_mul_cancel₀ hr_pos.ne', ENNReal.rpow_one]
    exact lintegral_congr fun x ↦ by
      rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hr_pos.le]
  rw [← ENNReal.ofReal_toReal (memLp_compact hf p).eLpNorm_ne_top,
    ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg hr_pos.le] at hof
  exact (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _)
    (Real.rpow_nonneg ENNReal.toReal_nonneg _)).1 hof

private lemma exists_eLpNorm_smoothLP1D_le.{u} {p : ℝ≥0∞} (hp : 1 < p) (hp_top : p ≠ (∞ : ℝ≥0∞)) :
    ∃ C : ℝ≥0, 0 < C ∧ ∀ {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
      [CompleteSpace H] (T : Finset ℤ) (s : Finset (Fin 1 → ℤ)) (c : (Fin 1 → ℤ) → H),
      eLpNorm (fun x : UnitAddTorus (Fin 1) ↦ √(∑ m ∈ T, ‖vectorTrigPoly s (fun k ↦
        (lpBump1D.littlewoodPaley m (WithLp.toLp 2 fun i ↦ (k i : ℝ)) : ℂ) • c k) x‖ ^ 2))
        p volume ≤ (C : ℝ≥0∞) * eLpNorm (vectorTrigPoly s c) p volume := by
  obtain ⟨C₀, hC₀_pos, hC₀⟩ := exists_eLpNorm_vectorTrigPoly_mihlin1D_le_uniform.{u} hp hp_top
  obtain ⟨A, hA_pos, hA⟩ := exists_mihlin_rademacherSymbol1D
  let r : ℝ := p.toReal; have hp0 : p ≠ 0 := (zero_lt_one.trans hp).ne'
  have hr0 : 0 < r := zero_lt_one.trans (by
    simpa [r, ENNReal.toReal_one] using ENNReal.toReal_strict_mono hp_top hp)
  let K : ℝ≥0 := TauCeti.kahaneConst r 2
  refine ⟨K * C₀ * A, mul_pos (mul_pos (TauCeti.kahaneConst_pos r 2) hC₀_pos) hA_pos,
    fun {H} _ _ _ T s c ↦ ?_⟩
  classical
  let P (m : ℤ) : UnitAddTorus (Fin 1) → H := vectorTrigPoly s fun k ↦
    (lpBump1D.littlewoodPaley m (WithLp.toLp 2 fun i ↦ (k i : ℝ)) : ℂ) • c k
  let sqFn : UnitAddTorus (Fin 1) → ℝ := fun x ↦ √(∑ m ∈ T, ‖P m x‖ ^ 2)
  let S (ε : T → ℤˣ) (x : UnitAddTorus (Fin 1)) : H := ∑ m : T, ε m • P m.val x
  have hS_eq (ε : T → ℤˣ) : S ε = vectorTrigPoly s (fun k ↦
      (if k = 0 then 0 else rademacherSymbol1D T ε (WithLp.toLp 2 fun i ↦ (k i : ℝ))) • c k) := by
    ext x
    have hcoeff (k : Fin 1 → ℤ) : (if k = 0 then 0 else rademacherSymbol1D T ε
        (WithLp.toLp 2 fun i ↦ (k i : ℝ))) = rademacherSymbol1D T ε (WithLp.toLp 2 fun i ↦
          (k i : ℝ)) := by
      split_ifs with hk; swap; · rfl
      subst hk; rw [show (WithLp.toLp 2 fun i : Fin 1 ↦ ((0 : Fin 1 → ℤ) i : ℝ)) = 0 by ext; simp,
        rademacherSymbol1D_zero]
    simp_rw [hcoeff, S, P, vectorTrigPoly_apply, rademacherSymbol1D, Finset.sum_smul,
      Finset.smul_sum]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun m _ ↦ ?_
    simp_rw [Units.smul_def, ← Int.cast_smul_eq_zsmul ℂ, smul_smul]; congr 1; ring
  have hS_cont (ε : T → ℤˣ) : Continuous (S ε) := hS_eq ε ▸ continuous_vectorTrigPoly _ _
  have hsq_cont : Continuous sqFn := by
    simpa only [sqFn] using continuous_sqrt_sum_vectorTrigPoly T (fun _ ↦ s)
      (fun m k ↦ (lpBump1D.littlewoodPaley m (WithLp.toLp 2 fun i ↦ (k i : ℝ)) : ℂ) • c k)
  have hP_ne : eLpNorm (vectorTrigPoly s c) p volume ≠ (∞ : ℝ≥0∞) :=
    (memLp_compact (continuous_vectorTrigPoly s c) p).eLpNorm_ne_top
  let E₀ : ℝ := (eLpNorm (vectorTrigPoly s c) p volume).toReal
  have hS_int (ε : T → ℤˣ) : ∫ x : UnitAddTorus (Fin 1), ‖S ε x‖ ^ r ≤ ((C₀ : ℝ) * A * E₀) ^ r := by
    have hmih := (hS_eq ε).symm ▸
      hC₀ (contDiff_rademacherSymbol1D T ε).contDiffOn (fun k hk ξ hξ ↦ hA T ε k hk ξ hξ) s c
    rw [integral_norm_rpow_eq (hS_cont ε) hp0 hp_top]
    exact Real.rpow_le_rpow ENNReal.toReal_nonneg (by
      simpa [E₀, mul_assoc] using ENNReal.toReal_mono (ENNReal.mul_ne_top
        (ENNReal.mul_ne_top ENNReal.coe_ne_top ENNReal.coe_ne_top) hP_ne) hmih) hr0.le
  have hpt (x : UnitAddTorus (Fin 1)) : ‖sqFn x‖ ^ r ≤ (K : ℝ) ^ r * 𝔼 ε : T → ℤˣ, ‖S ε x‖ ^ r := by
    have hsq_eq : sqFn x = TauCeti.rademacherSecondMoment (fun m : T ↦ P m.val x) := by
      rw [TauCeti.rademacherSecondMoment_eq_norm_toLp_two ℂ, PiLp.norm_eq_of_L2]
      exact congrArg Real.sqrt (Finset.sum_coe_sort T fun m ↦ ‖P m x‖ ^ 2).symm
    have hrp := Real.rpow_le_rpow (Real.sqrt_nonneg _) (hsq_eq ▸
      TauCeti.rademacherSecondMoment_le_kahaneConst_mul_rademacherMoment hr0
        (fun m : T ↦ P m.val x)) hr0.le
    rw [Real.mul_rpow (NNReal.coe_nonneg K) (TauCeti.rademacherMoment_nonneg r _),
      TauCeti.rademacherMoment_rpow] at hrp
    simpa only [Real.norm_of_nonneg (Real.sqrt_nonneg _), sqFn] using hrp
  have hint_S (ε : T → ℤˣ) : Integrable (fun x : UnitAddTorus (Fin 1) ↦ ‖S ε x‖ ^ r) volume :=
    integrable_compact ((hS_cont ε).norm.rpow_const fun _ ↦ Or.inr hr0.le)
  have hint_exp : Integrable (fun x : UnitAddTorus (Fin 1) ↦ 𝔼 ε : T → ℤˣ, ‖S ε x‖ ^ r) volume := by
    simp_rw [Finset.expect_eq_sum_div_card, div_eq_inv_mul]
    exact (integrable_finsetSum _ fun ε _ ↦ hint_S ε).const_mul _
  have hint_le : ∫ x : UnitAddTorus (Fin 1), ‖sqFn x‖ ^ r ≤ (((K * C₀ * A : ℝ≥0) : ℝ) * E₀) ^ r :=
    calc ∫ x : UnitAddTorus (Fin 1), ‖sqFn x‖ ^ r
        ≤ (K : ℝ) ^ r * ∫ x : UnitAddTorus (Fin 1), 𝔼 ε : T → ℤˣ, ‖S ε x‖ ^ r :=
          (integral_mono (integrable_compact (hsq_cont.norm.rpow_const fun _ ↦ Or.inr hr0.le))
            (hint_exp.const_mul _) hpt).trans_eq (integral_const_mul _ _)
      _ = (K : ℝ) ^ r * 𝔼 ε : T → ℤˣ, ∫ x : UnitAddTorus (Fin 1), ‖S ε x‖ ^ r := by
          simp_rw [Finset.expect_eq_sum_div_card, div_eq_inv_mul, integral_const_mul]
          rw [integral_finsetSum _ fun ε _ ↦ hint_S ε]
      _ ≤ (K : ℝ) ^ r * 𝔼 _ε : T → ℤˣ, ((C₀ : ℝ) * A * E₀) ^ r := mul_le_mul_of_nonneg_left
          (Finset.expect_le_expect fun ε _ ↦ hS_int ε) (Real.rpow_nonneg (NNReal.coe_nonneg K) _)
      _ = (((K * C₀ * A : ℝ≥0) : ℝ) * E₀) ^ r := by
          rw [Finset.expect_const Finset.univ_nonempty, ← Real.mul_rpow (NNReal.coe_nonneg K)
            (by positivity)]; congr 1; push_cast; ring
  have hsq_real : (eLpNorm sqFn p volume).toReal ≤ ((K * C₀ * A : ℝ≥0) : ℝ) * E₀ :=
    (Real.rpow_le_rpow_iff ENNReal.toReal_nonneg (by positivity) hr0).1
      (by rw [← integral_norm_rpow_eq hsq_cont hp0 hp_top]; exact hint_le)
  rw [← ENNReal.ofReal_toReal (memLp_compact hsq_cont p).eLpNorm_ne_top, ← ENNReal.ofReal_toReal
    hP_ne, ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul (NNReal.coe_nonneg _)]
  exact ENNReal.ofReal_le_ofReal hsq_real

end SmoothLP1D

/-! ### 2. Signed Dyadic Segments and 1D Sharp Littlewood--Paley Equivalence -/

section SignedDyadic

/-- Lower endpoint of the `n`-th signed dyadic segment in `ℤ`: `0` at `n = 0`, `2 ^ (n - 1)` for
`n > 0`, and `-(2 ^ |n| - 1)` for `n < 0`. -/
def signedSegLo (n : ℤ) : ℤ :=
  if n = 0 then 0 else if 0 < n then (2 : ℤ) ^ (n.toNat - 1) else -((2 : ℤ) ^ (-n).toNat - 1)

/-- Definitional unfolding of `signedSegLo`. -/
theorem signedSegLo_def (n : ℤ) : signedSegLo n = if n = 0 then 0
    else if 0 < n then (2 : ℤ) ^ (n.toNat - 1) else -((2 : ℤ) ^ (-n).toNat - 1) := by rfl

/-- Upper endpoint of the `n`-th signed dyadic segment in `ℤ`: `0` at `n = 0`, `2 ^ n - 1` for
`n > 0`, and `-2 ^ (|n| - 1)` for `n < 0`. -/
def signedSegHi (n : ℤ) : ℤ :=
  if n = 0 then 0 else if 0 < n then (2 : ℤ) ^ n.toNat - 1 else -((2 : ℤ) ^ ((-n).toNat - 1))

/-- Definitional unfolding of `signedSegHi`. -/
theorem signedSegHi_def (n : ℤ) : signedSegHi n = if n = 0 then 0
    else if 0 < n then (2 : ℤ) ^ n.toNat - 1 else -((2 : ℤ) ^ ((-n).toNat - 1)) := by rfl

/-- The `n`-th signed dyadic frequency segment `Finset.Icc (signedSegLo n) (signedSegHi n)`. -/
def signedSegIcc (n : ℤ) : Finset ℤ := Finset.Icc (signedSegLo n) (signedSegHi n)

/-- Definitional unfolding of `signedSegIcc`. -/
theorem signedSegIcc_def (n : ℤ) :
    signedSegIcc n = Finset.Icc (signedSegLo n) (signedSegHi n) := by rfl

/-- Membership characterization for `signedSegIcc`. -/
@[simp]
theorem mem_signedSegIcc {n k : ℤ} :
    k ∈ signedSegIcc n ↔ signedSegLo n ≤ k ∧ k ≤ signedSegHi n := by
  rw [signedSegIcc_def, Finset.mem_Icc]

private lemma natAbs_mem_signedSegIcc {n k : ℤ} (hn : n ≠ 0) (hk : k ∈ signedSegIcc n) :
    2 ^ (n.natAbs - 1) ≤ k.natAbs ∧ k.natAbs < 2 ^ n.natAbs ∧
      (0 < n → 0 < k) ∧ (n < 0 → k < 0) := by
  rw [mem_signedSegIcc, signedSegLo_def, signedSegHi_def] at hk
  rcases lt_or_gt_of_ne hn with hneg | hpos
  · have hnlt : ¬ 0 < n := not_lt.2 hneg.le
    simp only [hneg.ne, ↓reduceIte, hnlt] at hk; rw [show (-n).toNat = n.natAbs by omega] at hk
    have hk_neg : k < 0 := lt_of_le_of_lt hk.2 (neg_neg_iff_pos.2 (by positivity))
    have : (k.natAbs : ℤ) = -k := by omega
    exact ⟨by exact_mod_cast (by linarith : (2 : ℤ) ^ (n.natAbs - 1) ≤ (k.natAbs : ℤ)),
      by exact_mod_cast (by linarith : (k.natAbs : ℤ) < (2 : ℤ) ^ n.natAbs),
      fun h ↦ absurd h hnlt, fun _ ↦ hk_neg⟩
  · simp only [hpos.ne', ↓reduceIte, hpos] at hk; rw [show n.toNat = n.natAbs by omega] at hk
    have hk_pos : 0 < k := lt_of_lt_of_le (by positivity) hk.1
    have : (k.natAbs : ℤ) = k := by omega
    exact ⟨by exact_mod_cast (by linarith : (2 : ℤ) ^ (n.natAbs - 1) ≤ (k.natAbs : ℤ)),
      by exact_mod_cast (by linarith : (k.natAbs : ℤ) < (2 : ℤ) ^ n.natAbs),
      fun _ ↦ hk_pos, fun h ↦ absurd h (not_lt.2 hpos.le)⟩

/-- Distinct indices `m ≠ n` yield pairwise disjoint signed dyadic segments `signedSegIcc m` and
`signedSegIcc n`. -/
theorem disjoint_signedSegIcc {m n : ℤ} (h : m ≠ n) :
    Disjoint (signedSegIcc m) (signedSegIcc n) := by
  refine Finset.disjoint_left.2 fun k hkm hkn ↦ ?_
  have hz {b : ℤ} (hb : b ≠ 0) (hk0 : k ∈ signedSegIcc 0) (hkb : k ∈ signedSegIcc b) : False := by
    rw [mem_signedSegIcc, signedSegLo_def, signedSegHi_def] at hk0; simp only [↓reduceIte] at hk0
    have : k = 0 := by omega
    have := (natAbs_mem_signedSegIcc hb hkb).1; have : 0 < 2 ^ (b.natAbs - 1) := by positivity
    omega
  rcases eq_or_ne m 0 with rfl | hm; · exact hz h.symm hkm hkn
  rcases eq_or_ne n 0 with rfl | hn; · exact hz h hkn hkm
  obtain ⟨_, _, hm_pos, hm_neg⟩ := natAbs_mem_signedSegIcc hm hkm
  obtain ⟨_, _, hn_pos, hn_neg⟩ := natAbs_mem_signedSegIcc hn hkn
  have hsame : m.natAbs ≠ n.natAbs := by
    rcases lt_or_gt_of_ne hm with hm' | hm' <;> rcases lt_or_gt_of_ne hn with hn' | hn'
    · omega
    · exact absurd (hm_neg hm') (not_lt.2 (hn_pos hn').le)
    · exact absurd (hn_neg hn') (not_lt.2 (hm_pos hm').le)
    · omega
  rcases lt_or_gt_of_ne hsame with hlt | hlt
  · have := Nat.pow_le_pow_right two_pos (by omega : m.natAbs ≤ n.natAbs - 1); omega
  · have := Nat.pow_le_pow_right two_pos (by omega : n.natAbs ≤ m.natAbs - 1); omega

private lemma sum_littlewoodPaley_signedSegIcc {n k : ℤ} (hn : n ≠ 0) (hk : k ∈ signedSegIcc n) :
    ∑ s' ∈ ({-2, -1, 0} : Finset ℤ), lpBump1D.littlewoodPaley ((n.natAbs : ℤ) + s')
        (WithLp.toLp 2 fun _ : Fin 1 ↦ (k : ℝ)) = 1 := by
  let m₀ : ℤ := n.natAbs; let ξ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 fun _ : Fin 1 ↦ (k : ℝ)
  have hsum_eq : (∑ s' ∈ ({-2, -1, 0} : Finset ℤ), lpBump1D.littlewoodPaley (m₀ + s') ξ) =
      ∑ j ∈ Finset.Ioc (m₀ - 3) m₀, lpBump1D.littlewoodPaley j ξ := by
    have h1 : ({-2, -1, 0} : Finset ℤ).image (m₀ + ·) = Finset.Ioc (m₀ - 3) m₀ := by
      ext j; simp only [Finset.mem_image, Finset.mem_insert, Finset.mem_singleton, Finset.mem_Ioc]
      exact ⟨by rintro ⟨s', rfl | rfl | rfl, rfl⟩ <;> omega, fun hj ↦ ⟨j - m₀, by omega, by omega⟩⟩
    rw [← h1, Finset.sum_image (fun a _ b _ h ↦ add_left_cancel h)]
  rw [hsum_eq, lpBump1D.sum_littlewoodPaley_Ioc (by omega : m₀ - 3 ≤ m₀)]
  obtain ⟨hlo, hhi, -, -⟩ := natAbs_mem_signedSegIcc hn hk
  have hn1 : 1 ≤ n.natAbs := Int.natAbs_pos.2 hn
  have hnorm : ‖ξ‖ = (k.natAbs : ℝ) := by
    rw [PiLp.norm_eq_of_L2]; simp only [ξ, Fin.sum_univ_one, Real.norm_eq_abs, sq_abs,
      Real.sqrt_sq_eq_abs]; rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
  have hloR : (2 : ℝ) ^ (m₀ - 1) ≤ ‖ξ‖ := by
    rw [hnorm, show m₀ - 1 = ((n.natAbs - 1 : ℕ) : ℤ) by dsimp [m₀]; omega, zpow_natCast]
    exact_mod_cast hlo
  have hhiR : ‖ξ‖ ≤ (2 : ℝ) ^ m₀ := by
    rw [hnorm, show m₀ = (n.natAbs : ℤ) from rfl, zpow_natCast]; exact_mod_cast hhi.le
  have h1 : lpBump1D (((2 : ℝ) ^ m₀)⁻¹ • ξ) = 1 := by
    refine lpBump1D.one_of_mem_closedBall (mem_closedBall_zero_iff.2 ?_)
    rw [norm_smul, norm_inv, Real.norm_of_nonneg (zpow_nonneg zero_le_two _), inv_mul_eq_div,
      div_le_iff₀ (zpow_pos two_pos _)]; simpa [lpBump1D] using hhiR
  have h0 : lpBump1D (((2 : ℝ) ^ (m₀ - 3))⁻¹ • ξ) = 0 := by
    refine lpBump1D.zero_of_le_dist ?_
    rw [dist_zero_right, norm_smul, norm_inv, Real.norm_of_nonneg (zpow_nonneg zero_le_two _),
      inv_mul_eq_div, le_div_iff₀ (zpow_pos two_pos _)]
    calc (lpBump1D.rOut : ℝ) * (2 : ℝ) ^ (m₀ - 3) = (2 : ℝ) ^ (m₀ - 2) := by
          simp only [lpBump1D]; rw [show m₀ - 2 = (m₀ - 3) + 1 by omega, zpow_add_one₀ two_ne_zero]
          ring
      _ ≤ (2 : ℝ) ^ (m₀ - 1) := zpow_le_zpow_right₀ one_le_two (by omega)
      _ ≤ ‖ξ‖ := hloR
  rw [h1, h0, sub_zero]

private lemma eLpNorm_sharpDyadicSquare_half_le.{u} {p : ℝ≥0∞} (hp : 1 < p)
    (hp_top : p ≠ (∞ : ℝ≥0∞)) :
    ∃ C : ℝ≥0, 0 < C ∧ ∀ {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
      [CompleteSpace H] (S' : Finset ℤ), (∀ n ∈ S', n ≠ 0) →
      Set.InjOn (fun n : ℤ ↦ (n.natAbs : ℤ)) (S' : Set ℤ) →
      ∀ (s : Finset (Fin 1 → ℤ)) (c : (Fin 1 → ℤ) → H),
      eLpNorm (fun x : UnitAddTorus (Fin 1) ↦ √(∑ n ∈ S',
        ‖vectorTrigPoly (s.filter fun k ↦ k 0 ∈ signedSegIcc n) c x‖ ^ 2)) p volume ≤
      (C : ℝ≥0∞) * eLpNorm (vectorTrigPoly s c) p volume := by
  obtain ⟨C_int, _, hInt⟩ := exists_eLpNorm_vectorTrigPoly_intervalFamily_le.{u, 0} hp hp_top
  obtain ⟨C_smooth, _, hSmooth⟩ := exists_eLpNorm_smoothLP1D_le.{u} hp hp_top
  refine ⟨3 * C_int * C_smooth, by positivity, fun {H} _ _ _ S' hS'0 hS'inj s c ↦ ?_⟩
  let ψ (m : ℤ) (k : Fin 1 → ℤ) : ℂ :=
    (lpBump1D.littlewoodPaley m (WithLp.toLp 2 fun i ↦ (k i : ℝ)) : ℂ)
  let Q (s' n : ℤ) (x : UnitAddTorus (Fin 1)) : H := vectorTrigPoly
    (s.filter fun k ↦ k 0 ∈ signedSegIcc n) (fun k ↦ ψ ((n.natAbs : ℤ) + s') k • c k) x
  let sqQ (s' : ℤ) (x : UnitAddTorus (Fin 1)) : ℝ := √(∑ n ∈ S', ‖Q s' n x‖ ^ 2)
  have hdecomp (n : ℤ) (hn : n ∈ S') (x : UnitAddTorus (Fin 1)) :
      vectorTrigPoly (s.filter fun k ↦ k 0 ∈ signedSegIcc n) c x =
        ∑ s' ∈ ({-2, -1, 0} : Finset ℤ), Q s' n x := by
    simp only [Q, vectorTrigPoly_apply]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have honeC : (∑ s' ∈ ({-2, -1, 0} : Finset ℤ), ψ ((n.natAbs : ℤ) + s') k) = 1 := by
      simpa [ψ, (funext fun i ↦ by fin_cases i; rfl :
          (fun _ : Fin 1 ↦ ((k 0 : ℤ) : ℝ)) = fun i ↦ (k i : ℝ))] using
        congrArg (fun r : ℝ ↦ (r : ℂ))
          (sum_littlewoodPaley_signedSegIcc (hS'0 n hn) (Finset.mem_filter.1 hk).2)
    conv_lhs => rw [← one_smul ℂ (c k), ← honeC, Finset.sum_smul]
    rw [Finset.smul_sum]
  have hpt (x : UnitAddTorus (Fin 1)) :
      √(∑ n ∈ S', ‖vectorTrigPoly (s.filter fun k ↦ k 0 ∈ signedSegIcc n) c x‖ ^ 2) ≤
        ∑ s' ∈ ({-2, -1, 0} : Finset ℤ), sqQ s' x := by
    let v : PiLp 2 (fun _ : S' ↦ H) :=
      WithLp.toLp 2 fun n : S' ↦ vectorTrigPoly (s.filter fun k ↦ k 0 ∈ signedSegIcc n.val) c x
    let w (s' : ℤ) : PiLp 2 (fun _ : S' ↦ H) := WithLp.toLp 2 fun n : S' ↦ Q s' n.val x
    have hv_eq : v = ∑ s' ∈ ({-2, -1, 0} : Finset ℤ), w s' := by
      ext n; simp only [v, w, Finset.sum_apply, WithLp.ofLp_sum]; exact hdecomp n.val n.property x
    have hv_norm : ‖v‖ = √(∑ n ∈ S',
        ‖vectorTrigPoly (s.filter fun k ↦ k 0 ∈ signedSegIcc n) c x‖ ^ 2) := by
      rw [PiLp.norm_eq_of_L2]; exact congrArg Real.sqrt (Finset.sum_coe_sort S' fun n ↦
        ‖vectorTrigPoly (s.filter fun k ↦ k 0 ∈ signedSegIcc n) c x‖ ^ 2)
    rw [← hv_norm, hv_eq]; refine (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun s' _ ↦ ?_)
    rw [PiLp.norm_eq_of_L2]
    exact congrArg Real.sqrt (Finset.sum_coe_sort S' fun n ↦ ‖Q s' n x‖ ^ 2)
  have hstep1 : eLpNorm (fun x : UnitAddTorus (Fin 1) ↦ √(∑ n ∈ S',
      ‖vectorTrigPoly (s.filter fun k ↦ k 0 ∈ signedSegIcc n) c x‖ ^ 2)) p volume ≤
      ∑ s' ∈ ({-2, -1, 0} : Finset ℤ), eLpNorm (sqQ s') p volume :=
    (eLpNorm_mono_real (continuous_sqrt_sum_vectorTrigPoly S' _ _).aestronglyMeasurable fun x ↦ by
      simpa [Finset.sum_apply, Real.norm_of_nonneg (Real.sqrt_nonneg _)] using hpt x).trans
      (eLpNorm_sum_le hp.le)
  have hterm (s' : ℤ) : eLpNorm (sqQ s') p volume ≤
      (C_int : ℝ≥0∞) * (C_smooth : ℝ≥0∞) * eLpNorm (vectorTrigPoly s c) p volume := by
    have hq_eq : sqQ s' = fun x ↦ √(∑ n ∈ S', ‖vectorTrigPoly (s.filter fun k ↦ signedSegLo n ≤
        k 0 ∧ k 0 ≤ signedSegHi n) (fun k ↦ ψ ((n.natAbs : ℤ) + s') k • c k) x‖ ^ 2) := by
      ext x; simp only [sqQ, Q, mem_signedSegIcc]
    have h1 := hq_eq ▸ hInt S' signedSegLo signedSegHi (fun _ ↦ s)
      (fun n k ↦ ψ ((n.natAbs : ℤ) + s') k • c k)
    let T := S'.image fun n : ℤ ↦ (n.natAbs : ℤ) + s'
    have hsum_img (x : UnitAddTorus (Fin 1)) :
        (∑ n ∈ S', ‖vectorTrigPoly s (fun k ↦ ψ ((n.natAbs : ℤ) + s') k • c k) x‖ ^ 2) =
          ∑ m ∈ T, ‖vectorTrigPoly s (fun k ↦ ψ m k • c k) x‖ ^ 2 :=
      (Finset.sum_image (f := fun m ↦ ‖vectorTrigPoly s (fun k ↦ ψ m k • c k) x‖ ^ 2)
        fun a ha b hb h ↦ hS'inj ha hb (add_right_cancel h)).symm
    simp_rw [hsum_img] at h1
    exact h1.trans ((mul_le_mul_right (hSmooth T s c) _).trans_eq (mul_assoc _ _ _).symm)
  refine hstep1.trans ((Finset.sum_le_sum fun s' _ ↦ hterm s').trans_eq ?_)
  rw [Finset.sum_const, show ({-2, -1, 0} : Finset ℤ).card = 3 by decide, nsmul_eq_mul]
  push_cast; ring

/-- **Forward 1D sharp Littlewood--Paley inequality**: for $1 < p < \infty$, there exists a
constant $C = C(p) > 0$ independent of the complex Hilbert space `H : Type u` such that the signed
dyadic square-function of any $H$-valued finite trigonometric polynomial on $\mathbb{T}^1$ is
bounded in $L^p(\mathbb{T}^1)$ by `C` times its $L^p(\mathbb{T}^1; H)$ norm. -/
theorem exists_eLpNorm_sharpDyadicSquare_1D_le.{u} {p : ℝ≥0∞} (hp : 1 < p)
    (hp_top : p ≠ (∞ : ℝ≥0∞)) :
    ∃ C : ℝ≥0, 0 < C ∧ ∀ {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
      [CompleteSpace H] (S : Finset ℤ) (s : Finset (Fin 1 → ℤ)) (c : (Fin 1 → ℤ) → H),
      eLpNorm (fun x : UnitAddTorus (Fin 1) ↦ √(∑ n ∈ S,
        ‖vectorTrigPoly (s.filter fun k ↦ k 0 ∈ signedSegIcc n) c x‖ ^ 2)) p volume ≤
      (C : ℝ≥0∞) * eLpNorm (vectorTrigPoly s c) p volume := by
  obtain ⟨C_h, _, hHalf⟩ := eLpNorm_sharpDyadicSquare_half_le.{u} hp hp_top
  refine ⟨1 + 2 * C_h, by positivity, fun {H} _ _ _ S s c ↦ ?_⟩
  let P (n : ℤ) : UnitAddTorus (Fin 1) → H :=
    vectorTrigPoly (s.filter fun k ↦ k 0 ∈ signedSegIcc n) c
  let S₀ := S.filter (· = 0); let S_pos := S.filter (0 < ·); let S_neg := S.filter (· < 0)
  have hsqrt_le (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) : √(a + b) ≤ √a + √b :=
    Real.sqrt_le_iff.2 ⟨by positivity, by
      nlinarith [Real.sq_sqrt ha, Real.sq_sqrt hb, Real.sqrt_nonneg a, Real.sqrt_nonneg b]⟩
  have hpt (x : UnitAddTorus (Fin 1)) : √(∑ n ∈ S, ‖P n x‖ ^ 2) ≤
      √(∑ n ∈ S₀, ‖P n x‖ ^ 2) + √(∑ n ∈ S_pos, ‖P n x‖ ^ 2) + √(∑ n ∈ S_neg, ‖P n x‖ ^ 2) := by
    have hpart : ∑ n ∈ S, ‖P n x‖ ^ 2 =
        (∑ n ∈ S₀, ‖P n x‖ ^ 2) + (∑ n ∈ S_pos, ‖P n x‖ ^ 2) + (∑ n ∈ S_neg, ‖P n x‖ ^ 2) := by
      rw [← Finset.sum_filter_add_sum_filter_not S (· = 0) (fun n ↦ ‖P n x‖ ^ 2),
        ← Finset.sum_filter_add_sum_filter_not (S.filter (· ≠ 0)) (0 < ·) (fun n ↦ ‖P n x‖ ^ 2),
        show (S.filter (· ≠ 0)).filter (0 < ·) = S_pos by
          ext n; simp only [S_pos, Finset.mem_filter]
          exact ⟨fun ⟨⟨hS, _⟩, h⟩ ↦ ⟨hS, h⟩, fun ⟨hS, h⟩ ↦ ⟨⟨hS, h.ne'⟩, h⟩⟩,
        show (S.filter (· ≠ 0)).filter (fun n ↦ ¬ 0 < n) = S_neg by
          ext n; simp only [S_neg, Finset.mem_filter]
          exact ⟨fun ⟨⟨hS, hne⟩, hnl⟩ ↦ ⟨hS, lt_of_le_of_ne (not_lt.1 hnl) hne⟩,
            fun ⟨hS, h⟩ ↦ ⟨⟨hS, h.ne⟩, not_lt.2 h.le⟩⟩, ← add_assoc]
    rw [hpart]; refine (hsqrt_le _ _ (by positivity) (by positivity)).trans ?_
    gcongr; exact hsqrt_le _ _ (by positivity) (by positivity)
  have hstep_tri : eLpNorm (fun x : UnitAddTorus (Fin 1) ↦ √(∑ n ∈ S, ‖P n x‖ ^ 2)) p volume ≤
      eLpNorm (fun x : UnitAddTorus (Fin 1) ↦ √(∑ n ∈ S₀, ‖P n x‖ ^ 2)) p volume +
        eLpNorm (fun x : UnitAddTorus (Fin 1) ↦ √(∑ n ∈ S_pos, ‖P n x‖ ^ 2)) p volume +
        eLpNorm (fun x : UnitAddTorus (Fin 1) ↦ √(∑ n ∈ S_neg, ‖P n x‖ ^ 2)) p volume :=
    (eLpNorm_mono_real (continuous_sqrt_sum_vectorTrigPoly S _ _).aestronglyMeasurable fun x ↦ by
      simpa only [P, Pi.add_apply, Real.norm_of_nonneg (Real.sqrt_nonneg _)] using hpt x).trans
      ((eLpNorm_add_le hp.le).trans (add_le_add (eLpNorm_add_le hp.le) le_rfl))
  have hS₀_bd : eLpNorm (fun x : UnitAddTorus (Fin 1) ↦ √(∑ n ∈ S₀, ‖P n x‖ ^ 2)) p volume ≤
      eLpNorm (vectorTrigPoly s c) p volume := by
    have hcoeff0 : ‖mFourierCoeff (vectorTrigPoly s c) 0‖ₑ ≤
      eLpNorm (vectorTrigPoly s c) p volume := by
      rw [TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume]
      refine (eNorm_integral_le_lintegral_eNorm _).trans ?_
      rw [show (∫⁻ z : UnitAddTorus (Fin 1), ‖mFourier (-0) z • vectorTrigPoly s c z‖ₑ) =
          eLpNorm (vectorTrigPoly s c) 1 volume by
        rw [eLpNorm_one_eq_lintegral_eNorm (continuous_vectorTrigPoly s c).aestronglyMeasurable]
        exact lintegral_congr fun z ↦ by rw [neg_zero, mFourier_zero, one_apply,
          one_smul]]
      simpa [MeasureTheory.measure_univ] using eLpNorm_le_eLpNorm_mul_rpow_measure_univ hp.le
        (continuous_vectorTrigPoly s c).aestronglyMeasurable (μ := volume)
    have hpt0 (x : UnitAddTorus (Fin 1)) :
        √(∑ n ∈ S₀, ‖P n x‖ ^ 2) ≤ ‖mFourierCoeff (vectorTrigPoly s c) 0‖ := by
      by_cases h0 : (0 : ℤ) ∈ S
      · have hS₀_eq : S₀ = {0} := by
          ext n; simp only [S₀, Finset.mem_filter, Finset.mem_singleton]
          exact ⟨fun h ↦ h.2, fun h ↦ ⟨h ▸ h0, h⟩⟩
        have hs0 : (s.filter fun k ↦ k 0 ∈ signedSegIcc 0) = s.filter (· = 0) := by
          ext k; simp only [Finset.mem_filter, mem_signedSegIcc, signedSegLo_def,
            signedSegHi_def, ↓reduceIte]
          refine ⟨fun ⟨hk, hle, hge⟩ ↦ ⟨hk, funext fun i ↦ by
            fin_cases i; exact le_antisymm hge hle⟩, fun ⟨hk, h⟩ ↦ ⟨hk, by simp [h], by simp [h]⟩⟩
        rw [hS₀_eq, Finset.sum_singleton, Real.sqrt_sq (norm_nonneg _)]; dsimp only [P]
        rw [hs0, mFourierCoeff_vectorTrigPoly, vectorTrigPoly_apply, Finset.sum_filter]
        simp [Finset.sum_ite_eq', mFourier_zero]
      · have hS₀_eq : S₀ = ∅ := Finset.filter_eq_empty_iff.2 fun n hn hne ↦ h0 (hne ▸ hn)
        simp [hS₀_eq]
    have hbd₀ : eLpNorm (fun x : UnitAddTorus (Fin 1) ↦ √(∑ n ∈ S₀, ‖P n x‖ ^ 2)) p volume ≤
        eLpNorm (fun _ : UnitAddTorus (Fin 1) ↦ ‖mFourierCoeff (vectorTrigPoly s c) 0‖) p volume :=
      eLpNorm_mono_real (continuous_sqrt_sum_vectorTrigPoly S₀ _ _).aestronglyMeasurable fun x ↦ by
        simpa only [P, Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.norm_of_nonneg
          (norm_nonneg _)] using hpt0 x
    refine hbd₀.trans (le_trans (le_of_eq ?_) hcoeff0)
    rw [eLpNorm_const' _ (zero_lt_one.trans hp).ne' hp_top, MeasureTheory.measure_univ,
      ENNReal.one_rpow, mul_one, ← ofReal_norm, Real.norm_of_nonneg (norm_nonneg _), ofReal_norm]
  have hS_pos_bd := hHalf S_pos (fun _ hn ↦ (Finset.mem_filter.1 hn).2.ne') (fun _ ha _ hb h ↦ by
    have := (Finset.mem_filter.1 ha).2; have := (Finset.mem_filter.1 hb).2
    have := Int.ofNat.inj h; omega) s c
  have hS_neg_bd := hHalf S_neg (fun _ hn ↦ (Finset.mem_filter.1 hn).2.ne) (fun _ ha _ hb h ↦ by
    have := (Finset.mem_filter.1 ha).2; have := (Finset.mem_filter.1 hb).2
    have := Int.ofNat.inj h; omega) s c
  refine hstep_tri.trans ((add_le_add (add_le_add hS₀_bd hS_pos_bd) hS_neg_bd).trans_eq ?_)
  push_cast; ring

/-- **Reverse 1D sharp Littlewood--Paley inequality**: for $1 < q < \infty$, there exists a
constant $C = C(q) > 0$ independent of the complex Hilbert space `H : Type u` such that the
$L^q(\mathbb{T}^1; H)$ norm of any finite sum of signed dyadic frequency projections is bounded by
`C` times its signed dyadic square-function $L^q(\mathbb{T}^1)$ norm. -/
theorem exists_eLpNorm_le_sharpDyadicSquare_1D.{u} {q : ℝ≥0∞} (hq : 1 < q)
    (hq_top : q ≠ (∞ : ℝ≥0∞)) :
    ∃ C : ℝ≥0, 0 < C ∧ ∀ {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
      [CompleteSpace H] (S : Finset ℤ) (s : Finset (Fin 1 → ℤ)) (c : (Fin 1 → ℤ) → H),
      eLpNorm (fun x : UnitAddTorus (Fin 1) ↦
        ∑ n ∈ S, vectorTrigPoly (s.filter fun k ↦ k 0 ∈ signedSegIcc n) c x) q volume ≤
      (C : ℝ≥0∞) * eLpNorm (fun x : UnitAddTorus (Fin 1) ↦ √(∑ n ∈ S,
        ‖vectorTrigPoly (s.filter fun k ↦ k 0 ∈ signedSegIcc n) c x‖ ^ 2)) q volume := by
  let q' : ℝ≥0∞ := ENNReal.conjExponent q
  have hqq' : q.HolderConjugate q' := ENNReal.HolderConjugate.conjExponent hq.le
  have hq'_top : q' ≠ (∞ : ℝ≥0∞) := (ENNReal.HolderConjugate.ne_top_iff_ne_one q' q).2 hq.ne'
  have hq'_gt : 1 < q' := lt_of_le_of_ne (ENNReal.HolderConjugate.one_le q' q)
    fun h ↦ hq_top ((ENNReal.HolderConjugate.eq_top_iff_eq_one q q').2 h.symm)
  have : Fact (1 ≤ q') := ⟨ENNReal.HolderConjugate.one_le q' q⟩
  obtain ⟨C, hC_pos, hC⟩ := exists_eLpNorm_sharpDyadicSquare_1D_le.{u} hq'_gt hq'_top
  refine ⟨C, hC_pos, fun {H} _ _ _ S s c ↦ ?_⟩
  let P (n : ℤ) : UnitAddTorus (Fin 1) → H :=
    vectorTrigPoly (s.filter fun k ↦ k 0 ∈ signedSegIcc n) c
  let h : UnitAddTorus (Fin 1) → H := fun x ↦ ∑ n ∈ S, P n x
  let SQ : UnitAddTorus (Fin 1) → ℝ := fun x ↦ √(∑ n ∈ S, ‖P n x‖ ^ 2)
  have hh_cont : Continuous h := continuous_sum_vectorTrigPoly S _ _
  have hh_memLp : MemLp h q volume := memLp_compact hh_cont q
  have hSQ_cont : Continuous SQ := continuous_sqrt_sum_vectorTrigPoly S _ _
  have hSQ_memLp : MemLp SQ q volume := memLp_compact hSQ_cont q
  refine hh_memLp.eLpNorm_le_of_forall_enorm_integral_inner_le_of_ne_top (𝕜 := ℂ) (q' := q')
    hq_top fun g _ ↦ ?_
  have htrig (s₂ : Finset (Fin 1 → ℤ)) (c₂ : (Fin 1 → ℤ) → H) :
      ‖∫ x : UnitAddTorus (Fin 1), ⟪h x, vectorTrigPoly s₂ c₂ x⟫_ℂ‖ₑ ≤
        (C : ℝ≥0∞) * eLpNorm SQ q volume * eLpNorm (vectorTrigPoly s₂ c₂) q' volume := by
    let Q (n : ℤ) : UnitAddTorus (Fin 1) → H :=
      vectorTrigPoly (s₂.filter fun k ↦ k 0 ∈ signedSegIcc n) c₂
    let SQ₂ : UnitAddTorus (Fin 1) → ℝ := fun x ↦ √(∑ n ∈ S, ‖Q n x‖ ^ 2)
    have hint_P (s' : Finset (Fin 1 → ℤ)) (c' : (Fin 1 → ℤ) → H) (n : ℤ) :
        Integrable (fun x : UnitAddTorus (Fin 1) ↦ ⟪P n x, vectorTrigPoly s' c' x⟫_ℂ) volume :=
      integrable_compact ((continuous_vectorTrigPoly _ _).inner (continuous_vectorTrigPoly _ _))
    have hinner_eq (n : ℤ) : (∫ x : UnitAddTorus (Fin 1), ⟪P n x, vectorTrigPoly s₂ c₂ x⟫_ℂ) =
        ∫ x : UnitAddTorus (Fin 1), ⟪P n x, Q n x⟫_ℂ := by
      rw [integral_vectorTrigPoly_inner, integral_vectorTrigPoly_inner]
      exact Finset.sum_congr (by ext k; simp only [Finset.mem_inter, Finset.mem_filter]; tauto)
        fun _ _ ↦ rfl
    have hint_eq : (∫ x : UnitAddTorus (Fin 1), ⟪h x, vectorTrigPoly s₂ c₂ x⟫_ℂ) =
        ∫ x : UnitAddTorus (Fin 1), ∑ n ∈ S, ⟪P n x, Q n x⟫_ℂ := by
      rw [show (fun x ↦ ⟪h x, vectorTrigPoly s₂ c₂ x⟫_ℂ) =
            fun x ↦ ∑ n ∈ S, ⟪P n x, vectorTrigPoly s₂ c₂ x⟫_ℂ by ext x; simp only [h, sum_inner],
        integral_finsetSum S fun n _ ↦ hint_P s₂ c₂ n]
      simp_rw [hinner_eq]; exact (integral_finsetSum S fun n _ ↦ hint_P _ c₂ n).symm
    have hpt (x : UnitAddTorus (Fin 1)) : ‖∑ n ∈ S, ⟪P n x, Q n x⟫_ℂ‖ ≤ SQ x * SQ₂ x :=
      (((norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ ↦ norm_inner_le_norm _ _)).trans_eq
        (Real.sqrt_sq (Finset.sum_nonneg fun _ _ ↦ by positivity)).symm).trans <|
        (Real.sqrt_le_sqrt (Finset.sum_mul_sq_le_sq_mul_sq _ _ _)).trans_eq
          (Real.sqrt_mul (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) _)
    calc ‖∫ x : UnitAddTorus (Fin 1), ⟪h x, vectorTrigPoly s₂ c₂ x⟫_ℂ‖ₑ
        = ‖∫ x : UnitAddTorus (Fin 1), ∑ n ∈ S, ⟪P n x, Q n x⟫_ℂ‖ₑ := by rw [hint_eq]
      _ ≤ ∫⁻ x : UnitAddTorus (Fin 1), ‖∑ n ∈ S, ⟪P n x, Q n x⟫_ℂ‖ₑ :=
          eNorm_integral_le_lintegral_eNorm _
      _ ≤ eLpNorm (fun x ↦ SQ x * SQ₂ x) 1 volume := by
          rw [eLpNorm_one_eq_lintegral_eNorm (f := fun x ↦ SQ x * SQ₂ x)
            (hSQ_cont.mul (continuous_sqrt_sum_vectorTrigPoly S _ _)).aestronglyMeasurable]
          exact lintegral_mono fun x ↦ by rw [← ofReal_norm, ← ofReal_norm,
            Real.norm_of_nonneg (by positivity)]; exact ENNReal.ofReal_le_ofReal (hpt x)
      _ ≤ eLpNorm SQ q volume * eLpNorm SQ₂ q' volume := by
          simpa using eLpNorm_le_eLpNorm_mul_eLpNorm_of_norm_of_pos (fun a b : ℝ ↦ a * b) 1
            continuous_mul (Eventually.of_forall fun x ↦ by simp [Real.norm_eq_abs])
            zero_lt_one (μ := volume)
      _ ≤ eLpNorm SQ q volume * ((C : ℝ≥0∞) * eLpNorm (vectorTrigPoly s₂ c₂) q' volume) := by
          gcongr; exact hC S s₂ c₂
      _ = (C : ℝ≥0∞) * eLpNorm SQ q volume * eLpNorm (vectorTrigPoly s₂ c₂) q' volume := by
          rw [mul_left_comm, mul_assoc]
  have hg_mem : MemLp g q' volume := (g.memLp_top volume).mono_exponent le_top
  let glp : Lp H q' volume := hg_mem.toLp g
  have hbound (δ : ℝ) (hδ : 0 < δ) : ‖∫ x : UnitAddTorus (Fin 1), ⟪h x, g x⟫_ℂ‖ₑ ≤
      ((C : ℝ≥0∞) * eLpNorm SQ q volume) * (eLpNorm g q' volume + ENNReal.ofReal δ) +
        eLpNorm h q volume * ENNReal.ofReal δ := by
    obtain ⟨_, ⟨s₂, c₂, rfl⟩, hQ_dist⟩ := Metric.mem_closure_iff.1
      ((dense_vectorTrigPoly_lp (d := 1) (H := H) hq'_top).closure_eq ▸ Set.mem_univ glp) δ hδ
    let Q₀ := vectorTrigPoly s₂ c₂
    let Qcont : C(UnitAddTorus (Fin 1), H) := ⟨Q₀, continuous_vectorTrigPoly s₂ c₂⟩
    have hQ₀_mem : MemLp Q₀ q' volume := memLp_compact (continuous_vectorTrigPoly s₂ c₂) q'
    have hdiff_ae : ((glp - ContinuousMap.toLp q' volume ℂ Qcont : Lp H q' volume) :
        UnitAddTorus (Fin 1) → H) =ᵐ[volume] fun x ↦ g x - Q₀ x := by
      filter_upwards [Lp.coeFn_sub glp (ContinuousMap.toLp q' volume ℂ Qcont), hg_mem.coeFn_toLp,
        ContinuousMap.coeFn_toLp (p := q') (𝕜 := ℂ) volume Qcont] with x h1 h2 h3
      rw [h1, Pi.sub_apply, h2, h3]; rfl
    have hdiff_eLp : eLpNorm (fun x ↦ g x - Q₀ x) q' volume ≤ ENNReal.ofReal δ := by
      rw [← eLpNorm_congr_ae hdiff_ae, ← Lp.eNorm_def, ← ofReal_norm]
      exact ENNReal.ofReal_le_ofReal (by simpa [Qcont, dist_eq_norm] using hQ_dist.le)
    have hQ_eLp : eLpNorm Q₀ q' volume ≤ eLpNorm g q' volume + ENNReal.ofReal δ := by
      rw [show Q₀ = (g : UnitAddTorus (Fin 1) → H) - fun x ↦ g x - Q₀ x by ext x; simp]
      exact (eLpNorm_sub_le (Fact.out : 1 ≤ q')).trans (add_le_add le_rfl hdiff_eLp)
    have hsplit : ∫ x : UnitAddTorus (Fin 1), ⟪h x, g x⟫_ℂ = (∫ x : UnitAddTorus (Fin 1),
        ⟪h x, Q₀ x⟫_ℂ) + ∫ x : UnitAddTorus (Fin 1), ⟪h x, g x - Q₀ x⟫_ℂ := by
      rw [← integral_add (integrable_compact (hh_cont.inner (continuous_vectorTrigPoly s₂ c₂)))
        ((hh_memLp.norm.integrable_mul (hg_mem.sub hQ₀_mem).norm).mono'
          (hh_memLp.aestronglyMeasurable.inner (hg_mem.sub hQ₀_mem).aestronglyMeasurable)
          (Eventually.of_forall fun x ↦ norm_inner_le_norm _ _))]
      exact integral_congr_ae (Eventually.of_forall fun x ↦ by simp [inner_sub_right])
    rw [hsplit]
    exact (eNorm_add_le _ _).trans (add_le_add ((htrig s₂ c₂).trans (mul_le_mul_right hQ_eLp _))
      ((TauCeti.enorm_integral_inner_le (p := q) (q := q')).trans
        (mul_le_mul_right hdiff_eLp _)))
  have hδ0 : Tendsto ENNReal.ofReal (𝓝[>] 0) (𝓝 0) := by
    simpa [ENNReal.ofReal_zero] using (ENNReal.continuous_ofReal.tendsto 0).mono_left
      nhdsWithin_le_nhds
  have hRHS_tendsto : Tendsto (fun δ : ℝ ↦ ((C : ℝ≥0∞) * eLpNorm SQ q volume) *
      (eLpNorm g q' volume + ENNReal.ofReal δ) + eLpNorm h q volume * ENNReal.ofReal δ) (𝓝[>] 0)
      (𝓝 (((C : ℝ≥0∞) * eLpNorm SQ q volume) * eLpNorm g q' volume)) := by
    have h2 := ENNReal.Tendsto.mul (tendsto_const_nhds (x := (C : ℝ≥0∞) * eLpNorm SQ q volume))
      (Or.inr (by simpa using hg_mem.eLpNorm_ne_top))
      (by simpa using (tendsto_const_nhds (x := eLpNorm g q' volume)).add hδ0)
      (Or.inr (ENNReal.mul_ne_top ENNReal.coe_ne_top hSQ_memLp.eLpNorm_ne_top))
    have h3 := ENNReal.Tendsto.mul (tendsto_const_nhds (x := eLpNorm h q volume))
      (Or.inr ENNReal.zero_ne_top) hδ0 (Or.inr hh_memLp.eLpNorm_ne_top)
    simpa using h2.add h3
  exact ge_of_tendsto hRHS_tendsto (eventually_nhdsWithin_of_forall hbound)

end SignedDyadic

end UnitAddTorus
