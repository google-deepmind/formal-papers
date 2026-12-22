module

public import PaperLib.Probability.Concentration.MomentMcDiarmid

import PaperLib.Probability.Concentration.DyadicBlockMoment
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Normed.Lp.MeasurableSpace
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
import TauCeti.MeasureTheory.Integral.Pi

/-!
# Moment Bounds for Sums of Conditionally Mean-Zero Bounded-Difference Functions

This module proves the Bousquet--Klochkov--Zhivotovskiy (COLT 2020, Theorem 4) $L^q$-moment
inequality ($q \ge 2$) for sums $\sum_{i=1}^n g_i(Z)$ of real-valued functions on independent
coordinates $Z = (Z_1, \dots, Z_n) \sim \bigotimes_{i=1}^n \mu_i$ such that each $g_i$ has
conditional mean zero given $Z_{-i}$ and bounded differences $\beta$ with respect to every other
coordinate $j \ne i$.

## Main declarations

* `ProbabilityTheory.moment_sum_condMeanZero_boundedDiff_of_topBound`: sharpened
  Bousquet--Klochkov--Zhivotovskiy $L^q$ ($q \ge 2$) moment bound separating a coarse uniform
  integrability envelope `B` from the refined top-level conditional expectation bound
  `|∫ z, g i (Function.update z i w) ∂(Measure.pi μ)| ≤ Mtop`:
  `‖∑ i, g i‖_{L^q} ≤ 2 ^ (1 / q) * √(2 * bblmKappa * q * n) * (2 * Mtop) +`
  `32 * bblmKappa * q * n * β * Nat.clog 2 (max n 2)`.
* `ProbabilityTheory.moment_sum_condMeanZero_boundedDiff`: uniform-envelope specialization when
  `|g i z| ≤ M` pointwise.
* `ProbabilityTheory.moment_sum_condMeanZero_boundedDiff_self`: simplified leading-constant
  corollary bounding `2 ^ (1 / q) * √(2 * bblmKappa * q * n) * (2 * M)` by
  `4 * √(bblmKappa * q * n) * M`.
* `ProbabilityTheory.exists_nontrivial_condMeanZero_boundedDiff_witness`: `[Nontrivial]` product
  Rademacher witness with strictly positive $L^q$ moments for all `q ≥ 2`.
* `ProbabilityTheory.not_forall_moment_sum_condMeanZero_boundedDiff_without_log`: sharpness
  counterexample showing the `√(q * n) * M` / scaling term cannot be omitted in favor of
  `C * (q * n * β)` uniformly in `n`.

## References

* Nikita Puchkin, Nikita Zhivotovskiy, *Exploring Local Norms in Exp-concave Statistical
  Learning*, arXiv:2302.10726 (2023) (source licensed under CC BY 4.0).
-/

public section

open Filter MeasureTheory Set
open scoped BigOperators ENNReal NNReal Topology

namespace ProbabilityTheory

/-! ### 1. Elementary Moment and Block-Expectation Helpers -/

private lemma two_rpow_one_div_le_sqrt_two {q : ℝ} (hq : 2 ≤ q) :
    (2 : ℝ) ^ (1 / q) ≤ Real.sqrt 2 := by
  rw [Real.sqrt_eq_rpow]
  exact Real.rpow_le_rpow_of_exponent_le one_le_two (one_div_le_one_div_of_le two_pos hq)


private lemma triangle_eLpNorm_finset_sum {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] (s : Finset ι) {f : ι → Ω → ℝ}
    (hf : ∀ i ∈ s, Measurable (f i)) {M : ℝ} (hM : 0 ≤ M) (hbdd : ∀ i ∈ s, ∀ ω, |f i ω| ≤ M)
    {q : ℝ} (hq : 1 ≤ q) :
    (∫ ω, |∑ i ∈ s, f i ω| ^ q ∂μ) ^ (1 / q) ≤
      ∑ i ∈ s, (∫ ω, |f i ω| ^ q ∂μ) ^ (1 / q) := by
  classical
  have hq0 : 0 < q := by linarith
  have hmem : ∀ i ∈ s, MemLp (f i) (ENNReal.ofReal q) μ := fun i hi ↦
    MemLp.of_bound (hf i hi).aestronglyMeasurable M (ae_of_all _ fun ω ↦ hbdd i hi ω)
  have htri : eLpNorm (∑ i ∈ s, f i) (ENNReal.ofReal q) μ ≤
      ∑ i ∈ s, eLpNorm (f i) (ENNReal.ofReal q) μ :=
    eLpNorm_sum_le (s := s) (f := f)
      (by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hq)
  have hconv : ∀ (g : Ω → ℝ), Measurable g → (∃ B, 0 ≤ B ∧ ∀ ω, |g ω| ≤ B) →
      (eLpNorm g (ENNReal.ofReal q) μ).toReal = (∫ ω, |g ω| ^ q ∂μ) ^ (1 / q) := by
    intro g hg ⟨B, _, hgb⟩
    have hg_mem : MemLp g (ENNReal.ofReal q) μ :=
      MemLp.of_bound hg.aestronglyMeasurable B (ae_of_all _ fun ω ↦ hgb ω)
    rw [hg_mem.eLpNorm_eq_integral_rpow_norm
      (ENNReal.ofReal_ne_zero_iff.mpr hq0) ENNReal.ofReal_ne_top]
    simp only [ENNReal.toReal_ofReal hq0.le, Real.norm_eq_abs, one_div]
    exact ENNReal.toReal_ofReal (Real.rpow_nonneg
      (integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) q) _)
  have hsum_meas : Measurable (∑ i ∈ s, f i) := by
    convert Finset.measurable_sum s hf using 1
    ext ω; simp
  have hsum_bdd : ∃ B, 0 ≤ B ∧ ∀ ω, |(∑ i ∈ s, f i) ω| ≤ B := by
    refine ⟨(s.card : ℝ) * M, by positivity, fun ω ↦ ?_⟩
    rw [Finset.sum_apply]
    exact (Finset.abs_sum_le_sum_abs _ _).trans <|
      (Finset.sum_le_sum fun i hi ↦ hbdd i hi ω).trans (by simp)
  have hle_toReal : (eLpNorm (∑ i ∈ s, f i) (ENNReal.ofReal q) μ).toReal ≤
      ∑ i ∈ s, (eLpNorm (f i) (ENNReal.ofReal q) μ).toReal := by
    rw [← ENNReal.toReal_sum (fun i hi ↦ (hmem i hi).eLpNorm_ne_top)]
    exact ENNReal.toReal_mono
      (ENNReal.sum_ne_top.mpr fun i hi ↦ (hmem i hi).eLpNorm_ne_top) htri
  rw [hconv _ hsum_meas hsum_bdd] at hle_toReal
  have hrew_sum : (∑ i ∈ s, (eLpNorm (f i) (ENNReal.ofReal q) μ).toReal) =
      ∑ i ∈ s, (∫ ω, |f i ω| ^ q ∂μ) ^ (1 / q) :=
    Finset.sum_congr rfl fun i hi ↦ hconv (f i) (hf i hi) ⟨M, hM, hbdd i hi⟩
  rw [hrew_sum] at hle_toReal
  simpa only [Finset.sum_apply] using hle_toReal


/-! ### 2. Sibling Half-Block, Top-Level, and Level-Sum Bounds -/

private lemma moment_dyadic_half1_sum_le {k l r : ℕ} (hl : 1 ≤ l) (hlk : l ≤ k)
    {α : Fin (2 ^ k) → Type*} [∀ i, MeasurableSpace (α i)] (μ : ∀ i, Measure (α i))
    [∀ i, IsProbabilityMeasure (μ i)] {g : Fin (2 ^ k) → (∀ i, α i) → ℝ}
    (hg : ∀ i, Measurable (g i)) {M : ℝ} (hbdd : ∀ i z, |g i z| ≤ M)
    {β : ℝ} (hβ : 0 ≤ β)
    (hdiff : ∀ (i j : Fin (2 ^ k)) (z : ∀ m, α m) (w : α j),
      j ≠ i → |g i (Function.update z j w) - g i z| ≤ β)
    (hmean : ∀ (i : Fin (2 ^ k)) (z : ∀ j, α j),
      ∫ w : α i, g i (Function.update z i w) ∂(μ i) = 0)
    {q : ℝ} (hq : 2 ≤ q) (S : Finset (Fin (2 ^ k))) (hS : S ⊆ dyadicBlock k (l - 1) (2 * r + 1)) :
    (∫ z, |∑ i ∈ S, (dyadicLevelFun μ g (l - 1) i z - dyadicLevelFun μ g l i z)| ^ q
        ∂(Measure.pi μ)) ^ (1 / q) ≤
      2 * ((2 : ℝ) ^ (1 / q) * Real.sqrt (2 * bblmKappa * q * (S.card : ℝ)) *
        ((2 : ℝ) ^ (1 / q) * Real.sqrt (2 * bblmKappa * q * (2 : ℝ) ^ (l - 1)) * β)) := by
  let L0 := 2 ^ (l - 1)
  have hpow_l : 2 ^ l = 2 * L0 := by
    dsimp only [L0]; conv_lhs => rw [← Nat.sub_add_cancel hl, pow_succ']
  have hpow_k : 2 ^ k = 2 ^ (k - l) * 2 ^ l := by
    rw [← pow_add, Nat.sub_add_cancel hlk]
  have hL_0 : (2 * r) * L0 = 2 * (r * L0) := by ring
  have hL_1 : (2 * r + 1) * L0 = 2 * (r * L0) + L0 := by ring
  have hL_2 : (2 * r + 2) * L0 = 2 * (r * L0) + 2 * L0 := by ring
  have hL_pow : 2 ^ (l - 1) = L0 := rfl
  have hL_0' : (2 * r) * 2 ^ (l - 1) = 2 * (r * L0) := by rw [hL_pow]; ring
  have hL_1' : (2 * r + 1) * 2 ^ (l - 1) = 2 * (r * L0) + L0 := by rw [hL_pow]; ring
  have hL_11' : (2 * r + 1 + 1) * 2 ^ (l - 1) = 2 * (r * L0) + 2 * L0 := by rw [hL_pow]; ring
  have hL_r : r * 2 ^ l = 2 * (r * L0) := by rw [hpow_l]; ring
  have hL_r1 : (r + 1) * 2 ^ l = 2 * (r * L0) + 2 * L0 := by rw [hpow_l]; ring
  have hlt_pow_k : ∀ i : Fin (2 ^ k), (2 * r) * L0 ≤ i.val → i.val < (2 * r + 1) * L0 →
      i.val + L0 < 2 ^ k := by
    intro i hlo hhi
    have hi_l : i ∈ dyadicBlock k l r := by
      rw [dyadicBlock_split hl]; exact Finset.mem_union_left _ (mem_dyadicBlock.mpr ⟨hlo, hhi⟩)
    rw [mem_dyadicBlock] at hi_l
    have hr_lt : r < 2 ^ (k - l) := Nat.lt_of_mul_lt_mul_right (by
      calc r * 2 ^ l ≤ i.val := hi_l.1
        _ < 2 ^ k := i.isLt
        _ = 2 ^ (k - l) * 2 ^ l := hpow_k)
    have hr1_le : (r + 1) * 2 ^ l ≤ 2 ^ k := by
      rw [hpow_k]; exact Nat.mul_le_mul_right (2 ^ l) hr_lt
    rw [hL_1] at hhi
    rw [hL_r1] at hr1_le
    omega
  let σFun : Fin (2 ^ k) → Fin (2 ^ k) := fun i ↦
    if h : (2 * r) * L0 ≤ i.val ∧ i.val < (2 * r + 1) * L0 then
      ⟨i.val + L0, hlt_pow_k i h.1 h.2⟩
    else if _ : (2 * r + 1) * L0 ≤ i.val ∧ i.val < (2 * r + 2) * L0 then ⟨i.val - L0, by omega⟩
    else i
  have hσFun_val : ∀ j : Fin (2 ^ k),
      (σFun j).val = if (2 * r) * L0 ≤ j.val ∧ j.val < (2 * r + 1) * L0 then j.val + L0
        else if (2 * r + 1) * L0 ≤ j.val ∧ j.val < (2 * r + 2) * L0 then j.val - L0 else j.val := by
    intro j; dsimp only [σFun]; split_ifs <;> rfl
  have hσFun_idem : ∀ i : Fin (2 ^ k), σFun (σFun i) = i := fun i ↦ by
    ext
    rw [hσFun_val (σFun i), hσFun_val i]
    simp only [hL_0, hL_1, hL_2]
    split_ifs <;> omega
  let σ : Fin (2 ^ k) ≃ Fin (2 ^ k) :=
    { toFun := σFun
      invFun := σFun
      left_inv := hσFun_idem
      right_inv := hσFun_idem }
  have hσ_val : ∀ j : Fin (2 ^ k),
      (σ j).val = if (2 * r) * L0 ≤ j.val ∧ j.val < (2 * r + 1) * L0 then j.val + L0
        else if (2 * r + 1) * L0 ≤ j.val ∧ j.val < (2 * r + 2) * L0 then j.val - L0 else j.val :=
    hσFun_val
  have hσ_mem : ∀ i ∈ dyadicBlock k (l - 1) (2 * r + 1),
      σ i ∈ dyadicBlock k (l - 1) (2 * r) := by
    intro i hi; rw [mem_dyadicBlock] at hi ⊢; rw [hσ_val i]
    simp only [hL_0, hL_1, hL_2, hL_0', hL_1', hL_11'] at hi ⊢; split_ifs <;> omega
  let e : (∀ j : Fin (2 ^ k), α (σ j)) ≃ᵐ (∀ j : Fin (2 ^ k), α j) :=
    MeasurableEquiv.piCongrLeft α σ
  have hmp : MeasurePreserving e (Measure.pi fun j ↦ μ (σ j)) (Measure.pi μ) :=
    measurePreserving_piCongrLeft μ σ
  let g' : Fin (2 ^ k) → (∀ j, α (σ j)) → ℝ := fun j y ↦ g (σ j) (e y)
  have hg' : ∀ j, Measurable (g' j) := fun j ↦ (hg (σ j)).comp e.measurable
  have hbdd' : ∀ j y, |g' j y| ≤ M := fun j y ↦ hbdd (σ j) (e y)
  have he_upd : ∀ (j : Fin (2 ^ k)) (y : ∀ m, α (σ m)) (w : α (σ j)),
      e (Function.update y j w) = Function.update (e y) (σ j) w := by
    intro j y w; ext m
    obtain ⟨u, rfl⟩ := σ.surjective m
    by_cases huj : u = j
    · subst huj; simp [e, MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply_apply]
    · have hne : σ u ≠ σ j := fun h' ↦ huj (σ.injective h')
      simp [e, MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply_apply,
        Function.update_of_ne huj, hne]
  have hdiff' : ∀ (i j : Fin (2 ^ k)) (y : ∀ m, α (σ m)) (w : α (σ j)),
      j ≠ i → |g' i (Function.update y j w) - g' i y| ≤ β := fun i j y w hji ↦ by
    dsimp only [g']; rw [he_upd]
    exact hdiff (σ i) (σ j) (e y) w (fun h' ↦ hji (σ.injective h'))
  have hmean' : ∀ (i : Fin (2 ^ k)) (y : ∀ j, α (σ j)),
      ∫ w : α (σ i), g' i (Function.update y i w) ∂(μ (σ i)) = 0 := fun i y ↦ by
    simp_rw [g', he_upd]; exact hmean (σ i) (e y)
  have hsymm_eq : σ.symm = σ := rfl
  let S' : Finset (Fin (2 ^ k)) := S.map σ.symm.toEmbedding
  have hS' : S' ⊆ dyadicBlock k (l - 1) (2 * r) := by
    intro u hu; obtain ⟨i, hiS, rfl⟩ := Finset.mem_map.mp hu
    rw [hsymm_eq]; exact hσ_mem i (hS hiS)
  have hres := moment_dyadic_half_sum_le hl (fun j ↦ μ (σ j)) hg' hbdd' hβ hdiff' hmean'
    hq S' hS'
  rw [Finset.card_map] at hres
  have hcond_congr : ∀ (T T' : Finset (Fin (2 ^ k))) (i : Fin (2 ^ k))
      (hbi : ∀ j, j ∈ T ↔ σ j ∈ T') (y : ∀ j, α (σ j)),
      condBlockExpect (fun j ↦ μ (σ j)) T (g' (σ.symm i)) y =
        condBlockExpect μ T' (g i) (e y) := by
    intro T T' i hbi y
    let eIdx : T ≃ T' :=
      { toFun := fun u : T ↦ ⟨σ u.val, (hbi u.val).mp u.property⟩
        invFun := fun v : T' ↦ ⟨σ.symm v.val, (hbi (σ.symm v.val)).mpr (by simp [v.property])⟩
        left_inv := fun u ↦ by ext; simp
        right_inv := fun v ↦ by ext; simp }
    let eT : (∀ j : T, α (σ j)) ≃ᵐ (∀ j : T', α j) :=
      MeasurableEquiv.piCongrLeft (fun j : T' ↦ α j.val) eIdx
    have hmpT : MeasurePreserving eT (Measure.pi fun j : T ↦ μ (σ j))
        (Measure.pi fun j : T' ↦ μ j) :=
      measurePreserving_piCongrLeft (fun j : T' ↦ μ j.val) eIdx
    simp only [condBlockExpect_apply, g', Equiv.apply_symm_apply]
    have hrew : ∀ u : ∀ j : T, α (σ j),
        g i (e (fun j : Fin (2 ^ k) ↦ if hj : j ∈ T then u ⟨j, hj⟩ else y j)) =
          g i (fun m : Fin (2 ^ k) ↦ if hm : m ∈ T' then eT u ⟨m, hm⟩ else e y m) := by
      intro u; congr 1 with m; obtain ⟨j, rfl⟩ := σ.surjective m
      by_cases hj : j ∈ T
      · have hm : σ j ∈ T' := (hbi j).mp hj
        have heT_apply : eT u ⟨σ j, hm⟩ = u ⟨j, hj⟩ :=
          Equiv.piCongrLeft_apply_apply (fun v : T' ↦ α v.val) eIdx u ⟨j, hj⟩
        simp [e, MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply_apply,
          hj, hm, heT_apply]
      · have hm : σ j ∉ T' := fun hm' ↦ hj ((hbi j).mpr hm')
        simp [e, MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply_apply, hj, hm]
    simp_rw [hrew]
    exact hmpT.integral_comp' (fun v ↦ g i (fun m : Fin (2 ^ k) ↦
      if hm : m ∈ T' then v ⟨m, hm⟩ else e y m))
  have hdiff_eq : ∀ i ∈ S, ∀ y : ∀ j, α (σ j),
      dyadicLevelFun (fun j ↦ μ (σ j)) g' (l - 1) (σ.symm i) y -
        dyadicLevelFun (fun j ↦ μ (σ j)) g' l (σ.symm i) y =
      dyadicLevelFun μ g (l - 1) i (e y) - dyadicLevelFun μ g l i (e y) := by
    intro i hiS y
    have hi1 : i ∈ dyadicBlock k (l - 1) (2 * r + 1) := hS hiS
    have hi_l : i ∈ dyadicBlock k l r := by
      rw [dyadicBlock_split hl]; exact Finset.mem_union_right _ hi1
    have hsi0 : σ.symm i ∈ dyadicBlock k (l - 1) (2 * r) := hσ_mem i hi1
    have hsi_l : σ.symm i ∈ dyadicBlock k l r := by
      rw [dyadicBlock_split hl]; exact Finset.mem_union_left _ hsi0
    have hinv : ∀ x : Fin (2 ^ k), σ (σ x) = x := fun x ↦ by
      rw [← hsymm_eq]; exact σ.left_inv x
    have hne_iff : ∀ j : Fin (2 ^ k), j ≠ σ.symm i ↔ σ j ≠ i := fun j ↦ by
      rw [hsymm_eq]
      exact ⟨fun h h' ↦ h (σ.injective (h'.trans (hinv i).symm)),
        fun h h' ↦ h (by rw [h', hinv])⟩
    have hne_val : ∀ j : Fin (2 ^ k), σ j ≠ i ↔ (σ j).val ≠ i.val := fun j ↦
      ⟨fun h hv ↦ h (Fin.ext hv), fun h heq ↦ h (congrArg Fin.val heq)⟩
    have hbi1 : ∀ j, j ∈ (dyadicBlock k (l - 1) (2 * r)).erase (σ.symm i) ↔
        σ j ∈ (dyadicBlock k (l - 1) (2 * r + 1)).erase i := fun j ↦ by
      simp only [Finset.mem_erase, mem_dyadicBlock, hne_iff, hne_val]; rw [hσ_val j]
      simp only [hL_0, hL_1, hL_2, hL_0', hL_1', hL_11']; split_ifs <;> omega
    have hbi2 : ∀ j, j ∈ (dyadicBlock k l r).erase (σ.symm i) ↔
        σ j ∈ (dyadicBlock k l r).erase i := fun j ↦ by
      simp only [Finset.mem_erase, mem_dyadicBlock, hne_iff, hne_val]; rw [hσ_val j]
      simp only [hL_0, hL_1, hL_2, hL_r, hL_r1]; split_ifs <;> omega
    simp only [dyadicLevelFun_apply]
    rw [dyadicBlockIdx_eq_of_mem hsi0, dyadicBlockIdx_eq_of_mem hsi_l,
      dyadicBlockIdx_eq_of_mem hi1, dyadicBlockIdx_eq_of_mem hi_l,
      hcond_congr _ _ i hbi1 y, hcond_congr _ _ i hbi2 y]
  have hint_eq : ∫ z, |∑ i ∈ S, (dyadicLevelFun μ g (l - 1) i z - dyadicLevelFun μ g l i z)| ^ q
      ∂(Measure.pi μ) =
      ∫ y, |∑ u ∈ S', (dyadicLevelFun (fun j ↦ μ (σ j)) g' (l - 1) u y -
        dyadicLevelFun (fun j ↦ μ (σ j)) g' l u y)| ^ q ∂(Measure.pi fun j ↦ μ (σ j)) := by
    rw [← hmp.integral_comp' (fun z ↦
      |∑ i ∈ S, (dyadicLevelFun μ g (l - 1) i z - dyadicLevelFun μ g l i z)| ^ q)]
    refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
    dsimp only [Function.comp_apply, S']; rw [Finset.sum_map]
    exact congrArg (fun x ↦ |x| ^ q) (Finset.sum_congr rfl fun i hiS ↦ (hdiff_eq i hiS y).symm)
  rwa [hint_eq]

private lemma moment_dyadic_top_sum_le {k : ℕ}
    {α : Fin (2 ^ k) → Type*} [∀ i, MeasurableSpace (α i)] (μ : ∀ i, Measure (α i))
    [∀ i, IsProbabilityMeasure (μ i)] {g : Fin (2 ^ k) → (∀ i, α i) → ℝ}
    (hg : ∀ i, Measurable (g i)) {B Mtop : ℝ} (hMtop : 0 ≤ Mtop) (hbdd : ∀ i z, |g i z| ≤ B)
    (htop_bdd : ∀ i z, |dyadicLevelFun μ g k i z| ≤ Mtop)
    (hmean : ∀ (i : Fin (2 ^ k)) (z : ∀ j, α j),
      ∫ w : α i, g i (Function.update z i w) ∂(μ i) = 0)
    {q : ℝ} (hq : 2 ≤ q) (S : Finset (Fin (2 ^ k))) :
    (∫ z, |∑ i ∈ S, dyadicLevelFun μ g k i z| ^ q ∂(Measure.pi μ)) ^ (1 / q) ≤
      (2 : ℝ) ^ (1 / q) * Real.sqrt (2 * bblmKappa * q * (S.card : ℝ)) * (2 * Mtop) := by
  let F : (∀ j, α j) → ℝ := fun z ↦ ∑ i ∈ S, dyadicLevelFun μ g k i z
  have hmeas_top : ∀ i, Measurable (dyadicLevelFun μ g k i) := fun i ↦ by
    rw [dyadicLevelFun_def]; exact measurable_condBlockExpect μ _ (hg i)
  have hF_meas : Measurable F := Finset.measurable_sum S fun i _ ↦ hmeas_top i
  have hdep_i : ∀ (i : Fin (2 ^ k)) (z z' : ∀ j, α j),
      z i = z' i → dyadicLevelFun μ g k i z = dyadicLevelFun μ g k i z' := by
    intro i z z' heq
    rw [dyadicLevelFun_top, dyadicLevelFun_top]; simp only [condBlockExpect_apply]
    congr 1 with y; congr 1 with j
    by_cases hji : j = i
    · subst hji; simp [heq]
    · simp [hji]
  have hdiff_F : ∀ (j : Fin (2 ^ k)) (z : ∀ m, α m) (w : α j),
      |F (Function.update z j w) - F z| ≤ if j ∈ S then 2 * Mtop else 0 := by
    intro j z w; dsimp only [F]; rw [← Finset.sum_sub_distrib]
    by_cases hjS : j ∈ S
    · simp only [hjS, ite_true]
      rw [Finset.sum_eq_single j]
      · linarith [abs_sub (dyadicLevelFun μ g k j (Function.update z j w))
          (dyadicLevelFun μ g k j z), htop_bdd j (Function.update z j w), htop_bdd j z]
      · intro i _ hij
        rw [hdep_i i (Function.update z j w) z (Function.update_of_ne hij w z), sub_self]
      · intro h; exact absurd hjS h
    · simp only [hjS, ite_false]; rw [Finset.sum_eq_zero, abs_zero]
      intro i hiS
      have hij : i ≠ j := fun h' ↦ hjS (h' ▸ hiS)
      rw [hdep_i i (Function.update z j w) z (Function.update_of_ne hij w z), sub_self]
  have hF_mean : ∫ z, F z ∂(Measure.pi μ) = 0 := by
    have hint_i : ∀ i ∈ S, Integrable (dyadicLevelFun μ g k i) (Measure.pi μ) := fun i _ ↦
      Integrable.of_bound (hmeas_top i).aestronglyMeasurable Mtop
        (ae_of_all _ fun z ↦ htop_bdd i z)
    rw [integral_finsetSum S hint_i]
    refine Finset.sum_eq_zero fun i hiS ↦ ?_
    have htop_eq : dyadicLevelFun μ g k i = condBlockExpect μ (Finset.univ.erase i) (g i) :=
      funext (dyadicLevelFun_top μ g i)
    have hint_top : Integrable (condBlockExpect μ (Finset.univ.erase i) (g i)) (Measure.pi μ) :=
      htop_eq ▸ hint_i i hiS
    rw [htop_eq, ← TauCeti.integral_integral_update_pi μ i hint_top]
    refine integral_eq_zero_of_ae (ae_of_all _ fun z ↦ ?_)
    let Q := Measure.pi fun j : (Finset.univ.erase i : Finset (Fin (2 ^ k))) ↦ μ j
    let F_wi : α i → (∀ j : (Finset.univ.erase i : Finset (Fin (2 ^ k))), α j) → ℝ :=
      fun w y ↦ g i (fun j : Fin (2 ^ k) ↦
        if hj : j ∈ Finset.univ.erase i then y ⟨j, hj⟩ else Function.update z i w j)
    have hF_wi_meas : Measurable (Function.uncurry F_wi) := by
      refine (hg i).comp (Measurable.of_eval fun j ↦ ?_)
      by_cases hj : j ∈ Finset.univ.erase i
      · simp only [hj, ↓reduceDIte]
        exact (measurable_pi_apply (⟨j, hj⟩ : (Finset.univ.erase i : Finset _))).comp
          measurable_snd
      · have hji : j = i := by
          by_contra hne; exact hj (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ j⟩)
        subst hji; simp only [hj, ↓reduceDIte, Function.update_self]; exact measurable_fst
    have hF_int : Integrable (Function.uncurry F_wi) ((μ i).prod Q) :=
      Integrable.of_bound hF_wi_meas.aestronglyMeasurable B (ae_of_all _ fun _ ↦ hbdd i _)
    simp_rw [condBlockExpect_apply]
    change ∫ w : α i, ∫ y, F_wi w y ∂Q ∂(μ i) = 0
    rw [integral_integral_swap hF_int]
    refine integral_eq_zero_of_ae (ae_of_all _ fun y ↦ ?_)
    have hrew_y : ∀ w : α i, F_wi w y = g i (Function.update
        (fun j : Fin (2 ^ k) ↦ if hj : j ∈ Finset.univ.erase i then y ⟨j, hj⟩ else z j) i w) := by
      intro w; dsimp only [F_wi]; congr 1 with j
      by_cases hj : j ∈ Finset.univ.erase i
      · have hji : j ≠ i := (Finset.mem_erase.mp hj).1; simp [hj, hji]
      · have hji : j = i := by
          by_contra hne; exact hj (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ j⟩)
        subst hji; simp [hj]
    simp_rw [hrew_y]; exact hmean i _
  have hmc := moment_efronStein_boundedDiff_pi μ hF_meas
    (c := fun j ↦ if j ∈ S then 2 * Mtop else 0) (fun j ↦ by split_ifs <;> positivity) hdiff_F hq
  rw [hF_mean] at hmc; simp only [sub_zero] at hmc
  have hsum_sq : ∑ j : Fin (2 ^ k), (if j ∈ S then 2 * Mtop else 0) ^ 2 =
      (S.card : ℝ) * (4 * Mtop ^ 2) := by
    have hrew : ∀ j : Fin (2 ^ k), (if j ∈ S then 2 * Mtop else 0) ^ 2 =
        if j ∈ S then 4 * Mtop ^ 2 else 0 := fun j ↦ by split_ifs <;> ring
    simp_rw [hrew, ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
      Finset.sum_const, nsmul_eq_mul]
  rw [hsum_sq] at hmc
  refine hmc.trans_eq ?_
  have hsq : Real.sqrt (2 * bblmKappa * q * ((S.card : ℝ) * (4 * Mtop ^ 2))) =
      Real.sqrt (2 * bblmKappa * q * (S.card : ℝ)) * (2 * Mtop) := by
    rw [show 2 * bblmKappa * q * ((S.card : ℝ) * (4 * Mtop ^ 2)) =
        (2 * bblmKappa * q * (S.card : ℝ)) * (2 * Mtop) ^ 2 by ring,
      Real.sqrt_mul (by have := bblmKappa_pos; positivity), Real.sqrt_sq (by positivity)]
  rw [hsq]; ring

private lemma moment_dyadic_level_sum_le {k l : ℕ} (hl1 : 1 ≤ l) (hlk : l ≤ k)
    {α : Fin (2 ^ k) → Type*} [∀ i, MeasurableSpace (α i)] (μ : ∀ i, Measure (α i))
    [∀ i, IsProbabilityMeasure (μ i)] {g : Fin (2 ^ k) → (∀ i, α i) → ℝ}
    (hg : ∀ i, Measurable (g i)) {B : ℝ} (hB : 0 ≤ B) (hbdd : ∀ i z, |g i z| ≤ B)
    {β : ℝ} (hβ : 0 ≤ β)
    (hdiff : ∀ (i j : Fin (2 ^ k)) (z : ∀ m, α m) (w : α j),
      j ≠ i → |g i (Function.update z j w) - g i z| ≤ β)
    (hmean : ∀ (i : Fin (2 ^ k)) (z : ∀ j, α j),
      ∫ w : α i, g i (Function.update z i w) ∂(μ i) = 0)
    {q : ℝ} (hq : 2 ≤ q) (S : Finset (Fin (2 ^ k)))
    (hpow_le : (2 : ℝ) ^ (k - 1) ≤ (S.card : ℝ)) :
    (∫ z, |∑ j ∈ S, (dyadicLevelFun μ g (l - 1) j z - dyadicLevelFun μ g l j z)| ^ q
        ∂(Measure.pi μ)) ^ (1 / q) ≤
      32 * bblmKappa * q * (S.card : ℝ) * β := by
  have hq1 : 1 ≤ q := by linarith
  let blkSub : ℕ → ℕ → Finset (Fin (2 ^ k)) := fun r b ↦
    S.filter fun j ↦ j ∈ dyadicBlock k (l - 1) (2 * r + b)
  let h_diff : Fin (2 ^ k) → (∀ j, α j) → ℝ := fun j z ↦
    dyadicLevelFun μ g (l - 1) j z - dyadicLevelFun μ g l j z
  have hmeas_lvl : ∀ m j, Measurable (dyadicLevelFun μ g m j) := fun m j ↦ by
    rw [dyadicLevelFun_def]; exact measurable_condBlockExpect μ _ (hg j)
  have hbdd_lvl : ∀ m j z, |dyadicLevelFun μ g m j z| ≤ B := fun m j z ↦ by
    rw [dyadicLevelFun_apply]; exact abs_condBlockExpect_le μ _ (hg j) (hbdd j) z
  have hh_meas : ∀ j, Measurable (h_diff j) := fun j ↦
    (hmeas_lvl (l - 1) j).sub (hmeas_lvl l j)
  have hh_bdd : ∀ j z, |h_diff j z| ≤ 2 * B := fun j z ↦ by
    calc |h_diff j z|
        ≤ |dyadicLevelFun μ g (l - 1) j z| + |dyadicLevelFun μ g l j z| := abs_sub _ _
      _ ≤ B + B := add_le_add (hbdd_lvl (l - 1) j z) (hbdd_lvl l j z)
      _ = 2 * B := by ring
  have hpart_r : ∀ z, ∑ j ∈ S, h_diff j z =
      ∑ r ∈ Finset.range (2 ^ (k - l)),
        ((∑ j ∈ blkSub r 0, h_diff j z) + (∑ j ∈ blkSub r 1, h_diff j z)) := by
    intro z
    have h01 : (0 : ℕ) ≠ 1 := by decide
    have hsum_prod : (∑ p ∈ Finset.range (2 ^ (k - l)) ×ˢ ({0, 1} : Finset ℕ),
        ∑ j ∈ blkSub p.1 p.2, h_diff j z) =
        ∑ r ∈ Finset.range (2 ^ (k - l)),
          ((∑ j ∈ blkSub r 0, h_diff j z) + (∑ j ∈ blkSub r 1, h_diff j z)) := by
      rw [Finset.sum_product]
      exact Finset.sum_congr rfl fun r _ ↦ Finset.sum_pair h01
    have hmaps : ∀ j ∈ S,
        (dyadicBlockIdx (k := k) (l := l) j, dyadicBlockIdx (k := k) (l := l - 1) j % 2) ∈
          Finset.range (2 ^ (k - l)) ×ˢ ({0, 1} : Finset ℕ) := by
      intro j _
      refine Finset.mem_product.mpr ⟨Finset.mem_range.mpr (dyadicBlockIdx_lt hlk j), ?_⟩
      simp only [Finset.mem_insert, Finset.mem_singleton]
      exact Nat.mod_two_eq_zero_or_one _
    rw [← hsum_prod, ← Finset.sum_fiberwise_of_maps_to hmaps]
    refine Finset.sum_congr rfl fun p hp ↦ Finset.sum_congr ?_ (fun _ _ ↦ rfl)
    ext j; simp only [blkSub, Finset.mem_filter, Prod.ext_iff]
    have hb : p.2 = 0 ∨ p.2 = 1 := by simpa using (Finset.mem_product.mp hp).2
    refine ⟨fun ⟨hjS, hidx_l, hmod⟩ ↦ ⟨hjS, ?_⟩, fun ⟨hjS, hmem_b⟩ ↦ ⟨hjS, ?_, ?_⟩⟩
    · have hjr : j ∈ dyadicBlock k l p.1 := hidx_l ▸ mem_dyadicBlock_self j
      rw [dyadicBlock_split hl1, Finset.mem_union] at hjr
      rcases hjr with hj0 | hj1
      · have hidx0 := dyadicBlockIdx_eq_of_mem hj0
        have hp2 : p.2 = 0 := by omega
        rw [hp2, add_zero]; exact hj0
      · have hidx1 := dyadicBlockIdx_eq_of_mem hj1
        have hp2 : p.2 = 1 := by omega
        rw [hp2]; exact hj1
    · have hj_l : j ∈ dyadicBlock k l p.1 := by
        rw [dyadicBlock_split hl1]
        rcases hb with h0 | h1
        · rw [h0, add_zero] at hmem_b; exact Finset.mem_union_left _ hmem_b
        · rw [h1] at hmem_b; exact Finset.mem_union_right _ hmem_b
      exact dyadicBlockIdx_eq_of_mem hj_l
    · have hidx_b := dyadicBlockIdx_eq_of_mem hmem_b; omega
  have htri_r := triangle_eLpNorm_finset_sum (μ := Measure.pi μ)
    (Finset.range (2 ^ (k - l)) ×ˢ ({0, 1} : Finset ℕ))
    (f := fun p : ℕ × ℕ ↦ fun z ↦ ∑ j ∈ blkSub p.1 p.2, h_diff j z)
    (fun p _ ↦ Finset.measurable_sum _ fun j _ ↦ hh_meas j)
    (M := (2 ^ k : ℝ) * (2 * B)) (by positivity)
    (fun p _ z ↦ (Finset.abs_sum_le_sum_abs _ _).trans <|
      (Finset.sum_le_sum fun j _ ↦ hh_bdd j z).trans (by
        simp only [Finset.sum_const, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right
          (show ((blkSub p.1 p.2).card : ℝ) ≤ (2 : ℝ) ^ k by
            exact_mod_cast (Finset.card_le_univ (blkSub p.1 p.2)).trans_eq (Fintype.card_fin _))
          (by positivity)))
    hq1
  have h01 : (0 : ℕ) ≠ 1 := by decide
  have hrew_lhs : ∀ z,
      (∑ p ∈ Finset.range (2 ^ (k - l)) ×ˢ ({0, 1} : Finset ℕ),
        ∑ j ∈ blkSub p.1 p.2, h_diff j z) =
      ∑ j ∈ S, h_diff j z := fun z ↦ by
    rw [Finset.sum_product]; simp_rw [Finset.sum_pair h01]; exact (hpart_r z).symm
  simp_rw [hrew_lhs] at htri_r
  rw [Finset.sum_product] at htri_r; simp_rw [Finset.sum_pair h01] at htri_r
  have hsum_rb : ∑ r ∈ Finset.range (2 ^ (k - l)),
      ((∫ z, |∑ j ∈ blkSub r 0, h_diff j z| ^ q ∂(Measure.pi μ)) ^ (1 / q) +
       (∫ z, |∑ j ∈ blkSub r 1, h_diff j z| ^ q ∂(Measure.pi μ)) ^ (1 / q)) ≤
      32 * bblmKappa * q * (S.card : ℝ) * β := by
    have h2q : (2 : ℝ) ^ (1 / q) ≤ Real.sqrt 2 := two_rpow_one_div_le_sqrt_two hq
    have hterm_b : ∀ (r b : ℕ), b ≤ 1 →
        (∫ z, |∑ j ∈ blkSub r b, h_diff j z| ^ q ∂(Measure.pi μ)) ^ (1 / q) ≤
          8 * bblmKappa * q * β * Real.sqrt (((blkSub r b).card : ℝ) * (2 : ℝ) ^ (l - 1)) := by
      intro r b hb
      have hstep :
          (∫ z, |∑ j ∈ blkSub r b, h_diff j z| ^ q ∂(Measure.pi μ)) ^ (1 / q) ≤
            2 * ((2 : ℝ) ^ (1 / q) * Real.sqrt (2 * bblmKappa * q * ((blkSub r b).card : ℝ)) *
              ((2 : ℝ) ^ (1 / q) * Real.sqrt (2 * bblmKappa * q * (2 : ℝ) ^ (l - 1)) * β)) := by
        by_cases hb0 : b = 0
        · subst hb0
          exact moment_dyadic_half_sum_le hl1 μ hg hbdd hβ hdiff hmean hq
            (blkSub r 0) (fun j hj ↦ by simpa using (Finset.mem_filter.mp hj).2)
        · have hb1 : b = 1 := by omega
          subst hb1
          exact moment_dyadic_half1_sum_le hl1 hlk μ hg hbdd hβ hdiff hmean hq
            (blkSub r 1) (fun j hj ↦ (Finset.mem_filter.mp hj).2)
      refine hstep.trans ?_
      have hprod_2q : (2 : ℝ) ^ (1 / q) * (2 : ℝ) ^ (1 / q) ≤ 2 :=
        (mul_le_mul h2q h2q (Real.rpow_nonneg zero_le_two _) (Real.sqrt_nonneg _)).trans_eq
          (Real.mul_self_sqrt zero_le_two)
      have hsq_comb : Real.sqrt (2 * bblmKappa * q * ((blkSub r b).card : ℝ)) *
          Real.sqrt (2 * bblmKappa * q * (2 : ℝ) ^ (l - 1)) =
          (2 * bblmKappa * q) * Real.sqrt (((blkSub r b).card : ℝ) * (2 : ℝ) ^ (l - 1)) := by
        rw [← Real.sqrt_mul (by have := bblmKappa_pos; positivity),
          show 2 * bblmKappa * q * ((blkSub r b).card : ℝ) *
            (2 * bblmKappa * q * (2 : ℝ) ^ (l - 1)) =
            (2 * bblmKappa * q) ^ 2 * (((blkSub r b).card : ℝ) * (2 : ℝ) ^ (l - 1)) by ring,
          Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by have := bblmKappa_pos; positivity)]
      calc 2 * ((2 : ℝ) ^ (1 / q) * Real.sqrt (2 * bblmKappa * q * ((blkSub r b).card : ℝ)) *
            ((2 : ℝ) ^ (1 / q) * Real.sqrt (2 * bblmKappa * q * (2 : ℝ) ^ (l - 1)) * β))
          = 2 * (((2 : ℝ) ^ (1 / q) * (2 : ℝ) ^ (1 / q)) *
              (Real.sqrt (2 * bblmKappa * q * ((blkSub r b).card : ℝ)) *
                Real.sqrt (2 * bblmKappa * q * (2 : ℝ) ^ (l - 1)))) * β := by ring
        _ ≤ 2 * (2 * ((2 * bblmKappa * q) *
              Real.sqrt (((blkSub r b).card : ℝ) * (2 : ℝ) ^ (l - 1)))) * β := by
            rw [hsq_comb]; gcongr; have := bblmKappa_pos; positivity
        _ = 8 * bblmKappa * q * β *
              Real.sqrt (((blkSub r b).card : ℝ) * (2 : ℝ) ^ (l - 1)) := by ring
    have hcard_sum : ∑ r ∈ Finset.range (2 ^ (k - l)),
        (((blkSub r 0).card : ℝ) + ((blkSub r 1).card : ℝ)) = (S.card : ℝ) := by
      have hnat : ∑ r ∈ Finset.range (2 ^ (k - l)),
          ((blkSub r 0).card + (blkSub r 1).card) = S.card := by
        symm
        refine (Finset.card_eq_sum_card_fiberwise (f := fun j : Fin (2 ^ k) ↦
            dyadicBlockIdx (k := k) (l := l) j)
          (t := Finset.range (2 ^ (k - l)))
          (fun j _ ↦ Finset.mem_range.mpr (dyadicBlockIdx_lt hlk j))).trans ?_
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        have hdisj : Disjoint (blkSub r 0) (blkSub r 1) :=
          Finset.disjoint_filter.mpr fun j _ hj0 hj1 ↦
            Finset.disjoint_left.mp dyadicBlock_disjoint (by simpa using hj0) hj1
        rw [← Finset.card_union_of_disjoint hdisj]; congr 1; ext j
        simp only [blkSub, Finset.mem_filter, Finset.mem_union]
        refine ⟨fun ⟨hjS, hidx⟩ ↦ ?_, fun hor ↦ ?_⟩
        · have hjr : j ∈ dyadicBlock k l r := hidx ▸ mem_dyadicBlock_self j
          rw [dyadicBlock_split hl1, Finset.mem_union] at hjr
          rcases hjr with hj0 | hj1
          · exact Or.inl ⟨hjS, by simpa using hj0⟩
          · exact Or.inr ⟨hjS, hj1⟩
        · rcases hor with ⟨hjS, hj0⟩ | ⟨hjS, hj1⟩
          · refine ⟨hjS, dyadicBlockIdx_eq_of_mem ?_⟩
            rw [dyadicBlock_split hl1, Finset.mem_union]; exact Or.inl (by simpa using hj0)
          · refine ⟨hjS, dyadicBlockIdx_eq_of_mem ?_⟩
            rw [dyadicBlock_split hl1, Finset.mem_union]; exact Or.inr hj1
      exact_mod_cast hnat
    have hamgm : ∀ (r b : ℕ),
        Real.sqrt (((blkSub r b).card : ℝ) * (2 : ℝ) ^ (l - 1)) ≤
          ((blkSub r b).card : ℝ) + ((S.card : ℝ) / (2 : ℝ) ^ (k - l)) := by
      intro r b
      have hkl_pos : (0 : ℝ) < (2 : ℝ) ^ (k - l) := by positivity
      have hpow_rel : (2 : ℝ) ^ (l - 1) * (2 : ℝ) ^ (k - l) = (2 : ℝ) ^ (k - 1) := by
        rw [← pow_add]; congr 1; omega
      have hprod_le : ((blkSub r b).card : ℝ) * (2 : ℝ) ^ (l - 1) ≤
          ((blkSub r b).card : ℝ) * ((S.card : ℝ) / (2 : ℝ) ^ (k - l)) := by
        refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
        rw [le_div_iff₀ hkl_pos, hpow_rel]; exact hpow_le
      calc Real.sqrt (((blkSub r b).card : ℝ) * (2 : ℝ) ^ (l - 1))
          ≤ Real.sqrt (((blkSub r b).card : ℝ) * ((S.card : ℝ) / (2 : ℝ) ^ (k - l))) :=
            Real.sqrt_le_sqrt hprod_le
        _ ≤ (((blkSub r b).card : ℝ) + ((S.card : ℝ) / (2 : ℝ) ^ (k - l))) / 2 := by
            have hgm := Real.geom_mean_le_arith_mean2_weighted (w₁ := 1 / 2) (w₂ := 1 / 2)
              (p₁ := ((blkSub r b).card : ℝ)) (p₂ := (S.card : ℝ) / (2 : ℝ) ^ (k - l))
              (by norm_num) (by norm_num) (Nat.cast_nonneg _) (by positivity) (by norm_num)
            rw [← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow,
              ← Real.sqrt_mul (Nat.cast_nonneg _)] at hgm
            linarith
        _ ≤ ((blkSub r b).card : ℝ) + ((S.card : ℝ) / (2 : ℝ) ^ (k - l)) := by
            linarith [show (0 : ℝ) ≤ ((blkSub r b).card : ℝ) + ((S.card : ℝ) / (2 : ℝ) ^ (k - l))
              by positivity]
    calc ∑ r ∈ Finset.range (2 ^ (k - l)),
          ((∫ z, |∑ j ∈ blkSub r 0, h_diff j z| ^ q ∂(Measure.pi μ)) ^ (1 / q) +
           (∫ z, |∑ j ∈ blkSub r 1, h_diff j z| ^ q ∂(Measure.pi μ)) ^ (1 / q))
        ≤ ∑ r ∈ Finset.range (2 ^ (k - l)),
            (8 * bblmKappa * q * β *
              (((blkSub r 0).card : ℝ) + ((S.card : ℝ) / (2 : ℝ) ^ (k - l))) +
             8 * bblmKappa * q * β *
              (((blkSub r 1).card : ℝ) + ((S.card : ℝ) / (2 : ℝ) ^ (k - l)))) :=
          Finset.sum_le_sum fun r _ ↦ add_le_add
            ((hterm_b r 0 (by omega)).trans (mul_le_mul_of_nonneg_left (hamgm r 0)
              (by have := bblmKappa_pos; positivity)))
            ((hterm_b r 1 (by omega)).trans (mul_le_mul_of_nonneg_left (hamgm r 1)
              (by have := bblmKappa_pos; positivity)))
      _ = 8 * bblmKappa * q * β *
            ((∑ r ∈ Finset.range (2 ^ (k - l)),
              (((blkSub r 0).card : ℝ) + ((blkSub r 1).card : ℝ))) +
             2 * ∑ _r ∈ Finset.range (2 ^ (k - l)), ((S.card : ℝ) / (2 : ℝ) ^ (k - l))) := by
          have hinner : ∀ r : ℕ,
              8 * bblmKappa * q * β *
                (((blkSub r 0).card : ℝ) + ((S.card : ℝ) / (2 : ℝ) ^ (k - l))) +
              8 * bblmKappa * q * β *
                (((blkSub r 1).card : ℝ) + ((S.card : ℝ) / (2 : ℝ) ^ (k - l))) =
              8 * bblmKappa * q * β *
                ((((blkSub r 0).card : ℝ) + ((blkSub r 1).card : ℝ)) +
                  2 * ((S.card : ℝ) / (2 : ℝ) ^ (k - l))) := fun r ↦ by ring
          simp_rw [hinner, ← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum]
      _ = 8 * bblmKappa * q * β * ((S.card : ℝ) + 2 * (S.card : ℝ)) := by
          rw [hcard_sum, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
            Nat.cast_pow, Nat.cast_ofNat, mul_div_cancel₀ _ (by positivity)]
      _ ≤ 32 * bblmKappa * q * (S.card : ℝ) * β := by
          have : 0 ≤ bblmKappa * q * (S.card : ℝ) * β := by have := bblmKappa_pos; positivity
          nlinarith
  exact htri_r.trans hsum_rb

/-! ### 4. Main Bousquet--Klochkov--Zhivotovskiy Moment Inequalities -/

/-- **Sharpened Bousquet--Klochkov--Zhivotovskiy (COLT 2020, Theorem 4) $L^q$ Moment Bound with
Refined Top-Level Envelope**: let `Z = (Z_0, ..., Z_{n-1})` have independent coordinates with law
`Measure.pi μ`, and let `g_0, ..., g_{n-1}` be uniformly bounded measurable functions
(`|g i z| ≤ B`) satisfying:
1. conditional mean zero: `∫ w, g i (Function.update z i w) ∂(μ i) = 0` for all `i` and `z`;
2. cross-coordinate bounded differences: `|g i (Function.update z j w) - g i z| ≤ β` for `j ≠ i`;
3. top-level conditional expectation bound:
   `|∫ z, g i (Function.update z i w) ∂(Measure.pi μ)| ≤ Mtop` for all `i` and `w`.

Then for every `q ≥ 2`, with `k = Nat.clog 2 (max n 2)`,
`‖∑ i, g i‖_{L^q} ≤ 2 ^ (1 / q) * √(2 * bblmKappa * q * n) * (2 * Mtop) +`
`32 * bblmKappa * q * n * β * k`. -/
theorem moment_sum_condMeanZero_boundedDiff_of_topBound {n : ℕ} {α : Fin n → Type*}
    [∀ i, MeasurableSpace (α i)] (μ : ∀ i, Measure (α i)) [∀ i, IsProbabilityMeasure (μ i)]
    {g : Fin n → (∀ i, α i) → ℝ} (hg : ∀ i, Measurable (g i))
    {B Mtop β : ℝ} (hB : 0 ≤ B) (hMtop : 0 ≤ Mtop) (hβ : 0 ≤ β)
    (hbdd : ∀ i z, |g i z| ≤ B)
    (htop : ∀ (i : Fin n) (w : α i),
      |∫ z, g i (Function.update z i w) ∂(Measure.pi μ)| ≤ Mtop)
    (hdiff : ∀ (i j : Fin n) (z : ∀ m, α m) (w : α j),
      j ≠ i → |g i (Function.update z j w) - g i z| ≤ β)
    (hmean : ∀ (i : Fin n) (z : ∀ j, α j),
      ∫ w : α i, g i (Function.update z i w) ∂(μ i) = 0)
    {q : ℝ} (hq : 2 ≤ q) :
    (∫ z, |∑ i : Fin n, g i z| ^ q ∂(Measure.pi μ)) ^ (1 / q) ≤
      (2 : ℝ) ^ (1 / q) * Real.sqrt (2 * bblmKappa * q * (n : ℝ)) * (2 * Mtop) +
        32 * bblmKappa * q * (n : ℝ) * β * (Nat.clog 2 (max n 2) : ℝ) := by
  have hq0 : 0 < q := by linarith
  have hq1 : 1 ≤ q := by linarith
  rcases Nat.eq_zero_or_pos n with rfl | hn_pos
  · simp [Real.zero_rpow hq0.ne', Real.zero_rpow (inv_ne_zero hq0.ne')]
  let k : ℕ := Nat.clog 2 (max n 2)
  have hk_pos : 1 ≤ k := Nat.clog_pos (by norm_num) (by have := le_max_right n 2; omega)
  have hn_le_pow : n ≤ 2 ^ k := (le_max_left n 2).trans (Nat.le_pow_clog (by norm_num) (max n 2))
  let α' : Fin (2 ^ k) → Type _ := fun j ↦ (h : PLift (j.val < n)) → α ⟨j.val, h.down⟩
  let emb_j : ∀ (j : Fin (2 ^ k)) (hj : j.val < n), α ⟨j.val, hj⟩ → α' j :=
    fun _ _ x _ ↦ x
  have hemb_meas : ∀ (j : Fin (2 ^ k)) (hj : j.val < n), Measurable (emb_j j hj) := fun _ _ ↦
    Measurable.of_eval fun _ ↦ measurable_id
  let μ' : ∀ j, Measure (α' j) := fun j ↦
    if hj : j.val < n then (μ ⟨j.val, hj⟩).map (emb_j j hj)
    else Measure.dirac fun h ↦ absurd h.down hj
  have hprob' : ∀ j, IsProbabilityMeasure (μ' j) := fun j ↦ by
    dsimp only [μ']; split_ifs with hj
    · exact (Measure.isProbabilityMeasure_map_iff (hemb_meas j hj).aemeasurable).mpr inferInstance
    · infer_instance
  let proj : (∀ j : Fin (2 ^ k), α' j) → (∀ i : Fin n, α i) := fun z' i ↦
    z' ⟨i.val, lt_of_lt_of_le i.isLt hn_le_pow⟩ (PLift.up i.isLt)
  have hproj_meas : Measurable proj := Measurable.of_eval fun i ↦
    (measurable_pi_apply (PLift.up i.isLt)).comp
      (measurable_pi_apply (⟨i.val, lt_of_lt_of_le i.isLt hn_le_pow⟩ : Fin (2 ^ k)))
  have hproj_mp : MeasurePreserving proj (Measure.pi μ') (Measure.pi μ) := by
    refine ⟨hproj_meas, (Measure.pi_eq fun s hs ↦ ?_).symm⟩
    rw [Measure.map_apply hproj_meas (MeasurableSet.univ_pi hs)]
    let s' : ∀ j : Fin (2 ^ k), Set (α' j) := fun j ↦
      if hj : j.val < n then (fun f : α' j ↦ f (PLift.up hj)) ⁻¹' s ⟨j.val, hj⟩ else Set.univ
    have hs'_meas : ∀ j, MeasurableSet (s' j) := fun j ↦ by
      dsimp only [s']; split_ifs with hj
      · exact measurable_pi_apply (PLift.up hj) (hs ⟨j.val, hj⟩)
      · exact MeasurableSet.univ
    have hpre : proj ⁻¹' (Set.univ.pi s) = Set.univ.pi s' := by
      ext z'
      simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_true_left, proj, s']
      refine ⟨fun h j ↦ ?_, fun h i ↦ ?_⟩
      · split_ifs with hj
        · exact h ⟨j.val, hj⟩
        · trivial
      · have hi : i.val < 2 ^ k := lt_of_lt_of_le i.isLt hn_le_pow
        have hmem := h ⟨i.val, hi⟩
        simp only [i.isLt, ↓reduceDIte] at hmem
        exact hmem
    rw [hpre, Measure.pi_pi]
    have hprod_split : (∏ j : Fin (2 ^ k), μ' j (s' j)) =
        (∏ j ∈ Finset.univ.filter (fun j : Fin (2 ^ k) ↦ j.val < n), μ' j (s' j)) *
        (∏ j ∈ Finset.univ.filter (fun j : Fin (2 ^ k) ↦ ¬ j.val < n), μ' j (s' j)) :=
      (Finset.prod_filter_mul_prod_filter_not _ _ _).symm
    rw [hprod_split]
    have hprod2 : (∏ j ∈ Finset.univ.filter (fun j : Fin (2 ^ k) ↦ ¬ j.val < n), μ' j (s' j)) =
        1 := by
      refine Finset.prod_eq_one fun j hj ↦ ?_
      have hnot : ¬ j.val < n := (Finset.mem_filter.mp hj).2
      dsimp only [μ', s']
      simp only [hnot, ↓reduceDIte, Measure.dirac_apply' _ MeasurableSet.univ]
      simp
    rw [hprod2, mul_one]
    refine Finset.prod_bij
      (fun (j : Fin (2 ^ k)) (hj : j ∈ Finset.univ.filter (fun j : Fin (2 ^ k) ↦ j.val < n)) ↦
        (⟨j.val, (Finset.mem_filter.mp hj).2⟩ : Fin n))
      (fun _ _ ↦ Finset.mem_univ _)
      (fun _ _ _ _ heq ↦ Fin.ext (by simpa using congrArg Fin.val heq))
      (fun i _ ↦ ⟨⟨i.val, lt_of_lt_of_le i.isLt hn_le_pow⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.isLt⟩, rfl⟩)
      (fun j hj ↦ ?_)
    have hj_lt : j.val < n := (Finset.mem_filter.mp hj).2
    have hs'_j : MeasurableSet (s' j) := hs'_meas j
    dsimp only [μ', s'] at hs'_j ⊢
    simp only [hj_lt, ↓reduceDIte] at hs'_j ⊢
    rw [Measure.map_apply (hemb_meas j hj_lt) hs'_j]
    rfl
  let g' : Fin (2 ^ k) → (∀ j : Fin (2 ^ k), α' j) → ℝ := fun j z' ↦
    if hj : j.val < n then g ⟨j.val, hj⟩ (proj z') else 0
  have hg' : ∀ j, Measurable (g' j) := fun j ↦ by
    dsimp only [g']; split_ifs with hj
    · exact (hg ⟨j.val, hj⟩).comp hproj_meas
    · exact measurable_const
  have hbdd' : ∀ j z', |g' j z'| ≤ B := fun j z' ↦ by
    dsimp only [g']; split_ifs with hj
    · exact hbdd ⟨j.val, hj⟩ (proj z')
    · rw [abs_zero]; exact hB
  have hproj_upd : ∀ (j : Fin (2 ^ k)) (hj : j.val < n) (z' : ∀ m, α' m) (w' : α' j),
      proj (Function.update z' j w') =
        Function.update (proj z') ⟨j.val, hj⟩ (w' (PLift.up hj)) := by
    intro j hj z' w'; ext m
    by_cases hmj : m = ⟨j.val, hj⟩
    · subst hmj; simp [proj]
    · have hne_k : (⟨m.val, lt_of_lt_of_le m.isLt hn_le_pow⟩ : Fin (2 ^ k)) ≠ j :=
        fun h' ↦ hmj (Fin.ext (by simpa using congrArg Fin.val h'))
      simp [proj, hne_k, hmj]
  have hdiff' : ∀ (i j : Fin (2 ^ k)) (z' : ∀ m, α' m) (w' : α' j),
      j ≠ i → |g' i (Function.update z' j w') - g' i z'| ≤ β := by
    intro i j z' w' hji
    dsimp only [g']; split_ifs with hi
    · by_cases hj : j.val < n
      · rw [hproj_upd j hj z' w']
        exact hdiff ⟨i.val, hi⟩ ⟨j.val, hj⟩ (proj z') _
          (fun h' ↦ hji (Fin.ext (by simpa using congrArg Fin.val h')))
      · have hupd_proj : proj (Function.update z' j w') = proj z' := by
          ext m
          have hne_k : (⟨m.val, lt_of_lt_of_le m.isLt hn_le_pow⟩ : Fin (2 ^ k)) ≠ j :=
            fun h' ↦ hj (h' ▸ m.isLt)
          simp only [proj, Function.update_of_ne hne_k]
        rw [hupd_proj, sub_self, abs_zero]; exact hβ
    · rw [sub_self, abs_zero]; exact hβ
  have hmean' : ∀ (i : Fin (2 ^ k)) (z' : ∀ j, α' j),
      ∫ w' : α' i, g' i (Function.update z' i w') ∂(μ' i) = 0 := by
    intro i z'
    dsimp only [g']; split_ifs with hi
    · dsimp only [μ']; simp only [hi, ↓reduceDIte]
      have hmeas_upd :
          Measurable (fun w' : α' i ↦ g ⟨i.val, hi⟩ (proj (Function.update z' i w'))) :=
        (hg ⟨i.val, hi⟩).comp (hproj_meas.comp (measurable_update' (a := i) |>.comp
          (measurable_const.prodMk measurable_id)))
      rw [integral_map (hemb_meas i hi).aemeasurable hmeas_upd.aestronglyMeasurable]
      have hupd_up : ∀ w : α ⟨i.val, hi⟩,
          proj (Function.update z' i (emb_j i hi w)) = Function.update (proj z') ⟨i.val, hi⟩ w :=
        fun w ↦ hproj_upd i hi z' (emb_j i hi w)
      simp_rw [hupd_up]; exact hmean ⟨i.val, hi⟩ (proj z')
    · exact integral_zero _ _
  have htop_bdd' : ∀ (i : Fin (2 ^ k)) (z' : ∀ j, α' j),
      |dyadicLevelFun μ' g' k i z'| ≤ Mtop := by
    intro i z'
    rw [dyadicLevelFun_top,
      condBlockExpect_univ_erase_eq_integral_update μ' (hg' i) (hbdd' i) i z']
    dsimp only [g']; split_ifs with hi
    · simp_rw [hproj_upd i hi _ (z' i)]
      have hmeas_w : Measurable (fun z : ∀ m : Fin n, α m ↦
          g ⟨i.val, hi⟩ (Function.update z ⟨i.val, hi⟩ (z' i (PLift.up hi)))) :=
        (hg ⟨i.val, hi⟩).comp (measurable_update' (a := (⟨i.val, hi⟩ : Fin n)) |>.comp
          (measurable_id.prodMk measurable_const))
      have hsm : AEStronglyMeasurable (fun z : ∀ m : Fin n, α m ↦
          g ⟨i.val, hi⟩ (Function.update z ⟨i.val, hi⟩ (z' i (PLift.up hi))))
          ((Measure.pi μ').map proj) := by
        rw [hproj_mp.map_eq]; exact hmeas_w.aestronglyMeasurable
      rw [← integral_map hproj_meas.aemeasurable hsm, hproj_mp.map_eq]
      exact htop ⟨i.val, hi⟩ (z' i (PLift.up hi))
    · simp [hMtop]
  let S_n : Finset (Fin (2 ^ k)) := Finset.univ.filter fun j : Fin (2 ^ k) ↦ j.val < n
  have hSn_card : S_n.card = n := by
    rw [← Fintype.card_fin n]
    refine Finset.card_bij
      (fun (j : Fin (2 ^ k)) (hj : j ∈ S_n) ↦ (⟨j.val, (Finset.mem_filter.mp hj).2⟩ : Fin n))
      (fun _ _ ↦ Finset.mem_univ _)
      (fun _ _ _ _ heq ↦ Fin.ext (by simpa using congrArg Fin.val heq))
      (fun i _ ↦ ⟨⟨i.val, lt_of_lt_of_le i.isLt hn_le_pow⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.isLt⟩, rfl⟩)
  have hsum_proj : ∀ z' : ∀ j : Fin (2 ^ k), α' j,
      ∑ j ∈ S_n, g' j z' = ∑ i : Fin n, g i (proj z') := by
    intro z'
    refine Finset.sum_bij
      (fun (j : Fin (2 ^ k)) (hj : j ∈ S_n) ↦ (⟨j.val, (Finset.mem_filter.mp hj).2⟩ : Fin n))
      (fun _ _ ↦ Finset.mem_univ _)
      (fun _ _ _ _ heq ↦ Fin.ext (by simpa using congrArg Fin.val heq))
      (fun i _ ↦ ⟨⟨i.val, lt_of_lt_of_le i.isLt hn_le_pow⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.isLt⟩, rfl⟩)
      (fun j hj ↦ by
        have hj_lt : j.val < n := (Finset.mem_filter.mp hj).2
        dsimp only [g']; simp only [hj_lt, ↓reduceDIte])
  have hpull_int : ∫ z, |∑ i : Fin n, g i z| ^ q ∂(Measure.pi μ) =
      ∫ z', |∑ j ∈ S_n, g' j z'| ^ q ∂(Measure.pi μ') := by
    have hsm : AEStronglyMeasurable (fun z : ∀ i : Fin n, α i ↦ |∑ i : Fin n, g i z| ^ q)
        ((Measure.pi μ').map proj) := by
      rw [hproj_mp.map_eq]
      exact ((Finset.measurable_sum Finset.univ fun i _ ↦ hg i).norm.pow_const q
        ).aestronglyMeasurable
    rw [← hproj_mp.map_eq, integral_map hproj_meas.aemeasurable hsm]
    exact integral_congr_ae (ae_of_all _ fun z' ↦ by dsimp only; rw [hsum_proj z'])
  rw [hpull_int]
  have htele : ∀ z' : ∀ j : Fin (2 ^ k), α' j,
      ∑ j ∈ S_n, g' j z' =
        (∑ j ∈ S_n, dyadicLevelFun μ' g' k j z') +
        ∑ l ∈ Finset.Icc 1 k, ∑ j ∈ S_n,
          (dyadicLevelFun μ' g' (l - 1) j z' - dyadicLevelFun μ' g' l j z') := by
    intro z'
    rw [Finset.sum_comm, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hsum_l : ∀ m : ℕ, 1 ≤ m →
        ∑ l ∈ Finset.Icc 1 m,
          (dyadicLevelFun μ' g' (l - 1) j z' - dyadicLevelFun μ' g' l j z') =
        dyadicLevelFun μ' g' 0 j z' - dyadicLevelFun μ' g' m j z' := by
      intro m hm
      induction m with
      | zero => omega
      | succ m ihm =>
        rcases eq_or_lt_of_le (Nat.zero_le m) with rfl | hm'
        · simp [Finset.Icc_self]
        · have hIcc : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
            ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
          rw [hIcc, Finset.sum_insert (by simp), ihm hm']; simp
    rw [hsum_l k hk_pos, dyadicLevelFun_zero]; ring
  have hmeas_lvl' : ∀ m j, Measurable (dyadicLevelFun μ' g' m j) := fun m j ↦ by
    rw [dyadicLevelFun_def]; exact measurable_condBlockExpect μ' _ (hg' j)
  have hbdd_lvl' : ∀ m j z', |dyadicLevelFun μ' g' m j z'| ≤ B := fun m j z' ↦ by
    rw [dyadicLevelFun_apply]; exact abs_condBlockExpect_le μ' _ (hg' j) (hbdd' j) z'
  have htri_all := triangle_eLpNorm_finset_sum (μ := Measure.pi μ') (Finset.range (k + 1))
    (f := fun idx : ℕ ↦ fun z' ↦
      if idx = 0 then ∑ j ∈ S_n, dyadicLevelFun μ' g' k j z'
      else ∑ j ∈ S_n, (dyadicLevelFun μ' g' (idx - 1) j z' - dyadicLevelFun μ' g' idx j z'))
    (fun idx _ ↦ by
      split_ifs
      · exact Finset.measurable_sum S_n fun j _ ↦ hmeas_lvl' k j
      · exact Finset.measurable_sum S_n fun j _ ↦
          (hmeas_lvl' (idx - 1) j).sub (hmeas_lvl' idx j))
    (M := (S_n.card : ℝ) * (2 * B)) (by positivity)
    (fun idx _ z' ↦ by
      split_ifs
      · refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        calc ∑ j ∈ S_n, |dyadicLevelFun μ' g' k j z'|
            ≤ ∑ _j ∈ S_n, (2 * B) := Finset.sum_le_sum fun j _ ↦
              (hbdd_lvl' k j z').trans (by linarith)
          _ = (S_n.card : ℝ) * (2 * B) := by simp
      · refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        calc ∑ j ∈ S_n, |dyadicLevelFun μ' g' (idx - 1) j z' - dyadicLevelFun μ' g' idx j z'|
            ≤ ∑ _j ∈ S_n, (2 * B) := Finset.sum_le_sum fun j _ ↦ by
              calc |dyadicLevelFun μ' g' (idx - 1) j z' - dyadicLevelFun μ' g' idx j z'|
                  ≤ |dyadicLevelFun μ' g' (idx - 1) j z'| + |dyadicLevelFun μ' g' idx j z'| :=
                    abs_sub _ _
                _ ≤ B + B := add_le_add (hbdd_lvl' (idx - 1) j z') (hbdd_lvl' idx j z')
                _ = 2 * B := by ring
          _ = (S_n.card : ℝ) * (2 * B) := by simp)
    hq1
  have hsum_range : ∀ z',
      (∑ idx ∈ Finset.range (k + 1),
        if idx = 0 then ∑ j ∈ S_n, dyadicLevelFun μ' g' k j z'
        else ∑ j ∈ S_n, (dyadicLevelFun μ' g' (idx - 1) j z' - dyadicLevelFun μ' g' idx j z')) =
      ∑ j ∈ S_n, g' j z' := fun z' ↦ by
    rw [Finset.sum_range_succ', ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), add_comm]
    have hshift : (∑ x ∈ Finset.range k,
        if x + 1 = 0 then ∑ j ∈ S_n, dyadicLevelFun μ' g' k j z'
        else ∑ j ∈ S_n,
          (dyadicLevelFun μ' g' (x + 1 - 1) j z' - dyadicLevelFun μ' g' (x + 1) j z')) =
        ∑ l ∈ Finset.Icc 1 k, ∑ j ∈ S_n,
          (dyadicLevelFun μ' g' (l - 1) j z' - dyadicLevelFun μ' g' l j z') :=
      Finset.sum_bij (fun x _ ↦ x + 1)
        (fun x hx ↦ Finset.mem_Icc.mpr ⟨by omega, by have := Finset.mem_range.mp hx; omega⟩)
        (fun _ _ _ _ h ↦ by omega)
        (fun l hl ↦ ⟨l - 1, Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hl; omega),
          by have := Finset.mem_Icc.mp hl; omega⟩)
        (fun _ _ ↦ by simp)
    rw [hshift, ← htele z']
  simp_rw [hsum_range] at htri_all
  rw [Finset.sum_range_succ', add_comm] at htri_all
  simp only [↓reduceIte] at htri_all
  have htop_est := moment_dyadic_top_sum_le μ' hg' hMtop hbdd' htop_bdd' hmean' hq S_n
  rw [hSn_card] at htop_est
  have hpow_le_Sn : (2 : ℝ) ^ (k - 1) ≤ (S_n.card : ℝ) := by
    rw [hSn_card]
    rcases eq_or_lt_of_le (show 1 ≤ n from hn_pos) with rfl | hn2
    · have hk_eq : k = 1 := by dsimp [k]; decide
      simp [hk_eq]
    · have hmax : max n 2 = n := Nat.max_eq_left hn2
      have hlt : 2 ^ (k - 1) < n := by
        have := (Nat.lt_clog_iff_pow_lt (b := 2) (by norm_num)).mp
          (show k - 1 < Nat.clog 2 (max n 2) by omega)
        rwa [hmax] at this
      exact_mod_cast hlt.le
  have hlevel_le : ∀ l ∈ Finset.Icc 1 k,
      (∫ z', |∑ j ∈ S_n, (dyadicLevelFun μ' g' (l - 1) j z' - dyadicLevelFun μ' g' l j z')| ^ q
        ∂(Measure.pi μ')) ^ (1 / q) ≤
      32 * bblmKappa * q * (n : ℝ) * β := fun l hl_mem ↦ by
    have hl1 : 1 ≤ l := (Finset.mem_Icc.mp hl_mem).1
    have hlk : l ≤ k := (Finset.mem_Icc.mp hl_mem).2
    simpa only [hSn_card] using
      moment_dyadic_level_sum_le hl1 hlk μ' hg' hB hbdd' hβ hdiff' hmean' hq S_n hpow_le_Sn
  have hsum_levels : ∑ x ∈ Finset.range k,
      (∫ z', |if x + 1 = 0 then ∑ j ∈ S_n, dyadicLevelFun μ' g' k j z'
        else ∑ j ∈ S_n,
          (dyadicLevelFun μ' g' (x + 1 - 1) j z' - dyadicLevelFun μ' g' (x + 1) j z')| ^ q
        ∂(Measure.pi μ')) ^ (1 / q) ≤
      32 * bblmKappa * q * (n : ℝ) * β * (k : ℝ) := by
    have hshift : (∑ x ∈ Finset.range k,
        (∫ z', |if x + 1 = 0 then ∑ j ∈ S_n, dyadicLevelFun μ' g' k j z'
          else ∑ j ∈ S_n,
            (dyadicLevelFun μ' g' (x + 1 - 1) j z' - dyadicLevelFun μ' g' (x + 1) j z')| ^ q
          ∂(Measure.pi μ')) ^ (1 / q)) =
        ∑ l ∈ Finset.Icc 1 k,
          (∫ z',
            |∑ j ∈ S_n, (dyadicLevelFun μ' g' (l - 1) j z' - dyadicLevelFun μ' g' l j z')| ^ q
            ∂(Measure.pi μ')) ^ (1 / q) :=
      Finset.sum_bij (fun x _ ↦ x + 1)
        (fun x hx ↦ Finset.mem_Icc.mpr ⟨by omega, by have := Finset.mem_range.mp hx; omega⟩)
        (fun _ _ _ _ h ↦ by omega)
        (fun l hl ↦ ⟨l - 1, Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hl; omega),
          by have := Finset.mem_Icc.mp hl; omega⟩)
        (fun _ _ ↦ by simp)
    rw [hshift]
    calc ∑ l ∈ Finset.Icc 1 k,
          (∫ z',
            |∑ j ∈ S_n, (dyadicLevelFun μ' g' (l - 1) j z' - dyadicLevelFun μ' g' l j z')| ^ q
            ∂(Measure.pi μ')) ^ (1 / q)
        ≤ ∑ _l ∈ Finset.Icc 1 k, (32 * bblmKappa * q * (n : ℝ) * β) :=
          Finset.sum_le_sum hlevel_le
      _ = 32 * bblmKappa * q * (n : ℝ) * β * (k : ℝ) := by
          rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul, mul_comm]
  exact htri_all.trans (add_le_add htop_est hsum_levels)

/-- **Bousquet--Klochkov--Zhivotovskiy (COLT 2020, Theorem 4) $L^q$ Moment Bound**:
uniform-envelope specialization of `moment_sum_condMeanZero_boundedDiff_of_topBound` when
`|g i z| ≤ M` pointwise. -/
theorem moment_sum_condMeanZero_boundedDiff {n : ℕ} {α : Fin n → Type*}
    [∀ i, MeasurableSpace (α i)] (μ : ∀ i, Measure (α i)) [∀ i, IsProbabilityMeasure (μ i)]
    {g : Fin n → (∀ i, α i) → ℝ} (hg : ∀ i, Measurable (g i))
    {M : ℝ} (hM : 0 ≤ M) (hbdd : ∀ i z, |g i z| ≤ M)
    {β : ℝ} (hβ : 0 ≤ β)
    (hdiff : ∀ (i j : Fin n) (z : ∀ m, α m) (w : α j),
      j ≠ i → |g i (Function.update z j w) - g i z| ≤ β)
    (hmean : ∀ (i : Fin n) (z : ∀ j, α j),
      ∫ w : α i, g i (Function.update z i w) ∂(μ i) = 0)
    {q : ℝ} (hq : 2 ≤ q) :
    (∫ z, |∑ i : Fin n, g i z| ^ q ∂(Measure.pi μ)) ^ (1 / q) ≤
      (2 : ℝ) ^ (1 / q) * Real.sqrt (2 * bblmKappa * q * (n : ℝ)) * (2 * M) +
        32 * bblmKappa * q * (n : ℝ) * β * (Nat.clog 2 (max n 2) : ℝ) := by
  refine moment_sum_condMeanZero_boundedDiff_of_topBound μ hg hM hM hβ hbdd ?_ hdiff hmean hq
  intro i w
  have hint : Integrable (fun z : ∀ j, α j ↦ g i (Function.update z i w)) (Measure.pi μ) :=
    Integrable.of_bound
      ((hg i).comp (measurable_update' (a := i) |>.comp
        (measurable_id.prodMk measurable_const))).aestronglyMeasurable
      M (ae_of_all _ fun _ ↦ hbdd i _)
  calc |∫ z, g i (Function.update z i w) ∂(Measure.pi μ)|
      ≤ ∫ z, |g i (Function.update z i w)| ∂(Measure.pi μ) := abs_integral_le_integral_abs
    _ ≤ ∫ _ : ∀ j, α j, M ∂(Measure.pi μ) :=
        integral_mono hint.abs (integrable_const M) fun _ ↦ hbdd i _
    _ = M := by rw [integral_const, probReal_univ, one_smul]

/-- Specialized corollary of `moment_sum_condMeanZero_boundedDiff` with the leading factor
simplified via `2 ^ (1 / q) ≤ √2` for `q ≥ 2`. -/
theorem moment_sum_condMeanZero_boundedDiff_self {n : ℕ} {α : Fin n → Type*}
    [∀ i, MeasurableSpace (α i)] (μ : ∀ i, Measure (α i)) [∀ i, IsProbabilityMeasure (μ i)]
    {g : Fin n → (∀ i, α i) → ℝ} (hg : ∀ i, Measurable (g i))
    {M β : ℝ} (hM : 0 ≤ M) (hβ : 0 ≤ β)
    (hbdd : ∀ i z, |g i z| ≤ M)
    (hdiff : ∀ (i j : Fin n) (z : ∀ m, α m) (w : α j),
      j ≠ i → |g i (Function.update z j w) - g i z| ≤ β)
    (hmean : ∀ (i : Fin n) (z : ∀ j, α j),
      ∫ w : α i, g i (Function.update z i w) ∂(μ i) = 0)
    {q : ℝ} (hq : 2 ≤ q) :
    (∫ z, |∑ i : Fin n, g i z| ^ q ∂(Measure.pi μ)) ^ (1 / q) ≤
      4 * Real.sqrt (bblmKappa * q * (n : ℝ)) * M +
        32 * bblmKappa * q * (n : ℝ) * β * (Nat.clog 2 (max n 2) : ℝ) := by
  refine (moment_sum_condMeanZero_boundedDiff μ hg hM hbdd hβ hdiff hmean hq).trans ?_
  have h2q : (2 : ℝ) ^ (1 / q) ≤ Real.sqrt 2 := two_rpow_one_div_le_sqrt_two hq
  have hsq : Real.sqrt 2 * Real.sqrt (2 * bblmKappa * q * (n : ℝ)) =
      2 * Real.sqrt (bblmKappa * q * (n : ℝ)) := by
    rw [← Real.sqrt_mul zero_le_two,
      show 2 * (2 * bblmKappa * q * (n : ℝ)) = 2 ^ 2 * (bblmKappa * q * (n : ℝ)) by ring,
      Real.sqrt_mul (sq_nonneg 2), Real.sqrt_sq zero_le_two]
  have hle1 : (2 : ℝ) ^ (1 / q) * Real.sqrt (2 * bblmKappa * q * (n : ℝ)) * (2 * M) ≤
      4 * Real.sqrt (bblmKappa * q * (n : ℝ)) * M := by
    calc (2 : ℝ) ^ (1 / q) * Real.sqrt (2 * bblmKappa * q * (n : ℝ)) * (2 * M)
        ≤ Real.sqrt 2 * Real.sqrt (2 * bblmKappa * q * (n : ℝ)) * (2 * M) := by gcongr
      _ = 4 * Real.sqrt (bblmKappa * q * (n : ℝ)) * M := by rw [hsq]; ring
  linarith

/-! ### 5. Domain-Authentic Non-Vacuity and Sharpness Witnesses -/

/-- Domain-authentic `[Nontrivial]` witness for `moment_sum_condMeanZero_boundedDiff` on
`Fin 2 → ℝ` equipped with the product Rademacher law: `g i z = max (-1) (min 1 (z i))` satisfies
all hypotheses with `M = 1` and `β = 0` and has strictly positive `L^q` moment for every
`q ≥ 2`. -/
theorem exists_nontrivial_condMeanZero_boundedDiff_witness :
    ∃ g : Fin 2 → (Fin 2 → ℝ) → ℝ,
      (∀ i, Measurable (g i)) ∧
      (∀ i z, |g i z| ≤ 1) ∧
      (∀ (i j : Fin 2) (z : Fin 2 → ℝ) (w : ℝ),
        j ≠ i → |g i (Function.update z j w) - g i z| ≤ 0) ∧
      (∀ (i : Fin 2) (z : Fin 2 → ℝ),
        ∫ w : ℝ, g i (Function.update z i w) ∂TauCeti.Probability.rademacherMeasure = 0) ∧
      ∀ q : ℝ, 2 ≤ q →
        0 < (∫ z, |∑ i : Fin 2, g i z| ^ q
          ∂(Measure.pi fun _ : Fin 2 ↦ TauCeti.Probability.rademacherMeasure)) ^ (1 / q) := by
  let g : Fin 2 → (Fin 2 → ℝ) → ℝ := fun i z ↦ max (-1) (min 1 (z i))
  refine ⟨g, fun i ↦ measurable_const.max (measurable_const.min (measurable_pi_apply i)),
    fun i z ↦ ?_, fun i j z w hji ↦ ?_, fun i z ↦ ?_, fun q hq ↦ ?_⟩
  · rw [abs_le]
    exact ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩
  · simp [g, hji.symm]
  · simp only [g, Function.update_self, TauCeti.Probability.integral_rademacherMeasure,
      smul_eq_mul]
    norm_num
  · have hq0 : 0 < q := by linarith
    let μ : Fin 2 → Measure ℝ := fun _ ↦ TauCeti.Probability.rademacherMeasure
    let P : Measure (Fin 2 → ℝ) := Measure.pi μ
    have hrad_ae : ∀ᵐ y ∂TauCeti.Probability.rademacherMeasure, y ∈ ({(-1 : ℝ), 1} : Set ℝ) := by
      rw [ae_iff]
      have h1 : TauCeti.Probability.rademacherMeasure {(-1 : ℝ), 1} = 1 := by
        rw [TauCeti.Probability.rademacherMeasure_eq]
        simp only [one_div, add_apply, smul_apply, measurableSet_insert,
          MeasurableSet.singleton, Measure.dirac_apply', mem_insert_iff, mem_singleton_iff,
          true_or, indicator_of_mem, Pi.one_apply, ENNReal.smul_one, ne_eq,
          OfNat.ofNat_ne_zero, not_false_eq_true, ENNReal.coe_inv, ENNReal.coe_ofNat, or_true]
        exact ENNReal.inv_two_add_inv_two
      change TauCeti.Probability.rademacherMeasure ({(-1 : ℝ), 1} : Set ℝ)ᶜ = 0
      rw [prob_compl_eq_one_sub (by measurability), h1, tsub_self]
    have hint_P : ∀ (φ : (Fin 2 → ℝ) → ℝ), Measurable φ →
        ∫ x, φ x ∂P = (1 / 4 : ℝ) * (φ ![(-1 : ℝ), -1] + φ ![(-1 : ℝ), 1] +
          φ ![(1 : ℝ), -1] + φ ![(1 : ℝ), 1]) := fun φ hφ ↦ by
      let e : (Fin 2 → ℝ) ≃ᵐ ℝ × ℝ := MeasurableEquiv.finTwoArrow
      have hmp : MeasurePreserving e P
          (TauCeti.Probability.rademacherMeasure.prod TauCeti.Probability.rademacherMeasure) := by
        have hcomp := ((MeasurePreserving.id _).prod
          (measurePreserving_piUnique
            (fun _ : Fin 1 ↦ TauCeti.Probability.rademacherMeasure))).comp
            (measurePreserving_piFinSuccAbove μ 0)
        convert hcomp using 1; ext x <;> rfl
      have hinv : ∀ p : ℝ × ℝ, e.symm p = ![p.1, p.2] := fun p ↦ by
        ext i; fin_cases i <;> simp [e, MeasurableEquiv.finTwoArrow]
      have hgm : Integrable (fun p : ℝ × ℝ ↦ φ (e.symm p))
          (TauCeti.Probability.rademacherMeasure.prod TauCeti.Probability.rademacherMeasure) := by
        have hfin_supp : ∀ᵐ p ∂(TauCeti.Probability.rademacherMeasure.prod
            TauCeti.Probability.rademacherMeasure),
            p ∈ ({(-1 : ℝ), 1} : Set ℝ) ×ˢ ({(-1 : ℝ), 1} : Set ℝ) := by
          rw [Measure.ae_prod_mem_iff_ae_ae_mem (by measurability)]
          filter_upwards [hrad_ae] with a ha; filter_upwards [hrad_ae] with b hb; exact ⟨ha, hb⟩
        let C := max (max |φ ![(-1 : ℝ), -1]| |φ ![(-1 : ℝ), 1]|)
          (max |φ ![(1 : ℝ), -1]| |φ ![(1 : ℝ), 1]|)
        refine Integrable.of_bound (hφ.comp e.symm.measurable).aestronglyMeasurable C ?_
        filter_upwards [hfin_supp] with ⟨a, b⟩ ⟨hp1, hp2⟩
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp1 hp2
        rw [hinv, Real.norm_eq_abs]
        rcases hp1 with rfl | rfl <;> rcases hp2 with rfl | rfl <;> simp only [C]
        · exact le_max_of_le_left (le_max_left _ _)
        · exact le_max_of_le_left (le_max_right _ _)
        · exact le_max_of_le_right (le_max_left _ _)
        · exact le_max_of_le_right (le_max_right _ _)
      rw [← (hmp.symm e).integral_comp' φ, integral_prod _ hgm]
      simp_rw [TauCeti.Probability.integral_rademacherMeasure, smul_eq_mul, hinv]; ring
    have hmeas_int : Measurable (fun z : Fin 2 → ℝ ↦ |∑ i : Fin 2, g i z| ^ q) :=
      (continuous_abs.measurable.comp (Finset.measurable_sum Finset.univ fun i _ ↦
        measurable_const.max (measurable_const.min (measurable_pi_apply i)))).pow_const q
    change 0 < (∫ z, |∑ i : Fin 2, g i z| ^ q ∂P) ^ (1 / q)
    rw [hint_P (fun z ↦ |∑ i : Fin 2, g i z| ^ q) hmeas_int]
    simp only [g, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    norm_num [Real.zero_rpow hq0.ne']
    exact Real.rpow_pos_of_pos (by positivity) _

/-- Negative sharpness witness: when `M = 1` and `β = 2 / n` for `n ≥ 1`, there is no universal
constant `C > 0` independent of `n` such that `‖∑_{i=0}^{n-1} g_i‖_{L^q} ≤ C * (q * n * β)` holds
for all `q ≥ 2` without the `√(q * n) * M` term. -/
theorem not_forall_moment_sum_condMeanZero_boundedDiff_without_log :
    ¬ ∃ C > 0, ∀ (n : ℕ), 1 ≤ n →
      ∀ (g : Fin n → (Fin n → ℝ) → ℝ),
        (∀ i, Measurable (g i)) →
        (∀ i z, |g i z| ≤ 1) →
        (∀ (i j : Fin n) (z : Fin n → ℝ) (w : ℝ),
          j ≠ i → |g i (Function.update z j w) - g i z| ≤ 2 / (n : ℝ)) →
        (∀ (i : Fin n) (z : Fin n → ℝ),
          ∫ w : ℝ, g i (Function.update z i w) ∂TauCeti.Probability.rademacherMeasure = 0) →
        ∀ q : ℝ, 2 ≤ q →
          (∫ z, |∑ i : Fin n, g i z| ^ q
            ∂(Measure.pi fun _ : Fin n ↦ TauCeti.Probability.rademacherMeasure)) ^ (1 / q) ≤
            C * (q * (n : ℝ) * (2 / (n : ℝ))) := by
  rintro ⟨C, hC0, hbound⟩
  let N : ℕ := (Nat.ceil (4 * C) + 1) ^ 2
  have hN1 : 1 ≤ N := Nat.one_le_pow _ _ (by omega)
  let μ : Fin N → Measure ℝ := fun _ ↦ TauCeti.Probability.rademacherMeasure
  let P : Measure (Fin N → ℝ) := Measure.pi μ
  let g : Fin N → (Fin N → ℝ) → ℝ := fun i z ↦ max (-1) (min 1 (z i))
  have hg_meas : ∀ i, Measurable (g i) := fun i ↦
    measurable_const.max (measurable_const.min (measurable_pi_apply i))
  have hg_bdd : ∀ i z, |g i z| ≤ 1 := fun i z ↦ by
    rw [abs_le]; exact ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩
  have hg_diff : ∀ (i j : Fin N) (z : Fin N → ℝ) (w : ℝ),
      j ≠ i → |g i (Function.update z j w) - g i z| ≤ 2 / (N : ℝ) := fun i j z w hji ↦ by
    simp only [g, Function.update_of_ne hji.symm, sub_self, abs_zero]; positivity
  have hg_mean : ∀ (i : Fin N) (z : Fin N → ℝ),
      ∫ w : ℝ, g i (Function.update z i w) ∂TauCeti.Probability.rademacherMeasure = 0 :=
    fun i z ↦ by
      simp only [g, Function.update_self, TauCeti.Probability.integral_rademacherMeasure,
        smul_eq_mul]
      norm_num
  have hspec := hbound N hN1 g hg_meas hg_bdd hg_diff hg_mean 2 le_rfl
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [show C * (2 * (N : ℝ) * (2 / (N : ℝ))) = 4 * C by field_simp; ring] at hspec
  have hrad_ae : ∀ i : Fin N, ∀ᵐ z ∂P, z i = -1 ∨ z i = 1 := by
    intro i
    have h1 : TauCeti.Probability.rademacherMeasure {(-1 : ℝ), 1} = 1 := by
      rw [TauCeti.Probability.rademacherMeasure_eq]
      simp only [one_div, add_apply, smul_apply, measurableSet_insert,
        MeasurableSet.singleton, Measure.dirac_apply', mem_insert_iff, mem_singleton_iff,
        true_or, indicator_of_mem, Pi.one_apply, ENNReal.smul_one, ne_eq,
        OfNat.ofNat_ne_zero, not_false_eq_true, ENNReal.coe_inv, ENNReal.coe_ofNat, or_true]
      exact ENNReal.inv_two_add_inv_two
    have hae0 : ∀ᵐ y ∂TauCeti.Probability.rademacherMeasure, y ∈ ({(-1 : ℝ), 1} : Set ℝ) := by
      rw [ae_iff]
      change TauCeti.Probability.rademacherMeasure ({(-1 : ℝ), 1} : Set ℝ)ᶜ = 0
      rw [prob_compl_eq_one_sub (by measurability), h1, tsub_self]
    exact (measurePreserving_eval μ i).quasiMeasurePreserving.ae
      (hae0.mono fun y hy ↦ by simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using hy)
  have hint_sq : ∫ z, |∑ i : Fin N, g i z| ^ (2 : ℝ) ∂P = (N : ℝ) := by
    have hae_sq : (fun z ↦ |∑ i : Fin N, g i z| ^ (2 : ℝ)) =ᵐ[P]
        fun z ↦ ∑ i : Fin N, ∑ j : Fin N, z i * z j := by
      filter_upwards [ae_all_iff.mpr hrad_ae] with z hz
      have hsum_eq : ∑ i : Fin N, g i z = ∑ i : Fin N, z i :=
        Finset.sum_congr rfl fun i _ ↦ by rcases hz i with h | h <;> simp [g, h]
      rw [hsum_eq, Real.rpow_two, sq_abs, sq, Finset.sum_mul]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.mul_sum _ _ _
    have hint_pair : ∀ i j : Fin N, Integrable (fun z : Fin N → ℝ ↦ z i * z j) P := by
      intro i j
      refine Integrable.of_bound
        ((measurable_pi_apply i).mul (measurable_pi_apply j)).aestronglyMeasurable 1 ?_
      filter_upwards [hrad_ae i, hrad_ae j] with z hi hj
      rw [Real.norm_eq_abs, abs_mul]
      rcases hi with h1 | h1 <;> rcases hj with h2 | h2 <;> simp [h1, h2]
    rw [integral_congr_ae hae_sq, integral_finsetSum _ fun i _ ↦
      integrable_finsetSum _ fun j _ ↦ hint_pair i j]
    have hdiag : ∀ i j : Fin N, ∫ z : Fin N → ℝ, z i * z j ∂P = if i = j then 1 else 0 := by
      intro i j
      by_cases hij : i = j
      · subst hij; simp only [ite_true]
        have hae1 : (fun z : Fin N → ℝ ↦ z i * z i) =ᵐ[P] fun _ ↦ (1 : ℝ) := by
          filter_upwards [hrad_ae i] with z hz
          rcases hz with h | h <;> norm_num [h]
        rw [integral_congr_ae hae1, integral_const, probReal_univ, one_smul]
      · simp only [hij, ite_false]
        rw [← TauCeti.integral_integral_update_pi μ i (hint_pair i j)]
        refine integral_eq_zero_of_ae (ae_of_all _ fun z ↦ ?_)
        have hupd_eq : ∀ y : ℝ, Function.update z i y i * Function.update z i y j = y * z j :=
          fun y ↦ by rw [Function.update_self, Function.update_of_ne (Ne.symm hij)]
        simp_rw [hupd_eq]
        rw [integral_mul_const, TauCeti.Probability.integral_rademacherMeasure]; norm_num
    simp_rw [integral_finsetSum _ fun j _ ↦ hint_pair _ j, hdiag]; simp
  change (∫ z, |∑ i : Fin N, g i z| ^ (2 : ℝ) ∂P) ^ (1 / 2 : ℝ) ≤ 4 * C at hspec
  rw [hint_sq, ← Real.sqrt_eq_rpow] at hspec
  have hsqrtN : Real.sqrt (N : ℝ) = (Nat.ceil (4 * C) : ℝ) + 1 := by
    dsimp only [N]; push_cast; rw [Real.sqrt_sq (by positivity)]
  rw [hsqrtN] at hspec
  have hceil := Nat.le_ceil (4 * C)
  linarith

end ProbabilityTheory

end
