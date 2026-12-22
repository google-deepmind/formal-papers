module

public import PaperLib.Analysis.QDifference.Summability

import PaperLib.Analysis.QDifference.BorelContinuation
import PaperLib.Analysis.QDifference.LaplaceAcceleration
import PaperLib.Analysis.QDifference.SlopeFactorization
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Analytic Multisummability of Formal Solutions to Linear $q$-Difference Equations

This module proves the canonical multisummability theorem of Marotte and Zhang (2000) for formal
power-series solutions of linear analytic $q$-difference equations with integer Newton slopes,
establishes its meromorphic Laurent-operator extension, and proves unconditional base-case and
hypothesis-sharpness results, all under standard Lean axioms:

1. **Marotte–Zhang Multisummability Theorem
   (`QDifference.marotteZhang_isQGqSummable_of_integerSlopes`)**:
   for $q > 1$ and a linear analytic $q$-difference operator
   $L = \sum_{j=0}^n a_j \sigma_q^j \in (\mathbb{C}\{x\})[\sigma_q]$ with $a_0 \ne 0$, $a_n \ne 0$,
   and all Newton slopes in $\mathbb{Z}$, every formal power series $\hat f \in \mathbb{C}[[x]]$
   satisfying $L(\hat f) \in \mathbb{C}\{x\}$ is $Gq$-summable of multi-level order
   $\vec k(L) = \mathrm{sort}(\mathbb{Z}_{>0} \cap \mathcal{S}(L))$ (in particular convergent when
   $\vec k(L) = \emptyset$).
2. **Meromorphic Laurent-operator corollary
   (`QDifference.isQGqSummable_of_isConvergent_laurentOp`)**:
   extends Marotte–Zhang multisummability from $(\mathbb{C}\{x\})[\sigma_q]$ to operators
   $L \in (\mathbb{C}[x^{-1}]\{x\})[\sigma_q]$ with convergent Laurent-series coefficients by
   clearing denominators on the left with a monomial $x^N$.
3. **Unconditional order-zero base case (`QDifference.isQGqSummable_of_natDegree_eq_zero`)**:
   proves directly under standard Lean axioms that every order-zero convergent operator
   $L = a_0 \ne 0$ forces convergence (hence empty-level $Gq$-summability) of $\hat f$.
4. **Hypothesis-sharpness witnesses under standard Lean axioms**:
   - `QDifference.not_isQGqSummable_zero_op_witness`: dropping the non-degeneracy hypothesis
     $a_0 \ne 0$ allows $L = 0$, under which $\sum_{n \ge 0} q^{n^3} x^n$ satisfies $L(\hat f) = 0$
     while failing empty-level $Gq$-summability.
   - `QDifference.not_isQGqSummable_halfSlope_op_witness`: dropping the integer-slope hypothesis
     allows $L = x \sigma_q^2 - 1$, whose Newton slopes are $\{1/2, 1/2\}$ (so
     $\vec k(L) = \emptyset$), yet $\hat f(x) = \sum_{n \ge 0} q^{n(n-1)} x^n$ solves
     $L(\hat f) = -1 \in \mathbb{C}\{x\}$ while diverging everywhere.

## Main declarations

* `QDifference.marotteZhang_isQGqSummable_of_integerSlopes`: Marotte–Zhang (2000, §3.3.5)
  multisummability theorem for linear analytic $q$-difference equations with integer slopes.
* `QDifference.isQGqSummable_of_isConvergent_laurentOp`: meromorphic Laurent-operator corollary.
* `QDifference.isQGqSummable_of_natDegree_eq_zero`: order-zero base case under standard Lean
  axioms.
* `QDifference.not_isQGqSummable_zero_op_witness`,
  `QDifference.not_isQGqSummable_halfSlope_op_witness`: sharpness witnesses under standard Lean
  axioms.

## References

* Changgui Zhang, *On the positive powers of $q$-analogs of Euler series*, arXiv:2107.03536
  (2021) (source licensed under CC BY 4.0).
-/

public section

open PowerSeries TauCeti
open scoped PowerSeries LaurentSeries

namespace QDifference

/-! ### Section 1: Marotte–Zhang Multisummability Theorem -/

section MarotteZhangProof

private lemma hasQExpGrowthOn_of_le_order {q δ₁ δ₂ θ ε : ℝ} (hq : 1 < q) (hδ₁ : 0 < δ₁)
    (hδ : δ₁ ≤ δ₂) {G : ℂ → ℂ} (hG : HasQExpGrowthOn q δ₂ θ ε G) :
    HasQExpGrowthOn q δ₁ θ ε G := by
  have hlq : 0 < Real.log q := Real.log_pos hq
  obtain ⟨hdiff, C, hC, A, hA, hbd⟩ := hG
  refine ⟨hdiff, C, hC, A, hA, fun ξ hξ ↦ (hbd ξ hξ).trans ?_⟩
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hC.le
  gcongr

private noncomputable def applyConvergentPS {q : ℝ} (hq : 1 < q)
    (P : ConvergentOp ℂ (realUnit hq)) (g : ℂ⟦X⟧) : ℂ⟦X⟧ :=
  ∑ j ∈ Finset.range (P.natDegree + 1),
    (P.coeff j : ℂ⟦X⟧) * PowerSeries.rescale ((q : ℂ) ^ j) g

private lemma coe_applyConvergentPS {q : ℝ} (hq : 1 < q)
    (P : ConvergentOp ℂ (realUnit hq)) (g : ℂ⟦X⟧) :
    (applyConvergentPS hq P g : ℂ⸨X⸩) =
      apply (realUnit hq) (toLaurentOp ℂ (realUnit hq) P) (g : ℂ⸨X⸩) := by
  rw [apply_eq_sum_support, applyConvergentPS, ← PowerSeries.toLaurentAlgHom_apply, map_sum]
  have hsub : (toLaurentOp ℂ (realUnit hq) P).toFinsupp.support ⊆
      Finset.range (P.natDegree + 1) := fun j hj ↦ by
    rw [Finsupp.mem_support_iff] at hj
    rw [Finset.mem_range, Nat.lt_succ_iff]
    by_contra hgt
    push Not at hgt
    have hcz : (toLaurentOp ℂ (realUnit hq) P).coeff j = 0 := by
      rw [coeff_toLaurentOp, OreExtension.natDegree_le_iff.mp le_rfl j hgt]
      simp
    exact hj (by simpa [OreExtension.coeff_def] using hcz)
  rw [Finset.sum_subset hsub fun j _ hnot ↦ by
    rw [Finsupp.mem_support_iff, not_not] at hnot
    rw [show (toLaurentOp ℂ (realUnit hq) P).coeff j = 0 by
      simpa [OreExtension.coeff_def] using hnot, zero_mul]]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [map_mul, PowerSeries.toLaurentAlgHom_apply, PowerSeries.toLaurentAlgHom_apply,
    coeff_toLaurentOp, TauCeti.LaurentSeries.rescale_coe]
  simp [Units.val_pow_eq_pow_val, coe_realUnit]

private noncomputable def applyFactorsPS {q : ℝ} (hq : 1 < q) :
    List (ℕ+ × ConvergentOp ℂ (realUnit hq)) → ℂ⟦X⟧ → ℂ⟦X⟧
  | [], f => f
  | p :: rest, f => applyConvergentPS hq p.2 (applyFactorsPS hq rest f)

private lemma coe_applyFactorsPS {q : ℝ} (hq : 1 < q)
    (fs : List (ℕ+ × ConvergentOp ℂ (realUnit hq))) (f : ℂ⟦X⟧) :
    (applyFactorsPS hq fs f : ℂ⸨X⸩) =
      apply (realUnit hq) (fs.map fun p ↦ toLaurentOp ℂ (realUnit hq) p.2).prod (f : ℂ⸨X⸩) := by
  induction fs with
  | nil => simp [applyFactorsPS]
  | cons p rest ih =>
    simp only [applyFactorsPS, List.map_cons, List.prod_cons, apply_mul, ← ih]
    exact coe_applyConvergentPS hq p.2 (applyFactorsPS hq rest f)

private lemma exists_diff_bounded_evalAt {g : ℂ⟦X⟧} (hg : g.IsConvergent) {r : ℝ} (hr : 0 < r)
    (hrad : ENNReal.ofReal r ≤ g.radius) :
    ∃ r' M : ℝ, 0 < r' ∧ r' ≤ r ∧ 0 ≤ M ∧
      DifferentiableOn ℂ (fun ξ : ℂ ↦ g.evalAt ξ) (Metric.ball (0 : ℂ) r') ∧
      ∀ ξ ∈ Metric.ball (0 : ℂ) r', ‖g.evalAt ξ‖ ≤ M := by
  obtain ⟨C, A, hC, hA, hbd⟩ := hg.exists_bound
  let r' : ℝ := min (r / 2) (2 * A)⁻¹
  have hr'_pos : 0 < r' := lt_min (half_pos hr) (inv_pos.mpr (by positivity))
  have hr'_le : r' ≤ r := (min_le_left _ _).trans (by linarith)
  have hAr' : A * r' ≤ 1 / 2 := by
    have h1 : r' ≤ (2 * A)⁻¹ := min_le_right _ _
    calc A * r' ≤ A * (2 * A)⁻¹ := mul_le_mul_of_nonneg_left h1 hA.le
      _ = 1 / 2 := by field_simp [hA.ne']
  let F : FormalMultilinearSeries ℂ ℂ ℂ :=
    FormalMultilinearSeries.ofScalars ℂ fun n ↦ PowerSeries.coeff n g
  have hFrad : F.radius = g.radius := (PowerSeries.radius_eq_radius_ofScalars ℂ g).symm
  have hFeq : (fun ξ : ℂ ↦ g.evalAt ξ) = F.sum := by
    ext ξ
    exact PowerSeries.evalAt_eq_ofScalarsSum (E := ℂ) g ξ
  refine ⟨r', 2 * C, hr'_pos, hr'_le, by positivity, ?_, fun ξ hξ ↦ ?_⟩
  · rw [hFeq]
    intro ξ hξ
    have hξ_lt : ‖ξ‖ < r' := by simpa [Metric.mem_ball, dist_zero_right] using hξ
    have hball : ξ ∈ Metric.eball (0 : ℂ) F.radius := by
      rw [Metric.mem_eball, edist_zero_right, hFrad, ← ofReal_norm]
      exact (ENNReal.ofReal_lt_ofReal_iff hr).mpr (hξ_lt.trans_le (min_le_left _ _) |>.trans
        (half_lt_self hr)) |>.trans_le hrad
    exact (F.analyticOnNhd ξ hball).differentiableAt.differentiableWithinAt
  · have hξ_lt : ‖ξ‖ < r' := by simpa [Metric.mem_ball, dist_zero_right] using hξ
    have hterm (n : ℕ) : ‖PowerSeries.coeff n g • ξ ^ n‖ ≤ C * (1 / 2 : ℝ) ^ n := by
      rw [smul_eq_mul, norm_mul, norm_pow]
      calc ‖PowerSeries.coeff n g‖ * ‖ξ‖ ^ n
          ≤ (C * A ^ n) * r' ^ n :=
            mul_le_mul (hbd n) (pow_le_pow_left₀ (norm_nonneg _) hξ_lt.le n)
              (pow_nonneg (norm_nonneg _) n) (by positivity)
        _ = C * (A * r') ^ n := by rw [mul_pow]; ring
        _ ≤ C * (1 / 2 : ℝ) ^ n :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hAr' n) hC
    have hhalf : HasSum (fun n : ℕ ↦ (1 / 2 : ℝ) ^ n) 2 := by
      have h1 := hasSum_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
      rwa [show (1 - 1 / 2 : ℝ)⁻¹ = 2 by norm_num] at h1
    have hdom := hhalf.summable.mul_left C
    have hsumm : Summable fun n : ℕ ↦ ‖PowerSeries.coeff n g • ξ ^ n‖ :=
      Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm hdom
    rw [PowerSeries.evalAt_def]
    exact (norm_tsum_le_tsum_norm hsumm).trans <|
      (hsumm.tsum_le_tsum hterm hdom).trans_eq (by rw [tsum_mul_left, hhalf.tsum_eq]; ring)

private lemma exists_pureSlope_coeff_bound {q : ℝ} (hq : 1 < q) (ℓ : ℕ+)
    (P : ConvergentOp ℂ (realUnit hq)) :
    ∃ C₀ R₀ : ℝ, 0 ≤ C₀ ∧ 0 < R₀ ∧
      ∀ j ≤ P.natDegree, ∀ m : ℕ,
        ‖PowerSeries.coeff (j * (ℓ : ℕ) + m) (P.coeff j : ℂ⟦X⟧)‖ ≤ C₀ * R₀ ^ m := by
  have hex : ∀ j ∈ Finset.range (P.natDegree + 1),
      ∃ p : ℝ × ℝ, 0 ≤ p.1 ∧ 0 < p.2 ∧
        ∀ s : ℕ, ‖PowerSeries.coeff s (P.coeff j : ℂ⟦X⟧)‖ ≤ p.1 * p.2 ^ s := fun j _ ↦ by
    obtain ⟨C, A, hC, hA, hbd⟩ := (P.coeff j).property.exists_bound
    exact ⟨⟨C, A⟩, hC, hA, hbd⟩
  choose f hf using hex
  have hne : (Finset.range (P.natDegree + 1)).Nonempty := ⟨0, Finset.mem_range.mpr (Nat.succ_pos _)⟩
  let g1 : ℕ → ℝ := fun j ↦ if hj : j ∈ Finset.range (P.natDegree + 1) then (f j hj).1 else 0
  let g2 : ℕ → ℝ := fun j ↦ if hj : j ∈ Finset.range (P.natDegree + 1) then (f j hj).2 else 0
  let C : ℝ := max 1 ((Finset.range (P.natDegree + 1)).sup' hne g1)
  let A : ℝ := max 1 ((Finset.range (P.natDegree + 1)).sup' hne g2)
  have hC1 : 1 ≤ C := le_max_left _ _
  have hA1 : 1 ≤ A := le_max_left _ _
  refine ⟨C * A ^ (P.natDegree * (ℓ : ℕ)), A, by positivity, by positivity, fun j hj m ↦ ?_⟩
  have hj' : j ∈ Finset.range (P.natDegree + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_le hj)
  have hCj : (f j hj').1 ≤ C := by
    have hsup : g1 j ≤ (Finset.range (P.natDegree + 1)).sup' hne g1 := Finset.le_sup' g1 hj'
    simp only [g1, hj', ↓reduceDIte] at hsup
    exact hsup.trans (le_max_right _ _)
  have hAj : (f j hj').2 ≤ A := by
    have hsup : g2 j ≤ (Finset.range (P.natDegree + 1)).sup' hne g2 := Finset.le_sup' g2 hj'
    simp only [g2, hj', ↓reduceDIte] at hsup
    exact hsup.trans (le_max_right _ _)
  have hbase : ‖PowerSeries.coeff (j * (ℓ : ℕ) + m) (P.coeff j : ℂ⟦X⟧)‖ ≤
      C * A ^ (j * (ℓ : ℕ) + m) :=
    ((hf j hj').2.2 _).trans (mul_le_mul hCj
      (pow_le_pow_left₀ (hf j hj').2.1.le hAj _) (pow_nonneg (hf j hj').2.1.le _)
      (zero_le_one.trans hC1))
  calc ‖PowerSeries.coeff (j * (ℓ : ℕ) + m) (P.coeff j : ℂ⟦X⟧)‖
      ≤ C * A ^ (j * (ℓ : ℕ) + m) := hbase
    _ = C * A ^ (j * (ℓ : ℕ)) * A ^ m := by rw [pow_add]; ring
    _ ≤ C * A ^ (P.natDegree * (ℓ : ℕ)) * A ^ m := by
        have hpow : A ^ (j * (ℓ : ℕ)) ≤ A ^ (P.natDegree * (ℓ : ℕ)) :=
          pow_le_pow_right₀ hA1 (Nat.mul_le_mul_right (ℓ : ℕ) hj)
        gcongr

private lemma qLaplaceTransform_congr_sector {q δ θ ε : ℝ} (hε0 : 0 < ε) {G₁ G₂ : ℂ → ℂ}
    (h : ∀ ξ ∈ dirOpenSector θ ε, G₁ ξ = G₂ ξ) (x : ℂ) :
    qLaplaceTransform q δ θ G₁ x = qLaplaceTransform q δ θ G₂ x := by
  rw [qLaplaceTransform_def, qLaplaceTransform_def]
  congr 1
  refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun t ↦ ?_)
  dsimp only
  rw [h _ (exp_add_mul_I_mem_dirOpenSector hε0 t)]

private lemma satisfiesPureSlopeBorelEq_congr_right {q : ℝ} (hq : 1 < q) (k ℓ : ℕ+)
    (L : ConvergentOp ℂ (realUnit hq)) {G H₁ H₂ : ℂ → ℂ} {U : Set ℂ}
    (h : SatisfiesPureSlopeBorelEq hq k ℓ L G H₁ U) (heq : ∀ ξ ∈ U, H₁ ξ = H₂ ξ) :
    SatisfiesPureSlopeBorelEq hq k ℓ L G H₂ U := by
  rw [satisfiesPureSlopeBorelEq_def] at h ⊢
  intro ξ hξ
  rw [h ξ hξ, heq ξ hξ]

private lemma satisfiesPureSlopeBorelEq_mono {q : ℝ} (hq : 1 < q) (k ℓ : ℕ+)
    (L : ConvergentOp ℂ (realUnit hq)) {G H : ℂ → ℂ} {U V : Set ℂ}
    (h : SatisfiesPureSlopeBorelEq hq k ℓ L G H V) (hUV : U ⊆ V) :
    SatisfiesPureSlopeBorelEq hq k ℓ L G H U := by
  rw [satisfiesPureSlopeBorelEq_def] at h ⊢
  exact fun ξ hξ ↦ h ξ (hUV hξ)

private lemma exists_higherSlope_chain
    {q : ℝ} (hq : 1 < q) (k : ℕ+) {δ θ ε r₀ : ℝ}
    (hδ0 : 0 < δ) (hr₀ : 0 < r₀)
    (tail : List (ℕ+ × ConvergentOp ℂ (realUnit hq)))
    (htail_gt : ∀ p ∈ tail, k < p.1)
    (htail_δ : ∀ p ∈ tail, δ ≤ (k : ℝ)⁻¹ - (p.1 : ℝ)⁻¹)
    (htail_pure : ∀ p ∈ tail, p.2.coeff 0 = 1)
    (F : Fin (tail.length + 1) → ℂ → ℂ)
    (hF_diff : ∀ i : Fin tail.length,
      DifferentiableOn ℂ (F i.succ) (dirOpenSector θ ε ∩ Metric.ball 0 r₀))
    (hF_bd : ∀ i : Fin tail.length, ∃ M : ℝ, 0 ≤ M ∧
      ∀ ξ ∈ dirOpenSector θ ε ∩ Metric.ball 0 r₀, ‖F i.succ ξ‖ ≤ M)
    (hF_eq : ∀ i : Fin tail.length,
      SatisfiesPureSlopeBorelEq hq k (tail.get i).1 (tail.get i).2
        (F i.succ) (F i.castSucc) (dirOpenSector θ ε ∩ Metric.ball 0 r₀))
    (G0 : ℂ → ℂ)
    (hG0_agr : ∀ ξ : ℂ, ‖ξ‖ < r₀ → G0 ξ = F 0 ξ)
    (hG0_gr : HasQExpGrowthOn q δ θ ε G0) :
    ∃ G : Fin (tail.length + 1) → ℂ → ℂ,
      G 0 = G0 ∧
      (∀ i : Fin (tail.length + 1), ∀ ξ : ℂ, ‖ξ‖ < r₀ → G i ξ = F i ξ) ∧
      (∀ i : Fin (tail.length + 1), HasQExpGrowthOn q δ θ ε (G i)) ∧
      (∀ i : Fin tail.length,
        SatisfiesPureSlopeBorelEq hq k (tail.get i).1 (tail.get i).2
          (G i.succ) (G i.castSucc) (dirOpenSector θ ε)) := by
  induction tail generalizing G0 with
  | nil =>
    refine ⟨fun _ ↦ G0, rfl, fun i ξ hξ ↦ ?_, fun _ ↦ hG0_gr, fun i ↦ Fin.elim0 i⟩
    have hi : i = 0 := Fin.eq_zero i
    subst hi
    exact hG0_agr ξ hξ
  | cons p rest ih =>
    have hp_mem : p ∈ p :: rest := List.mem_cons_self
    have hp_gt : k < p.1 := htail_gt p hp_mem
    have hp_δ : δ ≤ (k : ℝ)⁻¹ - (p.1 : ℝ)⁻¹ := htail_δ p hp_mem
    have hp0 : p.2.coeff 0 = 1 := htail_pure p hp_mem
    obtain ⟨M₁, hM₁0, hM₁bd⟩ := hF_bd 0
    have heq0 : SatisfiesPureSlopeBorelEq hq k p.1 p.2 (F 1) G0
        (dirOpenSector θ ε ∩ Metric.ball 0 r₀) :=
      satisfiesPureSlopeBorelEq_congr_right hq k p.1 p.2 (hF_eq 0) fun ξ hξ ↦
        (hG0_agr ξ (by simpa [Metric.mem_ball, dist_zero_right] using hξ.2)).symm
    obtain ⟨G1, hG1_agr, hG1_eq, hG1_gr⟩ := exists_continuation_higherSlope hq k p.1 hp_gt p.2
      hp0 hδ0 hp_δ hr₀ hM₁0 (hF_diff 0) hM₁bd hG0_gr heq0
    obtain ⟨Grest, hGrest0, hGrest_agr, hGrest_gr, hGrest_eq⟩ := ih
      (fun q' hq' ↦ htail_gt q' (List.mem_cons_of_mem p hq'))
      (fun q' hq' ↦ htail_δ q' (List.mem_cons_of_mem p hq'))
      (fun q' hq' ↦ htail_pure q' (List.mem_cons_of_mem p hq'))
      (fun i ↦ F i.succ)
      (fun i ↦ hF_diff i.succ)
      (fun i ↦ hF_bd i.succ)
      (fun i ↦ hF_eq i.succ)
      G1 hG1_agr hG1_gr
    refine ⟨Fin.cons G0 Grest, rfl, ?_, ?_, ?_⟩
    · intro i
      refine Fin.cases (fun ξ hξ ↦ hG0_agr ξ hξ) (fun j ξ hξ ↦ hGrest_agr j ξ hξ) i
    · intro i
      refine Fin.cases hG0_gr (fun j ↦ hGrest_gr j) i
    · intro i
      refine Fin.cases ?_ (fun j ↦ ?_) i
      · change SatisfiesPureSlopeBorelEq hq k p.1 p.2
          (Fin.cons (α := fun _ ↦ ℂ → ℂ) G0 Grest (Fin.succ 0))
          (Fin.cons (α := fun _ ↦ ℂ → ℂ) G0 Grest 0) (dirOpenSector θ ε)
        rw [Fin.cons_succ, Fin.cons_zero, hGrest0]
        exact hG1_eq
      · change SatisfiesPureSlopeBorelEq hq k (rest.get j).1 (rest.get j).2
          (Fin.cons (α := fun _ ↦ ℂ → ℂ) G0 Grest j.succ.succ)
          (Fin.cons (α := fun _ ↦ ℂ → ℂ) G0 Grest j.castSucc.succ) (dirOpenSector θ ε)
        rw [Fin.cons_succ, Fin.cons_succ]
        exact hGrest_eq j

private lemma cascade_of_chain
    {q : ℝ} (hq : 1 < q)
    (fs : List (ℕ+ × ConvergentOp ℂ (realUnit hq)))
    (hfs_ne : fs ≠ [])
    (hfs_pw : (fs.map Prod.fst).Pairwise (· < ·))
    (hfs_pure : ∀ p ∈ fs,
      1 ≤ p.2.natDegree ∧ p.2.coeff 0 = 1 ∧
      (∀ j n, n < j * (p.1 : ℕ) → PowerSeries.coeff n (p.2.coeff j : ℂ⟦X⟧) = 0) ∧
      PowerSeries.coeff (p.2.natDegree * (p.1 : ℕ)) (p.2.coeff p.2.natDegree : ℂ⟦X⟧) ≠ 0)
    {θ ε r₀ : ℝ} (hε0 : 0 < ε) (hεpi : ε ≤ Real.pi / 2) (hr₀ : 0 < r₀)
    (hθ : ∀ p ∈ fs, ∀ θ₀ ∈ pureSlopeSingularDirs hq p.1 p.2,
      ¬ ∃ m : ℤ, θ = θ₀ + m * (2 * Real.pi))
    (F : Fin (fs.length + 1) → ℂ → ℂ)
    (hF0 : HasQExpGrowthOn q ((fs.head hfs_ne).1 : ℝ)⁻¹ θ ε (F 0))
    (hF_diff : ∀ i : Fin fs.length,
      DifferentiableOn ℂ (F i.succ) (dirOpenSector θ ε ∩ Metric.ball 0 r₀))
    (hF_bd : ∀ i : Fin fs.length, ∃ M : ℝ, 0 ≤ M ∧
      ∀ ξ ∈ dirOpenSector θ ε ∩ Metric.ball 0 r₀, ‖F i.succ ξ‖ ≤ M)
    (hF_eq : ∀ i : Fin fs.length,
      SatisfiesPureSlopeBorelEq hq (fs.head hfs_ne).1 (fs.get i).1 (fs.get i).2
        (F i.succ) (F i.castSucc) (dirOpenSector θ ε ∩ Metric.ball 0 r₀)) :
    ∃ (ε' : ℝ) (G : ℂ → ℂ), 0 < ε' ∧ ε' ≤ ε ∧
      (∀ ξ : ℂ, ‖ξ‖ < r₀ → G ξ = F (Fin.last fs.length) ξ) ∧
      CanContinueCascade q θ (fs.map Prod.fst) ε' G := by
  induction fs generalizing ε r₀ with
  | nil => exact absurd rfl hfs_ne
  | cons p rest ih =>
    have hp_mem : p ∈ p :: rest := List.mem_cons_self
    obtain ⟨hp_deg, hp0, _, hptop⟩ := hfs_pure p hp_mem
    obtain ⟨M₁, hM₁0, hM₁bd⟩ := hF_bd 0
    have hθp := hθ p hp_mem
    obtain ⟨ε₁, G1, hε₁0, hε₁le, hG1_agr, _, hG1_gr⟩ :=
      exists_continuation_sameSlope hq p.1 p.2 hp_deg hp0 hptop
        hε0 hr₀ hM₁0 hθp (hF_diff 0) hM₁bd hF0 (hF_eq 0)
    have hε₁_half : ε₁ ≤ Real.pi / 2 := hε₁le.trans hεpi
    have hε₁_pi : ε₁ ≤ Real.pi := hε₁_half.trans (by linarith [Real.pi_pos])
    cases rest with
    | nil =>
      refine ⟨ε₁, G1, hε₁0, hε₁le, hG1_agr, ?_⟩
      exact ⟨hε₁0, hε₁_pi, hG1_gr⟩
    | cons p' tail =>
      have hpw_cons := List.pairwise_cons.mp hfs_pw
      have hp_lt_all : ∀ x ∈ (p' :: tail).map Prod.fst, p.1 < x := hpw_cons.1
      have hpw_rest : ((p' :: tail).map Prod.fst).Pairwise (· < ·) := hpw_cons.2
      have hp_lt_p' : p.1 < p'.1 := hp_lt_all p'.1 (List.mem_cons_self)
      have hp'_le_all : ∀ q' ∈ p' :: tail, p'.1 ≤ q'.1 := fun q' hq' ↦ by
        rcases List.mem_cons.mp hq' with rfl | hmem
        · exact le_rfl
        · exact le_of_lt ((List.pairwise_cons.mp hpw_rest).1 q'.1
            (List.mem_map_of_mem hmem))
      let δ : ℝ := (p.1 : ℝ)⁻¹ - (p'.1 : ℝ)⁻¹
      have hp_pos : (0 : ℝ) < (p.1 : ℝ) := Nat.cast_pos.mpr p.1.pos
      have hp'_pos : (0 : ℝ) < (p'.1 : ℝ) := Nat.cast_pos.mpr p'.1.pos
      have hδ0 : 0 < δ := sub_pos.mpr (inv_strictAnti₀ hp_pos (Nat.cast_lt.mpr hp_lt_p'))
      have hδ_lt : δ < (p.1 : ℝ)⁻¹ := sub_lt_self _ (inv_pos.mpr hp'_pos)
      have hsub_δ : (p.1 : ℝ)⁻¹ - δ = (p'.1 : ℝ)⁻¹ := by dsimp only [δ]; ring
      have hG1_gr_δ : HasQExpGrowthOn q δ θ ε₁ G1 :=
        hasQExpGrowthOn_of_le_order hq hδ0 hδ_lt.le hG1_gr
      have hsec_sub : dirOpenSector θ ε₁ ∩ Metric.ball 0 r₀ ⊆
          dirOpenSector θ ε ∩ Metric.ball 0 r₀ :=
        Set.inter_subset_inter_left _ (dirOpenSector_mono hε₁le)
      obtain ⟨G, hG0, hG_agr, hG_gr, hG_eq⟩ := exists_higherSlope_chain hq p.1 hδ0
        hr₀ (p' :: tail)
        (fun q' hq' ↦ hp_lt_all q'.1 (List.mem_map_of_mem hq'))
        (fun q' hq' ↦ by
          dsimp only [δ]
          have hle : (p'.1 : ℝ) ≤ (q'.1 : ℝ) := Nat.cast_le.mpr (hp'_le_all q' hq')
          have hinv : (q'.1 : ℝ)⁻¹ ≤ (p'.1 : ℝ)⁻¹ := inv_anti₀ hp'_pos hle
          linarith)
        (fun q' hq' ↦ (hfs_pure q' (List.mem_cons_of_mem p hq')).2.1)
        (fun i ↦ F i.succ)
        (fun i ↦ (hF_diff i.succ).mono hsec_sub)
        (fun i ↦ let ⟨M, hM0, hM⟩ := hF_bd i.succ
          ⟨M, hM0, fun ξ hξ ↦ hM ξ (hsec_sub hξ)⟩)
        (fun i ↦ satisfiesPureSlopeBorelEq_mono hq p.1 _ _ (hF_eq i.succ) hsec_sub)
        G1 hG1_agr hG1_gr_δ
      let F' : Fin ((p' :: tail).length + 1) → ℂ → ℂ := fun i ↦ qLaplaceTransform q δ θ (G i)
      have hF'0 : HasQExpGrowthOn q (p'.1 : ℝ)⁻¹ θ ε₁ (F' 0) := by
        dsimp only [F']
        rw [hG0, ← hsub_δ]
        exact hasQExpGrowthOn_qLaplaceTransform hq hδ0 hδ_lt hε₁0 hε₁_half hG1_gr
      have hloc_ex : ∀ i : Fin (p' :: tail).length,
          ∃ r M : ℝ, 0 < r ∧ 0 < M ∧
            DifferentiableOn ℂ (F' i.succ) (dirOpenSector θ ε₁ ∩ Metric.ball 0 r) ∧
            ∀ x ∈ dirOpenSector θ ε₁ ∩ Metric.ball 0 r, ‖F' i.succ x‖ ≤ M := fun i ↦
        exists_holomorphic_bounded_qLaplaceTransform_near_zero hq hδ0 hε₁0 hε₁_half (hG_gr i.succ)
      choose ra Ma hra hMa hdiff_a hbd_a using hloc_ex
      have htsum_ex : ∀ i : Fin (p' :: tail).length,
          ∃ r : ℝ, 0 < r ∧
            SatisfiesPureSlopeBorelEq hq p'.1 ((p' :: tail).get i).1 ((p' :: tail).get i).2
              (F' i.succ) (F' i.castSucc) (dirOpenSector θ ε₁ ∩ Metric.ball 0 r) := by
        intro i
        set fac := (p' :: tail).get i
        have hfac_mem : fac ∈ p' :: tail := List.get_mem _ i
        have hfac_ge : p'.1 ≤ fac.1 := hp'_le_all fac hfac_mem
        obtain ⟨r, hr, htsum⟩ := qLaplaceTransform_tsum_pureSlopeTerm hq p.1 p'.1 fac.1
          hp_lt_p' hfac_ge hε₁0 hε₁_half fac.2.natDegree
          (fun j m ↦ PowerSeries.coeff (j * (fac.1 : ℕ) + m) (fac.2.coeff j : ℂ⟦X⟧))
          (exists_pureSlope_coeff_bound hq fac.1 fac.2) (hG_gr i.succ)
        refine ⟨r, hr, ?_⟩
        rw [satisfiesPureSlopeBorelEq_def]
        intro x hx
        have hcast₁ : ∀ j m : ℕ, ((j * ((fac.1 : ℕ) - (p.1 : ℕ)) + m : ℕ) : ℝ) =
            (j : ℝ) * ((fac.1 : ℝ) - (p.1 : ℝ)) + (m : ℝ) := fun j m ↦ by
          push_cast
          rw [Nat.cast_sub (show (p.1 : ℕ) ≤ (fac.1 : ℕ) from (hp_lt_p'.trans_le hfac_ge).le)]
        have hcast₂ : ∀ j m : ℕ, ((j * ((fac.1 : ℕ) - (p'.1 : ℕ)) + m : ℕ) : ℝ) =
            (j : ℝ) * ((fac.1 : ℝ) - (p'.1 : ℝ)) + (m : ℝ) := fun j m ↦ by
          push_cast
          rw [Nat.cast_sub (show (p'.1 : ℕ) ≤ (fac.1 : ℕ) from hfac_ge)]
        have hcongr : F' i.castSucc x =
            qLaplaceTransform q δ θ
              (fun ξ ↦ ∑ j ∈ Finset.range (fac.2.natDegree + 1), ∑' m : ℕ,
                PowerSeries.coeff (j * (fac.1 : ℕ) + m) (fac.2.coeff j : ℂ⟦X⟧) *
                  ((q ^ (-(((j * (fac.1 : ℕ) + m) * (j * (fac.1 : ℕ) + m - 1) : ℕ) : ℝ) /
                    (2 * (p.1 : ℝ))) : ℝ) : ℂ) *
                  ξ ^ (j * (fac.1 : ℕ) + m) *
                  G i.succ
                    (((q ^ (-(((j * ((fac.1 : ℕ) - (p.1 : ℕ)) + m : ℕ) : ℝ) /
                      (p.1 : ℝ))) : ℝ) : ℂ) * ξ)) x :=
          qLaplaceTransform_congr_sector hε₁0 (fun ξ hξ ↦ by
            have h1 := ((satisfiesPureSlopeBorelEq_def ..).mp (hG_eq i) ξ hξ).symm
            simpa only [pureSlopeBorelTerm_def, hcast₁] using h1) x
        have hts := htsum x hx
        simpa only [pureSlopeBorelTerm_def, hcast₂, F'] using (hcongr.trans hts).symm
      choose rb hrb heq_b using htsum_ex
      have hne_fin : (Finset.univ : Finset (Fin (p' :: tail).length)).Nonempty :=
        ⟨0, Finset.mem_univ 0⟩
      let r₁ : ℝ := min ((Finset.univ : Finset (Fin (p' :: tail).length)).inf' hne_fin ra)
        ((Finset.univ : Finset (Fin (p' :: tail).length)).inf' hne_fin rb)
      have hr₁_pos : 0 < r₁ := lt_min
        ((Finset.lt_inf'_iff hne_fin).mpr fun i _ ↦ hra i)
        ((Finset.lt_inf'_iff hne_fin).mpr fun i _ ↦ hrb i)
      have hr₁_le_ra (i : Fin (p' :: tail).length) : r₁ ≤ ra i :=
        (min_le_left _ _).trans (Finset.inf'_le ra (Finset.mem_univ i))
      have hr₁_le_rb (i : Fin (p' :: tail).length) : r₁ ≤ rb i :=
        (min_le_right _ _).trans (Finset.inf'_le rb (Finset.mem_univ i))
      obtain ⟨ε₂, G', hε₂0, hε₂le, hG'_agr, hG'_casc⟩ := ih (List.cons_ne_nil p' tail) hpw_rest
        (fun q' hq' ↦ hfs_pure q' (List.mem_cons_of_mem p hq'))
        hε₁0 hε₁_half hr₁_pos
        (fun q' hq' ↦ hθ q' (List.mem_cons_of_mem p hq'))
        F' hF'0
        (fun i ↦ (hdiff_a i).mono
          (Set.inter_subset_inter_right _ (Metric.ball_subset_ball (hr₁_le_ra i))))
        (fun i ↦ ⟨Ma i, (hMa i).le, fun x hx ↦
          hbd_a i x ⟨hx.1, Metric.ball_subset_ball (hr₁_le_ra i) hx.2⟩⟩)
        (fun i ↦ satisfiesPureSlopeBorelEq_mono hq p'.1 _ _ (heq_b i)
          (Set.inter_subset_inter_right _ (Metric.ball_subset_ball (hr₁_le_rb i))))
      refine ⟨ε₁, G (Fin.last (p' :: tail).length), hε₁0, hε₁le, ?_, ?_⟩
      · intro ξ hξ
        exact hG_agr (Fin.last (p' :: tail).length) ξ hξ
      · exact ⟨hε₁0, hε₁_pi, hG_gr (Fin.last (p' :: tail).length),
          ε₂, r₁, G', hε₂0, hε₂le.trans hε₁_pi, hr₁_pos,
          fun x _ hxr ↦ hG'_agr x hxr, hG'_casc⟩

private lemma exists_borel_chain_near_zero
    {q : ℝ} (hq : 1 < q) (k : ℕ+)
    (fs : List (ℕ+ × ConvergentOp ℂ (realUnit hq)))
    (hfs_ge : ∀ p ∈ fs, k ≤ p.1)
    (hfs_pure : ∀ p ∈ fs,
      p.2.coeff 0 = 1 ∧
      ∀ j n, n < j * (p.1 : ℕ) → PowerSeries.coeff n (p.2.coeff j : ℂ⟦X⟧) = 0)
    (f : ℂ⟦X⟧)
    (hconv0 : (qBorelTransformReal q (k : ℝ)⁻¹ (applyFactorsPS hq fs f)).IsConvergent) :
    ∃ (r₀ : ℝ) (F : Fin (fs.length + 1) → ℂ → ℂ),
      0 < r₀ ∧
      (qBorelTransformReal q (k : ℝ)⁻¹ f).IsConvergent ∧
      ENNReal.ofReal r₀ ≤ (qBorelTransformReal q (k : ℝ)⁻¹ f).radius ∧
      (∀ ξ : ℂ, ‖ξ‖ < r₀ →
        F 0 ξ = (qBorelTransformReal q (k : ℝ)⁻¹ (applyFactorsPS hq fs f)).evalAt ξ) ∧
      (∀ ξ : ℂ, ‖ξ‖ < r₀ →
        F (Fin.last fs.length) ξ = (qBorelTransformReal q (k : ℝ)⁻¹ f).evalAt ξ) ∧
      (∀ i : Fin fs.length, DifferentiableOn ℂ (F i.succ) (Metric.ball (0 : ℂ) r₀)) ∧
      (∀ i : Fin fs.length, ∃ M : ℝ, 0 ≤ M ∧ ∀ ξ ∈ Metric.ball (0 : ℂ) r₀, ‖F i.succ ξ‖ ≤ M) ∧
      (∀ i : Fin fs.length,
        SatisfiesPureSlopeBorelEq hq k (fs.get i).1 (fs.get i).2
          (F i.succ) (F i.castSucc) (Metric.ball (0 : ℂ) r₀)) := by
  induction fs with
  | nil =>
    obtain ⟨rf, hrf, hres⟩ := (PowerSeries.isConvergent_iff_exists_isRestricted _).mp hconv0
    have hrad : ENNReal.ofReal rf ≤ (qBorelTransformReal q (k : ℝ)⁻¹ f).radius := by
      have := PowerSeries.le_radius_of_isRestricted hres
      rwa [Real.eNorm_eq_ofReal hrf.le] at this
    refine ⟨rf, fun _ ↦ (qBorelTransformReal q (k : ℝ)⁻¹ f).evalAt,
      hrf, hconv0, hrad, fun _ _ ↦ rfl, fun _ _ ↦ rfl,
      fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i⟩
  | cons p rest ih =>
    have hp_mem : p ∈ p :: rest := List.mem_cons_self
    have hp_ge : k ≤ p.1 := hfs_ge p hp_mem
    obtain ⟨hp0, hpvan⟩ := hfs_pure p hp_mem
    set f₁ := applyFactorsPS hq rest f
    have heq_p : apply (realUnit hq) (toLaurentOp ℂ (realUnit hq) p.2) (f₁ : ℂ⸨X⸩) =
        (applyFactorsPS hq (p :: rest) f : ℂ⸨X⸩) := (coe_applyConvergentPS hq p.2 f₁).symm
    have hconv1 : (qBorelTransformReal q (k : ℝ)⁻¹ f₁).IsConvergent :=
      isConvergent_qBorelTransformReal_of_pureSlope hq k p.1 hp_ge p.2 hp0 hpvan
        f₁ (applyFactorsPS hq (p :: rest) f) heq_p hconv0
    obtain ⟨r_p, hr_p, hrad_f1, _, heq_borel⟩ :=
      satisfiesPureSlopeBorelEq_near_zero hq k p.1 hp_ge p.2 hp0 hpvan
        f₁ (applyFactorsPS hq (p :: rest) f) heq_p hconv0
    obtain ⟨r_db, M_p, hr_db, hr_db_le, hM_p0, hdiff_p, hbd_p⟩ :=
      exists_diff_bounded_evalAt hconv1 hr_p hrad_f1
    obtain ⟨r_rest, Frest, hr_rest, hconv_f, hrad_f, hFrest0, hFrest_last,
        hFrest_diff, hFrest_bd, hFrest_eq⟩ := ih
      (fun q' hq' ↦ hfs_ge q' (List.mem_cons_of_mem p hq'))
      (fun q' hq' ↦ hfs_pure q' (List.mem_cons_of_mem p hq')) hconv1
    let r₀ : ℝ := min r_db r_rest
    have hr₀_pos : 0 < r₀ := lt_min hr_db hr_rest
    have hr₀_le_db : r₀ ≤ r_db := min_le_left _ _
    have hr₀_le_p : r₀ ≤ r_p := hr₀_le_db.trans hr_db_le
    have hr₀_le_rest : r₀ ≤ r_rest := min_le_right _ _
    let F0 : ℂ → ℂ :=
      fun ξ ↦ (qBorelTransformReal q (k : ℝ)⁻¹ (applyFactorsPS hq (p :: rest) f)).evalAt ξ
    refine ⟨r₀, Fin.cons F0 Frest, hr₀_pos, hconv_f,
      (ENNReal.ofReal_le_ofReal hr₀_le_rest).trans hrad_f,
      fun _ _ ↦ rfl,
      fun ξ hξ ↦ hFrest_last ξ (lt_of_lt_of_le hξ hr₀_le_rest), ?_, ?_, ?_⟩
    · intro i
      refine Fin.cases ?_ (fun j ↦ ?_) i
      · have hcongr : Set.EqOn (Frest 0)
            (fun ξ ↦ (qBorelTransformReal q (k : ℝ)⁻¹ f₁).evalAt ξ)
            (Metric.ball (0 : ℂ) r₀) := fun ξ hξ ↦
          hFrest0 ξ (lt_of_lt_of_le
            (by simpa [Metric.mem_ball, dist_zero_right] using hξ) hr₀_le_rest)
        exact (hdiff_p.mono (Metric.ball_subset_ball hr₀_le_db)).congr hcongr
      · exact (hFrest_diff j).mono (Metric.ball_subset_ball hr₀_le_rest)
    · intro i
      refine Fin.cases ?_ (fun j ↦ ?_) i
      · refine ⟨M_p, hM_p0, fun ξ hξ ↦ ?_⟩
        have hξ' : ‖ξ‖ < r₀ := by simpa [Metric.mem_ball, dist_zero_right] using hξ
        change ‖Frest 0 ξ‖ ≤ M_p
        rw [hFrest0 ξ (lt_of_lt_of_le hξ' hr₀_le_rest)]
        exact hbd_p ξ (Metric.ball_subset_ball hr₀_le_db hξ)
      · obtain ⟨M, hM0, hM⟩ := hFrest_bd j
        exact ⟨M, hM0, fun ξ hξ ↦ hM ξ (Metric.ball_subset_ball hr₀_le_rest hξ)⟩
    · intro i
      refine Fin.cases ?_ (fun j ↦ ?_) i
      · change SatisfiesPureSlopeBorelEq hq k p.1 p.2 (Frest 0) F0 (Metric.ball (0 : ℂ) r₀)
        rw [satisfiesPureSlopeBorelEq_def]
        intro ξ hξ
        have hξ' : ‖ξ‖ < r₀ := by simpa [Metric.mem_ball, dist_zero_right] using hξ
        have hheq := (satisfiesPureSlopeBorelEq_def ..).mp heq_borel ξ
          (Metric.ball_subset_ball hr₀_le_p hξ)
        refine (Finset.sum_congr rfl fun u _ ↦ tsum_congr fun m ↦ ?_).trans hheq
        rw [pureSlopeBorelTerm_def, pureSlopeBorelTerm_def]
        have hsub_nn : (0 : ℝ) ≤ (p.1 : ℝ) - (k : ℝ) := sub_nonneg.mpr (Nat.cast_le.mpr hp_ge)
        have hsc_lt :
            ‖(((q ^ (-(((u : ℝ) * ((p.1 : ℝ) - (k : ℝ)) + (m : ℝ)) / (k : ℝ))) : ℝ) : ℂ) * ξ)‖ <
              r_rest := by
          rw [norm_mul, Complex.norm_real,
            Real.norm_of_nonneg (Real.rpow_nonneg (zero_lt_one.trans hq).le _)]
          have hqle : q ^ (-(((u : ℝ) * ((p.1 : ℝ) - (k : ℝ)) + (m : ℝ)) / (k : ℝ))) ≤ 1 :=
            Real.rpow_le_one_of_one_le_of_nonpos hq.le (neg_nonpos.mpr (by positivity))
          exact (mul_le_of_le_one_left (norm_nonneg _) hqle).trans_lt
            (lt_of_lt_of_le hξ' hr₀_le_rest)
        rw [hFrest0 _ hsc_lt]
      · exact satisfiesPureSlopeBorelEq_mono hq k _ _ (hFrest_eq j)
          (Metric.ball_subset_ball hr₀_le_rest)

end MarotteZhangProof

section MainTheorem

/-- **Marotte–Zhang Multisummability Theorem** (F. Marotte and C. Zhang,
*Multisommabilité des séries entières solutions formelles d'une équation aux $q$-différences
linéaire analytique*, *Ann. Inst. Fourier (Grenoble)* **50** (2000), no. 6, 1859–1890, §3.3.5
and §3.1.2): for real $q > 1$ and a linear analytic $q$-difference operator
$L = \sum_{j=0}^n a_j \sigma_q^j \in (\mathbb{C}\{x\})[\sigma_q]$ with $a_0 \ne 0$, $a_n \ne 0$,
and all Newton slopes in $\mathbb{Z}$, every formal power series $\hat f \in \mathbb{C}[[x]]$
satisfying $L(\hat f) \in \mathbb{C}\{x\}$ is $Gq$-summable of multi-level order
`positiveIntSlopes (toLaurentOp ℂ (realUnit hq) L)` (and in particular convergent when that list
is empty). -/
theorem marotteZhang_isQGqSummable_of_integerSlopes
    {q : ℝ} (hq : 1 < q) (L : ConvergentOp ℂ (realUnit hq))
    (h0 : L.coeff 0 ≠ 0) (htop : L.coeff L.natDegree ≠ 0)
    (hslopes : ∀ s ∈ newtonSlopes (toLaurentOp ℂ (realUnit hq) L), ∃ k : ℤ, (k : ℝ) = s)
    (f : ℂ⟦X⟧)
    (hLf : LaurentSeries.IsConvergent
      (apply (realUnit hq) (toLaurentOp ℂ (realUnit hq) L) (f : ℂ⸨X⸩))) :
    IsQGqSummable q (positiveIntSlopes (toLaurentOp ℂ (realUnit hq) L)) f := by
  obtain ⟨L₀, factors, hL₀_conv, hL₀_top, hL₀_nonpos, hfac_map, hfac_pure, hL_fac⟩ :=
    exists_pureSlope_factorization hq L h0 htop hslopes
  set g₀ : ℂ⟦X⟧ := applyFactorsPS hq factors f
  have hg₀_laurent : LaurentSeries.IsConvergent (g₀ : ℂ⸨X⸩) := by
    refine isConvergent_of_nonpos_newtonSlopes hq L₀ hL₀_conv hL₀_top hL₀_nonpos (g₀ : ℂ⸨X⸩) ?_
    rw [coe_applyFactorsPS, ← apply_mul, ← hL_fac]
    exact hLf
  have hg₀_conv : g₀.IsConvergent := (LaurentSeries.isConvergent_coe_iff g₀).mp hg₀_laurent
  have hpw : (factors.map Prod.fst).Pairwise (· < ·) := by
    rw [hfac_map]
    exact pairwise_lt_positiveIntSlopes (toLaurentOp ℂ (realUnit hq) L)
  rw [← hfac_map]
  cases factors with
  | nil =>
    rw [List.map_nil, isQGqSummable_empty_iff hq]
    simpa [g₀, applyFactorsPS] using hg₀_conv
  | cons p rest =>
    classical
    have hsing_g0 := QDifference.IsConvergent.isQGqSummable_singleton hq p.1 hg₀_conv
    obtain ⟨_, _, S₀, hS₀⟩ := hsing_g0
    let S_fac : Finset ℝ :=
      (p :: rest).foldr (fun fac acc ↦ pureSlopeSingularDirs hq fac.1 fac.2 ∪ acc) ∅
    have hmem_Sfac : ∀ fac ∈ p :: rest, ∀ θ₀ ∈ pureSlopeSingularDirs hq fac.1 fac.2,
        θ₀ ∈ S_fac := by
      have haux : ∀ (l : List (ℕ+ × ConvergentOp ℂ (realUnit hq))),
          ∀ fac ∈ l, ∀ θ₀ ∈ pureSlopeSingularDirs hq fac.1 fac.2,
          θ₀ ∈ l.foldr (fun x acc ↦ pureSlopeSingularDirs hq x.1 x.2 ∪ acc) ∅ := by
        intro l
        induction l with
        | nil => intro _ h; exact False.elim (List.not_mem_nil h)
        | cons a t ih =>
          intro fac hfac θ₀ hθ₀
          simp only [List.foldr_cons, Finset.mem_union]
          rcases List.mem_cons.mp hfac with rfl | hmem
          · exact Or.inl hθ₀
          · exact Or.inr (ih fac hmem θ₀ hθ₀)
      exact haux (p :: rest)
    refine ⟨hq, hpw, S₀ ∪ S_fac, fun θ hθ ↦ ?_⟩
    have hθ_S0 : ∀ θ₀ ∈ S₀, ¬ ∃ m : ℤ, θ = θ₀ + m * (2 * Real.pi) :=
      fun θ₀ hmem ↦ hθ θ₀ (Finset.mem_union_left _ hmem)
    have hθ_fac : ∀ fac ∈ p :: rest, ∀ θ₀ ∈ pureSlopeSingularDirs hq fac.1 fac.2,
        ¬ ∃ m : ℤ, θ = θ₀ + m * (2 * Real.pi) :=
      fun fac hfac θ₀ hθ₀ ↦ hθ θ₀ (Finset.mem_union_right _ (hmem_Sfac fac hfac θ₀ hθ₀))
    obtain ⟨_, ε₀, G₀, hε₀0, _, hG₀_rep, hG₀_gr⟩ :=
      (isQGqSummableInDir_singleton_iff).mp (hS₀ θ hθ_S0)
    obtain ⟨hg₀_bconv, r_g0, hr_g0, _, hG₀_eq⟩ := hG₀_rep
    have hfs_ge : ∀ fac ∈ p :: rest, p.1 ≤ fac.1 := fun fac hfac ↦ by
      rcases List.mem_cons.mp hfac with rfl | hmem
      · exact le_rfl
      · exact le_of_lt ((List.pairwise_cons.mp hpw).1 fac.1 (List.mem_map_of_mem hmem))
    obtain ⟨r_c, Fc, hr_c, hf_bconv, hrad_f, hFc0, hFc_last, hFc_diff, hFc_bd, hFc_eq⟩ :=
      exists_borel_chain_near_zero hq p.1 (p :: rest) hfs_ge
        (fun fac hfac ↦ ⟨(hfac_pure fac hfac).2.1, (hfac_pure fac hfac).2.2.1⟩) f hg₀_bconv
    let ε₁ : ℝ := min ε₀ (Real.pi / 2)
    have hε₁0 : 0 < ε₁ := lt_min hε₀0 Real.pi_div_two_pos
    have hε₁_half : ε₁ ≤ Real.pi / 2 := min_le_right _ _
    let r₀ : ℝ := min r_c r_g0
    have hr₀_pos : 0 < r₀ := lt_min hr_c hr_g0
    have hr₀_le_c : r₀ ≤ r_c := min_le_left _ _
    have hr₀_le_g0 : r₀ ≤ r_g0 := min_le_right _ _
    let F : Fin ((p :: rest).length + 1) → ℂ → ℂ := Fin.cons G₀ (fun i ↦ Fc i.succ)
    have hF_eq : ∀ i : Fin (p :: rest).length,
        SatisfiesPureSlopeBorelEq hq p.1 ((p :: rest).get i).1 ((p :: rest).get i).2
          (F i.succ) (F i.castSucc) (dirOpenSector θ ε₁ ∩ Metric.ball 0 r₀) := by
      intro i
      refine Fin.cases ?_ (fun j ↦ ?_) i
      · have heq0 : SatisfiesPureSlopeBorelEq hq p.1 p.1 p.2 (Fc (Fin.succ 0)) (Fc 0)
            (dirOpenSector θ ε₁ ∩ Metric.ball 0 r₀) :=
          satisfiesPureSlopeBorelEq_mono hq p.1 p.1 p.2 (hFc_eq 0)
            (Set.inter_subset_right.trans (Metric.ball_subset_ball hr₀_le_c))
        refine satisfiesPureSlopeBorelEq_congr_right hq p.1 p.1 p.2 heq0 fun ξ hξ ↦ ?_
        have hξ' : ‖ξ‖ < r₀ := by simpa [Metric.mem_ball, dist_zero_right] using hξ.2
        rw [hFc0 ξ (lt_of_lt_of_le hξ' hr₀_le_c), ← hG₀_eq ξ (lt_of_lt_of_le hξ' hr₀_le_g0)]
        rfl
      · exact satisfiesPureSlopeBorelEq_mono hq p.1 _ _ (hFc_eq j.succ)
          (Set.inter_subset_right.trans (Metric.ball_subset_ball hr₀_le_c))
    obtain ⟨ε', G, _, _, hG_agr, hG_casc⟩ :=
      cascade_of_chain hq (p :: rest) (List.cons_ne_nil p rest) hpw hfac_pure
        hε₁0 hε₁_half hr₀_pos hθ_fac F (hG₀_gr.mono_angle (min_le_left _ _))
        (fun i ↦ (hFc_diff i).mono
          (Set.inter_subset_right.trans (Metric.ball_subset_ball hr₀_le_c)))
        (fun i ↦ let ⟨M, hM0, hM⟩ := hFc_bd i
          ⟨M, hM0, fun ξ hξ ↦ hM ξ (Metric.ball_subset_ball hr₀_le_c hξ.2)⟩)
        hF_eq
    refine ⟨hq, hpw, ε', G, ?_, hG_casc⟩
    refine ⟨hf_bconv, r₀, hr₀_pos, (ENNReal.ofReal_le_ofReal hr₀_le_c).trans hrad_f, fun w hw ↦ ?_⟩
    rw [hG_agr w hw]
    have hlast : F (Fin.last (p :: rest).length) = Fc (Fin.last (p :: rest).length) := by
      have hidx : Fin.last (p :: rest).length = (Fin.last rest.length).succ := rfl
      rw [hidx]
      exact Fin.cons_succ (α := fun _ ↦ ℂ → ℂ) G₀ (fun i ↦ Fc i.succ) (Fin.last rest.length)
    rw [hlast]
    exact hFc_last w (lt_of_lt_of_le hw hr₀_le_c)

end MainTheorem

/-! ### Section 2: Meromorphic Laurent-Operator Corollary -/

section LaurentCorollary

/-- **Meromorphic extension of Marotte–Zhang multisummability**: if
$L \in (\mathbb{C}[x^{-1}]\{x\})[\sigma_q]$ is a linear $q$-difference operator ($q > 1$) whose
Laurent-series coefficients are all convergent, with $L_0 \ne 0$, $L_{\deg L} \ne 0$, and all
Newton slopes integer, then every formal power series $\hat f \in \mathbb{C}[[x]]$ such that
$L(\hat f) \in \mathbb{C}[x^{-1}]\{x\}$ is $Gq$-summable of multi-level order
`positiveIntSlopes L`. -/
theorem isQGqSummable_of_isConvergent_laurentOp
    {q : ℝ} (hq : 1 < q) (L : LaurentOp ℂ (realUnit hq))
    (hconv : ∀ j : ℕ, (L.coeff j).IsConvergent)
    (h0 : L.coeff 0 ≠ 0) (htop : L.coeff L.natDegree ≠ 0)
    (hslopes : ∀ s ∈ newtonSlopes L, ∃ k : ℤ, (k : ℝ) = s)
    (f : ℂ⟦X⟧)
    (hLf : LaurentSeries.IsConvergent (apply (realUnit hq) L (f : ℂ⸨X⸩))) :
    IsQGqSummable q (positiveIntSlopes L) f := by
  classical
  let N : ℕ := L.toFinsupp.support.sup fun j ↦ (-(L.coeff j).order).toNat
  let xN : ℂ⸨X⸩ := HahnSeries.single (N : ℤ) (1 : ℂ)
  have hxN : xN ≠ 0 := HahnSeries.single_ne_zero one_ne_zero
  have hnonneg (j : ℕ) (hj : j ∈ L.toFinsupp.support) : 0 ≤ (N : ℤ) + (L.coeff j).order := by
    have hsup : (-(L.coeff j).order).toNat ≤ N := Finset.le_sup (f := fun i ↦
      (-(L.coeff i).order).toNat) hj
    have hsupZ : ((-(L.coeff j).order).toNat : ℤ) ≤ (N : ℤ) := by exact_mod_cast hsup
    omega
  let cConv (j : ℕ) : PowerSeries.convergentSubalgebra ℂ :=
    if hj : j ∈ L.toFinsupp.support then
      ⟨PowerSeries.X ^ ((N : ℤ) + (L.coeff j).order).toNat *
          LaurentSeries.powerSeriesPart (L.coeff j),
        (PowerSeries.mem_convergentSubalgebra_iff _).mpr
          ((PowerSeries.isConvergent_X_pow_mul_iff _ _).mpr
            ((LaurentSeries.isConvergent_iff _).mp (hconv j)))⟩
    else 0
  have hcConv_coe (j : ℕ) :
      (((cConv j : PowerSeries.convergentSubalgebra ℂ) : ℂ⟦X⟧) : ℂ⸨X⸩) = xN * L.coeff j := by
    by_cases hj : j ∈ L.toFinsupp.support
    · simp only [cConv, dite_eq_left_iff.mpr (fun h ↦ absurd hj h), xN]
      have hd : ((((N : ℤ) + (L.coeff j).order).toNat : ℕ) : ℤ) = (N : ℤ) + (L.coeff j).order :=
        Int.toNat_of_nonneg (hnonneg j hj)
      have hsm :
          HahnSeries.single ((N : ℤ) + (L.coeff j).order) (1 : ℂ) =
            HahnSeries.single (N : ℤ) (1 : ℂ) * HahnSeries.single (L.coeff j).order (1 : ℂ) := by
        rw [HahnSeries.single_mul_single, one_mul]
      rw [PowerSeries.coe_mul, PowerSeries.coe_pow, PowerSeries.coe_X, HahnSeries.single_pow,
        nsmul_eq_mul, mul_one, one_pow, hd, hsm, mul_assoc,
        LaurentSeries.single_order_mul_powerSeriesPart]
    · simp only [cConv, dite_eq_right_iff.mpr (fun h ↦ absurd h hj)]
      have hzero : L.coeff j = 0 := by
        rw [OreExtension.coeff_def]
        exact Finsupp.notMem_support_iff.mp hj
      rw [hzero, mul_zero]
      simp
  let Lconv : ConvergentOp ℂ (realUnit hq) :=
    ∑ j ∈ L.toFinsupp.support, OreExtension.monomial j (cConv j)
  have hLconv_coeff (j : ℕ) :
      Lconv.coeff j = if j ∈ L.toFinsupp.support then cConv j else 0 := by
    simp only [Lconv, OreExtension.finsetSum_coeff, OreExtension.coeff_monomial]
    by_cases hj : j ∈ L.toFinsupp.support
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hj h), Finset.sum_eq_single j]
      · simp
      · intro i _ hij
        exact ite_eq_right_iff.mpr fun h ↦ absurd h hij
      · intro hnot
        exact absurd hj hnot
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hj)]
      refine Finset.sum_eq_zero fun i hi ↦ ite_eq_right_iff.mpr ?_
      rintro rfl
      exact absurd hi hj
  have htoL : toLaurentOp ℂ (realUnit hq) Lconv = OreExtension.C xN * L := by
    refine OreExtension.ext fun j ↦ ?_
    rw [coeff_toLaurentOp, OreExtension.coeff_C_mul, hLconv_coeff]
    by_cases hj : j ∈ L.toFinsupp.support
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hj h), hcConv_coe]
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hj)]
      have hzero : L.coeff j = 0 := by
        rw [OreExtension.coeff_def]
        exact Finsupp.notMem_support_iff.mp hj
      rw [hzero, mul_zero]
      simp
  have hcoeff_ne_zero_iff (j : ℕ) : Lconv.coeff j ≠ 0 ↔ L.coeff j ≠ 0 := by
    constructor
    · intro h hj
      apply h
      have hsub :
          (((Lconv.coeff j : PowerSeries.convergentSubalgebra ℂ) : ℂ⟦X⟧) : ℂ⸨X⸩) = 0 := by
        rw [← coeff_toLaurentOp (K := ℂ) (realUnit hq) Lconv j, htoL, OreExtension.coeff_C_mul,
          hj, mul_zero]
      have hps : ((Lconv.coeff j : PowerSeries.convergentSubalgebra ℂ) : ℂ⟦X⟧) = 0 :=
        HahnSeries.ofPowerSeries_injective (Γ := ℤ) (by simpa using hsub)
      exact Subtype.ext hps
    · intro h hzero
      apply h
      have hmul : xN * L.coeff j = 0 := by
        rw [← OreExtension.coeff_C_mul, ← htoL, coeff_toLaurentOp, hzero]
        simp
      exact (mul_eq_zero.mp hmul).resolve_left hxN
  have hsupp_eq : Lconv.toFinsupp.support = L.toFinsupp.support := by
    ext j
    simp only [Finsupp.mem_support_iff, ← OreExtension.coeff_def]
    exact hcoeff_ne_zero_iff j
  have hdeg_eq : Lconv.natDegree = L.natDegree := by
    rw [OreExtension.natDegree_def, OreExtension.natDegree_def, hsupp_eq]
  have h0_conv : Lconv.coeff 0 ≠ 0 := (hcoeff_ne_zero_iff 0).mpr h0
  have htop_conv : Lconv.coeff Lconv.natDegree ≠ 0 := by
    rw [hdeg_eq]
    exact (hcoeff_ne_zero_iff L.natDegree).mpr htop
  have hslopes_conv :
      ∀ s ∈ newtonSlopes (toLaurentOp ℂ (realUnit hq) Lconv), ∃ k : ℤ, (k : ℝ) = s := by
    rw [htoL, newtonSlopes_C_mul hxN]
    exact hslopes
  have hLf_conv :
      LaurentSeries.IsConvergent
        (apply (realUnit hq) (toLaurentOp ℂ (realUnit hq) Lconv) (f : ℂ⸨X⸩)) := by
    rw [htoL, apply_mul, apply_C]
    exact (LaurentSeries.isConvergent_single (N : ℤ) (1 : ℂ)).mul hLf
  have hres := marotteZhang_isQGqSummable_of_integerSlopes hq Lconv h0_conv htop_conv
    hslopes_conv f hLf_conv
  rwa [htoL, positiveIntSlopes_C_mul hxN] at hres

end LaurentCorollary

/-! ### Section 3: Unmarked Base Case and Hypothesis-Sharpness Witnesses -/

section BaseCaseAndSharpness

private lemma not_isConvergent_pow_ge_mul {q : ℝ} (hq : 1 < q) {e : ℕ → ℕ}
    (he : ∀ n : ℕ, n * (n - 1) ≤ e n) :
    ¬ (PowerSeries.mk fun n : ℕ ↦ (q : ℂ) ^ (e n)).IsConvergent := by
  intro hconv
  obtain ⟨C, A, hC, hA, hbd⟩ := hconv.exists_bound
  have hq_pos : 0 < q := lt_trans zero_lt_one hq
  have hq_tend : Filter.Tendsto (fun n : ℕ ↦ q ^ (n - 1)) Filter.atTop Filter.atTop := by
    have hshift : Filter.Tendsto (fun n : ℕ ↦ n - 1) Filter.atTop Filter.atTop := by
      refine Filter.tendsto_atTop.mpr fun b ↦ ?_
      filter_upwards [Filter.eventually_ge_atTop (b + 1)] with n hn
      omega
    exact (tendsto_pow_atTop_atTop_of_one_lt hq).comp hshift
  have h2_tend : Filter.Tendsto (fun n : ℕ ↦ (2 : ℝ) ^ n) Filter.atTop Filter.atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp
    ((hq_tend.eventually_ge_atTop (2 * A)).and (h2_tend.eventually_gt_atTop C))
  obtain ⟨hNq, hN2⟩ := hN N le_rfl
  have hcoeff : ‖PowerSeries.coeff N (PowerSeries.mk fun n : ℕ ↦ (q : ℂ) ^ (e n))‖ =
      q ^ (e N) := by
    rw [PowerSeries.coeff_mk, norm_pow, Complex.norm_real, Real.norm_of_nonneg hq_pos.le]
  have hle_C : q ^ (e N) ≤ C * A ^ N := by
    rw [← hcoeff]
    exact hbd N
  have hpow_le : (2 * A) ^ N ≤ q ^ (e N) := by
    calc (2 * A) ^ N
        ≤ (q ^ (N - 1)) ^ N := pow_le_pow_left₀ (by positivity) hNq N
      _ = q ^ ((N - 1) * N) := (pow_mul q (N - 1) N).symm
      _ = q ^ (N * (N - 1)) := by rw [mul_comm]
      _ ≤ q ^ (e N) := pow_le_pow_right₀ hq.le (he N)
  have hlt : C * A ^ N < (2 * A) ^ N := by
    rw [mul_pow]
    exact mul_lt_mul_of_pos_right hN2 (pow_pos hA N)
  linarith

/-- **Unconditional order-zero base case** (under standard Lean axioms): if
$L \in (\mathbb{C}\{x\})[\sigma_q]$ has degree $0$ and nonzero constant term $a_0 \ne 0$, then
every formal power series $\hat f \in \mathbb{C}[[x]]$ with $L(\hat f) \in \mathbb{C}[x^{-1}]\{x\}$
is convergent and therefore $Gq$-summable of empty order `positiveIntSlopes (toLaurentOp ... L)`. -/
theorem isQGqSummable_of_natDegree_eq_zero {q : ℝ} (hq : 1 < q)
    (L : ConvergentOp ℂ (realUnit hq)) (hdeg : L.natDegree = 0) (h0 : L.coeff 0 ≠ 0)
    (f : ℂ⟦X⟧)
    (hLf : LaurentSeries.IsConvergent
      (apply (realUnit hq) (toLaurentOp ℂ (realUnit hq) L) (f : ℂ⸨X⸩))) :
    IsQGqSummable q (positiveIntSlopes (toLaurentOp ℂ (realUnit hq) L)) f := by
  have hL : L = OreExtension.C (L.coeff 0) := by
    refine OreExtension.ext fun n ↦ ?_
    rcases n with _ | n
    · simp
    · rw [OreExtension.coeff_C, ite_eq_right_iff.mpr fun h ↦ absurd h (Nat.succ_ne_zero n)]
      exact OreExtension.coeff_eq_zero_of_natDegree_lt (by omega)
  let a : ℂ⸨X⸩ := ((L.coeff 0 : PowerSeries.convergentSubalgebra ℂ) : ℂ⟦X⟧)
  have htoL : toLaurentOp ℂ (realUnit hq) L = OreExtension.C a := by
    rw [hL, toLaurentOp_C]
  have ha_ne : a ≠ 0 := by
    intro ha
    apply h0
    have hps : ((L.coeff 0 : PowerSeries.convergentSubalgebra ℂ) : ℂ⟦X⟧) = 0 :=
      HahnSeries.ofPowerSeries_injective (Γ := ℤ) (by simpa [a] using ha)
    exact Subtype.ext hps
  have ha_conv : a.IsConvergent :=
    (LaurentSeries.isConvergent_coe_iff _).mpr
      ((PowerSeries.mem_convergentSubalgebra_iff _).mp (L.coeff 0).property)
  rw [htoL, apply_C] at hLf
  have hf_laurent : LaurentSeries.IsConvergent (f : ℂ⸨X⸩) := by
    have heq : (f : ℂ⸨X⸩) = a⁻¹ * (a * (f : ℂ⸨X⸩)) := (inv_mul_cancel_left₀ ha_ne _).symm
    rw [heq]
    exact ha_conv.inv.mul hLf
  have hf_conv : f.IsConvergent := (LaurentSeries.isConvergent_coe_iff f).mp hf_laurent
  rw [htoL, positiveIntSlopes_C]
  exact (isQGqSummable_empty_iff hq f).mpr hf_conv

/-- **Sharpness witness 1 — dropping non-degeneracy $a_0 \ne 0$** (under standard Lean axioms):
for $q > 1$, the zero operator $L = 0 \in (\mathbb{C}\{x\})[\sigma_q]$ vacuously has all Newton
slopes integer and maps the divergent series $\hat f(x) = \sum_{n \ge 0} q^{n^3} x^n$ to the
convergent series $0$, yet $\hat f$ is not $Gq$-summable of order `positiveIntSlopes 0 = []`. -/
theorem not_isQGqSummable_zero_op_witness {q : ℝ} (hq : 1 < q) :
    let L : ConvergentOp ℂ (realUnit hq) := 0
    let f : ℂ⟦X⟧ := PowerSeries.mk fun n : ℕ ↦ (q : ℂ) ^ (n ^ 3)
    (∀ s ∈ newtonSlopes (toLaurentOp ℂ (realUnit hq) L), ∃ k : ℤ, (k : ℝ) = s) ∧
      LaurentSeries.IsConvergent
        (apply (realUnit hq) (toLaurentOp ℂ (realUnit hq) L) (f : ℂ⸨X⸩)) ∧
      ¬ IsQGqSummable q (positiveIntSlopes (toLaurentOp ℂ (realUnit hq) L)) f := by
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · intro s hs
    simp at hs
  · simp
  · rw [map_zero, positiveIntSlopes_zero, isQGqSummable_empty_iff hq]
    refine not_isConvergent_pow_ge_mul hq fun n ↦ ?_
    have h1 : n * (n - 1) ≤ n * n := Nat.mul_le_mul_left n (Nat.sub_le n 1)
    have h2 : n * n ≤ n ^ 3 := by
      rcases n with _ | n
      · simp
      · calc (n + 1) * (n + 1) = (n + 1) ^ 2 * 1 := by ring
          _ ≤ (n + 1) ^ 2 * (n + 1) := Nat.mul_le_mul_left _ (Nat.succ_pos n)
          _ = (n + 1) ^ 3 := by ring
    exact h1.trans h2

/-- **Sharpness witness 2 — dropping integer Newton slopes** (under standard Lean axioms):
for $q > 1$, the non-degenerate analytic operator $L = x \sigma_q^2 - 1 \in
(\mathbb{C}\{x\})[\sigma_q]$ satisfies $L_0 = -1 \ne 0$ and $L_{\deg L} = x \ne 0$, has Newton
slope multiset $\{1/2, 1/2\}$ (non-integer, hence `positiveIntSlopes = []`), and maps the
divergent series $\hat f(x) = \sum_{n \ge 0} q^{n(n-1)} x^n$ to $-1 \in \mathbb{C}\{x\}$, yet
$\hat f$ is not $Gq$-summable of order `positiveIntSlopes (toLaurentOp ℂ (realUnit hq) L)`. -/
theorem not_isQGqSummable_halfSlope_op_witness {q : ℝ} (hq : 1 < q) :
    let xConv : PowerSeries.convergentSubalgebra ℂ :=
      ⟨PowerSeries.X, PowerSeries.isConvergent_X⟩
    let L : ConvergentOp ℂ (realUnit hq) :=
      OreExtension.C xConv * OreExtension.X ^ 2 - 1
    let f : ℂ⟦X⟧ := PowerSeries.mk fun n : ℕ ↦ (q : ℂ) ^ (n * (n - 1))
    L.coeff 0 ≠ 0 ∧ L.coeff L.natDegree ≠ 0 ∧
      newtonSlopes (toLaurentOp ℂ (realUnit hq) L) = {(1 / 2 : ℝ), (1 / 2 : ℝ)} ∧
      apply (realUnit hq) (toLaurentOp ℂ (realUnit hq) L) (f : ℂ⸨X⸩) = -1 ∧
      LaurentSeries.IsConvergent
        (apply (realUnit hq) (toLaurentOp ℂ (realUnit hq) L) (f : ℂ⸨X⸩)) ∧
      ¬ IsQGqSummable q (positiveIntSlopes (toLaurentOp ℂ (realUnit hq) L)) f := by
  dsimp only
  set xConv : PowerSeries.convergentSubalgebra ℂ := ⟨PowerSeries.X, PowerSeries.isConvergent_X⟩
  set L : ConvergentOp ℂ (realUnit hq) := OreExtension.C xConv * OreExtension.X ^ 2 - 1
  set f : ℂ⟦X⟧ := PowerSeries.mk fun n : ℕ ↦ (q : ℂ) ^ (n * (n - 1))
  have hL_eq : L = OreExtension.monomial 2 xConv - OreExtension.C 1 := by
    simp only [L, OreExtension.X_pow_eq_monomial, OreExtension.C_mul_monomial, mul_one,
      OreExtension.C_one]
  have hL_coeff (n : ℕ) :
      L.coeff n = (if 2 = n then xConv else 0) - (if n = 0 then 1 else 0) := by
    rw [hL_eq, OreExtension.coeff_sub, OreExtension.coeff_monomial, OreExtension.coeff_C]
  have hxConv_ne : xConv ≠ 0 := by
    intro h
    have hX : (PowerSeries.X : ℂ⟦X⟧) = 0 := congrArg Subtype.val h
    have h1 : PowerSeries.coeff 1 (PowerSeries.X : ℂ⟦X⟧) = 0 := by rw [hX]; simp
    simp at h1
  have h0 : L.coeff 0 ≠ 0 := by
    rw [hL_coeff 0]
    simp
  have hdeg : L.natDegree = 2 := by
    apply le_antisymm
    · rw [OreExtension.natDegree_le_iff]
      intro i hi
      rw [hL_coeff i]
      have h2 : 2 ≠ i := by omega
      have h0i : i ≠ 0 := by omega
      simp [h2, h0i]
    · refine OreExtension.le_natDegree_of_ne_zero ?_
      rw [hL_coeff 2]
      simpa using hxConv_ne
  have htop : L.coeff L.natDegree ≠ 0 := by
    rw [hdeg, hL_coeff 2]
    simpa using hxConv_ne
  have htoL :
      toLaurentOp ℂ (realUnit hq) L =
        OreExtension.C (HahnSeries.single (1 : ℤ) (1 : ℂ)) * OreExtension.X ^ 2 - 1 := by
    simp only [L, map_sub, map_mul, map_pow, map_one, toLaurentOp_C, toLaurentOp_X, xConv,
      PowerSeries.coe_X]
  have hslopes :
      newtonSlopes (toLaurentOp ℂ (realUnit hq) L) = {(1 / 2 : ℝ), (1 / 2 : ℝ)} := by
    let v := LaurentSeries.realAddVal ℂ
    let P : Polynomial ℂ⸨X⸩ := (toLaurentOp ℂ (realUnit hq) L).toPolynomial
    have hP0 : P.coeff 0 = -1 := by
      simp [P, OreExtension.coeff_toPolynomial, coeff_toLaurentOp, hL_coeff 0]
    have hP1 : P.coeff 1 = 0 := by
      simp [P, OreExtension.coeff_toPolynomial, coeff_toLaurentOp, hL_coeff 1]
    have hP2 : P.coeff 2 = HahnSeries.single (1 : ℤ) (1 : ℂ) := by
      simp [P, OreExtension.coeff_toPolynomial, coeff_toLaurentOp, hL_coeff 2, xConv]
    have hPn (n : ℕ) : P.coeff (n + 3) = 0 := by
      simp [P, OreExtension.coeff_toPolynomial, coeff_toLaurentOp, hL_coeff (n + 3)]
    have hv0 : v (P.coeff 0) = ((0 : ℝ) : WithTop ℝ) := by
      rw [hP0, AddValuation.map_neg, AddValuation.map_one]
      rfl
    have hv2 : v (P.coeff 2) = ((1 : ℝ) : WithTop ℝ) := by
      rw [hP2, LaurentSeries.realAddVal_of_ne_zero (HahnSeries.single_ne_zero one_ne_zero),
        HahnSeries.order_single one_ne_zero]
      simp
    let d : FiniteSlopeData ℝ := ⟨0, (0 : ℝ), 2, fun _ ↦ (1 / 2 : ℝ), monotone_const⟩
    have hd0 : d.heights 0 = ((0 : ℝ) : WithTop ℝ) := by
      simp [d, FiniteSlopeData.heights_def, prefixSum_zero]
    have hd1 : d.heights 1 = ((1 / 2 : ℝ) : WithTop ℝ) := by
      simp [d, FiniteSlopeData.heights_def, prefixSum_succ, prefixSum_zero]
    have hd2 : d.heights 2 = ((1 : ℝ) : WithTop ℝ) := by
      rw [FiniteSlopeData.heights_def]
      simp only [d, tsub_zero, Nat.le_refl, zero_le, and_self, ↓reduceIte, zero_add]
      rw [show (2 : ℕ) = 1 + 1 from rfl, prefixSum_succ (hk := by omega),
        prefixSum_succ (hk := by omega), prefixSum_zero]
      norm_num
    have hd_eq : d.heights = P.newtonPolygon v := by
      refine le_antisymm ?_ ?_
      · refine Polynomial.le_newtonPolygon d.isConvexSeq_heights fun n ↦ ?_
        rcases n with _ | _ | _ | n
        · rw [hd0, hv0]
        · rw [hP1, v.map_zero]
          exact le_top
        · rw [hd2, hv2]
        · rw [hPn n, v.map_zero]
          exact le_top
      · intro n
        rcases n with _ | _ | _ | n
        · rw [hd0, ← hv0]
          exact Polynomial.newtonPolygon_le P v 0
        · have hnp0_le : P.newtonPolygon v 0 ≤ ((0 : ℝ) : WithTop ℝ) := by
            rw [← hv0]; exact Polynomial.newtonPolygon_le P v 0
          have hnp2_le : P.newtonPolygon v 2 ≤ ((1 : ℝ) : WithTop ℝ) := by
            rw [← hv2]; exact Polynomial.newtonPolygon_le P v 2
          have hnp0_ne : P.newtonPolygon v 0 ≠ ⊤ := ne_top_of_le_ne_top WithTop.coe_ne_top hnp0_le
          have hnp2_ne : P.newtonPolygon v 2 ≠ ⊤ := ne_top_of_le_ne_top WithTop.coe_ne_top hnp2_le
          have hnp1_ne : P.newtonPolygon v 1 ≠ ⊤ :=
            (Polynomial.isConvexSeq_newtonPolygon P v).ne_top_of_le_of_le hnp0_ne hnp2_ne
              (by omega) (by omega)
          have htwo : 2 * (P.newtonPolygon v 1).untop₀ ≤
              (P.newtonPolygon v 0).untop₀ + (P.newtonPolygon v 2).untop₀ :=
            (isConvexSeq_iff_two_mul_le.mp (Polynomial.isConvexSeq_newtonPolygon P v)).2 0
              hnp0_ne hnp2_ne
          have h0_u : (P.newtonPolygon v 0).untop₀ ≤ 0 := by
            have := hnp0_le
            rw [← WithTop.coe_untop₀_of_ne_top hnp0_ne] at this
            exact WithTop.coe_le_coe.mp this
          have h2_u : (P.newtonPolygon v 2).untop₀ ≤ 1 := by
            have := hnp2_le
            rw [← WithTop.coe_untop₀_of_ne_top hnp2_ne] at this
            exact WithTop.coe_le_coe.mp this
          rw [hd1, ← WithTop.coe_untop₀_of_ne_top hnp1_ne, WithTop.coe_le_coe]
          linarith
        · rw [hd2, ← hv2]
          exact Polynomial.newtonPolygon_le P v 2
        · simp [d, FiniteSlopeData.heights_def]
    rw [newtonSlopes_def, oreNewtonSlopes_def, Polynomial.newtonSlopes_eq_slopeMultiset hd_eq,
      FiniteSlopeData.slopeMultiset_def]
    simp only [d, List.ofFn_succ, List.ofFn_zero]
    rfl
  have happly : apply (realUnit hq) (toLaurentOp ℂ (realUnit hq) L) (f : ℂ⸨X⸩) = -1 := by
    have hps : PowerSeries.X * PowerSeries.rescale ((q : ℂ) ^ 2) f - f = -1 := by
      ext n
      rcases n with _ | m
      · simp [f]
      · rw [map_sub, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_rescale, PowerSeries.coeff_mk,
          PowerSeries.coeff_mk, map_neg, PowerSeries.coeff_one,
          ite_eq_right_iff.mpr fun h ↦ absurd h (Nat.succ_ne_zero m), neg_zero]
        have hexp : 2 * m + m * (m - 1) = (m + 1) * m := by
          rcases m with _ | k
          · simp
          · simp only [Nat.add_sub_cancel]
            ring
        rw [← pow_mul, ← pow_add, hexp, Nat.add_sub_cancel, sub_self]
    rw [htoL, apply_sub, apply_mul, apply_C, apply_X_pow, apply_one]
    have hres :
        TauCeti.LaurentSeries.rescale (realUnit hq ^ 2) (f : ℂ⸨X⸩) =
          (PowerSeries.rescale ((q : ℂ) ^ 2) f : ℂ⸨X⸩) := by
      rw [TauCeti.LaurentSeries.rescale_coe]
      simp [Units.val_pow_eq_pow_val]
    rw [hres, ← PowerSeries.coe_X, ← PowerSeries.coe_mul, ← PowerSeries.coe_sub, hps]
    simp
  have hLf :
      LaurentSeries.IsConvergent
        (apply (realUnit hq) (toLaurentOp ℂ (realUnit hq) L) (f : ℂ⸨X⸩)) := by
    rw [happly]
    exact LaurentSeries.isConvergent_one.neg
  have hpos_nil : positiveIntSlopes (toLaurentOp ℂ (realUnit hq) L) = [] := by
    rw [positiveIntSlopes_eq_nil_iff]
    ext k
    simp only [mem_positiveIntSlopeSet_iff, hslopes, Finset.notMem_empty, iff_false]
    intro hmem
    have hk : (1 : ℝ) ≤ ((k : ℕ) : ℝ) := by exact_mod_cast k.pos
    rcases Multiset.mem_cons.mp hmem with h1 | h2
    · linarith
    · rw [Multiset.mem_singleton] at h2
      linarith
  have hnot : ¬ IsQGqSummable q (positiveIntSlopes (toLaurentOp ℂ (realUnit hq) L)) f := by
    rw [hpos_nil, isQGqSummable_empty_iff hq]
    exact not_isConvergent_pow_ge_mul hq fun _ ↦ le_rfl
  exact ⟨h0, htop, hslopes, happly, hLf, hnot⟩

end BaseCaseAndSharpness

end QDifference
