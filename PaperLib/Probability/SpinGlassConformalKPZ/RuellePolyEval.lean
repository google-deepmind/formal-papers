module

public import PaperLib.Probability.SpinGlassConformalKPZ.CavityBridge

import PaperLib.Probability.SpinGlassConformalKPZ.TalagrandPositivity
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Probability.Distributions.Gaussian.Basic
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import TauCeti.Algebra.GroupAction.FiniteSupportPerm
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Ruelle–CRP Cavity Polynomial Evaluation

Proves `ae_nonneg_overlapCoord_all`, `posSemidef_ultrametric_matrix`, simultaneous Ruelle–CRP
convergence `exists_posBranching_ruelle_parisi_and_crp_approx_upto`, and finite-branching
Ruelle cavity polynomial error bound `ruelle_tree_cavity_poly_bound`.
-/

@[expose] public section

open Filter Finset MeasureTheory Set BoundedContinuousFunction
open scoped Topology ENNReal Matrix Polynomial

namespace ProbabilityTheory

section QuantizedOverlapTools

private lemma finite_support_swap_nat (a b : ℕ) : {x | Equiv.swap a b x ≠ x}.Finite :=
  ({a, b} : Finset ℕ).finite_toSet.subset fun x hx ↦ by
    by_contra hnot
    simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
    exact hx (Equiv.swap_apply_of_ne_of_ne hnot.1 hnot.2)

private lemma finite_support_mul {σ₁ σ₂ : Equiv.Perm ℕ}
    (h₁ : {x | σ₁ x ≠ x}.Finite) (h₂ : {x | σ₂ x ≠ x}.Finite) :
    {x | (σ₁ * σ₂) x ≠ x}.Finite := by
  refine (h₁.union h₂).subset fun x hx ↦ ?_
  by_contra hnot
  simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at hnot
  apply hx
  change σ₁ (σ₂ x) = x
  rw [hnot.2, hnot.1]

/-- For an exchangeable unit-diagonal PSD overlap law satisfying Ghirlanda–Guerra, every pair of
overlaps `overlapCoord u v Q` is almost surely nonnegative. -/
lemma ae_nonneg_overlapCoord_all {μ : ProbabilityMeasure OverlapArray}
    (hrep : IsReplicaOverlapLaw μ)
    (hunit : (μ : Measure OverlapArray) unitPsdOverlapCone = 1)
    (hgg : SatisfiesGhirlandaGuerra μ) :
    ∀ᵐ Q ∂(μ : Measure OverlapArray), ∀ u v : ℕ, 0 ≤ overlapCoord u v Q := by
  have hae01 := ae_nonneg_overlapCoord_zero_one μ hrep hgg
  have hae_unit : ∀ᵐ Q ∂(μ : Measure OverlapArray), Q ∈ unitPsdOverlapCone :=
    (mem_ae_iff_prob_eq_one isClosed_unitPsdOverlapCone.measurableSet).mpr hunit
  have hexch := (isReplicaOverlapLaw_iff.mp hrep).1
  rw [ae_all_iff]; intro u
  rw [ae_all_iff]; intro v
  by_cases huv : u = v
  · subst huv
    filter_upwards [hae_unit] with Q hQu
    have hdiag := (mem_unitPsdOverlapCone_iff.mp hQu).2 u
    change 0 ≤ overlapCoord u u Q
    rw [hdiag]
    exact zero_le_one
  · obtain ⟨τ, hτ_fin, hτ0, hτ1⟩ :
        ∃ τ : Equiv.Perm ℕ, {x | τ x ≠ x}.Finite ∧ τ 0 = u ∧ τ 1 = v := by
      by_cases hv0 : v = 0
      · subst hv0
        refine ⟨Equiv.swap 1 u * Equiv.swap 0 1,
          finite_support_mul (finite_support_swap_nat 1 u) (finite_support_swap_nat 0 1), ?_, ?_⟩
        · change Equiv.swap 1 u (Equiv.swap 0 1 0) = u
          simp [Equiv.swap_apply_left]
        · change Equiv.swap 1 u (Equiv.swap 0 1 1) = 0
          rw [Equiv.swap_apply_right]
          exact Equiv.swap_apply_of_ne_of_ne (by omega) (Ne.symm huv)
      · refine ⟨Equiv.swap 0 u * Equiv.swap 1 v,
          finite_support_mul (finite_support_swap_nat 0 u) (finite_support_swap_nat 1 v), ?_, ?_⟩
        · change Equiv.swap 0 u (Equiv.swap 1 v 0) = u
          rw [Equiv.swap_apply_of_ne_of_ne (by omega) (Ne.symm hv0), Equiv.swap_apply_left]
        · change Equiv.swap 0 u (Equiv.swap 1 v 1) = v
          rw [Equiv.swap_apply_left]
          exact Equiv.swap_apply_of_ne_of_ne hv0 (Ne.symm huv)
    have hnull01 : (μ : Measure OverlapArray) {Q | ¬ 0 ≤ overlapCoord 0 1 Q} = 0 :=
      ae_iff.mp hae01
    have hmeas_pre : MeasurableSet {Q : OverlapArray | ¬ 0 ≤ overlapCoord 0 1 Q} :=
      (measurableSet_le measurable_const (measurable_overlapCoord 0 1)).compl
    have hpre_eq : {Q : OverlapArray | ¬ 0 ≤ overlapCoord u v Q} =
        permOverlap τ ⁻¹' {Q : OverlapArray | ¬ 0 ≤ overlapCoord 0 1 Q} := by
      ext Q
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, overlapCoord_apply, permOverlap_apply,
        hτ0, hτ1]
    have hnull : (μ : Measure OverlapArray) {Q | ¬ 0 ≤ overlapCoord u v Q} = 0 := by
      have hmap :
          (μ : Measure OverlapArray).map (permOverlap τ) = (μ : Measure OverlapArray) := by
        simpa only [ProbabilityMeasure.toMeasure_map] using
          congrArg ProbabilityMeasure.toMeasure ((isWeaklyExchangeable_iff.mp hexch) τ hτ_fin)
      rw [hpre_eq, ← Measure.map_apply (measurable_permOverlap τ) hmeas_pre, hmap, hnull01]
    exact ae_iff.mpr hnull

private lemma sum_ite_sub_eq {k : ℕ} (q : Fin (k + 1) → ℝ) (t : Fin (k + 1)) :
    (∑ s : Fin k, if (s : ℕ) < (t : ℕ) then q s.succ - q s.castSucc else 0) = q t - q 0 := by
  induction t using Fin.induction with
  | zero => simp
  | succ t' ih =>
    have hsplit (s : Fin k) :
        (if (s : ℕ) < (t'.succ : ℕ) then q s.succ - q s.castSucc else 0) =
          (if (s : ℕ) < (t'.castSucc : ℕ) then q s.succ - q s.castSucc else 0) +
            if s = t' then q s.succ - q s.castSucc else 0 := by
      by_cases hlt : (s : ℕ) < (t' : ℕ)
      · have hne : s ≠ t' := fun h ↦ by subst h; omega
        simp [Fin.val_succ, Fin.val_castSucc, hlt, hne, show (s : ℕ) < (t' : ℕ) + 1 by omega]
      · by_cases heq : s = t'
        · subst heq; simp [Fin.val_succ, Fin.val_castSucc]
        · have hnot : ¬ (s : ℕ) < (t' : ℕ) + 1 := by
            have : (s : ℕ) ≠ (t' : ℕ) := fun h ↦ heq (Fin.ext h)
            omega
          simp [Fin.val_succ, Fin.val_castSucc, hlt, heq, hnot]
    simp_rw [hsplit, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true, ih]
    ring

private lemma sum_ite_sq_sub_eq {k : ℕ} (q : Fin (k + 1) → ℝ) (t : Fin (k + 1)) :
    (∑ s : Fin k, if (s : ℕ) < (t : ℕ) then q s.succ ^ 2 - q s.castSucc ^ 2 else 0) =
      q t ^ 2 - q 0 ^ 2 :=
  sum_ite_sub_eq (fun r ↦ q r ^ 2) t

/-- Any ultrametric matrix `(q (d i j))` with monotone `q` and `0 ≤ q 0` is positive
semidefinite. -/
lemma posSemidef_ultrametric_matrix {k r : ℕ} {d : Fin r → Fin r → Fin (k + 1)}
    (hd : IsUltrametricOn (Finset.univ : Finset (Fin r)) d)
    {q : Fin (k + 1) → ℝ} (hq : Monotone q) (hq0 : 0 ≤ q 0) :
    (Matrix.of fun i j : Fin r ↦ q (d i j)).PosSemidef := by
  have hherm : (Matrix.of fun i j : Fin r ↦ q (d i j)).IsHermitian := by
    ext i j
    simp [Matrix.conjTranspose_apply, hd.1 j (Finset.mem_univ j) i (Finset.mem_univ i)]
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hherm fun c ↦ ?_
  let a : Fin k → ℝ := fun s ↦ Real.sqrt (q s.succ - q s.castSucc)
  let P : Measure (Fin k × Fin r → ℝ) := gaussVecMeasure k (Fin r)
  let X := ultrametricGaussVector d a
  have hcov (i j : Fin r) :
      cov[fun g ↦ X g i, fun g ↦ X g j; P] = q (d i j) - q 0 := by
    rw [covariance_ultrametricGaussVector
      (fun u v ↦ hd.1 u (Finset.mem_univ u) v (Finset.mem_univ v))
      (fun u ↦ hd.2.1 u (Finset.mem_univ u))
      (fun u w v ↦ hd.2.2 u (Finset.mem_univ u) w (Finset.mem_univ w) v (Finset.mem_univ v))]
    have hterm (s : Fin k) :
        (if (s : ℕ) < (d i j : ℕ) then a s * a s else 0) =
          if (s : ℕ) < (d i j : ℕ) then q s.succ - q s.castSucc else 0 := by
      split_ifs
      · simp only [a, Real.mul_self_sqrt (sub_nonneg.mpr (hq (Fin.castSucc_le_succ s)))]
      · rfl
    simp_rw [hterm, sum_ite_sub_eq]
  have hmem (i : Fin r) : MemLp (fun g ↦ X g i) 2 P :=
    ((hasGaussianLaw_ultrametricGaussVector d a).eval i).memLp_two
  have hint_prod (i j : Fin r) : Integrable (fun g ↦ X g i * X g j) P :=
    (hmem i).integrable_mul (hmem j)
  have hmean (i : Fin r) : ∫ g, X g i ∂P = 0 := integral_ultrametricGaussVector d a i
  have heval (i j : Fin r) : ∫ g, X g i * X g j ∂P = q (d i j) - q 0 := by
    have hc := covariance_eq_sub (hmem i) (hmem j)
    simp only [Pi.mul_apply, hmean i, hmean j, mul_zero, sub_zero] at hc
    rw [← hc, hcov i j]
  have hlin : (∑ i : Fin r, ∑ j : Fin r, c i * c j * (q (d i j) - q 0)) =
      ∫ g, (∑ i : Fin r, c i * X g i) ^ 2 ∂P := by
    have hsq : ∀ g, (∑ i : Fin r, c i * X g i) ^ 2 =
        ∑ i : Fin r, ∑ j : Fin r, (c i * c j) * (X g i * X g j) := fun g ↦ by
      rw [sq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ by ring
    simp_rw [hsq]
    rw [integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦
      (hint_prod i j).const_mul (c i * c j)]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [integral_finsetSum _ fun j _ ↦ (hint_prod i j).const_mul (c i * c j)]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [integral_const_mul, heval i j]
  have hdot : star c ⬝ᵥ (Matrix.of fun i j : Fin r ↦ q (d i j)) *ᵥ c =
      q 0 * (∑ i : Fin r, c i) ^ 2 + ∫ g, (∑ i : Fin r, c i * X g i) ^ 2 ∂P := by
    rw [← hlin]
    simp only [dotProduct, Matrix.mulVec, star_trivial, Matrix.of_apply, Finset.mul_sum]
    have h1 : q 0 * (∑ i : Fin r, c i) ^ 2 =
        ∑ i : Fin r, ∑ j : Fin r, c i * c j * q 0 := by
      rw [sq, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ by ring
    rw [h1, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hdot]
  exact add_nonneg (mul_nonneg hq0 (sq_nonneg _)) (integral_nonneg fun g ↦ sq_nonneg _)

end QuantizedOverlapTools

section RuellePolyEval

/-- Simultaneous finite-`B` approximation for the Parisi discrete functional and all `r`-replica
CRP probabilities with `r ∈ Finset.Ico 1 (D + 1)`. -/
theorem exists_posBranching_ruelle_parisi_and_crp_approx_upto (β h : ℝ) {k : ℕ}
    {m : Fin k → ℝ} {q : Fin (k + 1) → ℝ} (hm : StrictRuelleWeights m) (hq : Monotone q)
    (hq0 : 0 ≤ q 0) (D : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ B : Fin k → ℕ, PosBranching B ∧
      |(∫ ω : RuelleState k B,
          ((Real.log (ruelleTreeZ m (parisiInc β q) B (fun y ↦ 2 * Real.cosh y) h ω) -
              Real.log (ruelleTreeZ m (parisiInc β q) B (fun _ ↦ 1) h ω)) -
            (Real.log (ruelleTreeZ m (parisiRadInc β q) B Real.exp 0 ω) -
              Real.log (ruelleTreeZ m (parisiRadInc β q) B (fun _ ↦ 1) 0 ω)))
        ∂ruelleMeasure k B) - parisiDiscreteFunctional β h k m q| < ε ∧
      ∀ r ∈ Finset.Ico 1 (D + 1), ∀ d : Fin r → Fin r → Fin (k + 1),
        |(∫ ωW : RuelleWeightState k B,
            leafBlockWeight m B ωW Finset.univ d / (ruelleTotalZ m B ωW) ^ r
              ∂ruelleWeightMeasure k B) -
          crpProb k m Finset.univ d| < ε := by
  classical
  let ι := Option ((r : Finset.Ico 1 (D + 1)) × (Fin r.val → Fin r.val → Fin (k + 1)))
  let F : ι → (Fin k → ℕ) → ℝ := fun idx B ↦
    match idx with
    | none =>
      ∫ ω : RuelleState k B,
        ((Real.log (ruelleTreeZ m (parisiInc β q) B (fun y ↦ 2 * Real.cosh y) h ω) -
            Real.log (ruelleTreeZ m (parisiInc β q) B (fun _ ↦ 1) h ω)) -
          (Real.log (ruelleTreeZ m (parisiRadInc β q) B Real.exp 0 ω) -
            Real.log (ruelleTreeZ m (parisiRadInc β q) B (fun _ ↦ 1) 0 ω)))
      ∂ruelleMeasure k B
    | some ⟨r, d⟩ =>
      ∫ ωW : RuelleWeightState k B,
        leafBlockWeight m B ωW Finset.univ d / (ruelleTotalZ m B ωW) ^ (r : ℕ)
          ∂ruelleWeightMeasure k B
  let L : ι → ℝ := fun idx ↦
    match idx with
    | none => parisiDiscreteFunctional β h k m q
    | some ⟨_, d⟩ => crpProb k m Finset.univ d
  have hlim : ∀ j : ι, IteratedLim k (F j) (L j) := by
    rintro (rfl | ⟨⟨r, hr⟩, d⟩)
    · exact ruelle_parisi_iteratedLim β h hm hq hq0
    · obtain ⟨n', hn'⟩ := Nat.exists_eq_succ_of_ne_zero
        (Nat.ne_of_gt (Finset.mem_Ico.mp hr).1)
      subst hn'
      have hS : (Finset.univ : Finset (Fin (n' + 1))).Nonempty := ⟨0, Finset.mem_univ 0⟩
      by_cases hd : IsUltrametricOn (Finset.univ : Finset (Fin (n' + 1))) d
      · simpa only [F, L, Finset.card_univ, Fintype.card_fin] using
          ruelle_schwinger_gamma_iteratedLim m hm hS hd
      · have hL0 : L (some ⟨⟨n' + 1, hr⟩, d⟩) = 0 := crpProb_of_not_ultrametric m hd
        rw [hL0]
        refine iteratedLim_congr (fun B _ ↦ ?_) (iteratedLim_const k 0)
        dsimp only [F]
        have hzero (ωW : RuelleWeightState k B) : leafBlockWeight m B ωW Finset.univ d = 0 :=
          leafBlockWeight_eq_zero_of_not_ultrametric m B ωW hd
        simp [hzero]
  obtain ⟨B, hB, herr⟩ := exists_of_iteratedLim_fin_ge (k := k) 1 le_rfl hlim hε
  exact ⟨B, hB, herr none, fun r hr d ↦ herr (some ⟨⟨r, hr⟩, d⟩)⟩

private lemma polynomial_eval_eq_zero_add {P : ℝ[X]} (x : ℝ) :
    P.eval x = P.eval 0 + ∑ r ∈ Finset.Ico 1 (P.natDegree + 1), P.coeff r * x ^ r := by
  rw [Polynomial.eval_eq_sum_range, Finset.range_eq_Ico,
    Finset.sum_eq_sum_Ico_succ_bot (Nat.zero_lt_succ P.natDegree), pow_zero, mul_one,
    Polynomial.coeff_zero_eq_eval_zero]

private lemma measurableSet_ruelleWeightGood :
    ∀ {k : ℕ} (B : Fin k → ℕ),
      MeasurableSet {ωW : RuelleWeightState k B | RuelleWeightGood ωW}
  | 0, _ => by simp [RuelleWeightGood]
  | _ + 1, B => by
    have heq : {ωW : RuelleWeightState (_ + 1) B | RuelleWeightGood ωW} =
        ⋂ i : Fin (B 0),
          ((fun x : ℝ × RuelleWeightState _ (B ∘ Fin.succ) ↦ x.1) ∘ Function.eval i ⁻¹'
            Set.Ioo (0 : ℝ) 1) ∩
          ((fun x : ℝ × RuelleWeightState _ (B ∘ Fin.succ) ↦ x.2) ∘ Function.eval i ⁻¹'
            {ωW' | RuelleWeightGood ωW'}) := by
      ext ωW
      simp only [Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_inter_iff,
        Set.mem_preimage, Function.comp_apply]
      exact Iff.rfl
    rw [heq]
    refine MeasurableSet.iInter fun i ↦ MeasurableSet.inter ?_ ?_
    · exact measurableSet_Ioo.preimage (measurable_fst.comp (measurable_pi_apply i))
    · exact (measurableSet_ruelleWeightGood (B ∘ Fin.succ)).preimage
        (measurable_snd.comp (measurable_pi_apply i))

lemma ruelle_tree_cavity_poly_bound {k : ℕ} (hk : 1 ≤ k) (β h : ℝ)
    {m : Fin k → ℝ} (_hm : StrictRuelleWeights m) {B : Fin k → ℕ} (hB : PosBranching B)
    {L : ℝ} (hL : 0 ≤ L) {Pz Py : ℝ[X]} {εz εy : ℝ}
    (hPz : ∀ u ∈ Set.Icc (2 : ℝ) (2 * Real.cosh (L + |h|)), |Pz.eval u - Real.log u| < εz)
    (hPy : ∀ u ∈ Set.Icc (Real.exp (-L)) (Real.exp L), |Py.eval u - Real.log u| < εy) :
    let q := unifGrid k
    let fz : ℝ → ℝ := fun z ↦ 2 * Real.cosh (satL L z + h)
    let fy : ℝ → ℝ := fun y ↦ Real.exp (satL L y)
    let ruelleVal : ℝ := ∫ ω : RuelleState k B,
      ((Real.log (ruelleTreeZ m (parisiInc β q) B (fun y ↦ 2 * Real.cosh y) h ω) -
          Real.log (ruelleTreeZ m (parisiInc β q) B (fun _ ↦ 1) h ω)) -
        (Real.log (ruelleTreeZ m (parisiRadInc β q) B Real.exp 0 ω) -
          Real.log (ruelleTreeZ m (parisiRadInc β q) B (fun _ ↦ 1) 0 ω)))
      ∂ruelleMeasure k B
    let ruellePoly : ℝ :=
      (Pz.eval 0 + ∑ r ∈ Finset.Ico 1 (Pz.natDegree + 1), Pz.coeff r *
        ∑ d : Fin r → Fin r → Fin (k + 1),
          (∫ ωW : RuelleWeightState k B,
            leafBlockWeight m B ωW Finset.univ d / (ruelleTotalZ m B ωW) ^ r
            ∂ruelleWeightMeasure k B) *
          gaussProdExpect fz r (β ^ 2 • Matrix.of fun i j ↦ q (d i j))) -
      (Py.eval 0 + ∑ r ∈ Finset.Ico 1 (Py.natDegree + 1), Py.coeff r *
        ∑ d : Fin r → Fin r → Fin (k + 1),
          (∫ ωW : RuelleWeightState k B,
            leafBlockWeight m B ωW Finset.univ d / (ruelleTotalZ m B ωW) ^ r
            ∂ruelleWeightMeasure k B) *
          gaussProdExpect fy r ((β ^ 2 / 2) • hadamardSq (Matrix.of fun i j ↦ q (d i j))))
    |ruellePoly - ruelleVal| ≤
      εz + εy + 4 * Real.exp (|h| - L / 2 + 9 / 8 * β ^ 2) +
        8 * Real.exp (-L / 2 + 9 / 2 * (β ^ 2 / 2)) := by
  classical
  dsimp only
  let q := unifGrid k
  have hq : Monotone q := monotone_unifGrid k
  have hq0 : q 0 = 0 := unifGrid_zero k
  have hq1 : q (Fin.last k) = 1 := unifGrid_last hk
  let S := RuelleLeaf k B
  obtain ⟨α₀⟩ := nonempty_ruelleLeaf hB
  let μW := ruelleWeightMeasure k B
  let μG := ruelleGaussMeasure k B
  let fz : ℝ → ℝ := fun z ↦ 2 * Real.cosh (satL L z + h)
  let fy : ℝ → ℝ := fun y ↦ Real.exp (satL L y)
  have hfz : Continuous fz := by fun_prop
  have hfy : Continuous fy := by fun_prop
  have hfz_bdd : ∀ z, |fz z| ≤ 2 * Real.cosh (L + |h|) := fun z ↦ by
    have hm' := two_cosh_satL_mem_Icc hL h z
    rw [abs_of_nonneg (by linarith [hm'.1])]
    exact hm'.2
  have hfy_bdd : ∀ y, |fy y| ≤ Real.exp L := fun y ↦ by
    rw [abs_of_nonneg (Real.exp_pos _).le]
    exact (exp_satL_mem_Icc hL y).2
  let w : RuelleWeightState k B → S → ℝ := fun ωW α ↦
    if RuelleWeightGood ωW then leafWeight m B ωW α / ruelleTotalZ m B ωW
    else (Fintype.card S : ℝ)⁻¹
  have hw_nn (ωW : RuelleWeightState k B) (α : S) : 0 ≤ w ωW α := by
    dsimp only [w]
    split_ifs with hg
    · exact div_nonneg (leafWeight_pos_of_good m B hB hg α).le
        (ruelleTotalZ_pos_of_good m B hB hg).le
    · positivity
  have hw_sum (ωW : RuelleWeightState k B) : ∑ α : S, w ωW α = 1 := by
    dsimp only [w]
    split_ifs with hg
    · rw [← Finset.sum_div,
        show ∑ α : S, leafWeight m B ωW α = ruelleTotalZ m B ωW from rfl,
        div_self (ruelleTotalZ_pos_of_good m B hB hg).ne']
    · have hcard : (Fintype.card S : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (@Fintype.card_ne_zero _ _ ⟨α₀⟩)
      simp [Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ hcard]
  have hw_meas (α : S) : Measurable (fun ωW : RuelleWeightState k B ↦ w ωW α) :=
    Measurable.ite (measurableSet_ruelleWeightGood B)
      ((measurable_leafWeight m B α).div (measurable_ruelleTotalZ m B)) measurable_const
  let Z : RuelleGaussState k B → S → ℝ := fun ωG α ↦ leafField (parisiInc β q) ωG α
  let Y : RuelleGaussState k B → S → ℝ := fun ωG α ↦ leafField (parisiRadInc β q) ωG α
  have hZm (α : S) : Measurable (fun ωG ↦ Z ωG α) := measurable_leafField _ _ _
  have hYm (α : S) : Measurable (fun ωG ↦ Y ωG α) := measurable_leafField _ _ _
  have hZ_law : HasGaussianLaw (fun ωG ↦ Z ωG) μG := hasGaussianLaw_leafField _ _
  have hY_law : HasGaussianLaw (fun ωG ↦ Y ωG) μG := hasGaussianLaw_leafField _ _
  have hEZ (α : S) : ∫ ωG, Z ωG α ∂μG = 0 := integral_leafField _ _
  have hEY (α : S) : ∫ ωG, Y ωG α ∂μG = 0 := integral_leafField _ _
  have hcovZ (α₁ α₂ : S) :
      cov[fun ωG ↦ Z ωG α₁, fun ωG ↦ Z ωG α₂; μG] =
        β ^ 2 * q (meetDepth α₁ α₂) := by
    rw [covariance_leafField]
    have hterm (s : Fin k) :
        (if (s : ℕ) < (meetDepth α₁ α₂ : ℕ) then
            parisiInc β q s * parisiInc β q s else 0) =
          β ^ 2 * if (s : ℕ) < (meetDepth α₁ α₂ : ℕ) then q s.succ - q s.castSucc
            else 0 := by
      split_ifs
      · rw [parisiInc_def]
        have hnn : 0 ≤ q s.succ - q s.castSucc := sub_nonneg.mpr (hq (Fin.castSucc_le_succ s))
        rw [mul_mul_mul_comm, ← sq, Real.mul_self_sqrt hnn]
      · simp
    simp_rw [hterm, ← Finset.mul_sum, sum_ite_sub_eq, hq0, sub_zero]
  have hcovY (α₁ α₂ : S) :
      cov[fun ωG ↦ Y ωG α₁, fun ωG ↦ Y ωG α₂; μG] =
        (β ^ 2 / 2) * q (meetDepth α₁ α₂) ^ 2 := by
    rw [covariance_leafField]
    have hterm (s : Fin k) :
        (if (s : ℕ) < (meetDepth α₁ α₂ : ℕ) then
            parisiRadInc β q s * parisiRadInc β q s else 0) =
          (β ^ 2 / 2) *
            if (s : ℕ) < (meetDepth α₁ α₂ : ℕ) then q s.succ ^ 2 - q s.castSucc ^ 2
            else 0 := by
      split_ifs
      · rw [parisiRadInc_def]
        have hq_nn : 0 ≤ q s.castSucc := hq0 ▸ hq (Fin.zero_le _)
        have hq_le : q s.castSucc ≤ q s.succ := hq (Fin.castSucc_le_succ s)
        have hnn : 0 ≤ (q s.succ ^ 2 - q s.castSucc ^ 2) / 2 := by nlinarith
        rw [mul_mul_mul_comm, ← sq, Real.mul_self_sqrt hnn]
        ring
      · simp
    simp_rw [hterm, ← Finset.mul_sum, sum_ite_sq_sub_eq, hq0, zero_pow two_ne_zero, sub_zero]
  have hvZ_law (α : S) : μG.map (fun ωG ↦ Z ωG α) = gaussianReal 0 (β ^ 2).toNNReal := by
    have hlaw := (hZ_law.eval α).map_eq_gaussianReal
    have hvar : Var[fun ωG ↦ Z ωG α; μG] = β ^ 2 := by
      rw [← covariance_self (hZ_law.eval α).aemeasurable, hcovZ α α, meetDepth_self,
        hq1, mul_one]
    simpa [Z, hEZ α, hvar] using hlaw
  have hvY_law (α : S) :
      μG.map (fun ωG ↦ Y ωG α) = gaussianReal 0 (β ^ 2 / 2).toNNReal := by
    have hlaw := (hY_law.eval α).map_eq_gaussianReal
    have hvar : Var[fun ωG ↦ Y ωG α; μG] = β ^ 2 / 2 := by
      rw [← covariance_self (hY_law.eval α).aemeasurable, hcovY α α, meetDepth_self,
        hq1, one_pow, mul_one]
    simpa [Y, hEY α, hvar] using hlaw
  let cavFn : RuelleWeightState k B → ℝ := fun ωW ↦
    (∫ ωG, Real.log (∑ α : S, w ωW α * (2 * Real.cosh (Z ωG α + h))) ∂μG) -
    (∫ ωG, Real.log (∑ α : S, w ωW α * Real.exp (Y ωG α)) ∂μG)
  let polyFn : RuelleWeightState k B → ℝ := fun ωW ↦
    (∫ ωG, Pz.eval (∑ α : S, w ωW α * (2 * Real.cosh (satL L (Z ωG α) + h))) ∂μG) -
    (∫ ωG, Py.eval (∑ α : S, w ωW α * Real.exp (satL L (Y ωG α))) ∂μG)
  have hrhs_eq :
      (∫ ω : RuelleState k B,
          ((Real.log (ruelleTreeZ m (parisiInc β q) B (fun y ↦ 2 * Real.cosh y) h ω) -
              Real.log (ruelleTreeZ m (parisiInc β q) B (fun _ ↦ 1) h ω)) -
            (Real.log (ruelleTreeZ m (parisiRadInc β q) B Real.exp 0 ω) -
              Real.log (ruelleTreeZ m (parisiRadInc β q) B (fun _ ↦ 1) 0 ω)))
        ∂ruelleMeasure k B) = ∫ ωW, cavFn ωW ∂μW := by
    let F_split : RuelleWeightState k B × RuelleGaussState k B → ℝ := fun p ↦
      (Real.log (∑ α : S, leafWeight m B p.1 α * (2 * Real.cosh (h + Z p.2 α))) -
          Real.log (ruelleTotalZ m B p.1)) -
        (Real.log (∑ α : S, leafWeight m B p.1 α * Real.exp (Y p.2 α)) -
          Real.log (ruelleTotalZ m B p.1))
    have hsplit_eq :
        (fun ω : RuelleState k B ↦
          ((Real.log (ruelleTreeZ m (parisiInc β q) B (fun y ↦ 2 * Real.cosh y) h ω) -
              Real.log (ruelleTreeZ m (parisiInc β q) B (fun _ ↦ 1) h ω)) -
            (Real.log (ruelleTreeZ m (parisiRadInc β q) B Real.exp 0 ω) -
              Real.log (ruelleTreeZ m (parisiRadInc β q) B (fun _ ↦ 1) 0 ω)))) =
          F_split ∘ ruelleStateSplit k B := by
      ext ω
      simp only [Function.comp_apply, F_split, ruelleTreeZ_eq_sum_leafWeight, Z, Y,
        add_comm h, zero_add, mul_one]
      rfl
    have hint_orig : Integrable (F_split ∘ ruelleStateSplit k B) (ruelleMeasure k B) := by
      rw [← hsplit_eq]
      exact ((integrable_log_ruelleTreeZ m (parisiInc β q) B admissibleLeaf_two_cosh hB h).sub
          (integrable_log_ruelleTreeZ m (parisiInc β q) B admissibleLeaf_one hB h)).sub
        ((integrable_log_ruelleTreeZ m (parisiRadInc β q) B admissibleLeaf_exp hB 0).sub
          (integrable_log_ruelleTreeZ m (parisiRadInc β q) B admissibleLeaf_one hB 0))
    have hint_prod : Integrable F_split (μW.prod μG) :=
      ((measurePreserving_ruelleStateSplit k B).integrable_comp_emb
        (ruelleStateSplit k B).measurableEmbedding).mp hint_orig
    have hmp_int :
        ∫ ω : RuelleState k B, F_split (ruelleStateSplit k B ω) ∂ruelleMeasure k B =
          ∫ p : RuelleWeightState k B × RuelleGaussState k B, F_split p ∂(μW.prod μG) := by
      have hmeas :
          AEStronglyMeasurable F_split ((ruelleMeasure k B).map (ruelleStateSplit k B)) :=
        hint_prod.aestronglyMeasurable.mono_measure
          (measurePreserving_ruelleStateSplit k B).map_eq.le
      rw [← integral_map (ruelleStateSplit k B).measurable.aemeasurable hmeas,
        (measurePreserving_ruelleStateSplit k B).map_eq]
    rw [hsplit_eq]
    change (∫ ω, F_split (ruelleStateSplit k B ω) ∂ruelleMeasure k B) = _
    rw [hmp_int, integral_prod _ hint_prod]
    refine integral_congr_ae ?_
    filter_upwards [ae_ruelleWeightGood B] with ωW hg
    have hz_pos : 0 < ruelleTotalZ m B ωW := ruelleTotalZ_pos_of_good m B hB hg
    have hw_eq (α : S) : w ωW α = leafWeight m B ωW α / ruelleTotalZ m B ωW := by simp [w, hg]
    have hZ_sum_pos (ωG : RuelleGaussState k B) :
        0 < ∑ α : S, leafWeight m B ωW α * (2 * Real.cosh (h + Z ωG α)) :=
      Finset.sum_pos (fun α _ ↦ mul_pos (leafWeight_pos_of_good m B hB hg α)
        (by linarith [Real.one_le_cosh (h + Z ωG α)])) ⟨α₀, Finset.mem_univ _⟩
    have hY_sum_pos (ωG : RuelleGaussState k B) :
        0 < ∑ α : S, leafWeight m B ωW α * Real.exp (Y ωG α) :=
      Finset.sum_pos (fun α _ ↦ mul_pos (leafWeight_pos_of_good m B hB hg α)
        (Real.exp_pos _)) ⟨α₀, Finset.mem_univ _⟩
    have hpt (ωG : RuelleGaussState k B) :
        F_split (ωW, ωG) =
          Real.log (∑ α : S, w ωW α * (2 * Real.cosh (Z ωG α + h))) -
            Real.log (∑ α : S, w ωW α * Real.exp (Y ωG α)) := by
      dsimp only [F_split]
      have h1 : Real.log (∑ α : S, leafWeight m B ωW α * (2 * Real.cosh (h + Z ωG α))) -
          Real.log (ruelleTotalZ m B ωW) =
          Real.log (∑ α : S, w ωW α * (2 * Real.cosh (Z ωG α + h))) := by
        rw [← Real.log_div (hZ_sum_pos ωG).ne' hz_pos.ne', Finset.sum_div]
        congr 1
        refine Finset.sum_congr rfl fun α _ ↦ ?_
        rw [hw_eq α, add_comm h (Z ωG α), div_mul_eq_mul_div]
      have h2 : Real.log (∑ α : S, leafWeight m B ωW α * Real.exp (Y ωG α)) -
          Real.log (ruelleTotalZ m B ωW) =
          Real.log (∑ α : S, w ωW α * Real.exp (Y ωG α)) := by
        rw [← Real.log_div (hY_sum_pos ωG).ne' hz_pos.ne', Finset.sum_div]
        congr 1
        refine Finset.sum_congr rfl fun α _ ↦ ?_
        rw [hw_eq α, div_mul_eq_mul_div]
      rw [h1, h2]
    simp_rw [hpt]
    have hint_z_abs (α : S) : Integrable (fun ωG ↦ |Z ωG α|) μG :=
      ((memLp_id_gaussianReal' 2 (by simp)).norm.comp_measurePreserving
        ⟨hZm α, hvZ_law α⟩).integrable one_le_two
    have hint_y_abs (α : S) : Integrable (fun ωG ↦ |Y ωG α|) μG :=
      ((memLp_id_gaussianReal' 2 (by simp)).norm.comp_measurePreserving
        ⟨hYm α, hvY_law α⟩).integrable one_le_two
    have hint_cz : Integrable (fun ωG ↦
        Real.log (∑ α : S, w ωW α * (2 * Real.cosh (Z ωG α + h)))) μG := by
      have hm_cz : Measurable (fun ωG ↦
          Real.log (∑ α : S, w ωW α * (2 * Real.cosh (Z ωG α + h)))) :=
        Real.measurable_log.comp (Finset.measurable_sum Finset.univ fun α _ ↦
          measurable_const.mul (measurable_const.mul (Real.continuous_cosh.measurable.comp
            ((hZm α).add measurable_const))))
      have hdom : Integrable (fun ωG ↦ Real.log 2 + |h| + ∑ α : S, |Z ωG α|) μG :=
        ((integrable_const _).add (integrable_const _)).add
          (integrable_finsetSum Finset.univ fun α _ ↦ hint_z_abs α)
      refine hdom.mono' hm_cz.aestronglyMeasurable (.of_forall fun ωG ↦ ?_)
      have hlo : 2 ≤ ∑ α : S, w ωW α * (2 * Real.cosh (Z ωG α + h)) := by
        calc (2 : ℝ) = ∑ α : S, w ωW α * 2 := by rw [← Finset.sum_mul, hw_sum ωW, one_mul]
          _ ≤ _ := Finset.sum_le_sum fun α _ ↦ mul_le_mul_of_nonneg_left
              (by linarith [Real.one_le_cosh (Z ωG α + h)]) (hw_nn ωW α)
      have hhi : ∑ α : S, w ωW α * (2 * Real.cosh (Z ωG α + h)) ≤
          2 * Real.exp (|h| + ∑ α' : S, |Z ωG α'|) := by
        calc _ ≤ ∑ α : S, w ωW α * (2 * Real.exp (|h| + ∑ α' : S, |Z ωG α'|)) := by
              refine Finset.sum_le_sum fun α _ ↦ mul_le_mul_of_nonneg_left ?_ (hw_nn ωW α)
              have hc : Real.cosh (Z ωG α + h) ≤ Real.exp |Z ωG α + h| := by
                rw [Real.cosh_eq]
                linarith [Real.exp_le_exp.mpr (le_abs_self (Z ωG α + h)),
                  Real.exp_le_exp.mpr (neg_le_abs (Z ωG α + h))]
              have habs : |Z ωG α + h| ≤ |h| + ∑ α' : S, |Z ωG α'| :=
                (abs_add_le _ _).trans (by
                  rw [add_comm |h|]
                  exact add_le_add (Finset.single_le_sum (fun α' _ ↦ abs_nonneg (Z ωG α'))
                    (Finset.mem_univ α)) le_rfl)
              exact mul_le_mul_of_nonneg_left (hc.trans (Real.exp_le_exp.mpr habs)) zero_le_two
          _ = 2 * Real.exp (|h| + ∑ α' : S, |Z ωG α'|) := by
              rw [← Finset.sum_mul, hw_sum ωW, one_mul]
      rw [Real.norm_eq_abs, abs_le]
      have hlog2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
      have hsum_nn : 0 ≤ ∑ α' : S, |Z ωG α'| := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
      constructor
      · linarith [Real.log_le_log zero_lt_two hlo, abs_nonneg h]
      · have h1 := Real.log_le_log (by linarith) hhi
        rw [Real.log_mul two_ne_zero (Real.exp_ne_zero _), Real.log_exp] at h1
        linarith
    have hint_cy : Integrable (fun ωG ↦
        Real.log (∑ α : S, w ωW α * Real.exp (Y ωG α))) μG := by
      have hm_cy : Measurable (fun ωG ↦ Real.log (∑ α : S, w ωW α * Real.exp (Y ωG α))) :=
        Real.measurable_log.comp (Finset.measurable_sum Finset.univ fun α _ ↦
          measurable_const.mul (Real.continuous_exp.measurable.comp (hYm α)))
      have hdom : Integrable (fun ωG ↦ ∑ α : S, |Y ωG α|) μG :=
        integrable_finsetSum Finset.univ fun α _ ↦ hint_y_abs α
      refine hdom.mono' hm_cy.aestronglyMeasurable (.of_forall fun ωG ↦ ?_)
      have hlo :
          Real.exp (-∑ α' : S, |Y ωG α'|) ≤ ∑ α : S, w ωW α * Real.exp (Y ωG α) := by
        calc Real.exp (-∑ α' : S, |Y ωG α'|)
            = ∑ α : S, w ωW α * Real.exp (-∑ α' : S, |Y ωG α'|) := by
              rw [← Finset.sum_mul, hw_sum ωW, one_mul]
          _ ≤ _ := Finset.sum_le_sum fun α _ ↦ mul_le_mul_of_nonneg_left
              (Real.exp_le_exp.mpr (by
                linarith [neg_abs_le (Y ωG α),
                  Finset.single_le_sum (fun α' _ ↦ abs_nonneg (Y ωG α'))
                    (Finset.mem_univ α)]))
              (hw_nn ωW α)
      have hhi :
          ∑ α : S, w ωW α * Real.exp (Y ωG α) ≤ Real.exp (∑ α' : S, |Y ωG α'|) := by
        calc _ ≤ ∑ α : S, w ωW α * Real.exp (∑ α' : S, |Y ωG α'|) :=
              Finset.sum_le_sum fun α _ ↦ mul_le_mul_of_nonneg_left
                (Real.exp_le_exp.mpr ((le_abs_self (Y ωG α)).trans
                  (Finset.single_le_sum (fun α' _ ↦ abs_nonneg (Y ωG α'))
                    (Finset.mem_univ α))))
                (hw_nn ωW α)
          _ = Real.exp (∑ α' : S, |Y ωG α'|) := by rw [← Finset.sum_mul, hw_sum ωW, one_mul]
      rw [Real.norm_eq_abs, abs_le]
      constructor
      · have h1 := Real.log_le_log (Real.exp_pos _) hlo; rwa [Real.log_exp] at h1
      · have h1 := Real.log_le_log ((Real.exp_pos _).trans_le hlo) hhi; rwa [Real.log_exp] at h1
    exact integral_sub hint_cz hint_cy
  have hpoly_eq :
      ((Pz.eval 0 + ∑ r ∈ Finset.Ico 1 (Pz.natDegree + 1), Pz.coeff r *
          ∑ d : Fin r → Fin r → Fin (k + 1),
            (∫ ωW : RuelleWeightState k B,
              leafBlockWeight m B ωW Finset.univ d / (ruelleTotalZ m B ωW) ^ r ∂μW) *
            gaussProdExpect fz r (β ^ 2 • Matrix.of fun i j ↦ q (d i j))) -
        (Py.eval 0 + ∑ r ∈ Finset.Ico 1 (Py.natDegree + 1), Py.coeff r *
          ∑ d : Fin r → Fin r → Fin (k + 1),
            (∫ ωW : RuelleWeightState k B,
              leafBlockWeight m B ωW Finset.univ d / (ruelleTotalZ m B ωW) ^ r ∂μW) *
            gaussProdExpect fy r ((β ^ 2 / 2) • hadamardSq (Matrix.of fun i j ↦ q (d i j))))) =
        ∫ ωW, polyFn ωW ∂μW := by
    have hZ_pow (r : ℕ) (ωW : RuelleWeightState k B) :
        (∫ ωG, (∑ α : S, w ωW α * fz (Z ωG α)) ^ r ∂μG) =
          ∑ d : Fin r → Fin r → Fin (k + 1),
            (∑ τ : Fin r → S,
              if ∀ i j : Fin r, meetDepth (τ i) (τ j) = d i j then ∏ i : Fin r, w ωW (τ i)
              else 0) *
            gaussProdExpect fz r (β ^ 2 • Matrix.of fun i j ↦ q (d i j)) := by
      have hgauss (τ : Fin r → S) :
          (∫ ωG, ∏ i : Fin r, fz (Z ωG (τ i)) ∂μG) =
            gaussProdExpect fz r
              (β ^ 2 • Matrix.of fun i j ↦ q (meetDepth (τ i) (τ j))) := by
        have hX_gauss : HasGaussianLaw (fun ωG i ↦ Z ωG (τ i)) μG :=
          hasGaussianLaw_leafField (parisiInc β q) τ
        have hX_cov (i j : Fin r) :
            cov[fun ωG ↦ Z ωG (τ i), fun ωG ↦ Z ωG (τ j); μG] =
              (β ^ 2 • Matrix.of fun a b : Fin r ↦ q (meetDepth (τ a) (τ b))) i j := by
          simpa [Matrix.smul_apply, smul_eq_mul] using hcovZ (τ i) (τ j)
        have hultra : IsUltrametricOn (Finset.univ : Finset (Fin r))
            (fun i j ↦ meetDepth (τ i) (τ j)) :=
          ⟨fun i _ j _ ↦ meetDepth_symm (τ i) (τ j), fun i _ ↦ meetDepth_self (τ i),
            fun i _ j _ l _ ↦ min_meetDepth_le (τ i) (τ j) (τ l)⟩
        have hpsd := posSemidef_smul (sq_nonneg β)
          (posSemidef_ultrametric_matrix hultra hq (by rw [hq0]))
        exact integral_prod_eq_gaussProdExpect hX_gauss (fun i ↦ hEZ (τ i)) hpsd hX_cov hfz
          (by positivity) hfz_bdd
      have hhint (τ : Fin r → S) :
          Integrable (fun ωG ↦ (∏ i : Fin r, w ωW (τ i)) * ∏ i : Fin r, fz (Z ωG (τ i)))
            μG := by
        have hm' : Measurable (fun ωG ↦
            (∏ i : Fin r, w ωW (τ i)) * ∏ i : Fin r, fz (Z ωG (τ i))) :=
          measurable_const.mul (Finset.measurable_prod Finset.univ fun i _ ↦
            hfz.measurable.comp (hZm (τ i)))
        refine Integrable.of_bound hm'.aestronglyMeasurable
          ((∏ i : Fin r, w ωW (τ i)) * (2 * Real.cosh (L + |h|)) ^ r)
          (.of_forall fun ωG ↦ ?_)
        rw [Real.norm_eq_abs, abs_mul,
          abs_of_nonneg (Finset.prod_nonneg fun i _ ↦ hw_nn ωW (τ i))]
        refine mul_le_mul_of_nonneg_left ?_ (Finset.prod_nonneg fun i _ ↦ hw_nn ωW (τ i))
        rw [Finset.abs_prod]
        calc ∏ i : Fin r, |fz (Z ωG (τ i))|
            ≤ ∏ _i : Fin r, (2 * Real.cosh (L + |h|)) :=
              Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) fun i _ ↦ hfz_bdd _
          _ = (2 * Real.cosh (L + |h|)) ^ r := by simp
      have hsplit_pow :
          (fun ωG ↦ (∑ α : S, w ωW α * fz (Z ωG α)) ^ r) =
            fun ωG ↦ ∑ τ : Fin r → S,
              (∏ i : Fin r, w ωW (τ i)) * ∏ i : Fin r, fz (Z ωG (τ i)) := by
        ext ωG
        have hpow : (∑ α : S, w ωW α * fz (Z ωG α)) ^ r =
            ∏ _i : Fin r, ∑ α : S, w ωW α * fz (Z ωG α) := by simp
        rw [hpow, Fintype.prod_sum]
        refine Finset.sum_congr rfl fun τ _ ↦ ?_
        rw [← Finset.prod_mul_distrib]
      rw [hsplit_pow, integral_finsetSum Finset.univ fun τ _ ↦ hhint τ]
      simp_rw [integral_const_mul, hgauss]
      let g : (Fin r → S) → Fin r → Fin r → Fin (k + 1) :=
        fun τ i j ↦ meetDepth (τ i) (τ j)
      have hgrp :
          (∑ τ : Fin r → S,
            (∏ i : Fin r, w ωW (τ i)) *
              gaussProdExpect fz r (β ^ 2 • Matrix.of fun i j ↦ q (g τ i j))) =
            ∑ d : Fin r → Fin r → Fin (k + 1),
              ∑ τ ∈ Finset.univ.filter (fun τ ↦ g τ = d),
                (∏ i : Fin r, w ωW (τ i)) *
                  gaussProdExpect fz r (β ^ 2 • Matrix.of fun i j ↦ q (d i j)) := by
        rw [← Finset.sum_fiberwise (Finset.univ : Finset (Fin r → S)) g]
        refine Finset.sum_congr rfl fun d _ ↦ Finset.sum_congr rfl fun τ hτ ↦ ?_
        have hgd : g τ = d := (Finset.mem_filter.mp hτ).2
        simp only [hgd]
      rw [hgrp]
      refine Finset.sum_congr rfl fun d _ ↦ ?_
      rw [← Finset.sum_mul, Finset.sum_filter]
      congr 1
      refine Finset.sum_congr rfl fun τ _ ↦ ?_
      simp [g, funext_iff]
    have hY_pow (r : ℕ) (ωW : RuelleWeightState k B) :
        (∫ ωG, (∑ α : S, w ωW α * fy (Y ωG α)) ^ r ∂μG) =
          ∑ d : Fin r → Fin r → Fin (k + 1),
            (∑ τ : Fin r → S,
              if ∀ i j : Fin r, meetDepth (τ i) (τ j) = d i j then ∏ i : Fin r, w ωW (τ i)
              else 0) *
            gaussProdExpect fy r
              ((β ^ 2 / 2) • hadamardSq (Matrix.of fun i j ↦ q (d i j))) := by
      have hgauss (τ : Fin r → S) :
          (∫ ωG, ∏ i : Fin r, fy (Y ωG (τ i)) ∂μG) =
            gaussProdExpect fy r
              ((β ^ 2 / 2) •
                hadamardSq (Matrix.of fun i j ↦ q (meetDepth (τ i) (τ j)))) := by
        have hX_gauss : HasGaussianLaw (fun ωG i ↦ Y ωG (τ i)) μG :=
          hasGaussianLaw_leafField (parisiRadInc β q) τ
        have hX_cov (i j : Fin r) :
            cov[fun ωG ↦ Y ωG (τ i), fun ωG ↦ Y ωG (τ j); μG] =
              ((β ^ 2 / 2) •
                hadamardSq (Matrix.of fun a b : Fin r ↦ q (meetDepth (τ a) (τ b)))) i j := by
          simpa [Matrix.smul_apply, smul_eq_mul, hadamardSq_apply, sq] using hcovY (τ i) (τ j)
        have hultra : IsUltrametricOn (Finset.univ : Finset (Fin r))
            (fun i j ↦ meetDepth (τ i) (τ j)) :=
          ⟨fun i _ j _ ↦ meetDepth_symm (τ i) (τ j), fun i _ ↦ meetDepth_self (τ i),
            fun i _ j _ l _ ↦ min_meetDepth_le (τ i) (τ j) (τ l)⟩
        have hpsd := posSemidef_smul (by positivity : 0 ≤ β ^ 2 / 2)
          (posSemidef_hadamardSq (posSemidef_ultrametric_matrix hultra hq (by rw [hq0])))
        exact integral_prod_eq_gaussProdExpect hX_gauss (fun i ↦ hEY (τ i)) hpsd hX_cov hfy
          (Real.exp_pos L).le hfy_bdd
      have hhint (τ : Fin r → S) :
          Integrable (fun ωG ↦ (∏ i : Fin r, w ωW (τ i)) * ∏ i : Fin r, fy (Y ωG (τ i)))
            μG := by
        have hm' : Measurable (fun ωG ↦
            (∏ i : Fin r, w ωW (τ i)) * ∏ i : Fin r, fy (Y ωG (τ i))) :=
          measurable_const.mul (Finset.measurable_prod Finset.univ fun i _ ↦
            hfy.measurable.comp (hYm (τ i)))
        refine Integrable.of_bound hm'.aestronglyMeasurable
          ((∏ i : Fin r, w ωW (τ i)) * (Real.exp L) ^ r) (.of_forall fun ωG ↦ ?_)
        rw [Real.norm_eq_abs, abs_mul,
          abs_of_nonneg (Finset.prod_nonneg fun i _ ↦ hw_nn ωW (τ i))]
        refine mul_le_mul_of_nonneg_left ?_ (Finset.prod_nonneg fun i _ ↦ hw_nn ωW (τ i))
        rw [Finset.abs_prod]
        calc ∏ i : Fin r, |fy (Y ωG (τ i))|
            ≤ ∏ _i : Fin r, Real.exp L :=
              Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) fun i _ ↦ hfy_bdd _
          _ = (Real.exp L) ^ r := by simp
      have hsplit_pow :
          (fun ωG ↦ (∑ α : S, w ωW α * fy (Y ωG α)) ^ r) =
            fun ωG ↦ ∑ τ : Fin r → S,
              (∏ i : Fin r, w ωW (τ i)) * ∏ i : Fin r, fy (Y ωG (τ i)) := by
        ext ωG
        have hpow : (∑ α : S, w ωW α * fy (Y ωG α)) ^ r =
            ∏ _i : Fin r, ∑ α : S, w ωW α * fy (Y ωG α) := by simp
        rw [hpow, Fintype.prod_sum]
        refine Finset.sum_congr rfl fun τ _ ↦ ?_
        rw [← Finset.prod_mul_distrib]
      rw [hsplit_pow, integral_finsetSum Finset.univ fun τ _ ↦ hhint τ]
      simp_rw [integral_const_mul, hgauss]
      let g : (Fin r → S) → Fin r → Fin r → Fin (k + 1) :=
        fun τ i j ↦ meetDepth (τ i) (τ j)
      have hgrp :
          (∑ τ : Fin r → S,
            (∏ i : Fin r, w ωW (τ i)) *
              gaussProdExpect fy r
                ((β ^ 2 / 2) • hadamardSq (Matrix.of fun i j ↦ q (g τ i j)))) =
            ∑ d : Fin r → Fin r → Fin (k + 1),
              ∑ τ ∈ Finset.univ.filter (fun τ ↦ g τ = d),
                (∏ i : Fin r, w ωW (τ i)) *
                  gaussProdExpect fy r
                    ((β ^ 2 / 2) • hadamardSq (Matrix.of fun i j ↦ q (d i j))) := by
        rw [← Finset.sum_fiberwise (Finset.univ : Finset (Fin r → S)) g]
        refine Finset.sum_congr rfl fun d _ ↦ Finset.sum_congr rfl fun τ hτ ↦ ?_
        have hgd : g τ = d := (Finset.mem_filter.mp hτ).2
        simp only [hgd]
      rw [hgrp]
      refine Finset.sum_congr rfl fun d _ ↦ ?_
      rw [← Finset.sum_mul, Finset.sum_filter]
      congr 1
      refine Finset.sum_congr rfl fun τ _ ↦ ?_
      simp [g, funext_iff]
    have hblock_ae (r : ℕ) (d : Fin r → Fin r → Fin (k + 1)) :
        (fun ωW : RuelleWeightState k B ↦
          ∑ τ : Fin r → S,
            if ∀ i j : Fin r, meetDepth (τ i) (τ j) = d i j then ∏ i : Fin r, w ωW (τ i)
            else 0) =ᵐ[μW]
          fun ωW : RuelleWeightState k B ↦
            leafBlockWeight m B ωW Finset.univ d / (ruelleTotalZ m B ωW) ^ r := by
      filter_upwards [ae_ruelleWeightGood B] with ωW hg
      have hz := ruelleTotalZ_pos_of_good m B hB hg
      have hw_eq (α : S) :
          w ωW α = leafWeight m B ωW α / ruelleTotalZ m B ωW := by
        simp [w, hg]
      let eqv : (Fin r → S) ≃ (↥(Finset.univ : Finset (Fin r)) → S) :=
        ⟨fun τ u ↦ τ u.val, fun α i ↦ α ⟨i, Finset.mem_univ i⟩,
          fun _ ↦ rfl, fun _ ↦ rfl⟩
      let fτ : (Fin r → S) → ℝ := fun τ ↦
        if ∀ i j : Fin r, meetDepth (τ i) (τ j) = d i j then
          ∏ i : Fin r, leafWeight m B ωW (τ i)
        else 0
      change (∑ τ : Fin r → S, if ∀ i j : Fin r, meetDepth (τ i) (τ j) = d i j then
          ∏ i : Fin r, w ωW (τ i) else 0) =
        (∑ α : ↥(Finset.univ : Finset (Fin r)) → S,
          if ∀ u v : ↥(Finset.univ : Finset (Fin r)), meetDepth (α u) (α v) = d u.val v.val then
            ∏ u : ↥(Finset.univ : Finset (Fin r)), leafWeight m B ωW (α u) else 0) /
          (ruelleTotalZ m B ωW) ^ r
      rw [← Fintype.sum_equiv eqv fτ (fun α ↦
        if ∀ u v : ↥(Finset.univ : Finset (Fin r)), meetDepth (α u) (α v) = d u.val v.val then
          ∏ u : ↥(Finset.univ : Finset (Fin r)), leafWeight m B ωW (α u) else 0)
        (fun τ ↦ by
          have hcond :
              (∀ i j : Fin r, meetDepth (τ i) (τ j) = d i j) ↔
                (∀ u v : ↥(Finset.univ : Finset (Fin r)),
                  meetDepth (eqv τ u) (eqv τ v) = d u.val v.val) :=
            ⟨fun hc u v ↦ hc u.val v.val,
              fun hc i j ↦ hc ⟨i, Finset.mem_univ i⟩ ⟨j, Finset.mem_univ j⟩⟩
          dsimp only [fτ]
          by_cases h1 : ∀ i j : Fin r, meetDepth (τ i) (τ j) = d i j
          · have h2 := hcond.mp h1
            simp only [eq_true h1, eq_true h2, ite_true]
            let eqvFin : Fin r ≃ ↥(Finset.univ : Finset (Fin r)) :=
              ⟨fun i ↦ ⟨i, Finset.mem_univ i⟩, Subtype.val, fun _ ↦ rfl, fun _ ↦ rfl⟩
            exact Fintype.prod_equiv eqvFin
              (fun i ↦ leafWeight m B ωW (τ i))
              (fun u ↦ leafWeight m B ωW (eqv τ u)) (fun _ ↦ rfl)
          · have h2 : ¬ ∀ u v : ↥(Finset.univ : Finset (Fin r)),
                meetDepth (eqv τ u) (eqv τ v) = d u.val v.val := fun h ↦ h1 (hcond.mpr h)
            simp only [eq_false h1, eq_false h2, ite_false]), Finset.sum_div]
      dsimp only [fτ]
      refine Finset.sum_congr rfl fun τ _ ↦ ?_
      split_ifs
      · simp_rw [hw_eq, Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ,
          Fintype.card_fin]
      · simp
    have hint_w_block (r : ℕ) (d : Fin r → Fin r → Fin (k + 1)) :
        Integrable (fun ωW : RuelleWeightState k B ↦
          ∑ τ : Fin r → S,
            if ∀ i j : Fin r, meetDepth (τ i) (τ j) = d i j then ∏ i : Fin r, w ωW (τ i)
            else 0) μW := by
      have hm_b : Measurable (fun ωW : RuelleWeightState k B ↦
          ∑ τ : Fin r → S,
            if ∀ i j : Fin r, meetDepth (τ i) (τ j) = d i j then ∏ i : Fin r, w ωW (τ i)
            else 0) := by
        refine Finset.measurable_sum Finset.univ fun τ _ ↦ ?_
        by_cases hcond : ∀ i j : Fin r, meetDepth (τ i) (τ j) = d i j
        · simp only [eq_true hcond, ite_true]
          exact Finset.measurable_prod Finset.univ fun i _ ↦ hw_meas (τ i)
        · simp only [eq_false hcond, ite_false]
          exact measurable_const
      refine Integrable.of_bound hm_b.aestronglyMeasurable 1 (.of_forall fun ωW ↦ ?_)
      have hnn : 0 ≤ ∑ τ : Fin r → S,
          if ∀ i j : Fin r, meetDepth (τ i) (τ j) = d i j then ∏ i : Fin r, w ωW (τ i)
          else 0 :=
        Finset.sum_nonneg fun τ _ ↦ by
          split_ifs
          · exact Finset.prod_nonneg fun i _ ↦ hw_nn ωW (τ i)
          · exact le_rfl
      have hle : (∑ τ : Fin r → S,
          if ∀ i j : Fin r, meetDepth (τ i) (τ j) = d i j then ∏ i : Fin r, w ωW (τ i)
          else 0) ≤ 1 := by
        calc _ ≤ ∑ τ : Fin r → S, ∏ i : Fin r, w ωW (τ i) :=
              Finset.sum_le_sum fun τ _ ↦ by
                split_ifs
                · exact le_rfl
                · exact Finset.prod_nonneg fun i _ ↦ hw_nn ωW (τ i)
          _ = (∑ α : S, w ωW α) ^ r := by
              have hpow : (∑ α : S, w ωW α) ^ r =
                  ∏ _i : Fin r, ∑ α : S, w ωW α := by simp
              rw [hpow, Fintype.prod_sum]
          _ = 1 := by rw [hw_sum ωW, one_pow]
      rw [Real.norm_eq_abs, abs_of_nonneg hnn]
      exact hle
    have hpoly_pt (ωW : RuelleWeightState k B) :
        polyFn ωW =
          (Pz.eval 0 + ∑ r ∈ Finset.Ico 1 (Pz.natDegree + 1), Pz.coeff r *
            ∑ d : Fin r → Fin r → Fin (k + 1),
              (∑ τ : Fin r → S,
                if ∀ i j : Fin r, meetDepth (τ i) (τ j) = d i j then ∏ i : Fin r, w ωW (τ i)
                else 0) *
              gaussProdExpect fz r (β ^ 2 • Matrix.of fun i j ↦ q (d i j))) -
          (Py.eval 0 + ∑ r ∈ Finset.Ico 1 (Py.natDegree + 1), Py.coeff r *
            ∑ d : Fin r → Fin r → Fin (k + 1),
              (∑ τ : Fin r → S,
                if ∀ i j : Fin r, meetDepth (τ i) (τ j) = d i j then ∏ i : Fin r, w ωW (τ i)
                else 0) *
              gaussProdExpect fy r
                ((β ^ 2 / 2) • hadamardSq (Matrix.of fun i j ↦ q (d i j)))) := by
      have hZ_pow_int (r : ℕ) :
          Integrable (fun ωG ↦ Pz.coeff r * (∑ α : S, w ωW α * fz (Z ωG α)) ^ r) μG := by
        have hm' :
            Measurable (fun ωG ↦ Pz.coeff r * (∑ α : S, w ωW α * fz (Z ωG α)) ^ r) :=
          measurable_const.mul ((Finset.measurable_sum Finset.univ fun α _ ↦
            measurable_const.mul (hfz.measurable.comp (hZm α))).pow_const r)
        refine Integrable.of_bound hm'.aestronglyMeasurable
          (|Pz.coeff r| * (2 * Real.cosh (L + |h|)) ^ r) (.of_forall fun ωG ↦ ?_)
        rw [Real.norm_eq_abs, abs_mul]
        refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
        rw [abs_pow]
        refine pow_le_pow_left₀ (abs_nonneg _) ?_ r
        calc |∑ α : S, w ωW α * fz (Z ωG α)|
            ≤ ∑ α : S, w ωW α * (2 * Real.cosh (L + |h|)) :=
              (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun α _ ↦ by
                rw [abs_mul, abs_of_nonneg (hw_nn ωW α)]
                exact mul_le_mul_of_nonneg_left (hfz_bdd _) (hw_nn ωW α))
          _ = 2 * Real.cosh (L + |h|) := by rw [← Finset.sum_mul, hw_sum ωW, one_mul]
      have hY_pow_int (r : ℕ) :
          Integrable (fun ωG ↦ Py.coeff r * (∑ α : S, w ωW α * fy (Y ωG α)) ^ r) μG := by
        have hm' :
            Measurable (fun ωG ↦ Py.coeff r * (∑ α : S, w ωW α * fy (Y ωG α)) ^ r) :=
          measurable_const.mul ((Finset.measurable_sum Finset.univ fun α _ ↦
            measurable_const.mul (hfy.measurable.comp (hYm α))).pow_const r)
        refine Integrable.of_bound hm'.aestronglyMeasurable
          (|Py.coeff r| * (Real.exp L) ^ r) (.of_forall fun ωG ↦ ?_)
        rw [Real.norm_eq_abs, abs_mul]
        refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
        rw [abs_pow]
        refine pow_le_pow_left₀ (abs_nonneg _) ?_ r
        calc |∑ α : S, w ωW α * fy (Y ωG α)|
            ≤ ∑ α : S, w ωW α * Real.exp L :=
              (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun α _ ↦ by
                rw [abs_mul, abs_of_nonneg (hw_nn ωW α)]
                exact mul_le_mul_of_nonneg_left (hfy_bdd _) (hw_nn ωW α))
          _ = Real.exp L := by rw [← Finset.sum_mul, hw_sum ωW, one_mul]
      have hZ_eval :
          (∫ ωG, Pz.eval (∑ α : S, w ωW α * fz (Z ωG α)) ∂μG) =
            Pz.eval 0 + ∑ r ∈ Finset.Ico 1 (Pz.natDegree + 1), Pz.coeff r *
              ∑ d : Fin r → Fin r → Fin (k + 1),
                (∑ τ : Fin r → S,
                  if ∀ i j : Fin r, meetDepth (τ i) (τ j) = d i j then
                    ∏ i : Fin r, w ωW (τ i)
                  else 0) *
                gaussProdExpect fz r (β ^ 2 • Matrix.of fun i j ↦ q (d i j)) := by
        have hpeq : (fun ωG ↦ Pz.eval (∑ α : S, w ωW α * fz (Z ωG α))) =
            fun ωG ↦ Pz.eval 0 + ∑ r ∈ Finset.Ico 1 (Pz.natDegree + 1),
              Pz.coeff r * (∑ α : S, w ωW α * fz (Z ωG α)) ^ r :=
          funext fun _ ↦ polynomial_eval_eq_zero_add _
        rw [hpeq, integral_add (integrable_const (Pz.eval 0) (μ := μG))
            (integrable_finsetSum (Finset.Ico 1 (Pz.natDegree + 1)) fun r _ ↦ hZ_pow_int r),
          integral_const, Measure.real_def, (inferInstance : IsProbabilityMeasure μG).measure_univ,
          ENNReal.toReal_one, one_smul,
          integral_finsetSum (Finset.Ico 1 (Pz.natDegree + 1)) fun r _ ↦ hZ_pow_int r]
        congr 1
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        rw [integral_const_mul, hZ_pow r ωW]
      have hY_eval :
          (∫ ωG, Py.eval (∑ α : S, w ωW α * fy (Y ωG α)) ∂μG) =
            Py.eval 0 + ∑ r ∈ Finset.Ico 1 (Py.natDegree + 1), Py.coeff r *
              ∑ d : Fin r → Fin r → Fin (k + 1),
                (∑ τ : Fin r → S,
                  if ∀ i j : Fin r, meetDepth (τ i) (τ j) = d i j then
                    ∏ i : Fin r, w ωW (τ i)
                  else 0) *
                gaussProdExpect fy r
                  ((β ^ 2 / 2) • hadamardSq (Matrix.of fun i j ↦ q (d i j))) := by
        have hpeq : (fun ωG ↦ Py.eval (∑ α : S, w ωW α * fy (Y ωG α))) =
            fun ωG ↦ Py.eval 0 + ∑ r ∈ Finset.Ico 1 (Py.natDegree + 1),
              Py.coeff r * (∑ α : S, w ωW α * fy (Y ωG α)) ^ r :=
          funext fun _ ↦ polynomial_eval_eq_zero_add _
        rw [hpeq, integral_add (integrable_const (Py.eval 0) (μ := μG))
            (integrable_finsetSum (Finset.Ico 1 (Py.natDegree + 1)) fun r _ ↦ hY_pow_int r),
          integral_const, Measure.real_def, (inferInstance : IsProbabilityMeasure μG).measure_univ,
          ENNReal.toReal_one, one_smul,
          integral_finsetSum (Finset.Ico 1 (Py.natDegree + 1)) fun r _ ↦ hY_pow_int r]
        congr 1
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        rw [integral_const_mul, hY_pow r ωW]
      dsimp only [polyFn]
      rw [hZ_eval, hY_eval]
    have hZ_int :
        (∫ ωW, (Pz.eval 0 + ∑ r ∈ Finset.Ico 1 (Pz.natDegree + 1), Pz.coeff r *
            ∑ d : Fin r → Fin r → Fin (k + 1),
              (∑ τ : Fin r → S,
                if ∀ i j : Fin r, meetDepth (τ i) (τ j) = d i j then ∏ i : Fin r, w ωW (τ i)
                else 0) *
              gaussProdExpect fz r (β ^ 2 • Matrix.of fun i j ↦ q (d i j))) ∂μW) =
          Pz.eval 0 + ∑ r ∈ Finset.Ico 1 (Pz.natDegree + 1), Pz.coeff r *
            ∑ d : Fin r → Fin r → Fin (k + 1),
              (∫ ωW, leafBlockWeight m B ωW Finset.univ d / (ruelleTotalZ m B ωW) ^ r ∂μW) *
              gaussProdExpect fz r (β ^ 2 • Matrix.of fun i j ↦ q (d i j)) := by
      have hint_r (r : ℕ) : Integrable (fun ωW ↦ Pz.coeff r *
          ∑ d : Fin r → Fin r → Fin (k + 1),
            (∑ τ : Fin r → S,
              if ∀ i j : Fin r, meetDepth (τ i) (τ j) = d i j then ∏ i : Fin r, w ωW (τ i)
              else 0) *
            gaussProdExpect fz r (β ^ 2 • Matrix.of fun i j ↦ q (d i j))) μW :=
        (integrable_finsetSum Finset.univ fun d _ ↦
          (hint_w_block r d).mul_const _).const_mul _
      rw [integral_add (integrable_const (Pz.eval 0) (μ := μW))
          (integrable_finsetSum (Finset.Ico 1 (Pz.natDegree + 1)) fun r _ ↦ hint_r r),
        integral_const, Measure.real_def, (instIsProbRuelleWeight k B).measure_univ,
        ENNReal.toReal_one, one_smul,
        integral_finsetSum (Finset.Ico 1 (Pz.natDegree + 1)) fun r _ ↦ hint_r r]
      congr 1
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [integral_const_mul, integral_finsetSum Finset.univ fun d _ ↦
        (hint_w_block r d).mul_const _]
      congr 1
      refine Finset.sum_congr rfl fun d _ ↦ ?_
      rw [integral_mul_const, integral_congr_ae (hblock_ae r d)]
    have hY_int :
        (∫ ωW, (Py.eval 0 + ∑ r ∈ Finset.Ico 1 (Py.natDegree + 1), Py.coeff r *
            ∑ d : Fin r → Fin r → Fin (k + 1),
              (∑ τ : Fin r → S,
                if ∀ i j : Fin r, meetDepth (τ i) (τ j) = d i j then ∏ i : Fin r, w ωW (τ i)
                else 0) *
              gaussProdExpect fy r
                ((β ^ 2 / 2) • hadamardSq (Matrix.of fun i j ↦ q (d i j)))) ∂μW) =
          Py.eval 0 + ∑ r ∈ Finset.Ico 1 (Py.natDegree + 1), Py.coeff r *
            ∑ d : Fin r → Fin r → Fin (k + 1),
              (∫ ωW, leafBlockWeight m B ωW Finset.univ d / (ruelleTotalZ m B ωW) ^ r ∂μW) *
              gaussProdExpect fy r
              ((β ^ 2 / 2) • hadamardSq (Matrix.of fun i j ↦ q (d i j))) := by
      have hint_r (r : ℕ) : Integrable (fun ωW ↦ Py.coeff r *
          ∑ d : Fin r → Fin r → Fin (k + 1),
            (∑ τ : Fin r → S,
              if ∀ i j : Fin r, meetDepth (τ i) (τ j) = d i j then ∏ i : Fin r, w ωW (τ i)
              else 0) *
            gaussProdExpect fy r
              ((β ^ 2 / 2) • hadamardSq (Matrix.of fun i j ↦ q (d i j)))) μW :=
        (integrable_finsetSum Finset.univ fun d _ ↦
          (hint_w_block r d).mul_const _).const_mul _
      rw [integral_add (integrable_const (Py.eval 0) (μ := μW))
          (integrable_finsetSum (Finset.Ico 1 (Py.natDegree + 1)) fun r _ ↦ hint_r r),
        integral_const, Measure.real_def, (instIsProbRuelleWeight k B).measure_univ,
        ENNReal.toReal_one, one_smul,
        integral_finsetSum (Finset.Ico 1 (Py.natDegree + 1)) fun r _ ↦ hint_r r]
      congr 1
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [integral_const_mul, integral_finsetSum Finset.univ fun d _ ↦
        (hint_w_block r d).mul_const _]
      congr 1
      refine Finset.sum_congr rfl fun d _ ↦ ?_
      rw [integral_mul_const, integral_congr_ae (hblock_ae r d)]
    have hint_Z_tot : Integrable (fun ωW ↦ Pz.eval 0 + ∑ r ∈ Finset.Ico 1 (Pz.natDegree + 1),
        Pz.coeff r * ∑ d : Fin r → Fin r → Fin (k + 1),
          (∑ τ : Fin r → S,
            if ∀ i j : Fin r, meetDepth (τ i) (τ j) = d i j then
              ∏ i : Fin r, w ωW (τ i) else 0) *
          gaussProdExpect fz r (β ^ 2 • Matrix.of fun i j ↦ q (d i j))) μW :=
      (integrable_const _).add (integrable_finsetSum _ fun r _ ↦
        (integrable_finsetSum _ fun d _ ↦ (hint_w_block r d).mul_const _).const_mul _)
    have hint_Y_tot : Integrable (fun ωW ↦ Py.eval 0 + ∑ r ∈ Finset.Ico 1 (Py.natDegree + 1),
        Py.coeff r * ∑ d : Fin r → Fin r → Fin (k + 1),
          (∑ τ : Fin r → S,
            if ∀ i j : Fin r, meetDepth (τ i) (τ j) = d i j then
              ∏ i : Fin r, w ωW (τ i) else 0) *
          gaussProdExpect fy r
            ((β ^ 2 / 2) • hadamardSq (Matrix.of fun i j ↦ q (d i j)))) μW :=
      (integrable_const _).add (integrable_finsetSum _ fun r _ ↦
        (integrable_finsetSum _ fun d _ ↦ (hint_w_block r d).mul_const _).const_mul _)
    simp_rw [hpoly_pt]
    rw [integral_sub hint_Z_tot hint_Y_tot, hZ_int, hY_int]
  have hpoly_int : Integrable polyFn μW := by
    have hm_pz : Measurable (fun p : RuelleWeightState k B × RuelleGaussState k B ↦
        Pz.eval (∑ α : S, w p.1 α * (2 * Real.cosh (satL L (Z p.2 α) + h)))) :=
      Pz.continuous.measurable.comp (Finset.measurable_sum Finset.univ fun α _ ↦
        ((hw_meas α).comp measurable_fst).mul (measurable_const.mul
          (Real.continuous_cosh.measurable.comp
            (((continuous_satL L).measurable.comp ((hZm α).comp measurable_snd)).add
              measurable_const))))
    have hm_py : Measurable (fun p : RuelleWeightState k B × RuelleGaussState k B ↦
        Py.eval (∑ α : S, w p.1 α * Real.exp (satL L (Y p.2 α)))) :=
      Py.continuous.measurable.comp (Finset.measurable_sum Finset.univ fun α _ ↦
        ((hw_meas α).comp measurable_fst).mul (Real.continuous_exp.measurable.comp
          ((continuous_satL L).measurable.comp ((hYm α).comp measurable_snd))))
    have hint_pz : Integrable (fun ωW ↦ ∫ ωG,
        Pz.eval (∑ α : S, w ωW α * (2 * Real.cosh (satL L (Z ωG α) + h))) ∂μG) μW := by
      let Mpz : ℝ := ∑ r ∈ Finset.range (Pz.natDegree + 1),
        |Pz.coeff r| * (2 * Real.cosh (L + |h|)) ^ r
      have hp_int : Integrable (fun p : RuelleWeightState k B × RuelleGaussState k B ↦
          Pz.eval (∑ α : S, w p.1 α * (2 * Real.cosh (satL L (Z p.2 α) + h))))
          (μW.prod μG) := by
        refine Integrable.of_bound hm_pz.aestronglyMeasurable Mpz (.of_forall fun p ↦ ?_)
        rw [Real.norm_eq_abs, Polynomial.eval_eq_sum_range]
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun r _ ↦ ?_)
        rw [abs_mul, abs_pow]
        refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) ?_ r) (abs_nonneg _)
        calc |∑ α : S, w p.1 α * (2 * Real.cosh (satL L (Z p.2 α) + h))|
            ≤ ∑ α : S, w p.1 α * (2 * Real.cosh (L + |h|)) :=
              (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun α _ ↦ by
                rw [abs_mul, abs_of_nonneg (hw_nn p.1 α), abs_of_pos (by positivity)]
                exact mul_le_mul_of_nonneg_left (two_cosh_satL_mem_Icc hL h _).2 (hw_nn p.1 α))
          _ = 2 * Real.cosh (L + |h|) := by rw [← Finset.sum_mul, hw_sum p.1, one_mul]
      exact hp_int.integral_prod_left
    have hint_py : Integrable (fun ωW ↦ ∫ ωG,
        Py.eval (∑ α : S, w ωW α * Real.exp (satL L (Y ωG α))) ∂μG) μW := by
      let Mpy : ℝ := ∑ r ∈ Finset.range (Py.natDegree + 1), |Py.coeff r| * (Real.exp L) ^ r
      have hp_int : Integrable (fun p : RuelleWeightState k B × RuelleGaussState k B ↦
          Py.eval (∑ α : S, w p.1 α * Real.exp (satL L (Y p.2 α)))) (μW.prod μG) := by
        refine Integrable.of_bound hm_py.aestronglyMeasurable Mpy (.of_forall fun p ↦ ?_)
        rw [Real.norm_eq_abs, Polynomial.eval_eq_sum_range]
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun r _ ↦ ?_)
        rw [abs_mul, abs_pow]
        refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) ?_ r) (abs_nonneg _)
        calc |∑ α : S, w p.1 α * Real.exp (satL L (Y p.2 α))|
            ≤ ∑ α : S, w p.1 α * Real.exp L :=
              (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun α _ ↦ by
                rw [abs_mul, abs_of_nonneg (hw_nn p.1 α), abs_of_pos (Real.exp_pos _)]
                exact mul_le_mul_of_nonneg_left (exp_satL_mem_Icc hL _).2 (hw_nn p.1 α))
          _ = Real.exp L := by rw [← Finset.sum_mul, hw_sum p.1, one_mul]
      exact hp_int.integral_prod_left
    exact hint_pz.sub hint_py
  have hcav_int : Integrable cavFn μW := by
    have hm_cz : Measurable (fun p : RuelleWeightState k B × RuelleGaussState k B ↦
        Real.log (∑ α : S, w p.1 α * (2 * Real.cosh (Z p.2 α + h)))) :=
      Real.measurable_log.comp (Finset.measurable_sum Finset.univ fun α _ ↦
        ((hw_meas α).comp measurable_fst).mul (measurable_const.mul
          (Real.continuous_cosh.measurable.comp
            (((hZm α).comp measurable_snd).add measurable_const))))
    have hm_cy : Measurable (fun p : RuelleWeightState k B × RuelleGaussState k B ↦
        Real.log (∑ α : S, w p.1 α * Real.exp (Y p.2 α))) :=
      Real.measurable_log.comp (Finset.measurable_sum Finset.univ fun α _ ↦
        ((hw_meas α).comp measurable_fst).mul
          (Real.continuous_exp.measurable.comp ((hYm α).comp measurable_snd)))
    have hint_z_abs (α : S) : Integrable (fun ωG ↦ |Z ωG α|) μG :=
      ((memLp_id_gaussianReal' 2 (by simp)).norm.comp_measurePreserving
        ⟨hZm α, hvZ_law α⟩).integrable one_le_two
    have hint_y_abs (α : S) : Integrable (fun ωG ↦ |Y ωG α|) μG :=
      ((memLp_id_gaussianReal' 2 (by simp)).norm.comp_measurePreserving
        ⟨hYm α, hvY_law α⟩).integrable one_le_two
    have hint_cz : Integrable (fun ωW ↦ ∫ ωG,
        Real.log (∑ α : S, w ωW α * (2 * Real.cosh (Z ωG α + h))) ∂μG) μW := by
      have hdom : Integrable (fun p : RuelleWeightState k B × RuelleGaussState k B ↦
          Real.log 2 + |h| + ∑ α : S, |Z p.2 α|) (μW.prod μG) :=
        ((integrable_const _).add (integrable_const _)).add
          (integrable_finsetSum Finset.univ fun α _ ↦ (hint_z_abs α).comp_snd μW)
      have hp_int : Integrable (fun p : RuelleWeightState k B × RuelleGaussState k B ↦
          Real.log (∑ α : S, w p.1 α * (2 * Real.cosh (Z p.2 α + h)))) (μW.prod μG) := by
        refine hdom.mono' hm_cz.aestronglyMeasurable (.of_forall fun p ↦ ?_)
        have hlo : 2 ≤ ∑ α : S, w p.1 α * (2 * Real.cosh (Z p.2 α + h)) := by
          calc (2 : ℝ) = ∑ α : S, w p.1 α * 2 := by
                rw [← Finset.sum_mul, hw_sum p.1, one_mul]
            _ ≤ _ := Finset.sum_le_sum fun α _ ↦ mul_le_mul_of_nonneg_left
                (by linarith [Real.one_le_cosh (Z p.2 α + h)]) (hw_nn p.1 α)
        have hhi : ∑ α : S, w p.1 α * (2 * Real.cosh (Z p.2 α + h)) ≤
            2 * Real.exp (|h| + ∑ α' : S, |Z p.2 α'|) := by
          calc _ ≤ ∑ α : S, w p.1 α * (2 * Real.exp (|h| + ∑ α' : S, |Z p.2 α'|)) := by
                refine Finset.sum_le_sum fun α _ ↦ mul_le_mul_of_nonneg_left ?_ (hw_nn p.1 α)
                have hc : Real.cosh (Z p.2 α + h) ≤ Real.exp |Z p.2 α + h| := by
                  rw [Real.cosh_eq]
                  linarith [Real.exp_le_exp.mpr (le_abs_self (Z p.2 α + h)),
                    Real.exp_le_exp.mpr (neg_le_abs (Z p.2 α + h))]
                have habs : |Z p.2 α + h| ≤ |h| + ∑ α' : S, |Z p.2 α'| :=
                  (abs_add_le _ _).trans (by
                    rw [add_comm |h|]
                    exact add_le_add (Finset.single_le_sum (fun α' _ ↦ abs_nonneg (Z p.2 α'))
                      (Finset.mem_univ α)) le_rfl)
                exact mul_le_mul_of_nonneg_left (hc.trans (Real.exp_le_exp.mpr habs)) zero_le_two
            _ = 2 * Real.exp (|h| + ∑ α' : S, |Z p.2 α'|) := by
                rw [← Finset.sum_mul, hw_sum p.1, one_mul]
        rw [Real.norm_eq_abs, abs_le]
        have hlog2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
        have hsum_nn : 0 ≤ ∑ α' : S, |Z p.2 α'| := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
        constructor
        · linarith [Real.log_le_log zero_lt_two hlo, abs_nonneg h]
        · have h1 := Real.log_le_log (by linarith) hhi
          rw [Real.log_mul two_ne_zero (Real.exp_ne_zero _), Real.log_exp] at h1
          linarith
      exact hp_int.integral_prod_left
    have hint_cy : Integrable (fun ωW ↦ ∫ ωG,
        Real.log (∑ α : S, w ωW α * Real.exp (Y ωG α)) ∂μG) μW := by
      have hdom : Integrable (fun p : RuelleWeightState k B × RuelleGaussState k B ↦
          ∑ α : S, |Y p.2 α|) (μW.prod μG) :=
        integrable_finsetSum Finset.univ fun α _ ↦ (hint_y_abs α).comp_snd μW
      have hp_int : Integrable (fun p : RuelleWeightState k B × RuelleGaussState k B ↦
          Real.log (∑ α : S, w p.1 α * Real.exp (Y p.2 α))) (μW.prod μG) := by
        refine hdom.mono' hm_cy.aestronglyMeasurable (.of_forall fun p ↦ ?_)
        have hlo :
            Real.exp (-∑ α' : S, |Y p.2 α'|) ≤
              ∑ α : S, w p.1 α * Real.exp (Y p.2 α) := by
          calc Real.exp (-∑ α' : S, |Y p.2 α'|)
              = ∑ α : S, w p.1 α * Real.exp (-∑ α' : S, |Y p.2 α'|) := by
                rw [← Finset.sum_mul, hw_sum p.1, one_mul]
            _ ≤ _ := Finset.sum_le_sum fun α _ ↦ mul_le_mul_of_nonneg_left
                (Real.exp_le_exp.mpr (by
                  linarith [neg_abs_le (Y p.2 α),
                    Finset.single_le_sum (fun α' _ ↦ abs_nonneg (Y p.2 α'))
                      (Finset.mem_univ α)]))
                (hw_nn p.1 α)
        have hhi :
            ∑ α : S, w p.1 α * Real.exp (Y p.2 α) ≤ Real.exp (∑ α' : S, |Y p.2 α'|) := by
          calc _ ≤ ∑ α : S, w p.1 α * Real.exp (∑ α' : S, |Y p.2 α'|) :=
                Finset.sum_le_sum fun α _ ↦ mul_le_mul_of_nonneg_left
                  (Real.exp_le_exp.mpr ((le_abs_self (Y p.2 α)).trans
                    (Finset.single_le_sum (fun α' _ ↦ abs_nonneg (Y p.2 α'))
                      (Finset.mem_univ α))))
                  (hw_nn p.1 α)
            _ = Real.exp (∑ α' : S, |Y p.2 α'|) := by
                rw [← Finset.sum_mul, hw_sum p.1, one_mul]
        rw [Real.norm_eq_abs, abs_le]
        constructor
        · have h1 := Real.log_le_log (Real.exp_pos _) hlo; rwa [Real.log_exp] at h1
        · have h1 := Real.log_le_log ((Real.exp_pos _).trans_le hlo) hhi; rwa [Real.log_exp] at h1
      exact hp_int.integral_prod_left
    exact hint_cz.sub hint_cy
  have hpt (ωW : RuelleWeightState k B) :
      |polyFn ωW - cavFn ωW| ≤
        εz + εy + 4 * Real.exp (|h| - L / 2 + 9 / 8 * β ^ 2) +
          8 * Real.exp (-L / 2 + 9 / 2 * (β ^ 2 / 2)) := by
    have hz_sat := abs_integral_log_sum_two_cosh_sub_satL (w ωW) (hw_nn ωW) (hw_sum ωW) h hL
      (fun _ ↦ le_rfl) (sq_nonneg β) hZm hvZ_law
    have hy_sat := abs_integral_log_sum_exp_sub_satL (w ωW) (hw_nn ωW) (hw_sum ωW) hL
      (fun _ ↦ le_rfl) (by positivity : 0 ≤ β ^ 2 / 2) hYm hvY_law
    have hargZ_mem (ωG : RuelleGaussState k B) :
        ∑ α : S, w ωW α * (2 * Real.cosh (satL L (Z ωG α) + h)) ∈
          Set.Icc (2 : ℝ) (2 * Real.cosh (L + |h|)) :=
      ⟨by calc (2 : ℝ) = ∑ α : S, w ωW α * 2 := by
                rw [← Finset.sum_mul, hw_sum ωW, one_mul]
          _ ≤ _ := Finset.sum_le_sum fun α _ ↦
              mul_le_mul_of_nonneg_left (two_cosh_satL_mem_Icc hL h _).1 (hw_nn ωW α),
       by calc _ ≤ ∑ α : S, w ωW α * (2 * Real.cosh (L + |h|)) :=
              Finset.sum_le_sum fun α _ ↦
              mul_le_mul_of_nonneg_left (two_cosh_satL_mem_Icc hL h _).2 (hw_nn ωW α)
          _ = 2 * Real.cosh (L + |h|) := by rw [← Finset.sum_mul, hw_sum ωW, one_mul]⟩
    have hargY_mem (ωG : RuelleGaussState k B) :
        ∑ α : S, w ωW α * Real.exp (satL L (Y ωG α)) ∈
          Set.Icc (Real.exp (-L)) (Real.exp L) :=
      ⟨by calc Real.exp (-L) = ∑ α : S, w ωW α * Real.exp (-L) := by
                rw [← Finset.sum_mul, hw_sum ωW, one_mul]
          _ ≤ _ := Finset.sum_le_sum fun α _ ↦
              mul_le_mul_of_nonneg_left (exp_satL_mem_Icc hL _).1 (hw_nn ωW α),
       by calc _ ≤ ∑ α : S, w ωW α * Real.exp L := Finset.sum_le_sum fun α _ ↦
              mul_le_mul_of_nonneg_left (exp_satL_mem_Icc hL _).2 (hw_nn ωW α)
          _ = Real.exp L := by rw [← Finset.sum_mul, hw_sum ωW, one_mul]⟩
    have hz_poly :
        |(∫ ωG,
            Pz.eval (∑ α : S, w ωW α * (2 * Real.cosh (satL L (Z ωG α) + h))) ∂μG) -
          (∫ ωG,
            Real.log (∑ α : S, w ωW α * (2 * Real.cosh (satL L (Z ωG α) + h))) ∂μG)| ≤
          εz := by
      have hm1 : Measurable (fun ωG ↦
          Pz.eval (∑ α : S, w ωW α * (2 * Real.cosh (satL L (Z ωG α) + h)))) :=
        Pz.continuous.measurable.comp (Finset.measurable_sum Finset.univ fun α _ ↦
          measurable_const.mul (measurable_const.mul (Real.continuous_cosh.measurable.comp
            (((continuous_satL L).measurable.comp (hZm α)).add measurable_const))))
      have hm2 : Measurable (fun ωG ↦
          Real.log (∑ α : S, w ωW α * (2 * Real.cosh (satL L (Z ωG α) + h)))) :=
        Real.measurable_log.comp (Finset.measurable_sum Finset.univ fun α _ ↦
          measurable_const.mul (measurable_const.mul (Real.continuous_cosh.measurable.comp
            (((continuous_satL L).measurable.comp (hZm α)).add measurable_const))))
      have hint2 : Integrable (fun ωG ↦
          Real.log (∑ α : S, w ωW α * (2 * Real.cosh (satL L (Z ωG α) + h)))) μG := by
        refine Integrable.of_bound hm2.aestronglyMeasurable
          (Real.log (2 * Real.cosh (L + |h|))) (.of_forall fun ωG ↦ ?_)
        have hm' := hargZ_mem ωG
        rw [Real.norm_eq_abs, abs_le]
        have hlog_cosh : 0 ≤ Real.log (2 * Real.cosh (L + |h|)) :=
          (Real.log_nonneg (by norm_num)).trans (Real.log_le_log two_pos (hm'.1.trans hm'.2))
        exact ⟨by linarith [Real.log_le_log two_pos hm'.1,
            Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2)],
          Real.log_le_log (by linarith [hm'.1]) hm'.2⟩
      have hint1 : Integrable (fun ωG ↦
          Pz.eval (∑ α : S, w ωW α * (2 * Real.cosh (satL L (Z ωG α) + h)))) μG := by
        refine Integrable.of_bound hm1.aestronglyMeasurable
          (Real.log (2 * Real.cosh (L + |h|)) + |εz|) (.of_forall fun ωG ↦ ?_)
        have hm' := hargZ_mem ωG
        have hlog_cosh : 0 ≤ Real.log (2 * Real.cosh (L + |h|)) :=
          (Real.log_nonneg (by norm_num)).trans (Real.log_le_log two_pos (hm'.1.trans hm'.2))
        have hlog_bnd :
            |Real.log (∑ α : S, w ωW α * (2 * Real.cosh (satL L (Z ωG α) + h)))| ≤
            Real.log (2 * Real.cosh (L + |h|)) :=
          abs_le.mpr ⟨by linarith [Real.log_le_log two_pos hm'.1,
              Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2)],
            Real.log_le_log (by linarith [hm'.1]) hm'.2⟩
        rw [Real.norm_eq_abs]
        have hlt := (hPz _ hm').le
        linarith [abs_sub_abs_le_abs_sub
          (Pz.eval (∑ α : S, w ωW α * (2 * Real.cosh (satL L (Z ωG α) + h))))
          (Real.log (∑ α : S, w ωW α * (2 * Real.cosh (satL L (Z ωG α) + h)))),
          le_abs_self εz]
      rw [← integral_sub hint1 hint2]
      calc |∫ ωG, (Pz.eval (∑ α : S, w ωW α * (2 * Real.cosh (satL L (Z ωG α) + h))) -
              Real.log (∑ α : S, w ωW α * (2 * Real.cosh (satL L (Z ωG α) + h)))) ∂μG|
          ≤ ∫ ωG, |Pz.eval (∑ α : S, w ωW α * (2 * Real.cosh (satL L (Z ωG α) + h))) -
              Real.log (∑ α : S, w ωW α * (2 * Real.cosh (satL L (Z ωG α) + h)))|
                ∂μG := by
            simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm (fun ωG ↦
              Pz.eval (∑ α : S, w ωW α * (2 * Real.cosh (satL L (Z ωG α) + h))) -
                Real.log (∑ α : S, w ωW α * (2 * Real.cosh (satL L (Z ωG α) + h))))
        _ ≤ ∫ _ωG, εz ∂μG :=
            integral_mono (hint1.sub hint2).abs (integrable_const εz) fun ωG ↦
              (hPz _ (hargZ_mem ωG)).le
        _ = εz := by simp [Measure.real_def]
    have hy_poly :
        |(∫ ωG, Py.eval (∑ α : S, w ωW α * Real.exp (satL L (Y ωG α))) ∂μG) -
          (∫ ωG, Real.log (∑ α : S, w ωW α * Real.exp (satL L (Y ωG α))) ∂μG)| ≤
          εy := by
      have hm1 :
          Measurable (fun ωG ↦ Py.eval (∑ α : S, w ωW α * Real.exp (satL L (Y ωG α)))) :=
        Py.continuous.measurable.comp (Finset.measurable_sum Finset.univ fun α _ ↦
          measurable_const.mul (Real.continuous_exp.measurable.comp
            ((continuous_satL L).measurable.comp (hYm α))))
      have hm2 : Measurable (fun ωG ↦
          Real.log (∑ α : S, w ωW α * Real.exp (satL L (Y ωG α)))) :=
        Real.measurable_log.comp (Finset.measurable_sum Finset.univ fun α _ ↦
          measurable_const.mul (Real.continuous_exp.measurable.comp
            ((continuous_satL L).measurable.comp (hYm α))))
      have hint2 : Integrable (fun ωG ↦
          Real.log (∑ α : S, w ωW α * Real.exp (satL L (Y ωG α)))) μG := by
        refine Integrable.of_bound hm2.aestronglyMeasurable L (.of_forall fun ωG ↦ ?_)
        have hm' := hargY_mem ωG
        rw [Real.norm_eq_abs, abs_le]
        exact ⟨by have := Real.log_le_log (Real.exp_pos _) hm'.1; rwa [Real.log_exp] at this,
          by have := Real.log_le_log ((Real.exp_pos _).trans_le hm'.1) hm'.2
             rwa [Real.log_exp] at this⟩
      have hint1 : Integrable (fun ωG ↦
          Py.eval (∑ α : S, w ωW α * Real.exp (satL L (Y ωG α)))) μG := by
        refine Integrable.of_bound hm1.aestronglyMeasurable (L + |εy|) (.of_forall fun ωG ↦ ?_)
        have hm' := hargY_mem ωG
        have hlog_bnd : |Real.log (∑ α : S, w ωW α * Real.exp (satL L (Y ωG α)))| ≤ L :=
          abs_le.mpr
            ⟨by have := Real.log_le_log (Real.exp_pos _) hm'.1; rwa [Real.log_exp] at this,
             by have := Real.log_le_log ((Real.exp_pos _).trans_le hm'.1) hm'.2
                rwa [Real.log_exp] at this⟩
        rw [Real.norm_eq_abs]
        have hlt := (hPy _ hm').le
        linarith [abs_sub_abs_le_abs_sub
          (Py.eval (∑ α : S, w ωW α * Real.exp (satL L (Y ωG α))))
          (Real.log (∑ α : S, w ωW α * Real.exp (satL L (Y ωG α)))), le_abs_self εy]
      rw [← integral_sub hint1 hint2]
      calc |∫ ωG, (Py.eval (∑ α : S, w ωW α * Real.exp (satL L (Y ωG α))) -
              Real.log (∑ α : S, w ωW α * Real.exp (satL L (Y ωG α)))) ∂μG|
          ≤ ∫ ωG, |Py.eval (∑ α : S, w ωW α * Real.exp (satL L (Y ωG α))) -
              Real.log (∑ α : S, w ωW α * Real.exp (satL L (Y ωG α)))| ∂μG := by
            simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm (fun ωG ↦
              Py.eval (∑ α : S, w ωW α * Real.exp (satL L (Y ωG α))) -
                Real.log (∑ α : S, w ωW α * Real.exp (satL L (Y ωG α))))
        _ ≤ ∫ _ωG, εy ∂μG :=
            integral_mono (hint1.sub hint2).abs (integrable_const εy) fun ωG ↦
              (hPy _ (hargY_mem ωG)).le
        _ = εy := by simp [Measure.real_def]
    dsimp only [polyFn, cavFn]
    have hZ_tot :
        |(∫ ωG,
            Pz.eval (∑ α : S, w ωW α * (2 * Real.cosh (satL L (Z ωG α) + h))) ∂μG) -
          (∫ ωG, Real.log (∑ α : S, w ωW α * (2 * Real.cosh (Z ωG α + h))) ∂μG)| ≤
          εz + 4 * Real.exp (|h| - L / 2 + 9 / 8 * β ^ 2) := by
      have htri := abs_sub_le
        (∫ ωG, Pz.eval (∑ α : S, w ωW α * (2 * Real.cosh (satL L (Z ωG α) + h))) ∂μG)
        (∫ ωG, Real.log (∑ α : S, w ωW α * (2 * Real.cosh (satL L (Z ωG α) + h))) ∂μG)
        (∫ ωG, Real.log (∑ α : S, w ωW α * (2 * Real.cosh (Z ωG α + h))) ∂μG)
      rw [abs_sub_comm
        (∫ ωG, Real.log (∑ α : S, w ωW α *
          (2 * Real.cosh (Z ωG α + h))) ∂μG)] at hz_sat
      linarith
    have hY_tot :
        |(∫ ωG, Py.eval (∑ α : S, w ωW α * Real.exp (satL L (Y ωG α))) ∂μG) -
          (∫ ωG, Real.log (∑ α : S, w ωW α * Real.exp (Y ωG α)) ∂μG)| ≤
          εy + 8 * Real.exp (-L / 2 + 9 / 2 * (β ^ 2 / 2)) := by
      have htri := abs_sub_le
        (∫ ωG, Py.eval (∑ α : S, w ωW α * Real.exp (satL L (Y ωG α))) ∂μG)
        (∫ ωG, Real.log (∑ α : S, w ωW α * Real.exp (satL L (Y ωG α))) ∂μG)
        (∫ ωG, Real.log (∑ α : S, w ωW α * Real.exp (Y ωG α)) ∂μG)
      rw [abs_sub_comm
        (∫ ωG, Real.log (∑ α : S, w ωW α * Real.exp (Y ωG α)) ∂μG)] at hy_sat
      linarith
    have hsub_eq :
        ((∫ ωG,
            Pz.eval (∑ α : S, w ωW α * (2 * Real.cosh (satL L (Z ωG α) + h))) ∂μG) -
          (∫ ωG, Py.eval (∑ α : S, w ωW α * Real.exp (satL L (Y ωG α))) ∂μG)) -
        ((∫ ωG, Real.log (∑ α : S, w ωW α * (2 * Real.cosh (Z ωG α + h))) ∂μG) -
          (∫ ωG, Real.log (∑ α : S, w ωW α * Real.exp (Y ωG α)) ∂μG)) =
        ((∫ ωG,
            Pz.eval (∑ α : S, w ωW α * (2 * Real.cosh (satL L (Z ωG α) + h))) ∂μG) -
          (∫ ωG, Real.log (∑ α : S, w ωW α * (2 * Real.cosh (Z ωG α + h))) ∂μG)) -
        ((∫ ωG, Py.eval (∑ α : S, w ωW α * Real.exp (satL L (Y ωG α))) ∂μG) -
          (∫ ωG, Real.log (∑ α : S, w ωW α * Real.exp (Y ωG α)) ∂μG)) := by ring
    rw [hsub_eq]
    exact (abs_sub _ _).trans (by linarith)
  rw [hpoly_eq, hrhs_eq, ← integral_sub hpoly_int hcav_int]
  calc |∫ ωW, (polyFn ωW - cavFn ωW) ∂μW|
      ≤ ∫ ωW, |polyFn ωW - cavFn ωW| ∂μW := by
        simpa only [Real.norm_eq_abs] using
          norm_integral_le_integral_norm (fun ωW ↦ polyFn ωW - cavFn ωW)
    _ ≤ ∫ _ωW, (εz + εy + 4 * Real.exp (|h| - L / 2 + 9 / 8 * β ^ 2) +
          8 * Real.exp (-L / 2 + 9 / 2 * (β ^ 2 / 2))) ∂μW :=
        integral_mono (hpoly_int.sub hcav_int).abs (integrable_const _) hpt
    _ = εz + εy + 4 * Real.exp (|h| - L / 2 + 9 / 8 * β ^ 2) +
          8 * Real.exp (-L / 2 + 9 / 2 * (β ^ 2 / 2)) := by simp [Measure.real_def]

end RuellePolyEval

end ProbabilityTheory
