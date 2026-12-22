module

public import PaperLib.Probability.CentralLimitTheorem.JointCumulant
public import PaperLib.Probability.Moments.CarlemanWeakConvergence

import PaperLib.Probability.CentralLimitTheorem.BerryEsseen.MethodOfMoments
import PaperLib.Probability.Moments.MultivariateCumulant.Basic
import PaperLib.Probability.Moments.MultivariateCumulant.Gaussian
import Mathlib.Analysis.Complex.CauchyIntegral
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Factorial Cumulant Bounds, Marcinkiewicz's Theorem, and Eventual-Cumulant Gaussian Limits

Moment growth and Carleman moment determinacy under factorial-exponential cumulant bounds,
Marcinkiewicz's 1939 cumulant vanishing theorem, Soshnikov's eventual-cumulant central limit
theorem, and Rademacher and Gaussian-plus-Rademacher sharpness and non-vacuity witnesses.

## Main declarations

* `diagCumulant_eq_iteratedDeriv_cgf_zero`, `abs_moment_le_of_diagCumulant_factorial_mul_pow`,
  `existsUnique_probabilityMeasure_of_tendsto_diagCumulant_factorial_mul_pow`.
* `diagCumulant_eq_zero_of_eventually_eq_zero`,
  `eq_gaussianReal_of_diagCumulant_eventually_eq_zero`,
  `tendsto_probabilityMeasure_gaussianReal_of_eventually_cumulants`,
  `tendstoInDistribution_gaussianReal_of_eventually_cumulants`.

## Formalization Notes

None.

## References

* Gabriel Mastrilli, *Asymptotic fluctuations of smooth linear statistics of independently
  perturbed lattices*, arXiv:2503.02627 (2025) (source licensed under CC BY 4.0).
-/

public section
open Finset Filter MeasureTheory ProbabilityTheory PaperLib.ProbabilityTheory Real
open scoped ENNReal NNReal Topology

namespace ProbabilityTheory

/-! ### 1. Partition Recursion, Homogeneity, and Factorial-Exponential Cumulant Determinacy -/

private lemma finpartition_heq_parts {α : Type*} [DecidableEq α] {S T : Finset α}
    {P : Finpartition S} {Q : Finpartition T} (hST : S = T) (hp : P.parts = Q.parts) : HEq P Q := by
  subst hST; exact heq_of_eq (Finpartition.ext hp)

private def finpartitionAnchorEquiv {α : Type*} [DecidableEq α] {S : Finset α} {a : α}
    (ha : a ∈ S) :
    Finpartition S ≃ (K : (S.erase a).powerset) × Finpartition (S.erase a \ K.val) where
  toFun P :=
    ⟨⟨(P.part a).erase a, mem_powerset.mpr (erase_subset_erase a (P.le (P.part_mem.mpr ha)))⟩,
    P.ofSubset (erase_subset (P.part a) P.parts) (by
      ext x; simp only [Finset.mem_sup, id_eq, mem_erase, Finset.mem_sdiff]
      exact ⟨fun ⟨I, ⟨hIA, hIP⟩, hxI⟩ ↦ ⟨⟨fun h ↦ hIA (P.eq_of_mem_parts hIP (P.part_mem.mpr ha)
          (h ▸ hxI) (P.mem_part_self.mpr ha)), P.le hIP hxI⟩,
          fun ⟨_, hxA⟩ ↦ hIA (P.eq_of_mem_parts hIP (P.part_mem.mpr ha) hxI hxA)⟩,
        fun ⟨⟨hxa, hxS⟩, hxnot⟩ ↦ ⟨P.part x, ⟨fun h ↦ hxnot ⟨hxa, h ▸ P.mem_part_self.mpr hxS⟩,
          P.part_mem.mpr hxS⟩, P.mem_part_self.mpr hxS⟩⟩)⟩
  invFun x := x.2.extend (insert_nonempty a x.1.val).ne_empty
    (Finset.disjoint_left.mpr fun _ hz hzi ↦ (mem_insert.mp hzi).elim
      (mem_erase.mp (Finset.mem_sdiff.mp hz).1).1 (Finset.mem_sdiff.mp hz).2)
    (by ext z; simp only [mem_union, Finset.mem_sdiff, mem_erase, mem_insert]
        exact ⟨fun h ↦ h.elim (·.1.2) (·.elim (· ▸ ha) fun hzK ↦
            (mem_erase.mp (mem_powerset.mp x.1.property hzK)).2),
          fun hzS ↦ by by_cases hza : z = a <;> by_cases hzK : z ∈ x.1.val <;> tauto⟩)
  left_inv P := by
    ext I; simp [insert_erase (P.mem_part_self.mpr ha), insert_erase (P.part_mem.mpr ha)]
  right_inv x := by
    set P : Finpartition S := x.2.extend (insert_nonempty a x.1.val).ne_empty _ _
    have haK : a ∉ x.1.val := fun h ↦ (mem_erase.mp (mem_powerset.mp x.1.property h)).1 rfl
    have hPa := P.eq_of_mem_parts (P.part_mem.mpr ha) (mem_insert_self _ _)
      (P.mem_part_self.mpr ha) (mem_insert_self a x.1.val)
    have hK : (P.part a).erase a = x.1.val := by rw [hPa, erase_insert haK]
    have hnot : insert a x.1.val ∉ x.2.parts := fun h ↦
      (mem_erase.mp (Finset.mem_sdiff.mp (x.2.le h (mem_insert_self a x.1.val))).1).1 rfl
    exact Sigma.ext (Subtype.ext hK) (finpartition_heq_parts
      (by change S.erase a \ (P.part a).erase a = S.erase a \ x.1.val; rw [hK])
      (by change P.parts.erase (P.part a) = x.2.parts; rw [hPa]; exact erase_insert hnot))

private lemma sum_finpartition_prod_empty {α : Type*} [DecidableEq α] (g : ℕ → ℝ) :
    (∑ P : Finpartition (∅ : Finset α), ∏ I ∈ P.parts, g I.card) = 1 := by
  rw [show (univ : Finset (Finpartition (∅ : Finset α))) = {Finpartition.empty _} by
    ext P; simp [Finpartition.ext_iff, Finpartition.parts_eq_empty_iff.mpr rfl]]; simp

private lemma sum_finpartition_prod_anchor {α : Type*} [DecidableEq α] (g : ℕ → ℝ) {S : Finset α}
    {a : α} (ha : a ∈ S) :
    (∑ P : Finpartition S, ∏ I ∈ P.parts, g I.card) = ∑ K ∈ (S.erase a).powerset,
      g (K.card + 1) * ∑ Q : Finpartition (S.erase a \ K), ∏ I ∈ Q.parts, g I.card := by
  rw [← Equiv.sum_comp (finpartitionAnchorEquiv ha).symm, Fintype.sum_sigma,
    ← sum_coe_sort (S.erase a).powerset]; refine sum_congr rfl fun K _ ↦ ?_
  have haK : a ∉ K.val := fun h ↦ (mem_erase.mp (mem_powerset.mp K.property h)).1 rfl
  rw [mul_sum]; refine sum_congr rfl fun Q _ ↦ ?_
  have hnot : insert a K.val ∉ Q.parts := fun h ↦
    (mem_erase.mp (Finset.mem_sdiff.mp (Q.le h (mem_insert_self a K.val))).1).1 rfl
  change ∏ I ∈ insert (insert a K.val) Q.parts, g I.card = _
  rw [prod_insert hnot, card_insert_of_notMem haK]

private lemma sum_powerset_card {α : Type*} (T : Finset α) (n : ℕ) (hT : T.card = n)
    (f : ℕ → ℝ) : ∑ K ∈ T.powerset, f K.card = ∑ k ∈ range (n + 1), (n.choose k : ℝ) * f k := by
  classical
  rw [← sum_fiberwise_of_maps_to (g := card) (t := range (n + 1)) fun K hK ↦
    mem_range.mpr (by have := card_le_card (mem_powerset.mp hK); omega)]
  refine sum_congr rfl fun k _ ↦ ?_; rw [← powersetCard_eq_filter,
    sum_congr rfl fun K hK ↦ by rw [(mem_powersetCard.mp hK).2], sum_const, nsmul_eq_mul,
    card_powersetCard, hT]

private lemma integral_pow_succ_eq_sum_diagCumulant_aux {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] (X : Ω → ℝ) (n : ℕ) : ∫ ω, X ω ^ (n + 1) ∂μ =
      ∑ k ∈ range (n + 1),
        (n.choose k : ℝ) * (∫ ω, X ω ^ (n - k) ∂μ) * diagCumulant (k + 1) X μ := by
  let S : Finset (Fin (n + 1)) := univ; set T := S.erase 0; have hT : T.card = n := by simp [T, S]
  rw [integral_pow_eq_sum_finpartition_diagCumulant (by omega : 1 ≤ n + 1) X μ,
    sum_finpartition_prod_anchor (fun j ↦ diagCumulant j X μ) (mem_univ (0 : Fin (n + 1)))]
  have hsub (K : Finset (Fin (n + 1))) (hK : K ∈ T.powerset) :
      (∑ Q : Finpartition (T \ K), ∏ I ∈ Q.parts, diagCumulant I.card X μ) =
        ∫ ω, X ω ^ (n - K.card) ∂μ := by
    have hc : (T \ K).card = n - K.card := by
      rw [card_sdiff, inter_eq_left.mpr (mem_powerset.mp hK), hT]
    rcases (T \ K).eq_empty_or_nonempty with hemp | hne
    · rw [hemp, sum_finpartition_prod_empty (fun j ↦ diagCumulant j X μ), ← hc, hemp]; simp
    · have hm := eq_sum_finpartition_prod_setCumulant hne (jointMomentSetFun (fun _ ↦ X) μ)
      rw [jointMomentSetFun_def] at hm; simp only [prod_const, hc] at hm; rw [hm]
      exact sum_congr rfl fun Q _ ↦ prod_congr rfl fun I _ ↦
        (jointCumulant_const_eq_diagCumulant I X μ).symm.trans (jointCumulant_def _ _ _)
  rw [sum_congr rfl fun K hK ↦ by rw [hsub K hK],
    sum_powerset_card T n hT (fun k ↦ diagCumulant (k + 1) X μ * ∫ ω, X ω ^ (n - k) ∂μ)]
  exact sum_congr rfl fun _ _ ↦ by ring

private lemma rec_factorial_pow_le {κ m : ℕ → ℝ} {R : ℝ} (hR : 0 ≤ R)
    (hrec : ∀ n, m (n + 1) = ∑ k ∈ range (n + 1), (n.choose k : ℝ) * m (n - k) * κ (k + 1))
    (hm0 : m 0 = 1) (r : ℕ) (hκ : ∀ j, 1 ≤ j → j ≤ r → |κ j| ≤ (j.factorial : ℝ) * R ^ j) :
    |m r| ≤ (r.factorial : ℝ) * (2 * R) ^ r := by
  induction r using Nat.strong_induction_on with | ind r ih =>
  rcases r with _ | n; · simp [hm0]
  rw [hrec n]; have h1 : |∑ k ∈ range (n + 1), (n.choose k : ℝ) * m (n - k) * κ (k + 1)| ≤
      ∑ k ∈ range (n + 1), ((n + 1).factorial : ℝ) * R ^ (n + 1) * (2 : ℝ) ^ (n - k) :=
    (abs_sum_le_sum_abs _ _).trans <| sum_le_sum fun k hk ↦ by
      have hkn : k ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hk)
      rw [abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg (n.choose k))]
      have hmul := mul_le_mul (mul_le_mul_of_nonneg_left
        (ih (n - k) (by omega) fun j hj1 _ ↦ hκ j hj1 (by omega)) (Nat.cast_nonneg (n.choose k)))
        (hκ (k + 1) (by omega) (by omega)) (abs_nonneg _) (by positivity)
      have hnat : (n.choose k : ℝ) * ((n - k).factorial : ℝ) * ((k + 1).factorial : ℝ) ≤
          ((n + 1).factorial : ℝ) := by
        rw [← Nat.cast_mul, ← Nat.cast_mul]; exact_mod_cast (by
          rw [Nat.factorial_succ k, Nat.factorial_succ n,
            show n.choose k * (n - k).factorial * ((k + 1) * k.factorial) =
              (k + 1) * (n.choose k * k.factorial * (n - k).factorial) by ring,
            Nat.choose_mul_factorial_mul_factorial hkn]
          exact Nat.mul_le_mul_right n.factorial (by omega) :
          n.choose k * (n - k).factorial * (k + 1).factorial ≤ (n + 1).factorial)
      refine hmul.trans ?_
      rw [show (n.choose k : ℝ) * (((n - k).factorial : ℝ) * (2 * R) ^ (n - k)) *
            (((k + 1).factorial : ℝ) * R ^ (k + 1)) =
          ((n.choose k : ℝ) * ((n - k).factorial : ℝ) * ((k + 1).factorial : ℝ)) *
            (R ^ ((n - k) + (k + 1)) * (2 : ℝ) ^ (n - k)) by rw [mul_pow, pow_add]; ring,
        show n - k + (k + 1) = n + 1 by omega]
      exact (mul_le_mul_of_nonneg_right hnat (by positivity)).trans_eq (by ring)
  have href := sum_range_reflect (fun j : ℕ ↦ (2 : ℝ) ^ j) (n + 1)
  simp only [Nat.add_sub_cancel] at href
  rw [← mul_sum, href, geom_sum_eq (by norm_num : (2 : ℝ) ≠ 1),
    show (2 : ℝ) - 1 = 1 by norm_num, div_one] at h1
  rw [mul_pow, mul_comm ((2 : ℝ) ^ (n + 1)), ← mul_assoc]
  exact h1.trans (mul_le_mul_of_nonneg_left (sub_le_self _ zero_le_one) (by positivity))

/-- Scalar-multiplication form of `PaperLib.ProbabilityTheory.diagCumulant_const_mul`. -/
theorem diagCumulant_smul {Ω : Type*} [MeasurableSpace Ω] (r : ℕ) (c : ℝ) (f : Ω → ℝ)
    (μ : Measure Ω) : diagCumulant r (c • f) μ = c ^ r * diagCumulant r f μ := by
  exact diagCumulant_const_mul μ c f r

/-- **Identification of combinatorial diagonal cumulants with derivatives of `cgf` at `0`**. -/
theorem diagCumulant_eq_iteratedDeriv_cgf_zero {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : Ω → ℝ} (hX : 0 ∈ interior (integrableExpSet X μ)) {r : ℕ}
    (hr : 1 ≤ r) : diagCumulant r X μ = iteratedDeriv r (cgf X μ) 0 := by
  obtain ⟨n, rfl⟩ : ∃ n, r = n + 1 := Nat.exists_eq_succ_of_ne_zero (by omega); clear hr
  induction n using Nat.strong_induction_on with | ind n ih =>
  have hr1 := integral_pow_succ_eq_sum_diagCumulant_aux (μ := μ) X n
  have hd : deriv (mgf X μ) =ᶠ[𝓝 0] fun s ↦ mgf X μ s * deriv (cgf X μ) s := by
    filter_upwards [isOpen_interior.eventually_mem hX] with s hs
    rw [deriv_cgf hs, ← deriv_mgf hs, mul_div_cancel₀ _ (mgf_pos (interior_subset hs)).ne']
  have hmgf (m : ℕ) : iteratedDeriv m (mgf X μ) 0 = ∫ ω, X ω ^ m ∂μ := by
    simpa only [Pi.pow_apply] using iteratedDeriv_mgf_zero hX m
  have hr2 : ∫ ω, X ω ^ (n + 1) ∂μ = ∑ k ∈ range (n + 1),
      (n.choose k : ℝ) * (∫ ω, X ω ^ (n - k) ∂μ) * iteratedDeriv (k + 1) (cgf X μ) 0 := by
    rw [← hmgf (n + 1), iteratedDeriv_succ', hd.iteratedDeriv_eq n,
      iteratedDeriv_fun_mul (analyticAt_mgf hX).contDiffAt (analyticAt_cgf hX).deriv.contDiffAt,
      ← sum_range_reflect]; refine sum_congr rfl fun k hk ↦ ?_
    have hkn : k ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hk)
    rw [show n + 1 - 1 - k = n - k from rfl, Nat.sub_sub_self hkn, Nat.choose_symm hkn,
      hmgf (n - k), ← iteratedDeriv_succ']
  rw [hr2, sum_range_succ, sum_range_succ,
    sum_congr rfl fun k hk ↦ by rw [← ih k (mem_range.mp hk)]] at hr1
  simp only [Nat.choose_self, Nat.cast_one, Nat.sub_self, pow_zero, integral_const, probReal_univ,
    smul_eq_mul, mul_one, one_mul] at hr1; linarith

/-- **Additivity of `diagCumulant` across independent summands**. -/
theorem IndepFun.diagCumulant_add {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X Y : Ω → ℝ} (hindep : X ⟂ᵢ[μ] Y)
    (hX : 0 ∈ interior (integrableExpSet X μ)) (hY : 0 ∈ interior (integrableExpSet Y μ)) {r : ℕ}
    (hr : 1 ≤ r) :
    diagCumulant r (fun ω ↦ X ω + Y ω) μ = diagCumulant r X μ + diagCumulant r Y μ := by
  have hXY : 0 ∈ interior (integrableExpSet (X + Y) μ) := interior_maximal (fun _ ht ↦ by
      rw [Set.mem_inter_iff] at ht
      exact hindep.integrable_exp_mul_add (interior_subset ht.1) (interior_subset ht.2))
    (isOpen_interior.inter isOpen_interior) (Set.mem_inter hX hY)
  have hev : cgf (X + Y) μ =ᶠ[𝓝 0] fun t ↦ cgf X μ t + cgf Y μ t := by
    filter_upwards [isOpen_interior.eventually_mem hX, isOpen_interior.eventually_mem hY]
      with t htX htY using hindep.cgf_add (interior_subset htX) (interior_subset htY)
  change diagCumulant r (X + Y) μ = _
  rw [diagCumulant_eq_iteratedDeriv_cgf_zero hXY hr, diagCumulant_eq_iteratedDeriv_cgf_zero hX hr,
    diagCumulant_eq_iteratedDeriv_cgf_zero hY hr, hev.iteratedDeriv_eq r,
    iteratedDeriv_fun_add (analyticAt_cgf hX).contDiffAt (analyticAt_cgf hY).contDiffAt]

/-- Every diagonal cumulant of order `r ≥ 3` of `gaussianReal m v` vanishes identically. -/
theorem diagCumulant_id_gaussianReal_of_three_le (m : ℝ) (v : ℝ≥0) {r : ℕ} (hr : 3 ≤ r) :
    diagCumulant r id (gaussianReal m v) = 0 := by
  have hcgf : cgf id (gaussianReal m v) = fun t ↦ m * t + ((v : ℝ) / 2) * t ^ 2 := by
    ext t; rw [cgf_gaussianReal HasLaw.id t]; ring
  rw [diagCumulant_eq_iteratedDeriv_cgf_zero (by simp) (by omega), hcgf,
    iteratedDeriv_fun_add (by fun_prop) (by fun_prop), iteratedDeriv_const_mul_field,
    iteratedDeriv_const_mul_field, iteratedDeriv_fun_id_zero, iteratedDeriv_fun_pow_zero]
  simp [show r ≠ 1 by omega, show r ≠ 2 by omega]

private lemma diagCumulant_two_id_gaussianReal (m : ℝ) (v : ℝ≥0) :
    diagCumulant 2 id (gaussianReal m v) = (v : ℝ) := by
  have hv := variance_eq_sub (memLp_id_gaussianReal' (μ := m) (v := v) 2 ENNReal.ofNat_ne_top)
  rw [variance_id_gaussianReal] at hv; rw [diagCumulant_two]
  simp only [id_eq, Pi.pow_apply, integral_id_gaussianReal] at hv ⊢; linarith

/-- **Factorial-exponential cumulant bound implies factorial-exponential moment bound**. -/
theorem abs_moment_le_of_diagCumulant_factorial_mul_pow {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X : Ω → ℝ} (r : ℕ) {R : ℝ} (hR : 0 ≤ R)
    (hcum : ∀ j, 1 ≤ j → j ≤ r → |diagCumulant j X μ| ≤ (j.factorial : ℝ) * R ^ j) :
    |∫ ω, X ω ^ r ∂μ| ≤ (r.factorial : ℝ) * (2 * R) ^ r ∧
      |∫ ω, X ω ^ r ∂μ| ≤ (2 * R * (r : ℝ)) ^ r := by
  have h1 := rec_factorial_pow_le (m := fun k ↦ ∫ ω, X ω ^ k ∂μ) hR
    (integral_pow_succ_eq_sum_diagCumulant_aux (μ := μ) X) (by simp) r hcum
  exact ⟨h1, h1.trans ((mul_le_mul_of_nonneg_right
    (by exact_mod_cast Nat.factorial_le_pow r : (r.factorial : ℝ) ≤ (r : ℝ) ^ r)
    (pow_nonneg (mul_nonneg zero_le_two hR) r)).trans_eq (by rw [← mul_pow]; ring))⟩

private lemma absorb_const_factorial_mul_pow {C q : ℝ} (hC : 0 ≤ C) (hq : 0 < q) {m : ℕ}
    (hm : 1 ≤ m) :
    C * (m.factorial : ℝ) * q ^ m ≤ (m.factorial : ℝ) * ((C + 1) * q) ^ m := by
  have hCm : C ≤ (C + 1) ^ m :=
    (by linarith : C ≤ C + 1).trans (le_self_pow₀ (by linarith [hC] : 1 ≤ C + 1) (by omega))
  simpa [mul_pow, mul_assoc, mul_left_comm, mul_comm] using mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hCm (Nat.cast_nonneg m.factorial)) (pow_nonneg hq.le m)

/-- **Carleman series divergence from factorial-exponential cumulant bounds**. -/
theorem satisfiesCarlemanSeries_of_diagCumulant_factorial_mul_pow {μ : Measure ℝ}
    [IsProbabilityMeasure μ] {C q : ℝ} (hC : 0 ≤ C) (hq : 0 < q)
    (hcum : ∀ m ≥ 1, |diagCumulant m id μ| ≤ C * (m.factorial : ℝ) * q ^ m) :
    SatisfiesCarlemanSeries (fun n : ℕ ↦ sqrt (∫ x : ℝ, x ^ (2 * n) ∂μ)) := by
  let R := (C + 1) * q
  have hR : 0 < R := mul_pos (by linarith [hC]) hq
  refine satisfiesCarlemanSeries_of_le_two_mul_pow (m := fun k ↦ ∫ x : ℝ, x ^ k ∂μ) (A := 2 * R)
    (by positivity) fun n _ ↦
      ⟨integral_nonneg fun x ↦ by rw [pow_mul]; exact pow_nonneg (sq_nonneg x) n, ?_⟩
  have hb := (abs_moment_le_of_diagCumulant_factorial_mul_pow (X := fun x : ℝ ↦ x) (μ := μ)
    (2 * n) hR.le fun j hj1 _ ↦
      (hcum j hj1).trans (absorb_const_factorial_mul_pow hC hq hj1)).2
  exact (le_abs_self _).trans (by simpa [mul_assoc] using hb)

/-- **Moment determinacy from factorial-exponential cumulant bounds**. -/
theorem isMomentDeterminate_of_diagCumulant_factorial_mul_pow {μ : ProbabilityMeasure ℝ} {C q : ℝ}
    (hC : 0 ≤ C) (hq : 0 < q) (hint : ∀ k : ℕ, Integrable (fun x : ℝ ↦ x ^ k) (μ : Measure ℝ))
    (hcum : ∀ m ≥ 1, |diagCumulant m id (μ : Measure ℝ)| ≤ C * (m.factorial : ℝ) * q ^ m) :
    IsMomentDeterminate μ := by
  exact isMomentDeterminate_of_carleman hint
    (satisfiesCarlemanSeries_of_diagCumulant_factorial_mul_pow hC hq hcum)

/-- **Weak convergence and unique limit measure under convergent factorial-bounded cumulants**. -/
theorem existsUnique_probabilityMeasure_of_tendsto_diagCumulant_factorial_mul_pow {ι : Type*}
    {l : Filter ι} [l.IsCountablyGenerated] [NeBot l] {μs : ι → ProbabilityMeasure ℝ} {κ : ℕ → ℝ}
    {C q : ℝ} (hC : 0 ≤ C) (hq : 0 < q)
    (hint : ∀ k : ℕ, ∀ᶠ i in l, Integrable (fun x : ℝ ↦ x ^ k) (μs i : Measure ℝ))
    (htend : ∀ m ≥ 1, Tendsto (fun i ↦ diagCumulant m id (μs i : Measure ℝ)) l (𝓝 (κ m)))
    (hbound : ∀ m ≥ 1, |κ m| ≤ C * (m.factorial : ℝ) * q ^ m) :
    ∃! μ : ProbabilityMeasure ℝ, IsMomentDeterminate μ ∧
      (∀ m ≥ 1, diagCumulant m id (μ : Measure ℝ) = κ m) ∧ Tendsto μs l (𝓝 μ) := by
  let mom : ℕ → ℝ := fun r ↦ if r = 0 then 1
    else ∑ P : Finpartition (univ : Finset (Fin r)), ∏ I ∈ P.parts, κ I.card
  have hmt (r : ℕ) : Tendsto (fun i ↦ ∫ x : ℝ, x ^ r ∂↑(μs i)) l (𝓝 (mom r)) := by
    rcases eq_or_ne r 0 with rfl | hr; · simp [mom]
    simp only [mom, hr, ↓reduceIte]; simp_rw [show ∀ i : ι, ∫ x : ℝ, x ^ r ∂↑(μs i) =
        ∑ P : Finpartition (univ : Finset (Fin r)), ∏ I ∈ P.parts, diagCumulant I.card id ↑(μs i)
      from fun i ↦ integral_pow_eq_sum_finpartition_diagCumulant (Nat.one_le_iff_ne_zero.mpr hr)
        (fun x : ℝ ↦ x) ↑(μs i)]
    exact tendsto_finsetSum univ fun P _ ↦ tendsto_finsetProd P.parts fun I hI ↦
      htend I.card (one_le_card.mpr (P.nonempty_of_mem_parts hI))
  have hhk : IsHankelPosSemidef mom := fun N c ↦ by
    refine ge_of_tendsto (tendsto_finsetSum _ fun j _ ↦ tendsto_finsetSum _ fun k _ ↦
        ((hmt ((j : ℕ) + (k : ℕ))).mul_const (c j)).mul_const (c k))
      (((eventually_all_finite (Set.finite_Iic (2 * N))).mpr fun r _ ↦ hint r).mono fun i hi ↦ ?_)
    have hjk (j k : Fin N) :=
      (hi ((j : ℕ) + (k : ℕ)) (Set.mem_Iic.mpr (by omega))).const_mul (c j * c k)
    refine (integral_nonneg (μ := ↑(μs i)) fun x : ℝ ↦ sq_nonneg (∑ j : Fin N, c j * x ^ (j : ℕ))
      ).trans_eq ?_; rw [show (fun x : ℝ ↦ (∑ j : Fin N, c j * x ^ (j : ℕ)) ^ 2) = fun x ↦
          ∑ j : Fin N, ∑ k : Fin N, (c j * c k) * x ^ ((j : ℕ) + (k : ℕ)) by
        ext x; rw [sq, sum_mul]; exact sum_congr rfl fun j _ ↦ by
          rw [mul_sum]; exact sum_congr rfl fun k _ ↦ by rw [pow_add]; ring,
      integral_finsetSum _ fun j _ ↦ integrable_finsetSum _ fun k _ ↦ hjk j k]
    exact sum_congr rfl fun j _ ↦ (integral_finsetSum _ fun k _ ↦ hjk j k).trans
      (sum_congr rfl fun k _ ↦ by rw [integral_const_mul]; ring)
  let R := (C + 1) * q; have hR : 0 < R := mul_pos (by linarith [hC]) hq
  have hm_rec (n : ℕ) :
      mom (n + 1) = ∑ k ∈ range (n + 1), (n.choose k : ℝ) * mom (n - k) * κ (k + 1) :=
    tendsto_nhds_unique (f := fun i ↦ ∫ x : ℝ, x ^ (n + 1) ∂↑(μs i)) (hmt (n + 1)) <| by
      simp_rw [fun i ↦ integral_pow_succ_eq_sum_diagCumulant_aux (μ := ↑(μs i)) (fun x : ℝ ↦ x) n]
      exact tendsto_finsetSum _ fun k _ ↦
        (((hmt (n - k)).const_mul (n.choose k : ℝ)).mul (htend (k + 1) (by omega)))
  have hcl : SatisfiesCarlemanSeries (fun n : ℕ ↦ sqrt (mom (2 * n))) := by
    refine satisfiesCarlemanSeries_of_le_two_mul_pow (m := mom) (A := 2 * R) (by positivity)
      fun n hn ↦ ⟨ge_of_tendsto (hmt (2 * n)) (Eventually.of_forall fun _ ↦
        integral_nonneg fun x ↦ by rw [pow_mul]; exact pow_nonneg (sq_nonneg x) n), ?_⟩
    refine (le_abs_self _).trans <| (rec_factorial_pow_le hR.le hm_rec (by simp [mom]) (2 * n)
      fun j hj1 _ ↦ (hbound j hj1).trans (absorb_const_factorial_mul_pow hC hq hj1)).trans ?_
    exact (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.factorial_le_pow (2 * n) :
        ((2 * n).factorial : ℝ) ≤ ((2 * n : ℕ) : ℝ) ^ (2 * n))
      (pow_nonneg (mul_nonneg zero_le_two hR.le) (2 * n))).trans_eq
        (by rw [← mul_pow]; push_cast; ring)
  obtain ⟨μ, hm, _⟩ :=
    existsUnique_probabilityMeasure_of_isHankelPosSemidef_carleman (by simp [mom]) hhk hcl
  have hdet := isMomentDeterminate_of_carleman (fun k ↦ (hm k).1)
    (by simpa only [fun n ↦ (hm (2 * n)).2] using hcl)
  have hc (m : ℕ) (hm1 : m ≥ 1) : diagCumulant m id ↑μ = κ m := by
    refine tendsto_nhds_unique (f := fun i ↦ diagCumulant m id ↑(μs i)) ?_ (htend m hm1)
    simp_rw [diagCumulant_def, jointCumulant_eq_sum_finpartition]
    refine tendsto_finsetSum univ fun P _ ↦ (tendsto_finsetProd P.parts fun I _ ↦ ?_).const_mul _
    simp only [id_eq, prod_const]; simpa only [(hm I.card).2] using hmt I.card
  have hw : Tendsto μs l (𝓝 μ) := tendsto_iff_seq_tendsto.mpr fun u hu ↦
    tendsto_of_tendsto_integral_pow_of_isMomentDeterminate hdet (fun k ↦ hu.eventually (hint k))
      fun k ↦ by rw [(hm k).2]; exact (hmt k).comp hu
  exact ⟨μ, ⟨hdet, hc, hw⟩, fun ν ⟨_, _, hν_w⟩ ↦ tendsto_nhds_unique hν_w hw⟩

/-- **`TendstoInDistribution` form of convergent factorial-bounded cumulants**. -/
theorem tendstoInDistribution_of_tendsto_diagCumulant_factorial_mul_pow {ι : Type*}
    {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)] {P : (i : ι) → Measure (Ω i)}
    [∀ i, IsProbabilityMeasure (P i)] {X : (i : ι) → Ω i → ℝ} {l : Filter ι}
    [l.IsCountablyGenerated] [NeBot l] {κ : ℕ → ℝ} {C q : ℝ} (hC : 0 ≤ C) (hq : 0 < q)
    (hX : ∀ i, AEMeasurable (X i) (P i))
    (hint : ∀ k : ℕ, ∀ᶠ i in l, Integrable (fun ω ↦ X i ω ^ k) (P i))
    (htend : ∀ m ≥ 1, Tendsto (fun i ↦ diagCumulant m (X i) (P i)) l (𝓝 (κ m)))
    (hbound : ∀ m ≥ 1, |κ m| ≤ C * (m.factorial : ℝ) * q ^ m) :
    ∃! μ : ProbabilityMeasure ℝ, IsMomentDeterminate μ ∧
      (∀ m ≥ 1, diagCumulant m id (μ : Measure ℝ) = κ m) ∧
      TendstoInDistribution X l (id : ℝ → ℝ) P (μ : Measure ℝ) := by
  let μs : ι → ProbabilityMeasure ℝ := fun i ↦
    ⟨(P i).map (X i), (Measure.isProbabilityMeasure_map_iff (hX i)).mpr inferInstance⟩
  obtain ⟨μ, ⟨hdet, hcum, hweak⟩, huniq⟩ :=
    existsUnique_probabilityMeasure_of_tendsto_diagCumulant_factorial_mul_pow (μs := μs) hC hq
      (fun k ↦ (hint k).mono fun i hi ↦
        (integrable_map_measure (measurable_id.pow_const k).aestronglyMeasurable (hX i)).mpr hi)
      (fun m hm ↦ (htend m hm).congr fun i ↦ (diagCumulant_id_map (hX i) m).symm) hbound
  have htid (ν : ProbabilityMeasure ℝ) :
      TendstoInDistribution X l (id : ℝ → ℝ) P ↑ν ↔ Tendsto μs l (𝓝 ν) := by
    have hid : ((ν : Measure ℝ).map id).toProbabilityMeasure = ν :=
      ProbabilityMeasure.toMeasure_injective (by simp)
    exact ⟨fun h ↦ hid ▸ h.tendsto, fun h ↦ ⟨hX, measurable_id.aemeasurable, by rwa [hid]⟩⟩
  exact ⟨μ, ⟨hdet, hcum, (htid μ).mpr hweak⟩, fun ν ⟨h1, h2, h3⟩ ↦ huniq ν ⟨h1, h2, (htid ν).mp h3⟩⟩

/-! ### 2. Marcinkiewicz's Polynomial Cumulant Vanishing Theorem -/

private lemma entire_hasSum_taylor {F : ℂ → ℂ} (hF : Differentiable ℂ F) (z : ℂ) :
    HasSum (fun m : ℕ ↦ (iteratedDeriv m F 0 / (m.factorial : ℂ)) * z ^ m) (F z) := by
  have hsum := (hF.hasFPowerSeriesOnBall 0 one_pos).hasSum_iteratedFDeriv (y := z) (by simp)
  rw [zero_add] at hsum; refine hsum.congr_fun fun m ↦ ?_
  rw [iteratedFDeriv_apply_eq_iteratedDeriv_mul_prod]
  simp only [prod_const, card_univ, Fintype.card_fin, smul_eq_mul]; ring

private lemma iteratedDeriv_marcinkiewiczPoly_zero (c : ℕ → ℝ) (d m : ℕ) (hm : 1 ≤ m) :
    iteratedDeriv m (fun z : ℂ ↦ ∑ j ∈ Icc 1 d, ((c j : ℂ) / (j.factorial : ℂ)) * z ^ j) 0 =
      if m ≤ d then (c m : ℂ) else 0 := by
  rw [iteratedDeriv_fun_sum fun _ _ ↦ by fun_prop]
  have ht (j : ℕ) : iteratedDeriv m (fun z : ℂ ↦ ((c j : ℂ) / (j.factorial : ℂ)) * z ^ j) 0 =
      if m = j then (c j : ℂ) else 0 := by
    rw [iteratedDeriv_const_mul_field, iteratedDeriv_fun_pow_zero]; split_ifs with hmj
    · subst hmj; exact div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m))
    · simp
  simp_rw [ht]; split_ifs with hmd
  · rw [sum_eq_single m]; · simp
    · intro j _ hjm; exact ite_eq_right (Ne.symm hjm)
    · intro hmem; exact False.elim (hmem (mem_Icc.mpr ⟨hm, hmd⟩))
  · exact sum_eq_zero fun j hj ↦ ite_eq_right (by have := (mem_Icc.mp hj).2; omega)

/-- **Marcinkiewicz's Cumulant Vanishing Theorem (1939)** for probability measures on `ℝ`. -/
theorem diagCumulant_eq_zero_of_eventually_eq_zero {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hint : ∀ k : ℕ, Integrable (fun x : ℝ ↦ x ^ k) μ)
    (hcum : ∃ m₀ : ℕ, ∀ m ≥ m₀, diagCumulant m id μ = 0) :
    ∀ m ≥ 3, diagCumulant m id μ = 0 := by
  by_contra hnot; push Not at hnot; obtain ⟨m₀, hm₀⟩ := hcum; obtain ⟨mb, hmb3, hmb⟩ := hnot
  let c (j : ℕ) : ℝ := diagCumulant j id μ; let S := (Icc 3 (max m₀ mb)).filter (fun m ↦ c m ≠ 0)
  have hS : S.Nonempty := ⟨mb, mem_filter.mpr ⟨mem_Icc.mpr ⟨hmb3, le_max_right _ _⟩, hmb⟩⟩
  let d := S.max' hS; have hd3 := (mem_Icc.mp (mem_filter.mp (max'_mem S hS)).1).1
  have hcd_ne := (mem_filter.mp (max'_mem S hS)).2
  have hvan (m : ℕ) (hm : m > d) : c m = 0 := by
    by_contra hne; rcases le_or_gt m (max m₀ mb) with hle | hgt
    · exact hm.not_ge (le_max' S m (mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega, hle⟩, hne⟩))
    · exact hne (hm₀ m ((le_max_left m₀ mb).trans hgt.le))
  let P : ℂ → ℂ := fun z ↦ ∑ j ∈ Icc 1 d, ((c j : ℂ) / (j.factorial : ℂ)) * z ^ j
  let Pd : ℂ → ℂ := fun z ↦ ∑ j ∈ Icc 1 d, ((c j : ℂ) / (j.factorial : ℂ)) * ((j : ℂ) * z ^ (j - 1))
  let F : ℂ → ℂ := fun z ↦ Complex.exp (P z)
  have hP_sm : ContDiff ℂ ⊤ P := by dsimp only [P]; fun_prop
  have hPd_sm : ContDiff ℂ ⊤ Pd := by dsimp only [Pd]; fun_prop
  have hF_sm : ContDiff ℂ ⊤ F := Complex.contDiff_exp.comp hP_sm
  have hP_hd (z : ℂ) : HasDerivAt P (Pd z) z :=
    HasDerivAt.fun_sum fun j _ ↦ (hasDerivAt_pow j z).const_mul _
  have hPd_eq : deriv P = Pd := funext fun z ↦ (hP_hd z).deriv
  have hF_d : deriv F = fun z ↦ F z * deriv P z := by
    ext z; rw [(hP_hd z).deriv]; exact (hP_hd z).cexp.deriv
  have hF_it (m : ℕ) : iteratedDeriv m F 0 = ((∫ x : ℝ, x ^ m ∂μ : ℝ) : ℂ) := by
    induction m using Nat.strong_induction_on with | ind m ih =>
    rcases m with _ | n
    · simp [F, show P 0 = 0 from sum_eq_zero fun j hj ↦ by
        simp [zero_pow (show j ≠ 0 by have := (mem_Icc.mp hj).1; omega)]]
    · have hleib : iteratedDeriv (n + 1) F 0 = ∑ k ∈ range (n + 1),
          (n.choose k : ℂ) * iteratedDeriv (n - k) F 0 * iteratedDeriv (k + 1) P 0 := by
        rw [iteratedDeriv_succ', hF_d,
          iteratedDeriv_fun_mul (hF_sm.contDiffAt.of_le (by exact_mod_cast le_top))
            (hPd_eq ▸ hPd_sm.contDiffAt.of_le (by exact_mod_cast le_top)),
          ← sum_range_reflect]; refine sum_congr rfl fun k hk ↦ ?_
        have hkn : k ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hk)
        rw [show n + 1 - 1 - k = n - k from rfl, Nat.sub_sub_self hkn, Nat.choose_symm hkn,
          ← iteratedDeriv_succ']
      rw [hleib, integral_pow_succ_eq_sum_diagCumulant_aux (fun x : ℝ ↦ x) n (μ := μ),
        Complex.ofReal_sum]; refine sum_congr rfl fun k hk ↦ ?_
      have hkn : k ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hk)
      rw [ih (n - k) (by omega), iteratedDeriv_marcinkiewiczPoly_zero c d (k + 1) (by omega)]
      change _ = (((n.choose k : ℝ) * (∫ x : ℝ, x ^ (n - k) ∂μ) * c (k + 1) : ℝ) : ℂ)
      split_ifs with hle; · push_cast; rfl
      · rw [hvan (k + 1) (by omega)]; simp
  have hF_s (z : ℂ) := (entire_hasSum_taylor (hF_sm.differentiable (by decide)) z).congr_fun
    fun m ↦ by rw [hF_it m]
  have he (a : ℝ) (ha : 0 < a) : Integrable (fun x : ℝ ↦ exp (a * |x|)) μ := by
    let b : ℝ := 2 * a; have hb : 0 < b := by positivity
    have heven : Summable (fun k : ℕ ↦
        (b ^ (2 * k) / ((2 * k).factorial : ℝ)) * ∫ x : ℝ, x ^ (2 * k) ∂μ) :=
      (((Complex.hasSum_re (hF_s ↑b)).summable.congr fun m ↦ by
          rw [show (((∫ x : ℝ, x ^ m ∂μ : ℝ) : ℂ) / (m.factorial : ℂ)) * (b : ℂ) ^ m =
            ((((∫ x : ℝ, x ^ m ∂μ) / (m.factorial : ℝ)) * b ^ m : ℝ) : ℂ) by push_cast; rfl,
            Complex.ofReal_re]).comp_injective
        (mul_right_injective₀ (by decide : (2 : ℕ) ≠ 0))).congr fun k ↦ by
        dsimp only [Function.comp_def]; ring
    have hnn (k : ℕ) : 0 ≤ (b ^ (2 * k) / ((2 * k).factorial : ℝ)) * ∫ x : ℝ, x ^ (2 * k) ∂μ :=
      mul_nonneg (div_nonneg (pow_nonneg hb.le _) (Nat.cast_nonneg _))
        (integral_nonneg fun x ↦ by rw [pow_mul]; exact pow_nonneg (sq_nonneg x) k)
    let Cb : ℝ := ∑' k : ℕ, (b ^ (2 * k) / ((2 * k).factorial : ℝ)) * ∫ x : ℝ, x ^ (2 * k) ∂μ
    have hCb_nn : 0 ≤ Cb := tsum_nonneg hnn
    refine integrable_exp_mul_abs_of_even_moment_le (C := Cb)
      ⟨inferInstance, fun k ↦ ⟨hint k, rfl⟩⟩ hCb_nn (inv_pos.mpr hb) (fun k ↦ ?_) ha
      (by rw [inv_inv]; linarith)
    have hle := heven.le_tsum k fun j _ ↦ hnn j
    have hfac : (0 : ℝ) < ((2 * k).factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
    have hbp : 0 < b ^ (2 * k) := pow_pos hb (2 * k)
    rw [inv_pow, show ∫ x : ℝ, x ^ (2 * k) ∂μ = ((b ^ (2 * k) / ((2 * k).factorial : ℝ)) *
      ∫ x : ℝ, x ^ (2 * k) ∂μ) * ((b ^ (2 * k))⁻¹ * ((2 * k).factorial : ℝ)) by
        field_simp [hfac.ne', hbp.ne']]
    exact (mul_le_mul_of_nonneg_right hle (mul_nonneg (inv_nonneg.mpr hbp.le) hfac.le)).trans_eq
      (by ring)
  have hu : interior (integrableExpSet id μ) = Set.univ := by
    suffices integrableExpSet id μ = Set.univ by rw [this, interior_univ]
    ext t; simp only [integrableExpSet, Set.mem_ofPred_eq, Set.mem_univ, iff_true, id_eq]
    refine (he (|t| + 1) (by positivity)).mono'
      (continuous_exp.comp (continuous_const.mul continuous_id)).aestronglyMeasurable
      (ae_of_all _ fun x ↦ ?_); rw [norm_of_nonneg (exp_pos _).le]
    exact exp_le_exp.mpr <| (le_abs_self _).trans <| (abs_mul t x).trans_le
      (mul_le_mul_of_nonneg_right (by linarith [abs_nonneg t]) (abs_nonneg x))
  have hcm (z : ℂ) : complexMGF id μ z = F z := (entire_hasSum_taylor (differentiableOn_univ.mp
    (differentiableOn_complexMGF.mono fun _ _ ↦ by simp [hu])) z).unique
    ((hF_s z).congr_fun fun m ↦ by
      rw [iteratedDeriv_complexMGF (by simp [hu] : (0 : ℂ).re ∈ _) m]
      simp only [id_eq, show (fun x : ℝ ↦ (x : ℂ) ^ m * Complex.exp (0 * (x : ℂ))) =
        fun x : ℝ ↦ ((x ^ m : ℝ) : ℂ) by ext x; simp [Complex.ofReal_pow]]
      rw [integral_complex_ofReal])
  have hrg (u v : ℝ) : (P ((u : ℂ) + (v : ℂ) * Complex.I)).re ≤ (P (u : ℂ)).re := by
    let z : ℂ := (u : ℂ) + (v : ℂ) * Complex.I
    have h1 : ‖F z‖ ≤ mgf id μ u := by
      rw [← hcm z]; simpa [z] using norm_complexMGF_le_mgf (X := id) (μ := μ) (z := z)
    have h2 : mgf id μ u ≤ ‖F (u : ℂ)‖ := by
      rw [← re_complexMGF_ofReal u, hcm (u : ℂ)]; exact Complex.re_le_norm _
    have h3 : exp (P z).re ≤ exp (P (u : ℂ)).re := by
      simpa only [F, Complex.norm_exp] using h1.trans h2
    exact exp_le_exp.mp h3
  have htop (θ : ℝ) : (c d / (d.factorial : ℝ)) * (cos ((d : ℝ) * θ) - cos θ ^ d) ≤ 0 := by
    let L := (c d / (d.factorial : ℝ)) * (cos ((d : ℝ) * θ) - cos θ ^ d)
    let term (j : ℕ) (r : ℝ) :=
      (c j / (j.factorial : ℝ)) * (cos ((j : ℝ) * θ) - cos θ ^ j) * r⁻¹ ^ (d - j)
    have htend : Tendsto (fun r : ℝ ↦ ∑ j ∈ Icc 1 d, term j r) atTop (𝓝 L) := by
      rw [show L = ∑ j ∈ Icc 1 d, if j = d then L else 0 by simp [show 1 ≤ d by omega]]
      refine tendsto_finsetSum _ fun j hj ↦ ?_; split_ifs with hjd; · subst hjd; simp [term, L]
      · have hdj : d - j ≠ 0 := by have := (mem_Icc.mp hj).2; omega
        simpa [term, zero_pow hdj] using
          ((tendsto_inv_atTop_zero : Tendsto (fun r : ℝ ↦ r⁻¹) _ _).pow (d - j)).const_mul _
    refine le_of_tendsto htend ((eventually_gt_atTop (0 : ℝ)).mono fun r hr0 ↦ ?_)
    let u : ℝ := r * cos θ; let v : ℝ := r * sin θ
    have hz_p : (u : ℂ) + (v : ℂ) * Complex.I = (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) := by
      rw [Complex.exp_mul_I]; push_cast [u, v]; ring
    have hre_z (j : ℕ) :
        (((c j : ℂ) / (j.factorial : ℂ)) * ((u : ℂ) + (v : ℂ) * Complex.I) ^ j).re =
          (c j / (j.factorial : ℝ)) * r ^ j * cos ((j : ℝ) * θ) := by
      rw [hz_p, mul_pow, ← Complex.exp_natCast_mul, show (j : ℂ) * ((θ : ℂ) * Complex.I) =
          (((j : ℝ) * θ : ℝ) : ℂ) * Complex.I by push_cast; ring, ← mul_assoc,
        show ((c j : ℂ) / (j.factorial : ℂ)) * (r : ℂ) ^ j =
          (((c j / (j.factorial : ℝ)) * r ^ j : ℝ) : ℂ) by push_cast; rfl,
        Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]
    have hre_u (j : ℕ) : (((c j : ℂ) / (j.factorial : ℂ)) * (u : ℂ) ^ j).re =
        (c j / (j.factorial : ℝ)) * r ^ j * cos θ ^ j := by
      rw [show ((c j : ℂ) / (j.factorial : ℂ)) * (u : ℂ) ^ j =
        (((c j / (j.factorial : ℝ)) * r ^ j * cos θ ^ j : ℝ) : ℂ) by push_cast [u]; ring,
        Complex.ofReal_re]
    have hrd := mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (hrg u v))
      (inv_nonneg.mpr (pow_nonneg hr0.le d))
    simp only [P, Complex.re_sum] at hrd; simp_rw [hre_z, hre_u, ← sum_sub_distrib, sum_mul] at hrd
    refine (sum_congr rfl fun j hj ↦ ?_).symm.trans_le hrd
    have hpow : r ^ j * (r ^ d)⁻¹ = r⁻¹ ^ (d - j) := by
      rw [← Nat.sub_add_cancel (mem_Icc.mp hj).2, pow_add, mul_inv, mul_comm (r ^ (d - j))⁻¹,
        ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero j hr0.ne'), one_mul, inv_pow, Nat.add_sub_cancel]
    dsimp only [term]; rw [← hpow]; ring
  have hf : (0 : ℝ) < (d.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos d)
  have hdp : (0 : ℝ) < (d : ℝ) := by positivity
  have hd3_r : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd3
  rcases lt_trichotomy (c d) 0 with hneg | hzero | hpos
  · have hc_neg := div_neg_of_neg_of_pos hneg hf; have hθ := htop (π / (d : ℝ))
    rw [mul_div_cancel₀ π hdp.ne', cos_pi] at hθ; nlinarith [pow_pos (cos_pos_of_mem_Ioo
      ⟨by linarith [pi_pos, div_pos pi_pos hdp],
       (div_lt_div_iff₀ hdp two_pos).mpr (mul_lt_mul_of_pos_left (by linarith) pi_pos)⟩) d]
  · exact hcd_ne hzero
  · have hc_pos := div_pos hpos hf; have hθ := htop (2 * π / (d : ℝ))
    rw [mul_div_cancel₀ (2 * π) hdp.ne', cos_two_pi] at hθ
    have hθp : 0 < 2 * π / (d : ℝ) := by positivity
    have hθlt : 2 * π / (d : ℝ) < π := (div_lt_iff₀ hdp).mpr (by nlinarith [pi_pos])
    have habs : |cos (2 * π / (d : ℝ))| < 1 := abs_lt.mpr
      ⟨by rw [← cos_pi]; exact strictAntiOn_cos ⟨hθp.le, hθlt.le⟩ ⟨by positivity, le_rfl⟩ hθlt,
       by rw [← cos_zero]; exact strictAntiOn_cos ⟨le_rfl, pi_pos.le⟩ ⟨hθp.le, hθlt.le⟩ hθp⟩
    nlinarith [(le_abs_self (cos (2 * π / (d : ℝ)) ^ d)).trans_lt
      ((abs_pow _ d).trans_lt (pow_lt_one₀ (abs_nonneg _) habs (by omega)))]

/-- **Marcinkiewicz's Gaussian characterization** via eventual cumulant vanishing on `ℝ`. -/
theorem eq_gaussianReal_of_diagCumulant_eventually_eq_zero {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hint : ∀ k : ℕ, Integrable (fun x : ℝ ↦ x ^ k) μ)
    (hcum : ∃ m₀ : ℕ, ∀ m ≥ m₀, diagCumulant m id μ = 0) :
    μ = gaussianReal (∫ x : ℝ, x ∂μ) ⟨variance id μ, variance_nonneg id μ⟩ := by
  have hvan := diagCumulant_eq_zero_of_eventually_eq_zero hint hcum
  set m : ℝ := ∫ x : ℝ, x ∂μ; set v : ℝ≥0 := ⟨variance id μ, variance_nonneg id μ⟩
  have hce (r : ℕ) (hr : 1 ≤ r) : diagCumulant r id μ = diagCumulant r id (gaussianReal m v) := by
    rcases eq_or_ne r 1 with rfl | _; · rw [diagCumulant_one, diagCumulant_one]; simp [m]
    rcases eq_or_ne r 2 with rfl | _
    · rw [diagCumulant_two_id_gaussianReal, diagCumulant_two]
      have hv := variance_eq_sub
        (memLp_id_of_integrable_abs_pow (m := 2) (by simpa [sq_abs] using hint 2))
      have hvc : (v : ℝ) = variance id μ := rfl; rw [hvc, hv]; simp only [id_eq, Pi.pow_apply]
    · rw [hvan r (by omega), diagCumulant_id_gaussianReal_of_three_le m v (by omega)]
  refine (TauCeti.Probability.isMomentDeterminate_gaussianReal m v).eq_of_forall_integral_pow_eq
    hint fun r ↦ ?_
  rcases eq_or_ne r 0 with rfl | hr0; · simp
  rw [integral_pow_eq_sum_finpartition_diagCumulant
      (Nat.one_le_iff_ne_zero.mpr hr0) (fun x : ℝ ↦ x) μ,
    integral_pow_eq_sum_finpartition_diagCumulant (Nat.one_le_iff_ne_zero.mpr hr0)
      (fun x : ℝ ↦ x) (gaussianReal m v)]
  exact sum_congr rfl fun P _ ↦ prod_congr rfl fun I hI ↦
    hce I.card (one_le_card.mpr (P.nonempty_of_mem_parts hI))

/-! ### 3. Soshnikov's Eventual-Cumulant Central Limit Theorem -/

private lemma exists_subseq_tendsto_diagCumulant_eq_zero_of_three_le
    {ρs : ℕ → ProbabilityMeasure ℝ} {m₁ : ℕ} (hm₁ : 3 ≤ m₁) {A : ℝ} (hA : 0 ≤ A)
    (hint : ∀ k : ℕ, ∀ᶠ n in atTop, Integrable (fun x : ℝ ↦ x ^ k) ↑(ρs n))
    (hbdd : ∀ j ∈ Icc 1 m₁, ∀ n : ℕ, |diagCumulant j id ↑(ρs n)| ≤ A)
    (htail : ∀ m ≥ m₁, Tendsto (fun n ↦ diagCumulant m id ↑(ρs n)) atTop (𝓝 0)) :
    ∃ (ψ : ℕ → ℕ) (κ : ℕ → ℝ), StrictMono ψ ∧
      (∀ j ≥ 1, Tendsto (fun k ↦ diagCumulant j id ↑(ρs (ψ k))) atTop (𝓝 (κ j))) ∧
      ∀ m ≥ 3, κ m = 0 := by
  let vec : ℕ → Fin m₁ → ℝ := fun n i ↦ diagCumulant (i.val + 1) id ↑(ρs n)
  obtain ⟨cv, hc_mem, ψ, hψm, hψt⟩ := (isCompact_univ_pi fun _ : Fin m₁ ↦
    isCompact_Icc (a := -A) (b := A)).tendsto_subseq fun n i _ ↦ abs_le.mp
      (hbdd (i.val + 1) (mem_Icc.mpr ⟨by omega, by omega⟩) n)
  let κ : ℕ → ℝ := fun j ↦ if hj : 1 ≤ j ∧ j ≤ m₁ then cv ⟨j - 1, by omega⟩ else 0
  have hκ_t (j : ℕ) (hj1 : j ≥ 1) :
      Tendsto (fun k ↦ diagCumulant j id ↑(ρs (ψ k))) atTop (𝓝 (κ j)) := by
    by_cases hjm : j ≤ m₁
    · simp only [κ, show 1 ≤ j ∧ j ≤ m₁ from ⟨hj1, hjm⟩]
      exact ((continuous_apply ⟨j - 1, by omega⟩).tendsto cv |>.comp hψt).congr fun k ↦ by
        dsimp only [Function.comp_def, vec]; rw [Nat.sub_add_cancel hj1]
    · simp only [κ, show ¬(1 ≤ j ∧ j ≤ m₁) from fun h ↦ hjm h.2, ↓reduceDIte]
      exact (htail j (by omega)).comp hψm.tendsto_atTop
  have hκ_b (j : ℕ) (hj1 : j ≥ 1) : |κ j| ≤ A * (j.factorial : ℝ) * (1 : ℝ) ^ j := by
    rw [one_pow, mul_one]; by_cases hjm : j ≤ m₁
    · simp only [κ, show 1 ≤ j ∧ j ≤ m₁ from ⟨hj1, hjm⟩]
      exact (abs_le.mpr (hc_mem ⟨j - 1, by omega⟩ (Set.mem_univ _))).trans
        (le_mul_of_one_le_right hA
          (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Nat.factorial_ne_zero j)))
    · simp only [κ, show ¬(1 ≤ j ∧ j ≤ m₁) from fun h ↦ hjm h.2, ↓reduceDIte, abs_zero]
      exact mul_nonneg hA (Nat.cast_nonneg _)
  obtain ⟨ν, ⟨hν_det, hν_cum, _⟩, _⟩ :=
    existsUnique_probabilityMeasure_of_tendsto_diagCumulant_factorial_mul_pow
      (μs := fun k ↦ ρs (ψ k)) hA zero_lt_one (fun r ↦ hψm.tendsto_atTop.eventually (hint r))
      hκ_t hκ_b
  have hν0 := diagCumulant_eq_zero_of_eventually_eq_zero hν_det.integrable_pow
    ⟨m₁ + 1, fun m hm ↦ by rw [hν_cum m (by omega)]; simp [κ, show ¬(1 ≤ m ∧ m ≤ m₁) by omega]⟩
  exact ⟨ψ, κ, hψm, hκ_t, fun m hm ↦ (hν_cum m (by omega)).symm.trans (hν0 m hm)⟩

/-- **Soshnikov's Eventual-Cumulant Central Limit Theorem (`ProbabilityMeasure` form)**. -/
theorem tendsto_probabilityMeasure_gaussianReal_of_eventually_cumulants {ι : Type*}
    {l : Filter ι} [l.IsCountablyGenerated] {μs : ι → ProbabilityMeasure ℝ} (v : ℝ≥0)
    (hμ_int : ∀ k : ℕ, ∀ᶠ i in l, Integrable (fun x : ℝ ↦ x ^ k) (μs i : Measure ℝ))
    (hmean : Tendsto (fun i ↦ ∫ x : ℝ, x ∂(μs i : Measure ℝ)) l (𝓝 0))
    (hvar : Tendsto (fun i ↦ ∫ x : ℝ, x ^ 2 ∂(μs i : Measure ℝ)) l (𝓝 (v : ℝ)))
    (hcum : ∃ m₀ : ℕ, ∀ m ≥ m₀, Tendsto (fun i ↦ diagCumulant m id (μs i : Measure ℝ)) l (𝓝 0)) :
    Tendsto μs l (𝓝 ⟨gaussianReal 0 v, inferInstance⟩) := by
  obtain ⟨m₀, hm₀⟩ := hcum; refine tendsto_iff_seq_tendsto.mpr fun u hu ↦ ?_
  let seq : ℕ → ProbabilityMeasure ℝ := μs ∘ u
  set m₁ : ℕ := max m₀ 3; have hm₁3 : 3 ≤ m₁ := le_max_right _ _
  have hi (k : ℕ) : ∀ᶠ n in atTop, Integrable (fun x : ℝ ↦ x ^ k) ↑(seq n) :=
    hu.eventually (hμ_int k)
  have hm1 : Tendsto (fun n ↦ ∫ x : ℝ, x ∂↑(seq n)) atTop (𝓝 0) := hmean.comp hu
  have hm2 : Tendsto (fun n ↦ ∫ x : ℝ, x ^ 2 ∂↑(seq n)) atTop (𝓝 (v : ℝ)) := hvar.comp hu
  have htl (m : ℕ) (hm : m ≥ m₁) : Tendsto (fun n ↦ diagCumulant m id ↑(seq n)) atTop (𝓝 0) :=
    (hm₀ m ((le_max_left m₀ 3).trans hm)).comp hu
  refine tendsto_probabilityMeasure_gaussianReal_of_cumulants (μs := seq) v hi hm1 hm2 ?_
  have hne : (Icc 1 m₁).Nonempty := nonempty_Icc.mpr (by omega)
  let M (n : ℕ) : ℝ := (Icc 1 m₁).sup' hne fun j ↦ |diagCumulant j id ↑(seq n)| ^ (1 / (j : ℝ))
  have hMn (n : ℕ) : 0 ≤ M n := (rpow_nonneg (abs_nonneg _) _).trans (le_sup'
    (fun j : ℕ ↦ |diagCumulant j id ↑(seq n)| ^ (1 / (j : ℝ))) (mem_Icc.mpr ⟨le_rfl, by omega⟩))
  have hle_M (n j : ℕ) (hj : j ∈ Icc 1 m₁) : |diagCumulant j id ↑(seq n)| ≤ M n ^ j := by
    have hjp : (0 : ℝ) < (j : ℝ) := by have := (mem_Icc.mp hj).1; positivity
    have hp := pow_le_pow_left₀ (rpow_nonneg (abs_nonneg _) _)
      (le_sup' (fun k : ℕ ↦ |diagCumulant k id ↑(seq n)| ^ (1 / (k : ℝ))) hj) j
    rwa [← rpow_natCast, ← rpow_mul (abs_nonneg _), one_div_mul_cancel hjp.ne', rpow_one] at hp
  have hMb : ∃ B : ℝ, ∀ n : ℕ, M n ≤ B := by
    by_contra hunb; push Not at hunb
    have hfM (k : ℕ) : ∃ᶠ n in atTop, (k : ℝ) + 1 < M n := frequently_atTop.mpr fun N ↦ by
      obtain ⟨n, hn⟩ := hunb (max ((k : ℝ) + 1)
        ((range (N + 1)).sup' (nonempty_range_iff.mpr (Nat.succ_ne_zero N)) M))
      exact ⟨n, by_contra fun hlt ↦ hn.not_ge ((le_sup' M (mem_range.mpr (by omega))).trans
        (le_max_right _ _)), (le_max_left _ _).trans_lt hn⟩
    obtain ⟨sub, hsm, hgt⟩ := extraction_forall_of_frequently hfM
    have hMp (k : ℕ) : 0 < M (sub k) := lt_trans (by positivity) (hgt k)
    let a (k : ℕ) := (M (sub k))⁻¹
    have ha0 : Tendsto a atTop (𝓝 0) := tendsto_inv_atTop_zero.comp (tendsto_atTop_mono
      (fun k ↦ (hgt k).le) (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
    let νs (k : ℕ) : ProbabilityMeasure ℝ :=
      ⟨(seq (sub k) : Measure ℝ).map (fun x : ℝ ↦ a k * x),
        (Measure.isProbabilityMeasure_map_iff
          (measurable_const_mul _).aemeasurable).mpr inferInstance⟩
    have hν_c (k j : ℕ) :
        diagCumulant j id ↑(νs k) = a k ^ j * diagCumulant j id ↑(seq (sub k)) := by
      change diagCumulant j id ((seq (sub k) : Measure ℝ).map (fun x : ℝ ↦ a k * x)) = _
      rw [diagCumulant_id_map (measurable_const_mul _).aemeasurable, diagCumulant_const_mul]; rfl
    have hν_i (r : ℕ) : ∀ᶠ k in atTop, Integrable (fun x : ℝ ↦ x ^ r) ↑(νs k) :=
      (hsm.tendsto_atTop.eventually (hi r)).mono fun k hk ↦ (integrable_map_measure
        (measurable_id.pow_const r).aestronglyMeasurable (measurable_const_mul _).aemeasurable
        ).mpr <| by
          rw [show ((fun x : ℝ ↦ id x ^ r) ∘ fun x : ℝ ↦ a k * x) = fun x : ℝ ↦ a k ^ r * x ^ r
            by ext x; dsimp only [Function.comp_def, id_eq]; rw [mul_pow]]
          exact hk.const_mul _
    have hν_b (j : ℕ) (hj : j ∈ Icc 1 m₁) (k : ℕ) : |diagCumulant j id ↑(νs k)| ≤ 1 := by
      rw [hν_c, abs_mul, abs_pow, abs_of_pos (inv_pos.mpr (hMp k)), inv_pow]
      exact (inv_mul_le_iff₀ (pow_pos (hMp k) j)).mpr (by simpa using hle_M (sub k) j hj)
    have hνa (k : ℕ) : ∃ j ∈ Icc 1 m₁, |diagCumulant j id ↑(νs k)| = 1 := by
      obtain ⟨j, hj, hj_eq⟩ := exists_mem_eq_sup' hne
        fun j : ℕ ↦ |diagCumulant j id ↑(seq (sub k))| ^ (1 / (j : ℝ))
      have hjp : (0 : ℝ) < (j : ℝ) := by have := (mem_Icc.mp hj).1; positivity
      have hj_v : |diagCumulant j id ↑(seq (sub k))| = M (sub k) ^ j := by
        have h := congrArg (fun x : ℝ ↦ x ^ j) hj_eq.symm
        rwa [← rpow_natCast, ← rpow_mul (abs_nonneg _), one_div_mul_cancel hjp.ne', rpow_one] at h
      exact ⟨j, hj, by rw [hν_c, abs_mul, abs_pow, abs_of_pos (inv_pos.mpr (hMp k)), hj_v,
        inv_pow, inv_mul_cancel₀ (pow_ne_zero j (hMp k).ne')]⟩
    have hν_tl (m : ℕ) (hm : m ≥ m₁) : Tendsto (fun k ↦ diagCumulant m id ↑(νs k)) atTop (𝓝 0) := by
      simp_rw [hν_c]; simpa using (ha0.pow m).mul ((htl m hm).comp hsm.tendsto_atTop)
    obtain ⟨ψ, κ, hψm, hκ_t, hκ_z3⟩ :=
      exists_subseq_tendsto_diagCumulant_eq_zero_of_three_le hm₁3 zero_le_one hν_i hν_b hν_tl
    have h1 : Tendsto (fun k ↦ diagCumulant 1 id ↑(νs k)) atTop (𝓝 0) := by
      simp_rw [hν_c, pow_one, diagCumulant_one, id_eq]
      simpa using ha0.mul (hm1.comp hsm.tendsto_atTop)
    have h2 : Tendsto (fun k ↦ diagCumulant 2 id ↑(νs k)) atTop (𝓝 0) := by
      simp_rw [hν_c, diagCumulant_two, id_eq]
      simpa using (ha0.pow 2).mul ((hm2.sub (hm1.pow 2)).comp hsm.tendsto_atTop)
    have hκ_all (j : ℕ) (hj : j ∈ Icc 1 m₁) : κ j = 0 := by
      have := (mem_Icc.mp hj).1; rcases eq_or_ne j 1 with rfl | _
      · exact tendsto_nhds_unique (hκ_t 1 le_rfl) (h1.comp hψm.tendsto_atTop)
      rcases eq_or_ne j 2 with rfl | _
      · exact tendsto_nhds_unique (hκ_t 2 (by omega)) (h2.comp hψm.tendsto_atTop)
      exact hκ_z3 j (by omega)
    have hst : Tendsto (fun k ↦ ∑ j ∈ Icc 1 m₁, |diagCumulant j id ↑(νs (ψ k))|) atTop (𝓝 0) := by
      rw [show (0 : ℝ) = ∑ j ∈ Icc 1 m₁, |κ j| from
        (sum_eq_zero fun j hj ↦ by rw [hκ_all j hj, abs_zero]).symm]
      exact tendsto_finsetSum _ fun j hj ↦ (hκ_t j (mem_Icc.mp hj).1).abs
    linarith [ge_of_tendsto hst (Eventually.of_forall fun k ↦ by
      obtain ⟨j₀, hj₀, hj₀_eq⟩ := hνa (ψ k); exact hj₀_eq.symm.trans_le (single_le_sum
        (f := fun j ↦ |diagCumulant j id ↑(νs (ψ k))|) (fun _ _ ↦ abs_nonneg _) hj₀))]
  obtain ⟨B₀, hB₀⟩ := hMb; let B : ℝ := max 1 B₀; have hB1 : 1 ≤ B := le_max_left 1 B₀
  have hseq_b (j : ℕ) (hj : j ∈ Icc 1 m₁) (n : ℕ) := (hle_M n j hj).trans <|
    (pow_le_pow_left₀ (hMn n) ((hB₀ n).trans (le_max_right 1 B₀)) j).trans
      (pow_le_pow_right₀ hB1 (mem_Icc.mp hj).2)
  intro r hr3; by_cases hrm₁ : m₁ ≤ r; · exact htl r hrm₁
  by_contra hnot_t; rw [Metric.tendsto_nhds] at hnot_t; push Not at hnot_t
  obtain ⟨ε, hε, hfreq⟩ := hnot_t; obtain ⟨sub, hsm, hfar⟩ := extraction_of_frequently_atTop hfreq
  obtain ⟨ψ, κ, _, hκ_t, hκ_z3⟩ :=
    exists_subseq_tendsto_diagCumulant_eq_zero_of_three_le (ρs := fun k ↦ seq (sub k)) hm₁3
      (pow_nonneg (zero_le_one.trans hB1) m₁) (fun k ↦ hsm.tendsto_atTop.eventually (hi k))
      (fun j hj k ↦ hseq_b j hj (sub k)) (fun m hm ↦ (htl m hm).comp hsm.tendsto_atTop)
  linarith [ge_of_tendsto (show Tendsto (fun k ↦ |diagCumulant r id ↑(seq (sub (ψ k)))|) atTop
      (𝓝 0) by simpa [hκ_z3 r hr3] using (hκ_t r (by omega)).abs)
    (Eventually.of_forall fun k ↦ by simpa [Real.dist_eq, sub_zero] using hfar (ψ k))]

/-- **Soshnikov's Eventual-Cumulant Central Limit Theorem (`TendstoInDistribution` form)**. -/
theorem tendstoInDistribution_gaussianReal_of_eventually_cumulants {ι Ω' : Type*}
    {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)] {P : (i : ι) → Measure (Ω i)}
    [∀ i, IsProbabilityMeasure (P i)] [MeasurableSpace Ω'] {P' : Measure Ω'}
    [IsProbabilityMeasure P'] {X : (i : ι) → Ω i → ℝ} {Z : Ω' → ℝ} {l : Filter ι}
    [l.IsCountablyGenerated] (v : ℝ≥0) (hX : ∀ i, AEMeasurable (X i) (P i))
    (hZ : HasLaw Z (gaussianReal 0 v) P')
    (hX_int : ∀ k : ℕ, ∀ᶠ i in l, Integrable (fun ω ↦ X i ω ^ k) (P i))
    (hmean : Tendsto (fun i ↦ ∫ ω, X i ω ∂(P i)) l (𝓝 0))
    (hvar : Tendsto (fun i ↦ ∫ ω, X i ω ^ 2 ∂(P i)) l (𝓝 (v : ℝ)))
    (hcum : ∃ m₀ : ℕ, ∀ m ≥ m₀, Tendsto (fun i ↦ diagCumulant m (X i) (P i)) l (𝓝 0)) :
    TendstoInDistribution X l Z P P' := by
  obtain ⟨m₀, hm₀⟩ := hcum; refine ⟨hX, hZ.aemeasurable, ?_⟩
  rw [show (P'.map Z).toProbabilityMeasure = ⟨gaussianReal 0 v, inferInstance⟩
    from ProbabilityMeasure.toMeasure_injective (by simpa using hZ.map_eq)]
  exact tendsto_probabilityMeasure_gaussianReal_of_eventually_cumulants v
    (fun k ↦ (hX_int k).mono fun i hi ↦
      (integrable_map_measure (measurable_id.pow_const k).aestronglyMeasurable (hX i)).mpr hi)
    (hmean.congr fun i ↦ (integral_map (hX i) (f := id) measurable_id.aestronglyMeasurable).symm)
    (hvar.congr fun i ↦ (integral_map (hX i) (f := fun x : ℝ ↦ x ^ 2)
      (measurable_id.pow_const 2).aestronglyMeasurable).symm)
    ⟨m₀, fun m hm ↦ (hm₀ m hm).congr fun i ↦ (diagCumulant_id_map (hX i) m).symm⟩

/-! ### 4. Sharpness and Non-Vacuity Witnesses -/

/-- **Infinite nonzero cumulant spectrum of the Rademacher law**. -/
theorem exists_gt_four_diagCumulant_rademacherMeasure_ne_zero :
    (∀ m₀ : ℕ, ∃ m ≥ m₀, diagCumulant m id TauCeti.Probability.rademacherMeasure ≠ 0) ∧
      ∃ m ≥ 5, diagCumulant m id TauCeti.Probability.rademacherMeasure ≠ 0 := by
  have h0r : (0 : ℝ) ∈ interior (integrableExpSet id TauCeti.Probability.rademacherMeasure) := by
    simp [TauCeti.Probability.integrableExpSet_id_rademacherMeasure]
  have hall (m₀ : ℕ) : ∃ m ≥ m₀, diagCumulant m id TauCeti.Probability.rademacherMeasure ≠ 0 := by
    by_contra hzero; push Not at hzero; have h4 := diagCumulant_eq_zero_of_eventually_eq_zero
      (integrable_pow_of_mem_interior_integrableExpSet h0r) ⟨m₀, hzero⟩ 4 (by omega)
    rw [diagCumulant_four_id_rademacherMeasure] at h4; norm_num at h4
  exact ⟨hall, hall 5⟩

/-- **Non-Gaussian witness for Soshnikov's eventual-cumulant CLT**. -/
theorem exists_tendstoInDistribution_gaussianReal_eventually_cumulants_witness :
    ∃ (P : Measure (ℝ × ℝ)) (_ : IsProbabilityMeasure P) (X : ℕ → ℝ × ℝ → ℝ) (Z : ℝ × ℝ → ℝ),
      HasLaw Z (gaussianReal 0 1) P ∧ (∀ n : ℕ, diagCumulant 4 (X n) P ≠ 0) ∧
      (∀ k n : ℕ, Integrable (fun ω ↦ X n ω ^ k) P) ∧
      Tendsto (fun n ↦ ∫ ω, X n ω ∂P) atTop (𝓝 0) ∧
      Tendsto (fun n ↦ ∫ ω, X n ω ^ 2 ∂P) atTop (𝓝 (1 : ℝ)) ∧
      (∀ m ≥ 5, Tendsto (fun n ↦ diagCumulant m (X n) P) atTop (𝓝 0)) ∧
      TendstoInDistribution X atTop Z (fun _ ↦ P) P := by
  let γ : Measure ℝ := gaussianReal 0 1; let ρ : Measure ℝ := TauCeti.Probability.rademacherMeasure
  let P : Measure (ℝ × ℝ) := γ.prod ρ; let Z : ℝ × ℝ → ℝ := Prod.fst; let R : ℝ × ℝ → ℝ := Prod.snd
  let X : ℕ → ℝ × ℝ → ℝ := fun n ω ↦ ω.1 + ((n : ℝ) + 1)⁻¹ * ω.2
  have hZl : HasLaw Z γ P := ⟨measurable_fst.aemeasurable, by simp [P, Z, γ, ρ]⟩
  have hRl : HasLaw R ρ P := ⟨measurable_snd.aemeasurable, by simp [P, R, γ, ρ]⟩
  have hi : Z ⟂ᵢ[P] R := indepFun_prod measurable_id measurable_id
  have hexp {Y : ℝ × ℝ → ℝ} {ν : Measure ℝ} (hY : HasLaw Y ν P)
      (hu : integrableExpSet id ν = Set.univ) (a : ℝ) :
      integrableExpSet (fun ω ↦ a * Y ω) P = Set.univ := by
    ext t; simp only [integrableExpSet, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    have ht : t * a ∈ integrableExpSet id ν := by simp [hu]
    simp only [integrableExpSet, Set.mem_ofPred_eq, id_eq] at ht
    rw [← hY.map_eq, integrable_map_measure (g := fun x : ℝ ↦ exp ((t * a) * x))
      (continuous_exp.comp (continuous_const.mul continuous_id)).aestronglyMeasurable
      hY.aemeasurable] at ht; simpa only [Function.comp_def, mul_assoc, mul_comm a] using ht
  have hZ_u : integrableExpSet Z P = Set.univ := by
    simpa using hexp hZl integrableExpSet_id_gaussianReal 1
  have hRm_u (a : ℝ) := hexp hRl TauCeti.Probability.integrableExpSet_id_rademacherMeasure a
  have hZ_e : (0 : ℝ) ∈ interior (integrableExpSet Z P) := by simp [hZ_u]
  have hRm_e (a : ℝ) : (0 : ℝ) ∈ interior (integrableExpSet (fun ω ↦ a * R ω) P) := by simp [hRm_u]
  have hXe (n : ℕ) : (0 : ℝ) ∈ interior (integrableExpSet (X n) P) := by
    have hu : integrableExpSet (X n) P = Set.univ := Set.eq_univ_of_forall fun t ↦
      (hi.comp measurable_id (measurable_const_mul ((n : ℝ) + 1)⁻¹)).integrable_exp_mul_add
        (show t ∈ integrableExpSet Z P by simp [hZ_u])
        (show t ∈ integrableExpSet (fun ω ↦ ((n : ℝ) + 1)⁻¹ * R ω) P by simp [hRm_u])
    simp [hu]
  have hXc (n m : ℕ) (hm : 1 ≤ m) :
      diagCumulant m (X n) P = diagCumulant m id γ + ((n : ℝ) + 1)⁻¹ ^ m * diagCumulant m id ρ := by
    have hadd := (hi.comp measurable_id
      (measurable_const_mul ((n : ℝ) + 1)⁻¹)).diagCumulant_add hZ_e (hRm_e _) hm
    dsimp only [Function.comp_def, id_eq] at hadd
    rw [show X n = fun ω : ℝ × ℝ ↦ Z ω + ((n : ℝ) + 1)⁻¹ * R ω from rfl, hadd,
      diagCumulant_const_mul, ← diagCumulant_id_map hZl.aemeasurable, hZl.map_eq,
      ← diagCumulant_id_map hRl.aemeasurable, hRl.map_eq]
  have hXi k n := integrable_pow_of_mem_interior_integrableExpSet (hXe n) k
  have h0m (n : ℕ) : ∫ ω, X n ω ∂P = 0 := by
    rw [← diagCumulant_one, hXc n 1 le_rfl, diagCumulant_one, diagCumulant_one]
    simp [γ, ρ, TauCeti.Probability.integral_id_rademacherMeasure]
  have hmean : Tendsto (fun n : ℕ ↦ ∫ ω, X n ω ∂P) atTop (𝓝 0) := by
    simp_rw [h0m]; exact tendsto_const_nhds
  have hinv0 : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hvar : Tendsto (fun n : ℕ ↦ ∫ ω, X n ω ^ 2 ∂P) atTop (𝓝 (1 : ℝ)) := by
    have h2 (n : ℕ) : ∫ ω, X n ω ^ 2 ∂P = 1 + ((n : ℝ) + 1)⁻¹ ^ 2 := by
      have hd2 := diagCumulant_two (X n) P; rw [hXc n 2 (by omega), show γ = gaussianReal 0 1
        from rfl, diagCumulant_two_id_gaussianReal, show ρ = TauCeti.Probability.rademacherMeasure
        from rfl, diagCumulant_two_id_rademacherMeasure, h0m n] at hd2
      simp only [NNReal.coe_one, mul_one] at hd2; linarith
    simp_rw [h2]; simpa using tendsto_const_nhds.add (hinv0.pow 2)
  have hcum4 (n : ℕ) : diagCumulant 4 (X n) P ≠ 0 := by
    rw [hXc n 4 (by omega), diagCumulant_id_gaussianReal_of_three_le 0 1 (by omega),
      show ρ = TauCeti.Probability.rademacherMeasure from rfl,
      diagCumulant_four_id_rademacherMeasure, zero_add]
    exact mul_ne_zero (pow_ne_zero 4 (inv_ne_zero (by positivity))) (by norm_num)
  have hct (m : ℕ) (hm : m ≥ 5) : Tendsto (fun n : ℕ ↦ diagCumulant m (X n) P) atTop (𝓝 0) := by
    simp_rw [show ∀ n, diagCumulant m (X n) P = ((n : ℝ) + 1)⁻¹ ^ m * diagCumulant m id ρ from
      fun n ↦ by rw [hXc n m (by omega),
        diagCumulant_id_gaussianReal_of_three_le 0 1 (by omega), zero_add]]
    simpa [zero_pow (by omega : m ≠ 0)] using (hinv0.pow m).mul_const _
  refine ⟨P, inferInstance, X, Z, hZl, hcum4, hXi, hmean, hvar, hct, ?_⟩
  exact tendstoInDistribution_gaussianReal_of_eventually_cumulants (P := fun _ ↦ P) 1
    (fun _ ↦ (measurable_fst.add (measurable_snd.const_mul _)).aemeasurable) hZl
    (fun k ↦ Eventually.of_forall (hXi k)) hmean (by simpa using hvar) ⟨5, hct⟩

end ProbabilityTheory
