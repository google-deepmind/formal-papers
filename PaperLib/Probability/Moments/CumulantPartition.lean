/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Order.Partition.Mobius
public import PaperLib.Probability.CentralLimitTheorem.JointCumulant
public import PaperLib.Probability.Moments.Cumulant
public import Mathlib.Analysis.Complex.Basic

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import TauCeti.Probability.Moments.Basic

/-!
# Partition-Lattice Expansions and Multilinear Complex Joint Cumulants

This module bridges the analytic cumulant API of `PaperLib.Probability.Moments.Cumulant`
(`ProbabilityTheory.cumulant`), the combinatorial partition-lattice cumulant API of
`PaperLib.Probability.CentralLimitTheorem.JointCumulant` (`ProbabilityTheory.diagCumulant`,
`ProbabilityTheory.jointCumulant`), and Rota's partition-lattice Möbius formula in
`PaperLib.Order.Partition.Mobius` (`IncidenceAlgebra.mu_top_finpartition`), proved unconditionally
under standard Lean axioms.

## Main definitions

- `PaperLib.ProbabilityTheory.jointCumulantC`: complex-valued combinatorial joint cumulant of a
  finite family of complex random variables with respect to a measure `μ`.

## Main results

- `PaperLib.ProbabilityTheory.integrableExpSet_eq_univ_of_ae_bdd`,
  `PaperLib.ProbabilityTheory.zero_mem_interior_integrableExpSet_of_ae_bdd`:
  exponential-integrability interior membership for almost-everywhere bounded random variables
  on finite measure spaces.
- `PaperLib.ProbabilityTheory.cumulant_eq_of_forall_moment_eq`: moment-determination of classical
  cumulants up to order $n$.
- `PaperLib.ProbabilityTheory.cumulant_eq_diagCumulant`: exact identification of the analytic
  cumulant $\kappa_n(X; \mu)$ with the combinatorial diagonal cumulant `diagCumulant n X μ` for
  $n \ge 1$.
- `PaperLib.ProbabilityTheory.cumulant_eq_sum_finpartition`,
  `PaperLib.ProbabilityTheory.cumulant_eq_sum_mu_finpartition`: partition-lattice expansions of
  classical cumulants in explicit factorial weights and in `IncidenceAlgebra.mu ℤ P ⊤`.
- `PaperLib.ProbabilityTheory.jointCumulantC_def`,
  `PaperLib.ProbabilityTheory.jointCumulantC_ofReal`,
  `PaperLib.ProbabilityTheory.cumulant_eq_sum_jointCumulantC`: basic properties and finite-sum
  multilinear expansion of classical cumulants into complex joint cumulants.
- `PaperLib.ProbabilityTheory.cumulant_odd_eq_zero_of_moment_odd_eq_zero`,
  `PaperLib.ProbabilityTheory.cumulant_four_eq_moment_of_mean_zero`,
  `PaperLib.ProbabilityTheory.cumulant_five_eq_moment_of_mean_zero`,
  `PaperLib.ProbabilityTheory.cumulant_six_eq_moment_of_odd_zero`: odd-cumulant vanishing and
  explicit fourth-, fifth-, and sixth-order cumulant–moment formulas.
- `PaperLib.ProbabilityTheory.cumulant_id_rademacherMeasure_six`,
  `PaperLib.ProbabilityTheory.cumulant_eq_diagCumulant_rademacherMeasure_four`: Rademacher
  cumulant evaluations at orders four and six.

## References

- T. P. Speed, *Cumulants and partition lattices*, Australian Journal of Statistics 25 (1983),
  no. 2, 378–388, `doi:10.1111/j.1467-842x.1983.tb00391.x`.
- Gian-Carlo Rota and Jianhong Shen, *On the Combinatorics of Cumulants*, Journal of Combinatorial
  Theory, Series A 91 (2000), no. 1–2, 283–304, `doi:10.1006/jcta.1999.3017`.
- Alexandru Nica and Roland Speicher, *Lectures on the Combinatorics of Free Probability*, London
  Mathematical Society Lecture Note Series 335, Cambridge University Press, 2006,
  `ISBN 9780521858526`, `doi:10.1017/cbo9780511735127`.
- A. N. Shiryaev, *Probability*, 2nd ed., Springer, New York, 1996, `ISBN 9781475725414`,
  `doi:10.1007/978-1-4757-2539-1`.
- Ivan Nourdin and Giovanni Peccati, *Normal Approximations with Malliavin Calculus*, Cambridge
  University Press, 2012, `ISBN 9781107017771`, `doi:10.1017/cbo9781139084659`.
* Christoph Aistleitner, Zakhar Kabluchko, Joscha Prochno, *Arithmetic sensitivity of cumulant
  growth in lacunary sums: transcendental versus algebraic ratio limits*, arXiv:2512.15501
  (2025) (source licensed under CC BY 4.0).
-/

public section

open Filter Finset MeasureTheory Real TauCeti.Probability
open scoped ENNReal NNReal ProbabilityTheory Topology

namespace PaperLib.ProbabilityTheory

open _root_.ProbabilityTheory

/-! ### Exponential-integrability interior for almost-everywhere bounded variables -/

section BoundedExpInterior

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} {X : Ω → ℝ}

/-- On a finite measure space, an almost-everywhere measurable and almost-everywhere bounded real
random variable has exponential-integrability domain equal to all of $\mathbb{R}$. -/
theorem integrableExpSet_eq_univ_of_ae_bdd [IsFiniteMeasure μ] (hX : AEMeasurable X μ)
    (hbdd : ∃ C : ℝ, ∀ᵐ ω ∂μ, |X ω| ≤ C) :
    integrableExpSet X μ = Set.univ := by
  obtain ⟨C, hC⟩ := hbdd
  ext t
  simp only [integrableExpSet, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
  refine Integrable.of_bound
    ((Real.continuous_exp.comp (continuous_const_mul t)).measurable.comp_aemeasurable
      hX).aestronglyMeasurable
    (Real.exp (|t| * max C 0)) ?_
  filter_upwards [hC] with ω hω
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  refine Real.exp_le_exp.mpr ?_
  calc
    t * X ω ≤ |t * X ω| := le_abs_self _
    _ = |t| * |X ω| := abs_mul t (X ω)
    _ ≤ |t| * max C 0 := mul_le_mul_of_nonneg_left (hω.trans (le_max_left C 0)) (abs_nonneg t)

/-- On a finite measure space, $0$ belongs to the interior of `integrableExpSet X μ` whenever $X$
is almost-everywhere measurable and almost-everywhere bounded. -/
theorem zero_mem_interior_integrableExpSet_of_ae_bdd [IsFiniteMeasure μ] (hX : AEMeasurable X μ)
    (hbdd : ∃ C : ℝ, ∀ᵐ ω ∂μ, |X ω| ≤ C) :
    (0 : ℝ) ∈ interior (integrableExpSet X μ) := by
  rw [integrableExpSet_eq_univ_of_ae_bdd hX hbdd, interior_univ]
  exact Set.mem_univ 0

end BoundedExpInterior

/-! ### Moment determination and analytic–combinatorial cumulant equivalence -/

section PartitionEquivalence

private lemma finpartition_heq_of_parts_eq {α : Type*} [DecidableEq α]
    {S T : Finset α} {P : Finpartition S} {Q : Finpartition T}
    (hST : S = T) (hp : P.parts = Q.parts) : HEq P Q := by
  subst hST
  exact heq_of_eq (Finpartition.ext hp)

/-- Equivalence decomposing `Finpartition S` by the block containing a chosen element `a ∈ S` and
the induced partition on the remaining elements. -/
private def finpartitionBlockEquiv {α : Type*} [DecidableEq α] {S : Finset α} {a : α}
    (ha : a ∈ S) :
    Finpartition S ≃ (K : (S.erase a).powerset) × Finpartition (S.erase a \ K.val) where
  toFun P :=
    ⟨⟨(P.part a).erase a, Finset.mem_powerset.mpr
        (Finset.erase_subset_erase a (P.le (P.part_mem.mpr ha)))⟩,
     P.ofSubset (Finset.erase_subset (P.part a) P.parts) (by
       ext x
       simp only [Finset.mem_sup, id_eq, Finset.mem_erase, Finset.mem_sdiff]
       exact ⟨fun ⟨I, ⟨hIA, hIP⟩, hxI⟩ ↦
           ⟨⟨fun h ↦ hIA (P.eq_of_mem_parts hIP (P.part_mem.mpr ha)
             (h ▸ hxI) (P.mem_part_self.mpr ha)), P.le hIP hxI⟩,
             fun ⟨_, hxA⟩ ↦ hIA (P.eq_of_mem_parts hIP (P.part_mem.mpr ha) hxI hxA)⟩,
         fun ⟨⟨hxa, hxS⟩, hxnot⟩ ↦
           ⟨P.part x, ⟨fun h ↦ hxnot ⟨hxa, h ▸ P.mem_part_self.mpr hxS⟩,
             P.part_mem.mpr hxS⟩, P.mem_part_self.mpr hxS⟩⟩)⟩
  invFun x :=
    x.2.extend (Finset.insert_nonempty a x.1.val).ne_empty
      (Finset.disjoint_left.mpr fun _ hz hzi ↦ (Finset.mem_insert.mp hzi).elim
        (Finset.mem_erase.mp (Finset.mem_sdiff.mp hz).1).1 (Finset.mem_sdiff.mp hz).2)
      (by
        ext z
        simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_erase, Finset.mem_insert]
        exact ⟨fun h ↦ h.elim (·.1.2) (·.elim (· ▸ ha)
            fun hzK ↦ (Finset.mem_erase.mp (Finset.mem_powerset.mp x.1.property hzK)).2),
          fun hzS ↦ by by_cases hza : z = a <;> by_cases hzK : z ∈ x.1.val <;> tauto⟩)
  left_inv P := by
    ext I
    simp [Finset.insert_erase (P.mem_part_self.mpr ha), Finset.insert_erase (P.part_mem.mpr ha)]
  right_inv x := by
    set P : Finpartition S := x.2.extend (Finset.insert_nonempty a x.1.val).ne_empty _ _
    have haK : a ∉ x.1.val :=
        fun h ↦ (Finset.mem_erase.mp (Finset.mem_powerset.mp x.1.property h)).1 rfl
    have hPa : P.part a = insert a x.1.val := P.eq_of_mem_parts (P.part_mem.mpr ha)
      (Finset.mem_insert_self _ _) (P.mem_part_self.mpr ha) (Finset.mem_insert_self a x.1.val)
    have hKval : (P.part a).erase a = x.1.val := by rw [hPa, Finset.erase_insert haK]
    have hnot : insert a x.1.val ∉ x.2.parts := fun h ↦ (Finset.mem_erase.mp
      (Finset.mem_sdiff.mp (x.2.le h (Finset.mem_insert_self a x.1.val))).1).1 rfl
    exact Sigma.ext (Subtype.ext hKval) (finpartition_heq_of_parts_eq
      (by change S.erase a \ (P.part a).erase a = S.erase a \ x.1.val; rw [hKval])
      (by change P.parts.erase (P.part a) = x.2.parts; rw [hPa]; exact Finset.erase_insert hnot))

private lemma sum_finpartition_prod_diagCumulant_eq_moment {α Ω : Type*} [DecidableEq α]
    [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] (X : Ω → ℝ) (S : Finset α) :
    ∑ Q : Finpartition S, ∏ I ∈ Q.parts, diagCumulant #I X μ = moment X #S μ := by
  by_cases hS : S = ∅
  · subst hS
    have huniv : (Finset.univ : Finset (Finpartition (∅ : Finset α))) =
        {Finpartition.empty _} := by
      ext P
      simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
      ext I
      simp [Finpartition.parts_eq_empty_iff.mpr rfl]
    rw [huniv, Finset.sum_singleton]
    simp [moment_def]
  · have hne : S.Nonempty := Finset.ne_empty_iff_nonempty.mp hS
    have hmob := eq_sum_finpartition_prod_setCumulant hne (jointMomentSetFun (fun _ : α ↦ X) μ)
    have hlhs : jointMomentSetFun (fun _ : α ↦ X) μ S = moment X #S μ := by
      simp [jointMomentSetFun_def, moment_def]
    rw [hlhs] at hmob
    rw [hmob]
    refine Finset.sum_congr rfl fun Q _ ↦ Finset.prod_congr rfl fun I _ ↦ ?_
    rw [← jointCumulant_def, jointCumulant_const_eq_diagCumulant]

private lemma moment_succ_eq_sum_moment_mul_diagCumulant {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] (X : Ω → ℝ) (n : ℕ) :
    moment X (n + 1) μ =
      ∑ k ∈ Finset.range (n + 1),
        (n.choose k : ℝ) * moment X (n - k) μ * diagCumulant (k + 1) X μ := by
  let S : Finset (Fin (n + 1)) := Finset.univ
  have h0 : (0 : Fin (n + 1)) ∈ S := Finset.mem_univ 0
  let T : Finset (Fin (n + 1)) := S.erase 0
  have hTcard : #T = n := by simp [T, S]
  rw [moment_def, show (∫ ω, (X ^ (n + 1)) ω ∂μ) = ∫ ω, X ω ^ (n + 1) ∂μ from rfl,
    integral_pow_eq_sum_finpartition_diagCumulant (Nat.succ_pos n) X μ,
    ← Equiv.sum_comp (finpartitionBlockEquiv h0).symm, Fintype.sum_sigma]
  have hterm (K : T.powerset) :
      ∑ Q : Finpartition (T \ K.val),
          ∏ I ∈ ((finpartitionBlockEquiv h0).symm ⟨K, Q⟩).parts, diagCumulant #I X μ =
        moment X (n - #K.val) μ * diagCumulant (#K.val + 1) X μ := by
    have h0K : (0 : Fin (n + 1)) ∉ K.val := fun h ↦
      (Finset.mem_erase.mp (Finset.mem_powerset.mp K.property h)).1 rfl
    have hsum :
        ∑ Q : Finpartition (T \ K.val),
            ∏ I ∈ ((finpartitionBlockEquiv h0).symm ⟨K, Q⟩).parts, diagCumulant #I X μ =
          diagCumulant (#K.val + 1) X μ *
            ∑ Q : Finpartition (T \ K.val), ∏ I ∈ Q.parts, diagCumulant #I X μ := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun Q _ ↦ ?_
      have hnot : insert (0 : Fin (n + 1)) K.val ∉ Q.parts := fun h ↦
        (Finset.mem_erase.mp
          (Finset.mem_sdiff.mp (Q.le h (Finset.mem_insert_self 0 K.val))).1).1 rfl
      change ∏ I ∈ insert (insert (0 : Fin (n + 1)) K.val) Q.parts, diagCumulant #I X μ = _
      rw [Finset.prod_insert hnot, Finset.card_insert_of_notMem h0K]
    rw [hsum, sum_finpartition_prod_diagCumulant_eq_moment X (T \ K.val),
      Finset.card_sdiff_of_subset (Finset.mem_powerset.mp K.property), hTcard, mul_comm]
  rw [Finset.sum_congr rfl fun K _ ↦ hterm K,
    Finset.sum_coe_sort T.powerset (fun K ↦ moment X (n - #K) μ * diagCumulant (#K + 1) X μ),
    ← Finset.sum_fiberwise_of_maps_to (g := Finset.card) (t := Finset.range (n + 1))
      (fun K hK ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le
        (by simpa [hTcard] using Finset.card_le_card (Finset.mem_powerset.mp hK))))]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [← Finset.powersetCard_eq_filter,
    Finset.sum_congr rfl fun K hK ↦ by rw [(Finset.mem_powersetCard.mp hK).2],
    Finset.sum_const, nsmul_eq_mul, Finset.card_powersetCard, hTcard, mul_assoc]

private lemma eq_of_binom_moment_recursion (m₁ κ₁ m₂ κ₂ : ℕ → ℝ)
    (hm0₁ : m₁ 0 = 1) (hm0₂ : m₂ 0 = 1)
    (hrec₁ : ∀ k, m₁ (k + 1) =
      ∑ j ∈ Finset.range (k + 1), (k.choose j : ℝ) * m₁ (k - j) * κ₁ (j + 1))
    (hrec₂ : ∀ k, m₂ (k + 1) =
      ∑ j ∈ Finset.range (k + 1), (k.choose j : ℝ) * m₂ (k - j) * κ₂ (j + 1))
    {n : ℕ} (hn : 1 ≤ n) (hm : ∀ k ≤ n, m₁ k = m₂ k) :
    κ₁ n = κ₂ n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero => omega
    | succ m =>
      have h1 := hrec₁ m
      have h2 := hrec₂ m
      rw [Finset.sum_range_succ] at h1 h2
      have hsum :
          ∑ k ∈ Finset.range m, (m.choose k : ℝ) * m₁ (m - k) * κ₁ (k + 1) =
            ∑ k ∈ Finset.range m, (m.choose k : ℝ) * m₂ (m - k) * κ₂ (k + 1) := by
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        have hkm : k < m := Finset.mem_range.mp hk
        rw [hm (m - k) (by omega),
          ih (k + 1) (by omega) (Nat.succ_pos k) fun j hj ↦ hm j (by omega)]
      have hmS : m₁ (m + 1) = m₂ (m + 1) := hm (m + 1) le_rfl
      simp only [Nat.choose_self, Nat.cast_one, tsub_self, one_mul, hm0₁, hm0₂] at h1 h2
      linarith

/-- **Moment-determination of classical cumulants**: on probability spaces, if $0$ belongs to the
interiors of `integrableExpSet X μ` and `integrableExpSet Y ν` and the raw moments of $X$ and $Y$
agree through order $n$, then their $n$-th classical cumulants coincide. -/
theorem cumulant_eq_of_forall_moment_eq {Ω Ω' : Type*} {mΩ : MeasurableSpace Ω}
    {mΩ' : MeasurableSpace Ω'} {μ : Measure Ω} {ν : Measure Ω'}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {X : Ω → ℝ} {Y : Ω' → ℝ}
    (hX : 0 ∈ interior (integrableExpSet X μ)) (hY : 0 ∈ interior (integrableExpSet Y ν))
    {n : ℕ} (hm : ∀ k ≤ n, moment X k μ = moment Y k ν) :
    cumulant X n μ = cumulant Y n ν := by
  cases n with
  | zero => simp
  | succ m =>
    exact eq_of_binom_moment_recursion
      (fun k ↦ moment X k μ) (fun k ↦ cumulant X k μ)
      (fun k ↦ moment Y k ν) (fun k ↦ cumulant Y k ν)
      (by simp [moment_def]) (by simp [moment_def])
      (moment_succ_eq_sum_moment_mul_cumulant hX)
      (moment_succ_eq_sum_moment_mul_cumulant hY)
      (Nat.succ_pos m) hm

/-- **Analytic–combinatorial cumulant equivalence**: on a probability space, if
$0 \in \mathrm{int}(\mathcal{D}_{X,\mu})$, then for every $n \ge 1$ the analytic classical cumulant
`cumulant X n μ` coincides with the combinatorial diagonal cumulant `diagCumulant n X μ`. -/
theorem cumulant_eq_diagCumulant {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : Ω → ℝ} (hX : 0 ∈ interior (integrableExpSet X μ))
    {n : ℕ} (hn : 1 ≤ n) :
    cumulant X n μ = diagCumulant n X μ :=
  eq_of_binom_moment_recursion
    (fun k ↦ moment X k μ) (fun k ↦ cumulant X k μ)
    (fun k ↦ moment X k μ) (fun k ↦ diagCumulant k X μ)
    (by simp [moment_def]) (by simp [moment_def])
    (moment_succ_eq_sum_moment_mul_cumulant hX)
    (moment_succ_eq_sum_moment_mul_diagCumulant (μ := μ) X) hn fun _ _ ↦ rfl

/-- **Partition-lattice expansion of the classical cumulant**: for $n \ge 1$ and
$0 \in \mathrm{int}(\mathcal{D}_{X,\mu})$,
$\kappa_n(X; \mu) = \sum_{P \in \Pi_n} (-1)^{|P|-1} (|P|-1)! \prod_{I \in P} m_{|I|}(X; \mu)$. -/
theorem cumulant_eq_sum_finpartition {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : Ω → ℝ} (hX : 0 ∈ interior (integrableExpSet X μ))
    {n : ℕ} (hn : 1 ≤ n) :
    cumulant X n μ =
      ∑ P : Finpartition (Finset.univ : Finset (Fin n)),
        (-1 : ℝ) ^ (#P.parts - 1) * ((#P.parts - 1).factorial : ℝ) *
          ∏ I ∈ P.parts, moment X #I μ := by
  rw [cumulant_eq_diagCumulant hX hn, diagCumulant_def, jointCumulant_eq_sum_finpartition]
  refine Finset.sum_congr rfl fun P _ ↦ ?_
  congr 1
  refine Finset.prod_congr rfl fun I _ ↦ ?_
  simp [moment_def]

/-- **Möbius partition-lattice expansion of the classical cumulant**: for $n \ge 1$ and
$0 \in \mathrm{int}(\mathcal{D}_{X,\mu})$,
$\kappa_n(X; \mu) = \sum_{P \in \Pi_n} \mu_{\Pi_n}(P, \top) \prod_{I \in P} m_{|I|}(X; \mu)$. -/
theorem cumulant_eq_sum_mu_finpartition {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : Ω → ℝ} (hX : 0 ∈ interior (integrableExpSet X μ))
    {n : ℕ} (hn : 1 ≤ n) :
    cumulant X n μ =
      ∑ P : Finpartition (Finset.univ : Finset (Fin n)),
        (IncidenceAlgebra.mu ℤ P ⊤ : ℝ) * ∏ I ∈ P.parts, moment X #I μ := by
  have hne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  rw [cumulant_eq_sum_finpartition hX hn]
  refine Finset.sum_congr rfl fun P _ ↦ ?_
  rw [IncidenceAlgebra.mu_top_finpartition (𝕜 := ℤ) hne P]
  push_cast
  rfl

end PartitionEquivalence

/-! ### Complex-valued multilinear joint cumulants and finite-sum expansion -/

section ComplexJointCumulant

/-- Complex-valued combinatorial joint cumulant of a finite family of complex random variables
`g : ι → Ω → ℂ` indexed by `S : Finset ι` with respect to `μ`. -/
@[expose] noncomputable def jointCumulantC {ι Ω : Type*} [DecidableEq ι] [MeasurableSpace Ω]
    (S : Finset ι) (g : ι → Ω → ℂ) (μ : Measure Ω) : ℂ :=
  ∑ P : Finpartition S,
    (-1 : ℂ) ^ (#P.parts - 1) * ((#P.parts - 1).factorial : ℂ) *
      ∏ I ∈ P.parts, ∫ ω, ∏ i ∈ I, g i ω ∂μ

/-- Definitional unfolding of `PaperLib.ProbabilityTheory.jointCumulantC`. -/
theorem jointCumulantC_def {ι Ω : Type*} [DecidableEq ι] [MeasurableSpace Ω]
    (S : Finset ι) (g : ι → Ω → ℂ) (μ : Measure Ω) :
    jointCumulantC S g μ =
      ∑ P : Finpartition S,
        (-1 : ℂ) ^ (#P.parts - 1) * ((#P.parts - 1).factorial : ℂ) *
          ∏ I ∈ P.parts, ∫ ω, ∏ i ∈ I, g i ω ∂μ := rfl

/-- On real-valued random variables coerced to $\mathbb{C}$, `jointCumulantC` agrees with the
coercion of `jointCumulant`. -/
theorem jointCumulantC_ofReal {ι Ω : Type*} [DecidableEq ι] [MeasurableSpace Ω]
    (S : Finset ι) (f : ι → Ω → ℝ) (μ : Measure Ω) :
    jointCumulantC S (fun i ω ↦ (f i ω : ℂ)) μ = (jointCumulant S f μ : ℂ) := by
  rw [jointCumulantC_def, jointCumulant_eq_sum_finpartition]
  push_cast
  refine Finset.sum_congr rfl fun P _ ↦ ?_
  congr 1
  refine Finset.prod_congr rfl fun I _ ↦ ?_
  simp_rw [← Complex.ofReal_prod]
  exact integral_ofReal

private lemma integrable_finset_prod_of_ae_bdd {ι Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] {s : Finset ι} {g : ι → Ω → ℂ}
    (hg_meas : ∀ j ∈ s, AEStronglyMeasurable (g j) μ)
    {M : ℝ} (hM : ∀ j ∈ s, ∀ᵐ ω ∂μ, ‖g j ω‖ ≤ M)
    {κ : Type*} (I : Finset κ) (f : κ → ι) (hf : ∀ r ∈ I, f r ∈ s) :
    Integrable (fun ω ↦ ∏ r ∈ I, g (f r) ω) μ := by
  refine Integrable.of_bound
    (Finset.aestronglyMeasurable_fun_prod I fun r hr ↦ hg_meas (f r) (hf r hr))
    ((max M 0) ^ #I) ?_
  have hae : ∀ᵐ ω ∂μ, ∀ r ∈ I, ‖g (f r) ω‖ ≤ max M 0 :=
    (ae_ball_iff I.countable_toSet).mpr fun r hr ↦
      (hM (f r) (hf r hr)).mono fun ω hω ↦ hω.trans (le_max_left M 0)
  filter_upwards [hae] with ω hω
  rw [norm_prod]
  calc
    ∏ r ∈ I, ‖g (f r) ω‖ ≤ ∏ _r ∈ I, max M 0 := by
      gcongr with r hr
      exact hω r hr
    _ = (max M 0) ^ #I := by simp

private lemma prod_parts_sum_piFinset {ι : Type*} {n : ℕ}
    (P : Finpartition (Finset.univ : Finset (Fin n))) (s : Finset ι)
    (F : (I : P.parts) → (I.val → ι) → ℂ) :
    ∏ I : P.parts, ∑ f ∈ Fintype.piFinset (fun _ : I.val ↦ s), F I f =
      ∑ k ∈ Fintype.piFinset (fun _ : Fin n ↦ s), ∏ I : P.parts, F I (fun r ↦ k r.val) := by
  rw [Finset.prod_univ_sum]
  let eIdx : ((I : P.parts) × I.val) ≃ Fin n :=
    P.equivSigmaParts.symm.trans (Equiv.subtypeUnivEquiv Finset.mem_univ)
  have hidx (f : ∀ I : P.parts, I.val → ι) (I : P.parts) (r : I.val) :
      f (eIdx.symm r.val).1 (eIdx.symm r.val).2 = f I r :=
    congrArg (fun x : (I : P.parts) × I.val ↦ f x.1 x.2) (eIdx.symm_apply_apply ⟨I, r⟩)
  refine Finset.sum_bij (fun f _ r ↦ f (eIdx.symm r).1 (eIdx.symm r).2) ?_ ?_ ?_ ?_
  · intro f hf
    rw [Fintype.mem_piFinset] at hf ⊢
    intro r
    exact Fintype.mem_piFinset.mp (hf (eIdx.symm r).1) (eIdx.symm r).2
  · intro f₁ _ f₂ _ h
    funext I r
    have hr := congrFun h r.val
    simpa only [hidx] using hr
  · intro k hk
    refine ⟨fun I r ↦ k r.val, ?_, ?_⟩
    · rw [Fintype.mem_piFinset] at hk ⊢
      intro I
      rw [Fintype.mem_piFinset]
      intro r
      exact hk r.val
    · funext r
      exact congrArg k (eIdx.apply_symm_apply r)
  · intro f _
    refine Finset.prod_congr rfl fun I _ ↦ congrArg (F I) ?_
    funext r
    exact (hidx f I r).symm

/-- **Multilinear finite-sum expansion of classical cumulants**: on a probability space, if
$0 \in \mathrm{int}(\mathcal{D}_{X,\mu})$ and $(X : \mathbb{C}) = \sum_{j \in s} g_j$ almost
everywhere for a finite family of uniformly bounded almost-everywhere strongly measurable complex
random variables $(g_j)_{j \in s}$, then for every $n \ge 1$,
$\kappa_n(X; \mu) = \sum_{k : \mathrm{Fin}\,n \to s}
\kappa_{\mathbb{C}}(\mathrm{univ}; r \mapsto g_{k(r)}; \mu)$. -/
theorem cumulant_eq_sum_jointCumulantC {ι Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {s : Finset ι} {g : ι → Ω → ℂ} {X : Ω → ℝ}
    (hX : 0 ∈ interior (integrableExpSet X μ))
    (hg_meas : ∀ j ∈ s, AEStronglyMeasurable (g j) μ)
    (hg_bdd : ∃ M : ℝ, ∀ j ∈ s, ∀ᵐ ω ∂μ, ‖g j ω‖ ≤ M)
    (hsum : ∀ᵐ ω ∂μ, (X ω : ℂ) = ∑ j ∈ s, g j ω)
    {n : ℕ} (hn : 1 ≤ n) :
    (cumulant X n μ : ℂ) =
      ∑ k ∈ Fintype.piFinset (fun _ : Fin n ↦ s),
        jointCumulantC (Finset.univ : Finset (Fin n)) (fun r ↦ g (k r)) μ := by
  obtain ⟨M, hM⟩ := hg_bdd
  rw [cumulant_eq_sum_finpartition hX hn]
  push_cast
  have hblock (I : Finset (Fin n)) :
      (moment X #I μ : ℂ) =
        ∑ f ∈ Fintype.piFinset (fun _ : I ↦ s), ∫ ω, ∏ r : I, g (f r) ω ∂μ := by
    have hcast : ((∫ ω, (X ^ #I) ω ∂μ : ℝ) : ℂ) = ∫ ω, (((X ^ #I) ω : ℝ) : ℂ) ∂μ :=
      (integral_ofReal (𝕜 := ℂ) (μ := μ) (f := fun ω ↦ (X ^ #I) ω)).symm
    rw [moment_def, hcast]
    have hae : (fun ω ↦ (((X ^ #I) ω : ℝ) : ℂ)) =ᵐ[μ]
        fun ω ↦ ∑ f ∈ Fintype.piFinset (fun _ : I ↦ s), ∏ r : I, g (f r) ω := by
      filter_upwards [hsum] with ω hω
      rw [Pi.pow_apply, Complex.ofReal_pow, hω, ← Finset.prod_const,
        ← Finset.prod_coe_sort I (fun _ ↦ ∑ j ∈ s, g j ω), Finset.prod_univ_sum]
    rw [integral_congr_ae hae, integral_finsetSum]
    intro f hf
    have hmem : ∀ r ∈ (Finset.univ : Finset I), f r ∈ s := fun r _ ↦
      Fintype.mem_piFinset.mp hf r
    exact integrable_finset_prod_of_ae_bdd hg_meas hM Finset.univ f hmem
  have hP (P : Finpartition (Finset.univ : Finset (Fin n))) :
      ∏ I ∈ P.parts, (moment X #I μ : ℂ) =
        ∑ k ∈ Fintype.piFinset (fun _ : Fin n ↦ s),
          ∏ I ∈ P.parts, ∫ ω, ∏ i ∈ I, g (k i) ω ∂μ := by
    rw [← Finset.prod_coe_sort P.parts (fun I ↦ (moment X #I μ : ℂ)),
      Finset.prod_congr rfl fun I _ ↦ hblock I.val,
      prod_parts_sum_piFinset P s (fun I f ↦ ∫ ω, ∏ r : I.val, g (f r) ω ∂μ)]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← Finset.prod_coe_sort P.parts (fun I ↦ ∫ ω, ∏ i ∈ I, g (k i) ω ∂μ)]
    refine Finset.prod_congr rfl fun I _ ↦ integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
    exact Finset.prod_coe_sort I.val (fun i ↦ g (k i) ω)
  calc
    ∑ P : Finpartition (Finset.univ : Finset (Fin n)),
        (-1 : ℂ) ^ (#P.parts - 1) * ((#P.parts - 1).factorial : ℂ) *
          ∏ I ∈ P.parts, (moment X #I μ : ℂ)
      = ∑ P : Finpartition (Finset.univ : Finset (Fin n)),
          ∑ k ∈ Fintype.piFinset (fun _ : Fin n ↦ s),
            (-1 : ℂ) ^ (#P.parts - 1) * ((#P.parts - 1).factorial : ℂ) *
              ∏ I ∈ P.parts, ∫ ω, ∏ i ∈ I, g (k i) ω ∂μ := by
        refine Finset.sum_congr rfl fun P _ ↦ ?_
        rw [hP P, Finset.mul_sum]
    _ = ∑ k ∈ Fintype.piFinset (fun _ : Fin n ↦ s),
          jointCumulantC (Finset.univ : Finset (Fin n)) (fun r ↦ g (k r)) μ := by
        rw [Finset.sum_comm]
        rfl

end ComplexJointCumulant

/-! ### Higher-order cumulant–moment identities and odd-cumulant vanishing -/

section HigherOrderCumulants

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {X : Ω → ℝ}

/-- **Odd-cumulant vanishing**: on a probability space, if $0 \in \mathrm{int}(\mathcal{D}_{X,\mu})$
and every odd raw moment of $X$ vanishes, then every odd classical cumulant of $X$ vanishes. -/
theorem cumulant_odd_eq_zero_of_moment_odd_eq_zero
    (hX : 0 ∈ interior (integrableExpSet X μ))
    (hodd : ∀ k, Odd k → moment X k μ = 0) :
    ∀ k, Odd k → cumulant X k μ = 0 := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind n ih =>
    intro hn
    obtain ⟨m, rfl⟩ := hn
    have hrec := moment_succ_eq_sum_moment_mul_cumulant hX (2 * m)
    rw [hodd (2 * m + 1) ⟨m, rfl⟩, Finset.sum_range_succ] at hrec
    have hsum :
        ∑ k ∈ Finset.range (2 * m),
            ((2 * m).choose k : ℝ) * moment X (2 * m - k) μ * cumulant X (k + 1) μ = 0 := by
      refine Finset.sum_eq_zero fun k hk ↦ ?_
      have hkm : k < 2 * m := Finset.mem_range.mp hk
      rcases Nat.even_or_odd k with hk_even | hk_odd
      · have hk1_odd : Odd (k + 1) := hk_even.add_one
        rw [ih (k + 1) (by omega) hk1_odd, mul_zero]
      · have hsub_odd : Odd (2 * m - k) := by
          obtain ⟨j, rfl⟩ := hk_odd
          refine ⟨m - j - 1, ?_⟩
          omega
        rw [hodd (2 * m - k) hsub_odd, mul_zero, zero_mul]
    have hm0 : moment X 0 μ = 1 := by simp [moment_def]
    simp only [hsum, zero_add, Nat.choose_self, Nat.cast_one, tsub_self, one_mul, hm0] at hrec
    exact hrec.symm

/-- **Fourth cumulant under zero mean**: if $0 \in \mathrm{int}(\mathcal{D}_{X,\mu})$ and
$m_1(X; \mu) = 0$, then $\kappa_4(X; \mu) = m_4(X; \mu) - 3 m_2(X; \mu)^2$. -/
theorem cumulant_four_eq_moment_of_mean_zero
    (hX : 0 ∈ interior (integrableExpSet X μ)) (hm1 : moment X 1 μ = 0) :
    cumulant X 4 μ = moment X 4 μ - 3 * moment X 2 μ ^ 2 := by
  have hk1 : cumulant X 1 μ = 0 := by rw [cumulant_one_eq_moment hX, hm1]
  have hk2 : cumulant X 2 μ = moment X 2 μ := by rw [cumulant_two_eq_moment hX, hm1]; ring
  have hm0 : moment X 0 μ = 1 := by simp [moment_def]
  have hrec := moment_succ_eq_sum_moment_mul_cumulant hX 3
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_one] at hrec
  have hc31 : (Nat.choose 3 1 : ℝ) = 3 := by norm_num
  have hc32 : (Nat.choose 3 2 : ℝ) = 3 := by norm_num
  simp only [Nat.choose_zero_right, Nat.cast_one, Nat.sub_zero, one_mul, hc31, hc32,
    Nat.choose_self, tsub_self, show 3 - 1 = 2 from rfl, show 3 - 2 = 1 from rfl,
    hm0, hm1, hk1, hk2, mul_zero, zero_mul, zero_add] at hrec
  linarith

/-- **Fifth cumulant under zero mean**: if $0 \in \mathrm{int}(\mathcal{D}_{X,\mu})$ and
$m_1(X; \mu) = 0$, then $\kappa_5(X; \mu) = m_5(X; \mu) - 10 m_3(X; \mu) m_2(X; \mu)$. -/
theorem cumulant_five_eq_moment_of_mean_zero
    (hX : 0 ∈ interior (integrableExpSet X μ)) (hm1 : moment X 1 μ = 0) :
    cumulant X 5 μ = moment X 5 μ - 10 * moment X 3 μ * moment X 2 μ := by
  have hk1 : cumulant X 1 μ = 0 := by rw [cumulant_one_eq_moment hX, hm1]
  have hk2 : cumulant X 2 μ = moment X 2 μ := by rw [cumulant_two_eq_moment hX, hm1]; ring
  have hk3 : cumulant X 3 μ = moment X 3 μ := by rw [cumulant_three_eq_moment hX, hm1]; ring
  have hm0 : moment X 0 μ = 1 := by simp [moment_def]
  have hrec := moment_succ_eq_sum_moment_mul_cumulant hX 4
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_one] at hrec
  have hc41 : (Nat.choose 4 1 : ℝ) = 4 := by norm_num
  have hc42 : (Nat.choose 4 2 : ℝ) = 6 := by
    rw [show Nat.choose 4 2 = 6 by decide]; norm_num
  have hc43 : (Nat.choose 4 3 : ℝ) = 4 := by
    rw [show Nat.choose 4 3 = 4 by decide]; norm_num
  simp only [Nat.choose_zero_right, Nat.cast_one, Nat.sub_zero, one_mul, hc41, hc42, hc43,
    Nat.choose_self, tsub_self, show 4 - 1 = 3 from rfl, show 4 - 2 = 2 from rfl,
    show 4 - 3 = 1 from rfl, hm0, hm1, hk1, hk2, hk3, mul_zero, zero_mul, zero_add] at hrec
  linarith

/-- **Sixth cumulant when odd moments through order $5$ vanish**: if
$0 \in \mathrm{int}(\mathcal{D}_{X,\mu})$ and $m_1(X; \mu) = m_3(X; \mu) = m_5(X; \mu) = 0$, then
$\kappa_6(X; \mu) = m_6(X; \mu) - 15 m_4(X; \mu) m_2(X; \mu) + 30 m_2(X; \mu)^3$. -/
theorem cumulant_six_eq_moment_of_odd_zero
    (hX : 0 ∈ interior (integrableExpSet X μ))
    (hm1 : moment X 1 μ = 0) (hm3 : moment X 3 μ = 0) (hm5 : moment X 5 μ = 0) :
    cumulant X 6 μ =
      moment X 6 μ - 15 * moment X 4 μ * moment X 2 μ + 30 * moment X 2 μ ^ 3 := by
  have hk1 : cumulant X 1 μ = 0 := by rw [cumulant_one_eq_moment hX, hm1]
  have hk2 : cumulant X 2 μ = moment X 2 μ := by rw [cumulant_two_eq_moment hX, hm1]; ring
  have hk3 : cumulant X 3 μ = 0 := by rw [cumulant_three_eq_moment hX, hm1, hm3]; ring
  have hk4 : cumulant X 4 μ = moment X 4 μ - 3 * moment X 2 μ ^ 2 :=
    cumulant_four_eq_moment_of_mean_zero hX hm1
  have hk5 : cumulant X 5 μ = 0 := by
    rw [cumulant_five_eq_moment_of_mean_zero hX hm1, hm3, hm5]; ring
  have hm0 : moment X 0 μ = 1 := by simp [moment_def]
  have hrec := moment_succ_eq_sum_moment_mul_cumulant hX 5
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one] at hrec
  have hc51 : (Nat.choose 5 1 : ℝ) = 5 := by norm_num
  have hc52 : (Nat.choose 5 2 : ℝ) = 10 := by
    rw [show Nat.choose 5 2 = 10 by decide]; norm_num
  have hc53 : (Nat.choose 5 3 : ℝ) = 10 := by
    rw [show Nat.choose 5 3 = 10 by decide]; norm_num
  have hc54 : (Nat.choose 5 4 : ℝ) = 5 := by
    rw [show Nat.choose 5 4 = 5 by decide]; norm_num
  simp only [Nat.choose_zero_right, Nat.cast_one, Nat.sub_zero, one_mul, hc51, hc52, hc53, hc54,
    Nat.choose_self, tsub_self, show 5 - 1 = 4 from rfl, show 5 - 2 = 3 from rfl,
    show 5 - 3 = 2 from rfl, show 5 - 4 = 1 from rfl,
    hm0, hm1, hm3, hm5, hk1, hk2, hk3, hk4, hk5, mul_zero, zero_add] at hrec
  linarith

end HigherOrderCumulants

/-! ### Nontrivial Rademacher witnesses -/

section Witnesses

/-- The sixth classical cumulant of the symmetric Rademacher law equals $16$. -/
theorem cumulant_id_rademacherMeasure_six :
    cumulant id 6 rademacherMeasure = 16 := by
  have hm (n : ℕ) : moment id n rademacherMeasure = if Even n then 1 else 0 := by
    simp [moment_def]
  rw [cumulant_six_eq_moment_of_odd_zero zero_mem_interior_integrableExpSet_rademacherMeasure
    (by simp [hm]) (by rw [hm, ite_eq_right (by decide)]) (by rw [hm, ite_eq_right (by decide)])]
  simp only [hm, show Even 6 by decide, show Even 4 by decide, show Even 2 by decide, ↓reduceIte]
  norm_num

/-- Non-vacuity witness connecting the analytic and combinatorial fourth cumulants of the
symmetric Rademacher law: $\kappa_4(\mathrm{id}; \rho) = -2$. -/
theorem cumulant_eq_diagCumulant_rademacherMeasure_four :
    cumulant id 4 rademacherMeasure = diagCumulant 4 id rademacherMeasure ∧
      diagCumulant 4 id rademacherMeasure = -2 :=
  ⟨cumulant_eq_diagCumulant zero_mem_interior_integrableExpSet_rademacherMeasure (by decide),
    diagCumulant_four_id_rademacherMeasure⟩

end Witnesses

end PaperLib.ProbabilityTheory
