module

public import PaperLib.NumberTheory.Equidistribution.Polynomial
public import PaperLib.Probability.Exchangeability.AsymptoticDensity

import PaperLib.NumberTheory.Equidistribution.Discrepancy
import PaperLib.NumberTheory.LSeries.LambertSeries.Basic

/-!
# Asymptotic Natural Density on Finite Unions of Intervals and Integer Polynomials

This module bridges equidistribution modulo one (`Real.IsEquidistributedModOne`) with zero-based
asymptotic natural density (`ProbabilityTheory.HasAsymptoticDensity` and
`ProbabilityTheory.setAsymptoticDensity`) and one-dimensional Lebesgue measure
(`MeasureTheory.volume`) on single intervals and finite unions of order-connected subsets of
$[0, 1]$ and $(0, 1)$, and specializes the resulting measure-density formulas to irrational scalar
multiples of nonconstant integer polynomials:

- Single-interval and singleton asymptotic natural density for any sequence $s : \mathbb{N} \to
  \mathbb{R}$ equidistributed modulo one across closed, open, and half-open intervals as well as
  general `Set.OrdConnected` subsets $I \subseteq [0, 1]$.
- Finite-union asymptotic natural density $\lambda\bigl(\bigcup_{I \in S} I\bigr)$ via strong
  induction on $|S|$ and modular additivity of empirical densities and Lebesgue measure, with
  $(0, 1)$, indexed `Finset` / `Finite`, positive-index ($0 < n$), `ENNReal.toReal`, and
  `ProbabilityTheory.setAsymptoticDensity` specializations.
- Weyl--Lawton well-distribution and equidistribution modulo one for $n \mapsto \rho f(n)$ ($f \in
  \mathbb{Z}[X]$, $\deg f \ge 1$, $\rho \in \mathbb{R}$), finite-interval-union asymptotic natural
  density corollaries, and a degree-sharpness counterexample at $f = 1$, $\rho = \sqrt{2}$, and
  $J = (0, 1 / 2)$.

## Main declarations

- `Real.IsEquidistributedModOne.hasAsymptoticDensity_singleton`,
  `Real.IsEquidistributedModOne.hasAsymptoticDensity_Icc`,
  `Real.IsEquidistributedModOne.hasAsymptoticDensity_Ioo`,
  `Real.IsEquidistributedModOne.hasAsymptoticDensity_Ico`,
  `Real.IsEquidistributedModOne.hasAsymptoticDensity_Ioc`,
  `Real.IsEquidistributedModOne.hasAsymptoticDensity_of_ordConnected`: singleton, endpoint-interval,
  and general order-connected interval asymptotic densities.
- `Real.IsEquidistributedModOne.hasAsymptoticDensity_biUnion_ordConnected`,
  `Real.IsEquidistributedModOne.hasAsymptoticDensity_biUnion_ordConnected_Ioo`,
  `Real.IsEquidistributedModOne.hasAsymptoticDensity_finset_biUnion_ordConnected`,
  `Real.IsEquidistributedModOne.hasAsymptoticDensity_iUnion_ordConnected`,
  `Real.IsEquidistributedModOne.hasAsymptoticDensity_iUnion_ordConnected_Ioo`,
  `Real.IsEquidistributedModOne.hasAsymptoticDensity_pos_biUnion_ordConnected`,
  `Real.IsEquidistributedModOne.hasAsymptoticDensity_pos_iUnion_ordConnected`,
  `Real.IsEquidistributedModOne.setAsymptoticDensity_biUnion_ordConnected`,
  `Real.IsEquidistributedModOne.setAsymptoticDensity_iUnion_ordConnected`: finite-union Lebesgue
  density formulas.
- `Real.isWellDistributedModOne_mul_intPolynomial_eval`,
  `Real.isEquidistributedModOne_mul_intPolynomial_eval`,
  `Real.isWellDistributedModOne_mul_intPolynomial_eval_iff`,
  `Real.isEquidistributedModOne_mul_intPolynomial_eval_iff`,
  `Real.hasAsymptoticDensity_fract_mul_intPolynomial_eval_biUnion`,
  `Real.hasAsymptoticDensity_fract_mul_intPolynomial_eval_biUnion_Ioo`,
  `Real.hasAsymptoticDensity_fract_mul_intPolynomial_eval_finset_biUnion`,
  `Real.hasAsymptoticDensity_fract_mul_intPolynomial_eval_iUnion`,
  `Real.hasAsymptoticDensity_fract_mul_intPolynomial_eval_iUnion_Ioo`,
  `Real.hasAsymptoticDensity_pos_fract_mul_intPolynomial_eval_biUnion`,
  `Real.hasAsymptoticDensity_pos_fract_mul_intPolynomial_eval_biUnion_Ioo`,
  `Real.hasAsymptoticDensity_pos_fract_mul_intPolynomial_eval_iUnion`,
  `Real.hasAsymptoticDensity_pos_fract_mul_intPolynomial_eval_iUnion_Ioo`,
  `Real.hasAsymptoticDensity_fract_mul_intPolynomial_eval_biUnion_toReal`,
  `Real.hasAsymptoticDensity_fract_mul_intPolynomial_eval_iUnion_toReal`,
  `Real.hasAsymptoticDensity_pos_fract_mul_intPolynomial_eval_biUnion_toReal`,
  `Real.hasAsymptoticDensity_pos_fract_mul_intPolynomial_eval_iUnion_toReal`,
  `Real.setAsymptoticDensity_fract_mul_intPolynomial_eval_biUnion`,
  `Real.setAsymptoticDensity_fract_mul_intPolynomial_eval_iUnion`,
  `Real.not_hasAsymptoticDensity_fract_mul_const_intPolynomial`: integer-polynomial Weyl--Lawton
  theorems, interval-union density specializations, and degree sharpness.

## References

* Yuchen Ding, Huixi Li, Zihan Zhang, *Note on a conjecture of Sárközy on special sequences*,
  arXiv:2509.25025 (2025) (source licensed under CC BY 4.0).
-/

public section

namespace Real

/-! ### Internal counting, squeeze, and modular-additivity helpers -/

private lemma hasAsymptoticDensity_of_tendsto_card_filter_Icc {P : ℕ → Prop} [DecidablePred P]
    {d : ℝ} (h : Filter.Tendsto
      (fun N : ℕ ↦ (((Finset.Icc 1 N).filter P).card : ℝ) / (N : ℝ))
      Filter.atTop (nhds d)) :
    ProbabilityTheory.HasAsymptoticDensity {n : ℕ | P n} d := by
  rw [PaperLib.ProbabilityTheory.hasAsymptoticDensity_iff_tendsto_prefixCardIcc]
  refine h.congr fun N ↦ ?_
  rw [Dynamics.prefixCardIcc_eq_card_filter]
  rfl

private lemma hasAsymptoticDensity_of_subset_squeeze {A B C : Set ℕ} {d : ℝ}
    (hA : ProbabilityTheory.HasAsymptoticDensity A d)
    (hC : ProbabilityTheory.HasAsymptoticDensity C d)
    (hAB : A ⊆ B) (hBC : B ⊆ C) :
    ProbabilityTheory.HasAsymptoticDensity B d := by
  rw [ProbabilityTheory.hasAsymptoticDensity_iff] at hA hC ⊢
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le hA hC
    (ProbabilityTheory.natInitialDensity_mono_set hAB)
    (ProbabilityTheory.natInitialDensity_mono_set hBC)

private lemma natInitialDensity_union_add_inter (A B : Set ℕ) (n : ℕ) :
    ProbabilityTheory.natInitialDensity (A ∪ B) n +
      ProbabilityTheory.natInitialDensity (A ∩ B) n =
      ProbabilityTheory.natInitialDensity A n +
        ProbabilityTheory.natInitialDensity B n := by
  have hu : ProbabilityTheory.natInitialDensity (A ∪ B) n =
      ProbabilityTheory.natInitialDensity A n +
        ProbabilityTheory.natInitialDensity (B \ A) n := by
    rw [← ProbabilityTheory.natInitialDensity_union_disjoint disjoint_sdiff_self_right,
      Set.union_sdiff_self]
  have hb : ProbabilityTheory.natInitialDensity B n =
      ProbabilityTheory.natInitialDensity (A ∩ B) n +
        ProbabilityTheory.natInitialDensity (B \ A) n := by
    have hdisj : Disjoint (A ∩ B) (B \ A) :=
      Disjoint.mono_left Set.inter_subset_left disjoint_sdiff_self_right
    have heq : A ∩ B ∪ B \ A = B := by
      rw [Set.inter_comm, Set.inter_union_sdiff]
    rw [← ProbabilityTheory.natInitialDensity_union_disjoint hdisj, heq]
  linarith

private lemma hasAsymptoticDensity_union_of_inter {A B : Set ℕ} {dA dB dAB : ℝ}
    (hA : ProbabilityTheory.HasAsymptoticDensity A dA)
    (hB : ProbabilityTheory.HasAsymptoticDensity B dB)
    (hAB : ProbabilityTheory.HasAsymptoticDensity (A ∩ B) dAB) :
    ProbabilityTheory.HasAsymptoticDensity (A ∪ B) (dA + dB - dAB) := by
  rw [ProbabilityTheory.hasAsymptoticDensity_iff] at hA hB hAB ⊢
  refine ((hA.add hB).sub hAB).congr fun n ↦ ?_
  linarith [natInitialDensity_union_add_inter A B n]

private lemma hasAsymptoticDensity_pos_iff {P : ℕ → Prop} {d : ℝ} :
    ProbabilityTheory.HasAsymptoticDensity {n : ℕ | 0 < n ∧ P n} d ↔
      ProbabilityTheory.HasAsymptoticDensity {n : ℕ | P n} d := by
  rw [PaperLib.ProbabilityTheory.hasAsymptoticDensity_iff_tendsto_prefixCardIcc,
    PaperLib.ProbabilityTheory.hasAsymptoticDensity_iff_tendsto_prefixCardIcc]
  have heq : ∀ N : ℕ, Dynamics.prefixCardIcc {n : ℕ | 0 < n ∧ P n} N =
      Dynamics.prefixCardIcc {n : ℕ | P n} N := fun N ↦ by
    rw [Dynamics.prefixCardIcc_def, Dynamics.prefixCardIcc_def]
    congr 1
    ext k
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_Icc]
    exact ⟨fun ⟨⟨_, hkP⟩, hk1, hkN⟩ ↦ ⟨hkP, hk1, hkN⟩,
      fun ⟨hkP, hk1, hkN⟩ ↦ ⟨⟨Nat.lt_of_lt_of_le Nat.zero_lt_one hk1, hkP⟩, hk1, hkN⟩⟩
  simp_rw [heq]

private lemma volume_ne_top_of_subset_Icc_zero_one {E : Set ℝ}
    (hsub : E ⊆ Set.Icc (0 : ℝ) 1) : MeasureTheory.volume E ≠ ⊤ := by
  refine MeasureTheory.measure_ne_top_of_subset hsub ?_
  rw [Real.volume_Icc]
  exact ENNReal.ofReal_ne_top

/-! ### Single-interval asymptotic natural density for equidistributed sequences -/

/-- If $s : \mathbb{N} \to \mathbb{R}$ is equidistributed modulo $1$, then for every $c \in
\mathbb{R}$ the singleton visit set $\{n \in \mathbb{N} \mid \{s_n\} = c\}$ has asymptotic natural
density $0$. -/
theorem IsEquidistributedModOne.hasAsymptoticDensity_singleton {s : ℕ → ℝ}
    (hs : IsEquidistributedModOne s) (c : ℝ) :
    ProbabilityTheory.HasAsymptoticDensity {n : ℕ | Int.fract (s n) = c} 0 :=
  hasAsymptoticDensity_of_tendsto_card_filter_Icc (hs.tendsto_card_fract_eq_zero c)

/-- If $s : \mathbb{N} \to \mathbb{R}$ is equidistributed modulo $1$ and $0 \le a \le b \le 1$,
then $\{n \in \mathbb{N} \mid \{s_n\} \in [a, b]\}$ has asymptotic natural density $b - a$. -/
theorem IsEquidistributedModOne.hasAsymptoticDensity_Icc {s : ℕ → ℝ}
    (hs : IsEquidistributedModOne s) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    ProbabilityTheory.HasAsymptoticDensity {n : ℕ | Int.fract (s n) ∈ Set.Icc a b} (b - a) := by
  rcases eq_or_lt_of_le hab with rfl | hlt
  · simpa only [Set.Icc_self, Set.mem_singleton_iff, sub_self] using
      hs.hasAsymptoticDensity_singleton a
  · simp_rw [Set.mem_Icc]
    exact hasAsymptoticDensity_of_tendsto_card_filter_Icc
      ((isEquidistributedModOne_iff s).mp hs a b ha hlt hb)

/-- If $s : \mathbb{N} \to \mathbb{R}$ is equidistributed modulo $1$ and $0 \le a \le b \le 1$,
then $\{n \in \mathbb{N} \mid \{s_n\} \in (a, b)\}$ has asymptotic natural density $b - a$. -/
theorem IsEquidistributedModOne.hasAsymptoticDensity_Ioo {s : ℕ → ℝ}
    (hs : IsEquidistributedModOne s) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    ProbabilityTheory.HasAsymptoticDensity {n : ℕ | Int.fract (s n) ∈ Set.Ioo a b} (b - a) := by
  rcases eq_or_lt_of_le hab with rfl | hlt
  · simpa only [Set.Ioo_self, Set.mem_empty_iff_false, Set.ofPred_false, sub_self] using
      ProbabilityTheory.hasAsymptoticDensity_empty
  · simp_rw [Set.mem_Ioo]
    exact hasAsymptoticDensity_of_tendsto_card_filter_Icc
      ((isEquidistributedModOne_iff_Ioo s).mp hs a b ha hlt hb)

/-- If $s : \mathbb{N} \to \mathbb{R}$ is equidistributed modulo $1$ and $0 \le a \le b \le 1$,
then $\{n \in \mathbb{N} \mid \{s_n\} \in [a, b)\}$ has asymptotic natural density $b - a$. -/
theorem IsEquidistributedModOne.hasAsymptoticDensity_Ico {s : ℕ → ℝ}
    (hs : IsEquidistributedModOne s) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    ProbabilityTheory.HasAsymptoticDensity {n : ℕ | Int.fract (s n) ∈ Set.Ico a b} (b - a) :=
  hasAsymptoticDensity_of_subset_squeeze
    (hs.hasAsymptoticDensity_Ioo ha hab hb) (hs.hasAsymptoticDensity_Icc ha hab hb)
    (fun _ hn ↦ Set.Ioo_subset_Ico_self hn) (fun _ hn ↦ Set.Ico_subset_Icc_self hn)

/-- If $s : \mathbb{N} \to \mathbb{R}$ is equidistributed modulo $1$ and $0 \le a \le b \le 1$,
then $\{n \in \mathbb{N} \mid \{s_n\} \in (a, b]\}$ has asymptotic natural density $b - a$. -/
theorem IsEquidistributedModOne.hasAsymptoticDensity_Ioc {s : ℕ → ℝ}
    (hs : IsEquidistributedModOne s) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    ProbabilityTheory.HasAsymptoticDensity {n : ℕ | Int.fract (s n) ∈ Set.Ioc a b} (b - a) :=
  hasAsymptoticDensity_of_subset_squeeze
    (hs.hasAsymptoticDensity_Ioo ha hab hb) (hs.hasAsymptoticDensity_Icc ha hab hb)
    (fun _ hn ↦ Set.Ioo_subset_Ioc_self hn) (fun _ hn ↦ Set.Ioc_subset_Icc_self hn)

/-- If $s : \mathbb{N} \to \mathbb{R}$ is equidistributed modulo $1$ and $I \subseteq [0, 1]$ is
order-connected, then $\{n \in \mathbb{N} \mid \{s_n\} \in I\}$ has asymptotic natural density equal
to the Lebesgue measure `MeasureTheory.volume.real I`. -/
theorem IsEquidistributedModOne.hasAsymptoticDensity_of_ordConnected {s : ℕ → ℝ}
    (hs : IsEquidistributedModOne s) {I : Set ℝ} (hI : I.OrdConnected)
    (hsub : I ⊆ Set.Icc (0 : ℝ) 1) :
    ProbabilityTheory.HasAsymptoticDensity {n : ℕ | Int.fract (s n) ∈ I}
      (MeasureTheory.volume.real I) := by
  rcases I.eq_empty_or_nonempty with rfl | hne
  · simpa only [Set.mem_empty_iff_false, Set.ofPred_false, MeasureTheory.measureReal_empty] using
      ProbabilityTheory.hasAsymptoticDensity_empty
  · obtain ⟨x₀, hx₀⟩ := hne
    have hbdd_lo : BddBelow I := ⟨0, fun x hx ↦ (hsub hx).1⟩
    have hbdd_hi : BddAbove I := ⟨1, fun x hx ↦ (hsub hx).2⟩
    set a : ℝ := sInf I
    set b : ℝ := sSup I
    have ha : 0 ≤ a := le_csInf ⟨x₀, hx₀⟩ fun x hx ↦ (hsub hx).1
    have hab : a ≤ b := (csInf_le hbdd_lo hx₀).trans (le_csSup hbdd_hi hx₀)
    have hb : b ≤ 1 := csSup_le ⟨x₀, hx₀⟩ fun x hx ↦ (hsub hx).2
    have hIoo_sub : Set.Ioo a b ⊆ I := fun x ⟨hax, hxb⟩ ↦ by
      obtain ⟨u, huI, hux⟩ := exists_lt_of_csInf_lt ⟨x₀, hx₀⟩ hax
      obtain ⟨v, hvI, hxv⟩ := exists_lt_of_lt_csSup ⟨x₀, hx₀⟩ hxb
      exact hI.out huI hvI ⟨hux.le, hxv.le⟩
    have hI_sub : I ⊆ Set.Icc a b := fun x hx ↦ ⟨csInf_le hbdd_lo hx, le_csSup hbdd_hi hx⟩
    have hvol : MeasureTheory.volume.real I = b - a := by
      have hfin_Icc : MeasureTheory.volume (Set.Icc a b) ≠ ⊤ := by
        rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top
      have hfin_I : MeasureTheory.volume I ≠ ⊤ := volume_ne_top_of_subset_Icc_zero_one hsub
      have hle1 : b - a ≤ MeasureTheory.volume.real I := by
        rw [← Real.volume_real_Ioo_of_le hab]
        exact MeasureTheory.measureReal_mono hIoo_sub hfin_I
      have hle2 : MeasureTheory.volume.real I ≤ b - a := by
        rw [← Real.volume_real_Icc_of_le hab]
        exact MeasureTheory.measureReal_mono hI_sub hfin_Icc
      exact le_antisymm hle2 hle1
    rw [hvol]
    exact hasAsymptoticDensity_of_subset_squeeze
      (hs.hasAsymptoticDensity_Ioo ha hab hb) (hs.hasAsymptoticDensity_Icc ha hab hb)
      (fun _ hn ↦ hIoo_sub hn) (fun _ hn ↦ hI_sub hn)

/-! ### Finite unions of intervals in `[0, 1]` and `(0, 1)` -/

/-- If $s : \mathbb{N} \to \mathbb{R}$ is equidistributed modulo $1$ and $S$ is a finite collection
of order-connected subsets of $[0, 1]$, then $\{n \in \mathbb{N} \mid \{s_n\} \in \bigcup_{I \in S}
I\}$ has asymptotic natural density equal to `MeasureTheory.volume.real (⋃ I ∈ S, I)`. -/
theorem IsEquidistributedModOne.hasAsymptoticDensity_biUnion_ordConnected {s : ℕ → ℝ}
    (hs : IsEquidistributedModOne s) {S : Finset (Set ℝ)}
    (hS : ∀ I ∈ S, I.OrdConnected ∧ I ⊆ Set.Icc (0 : ℝ) 1) :
    ProbabilityTheory.HasAsymptoticDensity {n : ℕ | Int.fract (s n) ∈ ⋃ I ∈ S, I}
      (MeasureTheory.volume.real (⋃ I ∈ S, I)) := by
  classical
  suffices hmain : ∀ k : ℕ, ∀ T : Finset (Set ℝ), T.card = k →
      (∀ I ∈ T, I.OrdConnected ∧ I ⊆ Set.Icc (0 : ℝ) 1) →
      ProbabilityTheory.HasAsymptoticDensity {n : ℕ | Int.fract (s n) ∈ ⋃ I ∈ T, I}
        (MeasureTheory.volume.real (⋃ I ∈ T, I)) from hmain S.card S rfl hS
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro T hcard hT
    rcases T.eq_empty_or_nonempty with rfl | hne
    · simpa only [Finset.notMem_empty, Set.iUnion_of_empty, Set.iUnion_empty,
        Set.mem_empty_iff_false, Set.ofPred_false, MeasureTheory.measureReal_empty] using
        ProbabilityTheory.hasAsymptoticDensity_empty
    · obtain ⟨J, hJT⟩ := hne
      set R : Finset (Set ℝ) := T.erase J
      set U : Set ℝ := ⋃ I ∈ R, I
      have hJ : J.OrdConnected ∧ J ⊆ Set.Icc (0 : ℝ) 1 := hT J hJT
      have hR : ∀ I ∈ R, I.OrdConnected ∧ I ⊆ Set.Icc (0 : ℝ) 1 :=
        fun I hI ↦ hT I (Finset.mem_of_mem_erase hI)
      have hR_lt : R.card < k := hcard ▸ Finset.card_erase_lt_of_mem hJT
      have hdens_J : ProbabilityTheory.HasAsymptoticDensity {n : ℕ | Int.fract (s n) ∈ J}
          (MeasureTheory.volume.real J) :=
        hs.hasAsymptoticDensity_of_ordConnected hJ.1 hJ.2
      have hdens_U : ProbabilityTheory.HasAsymptoticDensity {n : ℕ | Int.fract (s n) ∈ U}
          (MeasureTheory.volume.real U) :=
        ih R.card hR_lt R rfl hR
      set R' : Finset (Set ℝ) := R.image fun I ↦ J ∩ I
      have hR'_lt : R'.card < k := Finset.card_image_le.trans_lt hR_lt
      have hR' : ∀ K ∈ R', K.OrdConnected ∧ K ⊆ Set.Icc (0 : ℝ) 1 := by
        intro K hK
        rcases Finset.mem_image.mp hK with ⟨I, hIR, rfl⟩
        exact ⟨hJ.1.inter (hR I hIR).1, Set.inter_subset_left.trans hJ.2⟩
      have hR'_union : (⋃ K ∈ R', K) = J ∩ U := by
        dsimp only [R', U]
        rw [Finset.set_biUnion_finset_image, Set.inter_iUnion₂]
      have hdens_inter : ProbabilityTheory.HasAsymptoticDensity
          ({n : ℕ | Int.fract (s n) ∈ J} ∩ {n : ℕ | Int.fract (s n) ∈ U})
          (MeasureTheory.volume.real (J ∩ U)) := by
        have h1 := ih R'.card hR'_lt R' rfl hR'
        rw [hR'_union] at h1
        exact h1
      have hU_meas : MeasurableSet U :=
        R.measurableSet_biUnion fun I hI ↦ (hR I hI).1.measurableSet
      have hJ_fin : MeasureTheory.volume J ≠ ⊤ := volume_ne_top_of_subset_Icc_zero_one hJ.2
      have hU_fin : MeasureTheory.volume U ≠ ⊤ :=
        volume_ne_top_of_subset_Icc_zero_one (Set.iUnion₂_subset fun I hI ↦ (hR I hI).2)
      have hvol_union : MeasureTheory.volume.real J + MeasureTheory.volume.real U -
          MeasureTheory.volume.real (J ∩ U) = MeasureTheory.volume.real (J ∪ U) := by
        linarith [MeasureTheory.measureReal_union_add_inter hU_meas hJ_fin hU_fin]
      have hT_union : (⋃ I ∈ T, I) = J ∪ U := by
        conv_lhs => rw [← Finset.insert_erase hJT]
        exact Finset.set_biUnion_insert J R id
      have hset_union : {n : ℕ | Int.fract (s n) ∈ J ∪ U} =
          {n : ℕ | Int.fract (s n) ∈ J} ∪ {n : ℕ | Int.fract (s n) ∈ U} := rfl
      rw [hT_union, ← hvol_union, hset_union]
      exact hasAsymptoticDensity_union_of_inter hdens_J hdens_U hdens_inter

/-- Specialization of `Real.IsEquidistributedModOne.hasAsymptoticDensity_biUnion_ordConnected` to
finite collections of order-connected subsets of $(0, 1)$. -/
theorem IsEquidistributedModOne.hasAsymptoticDensity_biUnion_ordConnected_Ioo {s : ℕ → ℝ}
    (hs : IsEquidistributedModOne s) {S : Finset (Set ℝ)}
    (hS : ∀ I ∈ S, I.OrdConnected ∧ I ⊆ Set.Ioo (0 : ℝ) 1) :
    ProbabilityTheory.HasAsymptoticDensity {n : ℕ | Int.fract (s n) ∈ ⋃ I ∈ S, I}
      (MeasureTheory.volume.real (⋃ I ∈ S, I)) :=
  hs.hasAsymptoticDensity_biUnion_ordConnected fun I hI ↦
    ⟨(hS I hI).1, (hS I hI).2.trans Set.Ioo_subset_Icc_self⟩

/-- `Finset`-indexed finite-union Lebesgue density formula for an equidistributed sequence modulo
$1$ and a family $I : \iota \to \mathrm{Set}\,\mathbb{R}$ of order-connected subsets of $[0, 1]$. -/
theorem IsEquidistributedModOne.hasAsymptoticDensity_finset_biUnion_ordConnected {s : ℕ → ℝ}
    (hs : IsEquidistributedModOne s) {ι : Type*} (t : Finset ι) {I : ι → Set ℝ}
    (hI : ∀ i ∈ t, (I i).OrdConnected ∧ I i ⊆ Set.Icc (0 : ℝ) 1) :
    ProbabilityTheory.HasAsymptoticDensity {n : ℕ | Int.fract (s n) ∈ ⋃ i ∈ t, I i}
      (MeasureTheory.volume.real (⋃ i ∈ t, I i)) := by
  classical
  have h := hs.hasAsymptoticDensity_biUnion_ordConnected (S := t.image I) fun K hK ↦ by
    rcases Finset.mem_image.mp hK with ⟨i, hit, rfl⟩
    exact hI i hit
  rwa [Finset.set_biUnion_finset_image] at h

/-- Finite-indexed Lebesgue density formula for an equidistributed sequence modulo $1$ and a family
$I : \iota \to \mathrm{Set}\,\mathbb{R}$ of order-connected subsets of $[0, 1]$. -/
theorem IsEquidistributedModOne.hasAsymptoticDensity_iUnion_ordConnected {s : ℕ → ℝ}
    (hs : IsEquidistributedModOne s) {ι : Type*} [Finite ι] {I : ι → Set ℝ}
    (hI : ∀ i, (I i).OrdConnected ∧ I i ⊆ Set.Icc (0 : ℝ) 1) :
    ProbabilityTheory.HasAsymptoticDensity {n : ℕ | Int.fract (s n) ∈ ⋃ i, I i}
      (MeasureTheory.volume.real (⋃ i, I i)) := by
  let _ : Fintype ι := Fintype.ofFinite ι
  simpa only [Finset.mem_univ, Set.iUnion_true] using
    hs.hasAsymptoticDensity_finset_biUnion_ordConnected Finset.univ fun i _ ↦ hI i

/-- Finite-indexed Lebesgue density formula for an equidistributed sequence modulo $1$ and a family
$I : \iota \to \mathrm{Set}\,\mathbb{R}$ of order-connected subsets of $(0, 1)$. -/
theorem IsEquidistributedModOne.hasAsymptoticDensity_iUnion_ordConnected_Ioo {s : ℕ → ℝ}
    (hs : IsEquidistributedModOne s) {ι : Type*} [Finite ι] {I : ι → Set ℝ}
    (hI : ∀ i, (I i).OrdConnected ∧ I i ⊆ Set.Ioo (0 : ℝ) 1) :
    ProbabilityTheory.HasAsymptoticDensity {n : ℕ | Int.fract (s n) ∈ ⋃ i, I i}
      (MeasureTheory.volume.real (⋃ i, I i)) :=
  hs.hasAsymptoticDensity_iUnion_ordConnected fun i ↦
    ⟨(hI i).1, (hI i).2.trans Set.Ioo_subset_Icc_self⟩

/-- Positive-index ($0 < n$) variant of
`Real.IsEquidistributedModOne.hasAsymptoticDensity_biUnion_ordConnected`. -/
theorem IsEquidistributedModOne.hasAsymptoticDensity_pos_biUnion_ordConnected {s : ℕ → ℝ}
    (hs : IsEquidistributedModOne s) {S : Finset (Set ℝ)}
    (hS : ∀ I ∈ S, I.OrdConnected ∧ I ⊆ Set.Icc (0 : ℝ) 1) :
    ProbabilityTheory.HasAsymptoticDensity {n : ℕ | 0 < n ∧ Int.fract (s n) ∈ ⋃ I ∈ S, I}
      (MeasureTheory.volume.real (⋃ I ∈ S, I)) :=
  hasAsymptoticDensity_pos_iff.mpr (hs.hasAsymptoticDensity_biUnion_ordConnected hS)

/-- Positive-index ($0 < n$) variant of
`Real.IsEquidistributedModOne.hasAsymptoticDensity_iUnion_ordConnected`. -/
theorem IsEquidistributedModOne.hasAsymptoticDensity_pos_iUnion_ordConnected {s : ℕ → ℝ}
    (hs : IsEquidistributedModOne s) {ι : Type*} [Finite ι] {I : ι → Set ℝ}
    (hI : ∀ i, (I i).OrdConnected ∧ I i ⊆ Set.Icc (0 : ℝ) 1) :
    ProbabilityTheory.HasAsymptoticDensity {n : ℕ | 0 < n ∧ Int.fract (s n) ∈ ⋃ i, I i}
      (MeasureTheory.volume.real (⋃ i, I i)) :=
  hasAsymptoticDensity_pos_iff.mpr (hs.hasAsymptoticDensity_iUnion_ordConnected hI)

/-- Totalized asymptotic density formula for a finite union of order-connected subsets of $[0, 1]$
along an equidistributed sequence modulo $1$. -/
theorem IsEquidistributedModOne.setAsymptoticDensity_biUnion_ordConnected {s : ℕ → ℝ}
    (hs : IsEquidistributedModOne s) {S : Finset (Set ℝ)}
    (hS : ∀ I ∈ S, I.OrdConnected ∧ I ⊆ Set.Icc (0 : ℝ) 1) :
    ProbabilityTheory.setAsymptoticDensity {n : ℕ | Int.fract (s n) ∈ ⋃ I ∈ S, I} =
      MeasureTheory.volume.real (⋃ I ∈ S, I) :=
  (hs.hasAsymptoticDensity_biUnion_ordConnected hS).setAsymptoticDensity_eq

/-- Finite-indexed totalized asymptotic density formula for a finite union of order-connected
subsets of $[0, 1]$ along an equidistributed sequence modulo $1$. -/
theorem IsEquidistributedModOne.setAsymptoticDensity_iUnion_ordConnected {s : ℕ → ℝ}
    (hs : IsEquidistributedModOne s) {ι : Type*} [Finite ι] {I : ι → Set ℝ}
    (hI : ∀ i, (I i).OrdConnected ∧ I i ⊆ Set.Icc (0 : ℝ) 1) :
    ProbabilityTheory.setAsymptoticDensity {n : ℕ | Int.fract (s n) ∈ ⋃ i, I i} =
      MeasureTheory.volume.real (⋃ i, I i) :=
  (hs.hasAsymptoticDensity_iUnion_ordConnected hI).setAsymptoticDensity_eq

/-! ### Weyl's equidistribution theorem for integer polynomials and interval-union densities -/

private lemma eval_C_mul_map_intCast (f : Polynomial ℤ) (ρ : ℝ) (n : ℕ) :
    (Polynomial.C ρ * f.map (Int.castRingHom ℝ)).eval (n : ℝ) =
      ρ * (↑(f.eval (n : ℤ)) : ℝ) := by
  have hn : (n : ℝ) = Int.castRingHom ℝ (n : ℤ) := by simp
  rw [Polynomial.eval_mul, Polynomial.eval_C, hn, Polynomial.eval_map_apply, eq_intCast]

private lemma not_isEquidistributedModOne_mul_intPolynomial_of_not_irrational
    (f : Polynomial ℤ) {ρ : ℝ} (hρ : ¬ Irrational ρ) :
    ¬ IsEquidistributedModOne (fun n : ℕ ↦ ρ * (↑(f.eval (n : ℤ)) : ℝ)) := by
  set P : Polynomial ℝ := Polynomial.C ρ * f.map (Int.castRingHom ℝ)
  have heq : (fun n : ℕ ↦ ρ * (↑(f.eval (n : ℤ)) : ℝ)) = fun n : ℕ ↦ P.eval (n : ℝ) := by
    ext n; exact (eval_C_mul_map_intCast f ρ n).symm
  rw [heq, isEquidistributedModOne_polynomial_eval_iff]
  rintro ⟨l, _, hIrr⟩
  obtain ⟨q, rfl⟩ := exists_rat_of_not_irrational hρ
  dsimp only [P] at hIrr
  rw [Polynomial.coeff_C_mul, Polynomial.coeff_map, eq_intCast,
    show (q : ℝ) * (f.coeff l : ℝ) = ((q * (f.coeff l : ℚ) : ℚ) : ℝ) by push_cast; rfl] at hIrr
  exact hIrr ⟨q * (f.coeff l : ℚ), rfl⟩

/-- Weyl--Lawton well-distribution theorem for integer polynomials: if $f \in \mathbb{Z}[X]$ has
degree at least $1$ and $\rho \in \mathbb{R}$ is irrational, then $n \mapsto \rho f(n)$ is
well-distributed modulo $1$. -/
theorem isWellDistributedModOne_mul_intPolynomial_eval (f : Polynomial ℤ)
    (hf : 1 ≤ f.natDegree) {ρ : ℝ} (hρ : Irrational ρ) :
    IsWellDistributedModOne (fun n : ℕ ↦ ρ * (↑(f.eval (n : ℤ)) : ℝ)) := by
  set P : Polynomial ℝ := Polynomial.C ρ * f.map (Int.castRingHom ℝ)
  have heq : (fun n : ℕ ↦ ρ * (↑(f.eval (n : ℤ)) : ℝ)) = fun n : ℕ ↦ P.eval (n : ℝ) := by
    ext n; exact (eval_C_mul_map_intCast f ρ n).symm
  rw [heq, isWellDistributedModOne_polynomial_eval_iff]
  have hf_ne : f ≠ 0 := fun h0 ↦ by simp [h0] at hf
  have hlead : f.coeff f.natDegree ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hf_ne
  refine ⟨f.natDegree, hf, ?_⟩
  dsimp only [P]
  rw [Polynomial.coeff_C_mul, Polynomial.coeff_map, eq_intCast, mul_comm]
  exact hρ.intCast_mul hlead

/-- Weyl's equidistribution theorem for integer polynomials: if $f \in \mathbb{Z}[X]$ has degree at
least $1$ and $\rho \in \mathbb{R}$ is irrational, then $n \mapsto \rho f(n)$ is equidistributed
modulo $1$. -/
theorem isEquidistributedModOne_mul_intPolynomial_eval (f : Polynomial ℤ)
    (hf : 1 ≤ f.natDegree) {ρ : ℝ} (hρ : Irrational ρ) :
    IsEquidistributedModOne (fun n : ℕ ↦ ρ * (↑(f.eval (n : ℤ)) : ℝ)) :=
  (isWellDistributedModOne_mul_intPolynomial_eval f hf hρ).isEquidistributedModOne

/-- For any $f \in \mathbb{Z}[X]$ with $\deg f \ge 1$ and $\rho \in \mathbb{R}$, the sequence
$n \mapsto \rho f(n)$ is well-distributed modulo $1$ if and only if $\rho$ is irrational. -/
theorem isWellDistributedModOne_mul_intPolynomial_eval_iff (f : Polynomial ℤ)
    (hf : 1 ≤ f.natDegree) (ρ : ℝ) :
    IsWellDistributedModOne (fun n : ℕ ↦ ρ * (↑(f.eval (n : ℤ)) : ℝ)) ↔ Irrational ρ :=
  ⟨fun hs ↦ by_contra fun hρ ↦
    not_isEquidistributedModOne_mul_intPolynomial_of_not_irrational f hρ
      hs.isEquidistributedModOne,
   isWellDistributedModOne_mul_intPolynomial_eval f hf⟩

/-- For any $f \in \mathbb{Z}[X]$ with $\deg f \ge 1$ and $\rho \in \mathbb{R}$, the sequence
$n \mapsto \rho f(n)$ is equidistributed modulo $1$ if and only if $\rho$ is irrational. -/
theorem isEquidistributedModOne_mul_intPolynomial_eval_iff (f : Polynomial ℤ)
    (hf : 1 ≤ f.natDegree) (ρ : ℝ) :
    IsEquidistributedModOne (fun n : ℕ ↦ ρ * (↑(f.eval (n : ℤ)) : ℝ)) ↔ Irrational ρ :=
  ⟨fun hs ↦ by_contra fun hρ ↦
    not_isEquidistributedModOne_mul_intPolynomial_of_not_irrational f hρ hs,
   isEquidistributedModOne_mul_intPolynomial_eval f hf⟩

/-- For $f \in \mathbb{Z}[X]$ with $\deg f \ge 1$, irrational $\rho \in \mathbb{R}$, and any finite
collection $S$ of order-connected subsets of $[0, 1]$, the visit set
$\{n \in \mathbb{N} \mid \{\rho f(n)\} \in \bigcup_{I \in S} I\}$ has asymptotic natural density
`MeasureTheory.volume.real (⋃ I ∈ S, I)`. -/
theorem hasAsymptoticDensity_fract_mul_intPolynomial_eval_biUnion (f : Polynomial ℤ)
    (hf : 1 ≤ f.natDegree) {ρ : ℝ} (hρ : Irrational ρ) {S : Finset (Set ℝ)}
    (hS : ∀ I ∈ S, I.OrdConnected ∧ I ⊆ Set.Icc (0 : ℝ) 1) :
    ProbabilityTheory.HasAsymptoticDensity
      {n : ℕ | Int.fract (ρ * (↑(f.eval (n : ℤ)) : ℝ)) ∈ ⋃ I ∈ S, I}
      (MeasureTheory.volume.real (⋃ I ∈ S, I)) :=
  (isEquidistributedModOne_mul_intPolynomial_eval f hf hρ).hasAsymptoticDensity_biUnion_ordConnected
    hS

/-- Open-unit-interval $(0, 1)$ specialization of
`Real.hasAsymptoticDensity_fract_mul_intPolynomial_eval_biUnion`. -/
theorem hasAsymptoticDensity_fract_mul_intPolynomial_eval_biUnion_Ioo (f : Polynomial ℤ)
    (hf : 1 ≤ f.natDegree) {ρ : ℝ} (hρ : Irrational ρ) {S : Finset (Set ℝ)}
    (hS : ∀ I ∈ S, I.OrdConnected ∧ I ⊆ Set.Ioo (0 : ℝ) 1) :
    ProbabilityTheory.HasAsymptoticDensity
      {n : ℕ | Int.fract (ρ * (↑(f.eval (n : ℤ)) : ℝ)) ∈ ⋃ I ∈ S, I}
      (MeasureTheory.volume.real (⋃ I ∈ S, I)) :=
  (isEquidistributedModOne_mul_intPolynomial_eval f hf
    hρ).hasAsymptoticDensity_biUnion_ordConnected_Ioo hS

/-- `Finset`-indexed specialization of Weyl's integer-polynomial density theorem on finite unions
of order-connected subsets of $[0, 1]$. -/
theorem hasAsymptoticDensity_fract_mul_intPolynomial_eval_finset_biUnion (f : Polynomial ℤ)
    (hf : 1 ≤ f.natDegree) {ρ : ℝ} (hρ : Irrational ρ) {ι : Type*} (t : Finset ι) {I : ι → Set ℝ}
    (hI : ∀ i ∈ t, (I i).OrdConnected ∧ I i ⊆ Set.Icc (0 : ℝ) 1) :
    ProbabilityTheory.HasAsymptoticDensity
      {n : ℕ | Int.fract (ρ * (↑(f.eval (n : ℤ)) : ℝ)) ∈ ⋃ i ∈ t, I i}
      (MeasureTheory.volume.real (⋃ i ∈ t, I i)) :=
  (isEquidistributedModOne_mul_intPolynomial_eval f hf
    hρ).hasAsymptoticDensity_finset_biUnion_ordConnected t hI

/-- Finite-indexed specialization of Weyl's integer-polynomial density theorem on finite unions of
order-connected subsets of $[0, 1]$. -/
theorem hasAsymptoticDensity_fract_mul_intPolynomial_eval_iUnion (f : Polynomial ℤ)
    (hf : 1 ≤ f.natDegree) {ρ : ℝ} (hρ : Irrational ρ) {ι : Type*} [Finite ι] {I : ι → Set ℝ}
    (hI : ∀ i, (I i).OrdConnected ∧ I i ⊆ Set.Icc (0 : ℝ) 1) :
    ProbabilityTheory.HasAsymptoticDensity
      {n : ℕ | Int.fract (ρ * (↑(f.eval (n : ℤ)) : ℝ)) ∈ ⋃ i, I i}
      (MeasureTheory.volume.real (⋃ i, I i)) :=
  (isEquidistributedModOne_mul_intPolynomial_eval f hf hρ).hasAsymptoticDensity_iUnion_ordConnected
    hI

/-- Finite-indexed specialization of Weyl's integer-polynomial density theorem on finite unions of
order-connected subsets of $(0, 1)$. -/
theorem hasAsymptoticDensity_fract_mul_intPolynomial_eval_iUnion_Ioo (f : Polynomial ℤ)
    (hf : 1 ≤ f.natDegree) {ρ : ℝ} (hρ : Irrational ρ) {ι : Type*} [Finite ι] {I : ι → Set ℝ}
    (hI : ∀ i, (I i).OrdConnected ∧ I i ⊆ Set.Ioo (0 : ℝ) 1) :
    ProbabilityTheory.HasAsymptoticDensity
      {n : ℕ | Int.fract (ρ * (↑(f.eval (n : ℤ)) : ℝ)) ∈ ⋃ i, I i}
      (MeasureTheory.volume.real (⋃ i, I i)) :=
  (isEquidistributedModOne_mul_intPolynomial_eval f hf
    hρ).hasAsymptoticDensity_iUnion_ordConnected_Ioo hI

/-- Positive-index ($0 < n$) specialization of
`Real.hasAsymptoticDensity_fract_mul_intPolynomial_eval_biUnion`. -/
theorem hasAsymptoticDensity_pos_fract_mul_intPolynomial_eval_biUnion (f : Polynomial ℤ)
    (hf : 1 ≤ f.natDegree) {ρ : ℝ} (hρ : Irrational ρ) {S : Finset (Set ℝ)}
    (hS : ∀ I ∈ S, I.OrdConnected ∧ I ⊆ Set.Icc (0 : ℝ) 1) :
    ProbabilityTheory.HasAsymptoticDensity
      {n : ℕ | 0 < n ∧ Int.fract (ρ * (↑(f.eval (n : ℤ)) : ℝ)) ∈ ⋃ I ∈ S, I}
      (MeasureTheory.volume.real (⋃ I ∈ S, I)) :=
  hasAsymptoticDensity_pos_iff.mpr
    (hasAsymptoticDensity_fract_mul_intPolynomial_eval_biUnion f hf hρ hS)

/-- Positive-index ($0 < n$) specialization of
`Real.hasAsymptoticDensity_fract_mul_intPolynomial_eval_biUnion_Ioo`. -/
theorem hasAsymptoticDensity_pos_fract_mul_intPolynomial_eval_biUnion_Ioo (f : Polynomial ℤ)
    (hf : 1 ≤ f.natDegree) {ρ : ℝ} (hρ : Irrational ρ) {S : Finset (Set ℝ)}
    (hS : ∀ I ∈ S, I.OrdConnected ∧ I ⊆ Set.Ioo (0 : ℝ) 1) :
    ProbabilityTheory.HasAsymptoticDensity
      {n : ℕ | 0 < n ∧ Int.fract (ρ * (↑(f.eval (n : ℤ)) : ℝ)) ∈ ⋃ I ∈ S, I}
      (MeasureTheory.volume.real (⋃ I ∈ S, I)) :=
  hasAsymptoticDensity_pos_iff.mpr
    (hasAsymptoticDensity_fract_mul_intPolynomial_eval_biUnion_Ioo f hf hρ hS)

/-- Positive-index ($0 < n$) finite-indexed specialization of Weyl's integer-polynomial density
theorem on $[0, 1]$. -/
theorem hasAsymptoticDensity_pos_fract_mul_intPolynomial_eval_iUnion (f : Polynomial ℤ)
    (hf : 1 ≤ f.natDegree) {ρ : ℝ} (hρ : Irrational ρ) {ι : Type*} [Finite ι] {I : ι → Set ℝ}
    (hI : ∀ i, (I i).OrdConnected ∧ I i ⊆ Set.Icc (0 : ℝ) 1) :
    ProbabilityTheory.HasAsymptoticDensity
      {n : ℕ | 0 < n ∧ Int.fract (ρ * (↑(f.eval (n : ℤ)) : ℝ)) ∈ ⋃ i, I i}
      (MeasureTheory.volume.real (⋃ i, I i)) :=
  hasAsymptoticDensity_pos_iff.mpr
    (hasAsymptoticDensity_fract_mul_intPolynomial_eval_iUnion f hf hρ hI)

/-- Positive-index ($0 < n$) finite-indexed specialization of Weyl's integer-polynomial density
theorem on $(0, 1)$. -/
theorem hasAsymptoticDensity_pos_fract_mul_intPolynomial_eval_iUnion_Ioo (f : Polynomial ℤ)
    (hf : 1 ≤ f.natDegree) {ρ : ℝ} (hρ : Irrational ρ) {ι : Type*} [Finite ι] {I : ι → Set ℝ}
    (hI : ∀ i, (I i).OrdConnected ∧ I i ⊆ Set.Ioo (0 : ℝ) 1) :
    ProbabilityTheory.HasAsymptoticDensity
      {n : ℕ | 0 < n ∧ Int.fract (ρ * (↑(f.eval (n : ℤ)) : ℝ)) ∈ ⋃ i, I i}
      (MeasureTheory.volume.real (⋃ i, I i)) :=
  hasAsymptoticDensity_pos_iff.mpr
    (hasAsymptoticDensity_fract_mul_intPolynomial_eval_iUnion_Ioo f hf hρ hI)

/-- `ENNReal.toReal` formulation of
`Real.hasAsymptoticDensity_fract_mul_intPolynomial_eval_biUnion`. -/
theorem hasAsymptoticDensity_fract_mul_intPolynomial_eval_biUnion_toReal (f : Polynomial ℤ)
    (hf : 1 ≤ f.natDegree) {ρ : ℝ} (hρ : Irrational ρ) {S : Finset (Set ℝ)}
    (hS : ∀ I ∈ S, I.OrdConnected ∧ I ⊆ Set.Icc (0 : ℝ) 1) :
    ProbabilityTheory.HasAsymptoticDensity
      {n : ℕ | Int.fract (ρ * (↑(f.eval (n : ℤ)) : ℝ)) ∈ ⋃ I ∈ S, I}
      (MeasureTheory.volume (⋃ I ∈ S, I)).toReal := by
  rw [← MeasureTheory.measureReal_def]
  exact hasAsymptoticDensity_fract_mul_intPolynomial_eval_biUnion f hf hρ hS

/-- `ENNReal.toReal` formulation of
`Real.hasAsymptoticDensity_fract_mul_intPolynomial_eval_iUnion`. -/
theorem hasAsymptoticDensity_fract_mul_intPolynomial_eval_iUnion_toReal (f : Polynomial ℤ)
    (hf : 1 ≤ f.natDegree) {ρ : ℝ} (hρ : Irrational ρ) {ι : Type*} [Finite ι] {I : ι → Set ℝ}
    (hI : ∀ i, (I i).OrdConnected ∧ I i ⊆ Set.Icc (0 : ℝ) 1) :
    ProbabilityTheory.HasAsymptoticDensity
      {n : ℕ | Int.fract (ρ * (↑(f.eval (n : ℤ)) : ℝ)) ∈ ⋃ i, I i}
      (MeasureTheory.volume (⋃ i, I i)).toReal := by
  rw [← MeasureTheory.measureReal_def]
  exact hasAsymptoticDensity_fract_mul_intPolynomial_eval_iUnion f hf hρ hI

/-- Positive-index `ENNReal.toReal` formulation of
`Real.hasAsymptoticDensity_pos_fract_mul_intPolynomial_eval_biUnion`. -/
theorem hasAsymptoticDensity_pos_fract_mul_intPolynomial_eval_biUnion_toReal (f : Polynomial ℤ)
    (hf : 1 ≤ f.natDegree) {ρ : ℝ} (hρ : Irrational ρ) {S : Finset (Set ℝ)}
    (hS : ∀ I ∈ S, I.OrdConnected ∧ I ⊆ Set.Icc (0 : ℝ) 1) :
    ProbabilityTheory.HasAsymptoticDensity
      {n : ℕ | 0 < n ∧ Int.fract (ρ * (↑(f.eval (n : ℤ)) : ℝ)) ∈ ⋃ I ∈ S, I}
      (MeasureTheory.volume (⋃ I ∈ S, I)).toReal := by
  rw [← MeasureTheory.measureReal_def]
  exact hasAsymptoticDensity_pos_fract_mul_intPolynomial_eval_biUnion f hf hρ hS

/-- Positive-index `ENNReal.toReal` formulation of
`Real.hasAsymptoticDensity_pos_fract_mul_intPolynomial_eval_iUnion`. -/
theorem hasAsymptoticDensity_pos_fract_mul_intPolynomial_eval_iUnion_toReal (f : Polynomial ℤ)
    (hf : 1 ≤ f.natDegree) {ρ : ℝ} (hρ : Irrational ρ) {ι : Type*} [Finite ι] {I : ι → Set ℝ}
    (hI : ∀ i, (I i).OrdConnected ∧ I i ⊆ Set.Icc (0 : ℝ) 1) :
    ProbabilityTheory.HasAsymptoticDensity
      {n : ℕ | 0 < n ∧ Int.fract (ρ * (↑(f.eval (n : ℤ)) : ℝ)) ∈ ⋃ i, I i}
      (MeasureTheory.volume (⋃ i, I i)).toReal := by
  rw [← MeasureTheory.measureReal_def]
  exact hasAsymptoticDensity_pos_fract_mul_intPolynomial_eval_iUnion f hf hρ hI

/-- Totalized `ProbabilityTheory.setAsymptoticDensity` formula for irrational multiples of a
nonconstant integer polynomial on a finite union of order-connected subsets of $[0, 1]$. -/
theorem setAsymptoticDensity_fract_mul_intPolynomial_eval_biUnion (f : Polynomial ℤ)
    (hf : 1 ≤ f.natDegree) {ρ : ℝ} (hρ : Irrational ρ) {S : Finset (Set ℝ)}
    (hS : ∀ I ∈ S, I.OrdConnected ∧ I ⊆ Set.Icc (0 : ℝ) 1) :
    ProbabilityTheory.setAsymptoticDensity
      {n : ℕ | Int.fract (ρ * (↑(f.eval (n : ℤ)) : ℝ)) ∈ ⋃ I ∈ S, I} =
      MeasureTheory.volume.real (⋃ I ∈ S, I) :=
  (hasAsymptoticDensity_fract_mul_intPolynomial_eval_biUnion f hf hρ hS).setAsymptoticDensity_eq

/-- Finite-indexed totalized `ProbabilityTheory.setAsymptoticDensity` formula for irrational
multiples of a nonconstant integer polynomial on a finite union of order-connected subsets of
$[0, 1]$. -/
theorem setAsymptoticDensity_fract_mul_intPolynomial_eval_iUnion (f : Polynomial ℤ)
    (hf : 1 ≤ f.natDegree) {ρ : ℝ} (hρ : Irrational ρ) {ι : Type*} [Finite ι] {I : ι → Set ℝ}
    (hI : ∀ i, (I i).OrdConnected ∧ I i ⊆ Set.Icc (0 : ℝ) 1) :
    ProbabilityTheory.setAsymptoticDensity
      {n : ℕ | Int.fract (ρ * (↑(f.eval (n : ℤ)) : ℝ)) ∈ ⋃ i, I i} =
      MeasureTheory.volume.real (⋃ i, I i) :=
  (hasAsymptoticDensity_fract_mul_intPolynomial_eval_iUnion f hf hρ hI).setAsymptoticDensity_eq

/-- Sharpness of the degree bound $1 \le \deg f$ in Weyl's integer-polynomial density theorem: for
the constant polynomial $f = 1 \in \mathbb{Z}[X]$, irrational $\rho = \sqrt{2}$, and open interval
$J = (0, 1 / 2) \subseteq (0, 1)$, the visit set $\{n \in \mathbb{N} \mid \{\rho f(n)\} \in J\}$
does not have asymptotic natural density `MeasureTheory.volume.real J` ($= 1 / 2$). -/
theorem not_hasAsymptoticDensity_fract_mul_const_intPolynomial :
    ¬ ProbabilityTheory.HasAsymptoticDensity
      {n : ℕ | Int.fract (√2 * (↑((1 : Polynomial ℤ).eval (n : ℤ)) : ℝ)) ∈ Set.Ioo (0 : ℝ) (1 / 2)}
      (MeasureTheory.volume.real (Set.Ioo (0 : ℝ) (1 / 2))) := by
  intro h
  rw [Real.volume_real_Ioo_of_le (by norm_num), sub_zero] at h
  simp only [Polynomial.eval_one, Int.cast_one, mul_one] at h
  by_cases hmem : Int.fract √2 ∈ Set.Ioo (0 : ℝ) (1 / 2)
  · simp only [hmem, Set.ofPred_true] at h
    have heq := h.unique ProbabilityTheory.hasAsymptoticDensity_univ
    norm_num at heq
  · simp only [hmem, Set.ofPred_false] at h
    have heq := h.unique ProbabilityTheory.hasAsymptoticDensity_empty
    norm_num at heq

end Real
