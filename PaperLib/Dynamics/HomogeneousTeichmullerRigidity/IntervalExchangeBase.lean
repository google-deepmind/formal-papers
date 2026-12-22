module

public import PaperLib.Dynamics.Birkhoff.BochnerErgodic
public import PaperLib.Dynamics.Teichmuller.VeechCriterion
public import Mathlib.NumberTheory.Real.Irrational
public import Mathlib.Topology.Baire.Lemmas

import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Topology.Baire.BaireMeasurable
import Mathlib.Topology.Baire.CompleteMetrizable
import Mathlib.Topology.Instances.AddCircle.DenseSubgroup

/-!
# Interval Exchange Foundations, Generic Loci, Duality, and Two-Interval Rigidity

Foundations (under standard Lean axioms) of single-permutation interval exchange transformations
(IETs) on finite
subdivisions of $[0, |\lambda|)$, building on `PaperLib.Dynamics.Teichmuller.IntervalExchange`,
`RauzyVeech`, `VeechCriterion`, `PaperLib.Dynamics.Ergodic.UniqueErgodicity`, and
`PaperLib.Dynamics.Birkhoff.BochnerErgodic`:

1. **Standard single-permutation IET bridge and dynamical predicates**: `Dynamics.stdPermPair`,
   `Dynamics.IsIrreducibleIETPerm` and its prefix-escape equivalence, the explicit measurable
   bijection `Dynamics.ietEquiv` on `ietInterval l`, two-sided $\mathbb{Z}$-orbit minimality
   `Dynamics.IsMinimalIET`, unique ergodicity `Dynamics.IsUniquelyErgodicIET` via
   `MeasureTheory.IsUniquelyErgodic`, automatic ergodicity of `ietSubtypeNormalizedVolume`, and
   Bochner–Birkhoff pointwise equidistribution.
2. **Positive length cone, generic loci, and Baire residuality**: the open Baire cone
   `Dynamics.ietPositiveCone`, open-cone density from full Lebesgue measure, full-measure and
   Baire-residual $\mathbb{Q}$-linear independence (`Dynamics.ae_linearIndependent_rat_volume`,
   `Dynamics.linearIndependent_rat_mem_residual_ietPositiveCone`), `Dynamics.ietGenericLocus`,
   `Dynamics.ietUniversalGenericLocus`, and `Dynamics.MasurVeechIntervalExchangeFor`.
3. **Inverse-permutation duality and sharp necessity counterexamples**: exact duality under
   $(\sigma, l) \mapsto (\sigma^{-1}, l \circ \sigma^{-1})$ for minimality, unique ergodicity, and
   `MasurVeechIntervalExchangeFor`; sharp failure on `Fin 0`, `Fin 1`, and every reducible
   permutation (including the explicit non-identity `Fin 3` witness `Equiv.swap 1 2`).
4. **Complete unconditional two-interval (`Fin 2`) classification**: explicit measurable
   measure-preserving semiconjugacy of `ietEquiv (Equiv.swap 0 1) l hl` onto circle rotation by
   $l_1$ on $\mathbb{R} / (l_0 + l_1)\mathbb{Z}$, four-way TFAE
   (`Dynamics.irrational_div_tfae_fin_two`) among irrationality of $l_1 / (l_0 + l_1)$, minimality,
   unique ergodicity, and Lebesgue ergodicity, and the complete classification on `Fin 2`.

## Main declarations

- `Dynamics.stdPermPair`, `Dynamics.IsIrreducibleIETPerm`, `Dynamics.isIrreducibleIETPerm_iff`:
  canonical single-permutation pair embedding and prefix-escape irreducibility criterion.
- `Dynamics.ietEquiv`, `Dynamics.measurePreserving_ietEquiv`, `Dynamics.IsMinimalIET`,
  `Dynamics.IsUniquelyErgodicIET`, `Dynamics.ergodic_ietProbMeasure_of_isUniquelyErgodicIET`,
  `Dynamics.ae_tendsto_birkhoffAverage_of_isUniquelyErgodicIET`: IET bijection, Lebesgue
  invariance, minimality, unique ergodicity, ergodicity, and Birkhoff equidistribution.
- `Dynamics.ietPositiveCone`, `Dynamics.baireSpace_ietPositiveCone`,
  `Dynamics.dense_ietPositiveCone_of_ae_volume`, `Dynamics.ietGenericLocus`,
  `Dynamics.ietUniversalGenericLocus`, `Dynamics.MasurVeechIntervalExchangeFor`,
  `Dynamics.ae_linearIndependent_rat_volume`,
  `Dynamics.linearIndependent_rat_mem_residual_ietPositiveCone`: open length cone, Baire
  residuality, rational independence, and Masur–Veech generic property.
- `Dynamics.isMinimalIET_symm_iff`, `Dynamics.isUniquelyErgodicIET_symm_iff`,
  `Dynamics.masurVeechIntervalExchangeFor_symm_iff`: inverse-permutation duality.
- `Dynamics.not_masurVeechIntervalExchangeFor_fin_zero`,
  `Dynamics.not_isMinimalIET_fin_one`, `Dynamics.not_isUniquelyErgodicIET_fin_one`,
  `Dynamics.not_masurVeechIntervalExchangeFor_fin_one`,
  `Dynamics.ietGenericLocus_eq_empty_of_not_isIrreducibleIETPerm`,
  `Dynamics.not_masurVeechIntervalExchangeFor_of_not_isIrreducibleIETPerm`,
  `Dynamics.MasurVeechIntervalExchangeFor.two_le`,
  `Dynamics.MasurVeechIntervalExchangeFor.isIrreducibleIETPerm`,
  `Dynamics.not_masurVeechIntervalExchangeFor_swap_one_two_fin_three`: sharp necessity of $n \ge 2$
  and irreducibility.
- `Dynamics.semiconj_fin_two_swap_addCircle`, `Dynamics.irrational_div_tfae_fin_two`,
  `Dynamics.masurVeechIntervalExchangeFor_swap_fin_two`,
  `Dynamics.not_masurVeechIntervalExchangeFor_refl_fin_two`,
  `Dynamics.masurVeechIntervalExchangeFor_fin_two_iff_isIrreducibleIETPerm`,
  `Dynamics.masurVeechIntervalExchangeFor_fin_two_tfae`: unconditional two-interval rigidity and
  classification.
-/

@[expose] public section

open Filter Function MeasureTheory Set
open scoped ENNReal Topology

namespace Dynamics

/-! ### 1. Standard Single-Permutation IET Bridge and Dynamical Predicates -/

section SinglePermBridge

/-- Canonical combinatorial permutation pair on `Fin n` with identity top ordering and bottom
ordering `σ`. -/
def stdPermPair {n : ℕ} (σ : Equiv.Perm (Fin n)) : PermPair (Fin n) :=
  let e : Fin n ≃ Fin (Fintype.card (Fin n)) := finCongr (Fintype.card_fin n).symm
  ⟨e, σ.trans e⟩

lemma stdPermPair_def {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    stdPermPair σ =
      let e : Fin n ≃ Fin (Fintype.card (Fin n)) := finCongr (Fintype.card_fin n).symm
      ⟨e, σ.trans e⟩ := rfl

@[simp, grind =] lemma stdPermPair_top_val {n : ℕ} (σ : Equiv.Perm (Fin n)) (i : Fin n) :
    ((stdPermPair σ).top i : ℕ) = i := rfl

@[simp, grind =] lemma stdPermPair_bot_val {n : ℕ} (σ : Equiv.Perm (Fin n)) (i : Fin n) :
    ((stdPermPair σ).bot i : ℕ) = (σ i : ℕ) := rfl

@[simp] lemma stdPermPair_swap_fin_two :
    stdPermPair (Equiv.swap (0 : Fin 2) 1) = finTwoSwapPerm := rfl

/-- Irreducibility of a single permutation `σ ∈ Perm (Fin n)` via `stdPermPair σ`. -/
def IsIrreducibleIETPerm {n : ℕ} (σ : Equiv.Perm (Fin n)) : Prop :=
  IsIrreduciblePermPair (stdPermPair σ)

lemma isIrreducibleIETPerm_def {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    IsIrreducibleIETPerm σ = IsIrreduciblePermPair (stdPermPair σ) := rfl

/-- Prefix-escape characterization of `IsIrreducibleIETPerm`: `σ ∈ Perm (Fin n)` is irreducible iff
for every `0 < k < n`, some index `i < k` satisfies `k ≤ σ i`. -/
@[grind =]
theorem isIrreducibleIETPerm_iff {n : ℕ} {σ : Equiv.Perm (Fin n)} :
    IsIrreducibleIETPerm σ ↔
      ∀ k : ℕ, 0 < k → k < n → ∃ i : Fin n, (i : ℕ) < k ∧ k ≤ (σ i : ℕ) := by
  rw [isIrreducibleIETPerm_def, isIrreduciblePermPair_iff]
  simp only [Fintype.card_fin, stdPermPair_top_val, stdPermPair_bot_val]
  refine ⟨fun h k hk0 hkn ↦ ?_, fun h k hk1 hkn heq ↦ ?_⟩
  · have hne := h k hk0 hkn
    by_contra hall; push Not at hall
    refine hne (Set.ext fun i ↦ ?_)
    let s : Finset (Fin n) := Finset.univ.filter fun j : Fin n ↦ (j : ℕ) < k
    let t : Finset (Fin n) := Finset.univ.filter fun j : Fin n ↦ (σ j : ℕ) < k
    have hsub : s ⊆ t := fun j hj ↦ by
      simp only [s, t, Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢; exact hall j hj
    have hcard : s.card = t.card := Finset.card_bij (fun j _ ↦ σ.symm j)
      (fun j hj ↦ by
        simp only [s, t, Finset.mem_filter, Finset.mem_univ, true_and,
          Equiv.apply_symm_apply] at hj ⊢
        exact hj)
      (fun _ _ _ _ heq ↦ σ.symm.injective heq)
      (fun j hj ↦ ⟨σ j, by
        simp only [s, t, Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
        exact hj, σ.symm_apply_apply j⟩)
    simpa only [s, t, Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] using
      Finset.ext_iff.mp (Finset.eq_of_subset_of_card_le hsub hcard.ge) i
  · obtain ⟨i, hik, hσi⟩ := h k hk1 hkn
    have hmem : (σ i : ℕ) < k := (Set.ext_iff.mp heq i).mp hik
    omega

/-- Irreducibility of a single permutation is invariant under inversion `σ ↦ σ⁻¹`. -/
@[simp, grind =]
theorem isIrreducibleIETPerm_symm_iff {n : ℕ} {σ : Equiv.Perm (Fin n)} :
    IsIrreducibleIETPerm σ.symm ↔ IsIrreducibleIETPerm σ := by
  simp only [isIrreducibleIETPerm_def, isIrreduciblePermPair_iff, Fintype.card_fin,
    stdPermPair_top_val, stdPermPair_bot_val]
  refine forall_congr' fun k ↦ imp_congr_right fun _ ↦ imp_congr_right fun _ ↦ not_congr ?_
  exact ⟨fun h ↦ Set.ext fun i ↦ by
      simpa only [Set.mem_ofPred_eq, Equiv.symm_apply_apply] using (Set.ext_iff.mp h (σ i)).symm,
    fun h ↦ Set.ext fun i ↦ by
      simpa only [Set.mem_ofPred_eq, Equiv.apply_symm_apply] using
        (Set.ext_iff.mp h (σ.symm i)).symm⟩

/-- Every permutation on `Fin 1` vacuously satisfies `IsIrreducibleIETPerm`. -/
theorem isIrreducibleIETPerm_fin_one (σ : Equiv.Perm (Fin 1)) : IsIrreducibleIETPerm σ :=
  isIrreducibleIETPerm_iff.mpr fun _ hk0 hk1 ↦ by omega

/-- The transposition `Equiv.swap 0 1` on `Fin 2` is irreducible. -/
theorem isIrreducibleIETPerm_swap_fin_two : IsIrreducibleIETPerm (Equiv.swap (0 : Fin 2) 1) :=
  isIrreduciblePermPair_finTwoSwapPerm

/-- The identity permutation on `Fin 2` is reducible. -/
theorem not_isIrreducibleIETPerm_refl_fin_two : ¬ IsIrreducibleIETPerm (Equiv.refl (Fin 2)) := by
  rw [isIrreducibleIETPerm_iff]; push Not
  exact ⟨1, by omega, by omega, fun i hi ↦ hi⟩

/-- On `Fin 2`, a permutation is irreducible if and only if it equals `Equiv.swap 0 1`. -/
theorem isIrreducibleIETPerm_fin_two_iff (σ : Equiv.Perm (Fin 2)) :
    IsIrreducibleIETPerm σ ↔ σ = Equiv.swap 0 1 := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ isIrreducibleIETPerm_swap_fin_two⟩
  obtain ⟨i, hi, hσi⟩ := isIrreducibleIETPerm_iff.mp h 1 (by omega) (by omega)
  have hi0 : i = 0 := Fin.ext (by omega)
  have hσ0 : σ 0 = 1 := Fin.ext (by have := (σ 0).isLt; subst hi0; omega)
  have hσ1 : σ 1 = 0 := by
    by_contra hne
    have h1 : σ 1 = 1 := Fin.ext (by
      have := (σ 1).isLt; have h0 : (σ 1 : ℕ) ≠ 0 := fun e ↦ hne (Fin.ext e); omega)
    exact absurd (σ.injective (hσ0.trans h1.symm)) (by decide)
  ext j; fin_cases j <;> simp [hσ0, hσ1]

/-- Explicit non-identity reducible permutation on `Fin 3`: `Equiv.swap 1 2` fixes `0`. -/
theorem not_isIrreducibleIETPerm_swap_one_two_fin_three :
    ¬ IsIrreducibleIETPerm (Equiv.swap (1 : Fin 3) 2) := by
  rw [isIrreducibleIETPerm_iff]; push Not
  refine ⟨1, by omega, by omega, fun i hi ↦ ?_⟩
  have hi0 : i = 0 := Fin.ext (by omega)
  subst hi0; decide

/-- The interval exchange bijection `T_{(σ, l)} : ietInterval l ≃ ietInterval l` built directly
from `ietRestrictedMap` and `ietMap_swap_ietMap`. -/
noncomputable def ietEquiv {n : ℕ} (σ : Equiv.Perm (Fin n)) (l : Fin n → ℝ)
    (hl : IsPosLengthVec l) : Equiv.Perm (ietInterval l) where
  toFun := ietRestrictedMap (stdPermPair σ) hl.nonneg
  invFun := ietRestrictedMap (stdPermPair σ).swap hl.nonneg
  left_inv x := Subtype.ext (ietMap_swap_ietMap (stdPermPair σ) hl.nonneg x.val)
  right_inv x := Subtype.ext (ietMap_ietMap_swap (stdPermPair σ) hl.nonneg x.val)

lemma ietEquiv_def {n : ℕ} (σ : Equiv.Perm (Fin n)) (l : Fin n → ℝ) (hl : IsPosLengthVec l) :
    ietEquiv σ l hl =
      { toFun := ietRestrictedMap (stdPermPair σ) hl.nonneg
        invFun := ietRestrictedMap (stdPermPair σ).swap hl.nonneg
        left_inv := fun x ↦ Subtype.ext (ietMap_swap_ietMap (stdPermPair σ) hl.nonneg x.val)
        right_inv := fun x ↦ Subtype.ext (ietMap_ietMap_swap (stdPermPair σ) hl.nonneg x.val) } :=
  rfl

@[simp, grind =] lemma coe_ietEquiv_apply {n : ℕ} (σ : Equiv.Perm (Fin n)) (l : Fin n → ℝ)
    (hl : IsPosLengthVec l) (x : ietInterval l) :
    (ietEquiv σ l hl x : ℝ) = ietMap (stdPermPair σ) l x.val := rfl

@[simp, grind =] lemma coe_ietEquiv_symm_apply {n : ℕ} (σ : Equiv.Perm (Fin n)) (l : Fin n → ℝ)
    (hl : IsPosLengthVec l) (x : ietInterval l) :
    ((ietEquiv σ l hl).symm x : ℝ) = ietMap (stdPermPair σ).swap l x.val := rfl

lemma ietEquiv_toFun_eq {n : ℕ} (σ : Equiv.Perm (Fin n)) (l : Fin n → ℝ) (hl : IsPosLengthVec l) :
    (ietEquiv σ l hl : ietInterval l → ietInterval l) =
      ietRestrictedMap (stdPermPair σ) hl.nonneg := rfl

/-- `ietEquiv σ l hl` is Borel measurable on `ietInterval l`. -/
theorem measurable_ietEquiv {n : ℕ} (σ : Equiv.Perm (Fin n)) (l : Fin n → ℝ)
    (hl : IsPosLengthVec l) : Measurable (ietEquiv σ l hl) :=
  measurable_ietRestrictedMap (stdPermPair σ) hl.nonneg

/-- The inverse `(ietEquiv σ l hl).symm` is Borel measurable on `ietInterval l`. -/
theorem measurable_ietEquiv_symm {n : ℕ} (σ : Equiv.Perm (Fin n)) (l : Fin n → ℝ)
    (hl : IsPosLengthVec l) : Measurable (ietEquiv σ l hl).symm :=
  measurable_ietRestrictedMap (stdPermPair σ).swap hl.nonneg

/-- `ietEquiv σ l hl` bundled as a Borel measurable equivalence of `ietInterval l`. -/
noncomputable def ietMeasurableEquiv {n : ℕ} (σ : Equiv.Perm (Fin n)) (l : Fin n → ℝ)
    (hl : IsPosLengthVec l) : ietInterval l ≃ᵐ ietInterval l where
  toEquiv := ietEquiv σ l hl
  measurable_toFun := measurable_ietEquiv σ l hl
  measurable_invFun := measurable_ietEquiv_symm σ l hl

@[simp, grind =] lemma coe_ietMeasurableEquiv {n : ℕ} (σ : Equiv.Perm (Fin n)) (l : Fin n → ℝ)
    (hl : IsPosLengthVec l) :
    (ietMeasurableEquiv σ l hl : ietInterval l → ietInterval l) = ietEquiv σ l hl := rfl

/-- `ietEquiv σ l hl` preserves `ietSubtypeNormalizedVolume l`. -/
theorem measurePreserving_ietEquiv {n : ℕ} (σ : Equiv.Perm (Fin n)) (l : Fin n → ℝ)
    (hl : IsPosLengthVec l) :
    MeasurePreserving (ietEquiv σ l hl)
      (ietSubtypeNormalizedVolume l) (ietSubtypeNormalizedVolume l) :=
  measurePreserving_ietSubtypeNormalizedVolume (stdPermPair σ) hl.nonneg

/-- Permuting coordinates preserves total interval length `ietTotalLength`. -/
@[grind =] theorem ietTotalLength_comp_perm {n : ℕ} (l : Fin n → ℝ)
    (σ : Equiv.Perm (Fin n)) : ietTotalLength (l ∘ σ) = ietTotalLength l := by
  simp only [ietTotalLength_apply, Function.comp_apply]; exact Equiv.sum_comp σ l

/-- Inverse-permutation map identity: `ietMap (stdPermPair σ).swap l` coincides pointwise on `ℝ`
with `ietMap (stdPermPair σ.symm) (l ∘ σ.symm)`. -/
theorem ietMap_swap_stdPermPair_eq {n : ℕ} (σ : Equiv.Perm (Fin n)) {l : Fin n → ℝ}
    (hl : ∀ i, 0 ≤ l i) (x : ℝ) :
    ietMap (stdPermPair σ).swap l x = ietMap (stdPermPair σ.symm) (l ∘ σ.symm) x := by
  have hl' : ∀ i, 0 ≤ (l ∘ σ.symm) i := fun i ↦ hl (σ.symm i)
  have hsum_bij : ∀ (P Q : Fin n → Prop) [DecidablePred P] [DecidablePred Q],
      (∀ j, P j ↔ Q (σ j)) → (∑ j with P j, l j) = ∑ m with Q m, (l ∘ σ.symm) m := by
    intro P Q _ _ hPQ
    exact Finset.sum_bij (fun j _ ↦ σ j)
      (fun j hj ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
        exact (hPQ j).mp hj)
      (fun _ _ _ _ h ↦ σ.injective h)
      (fun m hm ↦ ⟨σ.symm m, by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hm ⊢
        exact (hPQ (σ.symm m)).mpr (by rwa [Equiv.apply_symm_apply]), σ.apply_symm_apply m⟩)
      (fun j _ ↦ by simp)
  have htl : ∀ i : Fin n,
      ietTopLeft (stdPermPair σ).swap l i = ietTopLeft (stdPermPair σ.symm) (l ∘ σ.symm) (σ i) :=
    fun i ↦ by
      rw [ietTopLeft_def, ietTopLeft_def]
      exact hsum_bij _ _ fun j ↦ by
        simp only [PermPair.swap_top, Fin.lt_def, stdPermPair_bot_val, stdPermPair_top_val]
  have htl2 : ∀ i : Fin n,
      ietTopLeft (stdPermPair σ) l i =
        ietTopLeft (stdPermPair σ.symm).swap (l ∘ σ.symm) (σ i) := fun i ↦ by
      rw [ietTopLeft_def, ietTopLeft_def]
      exact hsum_bij _ _ fun j ↦ by
        simp only [PermPair.swap_top, Fin.lt_def, stdPermPair_bot_val, stdPermPair_top_val,
          Equiv.symm_apply_apply]
  have hsub : ∀ i : Fin n,
      ietTopSubinterval (stdPermPair σ).swap l i =
        ietTopSubinterval (stdPermPair σ.symm) (l ∘ σ.symm) (σ i) := fun i ↦ by
    ext y; simp only [mem_ietTopSubinterval_iff, ietTopRight_eq_add, htl i, Function.comp_apply,
      Equiv.symm_apply_apply]
  have htr : ∀ i : Fin n,
      ietTranslationVec (stdPermPair σ).swap l i =
        ietTranslationVec (stdPermPair σ.symm) (l ∘ σ.symm) (σ i) := fun i ↦ by
    rw [ietTranslationVec_apply, ietTranslationVec_apply, PermPair.swap_swap, htl i, htl2 i]
  by_cases hx : x ∈ ietInterval l
  · rw [← iUnion_ietTopSubinterval (stdPermPair σ).swap hl, mem_iUnion] at hx
    rcases hx with ⟨i, hxi⟩
    rw [ietMap_of_mem_ietTopSubinterval hl hxi,
      ietMap_of_mem_ietTopSubinterval hl' (hsub i ▸ hxi), htr i]
  · have hx' : x ∉ ietInterval (l ∘ σ.symm) := by
      simpa only [ietInterval_def, ietTotalLength_comp_perm] using hx
    rw [ietMap_of_notMem_ietInterval hl hx, ietMap_of_notMem_ietInterval hl' hx']

/-- Topological minimality of `T_{(σ, l)}`: `ietInterval l` is nonempty and every two-sided
`ℤ`-orbit is dense in `ietInterval l`. -/
def IsMinimalIET {n : ℕ} (σ : Equiv.Perm (Fin n)) (l : Fin n → ℝ) (hl : IsPosLengthVec l) :
    Prop :=
  (ietInterval l).Nonempty ∧
    ∀ x : ietInterval l, Dense (Set.range fun k : ℤ ↦ (ietEquiv σ l hl ^ k) x)

lemma isMinimalIET_def {n : ℕ} (σ : Equiv.Perm (Fin n)) (l : Fin n → ℝ) (hl : IsPosLengthVec l) :
    IsMinimalIET σ l hl =
      ((ietInterval l).Nonempty ∧
        ∀ x : ietInterval l, Dense (Set.range fun k : ℤ ↦ (ietEquiv σ l hl ^ k) x)) := rfl

@[simp, grind =] lemma isMinimalIET_iff {n : ℕ} {σ : Equiv.Perm (Fin n)} {l : Fin n → ℝ}
    {hl : IsPosLengthVec l} :
    IsMinimalIET σ l hl ↔
      (ietInterval l).Nonempty ∧
        ∀ x : ietInterval l, Dense (Set.range fun k : ℤ ↦ (ietEquiv σ l hl ^ k) x) := Iff.rfl

/-- For nonempty `Fin n`, `IsMinimalIET σ l hl` reduces to density of every two-sided `ℤ`-orbit. -/
theorem isMinimalIET_iff_forall_dense {n : ℕ} [Nonempty (Fin n)] {σ : Equiv.Perm (Fin n)}
    {l : Fin n → ℝ} {hl : IsPosLengthVec l} :
    IsMinimalIET σ l hl ↔
      ∀ x : ietInterval l, Dense (Set.range fun k : ℤ ↦ (ietEquiv σ l hl ^ k) x) :=
  and_iff_right ⟨0, mem_ietInterval_iff.mpr ⟨le_rfl, hl.ietTotalLength_pos⟩⟩

/-- Unique ergodicity of `T_{(σ, l)}` on `ietInterval l` via `MeasureTheory.IsUniquelyErgodic`. -/
def IsUniquelyErgodicIET {n : ℕ} (σ : Equiv.Perm (Fin n)) (l : Fin n → ℝ)
    (hl : IsPosLengthVec l) : Prop :=
  MeasureTheory.IsUniquelyErgodic (ietEquiv σ l hl)

lemma isUniquelyErgodicIET_def {n : ℕ} (σ : Equiv.Perm (Fin n)) (l : Fin n → ℝ)
    (hl : IsPosLengthVec l) :
    IsUniquelyErgodicIET σ l hl = MeasureTheory.IsUniquelyErgodic (ietEquiv σ l hl) := rfl

@[simp, grind =] lemma isUniquelyErgodicIET_iff {n : ℕ} {σ : Equiv.Perm (Fin n)} {l : Fin n → ℝ}
    {hl : IsPosLengthVec l} :
    IsUniquelyErgodicIET σ l hl ↔ MeasureTheory.IsUniquelyErgodic (ietEquiv σ l hl) := Iff.rfl

/-- For `n ≥ 1`, the unique invariant probability measure of a uniquely ergodic IET is
`ietSubtypeNormalizedVolume l`. -/
theorem IsUniquelyErgodicIET.uniqueErgodicMeasure_eq {n : ℕ} [NeZero n] {σ : Equiv.Perm (Fin n)}
    {l : Fin n → ℝ} {hl : IsPosLengthVec l} (hue : IsUniquelyErgodicIET σ l hl) :
    hue.uniqueErgodicMeasure = ietSubtypeNormalizedVolume l :=
  (hue.eq_uniqueErgodicMeasure (measurePreserving_ietEquiv σ l hl)
    (isProbabilityMeasure_ietSubtypeNormalizedVolume hl)).symm

/-- For `n ≥ 1`, every `ietEquiv σ l hl`-invariant probability measure equals
`ietSubtypeNormalizedVolume l`. -/
theorem IsUniquelyErgodicIET.eq_ietSubtypeNormalizedVolume {n : ℕ} [NeZero n]
    {σ : Equiv.Perm (Fin n)} {l : Fin n → ℝ} {hl : IsPosLengthVec l}
    (hue : IsUniquelyErgodicIET σ l hl) {μ : Measure (ietInterval l)} [IsProbabilityMeasure μ]
    (hmp : MeasurePreserving (ietEquiv σ l hl) μ μ) : μ = ietSubtypeNormalizedVolume l :=
  (hue.eq_uniqueErgodicMeasure hmp inferInstance).trans hue.uniqueErgodicMeasure_eq

/-- For `n ≥ 1`, every finite `ietEquiv σ l hl`-invariant Borel measure is a scalar multiple of
`ietSubtypeNormalizedVolume l`. -/
theorem IsUniquelyErgodicIET.eq_smul_ietSubtypeNormalizedVolume {n : ℕ} [NeZero n]
    {σ : Equiv.Perm (Fin n)} {l : Fin n → ℝ} {hl : IsPosLengthVec l}
    (hue : IsUniquelyErgodicIET σ l hl) {μ : Measure (ietInterval l)} [IsFiniteMeasure μ]
    (hmp : MeasurePreserving (ietEquiv σ l hl) μ μ) :
    ∃ c : ℝ≥0∞, μ = c • ietSubtypeNormalizedVolume l := by
  by_cases h0 : μ Set.univ = 0
  · exact ⟨0, Measure.ext fun s _ ↦ by
      simp only [smul_apply, smul_eq_mul, zero_mul]
      exact measure_mono_null (subset_univ s) h0⟩
  · let ν : Measure (ietInterval l) := (μ Set.univ)⁻¹ • μ
    have hfin : μ Set.univ ≠ ⊤ := measure_ne_top μ Set.univ
    have hprob : IsProbabilityMeasure ν :=
      ⟨by simp only [ν, smul_apply, smul_eq_mul]; exact ENNReal.inv_mul_cancel h0 hfin⟩
    have hνeq := hue.eq_ietSubtypeNormalizedVolume (hmp.smul_measure (μ Set.univ)⁻¹)
    refine ⟨μ Set.univ, ?_⟩
    rw [← hνeq, smul_smul, ENNReal.mul_inv_cancel h0 hfin, one_smul]

/-- For `n ≥ 1`, every uniquely ergodic IET is ergodic for `ietSubtypeNormalizedVolume l`. -/
theorem ergodic_ietProbMeasure_of_isUniquelyErgodicIET {n : ℕ} [NeZero n]
    {σ : Equiv.Perm (Fin n)} {l : Fin n → ℝ} {hl : IsPosLengthVec l}
    (hue : IsUniquelyErgodicIET σ l hl) :
    Ergodic (ietEquiv σ l hl) (ietSubtypeNormalizedVolume l) := by
  have : IsProbabilityMeasure (ietSubtypeNormalizedVolume l) :=
    isProbabilityMeasure_ietSubtypeNormalizedVolume hl
  exact hue.ergodic_of_measurePreserving (measurePreserving_ietEquiv σ l hl)

/-- For `n ≥ 1` and any uniquely ergodic IET `T_{(σ, l)}`, Birkhoff time averages of any
Bochner-integrable observable converge `ietSubtypeNormalizedVolume l`-a.e. to its integral. -/
theorem ae_tendsto_birkhoffAverage_of_isUniquelyErgodicIET {n : ℕ} [NeZero n]
    {σ : Equiv.Perm (Fin n)} {l : Fin n → ℝ} {hl : IsPosLengthVec l}
    (hue : IsUniquelyErgodicIET σ l hl)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {g : ietInterval l → E} (hg : Integrable g (ietSubtypeNormalizedVolume l)) :
    ∀ᵐ x ∂(ietSubtypeNormalizedVolume l),
      Tendsto (fun m ↦ birkhoffAverage ℝ (ietEquiv σ l hl) g m x) atTop
        (𝓝 (∫ y, g y ∂(ietSubtypeNormalizedVolume l))) := by
  have : IsProbabilityMeasure (ietSubtypeNormalizedVolume l) :=
    isProbabilityMeasure_ietSubtypeNormalizedVolume hl
  exact (ergodic_ietProbMeasure_of_isUniquelyErgodicIET
    hue).ae_tendsto_bochner_birkhoffAverage_integral hg

end SinglePermBridge

/-! ### 2. Positive Length Cone, Generic Loci, and Baire Residuality -/

section PositiveConeAndLoci

/-- The open positive length cone `C_n = {l : Fin n → ℝ | ∀ i, 0 < l i}`. -/
def ietPositiveCone (n : ℕ) : Set (Fin n → ℝ) := {l | IsPosLengthVec l}

lemma ietPositiveCone_def (n : ℕ) : ietPositiveCone n = {l : Fin n → ℝ | IsPosLengthVec l} := rfl

@[simp, grind =] lemma mem_ietPositiveCone_iff {n : ℕ} {l : Fin n → ℝ} :
    l ∈ ietPositiveCone n ↔ IsPosLengthVec l := Iff.rfl

/-- `ietPositiveCone n` is open in `Fin n → ℝ`. -/
theorem isOpen_ietPositiveCone (n : ℕ) : IsOpen (ietPositiveCone n) := by
  have heq : ietPositiveCone n = ⋂ i : Fin n, (fun l : Fin n → ℝ ↦ l i) ⁻¹' Set.Ioi 0 := by
    ext l
    simp only [mem_ietPositiveCone_iff, isPosLengthVec_iff, mem_iInter, mem_preimage, mem_Ioi]
  rw [heq]; exact isOpen_iInter_of_finite fun i ↦ isOpen_Ioi.preimage (continuous_apply i)

/-- `ietPositiveCone n` is nonempty for every `n : ℕ`. -/
theorem nonempty_ietPositiveCone (n : ℕ) : (ietPositiveCone n).Nonempty :=
  ⟨fun _ ↦ 1, mem_ietPositiveCone_iff.mpr fun _ ↦ zero_lt_one⟩

/-- `ietPositiveCone n` is a Baire space as an open subset of `Fin n → ℝ`. -/
theorem baireSpace_ietPositiveCone (n : ℕ) : BaireSpace (ietPositiveCone n) :=
  (isOpen_ietPositiveCone n).baireSpace

/-- Any property holding for Lebesgue a.e. positive length vector is dense in
`ietPositiveCone n`. -/
theorem dense_ietPositiveCone_of_ae_volume {n : ℕ}
    {P : (l : Fin n → ℝ) → IsPosLengthVec l → Prop}
    (hae : ∀ᵐ l : Fin n → ℝ ∂volume, ∀ hl : IsPosLengthVec l, P l hl) :
    Dense {l : ietPositiveCone n | P l.val l.property} := by
  rw [dense_iff_inter_open]; intro U hUopen hUne
  have hVpos : volume (Subtype.val '' U) ≠ 0 :=
    ((isOpen_ietPositiveCone n).isOpenMap_subtypeVal U hUopen).measure_ne_zero volume
      (hUne.image Subtype.val)
  have hnot_sub : ¬ Subtype.val '' U ⊆ {l : Fin n → ℝ | ¬ ∀ hl : IsPosLengthVec l, P l hl} :=
    fun hsub ↦ hVpos (measure_mono_null hsub (mem_ae_iff.mp hae))
  rcases not_subset.mp hnot_sub with ⟨_, ⟨u, huU, rfl⟩, huP⟩
  rw [Set.mem_ofPred_eq, not_not] at huP
  exact ⟨u, huU, huP (mem_ietPositiveCone_iff.mp u.property)⟩

/-- Any property holding for Lebesgue a.e. positive length vector holds at some point of
`ietPositiveCone n`. -/
theorem nonempty_ietPositiveCone_of_ae_volume {n : ℕ}
    {P : (l : Fin n → ℝ) → IsPosLengthVec l → Prop}
    (hae : ∀ᵐ l : Fin n → ℝ ∂volume, ∀ hl : IsPosLengthVec l, P l hl) :
    {l : ietPositiveCone n | P l.val l.property}.Nonempty := by
  have : Nonempty (ietPositiveCone n) := (nonempty_ietPositiveCone n).to_subtype
  exact (dense_ietPositiveCone_of_ae_volume hae).nonempty

private lemma ae_dot_ne_zero_of_ne_zero {n : ℕ} (c : {c : Fin n → ℚ // c ≠ 0}) :
    ∀ᵐ l : Fin n → ℝ ∂volume, ∑ i : Fin n, (c.val i : ℝ) * l i ≠ 0 := by
  let φ : (Fin n → ℝ) →ₗ[ℝ] ℝ := ∑ i : Fin n, (c.val i : ℝ) • LinearMap.proj i
  have hne : LinearMap.ker φ ≠ ⊤ := fun htop ↦ by
    obtain ⟨i₀, hi₀⟩ : ∃ i₀, c.val i₀ ≠ 0 := Function.ne_iff.mp c.property
    have hmem : Pi.single i₀ (1 : ℝ) ∈ LinearMap.ker φ := htop ▸ Submodule.mem_top
    simp [φ, LinearMap.mem_ker, Pi.single_apply, hi₀] at hmem
  rw [eventually_iff, mem_ae_iff]
  have heq : ({l : Fin n → ℝ | ∑ i : Fin n, (c.val i : ℝ) * l i ≠ 0})ᶜ =
      (LinearMap.ker φ : Set (Fin n → ℝ)) := by ext l; simp [φ, LinearMap.mem_ker]
  rw [heq]; exact Measure.addHaar_submodule volume (LinearMap.ker φ) hne

/-- For every `n : ℕ`, Lebesgue almost every vector `l : Fin n → ℝ` is `ℚ`-linearly independent. -/
theorem ae_linearIndependent_rat_volume (n : ℕ) :
    ∀ᵐ l : Fin n → ℝ ∂volume, LinearIndependent ℚ l := by
  filter_upwards [ae_all_iff.mpr fun c : {c : Fin n → ℚ // c ≠ 0} ↦
      ae_dot_ne_zero_of_ne_zero c] with l hl
  rw [Fintype.linearIndependent_iff]; intro c hc i; by_contra hci
  exact hl ⟨c, fun h0 ↦ hci (congr_fun h0 i)⟩ (by simpa [Rat.smul_def] using hc)

/-- Almost every vector with respect to `volume.restrict (ietPositiveCone n)` is `ℚ`-linearly
independent. -/
theorem ae_restrict_ietPositiveCone_linearIndependent_rat (n : ℕ) :
    ∀ᵐ l : Fin n → ℝ ∂(volume.restrict (ietPositiveCone n)), LinearIndependent ℚ l :=
  ae_restrict_of_ae (ae_linearIndependent_rat_volume n)

/-- For every `n : ℕ`, the set of `ℚ`-linearly independent positive length vectors is Baire
residual in `ietPositiveCone n`. -/
theorem linearIndependent_rat_mem_residual_ietPositiveCone (n : ℕ) :
    {l : ietPositiveCone n | LinearIndependent ℚ l.val} ∈ residual (ietPositiveCone n) := by
  have heq : {l : ietPositiveCone n | LinearIndependent ℚ l.val} =
      ⋂ c : {c : Fin n → ℚ // c ≠ 0},
        {l : ietPositiveCone n | ∑ i : Fin n, (c.val i : ℝ) * l.val i ≠ 0} := by
    ext l; simp only [Set.mem_ofPred_eq, mem_iInter, Fintype.linearIndependent_iff]
    refine ⟨fun h c hc0 ↦ ?_, fun h c hc i ↦ ?_⟩
    · obtain ⟨i₀, hi₀⟩ : ∃ i₀, c.val i₀ ≠ 0 := Function.ne_iff.mp c.property
      exact hi₀ (h c.val (by simpa [Rat.smul_def] using hc0) i₀)
    · by_contra hci
      exact h ⟨c, fun h0 ↦ hci (congr_fun h0 i)⟩ (by simpa [Rat.smul_def] using hc)
  rw [heq]
  refine countable_iInter_mem.mpr fun c ↦ residual_of_dense_open ?_ ?_
  · let φ : (Fin n → ℝ) →ₗ[ℝ] ℝ := ∑ i : Fin n, (c.val i : ℝ) • LinearMap.proj i
    have hφ : (fun l : ietPositiveCone n ↦ ∑ i : Fin n, (c.val i : ℝ) * l.val i) =
        fun l ↦ φ l.val := by ext l; simp [φ]
    rw [show {l : ietPositiveCone n | ∑ i : Fin n, (c.val i : ℝ) * l.val i ≠ 0} =
        (fun l : ietPositiveCone n ↦ φ l.val) ⁻¹' {0}ᶜ by ext l; simp [φ]]
    exact isOpen_ne.preimage (φ.continuous_of_finiteDimensional.comp continuous_subtypeVal)
  · refine dense_ietPositiveCone_of_ae_volume
      (P := fun l _ ↦ ∑ i : Fin n, (c.val i : ℝ) * l i ≠ 0) ?_
    filter_upwards [ae_dot_ne_zero_of_ne_zero c] with l hl _; exact hl

/-- The positive-cone locus `𝒰_n(σ) ⊆ ietPositiveCone n` of length vectors whose interval exchange
`T_{(σ, l)}` is both uniquely ergodic and topologically minimal. -/
def ietGenericLocus {n : ℕ} (σ : Equiv.Perm (Fin n)) : Set (ietPositiveCone n) :=
  {l : ietPositiveCone n | IsUniquelyErgodicIET σ l.val l.property ∧
      IsMinimalIET σ l.val l.property}

lemma ietGenericLocus_def {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    ietGenericLocus σ =
      {l : ietPositiveCone n | IsUniquelyErgodicIET σ l.val l.property ∧
          IsMinimalIET σ l.val l.property} := rfl

@[simp, grind =] lemma mem_ietGenericLocus_iff {n : ℕ} {σ : Equiv.Perm (Fin n)}
    {l : ietPositiveCone n} :
    l ∈ ietGenericLocus σ ↔
        IsUniquelyErgodicIET σ l.val l.property ∧ IsMinimalIET σ l.val l.property := Iff.rfl

/-- The universal generic locus `𝒰_n^{univ} ⊆ ietPositiveCone n` of `ℚ`-linearly independent
positive length vectors belonging to `ietGenericLocus σ` for every irreducible permutation `σ`. -/
def ietUniversalGenericLocus (n : ℕ) : Set (ietPositiveCone n) :=
  {l : ietPositiveCone n | LinearIndependent ℚ l.val ∧
    ∀ σ : Equiv.Perm (Fin n), IsIrreducibleIETPerm σ → l ∈ ietGenericLocus σ}

lemma ietUniversalGenericLocus_def (n : ℕ) :
    ietUniversalGenericLocus n =
      {l : ietPositiveCone n | LinearIndependent ℚ l.val ∧
        ∀ σ : Equiv.Perm (Fin n), IsIrreducibleIETPerm σ → l ∈ ietGenericLocus σ} := rfl

@[simp, grind =] lemma mem_ietUniversalGenericLocus_iff {n : ℕ} {l : ietPositiveCone n} :
    l ∈ ietUniversalGenericLocus n ↔
      LinearIndependent ℚ l.val ∧
        ∀ σ : Equiv.Perm (Fin n), IsIrreducibleIETPerm σ → l ∈ ietGenericLocus σ := Iff.rfl

/-- The Masur–Veech generic unique ergodicity and minimality property for `σ ∈ Perm (Fin n)`:
Lebesgue a.e. positive length vector yields a uniquely ergodic and minimal IET, and
`ietGenericLocus σ` is Baire residual in `ietPositiveCone n`. -/
def MasurVeechIntervalExchangeFor {n : ℕ} (σ : Equiv.Perm (Fin n)) : Prop :=
  (∀ᵐ l : Fin n → ℝ ∂volume, ∀ hl : IsPosLengthVec l,
    IsUniquelyErgodicIET σ l hl ∧ IsMinimalIET σ l hl) ∧
  ietGenericLocus σ ∈ residual (ietPositiveCone n)

lemma masurVeechIntervalExchangeFor_def {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    MasurVeechIntervalExchangeFor σ =
      ((∀ᵐ l : Fin n → ℝ ∂volume, ∀ hl : IsPosLengthVec l,
        IsUniquelyErgodicIET σ l hl ∧ IsMinimalIET σ l hl) ∧
      ietGenericLocus σ ∈ residual (ietPositiveCone n)) := rfl

@[simp, grind =] lemma masurVeechIntervalExchangeFor_iff {n : ℕ} {σ : Equiv.Perm (Fin n)} :
    MasurVeechIntervalExchangeFor σ ↔
      (∀ᵐ l : Fin n → ℝ ∂volume, ∀ hl : IsPosLengthVec l,
        IsUniquelyErgodicIET σ l hl ∧ IsMinimalIET σ l hl) ∧
      ietGenericLocus σ ∈ residual (ietPositiveCone n) := Iff.rfl

/-- Lebesgue a.e. unique ergodicity extracted from `MasurVeechIntervalExchangeFor`. -/
theorem MasurVeechIntervalExchangeFor.ae_isUniquelyErgodicIET {n : ℕ} {σ : Equiv.Perm (Fin n)}
    (h : MasurVeechIntervalExchangeFor σ) :
    ∀ᵐ l : Fin n → ℝ ∂volume, ∀ hl : IsPosLengthVec l, IsUniquelyErgodicIET σ l hl :=
  h.1.mono fun _ hl hpos ↦ (hl hpos).1

/-- Lebesgue a.e. topological minimality extracted from `MasurVeechIntervalExchangeFor`. -/
theorem MasurVeechIntervalExchangeFor.ae_isMinimalIET {n : ℕ} {σ : Equiv.Perm (Fin n)}
    (h : MasurVeechIntervalExchangeFor σ) :
    ∀ᵐ l : Fin n → ℝ ∂volume, ∀ hl : IsPosLengthVec l, IsMinimalIET σ l hl :=
  h.1.mono fun _ hl hpos ↦ (hl hpos).2

/-- Unique ergodicity a.e. for Lebesgue measure restricted to `ietPositiveCone n`. -/
theorem MasurVeechIntervalExchangeFor.ae_restrict_isUniquelyErgodicIET {n : ℕ}
    {σ : Equiv.Perm (Fin n)} (h : MasurVeechIntervalExchangeFor σ) :
    ∀ᵐ l : Fin n → ℝ ∂(volume.restrict (ietPositiveCone n)),
      ∃ hl : IsPosLengthVec l, IsUniquelyErgodicIET σ l hl := by
  rw [ae_restrict_iff' (isOpen_ietPositiveCone n).measurableSet]
  filter_upwards [h.ae_isUniquelyErgodicIET] with l hl hmem
  exact ⟨mem_ietPositiveCone_iff.mp hmem, hl (mem_ietPositiveCone_iff.mp hmem)⟩

/-- Topological minimality a.e. for Lebesgue measure restricted to `ietPositiveCone n`. -/
theorem MasurVeechIntervalExchangeFor.ae_restrict_isMinimalIET {n : ℕ}
    {σ : Equiv.Perm (Fin n)} (h : MasurVeechIntervalExchangeFor σ) :
    ∀ᵐ l : Fin n → ℝ ∂(volume.restrict (ietPositiveCone n)),
      ∃ hl : IsPosLengthVec l, IsMinimalIET σ l hl := by
  rw [ae_restrict_iff' (isOpen_ietPositiveCone n).measurableSet]
  filter_upwards [h.ae_isMinimalIET] with l hl hmem
  exact ⟨mem_ietPositiveCone_iff.mp hmem, hl (mem_ietPositiveCone_iff.mp hmem)⟩

/-- Baire residuality of `ietGenericLocus σ` extracted from `MasurVeechIntervalExchangeFor`. -/
theorem MasurVeechIntervalExchangeFor.ietGenericLocus_mem_residual {n : ℕ}
    {σ : Equiv.Perm (Fin n)} (h : MasurVeechIntervalExchangeFor σ) :
    ietGenericLocus σ ∈ residual (ietPositiveCone n) := h.2

/-- Baire residuality of uniquely ergodic positive length vectors. -/
theorem MasurVeechIntervalExchangeFor.uniquelyErgodic_mem_residual {n : ℕ}
    {σ : Equiv.Perm (Fin n)} (h : MasurVeechIntervalExchangeFor σ) :
    {l : ietPositiveCone n | IsUniquelyErgodicIET σ l.val l.property} ∈ residual
        (ietPositiveCone n) :=
  mem_of_superset h.ietGenericLocus_mem_residual fun _ hl ↦ hl.1

/-- Baire residuality of minimal positive length vectors. -/
theorem MasurVeechIntervalExchangeFor.minimal_mem_residual {n : ℕ}
    {σ : Equiv.Perm (Fin n)} (h : MasurVeechIntervalExchangeFor σ) :
    {l : ietPositiveCone n | IsMinimalIET σ l.val l.property} ∈ residual (ietPositiveCone n) :=
  mem_of_superset h.ietGenericLocus_mem_residual fun _ hl ↦ hl.2

/-- Under `MasurVeechIntervalExchangeFor σ`, `ietGenericLocus σ` is dense in `ietPositiveCone n`. -/
theorem MasurVeechIntervalExchangeFor.dense_ietGenericLocus {n : ℕ} {σ : Equiv.Perm (Fin n)}
    (h : MasurVeechIntervalExchangeFor σ) : Dense (ietGenericLocus σ) :=
  dense_ietPositiveCone_of_ae_volume h.1

/-- Under `MasurVeechIntervalExchangeFor σ`, uniquely ergodic positive length vectors are dense. -/
theorem MasurVeechIntervalExchangeFor.dense_uniquelyErgodic {n : ℕ} {σ : Equiv.Perm (Fin n)}
    (h : MasurVeechIntervalExchangeFor σ) :
    Dense {l : ietPositiveCone n | IsUniquelyErgodicIET σ l.val l.property} :=
  dense_ietPositiveCone_of_ae_volume h.ae_isUniquelyErgodicIET

/-- Under `MasurVeechIntervalExchangeFor σ`, minimal positive length vectors are dense. -/
theorem MasurVeechIntervalExchangeFor.dense_minimal {n : ℕ} {σ : Equiv.Perm (Fin n)}
    (h : MasurVeechIntervalExchangeFor σ) :
    Dense {l : ietPositiveCone n | IsMinimalIET σ l.val l.property} :=
  dense_ietPositiveCone_of_ae_volume h.ae_isMinimalIET

/-- Under `MasurVeechIntervalExchangeFor σ`, `ietGenericLocus σ` is nonempty. -/
theorem MasurVeechIntervalExchangeFor.nonempty_ietGenericLocus {n : ℕ} {σ : Equiv.Perm (Fin n)}
    (h : MasurVeechIntervalExchangeFor σ) : (ietGenericLocus σ).Nonempty :=
  nonempty_ietPositiveCone_of_ae_volume h.1

/-- Under `MasurVeechIntervalExchangeFor σ`, `ietGenericLocus σ` intersected with `ℚ`-linearly
independent vectors is Baire residual in `ietPositiveCone n`. -/
theorem MasurVeechIntervalExchangeFor.inter_linearIndependent_mem_residual {n : ℕ}
    {σ : Equiv.Perm (Fin n)} (h : MasurVeechIntervalExchangeFor σ) :
    ietGenericLocus σ ∩ {l : ietPositiveCone n | LinearIndependent ℚ l.val} ∈
      residual (ietPositiveCone n) :=
  inter_mem h.ietGenericLocus_mem_residual (linearIndependent_rat_mem_residual_ietPositiveCone n)

/-- Under `MasurVeechIntervalExchangeFor σ`, `ietGenericLocus σ` intersected with `ℚ`-linearly
independent vectors is dense in `ietPositiveCone n`. -/
theorem MasurVeechIntervalExchangeFor.dense_inter_linearIndependent {n : ℕ}
    {σ : Equiv.Perm (Fin n)} (h : MasurVeechIntervalExchangeFor σ) :
    Dense (ietGenericLocus σ ∩ {l : ietPositiveCone n | LinearIndependent ℚ l.val}) := by
  have : BaireSpace (ietPositiveCone n) := baireSpace_ietPositiveCone n
  exact dense_of_mem_residual h.inter_linearIndependent_mem_residual

/-- Under `MasurVeechIntervalExchangeFor σ`, there exists a `ℚ`-linearly independent positive
length vector whose IET is both uniquely ergodic and minimal. -/
theorem MasurVeechIntervalExchangeFor.exists_uniquelyErgodic_and_ratLinearIndependent {n : ℕ}
    {σ : Equiv.Perm (Fin n)} (h : MasurVeechIntervalExchangeFor σ) :
    ∃ (l : Fin n → ℝ) (hl : IsPosLengthVec l),
      IsUniquelyErgodicIET σ l hl ∧ IsMinimalIET σ l hl ∧ LinearIndependent ℚ l := by
  have : Nonempty (ietPositiveCone n) := (nonempty_ietPositiveCone n).to_subtype
  rcases h.dense_inter_linearIndependent.nonempty with ⟨⟨l, hl⟩, hgen, hli⟩
  rcases mem_ietGenericLocus_iff.mp hgen with ⟨hue, hmin⟩
  exact ⟨l, mem_ietPositiveCone_iff.mp hl, hue, hmin, hli⟩

end PositiveConeAndLoci

/-! ### 3. Inverse-Permutation Duality and Sharp Necessity Counterexamples -/

section DualityAndNecessity

private lemma isPosLengthVec_comp {n : ℕ} {l : Fin n → ℝ} (hl : IsPosLengthVec l)
    (τ : Equiv.Perm (Fin n)) : IsPosLengthVec (l ∘ τ) :=
  fun k ↦ hl.pos (τ k)

private def ietDomainCompSymmHomeomorph {n : ℕ} (σ : Equiv.Perm (Fin n)) (l : Fin n → ℝ) :
    ietInterval l ≃ₜ ietInterval (l ∘ σ.symm) where
  toEquiv := Set.equivOfEq (by rw [ietInterval_def, ietInterval_def, ietTotalLength_comp_perm])
  continuous_toFun := continuous_subtypeVal.subtype_mk _
  continuous_invFun := continuous_subtypeVal.subtype_mk _

private lemma ietDomainCompSymmHomeomorph_conj {n : ℕ} (σ : Equiv.Perm (Fin n)) (l : Fin n → ℝ)
    {hl : IsPosLengthVec l} (x : ietInterval l) :
    ietDomainCompSymmHomeomorph σ l ((ietEquiv σ l hl).symm x) =
      ietEquiv σ.symm (l ∘ σ.symm) (isPosLengthVec_comp hl σ.symm)
        (ietDomainCompSymmHomeomorph σ l x) :=
  Subtype.ext (ietMap_swap_stdPermPair_eq σ hl.nonneg x.val)

private lemma zpow_ietDomainCompSymmHomeomorph {n : ℕ} (σ : Equiv.Perm (Fin n)) (l : Fin n → ℝ)
    {hl : IsPosLengthVec l} (x : ietInterval l) (m : ℤ) :
    ietDomainCompSymmHomeomorph σ l (((ietEquiv σ l hl) ^ (-m)) x) =
      ((ietEquiv σ.symm (l ∘ σ.symm) (isPosLengthVec_comp hl σ.symm)) ^ m)
        (ietDomainCompSymmHomeomorph σ l x) := by
  induction m using Int.induction_on with
  | zero => simp
  | succ k ih =>
    have h1 : (-(k : ℤ) - 1 : ℤ) = -1 + -(k : ℤ) := by ring
    have h2 : ((k : ℤ) + 1 : ℤ) = 1 + (k : ℤ) := by ring
    rw [neg_add, ← sub_eq_add_neg, h1, zpow_add, zpow_neg_one, Equiv.Perm.mul_apply,
      Equiv.Perm.inv_def, ietDomainCompSymmHomeomorph_conj σ l, ih, h2, zpow_add, zpow_one,
      Equiv.Perm.mul_apply]
  | pred k ih =>
    have h1 : (-(-(k : ℤ) - 1) : ℤ) = 1 + -(-(k : ℤ)) := by ring
    have h2 : (-(k : ℤ) - 1 : ℤ) = -1 + -(k : ℤ) := by ring
    rw [h1, zpow_add, zpow_one, Equiv.Perm.mul_apply, h2, zpow_add, zpow_neg_one,
      Equiv.Perm.mul_apply, Equiv.Perm.inv_def]
    apply (ietEquiv σ.symm (l ∘ σ.symm) (isPosLengthVec_comp hl σ.symm)).injective
    rw [Equiv.apply_symm_apply, ← ih, ← ietDomainCompSymmHomeomorph_conj σ l (hl := hl),
      Equiv.symm_apply_apply]

private lemma isMinimalIET_congr {n : ℕ} {σ₁ σ₂ : Equiv.Perm (Fin n)} {l₁ l₂ : Fin n → ℝ}
    (hl₁ : IsPosLengthVec l₁) (hl₂ : IsPosLengthVec l₂) (hσ : σ₁ = σ₂) (hl : l₁ = l₂) :
    IsMinimalIET σ₁ l₁ hl₁ ↔ IsMinimalIET σ₂ l₂ hl₂ := by subst hσ; subst hl; rfl

private lemma isUniquelyErgodicIET_congr {n : ℕ} {σ₁ σ₂ : Equiv.Perm (Fin n)} {l₁ l₂ : Fin n → ℝ}
    (hl₁ : IsPosLengthVec l₁) (hl₂ : IsPosLengthVec l₂) (hσ : σ₁ = σ₂) (hl : l₁ = l₂) :
    IsUniquelyErgodicIET σ₁ l₁ hl₁ ↔ IsUniquelyErgodicIET σ₂ l₂ hl₂ := by subst hσ; subst hl; rfl

/-- Inverse-permutation duality for topological minimality: `T_{(σ⁻¹, l ∘ σ⁻¹)}` is minimal iff
`T_{(σ, l)}` is minimal. -/
theorem isMinimalIET_symm_iff {n : ℕ} (σ : Equiv.Perm (Fin n)) (l : Fin n → ℝ)
    (hl : IsPosLengthVec l) :
    IsMinimalIET σ.symm (l ∘ σ.symm) (fun k ↦ hl.pos (σ.symm k)) ↔ IsMinimalIET σ l hl := by
  have hf : ∀ (τ : Equiv.Perm (Fin n)) (l' : Fin n → ℝ) (hl' : IsPosLengthVec l'),
      IsMinimalIET τ l' hl' → IsMinimalIET τ.symm (l' ∘ τ.symm) (isPosLengthVec_comp hl' τ.symm) :=
    fun τ l' hl' ⟨hne, hmin⟩ ↦ by
      let e := ietDomainCompSymmHomeomorph τ l'
      refine ⟨hne.imp fun x hx ↦ by
        simpa only [ietInterval_def, ietTotalLength_comp_perm] using hx, fun y ↦ ?_⟩
      let x := e.symm y
      have hrange : (range fun m : ℤ ↦
          ((ietEquiv τ.symm (l' ∘ τ.symm) (isPosLengthVec_comp hl' τ.symm)) ^ m) (e x)) =
          e '' range (fun m : ℤ ↦ ((ietEquiv τ l' hl') ^ m) x) := by
        ext z; simp only [mem_range, mem_image, exists_exists_eq_and]
        exact ⟨fun ⟨m, hm⟩ ↦ ⟨-m, by rw [zpow_ietDomainCompSymmHomeomorph τ l' (hl := hl'), hm]⟩,
          fun ⟨m, hm⟩ ↦ ⟨-m, by
            rw [← zpow_ietDomainCompSymmHomeomorph τ l' (hl := hl'), neg_neg, hm]⟩⟩
      rw [← e.apply_symm_apply y, show e (e.symm y) = e x from rfl, hrange]
      exact e.surjective.denseRange.dense_image e.continuous (hmin x)
  exact ⟨fun h ↦ (isMinimalIET_congr _ hl (Equiv.symm_symm σ) (by ext i; simp)).mp
    (hf σ.symm (l ∘ σ.symm) (isPosLengthVec_comp hl σ.symm) h), hf σ l hl⟩

private lemma measurePreserving_ietEquiv_symm_iff {n : ℕ} (σ : Equiv.Perm (Fin n))
    (l : Fin n → ℝ) (hl : IsPosLengthVec l) (μ : Measure (ietInterval l)) :
    MeasurePreserving (ietEquiv σ l hl).symm μ μ ↔ MeasurePreserving (ietEquiv σ l hl) μ μ := by
  have hm := measurable_ietEquiv σ l hl; have hms := measurable_ietEquiv_symm σ l hl
  refine ⟨fun h ↦ ⟨hm, ?_⟩, fun h ↦ ⟨hms, ?_⟩⟩
  · calc Measure.map (ietEquiv σ l hl) μ
        = Measure.map (ietEquiv σ l hl) (Measure.map (ietEquiv σ l hl).symm μ) := by rw [h.map_eq]
      _ = Measure.map ((ietEquiv σ l hl) ∘ (ietEquiv σ l hl).symm) μ := Measure.map_map hm hms
      _ = μ := by simp
  · calc Measure.map (ietEquiv σ l hl).symm μ
        = Measure.map (ietEquiv σ l hl).symm (Measure.map (ietEquiv σ l hl) μ) := by rw [h.map_eq]
      _ = Measure.map ((ietEquiv σ l hl).symm ∘ (ietEquiv σ l hl)) μ := Measure.map_map hms hm
      _ = μ := by simp

/-- Inverse-permutation duality for unique ergodicity: `T_{(σ⁻¹, l ∘ σ⁻¹)}` is uniquely ergodic
iff `T_{(σ, l)}` is uniquely ergodic. -/
theorem isUniquelyErgodicIET_symm_iff {n : ℕ} (σ : Equiv.Perm (Fin n)) (l : Fin n → ℝ)
    (hl : IsPosLengthVec l) :
    IsUniquelyErgodicIET σ.symm (l ∘ σ.symm) (fun k ↦ hl.pos (σ.symm k)) ↔
      IsUniquelyErgodicIET σ l hl := by
  let e := ietDomainCompSymmHomeomorph σ l
  have hconj : Semiconj e (ietEquiv σ l hl).symm
      (ietEquiv σ.symm (l ∘ σ.symm) (isPosLengthVec_comp hl σ.symm)) :=
    ietDomainCompSymmHomeomorph_conj σ l
  change MeasureTheory.IsUniquelyErgodic
      (ietEquiv σ.symm (l ∘ σ.symm) (isPosLengthVec_comp hl σ.symm)) ↔
    MeasureTheory.IsUniquelyErgodic (ietEquiv σ l hl)
  rw [← e.isUniquelyErgodic_iff_of_semiconj hconj, MeasureTheory.isUniquelyErgodic_iff,
    MeasureTheory.isUniquelyErgodic_iff]
  exact existsUnique_congr fun μ ↦ and_congr_left fun _ ↦
    measurePreserving_ietEquiv_symm_iff σ l hl μ

private def ietPositiveConePermHomeomorph {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    ietPositiveCone n ≃ₜ ietPositiveCone n where
  toFun l := ⟨fun k ↦ l.val (σ.symm k), isPosLengthVec_comp l.property σ.symm⟩
  invFun l := ⟨fun k ↦ l.val (σ k), isPosLengthVec_comp l.property σ⟩
  left_inv l := by ext i; simp
  right_inv l := by ext i; simp
  continuous_toFun := (continuous_pi fun k ↦ (continuous_apply (σ.symm k)).comp
    (continuous_subtypeVal : Continuous (Subtype.val : ietPositiveCone n → Fin n → ℝ))).subtype_mk
    _
  continuous_invFun := (continuous_pi fun k ↦ (continuous_apply (σ k)).comp
    (continuous_subtypeVal : Continuous (Subtype.val : ietPositiveCone n → Fin n → ℝ))).subtype_mk
    _

/-- Symmetry of `MasurVeechIntervalExchangeFor` under permutation inversion: `σ⁻¹` satisfies
`MasurVeechIntervalExchangeFor` iff `σ` does. -/
theorem masurVeechIntervalExchangeFor_symm_iff {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    MasurVeechIntervalExchangeFor σ.symm ↔ MasurVeechIntervalExchangeFor σ := by
  have hpair : ∀ {l₁ l₂ : Fin n → ℝ} (hl₁ : IsPosLengthVec l₁) (hl₂ : IsPosLengthVec l₂)
      (τ : Equiv.Perm (Fin n)), l₁ = l₂ ∘ τ →
      ((IsUniquelyErgodicIET τ l₁ hl₁ ∧ IsMinimalIET τ l₁ hl₁) ↔
        (IsUniquelyErgodicIET τ.symm l₂ hl₂ ∧ IsMinimalIET τ.symm l₂ hl₂)) := by
    intro l₁ l₂ hl₁ hl₂ τ hl_eq
    refine and_congr ?_ ?_
    · exact (isUniquelyErgodicIET_congr hl₁ (isPosLengthVec_comp hl₂ τ) rfl hl_eq).trans <|
        (isUniquelyErgodicIET_symm_iff τ (l₂ ∘ τ) (isPosLengthVec_comp hl₂ τ)).symm.trans <|
          isUniquelyErgodicIET_congr _ hl₂ rfl (by ext i; simp)
    · exact (isMinimalIET_congr hl₁ (isPosLengthVec_comp hl₂ τ) rfl hl_eq).trans <|
        (isMinimalIET_symm_iff τ (l₂ ∘ τ) (isPosLengthVec_comp hl₂ τ)).symm.trans <|
          isMinimalIET_congr _ hl₂ rfl (by ext i; simp)
  have hf : ∀ τ : Equiv.Perm (Fin n),
      MasurVeechIntervalExchangeFor τ → MasurVeechIntervalExchangeFor τ.symm := fun τ h ↦ by
    rw [masurVeechIntervalExchangeFor_iff] at h ⊢
    refine ⟨?_, ?_⟩
    · have hmp : MeasurePreserving (fun l : Fin n → ℝ ↦ l ∘ τ) volume volume := by
        have heq : (fun l : Fin n → ℝ ↦ l ∘ τ) =
            MeasurableEquiv.arrowCongr' τ.symm (MeasurableEquiv.refl ℝ) := by
          ext l i; simp [MeasurableEquiv.arrowCongr', Equiv.arrowCongr']
        rw [heq]; exact volume_preserving_arrowCongr' τ.symm (MeasurableEquiv.refl ℝ)
          (MeasurePreserving.id volume)
      filter_upwards [hmp.quasiMeasurePreserving.ae h.1] with l hl hpos
      exact (hpair (isPosLengthVec_comp hpos τ) hpos τ rfl).mp (hl (isPosLengthVec_comp hpos τ))
    · let Φ := ietPositiveConePermHomeomorph τ.symm
      have hpre : Φ ⁻¹' ietGenericLocus τ = ietGenericLocus τ.symm := by
        ext l; simp only [mem_preimage, mem_ietGenericLocus_iff]
        exact hpair (Φ l).property l.property τ (by ext k; simp [Φ, ietPositiveConePermHomeomorph])
      rw [← hpre]; exact tendsto_residual_of_isOpenMap Φ.continuous Φ.isOpenMap h.2
  exact ⟨fun h ↦ (masurVeechIntervalExchangeFor_iff).mpr
    (by simpa using (masurVeechIntervalExchangeFor_iff).mp (hf σ.symm h)), hf σ⟩

/-- On `Fin 0`, `ietInterval l = [0, 0) = ∅`, so no IET is minimal. -/
theorem not_isMinimalIET_fin_zero (σ : Equiv.Perm (Fin 0)) (l : Fin 0 → ℝ)
    (hl : IsPosLengthVec l) : ¬ IsMinimalIET σ l hl := by
  rintro ⟨⟨x, hx⟩, _⟩
  rw [mem_ietInterval_iff, ietTotalLength_apply, Finset.univ_eq_empty, Finset.sum_empty] at hx
  exact lt_irrefl 0 (hx.1.trans_lt hx.2)

/-- On `Fin 0`, `ietInterval l = [0, 0) = ∅` admits no probability measure, so no IET is uniquely
ergodic. -/
theorem not_isUniquelyErgodicIET_fin_zero (σ : Equiv.Perm (Fin 0)) (l : Fin 0 → ℝ)
    (hl : IsPosLengthVec l) : ¬ IsUniquelyErgodicIET σ l hl := by
  intro hue; rcases hue.nonempty with ⟨⟨x, hx⟩⟩
  rw [mem_ietInterval_iff, ietTotalLength_apply, Finset.univ_eq_empty, Finset.sum_empty] at hx
  exact lt_irrefl 0 (hx.1.trans_lt hx.2)

/-- On `Fin 0`, `ietGenericLocus σ` is empty. -/
theorem ietGenericLocus_fin_zero_eq_empty (σ : Equiv.Perm (Fin 0)) : ietGenericLocus σ = ∅ := by
  ext l; simp only [mem_ietGenericLocus_iff, mem_empty_iff_false, iff_false, not_and]
  exact fun hue _ ↦ not_isUniquelyErgodicIET_fin_zero σ l.val l.property hue

/-- No permutation on `Fin 0` satisfies `MasurVeechIntervalExchangeFor`. -/
theorem not_masurVeechIntervalExchangeFor_fin_zero (σ : Equiv.Perm (Fin 0)) :
    ¬ MasurVeechIntervalExchangeFor σ := fun h ↦ by
  rcases h.nonempty_ietGenericLocus with ⟨l, hl⟩
  rw [ietGenericLocus_fin_zero_eq_empty σ] at hl; exact notMem_empty l hl

/-- On `Fin 1`, every interval exchange `ietEquiv σ l hl` is the identity on `[0, l 0)`. -/
theorem ietEquiv_fin_one_apply (σ : Equiv.Perm (Fin 1)) (l : Fin 1 → ℝ) (hl : IsPosLengthVec l)
    (x : ietInterval l) : ietEquiv σ l hl x = x := by
  have hx : (x : ℝ) ∈ ⋃ i : Fin 1, ietTopSubinterval (stdPermPair σ) l i := by
    rw [iUnion_ietTopSubinterval (stdPermPair σ) hl.nonneg]; exact x.property
  rcases mem_iUnion.mp hx with ⟨i, hi⟩; rw [Subsingleton.elim i 0] at hi
  have hzero : ∀ π : PermPair (Fin 1), ietTopLeft π l 0 = 0 := fun π ↦ by
    rw [ietTopLeft_def]
    exact Finset.sum_eq_zero fun β hβ ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hβ
      rw [Subsingleton.elim β 0] at hβ; exact absurd hβ (lt_irrefl _)
  have htr : ietTranslationVec (stdPermPair σ) l 0 = 0 := by
    rw [ietTranslationVec_apply, hzero, hzero, sub_self]
  exact Subtype.ext (by
    rw [coe_ietEquiv_apply, ietMap_of_mem_ietTopSubinterval hl.nonneg hi, htr, add_zero])

/-- On `Fin 1`, no IET is topologically minimal. -/
theorem not_isMinimalIET_fin_one (σ : Equiv.Perm (Fin 1)) (l : Fin 1 → ℝ)
    (hl : IsPosLengthVec l) : ¬ IsMinimalIET σ l hl := by
  intro ⟨_, hmin⟩
  have hid : ietEquiv σ l hl = 1 := Equiv.ext (ietEquiv_fin_one_apply σ l hl)
  have htot : ietTotalLength l = l 0 := by simp [ietTotalLength_apply]
  let x₀ : ietInterval l := ⟨0, mem_ietInterval_iff.mpr ⟨le_rfl, hl.ietTotalLength_pos⟩⟩
  let U : Set (ietInterval l) := {y : ietInterval l | l 0 / 2 < y.val}
  have hUne : U.Nonempty :=
    ⟨⟨3 * l 0 / 4, mem_ietInterval_iff.mpr ⟨by linarith [hl.pos 0], by linarith [hl.pos 0]⟩⟩,
      by change l 0 / 2 < 3 * l 0 / 4; linarith [hl.pos 0]⟩
  obtain ⟨y, hyU, ⟨k, hk⟩⟩ := dense_iff_inter_open.mp (hmin x₀) U
    (isOpen_Ioi.preimage continuous_subtypeVal) hUne
  simp only [hid, one_zpow, Equiv.Perm.coe_one, id_eq] at hk
  subst hk; change l 0 / 2 < (0 : ℝ) at hyU; linarith [hl.pos 0]

/-- On `Fin 1`, no IET is uniquely ergodic (distinct Dirac measures are invariant). -/
theorem not_isUniquelyErgodicIET_fin_one (σ : Equiv.Perm (Fin 1)) (l : Fin 1 → ℝ)
    (hl : IsPosLengthVec l) : ¬ IsUniquelyErgodicIET σ l hl := by
  intro hue
  have hid : (ietEquiv σ l hl : ietInterval l → ietInterval l) = id :=
    funext (ietEquiv_fin_one_apply σ l hl)
  have htot : ietTotalLength l = l 0 := by simp [ietTotalLength_apply]
  let x₀ : ietInterval l := ⟨0, mem_ietInterval_iff.mpr ⟨le_rfl, by linarith [hl.pos 0]⟩⟩
  let x₁ : ietInterval l :=
    ⟨l 0 / 2, mem_ietInterval_iff.mpr ⟨by linarith [hl.pos 0], by linarith [hl.pos 0]⟩⟩
  have hne : x₀ ≠ x₁ := fun heq ↦ by
    have : (0 : ℝ) = l 0 / 2 := congrArg Subtype.val heq; linarith [hl.pos 0]
  have heq : Measure.dirac x₀ = Measure.dirac x₁ := hue.measure_eq
    (by rw [hid]; exact MeasurePreserving.id _) inferInstance
    (by rw [hid]; exact MeasurePreserving.id _) inferInstance
  have h1 := congrArg (fun μ : Measure (ietInterval l) ↦ μ {x₀}) heq
  simp [Measure.dirac_apply' _ (measurableSet_singleton x₀), hne.symm] at h1

/-- On `Fin 1`, `ietGenericLocus σ` is empty. -/
theorem ietGenericLocus_fin_one_eq_empty (σ : Equiv.Perm (Fin 1)) : ietGenericLocus σ = ∅ := by
  ext l; simp only [mem_ietGenericLocus_iff, mem_empty_iff_false, iff_false, not_and]
  exact fun hue _ ↦ not_isUniquelyErgodicIET_fin_one σ l.val l.property hue

/-- No permutation on `Fin 1` satisfies `MasurVeechIntervalExchangeFor`. -/
theorem not_masurVeechIntervalExchangeFor_fin_one (σ : Equiv.Perm (Fin 1)) :
    ¬ MasurVeechIntervalExchangeFor σ := fun h ↦ by
  rcases h.nonempty_ietGenericLocus with ⟨l, hl⟩
  rw [ietGenericLocus_fin_one_eq_empty σ] at hl; exact notMem_empty l hl

private lemma exists_invariant_prefix_of_not_isIrreducibleIETPerm {n : ℕ} {σ : Equiv.Perm (Fin n)}
    (hred : ¬ IsIrreducibleIETPerm σ) {l : Fin n → ℝ} (hl : IsPosLengthVec l) :
    ∃ c : ℝ, 0 < c ∧ c < ietTotalLength l ∧
      (ietEquiv σ l hl) ⁻¹' {x : ietInterval l | x.val < c} = {x : ietInterval l | x.val < c} := by
  rw [isIrreducibleIETPerm_def, isIrreduciblePermPair_iff] at hred; push Not at hred
  rcases hred with ⟨k, hk1, hkn, hset⟩; rw [Fintype.card_fin] at hkn
  have hiff : ∀ i : Fin n, (i : ℕ) < k ↔ (σ i : ℕ) < k := fun i ↦ by
    simpa only [Set.mem_ofPred_eq, stdPermPair_top_val, stdPermPair_bot_val] using
      Set.ext_iff.mp hset i
  let P : Finset (Fin n) := Finset.univ.filter fun j : Fin n ↦ (j : ℕ) < k
  let c : ℝ := ∑ i ∈ P, l i
  have hc_pos : 0 < c := Finset.sum_pos' (fun i _ ↦ (hl.pos i).le)
    ⟨⟨0, by omega⟩, by simp only [P, Finset.mem_filter, Finset.mem_univ, true_and]; omega,
      hl.pos ⟨0, by omega⟩⟩
  have hc_lt : c < ietTotalLength l := by
    rw [ietTotalLength_apply]
    have hsplit := Finset.sum_sdiff (Finset.filter_subset (fun j : Fin n ↦ (j : ℕ) < k) .univ)
      (f := l)
    have hrem : 0 < ∑ i ∈ Finset.univ \ P, l i := Finset.sum_pos' (fun i _ ↦ (hl.pos i).le)
      ⟨⟨k, hkn⟩, by simp [P], hl.pos ⟨k, hkn⟩⟩
    linarith
  have hbound : ∀ (π : PermPair (Fin n)), (∀ j : Fin n, (π.top j : ℕ) < k ↔ (j : ℕ) < k) →
      (∀ i : Fin n, (i : ℕ) < k → ietTopRight π l i ≤ c) ∧
      (∀ i : Fin n, k ≤ (i : ℕ) → c ≤ ietTopLeft π l i) := fun π hπ ↦
    ⟨fun i hi ↦ by
      rw [ietTopRight_def]; refine Finset.sum_le_sum_of_subset_of_nonneg (fun j hj ↦ ?_)
        (fun j _ _ ↦ (hl.pos j).le)
      simp only [P, Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_def] at hj ⊢
      exact (hπ j).mp (lt_of_le_of_lt hj ((hπ i).mpr hi)),
     fun i hi ↦ by
      have hπi : k ≤ (π.top i : ℕ) := by
        by_contra hlt; exact absurd ((hπ i).mp (not_le.mp hlt)) (not_lt.mpr hi)
      rw [ietTopLeft_def]; refine Finset.sum_le_sum_of_subset_of_nonneg (fun j hj ↦ ?_)
        (fun j _ _ ↦ (hl.pos j).le)
      simp only [P, Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def] at hj ⊢
      exact lt_of_lt_of_le ((hπ j).mpr hj) hπi⟩
  obtain ⟨htop_lt, htop_ge⟩ := hbound (stdPermPair σ) fun _ ↦ Iff.rfl
  obtain ⟨hbot_lt, hbot_ge⟩ := hbound (stdPermPair σ).swap fun j ↦ (hiff j).symm
  refine ⟨c, hc_pos, hc_lt, Set.ext fun x ↦ ?_⟩
  have hxmem : (x : ℝ) ∈ ⋃ i : Fin n, ietTopSubinterval (stdPermPair σ) l i := by
    rw [iUnion_ietTopSubinterval (stdPermPair σ) hl.nonneg]; exact x.property
  rcases mem_iUnion.mp hxmem with ⟨i, hxi⟩
  have hTxi := ietMap_mem_ietBotSubinterval hl.nonneg hxi
  rw [← ietTopSubinterval_swap, mem_ietTopSubinterval_iff] at hTxi
  rw [mem_ietTopSubinterval_iff] at hxi
  simp only [mem_preimage, Set.mem_ofPred_eq, coe_ietEquiv_apply]
  by_cases hik : (i : ℕ) < k
  · exact iff_of_true (lt_of_lt_of_le hTxi.2 (hbot_lt i hik)) (lt_of_lt_of_le hxi.2 (htop_lt i hik))
  · exact iff_of_false (not_lt.mpr ((hbot_ge i (not_lt.mp hik)).trans hTxi.1))
      (not_lt.mpr ((htop_ge i (not_lt.mp hik)).trans hxi.1))

/-- Unique ergodicity of `T_{(σ, l)}` implies irreducibility of `σ`. -/
theorem IsUniquelyErgodicIET.isIrreducibleIETPerm {n : ℕ} {σ : Equiv.Perm (Fin n)}
    {l : Fin n → ℝ} {hl : IsPosLengthVec l} (hue : IsUniquelyErgodicIET σ l hl) :
    IsIrreducibleIETPerm σ := by
  by_contra hred
  obtain ⟨c, hc0, hcL, hinv⟩ := exists_invariant_prefix_of_not_isIrreducibleIETPerm hred hl
  have hne : NeZero n := ⟨by rintro rfl; exact not_isUniquelyErgodicIET_fin_zero σ l hl hue⟩
  have herg := ergodic_ietProbMeasure_of_isUniquelyErgodicIET hue
  let A : Set (ietInterval l) := {x : ietInterval l | x.val < c}
  have hAm : MeasurableSet A := measurableSet_lt measurable_subtypeVal measurable_const
  rcases herg.measure_self_or_compl_eq_zero hAm.nullMeasurableSet (by rw [hinv]) with hA0 | hAc0
  · have hval : Subtype.val '' A = Set.Ico 0 c := by
      ext y
      simp only [A, mem_image, Set.mem_ofPred_eq, Subtype.exists, mem_ietInterval_iff, mem_Ico]
      exact ⟨fun ⟨_, ⟨hz0, _⟩, hzc, hzy⟩ ↦ hzy ▸ ⟨hz0, hzc⟩,
        fun ⟨hy0, hyc⟩ ↦ ⟨y, ⟨hy0, hyc.trans hcL⟩, hyc, rfl⟩⟩
    rw [ietSubtypeNormalizedVolume_apply l hAm, hval, Real.volume_Ico, sub_zero,
      mul_eq_zero] at hA0
    exact hA0.elim (ENNReal.inv_ne_zero.mpr ENNReal.ofReal_ne_top) (ENNReal.ofReal_pos.mpr hc0).ne'
  · have hval : Subtype.val '' Aᶜ = Set.Ico c (ietTotalLength l) := by
      ext y; simp only [A, mem_image, mem_compl_iff, Set.mem_ofPred_eq, not_lt, Subtype.exists,
        mem_ietInterval_iff, mem_Ico]
      exact ⟨fun ⟨_, ⟨_, hzL⟩, hzc, hzy⟩ ↦ hzy ▸ ⟨hzc, hzL⟩,
        fun ⟨hyc, hyL⟩ ↦ ⟨y, ⟨hc0.le.trans hyc, hyL⟩, hyc, rfl⟩⟩
    rw [ietSubtypeNormalizedVolume_apply l hAm.compl, hval, Real.volume_Ico, mul_eq_zero] at hAc0
    exact hAc0.elim (ENNReal.inv_ne_zero.mpr ENNReal.ofReal_ne_top)
      (ENNReal.ofReal_pos.mpr (sub_pos.mpr hcL)).ne'

/-- Topological minimality of `T_{(σ, l)}` implies irreducibility of `σ`. -/
theorem IsMinimalIET.isIrreducibleIETPerm {n : ℕ} {σ : Equiv.Perm (Fin n)}
    {l : Fin n → ℝ} {hl : IsPosLengthVec l} (hmin : IsMinimalIET σ l hl) :
    IsIrreducibleIETPerm σ := by
  by_contra hred
  obtain ⟨c, hc0, hcL, hinv⟩ := exists_invariant_prefix_of_not_isIrreducibleIETPerm hred hl
  let A : Set (ietInterval l) := {x : ietInterval l | x.val < c}
  have hmaps : ∀ x : ietInterval l, (ietEquiv σ l hl x ∈ A) ↔ (x ∈ A) := fun x ↦ by
    simpa only [mem_preimage] using Set.ext_iff.mp hinv x
  have hzpow : ∀ (m : ℤ) (x : ietInterval l), x ∈ A → ((ietEquiv σ l hl) ^ m) x ∈ A := by
    intro m x hx
    induction m using Int.induction_on with
    | zero => simpa using hx
    | succ k ih =>
      rw [add_comm, zpow_add, zpow_one, Equiv.Perm.mul_apply]; exact (hmaps _).mpr ih
    | pred k ih =>
      rw [sub_eq_add_neg, add_comm, zpow_add, zpow_neg_one, Equiv.Perm.mul_apply,
        Equiv.Perm.inv_def]
      exact (hmaps _).mp (by simpa only [Equiv.apply_symm_apply] using ih)
  let x₀ : ietInterval l := ⟨0, mem_ietInterval_iff.mpr ⟨le_rfl, hc0.trans hcL⟩⟩
  let U : Set (ietInterval l) := {y : ietInterval l | c < y.val}
  have hUne : U.Nonempty := ⟨⟨(c + ietTotalLength l) / 2,
    mem_ietInterval_iff.mpr ⟨by linarith, by linarith⟩⟩,
    by change c < (c + ietTotalLength l) / 2; linarith⟩
  obtain ⟨y, hyU, ⟨k, hk⟩⟩ := dense_iff_inter_open.mp (hmin.2 x₀) U
    (isOpen_Ioi.preimage continuous_subtypeVal) hUne
  have hyA : y ∈ A := hk ▸ hzpow k x₀ hc0
  change y.val < c at hyA; change c < y.val at hyU; linarith

/-- For any reducible permutation `σ`, `ietGenericLocus σ` is empty. -/
theorem ietGenericLocus_eq_empty_of_not_isIrreducibleIETPerm {n : ℕ} {σ : Equiv.Perm (Fin n)}
    (hred : ¬ IsIrreducibleIETPerm σ) : ietGenericLocus σ = ∅ := by
  ext l; simp only [mem_ietGenericLocus_iff, mem_empty_iff_false, iff_false, not_and]
  exact fun hue _ ↦ hred hue.isIrreducibleIETPerm

/-- Any reducible permutation fails `MasurVeechIntervalExchangeFor`. -/
theorem not_masurVeechIntervalExchangeFor_of_not_isIrreducibleIETPerm {n : ℕ}
    {σ : Equiv.Perm (Fin n)} (hred : ¬ IsIrreducibleIETPerm σ) :
    ¬ MasurVeechIntervalExchangeFor σ := fun h ↦ by
  rcases h.nonempty_ietGenericLocus with ⟨l, hl⟩
  rw [ietGenericLocus_eq_empty_of_not_isIrreducibleIETPerm hred] at hl; exact notMem_empty l hl

/-- Sharp lower bound on the number of subintervals: `MasurVeechIntervalExchangeFor σ` forces
`2 ≤ n`. -/
theorem MasurVeechIntervalExchangeFor.two_le {n : ℕ} {σ : Equiv.Perm (Fin n)}
    (h : MasurVeechIntervalExchangeFor σ) : 2 ≤ n := by
  match n, σ, h with
  | 0, σ, h => exact False.elim (not_masurVeechIntervalExchangeFor_fin_zero σ h)
  | 1, σ, h => exact False.elim (not_masurVeechIntervalExchangeFor_fin_one σ h)
  | m + 2, _, _ => omega

/-- Necessity of permutation irreducibility for `MasurVeechIntervalExchangeFor`. -/
theorem MasurVeechIntervalExchangeFor.isIrreducibleIETPerm {n : ℕ} {σ : Equiv.Perm (Fin n)}
    (h : MasurVeechIntervalExchangeFor σ) : IsIrreducibleIETPerm σ := by
  rcases h.nonempty_ietGenericLocus with ⟨l, hl⟩
  exact (mem_ietGenericLocus_iff.mp hl).1.isIrreducibleIETPerm

/-- Explicit non-identity reducible negative witness on `Fin 3`: `Equiv.swap 1 2` fails
`MasurVeechIntervalExchangeFor`. -/
theorem not_masurVeechIntervalExchangeFor_swap_one_two_fin_three :
    ¬ MasurVeechIntervalExchangeFor (Equiv.swap (1 : Fin 3) 2) :=
  not_masurVeechIntervalExchangeFor_of_not_isIrreducibleIETPerm
    not_isIrreducibleIETPerm_swap_one_two_fin_three

end DualityAndNecessity

/-! ### 4. Complete Unconditional Two-Interval (`Fin 2`) Classification -/

section TwoIntervalClassification

private lemma ietTotalLength_fin_two (l : Fin 2 → ℝ) : ietTotalLength l = l 0 + l 1 := by
  rw [ietTotalLength_apply, Fin.sum_univ_two]

private lemma ietMap_swap_fin_two_of_lt {l : Fin 2 → ℝ} (hl : IsPosLengthVec l) {x : ℝ}
    (hx0 : 0 ≤ x) (hxl0 : x < l 0) :
    ietMap (stdPermPair (Equiv.swap (0 : Fin 2) 1)) l x = x + l 1 := by
  have htl0 : ietTopLeft (stdPermPair (Equiv.swap (0 : Fin 2) 1)) l 0 = 0 := by
    rw [ietTopLeft_def]; exact Finset.sum_eq_zero fun β hβ ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def,
        stdPermPair_top_val] at hβ; omega
  have hbl0 : ietTopLeft (stdPermPair (Equiv.swap (0 : Fin 2) 1)).swap l 0 = l 1 := by
    rw [ietTopLeft_def]
    have hflt : (Finset.univ.filter fun β : Fin 2 ↦
        (stdPermPair (Equiv.swap (0 : Fin 2) 1)).swap.top β <
          (stdPermPair (Equiv.swap (0 : Fin 2) 1)).swap.top 0) = {1} := by
      ext β; fin_cases β <;> decide
    rw [hflt, Finset.sum_singleton]
  have hxsub : x ∈ ietTopSubinterval (stdPermPair (Equiv.swap (0 : Fin 2) 1)) l 0 := by
    rw [mem_ietTopSubinterval_iff, ietTopRight_eq_add, htl0, zero_add]; exact ⟨hx0, hxl0⟩
  rw [ietMap_of_mem_ietTopSubinterval hl.nonneg hxsub, ietTranslationVec_apply, hbl0, htl0,
    sub_zero]

private lemma ietMap_swap_fin_two_of_le {l : Fin 2 → ℝ} (hl : IsPosLengthVec l) {x : ℝ}
    (hxl0 : l 0 ≤ x) (hxL : x < l 0 + l 1) :
    ietMap (stdPermPair (Equiv.swap (0 : Fin 2) 1)) l x = x - l 0 := by
  have htl1 : ietTopLeft (stdPermPair (Equiv.swap (0 : Fin 2) 1)) l 1 = l 0 := by
    rw [ietTopLeft_def]
    have hflt : (Finset.univ.filter fun β : Fin 2 ↦
        (stdPermPair (Equiv.swap (0 : Fin 2) 1)).top β <
          (stdPermPair (Equiv.swap (0 : Fin 2) 1)).top 1) = {0} := by
      ext β; fin_cases β <;> decide
    rw [hflt, Finset.sum_singleton]
  have hbl1 : ietTopLeft (stdPermPair (Equiv.swap (0 : Fin 2) 1)).swap l 1 = 0 := by
    rw [ietTopLeft_def]; exact Finset.sum_eq_zero fun β hβ ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, PermPair.swap_top, Fin.lt_def,
        stdPermPair_bot_val] at hβ
      have : (Equiv.swap (0 : Fin 2) 1 1 : ℕ) = 0 := by decide
      omega
  have hxsub : x ∈ ietTopSubinterval (stdPermPair (Equiv.swap (0 : Fin 2) 1)) l 1 := by
    rw [mem_ietTopSubinterval_iff, ietTopRight_eq_add, htl1]; exact ⟨hxl0, hxL⟩
  rw [ietMap_of_mem_ietTopSubinterval hl.nonneg hxsub, ietTranslationVec_apply, hbl1, htl1,
    zero_sub, sub_eq_add_neg]

/-- Canonical circle semiconjugacy for the two-interval swap: the quotient projection
`[0, l 0 + l 1) → AddCircle (l 0 + l 1)` semiconjugates `ietEquiv (Equiv.swap 0 1) l hl` to
rotation by `l 1`. -/
theorem semiconj_fin_two_swap_addCircle (l : Fin 2 → ℝ) (hl : IsPosLengthVec l) :
    Semiconj (fun x : ietInterval l ↦ (x.val : AddCircle (l 0 + l 1)))
      (ietEquiv (Equiv.swap (0 : Fin 2) 1) l hl)
      (((l 1 : ℝ) : AddCircle (l 0 + l 1)) + ·) := by
  intro x
  have hx := x.property; rw [mem_ietInterval_iff, ietTotalLength_fin_two] at hx
  dsimp only; rw [coe_ietEquiv_apply]
  by_cases hlt : x.val < l 0
  · rw [ietMap_swap_fin_two_of_lt hl hx.1 hlt, QuotientAddGroup.mk_add]
    exact add_comm _ _
  · rw [ietMap_swap_fin_two_of_le hl (not_lt.mp hlt) hx.2,
      show x.val - l 0 = (l 1 + x.val) - (l 0 + l 1) by ring, QuotientAddGroup.mk_sub,
      QuotientAddGroup.mk_add, AddCircle.coe_period (l 0 + l 1), sub_zero]

private noncomputable def finTwoAddCircleMeasurableEquiv (l : Fin 2 → ℝ)
    [Fact (0 < l 0 + l 1)] : ietInterval l ≃ᵐ AddCircle (l 0 + l 1) where
  toFun x := (x.val : AddCircle (l 0 + l 1))
  invFun y := ⟨(AddCircle.equivIco (l 0 + l 1) 0 y).val, by
    have h := (AddCircle.equivIco (l 0 + l 1) 0 y).property
    rw [mem_ietInterval_iff, ietTotalLength_fin_two]
    exact ⟨h.1, by linarith [h.2]⟩⟩
  left_inv x := Subtype.ext (AddCircle.equivIco_coe_of_mem (p := l 0 + l 1) (a := 0) (by
    have hx := x.property; rw [mem_ietInterval_iff, ietTotalLength_fin_two] at hx
    exact ⟨hx.1, by linarith [hx.2]⟩))
  right_inv _ := AddCircle.coe_equivIco (p := l 0 + l 1) (a := 0)
  measurable_toFun := AddCircle.measurable_mk'.comp measurable_subtypeVal
  measurable_invFun :=
    (measurable_subtypeVal.comp (AddCircle.measurableEquivIco (l 0 + l 1) 0).measurable).subtype_mk

private lemma measurePreserving_finTwoAddCircleMeasurableEquiv (l : Fin 2 → ℝ)
    [hp : Fact (0 < l 0 + l 1)] :
    MeasurePreserving (finTwoAddCircleMeasurableEquiv l)
      (ietSubtypeNormalizedVolume l) (@AddCircle.haarAddCircle (l 0 + l 1) _) := by
  refine ⟨(finTwoAddCircleMeasurableEquiv l).measurable, ?_⟩
  have hcomp : (finTwoAddCircleMeasurableEquiv l : ietInterval l → AddCircle (l 0 + l 1)) =
      (QuotientAddGroup.mk : ℝ → AddCircle (l 0 + l 1)) ∘ Subtype.val := rfl
  have hico : volume.restrict (Set.Ico (0 : ℝ) (l 0 + l 1)) =
      volume.restrict (Set.Ioc (0 : ℝ) (0 + (l 0 + l 1))) := by
    rw [zero_add]
    exact Measure.restrict_congr_set Ico_ae_eq_Ioc
  rw [hcomp, ← Measure.map_map AddCircle.measurable_mk' measurable_subtypeVal,
    map_subtype_ietSubtypeNormalizedVolume, ietNormalizedVolume_def,
    Measure.map_smul (hf := AddCircle.measurable_mk'.aemeasurable), ietInterval_def,
    ietTotalLength_fin_two, hico, (AddCircle.measurePreserving_mk (l 0 + l 1) 0).map_eq,
    AddCircle.volume_eq_smul_haarAddCircle, smul_smul,
    ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr hp.out).ne' ENNReal.ofReal_ne_top, one_smul]

private lemma isUniquelyErgodic_of_measurableEquiv {X Y : Type*} [MeasurableSpace X]
    [MeasurableSpace Y] {T : X → X} {S : Y → Y} (e : X ≃ᵐ Y) (hconj : Semiconj e T S)
    (hT : Measurable T) (hS : Measurable S) (huT : MeasureTheory.IsUniquelyErgodic T) :
    MeasureTheory.IsUniquelyErgodic S := by
  have : IsProbabilityMeasure huT.uniqueErgodicMeasure :=
    huT.isProbabilityMeasure_uniqueErgodicMeasure
  have hS_mp : MeasurePreserving S (huT.uniqueErgodicMeasure.map e)
      (huT.uniqueErgodicMeasure.map e) :=
    (MeasurePreserving.mk e.measurable rfl).of_semiconj
      huT.measurePreserving_uniqueErgodicMeasure hconj hS
  refine ⟨huT.uniqueErgodicMeasure.map e, ⟨hS_mp, inferInstance⟩, ?_⟩
  rintro ν ⟨hν_mp, hν_prob⟩; have : IsProbabilityMeasure ν := hν_prob
  have hsymm : Semiconj e.symm S T := fun y ↦
    e.injective (by rw [e.apply_symm_apply, hconj (e.symm y), e.apply_symm_apply])
  have heq := huT.eq_uniqueErgodicMeasure
    ((MeasurePreserving.mk e.symm.measurable rfl).of_semiconj hν_mp hsymm hT) inferInstance
  calc ν = (ν.map e.symm).map e := by rw [Measure.map_map e.measurable e.symm.measurable]; simp
    _ = huT.uniqueErgodicMeasure.map e := by rw [heq]

private lemma zpow_semiconj_fin_two_swap_addCircle (l : Fin 2 → ℝ) (hl : IsPosLengthVec l)
    (x : ietInterval l) (k : ℤ) :
    (((ietEquiv (Equiv.swap (0 : Fin 2) 1) l hl ^ k) x).val : AddCircle (l 0 + l 1)) =
      k • ((l 1 : ℝ) : AddCircle (l 0 + l 1)) + (x.val : AddCircle (l 0 + l 1)) := by
  let T := ietEquiv (Equiv.swap (0 : Fin 2) 1) l hl
  let a : AddCircle (l 0 + l 1) := (l 1 : ℝ)
  change (((T ^ k) x).val : AddCircle (l 0 + l 1)) = k • a + (x.val : AddCircle (l 0 + l 1))
  induction k using Int.induction_on with
  | zero => simp
  | succ m ih =>
    have h1 : (T ^ ((m : ℤ) + 1)) x = T ((T ^ (m : ℤ)) x) := by
      rw [add_comm, zpow_add, zpow_one, Equiv.Perm.mul_apply]
    have hsc := semiconj_fin_two_swap_addCircle l hl ((T ^ (m : ℤ)) x)
    dsimp only at hsc
    rw [h1, hsc, ih, add_smul, one_smul]
    change a + ((m : ℤ) • a + (x.val : AddCircle (l 0 + l 1))) = _
    abel
  | pred m ih =>
    have hstep := semiconj_fin_two_swap_addCircle l hl ((T ^ (-(m : ℤ) - 1)) x)
    dsimp only at hstep
    have hlhs : T ((T ^ (-(m : ℤ) - 1)) x) = (T ^ (-(m : ℤ))) x := by
      rw [← Equiv.Perm.mul_apply, ← zpow_one_add, add_sub_cancel]
    rw [hlhs, ih] at hstep
    apply add_left_cancel (a := a)
    rw [← hstep, ← add_assoc, sub_zsmul, one_zsmul]
    abel

/-- **Unconditional four-way classification for two-interval swaps**: for every positive length
vector `l : Fin 2 → ℝ`, irrationality of `l 1 / (l 0 + l 1)`, topological minimality, unique
ergodicity, and Lebesgue ergodicity of `ietEquiv (Equiv.swap 0 1) l hl` are equivalent. -/
theorem irrational_div_tfae_fin_two (l : Fin 2 → ℝ) (hl : IsPosLengthVec l) :
    List.TFAE
      [Irrational (l 1 / (l 0 + l 1)),
        IsMinimalIET (Equiv.swap (0 : Fin 2) 1) l hl,
        IsUniquelyErgodicIET (Equiv.swap (0 : Fin 2) 1) l hl,
        Ergodic (ietEquiv (Equiv.swap (0 : Fin 2) 1) l hl) (ietSubtypeNormalizedVolume l)] := by
  have hp : Fact (0 < l 0 + l 1) := ⟨by linarith [hl.pos 0, hl.pos 1]⟩
  let a : AddCircle (l 0 + l 1) := (l 1 : ℝ)
  let e := finTwoAddCircleMeasurableEquiv l
  have hconj : Semiconj e (ietEquiv (Equiv.swap (0 : Fin 2) 1) l hl) (a + ·) :=
    semiconj_fin_two_swap_addCircle l hl
  have hsymm : Semiconj e.symm (a + ·) (ietEquiv (Equiv.swap (0 : Fin 2) 1) l hl) := fun y ↦
    e.injective (by rw [e.apply_symm_apply, hconj (e.symm y), e.apply_symm_apply])
  have horder : addOrderOf a = 0 ↔ Irrational (l 1 / (l 0 + l 1)) := by
    rw [← AddCircle.denseRange_zsmul_iff, AddCircle.denseRange_zsmul_coe_iff]
  have hmp_e := measurePreserving_finTwoAddCircleMeasurableEquiv l
  tfae_have 3 ↔ 1 := by
    rw [isUniquelyErgodicIET_iff, ← horder, ← AddCircle.isUniquelyErgodic_add_left_iff]
    exact ⟨isUniquelyErgodic_of_measurableEquiv e hconj (measurable_ietEquiv _ l hl)
        (continuous_const_add a).measurable,
      isUniquelyErgodic_of_measurableEquiv e.symm hsymm (continuous_const_add a).measurable
        (measurable_ietEquiv _ l hl)⟩
  tfae_have 4 ↔ 1 := by
    rw [← horder, ← AddCircle.ergodic_add_left_haarAddCircle]
    exact ⟨fun h ↦ hmp_e.ergodic_of_ergodic_semiconj h (continuous_const_add a).measurable hconj,
      fun h ↦ (hmp_e.symm e).ergodic_of_ergodic_semiconj h (measurable_ietEquiv _ l hl) hsymm⟩
  tfae_have 2 → 1 := by
    intro ⟨_, hmin⟩
    let x₀ : ietInterval l := ⟨0, mem_ietInterval_iff.mpr ⟨le_rfl, hl.ietTotalLength_pos⟩⟩
    have hcont : Continuous e := (AddCircle.continuous_mk' (l 0 + l 1)).comp continuous_subtypeVal
    have hd := e.surjective.denseRange.dense_image hcont (hmin x₀)
    have himg : e '' Set.range (fun k : ℤ ↦ (ietEquiv (Equiv.swap (0 : Fin 2) 1) l hl ^ k) x₀) =
        Set.range (fun k : ℤ ↦ k • a) := by
      ext y; simp only [mem_image, mem_range, exists_exists_eq_and]
      exact exists_congr fun k ↦ by
        change (((ietEquiv (Equiv.swap (0 : Fin 2) 1) l hl ^ k) x₀).val : AddCircle (l 0 + l 1)) = y
          ↔ _
        rw [zpow_semiconj_fin_two_swap_addCircle]; simp [x₀, a]
    rw [himg] at hd; exact AddCircle.denseRange_zsmul_coe_iff.mp hd
  tfae_have 1 → 2 := by
    intro hirr; rw [isMinimalIET_iff_forall_dense]; intro x
    have hda : DenseRange (fun k : ℤ ↦ k • a) := AddCircle.denseRange_zsmul_coe_iff.mpr hirr
    have hdax : DenseRange (fun k : ℤ ↦ k • a + e x) := by
      have h := (Homeomorph.addRight (e x)).surjective.denseRange.dense_image
        (Homeomorph.addRight (e x)).continuous hda
      simpa only [DenseRange, ← Set.range_comp, Function.comp_def, Homeomorph.coe_addRight] using h
    rw [dense_iff_inter_open]; intro U hUopen ⟨⟨y, hyI⟩, hyU⟩
    rw [isOpen_induced_iff] at hUopen; rcases hUopen with ⟨V, hVopen, hVU⟩
    have hyV : y ∈ V := by
      have : (⟨y, hyI⟩ : ietInterval l) ∈ Subtype.val ⁻¹' V := by rwa [hVU]
      exact this
    obtain ⟨δ, hδpos, hball⟩ := Metric.isOpen_iff.mp hVopen y hyV
    have hyI' := hyI; rw [mem_ietInterval_iff, ietTotalLength_fin_two] at hyI'
    let ε : ℝ := min (δ / 2) ((l 0 + l 1 - y) / 2)
    have hεpos : 0 < ε := lt_min (half_pos hδpos) (half_pos (sub_pos.mpr hyI'.2))
    let z : ℝ := y + ε
    have hz_pos : 0 < z := by linarith [hyI'.1, hεpos]
    have hz_lt : z < l 0 + l 1 := by have : ε ≤ (l 0 + l 1 - y) / 2 := min_le_right _ _; linarith
    let z' : ietInterval l :=
      ⟨z, by rw [mem_ietInterval_iff, ietTotalLength_fin_two]; exact ⟨hz_pos.le, hz_lt⟩⟩
    have hz'U : z' ∈ U := by
      rw [← hVU]; refine hball ?_
      rw [Metric.mem_ball, Real.dist_eq, show z - y = ε by ring, abs_of_pos hεpos]
      exact (min_le_left _ _).trans_lt (half_lt_self hδpos)
    have hne0 : e z' ≠ (0 : AddCircle (l 0 + l 1)) := fun h0 ↦ by
      have h0' : e z' = e ⟨0, mem_ietInterval_iff.mpr ⟨le_rfl, hl.ietTotalLength_pos⟩⟩ := h0
      have : z = 0 := congrArg Subtype.val (e.injective h0'); linarith
    have hcontAt : ContinuousAt e.symm (e z') := by
      have hca := AddCircle.continuousAt_equivIco (l 0 + l 1) 0 (x := e z') (by simpa using hne0)
      have hval : ContinuousAt (fun w : AddCircle (l 0 + l 1) ↦ (e.symm w : ℝ)) (e z') :=
        (continuous_subtypeVal : Continuous
          (Subtype.val : Set.Ico 0 (0 + (l 0 + l 1)) → ℝ)).continuousAt.comp hca
      exact tendsto_subtype_rng.mpr hval
    have hnhds : e.symm ⁻¹' U ∈ 𝓝 (e z') := hcontAt.preimage_mem_nhds (by
      rw [e.symm_apply_apply]
      exact (hVU ▸ hVopen.preimage continuous_subtypeVal).mem_nhds hz'U)
    obtain ⟨w, hwU, ⟨k, hk⟩⟩ := dense_iff_inter_open.mp hdax (interior (e.symm ⁻¹' U))
      isOpen_interior ⟨e z', mem_interior_iff_mem_nhds.mpr hnhds⟩
    have hk_eq : e ((ietEquiv (Equiv.swap (0 : Fin 2) 1) l hl ^ k) x) = w := by
      change (((ietEquiv (Equiv.swap (0 : Fin 2) 1) l hl ^ k) x).val : AddCircle (l 0 + l 1)) = w
      rw [zpow_semiconj_fin_two_swap_addCircle]; exact hk
    have hw : w ∈ e.symm ⁻¹' U := interior_subset hwU
    rw [mem_preimage, ← hk_eq, e.symm_apply_apply] at hw
    exact ⟨(ietEquiv (Equiv.swap (0 : Fin 2) 1) l hl ^ k) x, hw, ⟨k, rfl⟩⟩
  tfae_finish

/-- Minimality of the two-interval swap holds iff `l 1 / (l 0 + l 1)` is irrational. -/
theorem isMinimalIET_swap_fin_two_iff_irrational (l : Fin 2 → ℝ) (hl : IsPosLengthVec l) :
    IsMinimalIET (Equiv.swap (0 : Fin 2) 1) l hl ↔ Irrational (l 1 / (l 0 + l 1)) :=
  (irrational_div_tfae_fin_two l hl).out 2 1

/-- Unique ergodicity of the two-interval swap holds iff `l 1 / (l 0 + l 1)` is irrational. -/
theorem isUniquelyErgodicIET_swap_fin_two_iff_irrational (l : Fin 2 → ℝ) (hl : IsPosLengthVec l) :
    IsUniquelyErgodicIET (Equiv.swap (0 : Fin 2) 1) l hl ↔ Irrational (l 1 / (l 0 + l 1)) :=
  (irrational_div_tfae_fin_two l hl).out 3 1

/-- Lebesgue ergodicity of the two-interval swap holds iff `l 1 / (l 0 + l 1)` is irrational. -/
theorem ergodic_swap_fin_two_iff_irrational (l : Fin 2 → ℝ) (hl : IsPosLengthVec l) :
    Ergodic (ietEquiv (Equiv.swap (0 : Fin 2) 1) l hl) (ietSubtypeNormalizedVolume l) ↔
      Irrational (l 1 / (l 0 + l 1)) :=
  (irrational_div_tfae_fin_two l hl).out 4 1

/-- For positive `l : Fin 2 → ℝ`, irrationality of `l 1 / (l 0 + l 1)` is equivalent to
`ℚ`-linear independence of `l`. -/
theorem irrational_div_iff_linearIndependent_rat_fin_two {l : Fin 2 → ℝ} (hl : IsPosLengthVec l) :
    Irrational (l 1 / (l 0 + l 1)) ↔ LinearIndependent ℚ l := by
  have hsum : l 0 + l 1 ≠ 0 := by linarith [hl.pos 0, hl.pos 1]
  rw [Irrational, Fintype.linearIndependent_iff]
  constructor
  · intro hirr c hc i
    rw [Fin.sum_univ_two, Rat.smul_def, Rat.smul_def] at hc
    by_contra hci
    have hdiff : c 0 ≠ c 1 := fun heq ↦ by
      have h0 : (c 1 : ℝ) * (l 0 + l 1) = 0 := by rw [heq] at hc; linarith
      rcases mul_eq_zero.mp h0 with hc1 | hsum0
      · have h1q : c 1 = 0 := Rat.cast_eq_zero.mp hc1
        fin_cases i
        · exact hci (heq.trans h1q)
        · exact hci h1q
      · exact hsum hsum0
    refine hirr ⟨c 0 / (c 0 - c 1), ?_⟩
    have hsub_ne : (c 0 : ℝ) - (c 1 : ℝ) ≠ 0 := by
      rw [← Rat.cast_sub]; exact_mod_cast sub_ne_zero.mpr hdiff
    rw [Rat.cast_div, Rat.cast_sub, div_eq_div_iff hsub_ne hsum]; linarith
  · rintro hli ⟨r, hr⟩
    let c : Fin 2 → ℚ := ![r, r - 1]
    have hlin : ∑ i : Fin 2, c i • l i = 0 := by
      rw [Fin.sum_univ_two]
      simp only [c, Matrix.cons_val_zero, Matrix.cons_val_one, Rat.smul_def, Rat.cast_sub,
        Rat.cast_one]
      have hmul : (r : ℝ) * (l 0 + l 1) = l 1 := (eq_div_iff hsum).mp hr
      linarith
    have hc0 := hli c hlin 0; have hc1 := hli c hlin 1
    simp only [c, Matrix.cons_val_zero, Matrix.cons_val_one] at hc0 hc1
    rw [hc0, zero_sub] at hc1; norm_num at hc1

/-- Unconditional Masur–Veech theorem for the irreducible two-interval transposition
`Equiv.swap 0 1` on `Fin 2`. -/
theorem masurVeechIntervalExchangeFor_swap_fin_two :
    MasurVeechIntervalExchangeFor (Equiv.swap (0 : Fin 2) 1) := by
  rw [masurVeechIntervalExchangeFor_iff]
  refine ⟨?_, ?_⟩
  · filter_upwards [ae_linearIndependent_rat_volume 2] with l hli hl
    have hirr := (irrational_div_iff_linearIndependent_rat_fin_two hl).mpr hli
    exact ⟨(isUniquelyErgodicIET_swap_fin_two_iff_irrational l hl).mpr hirr,
      (isMinimalIET_swap_fin_two_iff_irrational l hl).mpr hirr⟩
  · refine mem_of_superset (linearIndependent_rat_mem_residual_ietPositiveCone 2) fun l hli ↦ ?_
    have hirr := (irrational_div_iff_linearIndependent_rat_fin_two l.property).mpr hli
    exact mem_ietGenericLocus_iff.mpr
      ⟨(isUniquelyErgodicIET_swap_fin_two_iff_irrational l.val l.property).mpr hirr,
       (isMinimalIET_swap_fin_two_iff_irrational l.val l.property).mpr hirr⟩

/-- The identity permutation on `Fin 2` fails `MasurVeechIntervalExchangeFor`. -/
theorem not_masurVeechIntervalExchangeFor_refl_fin_two :
    ¬ MasurVeechIntervalExchangeFor (Equiv.refl (Fin 2)) :=
  not_masurVeechIntervalExchangeFor_of_not_isIrreducibleIETPerm
    not_isIrreducibleIETPerm_refl_fin_two

/-- Unconditional equivalence on `Fin 2`: a permutation satisfies `MasurVeechIntervalExchangeFor`
iff it is irreducible. -/
theorem masurVeechIntervalExchangeFor_fin_two_iff_isIrreducibleIETPerm (σ : Equiv.Perm (Fin 2)) :
    MasurVeechIntervalExchangeFor σ ↔ IsIrreducibleIETPerm σ :=
  ⟨MasurVeechIntervalExchangeFor.isIrreducibleIETPerm, fun hirr ↦
    (isIrreducibleIETPerm_fin_two_iff σ).mp hirr ▸ masurVeechIntervalExchangeFor_swap_fin_two⟩

/-- Unconditional classification on `Fin 2`: a permutation satisfies
`MasurVeechIntervalExchangeFor` iff it equals `Equiv.swap 0 1`. -/
theorem masurVeechIntervalExchangeFor_fin_two_iff (σ : Equiv.Perm (Fin 2)) :
    MasurVeechIntervalExchangeFor σ ↔ σ = Equiv.swap 0 1 :=
  (masurVeechIntervalExchangeFor_fin_two_iff_isIrreducibleIETPerm σ).trans
    (isIrreducibleIETPerm_fin_two_iff σ)

/-- Three-way unconditional classification on `Fin 2` among `MasurVeechIntervalExchangeFor σ`,
`IsIrreducibleIETPerm σ`, and `σ = Equiv.swap 0 1`. -/
theorem masurVeechIntervalExchangeFor_fin_two_tfae (σ : Equiv.Perm (Fin 2)) :
    List.TFAE [MasurVeechIntervalExchangeFor σ, IsIrreducibleIETPerm σ, σ = Equiv.swap 0 1] := by
  tfae_have 1 ↔ 2 := masurVeechIntervalExchangeFor_fin_two_iff_isIrreducibleIETPerm σ
  tfae_have 2 ↔ 3 := isIrreducibleIETPerm_fin_two_iff σ
  tfae_finish

/-- Positive non-vacuity witness for `MasurVeechIntervalExchangeFor` on a `[Nontrivial]` index
type. -/
theorem exists_masurVeechIntervalExchangeFor_nontrivial :
    ∃ (n : ℕ) (_ : Nontrivial (Fin n)) (σ : Equiv.Perm (Fin n)),
      MasurVeechIntervalExchangeFor σ :=
  ⟨2, inferInstance, Equiv.swap 0 1, masurVeechIntervalExchangeFor_swap_fin_two⟩

/-- Negative non-tautology witness for `MasurVeechIntervalExchangeFor` given by a non-identity
permutation on a `[Nontrivial]` index type. -/
theorem exists_not_masurVeechIntervalExchangeFor_nontrivial :
    ∃ (n : ℕ) (_ : Nontrivial (Fin n)) (σ : Equiv.Perm (Fin n)),
      σ ≠ 1 ∧ ¬ MasurVeechIntervalExchangeFor σ :=
  ⟨3, inferInstance, Equiv.swap 1 2, by decide,
    not_masurVeechIntervalExchangeFor_swap_one_two_fin_three⟩

end TwoIntervalClassification

end Dynamics
