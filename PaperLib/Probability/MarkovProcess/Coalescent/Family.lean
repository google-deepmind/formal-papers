module

public import PaperLib.Probability.MarkovChain.Imprecise.Basic
public import PaperLib.Probability.MarkovProcess.Coalescent.Basic
public import PaperLib.Probability.MarkovProcess.IntertwiningDuality
public import TauCeti.Probability.Process.MarkovChain

import Mathlib.Logic.Equiv.Fintype

/-!
# Consistent Coalescent Collision Families and Discrete-Time Coalescent Laws

This module formalizes consistent symmetric collision probability families
`ProbabilityTheory.IsCoalescentProbFamily`, finite-sample coalescent transition matrices
`ProbabilityTheory.coalescentTransitionMatrix`, sampling consistency under restriction
`FinPartition.restrictLe`, and discrete-time Markov chain laws
`ProbabilityTheory.discreteCoalescentLaw` on `FinPartition n`.

## Main declarations

* `ProbabilityTheory.IsCoalescentProbFamily`, `ProbabilityTheory.IsCoalescentProbFamily.mono`,
  `ProbabilityTheory.IsCoalescentProbFamily.sum_finPartition_eq_one`: consistent symmetric
  collision probability families, monotonicity, and total partition-sum normalization.
* `ProbabilityTheory.coalescentTransitionMatrix`,
  `ProbabilityTheory.IsCoalescentProbFamily.isStochasticMatrix_coalescentTransitionMatrix`,
  `ProbabilityTheory.IsCoalescentProbFamily.sum_restrictLe_eq`: coalescent transition matrix on
  `FinPartition n`, row-stochasticity, and sampling consistency under `FinPartition.restrictLe`.
* `ProbabilityTheory.discreteCoalescentLaw`,
  `ProbabilityTheory.instIsProbabilityMeasureDiscreteCoalescentLaw`,
  `ProbabilityTheory.discreteCoalescentLaw_transition_eq`: path law of the discrete-time
  $n$-coalescent on `ℕ → FinPartition n` via
  `PaperLib.ProbabilityTheory.IsStochasticMatrix.toMarkovKernel`.

## Formalization notes

None.

## References

* Thierry Huillet, Martin Möhle, *Asymptotic genealogies for a class of generalized
  Wright-Fisher models*, arXiv:2106.10939 (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section

open MeasureTheory Filter Finset
open scoped ENNReal NNReal Matrix

namespace ProbabilityTheory

/-! ### Consistent symmetric collision probability families -/

section CoalescentProbFamily

/-- A family of collision probability functions `Φ : (j : ℕ) → (Fin j → ℕ) → ℝ` is a
**coalescent probability family** if it is nonnegative on positive merger sizes, normalized by
`Φ 1 ![1] = 1`, symmetric under permutations of `Fin j`, and satisfies the consistency recursion
`Φ j k = Φ (j + 1) (Fin.snoc k 1) + ∑ i : Fin j, Φ j (Function.update k i (k i + 1))`. -/
structure IsCoalescentProbFamily (Φ : (j : ℕ) → (Fin j → ℕ) → ℝ) : Prop where
  /-- Nonnegativity on tuples of positive block merger sizes. -/
  nonneg : ∀ j (k : Fin j → ℕ), (∀ i, 1 ≤ k i) → 0 ≤ Φ j k
  /-- Normalization on a single block of size `1`. -/
  unit : Φ 1 ![1] = 1
  /-- Symmetry under coordinate permutations of `Fin j`. -/
  perm : ∀ j (σ : Equiv.Perm (Fin j)) (k : Fin j → ℕ), Φ j (k ∘ σ) = Φ j k
  /-- Sampling consistency recursion when adding one new lineage. -/
  consistent : ∀ j (k : Fin j → ℕ), (∀ i, 1 ≤ k i) →
    Φ j k = Φ (j + 1) (Fin.snoc k 1) + ∑ i : Fin j, Φ j (Function.update k i (k i + 1))

/-- Characterization of `IsCoalescentProbFamily`. -/
lemma isCoalescentProbFamily_iff {Φ : (j : ℕ) → (Fin j → ℕ) → ℝ} :
    IsCoalescentProbFamily Φ ↔
      (∀ j (k : Fin j → ℕ), (∀ i, 1 ≤ k i) → 0 ≤ Φ j k) ∧
      Φ 1 ![1] = 1 ∧
      (∀ j (σ : Equiv.Perm (Fin j)) (k : Fin j → ℕ), Φ j (k ∘ σ) = Φ j k) ∧
      (∀ j (k : Fin j → ℕ), (∀ i, 1 ≤ k i) →
        Φ j k = Φ (j + 1) (Fin.snoc k 1) + ∑ i : Fin j, Φ j (Function.update k i (k i + 1))) :=
  ⟨fun h ↦ ⟨h.nonneg, h.unit, h.perm, h.consistent⟩,
    fun ⟨h₁, h₂, h₃, h₄⟩ ↦ ⟨h₁, h₂, h₃, h₄⟩⟩

/-- Transporting `Φ j k` along an equality `h : j = j'` via `Fin.cast`. -/
lemma IsCoalescentProbFamily.congr_cast {Φ : (j : ℕ) → (Fin j → ℕ) → ℝ}
    (_hΦ : IsCoalescentProbFamily Φ) {j j' : ℕ} (h : j = j') (k : Fin j → ℕ)
    (k' : Fin j' → ℕ) (hk : ∀ i : Fin j, k i = k' (i.cast h)) :
    Φ j k = Φ j' k' := by
  subst h
  congr 1
  ext i
  exact hk i

/-- Appending a block of size `1` cannot increase `Φ`: `Φ (j + 1) (Fin.snoc k 1) ≤ Φ j k`. -/
lemma IsCoalescentProbFamily.le_snoc_one {Φ : (j : ℕ) → (Fin j → ℕ) → ℝ}
    (hΦ : IsCoalescentProbFamily Φ) {j : ℕ} {k : Fin j → ℕ} (hk : ∀ i, 1 ≤ k i) :
    Φ (j + 1) (Fin.snoc k 1) ≤ Φ j k := by
  rw [hΦ.consistent j k hk]
  suffices 0 ≤ ∑ i : Fin j, Φ j (Function.update k i (k i + 1)) by linarith
  refine Finset.sum_nonneg fun i _ ↦ hΦ.nonneg j _ fun r ↦ ?_
  by_cases hr : r = i
  · subst hr; simp
  · simp [hr, hk r]

/-- Incrementing a single coordinate `i₀` by `1` cannot increase `Φ`:
`Φ j (Function.update k i₀ (k i₀ + 1)) ≤ Φ j k`. -/
lemma IsCoalescentProbFamily.le_update_succ {Φ : (j : ℕ) → (Fin j → ℕ) → ℝ}
    (hΦ : IsCoalescentProbFamily Φ) {j : ℕ} {k : Fin j → ℕ} (hk : ∀ i, 1 ≤ k i) (i₀ : Fin j) :
    Φ j (Function.update k i₀ (k i₀ + 1)) ≤ Φ j k := by
  classical
  rw [hΦ.consistent j k hk]
  have h1 : 0 ≤ Φ (j + 1) (Fin.snoc k 1) :=
    hΦ.nonneg (j + 1) _ (Fin.lastCases (by simp) fun i ↦ by simp [hk i])
  have h2 : Φ j (Function.update k i₀ (k i₀ + 1)) ≤
      ∑ i : Fin j, Φ j (Function.update k i (k i + 1)) := by
    refine Finset.single_le_sum
      (f := fun i : Fin j ↦ Φ j (Function.update k i (k i + 1)))
      (fun i _ ↦ hΦ.nonneg j _ fun r ↦ ?_) (Finset.mem_univ i₀)
    by_cases hr : r = i
    · subst hr; simp
    · simp [hr, hk r]
  linarith

/-- Same-length monotonicity: if `1 ≤ m i ≤ k i` for all `i : Fin j`, then `Φ j k ≤ Φ j m`. -/
lemma IsCoalescentProbFamily.mono_same {Φ : (j : ℕ) → (Fin j → ℕ) → ℝ}
    (hΦ : IsCoalescentProbFamily Φ) {j : ℕ} {m k : Fin j → ℕ}
    (hm : ∀ i, 1 ≤ m i) (hmk : ∀ i, m i ≤ k i) : Φ j k ≤ Φ j m := by
  classical
  have hmain : ∀ d : ℕ, ∀ m' : Fin j → ℕ, (∀ i, 1 ≤ m' i) → (∀ i, m' i ≤ k i) →
      ∑ i : Fin j, (k i - m' i) = d → Φ j k ≤ Φ j m' := by
    intro d; induction d with
    | zero =>
      intro m' _ hm'k hsum
      obtain rfl : k = m' := funext fun i ↦ by
        have hi := (Finset.sum_eq_zero_iff.mp hsum) i (Finset.mem_univ i)
        have hle := hm'k i; omega
      exact le_rfl
    | succ d ih =>
      intro m' hm' hm'k hsum
      obtain ⟨i₀, hi₀⟩ : ∃ i₀ : Fin j, m' i₀ < k i₀ := by
        by_contra! hall
        have := Finset.sum_eq_zero (s := Finset.univ) fun i _ ↦ Nat.sub_eq_zero_of_le (hall i)
        omega
      let m'' : Fin j → ℕ := Function.update m' i₀ (m' i₀ + 1)
      have hm''1 : ∀ i, 1 ≤ m'' i := fun i ↦ by
        by_cases h : i = i₀ <;> simp [m'', h, hm' i]
      have hm''k : ∀ i, m'' i ≤ k i := fun i ↦ by
        by_cases h : i = i₀
        · subst h; simp [m'']; omega
        · simp [m'', h, hm'k i]
      have hsum'' : ∑ i : Fin j, (k i - m'' i) = d := by
        have hsplit1 := (Finset.add_sum_erase Finset.univ (fun i ↦ k i - m' i)
          (Finset.mem_univ i₀)).symm
        have hsplit2 := (Finset.add_sum_erase Finset.univ (fun i ↦ k i - m'' i)
          (Finset.mem_univ i₀)).symm
        have herase : ∑ i ∈ Finset.univ.erase i₀, (k i - m'' i) =
            ∑ i ∈ Finset.univ.erase i₀, (k i - m' i) :=
          Finset.sum_congr rfl fun i hi ↦ by simp [m'', Finset.ne_of_mem_erase hi]
        have hi₀_eq : k i₀ - m'' i₀ + 1 = k i₀ - m' i₀ := by
          simp only [m'', Function.update_self]; omega
        omega
      exact (ih m'' hm''1 hm''k hsum'').trans (hΦ.le_update_succ hm' i₀)
  exact hmain (∑ i : Fin j, (k i - m i)) m hm hmk rfl

/-- Monotonicity of a coalescent collision probability family: if `l ≤ j`, `1 ≤ m i` for all
`i : Fin l`, `1 ≤ k i` for all `i : Fin j`, and `m i ≤ k (Fin.castLE h i)` for all `i : Fin l`,
then `Φ j k ≤ Φ l m`. -/
theorem IsCoalescentProbFamily.mono {Φ : (j : ℕ) → (Fin j → ℕ) → ℝ}
    (hΦ : IsCoalescentProbFamily Φ) {l j : ℕ} (h : l ≤ j) {m : Fin l → ℕ} {k : Fin j → ℕ}
    (hm : ∀ i, 1 ≤ m i) (hk : ∀ i, 1 ≤ k i) (hmk : ∀ i : Fin l, m i ≤ k (Fin.castLE h i)) :
    Φ j k ≤ Φ l m := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  induction d with
  | zero =>
    exact hΦ.mono_same hm fun i ↦ hmk i
  | succ d ih =>
    let k_init : Fin (l + d) → ℕ := fun i ↦ k i.castSucc
    have hk_init : ∀ i, 1 ≤ k_init i := fun i ↦ hk i.castSucc
    have hle1 : Φ (l + d + 1) k ≤ Φ (l + d + 1) (Fin.snoc k_init 1) :=
      hΦ.mono_same (Fin.lastCases (by simp) fun i ↦ by simp [hk_init i])
        (Fin.lastCases (by simp [hk (Fin.last (l + d))]) fun i ↦ by simp [k_init])
    exact (hle1.trans (hΦ.le_snoc_one hk_init)).trans
      (ih (Nat.le_add_right l d) hk_init fun i ↦ hmk i)

/-- Every coalescent collision probability is bounded above by `1` on nonempty positive tuples. -/
theorem IsCoalescentProbFamily.le_one {Φ : (j : ℕ) → (Fin j → ℕ) → ℝ}
    (hΦ : IsCoalescentProbFamily Φ) {j : ℕ} (hj : 1 ≤ j) {k : Fin j → ℕ}
    (hk : ∀ i, 1 ≤ k i) : Φ j k ≤ 1 := by
  rw [← hΦ.unit]
  exact hΦ.mono hj (fun i ↦ by fin_cases i; simp) hk fun i ↦ by fin_cases i; simpa using hk _

/-- Fundamental normalization identity: for every `b ≥ 1`, summing `Φ σ.numBlocks (mergerSizes ⊥ σ)`
over all partitions `σ : FinPartition b` equals `1`. -/
theorem IsCoalescentProbFamily.sum_finPartition_eq_one {Φ : (j : ℕ) → (Fin j → ℕ) → ℝ}
    (hΦ : IsCoalescentProbFamily Φ) :
    ∀ b : ℕ, 1 ≤ b →
      ∑ σ : FinPartition b, Φ σ.numBlocks (FinPartition.mergerSizes ⊥ σ) = 1 := by
  intro b hb
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hb
  induction m with
  | zero =>
    have huniq : ∀ σ : FinPartition 1, σ = ⊤ := fun σ ↦
      FinPartition.ext_rel fun i j ↦ by fin_cases i; fin_cases j; simp
    rw [Fintype.sum_eq_single (⊤ : FinPartition 1) (fun σ hσ ↦ (hσ (huniq σ)).elim)]
    have hcard := FinPartition.top_numBlocks (n := 1) le_rfl
    have heq := hΦ.congr_cast hcard (FinPartition.mergerSizes (⊥ : FinPartition 1) ⊤) ![1]
      fun i ↦ by
        fin_cases i
        simpa using FinPartition.mergerSizes_bot_top_apply (n := 1) le_rfl ⟨0, by omega⟩
    rw [heq, hΦ.unit]
  | succ m ih =>
    classical
    have hadd : 1 + (m + 1) = (1 + m) + 1 := by omega
    rw [hadd]
    let k := 1 + m
    have hpart : ∑ σ' : FinPartition (k + 1),
        Φ σ'.numBlocks (FinPartition.mergerSizes ⊥ σ') =
        ∑ σ : FinPartition k,
          ∑ σ' : {π' : FinPartition (k + 1) // π'.restrictLe (Nat.le_succ k) = σ},
            Φ σ'.val.numBlocks (FinPartition.mergerSizes ⊥ σ'.val) := by
      symm
      refine (Fintype.sum_sigma (f := fun x : Σ σ : FinPartition k,
          {π' : FinPartition (k + 1) // π'.restrictLe (Nat.le_succ k) = σ} ↦
          Φ x.2.val.numBlocks (FinPartition.mergerSizes ⊥ x.2.val))).symm.trans ?_
      exact Fintype.sum_equiv
        { toFun := fun x ↦ x.2.val
          invFun := fun π' ↦ ⟨π'.restrictLe (Nat.le_succ k), ⟨π', rfl⟩⟩
          left_inv := fun ⟨_, ⟨π', hπ'⟩⟩ ↦ by subst hπ'; rfl
          right_inv := fun _ ↦ rfl }
        _ _ fun _ ↦ rfl
    rw [hpart]
    have hfiber : ∀ σ : FinPartition k,
        (∑ σ' : {π' : FinPartition (k + 1) // π'.restrictLe (Nat.le_succ k) = σ},
          Φ σ'.val.numBlocks (FinPartition.mergerSizes ⊥ σ'.val)) =
        Φ σ.numBlocks (FinPartition.mergerSizes ⊥ σ) := by
      intro σ
      rw [← Equiv.sum_comp σ.extendStepEquiv, Fintype.sum_option]
      simp only [FinPartition.extendStepEquiv_apply_val]
      have hnone : Φ (σ.extendStep none).numBlocks
          (FinPartition.mergerSizes ⊥ (σ.extendStep none)) =
          Φ (σ.numBlocks + 1) (Fin.snoc (FinPartition.mergerSizes ⊥ σ) 1) :=
        hΦ.congr_cast σ.numBlocks_extendStep_none _ _ fun r ↦ by
          simpa using σ.mergerSizes_bot_extendStep_none (r.cast σ.numBlocks_extendStep_none)
      have hsome : ∀ i : Fin σ.numBlocks,
          Φ (σ.extendStep (some i)).numBlocks
            (FinPartition.mergerSizes ⊥ (σ.extendStep (some i))) =
          Φ σ.numBlocks (Function.update (FinPartition.mergerSizes ⊥ σ) i
            (FinPartition.mergerSizes ⊥ σ i + 1)) := fun i ↦
        hΦ.congr_cast (σ.numBlocks_extendStep_some i) _ _ fun r ↦ by
          simpa using σ.mergerSizes_bot_extendStep_some i (r.cast (σ.numBlocks_extendStep_some i))
      rw [hnone, Fintype.sum_congr _ _ hsome,
        ← hΦ.consistent σ.numBlocks (FinPartition.mergerSizes ⊥ σ)
          (FinPartition.one_le_mergerSizes bot_le)]
    simp_rw [hfiber]
    exact ih (Nat.le_add_right 1 m)

/-! ### Coalescent transition matrix and sampling consistency -/

/-- The one-step transition matrix `P^{(n)}` on `FinPartition n` associated to a collision
probability family `Φ`: for `π ≤ π'`, `P^{(n)}(π, π') = Φ(b', k)` where `b' = π'.numBlocks`
and `k = mergerSizes π π'`, and `0` otherwise. -/
noncomputable def coalescentTransitionMatrix (Φ : (j : ℕ) → (Fin j → ℕ) → ℝ) (n : ℕ) :
    Matrix (FinPartition n) (FinPartition n) ℝ :=
  fun π π' ↦ by classical exact if π ≤ π' then Φ π'.numBlocks (FinPartition.mergerSizes π π') else 0

/-- Unfolding formula for `ProbabilityTheory.coalescentTransitionMatrix`. -/
lemma coalescentTransitionMatrix_def (Φ : (j : ℕ) → (Fin j → ℕ) → ℝ) (n : ℕ) :
    coalescentTransitionMatrix Φ n =
      fun π π' ↦ by
        classical exact if π ≤ π' then Φ π'.numBlocks (FinPartition.mergerSizes π π') else 0 := rfl

/-- Entrywise evaluation of `ProbabilityTheory.coalescentTransitionMatrix`. -/
@[simp, grind =]
lemma coalescentTransitionMatrix_apply (Φ : (j : ℕ) → (Fin j → ℕ) → ℝ) {n : ℕ}
    (π π' : FinPartition n) :
    coalescentTransitionMatrix Φ n π π' =
      by classical exact if π ≤ π' then Φ π'.numBlocks (FinPartition.mergerSizes π π') else 0 :=
  rfl

lemma coalescentTransitionMatrix_of_le (Φ : (j : ℕ) → (Fin j → ℕ) → ℝ) {n : ℕ}
    {π π' : FinPartition n} (h : π ≤ π') :
    coalescentTransitionMatrix Φ n π π' = Φ π'.numBlocks (FinPartition.mergerSizes π π') := by
  classical simp [h]

lemma coalescentTransitionMatrix_of_not_le (Φ : (j : ℕ) → (Fin j → ℕ) → ℝ) {n : ℕ}
    {π π' : FinPartition n} (h : ¬ π ≤ π') :
    coalescentTransitionMatrix Φ n π π' = 0 := by
  classical simp [h]

/-- Row-stochasticity of `coalescentTransitionMatrix Φ n` for every `n ≥ 1` and every coalescent
probability family `Φ`. -/
theorem IsCoalescentProbFamily.isStochasticMatrix_coalescentTransitionMatrix
    {Φ : (j : ℕ) → (Fin j → ℕ) → ℝ} (hΦ : IsCoalescentProbFamily Φ) {n : ℕ} (hn : 1 ≤ n) :
    IsStochasticMatrix (coalescentTransitionMatrix Φ n) := by
  classical
  refine ⟨fun π π' ↦ ?_, fun π ↦ ?_⟩
  · rw [coalescentTransitionMatrix_apply]
    split_ifs with hle
    · exact hΦ.nonneg _ _ (FinPartition.one_le_mergerSizes hle)
    · exact le_rfl
  · have hsum : ∑ π' : FinPartition n, coalescentTransitionMatrix Φ n π π' =
        ∑ π' : {π' : FinPartition n // π ≤ π'},
          Φ π'.val.numBlocks (FinPartition.mergerSizes π π'.val) := by
      simp_rw [coalescentTransitionMatrix_apply]
      rw [← Finset.sum_filter, ← Finset.sum_coe_sort]
      exact Fintype.sum_equiv
        { toFun := fun x ↦ ⟨x.val, (Finset.mem_filter.mp x.property).2⟩
          invFun := fun x ↦ ⟨x.val, Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.property⟩⟩
          left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
        _ _ fun _ ↦ rfl
    rw [hsum, ← Equiv.sum_comp π.coarseEquiv.symm]
    have hterm : ∀ σ : FinPartition π.numBlocks,
        Φ (π.coarseEquiv.symm σ).val.numBlocks
          (FinPartition.mergerSizes π (π.coarseEquiv.symm σ).val) =
        Φ σ.numBlocks (FinPartition.mergerSizes ⊥ σ) := fun σ ↦ by
      rw [FinPartition.coarseEquiv_symm_val]
      exact hΦ.congr_cast (π.numBlocks_liftBlocks σ) _ _ fun r ↦ by
        simpa using π.mergerSizes_liftBlocks σ (r.cast (π.numBlocks_liftBlocks σ))
    rw [Fintype.sum_congr _ _ hterm]
    exact hΦ.sum_finPartition_eq_one π.numBlocks (π.one_le_numBlocks hn)

/-! #### Single-step and multi-step sampling consistency -/

private lemma blockOfIndex_extendStep_some_eq {m : ℕ} (σ : FinPartition m)
    (i r : Fin σ.numBlocks) :
    (σ.extendStep (some i)).blockOfIndex (r.cast (σ.numBlocks_extendStep_some i).symm) =
      (σ.extendStep (some i)).block
        (σ.blockLeaders.orderEmbOfFin σ.card_blockLeaders r).castSucc := by
  classical
  let Lσ := σ.blockLeaders.orderEmbOfFin σ.card_blockLeaders
  let Lext := (σ.extendStep (some i)).blockLeaders.orderEmbOfFin
    (σ.extendStep (some i)).card_blockLeaders
  have hcard : (σ.extendStep (some i)).blockLeaders.card = σ.numBlocks :=
    (FinPartition.card_blockLeaders _).trans (σ.numBlocks_extendStep_some i)
  have hf_mem : ∀ s, (Lσ s).castSucc ∈ (σ.extendStep (some i)).blockLeaders := fun s ↦ by
    rw [FinPartition.mem_blockLeaders_iff]
    refine Fin.lastCases (fun _ ↦ Fin.le_last _) fun b hb ↦ Fin.castSucc_le_castSucc_iff.mpr <|
      (FinPartition.mem_blockLeaders_iff σ (Lσ s)).mp
        (σ.blockLeaders.orderEmbOfFin_mem σ.card_blockLeaders s) b
        ((FinPartition.extendStep_rel_castSucc_castSucc _ _ _ _).mp hb)
  have hunique := Finset.orderEmbOfFin_unique hcard hf_mem
    (fun _ _ hab ↦ Fin.castSucc_lt_castSucc_iff.mpr (Lσ.strictMono hab))
  have h2 := congrFun (Finset.orderEmbOfFin_unique hcard
    (fun s ↦ (σ.extendStep (some i)).blockLeaders.orderEmbOfFin_mem
      (σ.extendStep (some i)).card_blockLeaders (s.cast (σ.numBlocks_extendStep_some i).symm))
    (Lext.strictMono.comp (Fin.castOrderIso (σ.numBlocks_extendStep_some i).symm).strictMono)) r
  change (σ.extendStep (some i)).block (Lext _) = _
  rw [h2, ← congrFun hunique r]

private lemma blockOfIndex_extendStep_none_eq {m : ℕ} (σ : FinPartition m)
    (r : Fin (σ.numBlocks + 1)) :
    (σ.extendStep none).blockOfIndex (r.cast (σ.numBlocks_extendStep_none).symm) =
      (σ.extendStep none).block
        (Fin.lastCases (Fin.last m)
          (fun s ↦ (σ.blockLeaders.orderEmbOfFin σ.card_blockLeaders s).castSucc) r) := by
  classical
  let Lσ := σ.blockLeaders.orderEmbOfFin σ.card_blockLeaders
  let Lext := (σ.extendStep none).blockLeaders.orderEmbOfFin
    (σ.extendStep none).card_blockLeaders
  have hcard : (σ.extendStep none).blockLeaders.card = σ.numBlocks + 1 :=
    (FinPartition.card_blockLeaders _).trans σ.numBlocks_extendStep_none
  let f : Fin (σ.numBlocks + 1) → Fin (m + 1) :=
    Fin.lastCases (Fin.last m) (fun s ↦ (Lσ s).castSucc)
  have hf_mem : ∀ s, f s ∈ (σ.extendStep none).blockLeaders := Fin.lastCases
    (by dsimp only [f]; rw [Fin.lastCases_last, FinPartition.mem_blockLeaders_iff]
        exact Fin.lastCases (fun _ ↦ le_rfl) (fun _ hb ↦ by simp at hb))
    (fun s ↦ by
      dsimp only [f]; rw [Fin.lastCases_castSucc, FinPartition.mem_blockLeaders_iff]
      exact Fin.lastCases (fun _ ↦ Fin.le_last _) fun k hk ↦ Fin.castSucc_le_castSucc_iff.mpr <|
        (FinPartition.mem_blockLeaders_iff σ (Lσ s)).mp
          (σ.blockLeaders.orderEmbOfFin_mem σ.card_blockLeaders s) k
          ((FinPartition.extendStep_rel_castSucc_castSucc _ _ _ _).mp hk))
  have hf_mono : StrictMono f := Fin.lastCases
    (Fin.lastCases (fun hab ↦ absurd hab (lt_irrefl _))
      (fun ib hab ↦ absurd (Fin.le_last ib.castSucc) (not_le_of_gt hab)))
    (fun ia ↦ Fin.lastCases
      (fun _ ↦ by dsimp only [f]; rw [Fin.lastCases_castSucc, Fin.lastCases_last]
                  exact Fin.castSucc_lt_last _)
      (fun ib hab ↦ by
        dsimp only [f]; rw [Fin.lastCases_castSucc, Fin.lastCases_castSucc]
        exact Fin.castSucc_lt_castSucc_iff.mpr
          (Lσ.strictMono (Fin.castSucc_lt_castSucc_iff.mp hab))))
  have hunique := Finset.orderEmbOfFin_unique hcard hf_mem hf_mono
  have h2 := congrFun (Finset.orderEmbOfFin_unique hcard
    (fun s ↦ (σ.extendStep none).blockLeaders.orderEmbOfFin_mem
      (σ.extendStep none).card_blockLeaders (s.cast (σ.numBlocks_extendStep_none).symm))
    (Lext.strictMono.comp (Fin.castOrderIso (σ.numBlocks_extendStep_none).symm).strictMono)) r
  change (σ.extendStep none).block (Lext _) = _
  rw [h2, ← congrFun hunique r]

private lemma card_mapSet_subBlocks_eq {m : ℕ} (π : FinPartition (m + 1))
    (hex : ¬ ∃ a : Fin m, π.Rel a.castSucc (Fin.last m))
    {S : Finset (Fin m)} {S' : Finset (Fin (m + 1))}
    (hS : ∀ u : Fin m, u ∈ S ↔ u.castSucc ∈ S') (hlast : Fin.last m ∉ S') :
    (π.subBlocks S').card = ((π.restrictLe (Nat.le_succ m)).subBlocks S).card := by
  classical
  let π₀ := π.restrictLe (Nat.le_succ m)
  have hcast_block : ∀ u : Fin m,
      π.block u.castSucc = (π₀.block u).map ⟨Fin.castSucc, Fin.castSucc_injective m⟩ := fun u ↦ by
    ext y; refine Fin.lastCases ?_ (fun v ↦ ?_) y
    · exact iff_of_false (by rw [FinPartition.mem_block_iff]; exact fun h ↦ hex ⟨u, h⟩) (by simp)
    · simp only [FinPartition.mem_block_iff, Finset.mem_map, Function.Embedding.coeFn_mk,
        Fin.castSucc_inj, exists_eq_right, π₀, FinPartition.restrictLe_rel]
      rfl
  let mapSet : Finset (Fin m) → Finset (Fin (m + 1)) :=
    fun B₀ ↦ B₀.map ⟨Fin.castSucc, Fin.castSucc_injective m⟩
  have himg : (π₀.subBlocks S).image mapSet = π.subBlocks S' := by
    ext B; simp only [Finset.mem_image, FinPartition.mem_subBlocks_iff, FinPartition.mem_blocks_iff]
    refine ⟨?_, ?_⟩
    · rintro ⟨B₀, ⟨⟨u, rfl⟩, hB₀sub⟩, rfl⟩
      refine ⟨⟨u.castSucc, hcast_block u⟩, fun y hy ↦ ?_⟩
      rcases Finset.mem_map.mp hy with ⟨v, hv, rfl⟩
      exact (hS v).mp (hB₀sub hv)
    · rintro ⟨⟨x, rfl⟩, hBsub⟩
      refine Fin.lastCases (fun hBsub ↦ (hlast (hBsub (π.self_mem_block _))).elim) (fun u hBsub ↦
        ⟨π₀.block u, ⟨⟨u, rfl⟩, fun v hv ↦ (hS v).mpr (hBsub ((hcast_block u).symm ▸
          Finset.mem_map_of_mem _ hv))⟩, (hcast_block u).symm⟩) x hBsub
  rw [← himg, Finset.card_image_of_injective]
  intro B₁ B₂ hEq; ext v
  simpa [mapSet] using congrArg (fun T : Finset (Fin (m + 1)) ↦ v.castSucc ∈ T) hEq

private theorem sum_restrictLe_succ_eq {Φ : (j : ℕ) → (Fin j → ℕ) → ℝ}
    (hΦ : IsCoalescentProbFamily Φ) {m : ℕ}
    (π : FinPartition (m + 1)) (σ : FinPartition m) :
    (∑ π' : FinPartition (m + 1),
      by classical exact
        if π'.restrictLe (Nat.le_succ m) = σ then
          coalescentTransitionMatrix Φ (m + 1) π π' else 0) =
    coalescentTransitionMatrix Φ m (π.restrictLe (Nat.le_succ m)) σ := by
  classical
  let π₀ := π.restrictLe (Nat.le_succ m)
  let Lσ := σ.blockLeaders.orderEmbOfFin σ.card_blockLeaders
  by_cases hle₀ : π₀ ≤ σ
  · rw [coalescentTransitionMatrix_of_le Φ hle₀]
    have hsub : (∑ π' : FinPartition (m + 1),
          if π'.restrictLe (Nat.le_succ m) = σ then
            coalescentTransitionMatrix Φ (m + 1) π π' else 0) =
        ∑ opt : Option (Fin σ.numBlocks),
          coalescentTransitionMatrix Φ (m + 1) π (σ.extendStep opt) := by
      rw [← Finset.sum_filter,
        ← Finset.sum_coe_sort (Finset.univ.filter
          (fun π' : FinPartition (m + 1) ↦ π'.restrictLe (Nat.le_succ m) = σ))]
      let eqv : Option (Fin σ.numBlocks) ≃
          ↥(Finset.univ.filter
            (fun π' : FinPartition (m + 1) ↦ π'.restrictLe (Nat.le_succ m) = σ)) :=
        σ.extendStepEquiv.trans
          { toFun := fun x ↦ ⟨x.val, Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.property⟩⟩
            invFun := fun x ↦ ⟨x.val, (Finset.mem_filter.mp x.property).2⟩
            left_inv := fun _ ↦ rfl
            right_inv := fun _ ↦ rfl }
      exact (Equiv.sum_comp eqv (fun x ↦ coalescentTransitionMatrix Φ (m + 1) π x.val)).symm
    rw [hsub, Fintype.sum_option]
    by_cases hex : ∃ a : Fin m, π.Rel a.castSucc (Fin.last m)
    · obtain ⟨a, ha⟩ := hex
      let i₀ : Fin σ.numBlocks := σ.blockIndex a
      have hnone_not_le : ¬ π ≤ σ.extendStep none := fun hle ↦ by
        have := hle _ _ ha; simp at this
      have hsome_le_iff : ∀ i : Fin σ.numBlocks, π ≤ σ.extendStep (some i) ↔ i = i₀ := by
        intro i
        refine ⟨fun hle ↦ ?_, fun hi ↦ ?_⟩
        · have h1 := hle _ _ ha
          rw [FinPartition.extendStep_rel_castSucc_last, Option.some.injEq] at h1
          exact h1.symm
        · subst hi
          refine Fin.lastCases ?_ (fun ux ↦ ?_)
          · refine Fin.lastCases (fun _ ↦ by simp) (fun uy hxy ↦ ?_)
            rw [FinPartition.extendStep_rel_last_castSucc, Option.some.injEq, eq_comm,
              FinPartition.blockIndex_eq_iff]
            exact hle₀ uy a (π.rel_trans (π.rel_symm hxy) (π.rel_symm ha))
          · refine Fin.lastCases (fun hxy ↦ ?_) (fun uy hxy ↦ ?_)
            · rw [FinPartition.extendStep_rel_castSucc_last, Option.some.injEq,
                FinPartition.blockIndex_eq_iff]
              exact hle₀ ux a (π.rel_trans hxy (π.rel_symm ha))
            · rw [FinPartition.extendStep_rel_castSucc_castSucc]
              exact hle₀ ux uy hxy
      rw [coalescentTransitionMatrix_of_not_le Φ hnone_not_le, zero_add,
        Fintype.sum_eq_single i₀ (fun i hi ↦
          coalescentTransitionMatrix_of_not_le Φ (mt (hsome_le_iff i).mp hi)),
        coalescentTransitionMatrix_of_le Φ ((hsome_le_iff i₀).mpr rfl)]
      refine (hΦ.congr_cast (σ.numBlocks_extendStep_some i₀).symm _ _ fun r' ↦ ?_).symm
      rw [FinPartition.mergerSizes_apply, FinPartition.mergerSizes_apply,
        blockOfIndex_extendStep_some_eq, FinPartition.subBlockCount_def,
        FinPartition.subBlockCount_def]
      have hBσ : σ.blockOfIndex r' = σ.block (Lσ r') := rfl
      rw [hBσ]
      let liftSet : Finset (Fin m) → Finset (Fin (m + 1)) :=
        fun B₀ ↦ if hne : B₀.Nonempty then π.block (B₀.min' hne).castSucc else ∅
      have himg : (π₀.subBlocks (σ.block (Lσ r'))).image liftSet =
          π.subBlocks ((σ.extendStep (some i₀)).block (Lσ r').castSucc) := by
        ext B; simp only [Finset.mem_image, FinPartition.mem_subBlocks_iff]
        refine ⟨?_, ?_⟩
        · rintro ⟨B₀, ⟨hB₀, hB₀sub⟩, rfl⟩
          have hne := π₀.nonempty_of_mem_blocks hB₀
          dsimp only [liftSet]; rw [dite_eq_left_of_eq_true (eq_true hne)]
          have huσ : σ.Rel (Lσ r') (B₀.min' hne) :=
            (FinPartition.mem_block_iff σ _ _).mp (hB₀sub (Finset.min'_mem B₀ hne))
          refine ⟨π.block_mem_blocks _, fun y hy ↦ ?_⟩
          rw [FinPartition.mem_block_iff] at hy ⊢
          have hy' := ((hsome_le_iff i₀).mpr rfl) _ _ hy
          have hu' : (σ.extendStep (some i₀)).Rel (Lσ r').castSucc (B₀.min' hne).castSucc := by
            rwa [FinPartition.extendStep_rel_castSucc_castSucc]
          exact (σ.extendStep (some i₀)).rel_trans hu' hy'
        · rintro ⟨hB, hBsub⟩
          obtain ⟨x, hx⟩ := π.nonempty_of_mem_blocks hB
          obtain ⟨u, hxu⟩ : ∃ u : Fin m, π.Rel x u.castSucc :=
            Fin.lastCases ⟨a, π.rel_symm ha⟩ (fun u ↦ ⟨u, π.rel_refl _⟩) x
          have hBu : B = π.block u.castSucc :=
            (π.eq_block_of_mem_blocks hB hx).trans ((π.block_eq_iff _ _).mpr hxu)
          refine ⟨π₀.block u, ⟨π₀.block_mem_blocks u, fun v hv ↦ ?_⟩, ?_⟩
          · rw [FinPartition.mem_block_iff] at hv ⊢
            have hvB : v.castSucc ∈ B := by rw [hBu, FinPartition.mem_block_iff]; exact hv
            have hv_ext := hBsub hvB
            rwa [FinPartition.mem_block_iff, FinPartition.extendStep_rel_castSucc_castSucc]
              at hv_ext
          · have hne := π₀.block_nonempty u
            dsimp only [liftSet]; rw [dite_eq_left_of_eq_true (eq_true hne), hBu]
            exact (π.block_eq_iff _ _).mpr
              (π₀.rel_symm ((FinPartition.mem_block_iff π₀ u _).mp (Finset.min'_mem _ hne)))
      rw [← himg, Finset.card_image_of_injOn]
      intro B₁ hB₁ B₂ hB₂ hEq
      have hne₁ := π₀.nonempty_of_mem_blocks ((FinPartition.mem_subBlocks_iff _ _ _).mp hB₁).1
      have hne₂ := π₀.nonempty_of_mem_blocks ((FinPartition.mem_subBlocks_iff _ _ _).mp hB₂).1
      dsimp only [liftSet] at hEq
      rw [dite_eq_left_of_eq_true (eq_true hne₁), dite_eq_left_of_eq_true (eq_true hne₂),
        FinPartition.block_eq_iff] at hEq
      rw [π₀.eq_block_of_mem_blocks ((FinPartition.mem_subBlocks_iff _ _ _).mp hB₁).1
          (Finset.min'_mem B₁ hne₁),
        π₀.eq_block_of_mem_blocks ((FinPartition.mem_subBlocks_iff _ _ _).mp hB₂).1
          (Finset.min'_mem B₂ hne₂), FinPartition.block_eq_iff]
      exact hEq
    · have hlast_block : π.block (Fin.last m) = {Fin.last m} := by
        ext y; refine Fin.lastCases (by simp) (fun u ↦ ?_) y
        simp only [FinPartition.mem_block_iff, Finset.mem_singleton, Fin.castSucc_ne_last,
          iff_false]
        exact fun h ↦ hex ⟨u, π.rel_symm h⟩
      have hall_le : ∀ opt : Option (Fin σ.numBlocks), π ≤ σ.extendStep opt := fun opt ↦ by
        refine Fin.lastCases ?_ (fun ux ↦ ?_)
        · exact Fin.lastCases (fun _ ↦ by simp) (fun uy hxy ↦ (hex ⟨uy, π.rel_symm hxy⟩).elim)
        · refine Fin.lastCases (fun hxy ↦ (hex ⟨ux, hxy⟩).elim) (fun uy hxy ↦ ?_)
          rw [FinPartition.extendStep_rel_castSucc_castSucc]; exact hle₀ ux uy hxy
      have hnone_val : coalescentTransitionMatrix Φ (m + 1) π (σ.extendStep none) =
          Φ (σ.numBlocks + 1) (Fin.snoc (FinPartition.mergerSizes π₀ σ) 1) := by
        rw [coalescentTransitionMatrix_of_le Φ (hall_le none)]
        refine (hΦ.congr_cast σ.numBlocks_extendStep_none.symm _ _ fun r' ↦ ?_).symm
        rw [FinPartition.mergerSizes_apply, blockOfIndex_extendStep_none_eq]
        refine Fin.lastCases ?_ (fun s ↦ ?_) r'
        · rw [Fin.lastCases_last, Fin.snoc_last, FinPartition.subBlockCount_def]
          have hext_last : (σ.extendStep none).block (Fin.last m) = {Fin.last m} := by
            ext y; exact Fin.lastCases (by simp) (fun _ ↦ by simp [Fin.castSucc_ne_last]) y
          have hsub_last : π.subBlocks ((σ.extendStep none).block (Fin.last m)) =
              {{Fin.last m}} := by
            rw [hext_last]; ext B
            simp only [FinPartition.mem_subBlocks_iff, Finset.subset_singleton_iff,
              Finset.mem_singleton]
            refine ⟨fun ⟨hB, hsub⟩ ↦ hsub.resolve_left (π.nonempty_of_mem_blocks hB).ne_empty, ?_⟩
            rintro rfl; exact ⟨hlast_block ▸ π.block_mem_blocks (Fin.last m), Or.inr rfl⟩
          rw [hsub_last, Finset.card_singleton]
        · rw [Fin.lastCases_castSucc, Fin.snoc_castSucc, FinPartition.mergerSizes_apply,
            FinPartition.subBlockCount_def, FinPartition.subBlockCount_def]
          have hBσ : σ.blockOfIndex s = σ.block (Lσ s) := rfl
          rw [hBσ]
          exact (card_mapSet_subBlocks_eq π hex (fun u ↦ by simp [Lσ]) (by simp)).symm
      have hsome_val : ∀ i : Fin σ.numBlocks,
          coalescentTransitionMatrix Φ (m + 1) π (σ.extendStep (some i)) =
          Φ σ.numBlocks (Function.update (FinPartition.mergerSizes π₀ σ) i
            (FinPartition.mergerSizes π₀ σ i + 1)) := fun i ↦ by
        rw [coalescentTransitionMatrix_of_le Φ (hall_le (some i))]
        refine (hΦ.congr_cast (σ.numBlocks_extendStep_some i).symm _ _ fun r' ↦ ?_).symm
        rw [FinPartition.mergerSizes_apply (π := π), blockOfIndex_extendStep_some_eq,
          FinPartition.subBlockCount_def]
        have hBσ : σ.blockOfIndex r' = σ.block (Lσ r') := rfl
        by_cases hri : r' = i
        · subst hri
          rw [Function.update_self, FinPartition.mergerSizes_apply, hBσ,
            FinPartition.subBlockCount_def]
          have herase : (π.subBlocks ((σ.extendStep (some r')).block (Lσ r').castSucc)).erase
              {Fin.last m} =
              π.subBlocks (((σ.extendStep (some r')).block (Lσ r').castSucc).erase
                (Fin.last m)) := by
            ext B; simp only [Finset.mem_erase, FinPartition.mem_subBlocks_iff, ne_eq]
            refine ⟨fun ⟨hne, hB, hsub⟩ ↦ ⟨hB, fun y hy ↦ Finset.mem_erase.mpr
              ⟨fun hyl ↦ hne ((π.eq_block_of_mem_blocks hB (hyl ▸ hy)).trans hlast_block),
                hsub hy⟩⟩,
              fun ⟨hB, hsub⟩ ↦ ⟨by rintro rfl; exact (Finset.mem_erase.mp
                (hsub (Finset.mem_singleton_self _))).1 rfl, hB,
                fun y hy ↦ Finset.mem_of_mem_erase (hsub hy)⟩⟩
          have hmem_last : {Fin.last m} ∈
              π.subBlocks ((σ.extendStep (some r')).block (Lσ r').castSucc) := by
            rw [FinPartition.mem_subBlocks_iff]
            refine ⟨hlast_block ▸ π.block_mem_blocks (Fin.last m), fun y hy ↦ ?_⟩
            rw [Finset.mem_singleton.mp hy, FinPartition.mem_block_iff]; simp [Lσ]
          rw [← Finset.card_erase_add_one hmem_last, herase]
          congr 1
          exact (card_mapSet_subBlocks_eq π hex
            (fun u ↦ by simp [Lσ, Fin.castSucc_ne_last]) (by simp)).symm
        · rw [Function.update_of_ne hri, FinPartition.mergerSizes_apply, hBσ,
            FinPartition.subBlockCount_def]
          refine (card_mapSet_subBlocks_eq π hex (fun u ↦ by simp [Lσ]) ?_).symm
          rw [FinPartition.mem_block_iff, FinPartition.extendStep_rel_castSucc_last]
          simp [hri]
      rw [hnone_val, Fintype.sum_congr _ _ hsome_val,
        ← hΦ.consistent σ.numBlocks (FinPartition.mergerSizes π₀ σ)
          (FinPartition.one_le_mergerSizes hle₀)]
  · rw [coalescentTransitionMatrix_of_not_le Φ hle₀]
    refine Finset.sum_eq_zero fun π' _ ↦ ?_
    split_ifs with hπ'
    · refine coalescentTransitionMatrix_of_not_le Φ fun hle ↦ hle₀ ?_
      rw [← hπ']; exact FinPartition.restrictLe_mono (Nat.le_succ m) hle
    · rfl

/-- **Sampling consistency** of the coalescent transition matrix: for `m ≤ n`, `π : FinPartition n`,
and `σ : FinPartition m`, summing `coalescentTransitionMatrix Φ n π π'` over all `π'` whose
restriction to `Fin m` equals `σ` recovers `coalescentTransitionMatrix Φ m (π.restrictLe h) σ`. -/
theorem IsCoalescentProbFamily.sum_restrictLe_eq {Φ : (j : ℕ) → (Fin j → ℕ) → ℝ}
    (hΦ : IsCoalescentProbFamily Φ) {m n : ℕ} (h : m ≤ n)
    (π : FinPartition n) (σ : FinPartition m) :
    (∑ π' : FinPartition n,
      by classical exact if π'.restrictLe h = σ then coalescentTransitionMatrix Φ n π π' else 0) =
    coalescentTransitionMatrix Φ m (π.restrictLe h) σ := by
  classical
  have hmain : ∀ (n : ℕ) (h : m ≤ n) (π : FinPartition n),
      (∑ π' : FinPartition n,
        if π'.restrictLe h = σ then coalescentTransitionMatrix Φ n π π' else 0) =
      coalescentTransitionMatrix Φ m (π.restrictLe h) σ := by
    refine Nat.le_induction ?_ ?_
    · intro π; simp_rw [FinPartition.restrictLe_refl]; simp
    · intro k hmk ih π
      have hcomp : ∀ π' : FinPartition (k + 1),
          π'.restrictLe (Nat.le_succ_of_le hmk) =
          (π'.restrictLe (Nat.le_succ k)).restrictLe hmk :=
        fun π' ↦ (FinPartition.restrictLe_comp hmk (Nat.le_succ k) π').symm
      have hpoint : ∀ π' : FinPartition (k + 1),
          (if π'.restrictLe (Nat.le_succ_of_le hmk) = σ then
            coalescentTransitionMatrix Φ (k + 1) π π' else 0) =
          ∑ τ : FinPartition k,
            if τ.restrictLe hmk = σ then
              if π'.restrictLe (Nat.le_succ k) = τ then
                coalescentTransitionMatrix Φ (k + 1) π π' else 0
            else 0 := fun π' ↦ by
        rw [Fintype.sum_eq_single (π'.restrictLe (Nat.le_succ k))]
        · simp [hcomp π']
        · intro τ hτ; split_ifs with h1 h2
          · exact (hτ h2.symm).elim
          · rfl
          · rfl
      simp_rw [hpoint]; rw [Finset.sum_comm]
      have hinner : ∀ τ : FinPartition k,
          (∑ π' : FinPartition (k + 1),
            if τ.restrictLe hmk = σ then
              if π'.restrictLe (Nat.le_succ k) = τ then
                coalescentTransitionMatrix Φ (k + 1) π π' else 0
            else 0) =
          if τ.restrictLe hmk = σ then
            coalescentTransitionMatrix Φ k (π.restrictLe (Nat.le_succ k)) τ else 0 := fun τ ↦ by
        split_ifs with hτ
        · convert sum_restrictLe_succ_eq hΦ π τ
        · simp
      simp_rw [hinner, ih (π.restrictLe (Nat.le_succ k)), FinPartition.restrictLe_comp]
  exact hmain n h π

/-- Filter-sum form of `IsCoalescentProbFamily.sum_restrictLe_eq`. -/
theorem IsCoalescentProbFamily.sum_filter_restrictLe_eq {Φ : (j : ℕ) → (Fin j → ℕ) → ℝ}
    (hΦ : IsCoalescentProbFamily Φ) {m n : ℕ} (h : m ≤ n)
    (π : FinPartition n) (σ : FinPartition m)
    [DecidablePred (fun π' : FinPartition n ↦ π'.restrictLe h = σ)] :
    (∑ π' ∈ Finset.univ.filter (fun π' : FinPartition n ↦ π'.restrictLe h = σ),
      coalescentTransitionMatrix Φ n π π') =
    coalescentTransitionMatrix Φ m (π.restrictLe h) σ := by
  rw [Finset.sum_filter, ← hΦ.sum_restrictLe_eq h π σ]
  refine Finset.sum_congr rfl fun π' _ ↦ ?_
  by_cases h1 : π'.restrictLe h = σ <;> simp [h1]

end CoalescentProbFamily

/-! ### Finite-state Markov kernel and discrete-time $n$-coalescent law -/

section DiscreteCoalescentLaw

/-- Path law of the discrete-time $n$-coalescent on `ℕ → FinPartition n`, started from the
singleton partition `⊥` and evolving with transition matrix `coalescentTransitionMatrix Φ n`. -/
noncomputable def discreteCoalescentLaw (Φ : (j : ℕ) → (Fin j → ℕ) → ℝ)
    (hΦ : IsCoalescentProbFamily Φ) (n : ℕ) (hn : 1 ≤ n) :
    Measure (ℕ → FinPartition n) :=
  TauCeti.Probability.markovChainLaw (Measure.dirac (⊥ : FinPartition n))
    (PaperLib.ProbabilityTheory.IsStochasticMatrix.toMarkovKernel
      (hΦ.isStochasticMatrix_coalescentTransitionMatrix hn))

/-- Definitional formula for `ProbabilityTheory.discreteCoalescentLaw`. -/
lemma discreteCoalescentLaw_def (Φ : (j : ℕ) → (Fin j → ℕ) → ℝ)
    (hΦ : IsCoalescentProbFamily Φ) (n : ℕ) (hn : 1 ≤ n) :
    discreteCoalescentLaw Φ hΦ n hn =
      TauCeti.Probability.markovChainLaw (Measure.dirac (⊥ : FinPartition n))
        (PaperLib.ProbabilityTheory.IsStochasticMatrix.toMarkovKernel
          (hΦ.isStochasticMatrix_coalescentTransitionMatrix hn)) := rfl

/-- `discreteCoalescentLaw Φ hΦ n hn` is a probability measure on `ℕ → FinPartition n`. -/
instance instIsProbabilityMeasureDiscreteCoalescentLaw (Φ : (j : ℕ) → (Fin j → ℕ) → ℝ)
    (hΦ : IsCoalescentProbFamily Φ) (n : ℕ) (hn : 1 ≤ n) :
    IsProbabilityMeasure (discreteCoalescentLaw Φ hΦ n hn) := by
  rw [discreteCoalescentLaw_def]
  infer_instance

/-- Initial distribution of `discreteCoalescentLaw`: at generation `0`, the coalescent starts
almost surely at `⊥`. -/
@[simp]
theorem discreteCoalescentLaw_map_eval_zero (Φ : (j : ℕ) → (Fin j → ℕ) → ℝ)
    (hΦ : IsCoalescentProbFamily Φ) (n : ℕ) (hn : 1 ≤ n) :
    (discreteCoalescentLaw Φ hΦ n hn).map (fun ω ↦ ω 0) = Measure.dirac ⊥ := by
  rw [discreteCoalescentLaw_def, TauCeti.Probability.markovChainLaw_map_eval_zero]

/-- Exact joint two-step identity for `discreteCoalescentLaw`: for every generation `r : ℕ` and
states `π, π' : FinPartition n`,
`ℙ(Π_r = π, Π_{r+1} = π') = ℙ(Π_r = π) * coalescentTransitionMatrix Φ n π π'`. -/
theorem discreteCoalescentLaw_joint_succ_real (Φ : (j : ℕ) → (Fin j → ℕ) → ℝ)
    (hΦ : IsCoalescentProbFamily Φ) (n : ℕ) (hn : 1 ≤ n) (r : ℕ)
    (π π' : FinPartition n) :
    (discreteCoalescentLaw Φ hΦ n hn).real {ω | ω r = π ∧ ω (r + 1) = π'} =
      (discreteCoalescentLaw Φ hΦ n hn).real {ω | ω r = π} *
        coalescentTransitionMatrix Φ n π π' := by
  let P := coalescentTransitionMatrix Φ n
  let hP := hΦ.isStochasticMatrix_coalescentTransitionMatrix hn
  let κ := PaperLib.ProbabilityTheory.IsStochasticMatrix.toMarkovKernel hP
  let μ := discreteCoalescentLaw Φ hΦ n hn
  have hpair := TauCeti.Probability.markovChainLaw_map_pair_succ
    (Measure.dirac (⊥ : FinPartition n)) κ r
  have hevent : {ω : ℕ → FinPartition n | ω r = π ∧ ω (r + 1) = π'} =
      (fun ω : ℕ → FinPartition n ↦ (ω r, ω (r + 1))) ⁻¹' {(π, π')} := by ext ω; simp
  have hevent_r : {ω : ℕ → FinPartition n | ω r = π} =
      (fun ω : ℕ → FinPartition n ↦ ω r) ⁻¹' {π} := by ext ω; simp
  have hmeas_pair : Measurable (fun ω : ℕ → FinPartition n ↦ (ω r, ω (r + 1))) :=
    (measurable_pi_apply r).prodMk (measurable_pi_apply (r + 1))
  have hcalc : μ {ω | ω r = π ∧ ω (r + 1) = π'} =
      μ {ω | ω r = π} * ENNReal.ofReal (P π π') := by
    rw [hevent, ← Measure.map_apply hmeas_pair (measurableSet_singleton _),
      show μ = TauCeti.Probability.markovChainLaw (Measure.dirac ⊥) κ from rfl, hpair]
    have hrect : ({(π, π')} : Set (FinPartition n × FinPartition n)) = {π} ×ˢ {π'} := by
      ext p; simp [Prod.ext_iff]
    rw [hrect, Measure.compProd_apply_prod (measurableSet_singleton π) (measurableSet_singleton π'),
      lintegral_singleton, Measure.map_apply (measurable_pi_apply r) (measurableSet_singleton π),
      ← hevent_r, PaperLib.ProbabilityTheory.IsStochasticMatrix.toMarkovKernel_apply_singleton]
    exact mul_comm _ _
  rw [measureReal_def, hcalc, ENNReal.toReal_mul, ← measureReal_def,
    ENNReal.toReal_ofReal (hP.nonneg π π')]

/-- Conditional one-step transition probability identity for `discreteCoalescentLaw`: whenever
`ℙ(Π_r = π) ≠ 0`, `ℙ(Π_r = π, Π_{r+1} = π') / ℙ(Π_r = π) = coalescentTransitionMatrix Φ n π π'`. -/
theorem discreteCoalescentLaw_transition_eq (Φ : (j : ℕ) → (Fin j → ℕ) → ℝ)
    (hΦ : IsCoalescentProbFamily Φ) (n : ℕ) (hn : 1 ≤ n) (r : ℕ)
    {π : FinPartition n} (hπ : (discreteCoalescentLaw Φ hΦ n hn).real {ω | ω r = π} ≠ 0)
    (π' : FinPartition n) :
    (discreteCoalescentLaw Φ hΦ n hn).real {ω | ω r = π ∧ ω (r + 1) = π'} /
      (discreteCoalescentLaw Φ hΦ n hn).real {ω | ω r = π} =
      coalescentTransitionMatrix Φ n π π' := by
  rw [discreteCoalescentLaw_joint_succ_real, mul_div_cancel_left₀ _ hπ]

end DiscreteCoalescentLaw

end ProbabilityTheory
