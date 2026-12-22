/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.InformationTheory.Entropy.MarkovChain

/-!
# Global Markov Separation and the Shannon Data Processing Inequality

Global past-future conditional independence separation, monotone and antitone subchain
invariance, time-reversal symmetry, stochastic innovation and deterministic transition
constructors, and the discrete Shannon data processing inequality with conditional mutual
information gap and sufficient-statistic equality characterizations for finite-horizon
Markov chains, proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main results

- `IsDiscreteMarkovChain.blockCondIndep_Iio_Ioi`, `IsDiscreteMarkovChain.blockCondIndep_Iic_Ici`,
  `IsDiscreteMarkovChain.blockCondIndep_of_subset`, `IsDiscreteMarkovChain.blockCondIndep_of_le`,
  `IsDiscreteMarkovChain.subsigmaCondIndep_of_le`,
  `IsDiscreteMarkovChain.subsigmaCondIndep_of_ge`.
- `IsDiscreteMarkovChain.comp_mono`, `IsDiscreteMarkovChain.comp_anti`,
  `IsDiscreteMarkovChain.rev`, `blockCondIndep_step_of_indep_noise`,
  `isDiscreteMarkovChain_of_step_indep`, `isDiscreteMarkovChain_of_comp`.
- `IsDiscreteMarkovChain.condMutualInfoRVReal_eq_zero_of_le`,
  `IsDiscreteMarkovChain.condMutualInfoRVReal_eq_zero_of_ge`,
  `IsDiscreteMarkovChain.condEntropyRVReal_eq_of_le`,
  `IsDiscreteMarkovChain.condEntropyRVReal_left_eq_of_le`,
  `IsDiscreteMarkovChain.toReal_mutualInfoRV_prod_right_eq_of_le`,
  `IsDiscreteMarkovChain.toReal_mutualInfoRV_prod_left_eq_of_le`,
  `IsDiscreteMarkovChain.toReal_mutualInfoRV_sub_eq_condMutualInfoRVReal`,
  `IsDiscreteMarkovChain.toReal_mutualInfoRV_sub_right`,
  `IsDiscreteMarkovChain.toReal_mutualInfoRV_le_left`,
  `IsDiscreteMarkovChain.toReal_mutualInfoRV_le_right`,
  `IsDiscreteMarkovChain.toReal_mutualInfoRV_le_of_le`,
  `IsDiscreteMarkovChain.mutualInfoRV_le_left`, `IsDiscreteMarkovChain.mutualInfoRV_le_right`,
  `IsDiscreteMarkovChain.mutualInfoRV_le_of_le`,
  `IsDiscreteMarkovChain.toReal_mutualInfoRV_eq_left_iff`,
  `IsDiscreteMarkovChain.mutualInfoRV_eq_left_iff_subsigmaCondIndep`,
  `exists_fin_four_bool_isDiscreteMarkovChain_strict_dpi`.

## References

- Thomas M. Cover and Joy A. Thomas, *Elements of Information Theory*, 2nd ed.,
  Wiley-Interscience, Hoboken, NJ, 2006, `doi:10.1002/047174882x`, ISBN 978-0-471-24195-9.
- Solomon Kullback and Richard A. Leibler, *On Information and Sufficiency*,
  The Annals of Mathematical Statistics, 1951, `doi:10.1214/aoms/1177729694`.
- Tobias Fritz, *A synthetic approach to Markov kernels, conditional independence and theorems on
  sufficient statistics*, Advances in Mathematics, 2020, `doi:10.1016/j.aim.2020.107239`.
* Zhuo Ouyang, Kaiwen Hu, Qi Zhang, Yifei Wang, Yisen Wang, *Projection Head is Secretly an
  Information Bottleneck*, arXiv:2503.00507 (2025) (source licensed under CC BY 4.0).

## Tags

markov chain, global markov property, data processing inequality, mutual information, entropy
-/

public section
noncomputable section
open MeasureTheory ProbabilityTheory TauCeti.Probability

namespace InformationTheory

/-! ### 1. Global Markov separation via Dawid's semi-graphoid calculus -/

section GlobalMarkov

private lemma blockSigma_singleton_eq_comap_dp {Ω I : Type*} {α : I → Type*}
    [∀ j, MeasurableSpace (α j)] (X : ∀ j : I, Ω → α j) (i : I) :
    blockSigma X ({i} : Set I) = MeasurableSpace.comap (X i) inferInstance := by
  refine le_antisymm (blockSigma_le_iff.mpr ?_)
    (measurable_blockSigma_of_mem (Set.mem_singleton i)).comap_le
  rintro j rfl; exact comap_measurable (X j)

variable {Ω : Type*} [MeasurableSpace Ω] {n : ℕ} {α : Fin n → Type*}
  [∀ i, MeasurableSpace (α i)] {X : ∀ i : Fin n, Ω → α i} {P : Measure Ω} [IsFiniteMeasure P]

private lemma blockCondIndep_Iio_future_bdd (hMC : IsDiscreteMarkovChain X P)
    (hX : ∀ i, Measurable (X i)) (j : Fin n) :
    ∀ d : ℕ, blockCondIndep X P (Finset.Iio j : Set (Fin n))
      {r : Fin n | j.val < r.val ∧ r.val ≤ j.val + d} {j} := by
  have hsemi := isSemiGraphoid_blockCondIndep (μ := P) hX
  intro d; induction d with
  | zero =>
    have hempty : {r : Fin n | j.val < r.val ∧ r.val ≤ j.val + 0} = ∅ := by
      ext r; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]; omega
    rw [hempty]; exact hsemi.trivial_right _ _
  | succ d ih =>
    set Bd : Set (Fin n) := {r : Fin n | j.val < r.val ∧ r.val ≤ j.val + d}
    by_cases hk : (j.val + d) + 1 < n
    · let u : Fin n := ⟨j.val + d, Nat.lt_of_succ_lt hk⟩
      let v : Fin n := ⟨(j.val + d) + 1, hk⟩
      let E : Set (Fin n) := (Bd ∪ {j}) \ {u}
      have hu : ({u} : Set (Fin n)) ⊆ Bd ∪ {j} := by
        rintro r rfl; rcases Nat.eq_zero_or_pos d with rfl | hd
        · exact Or.inr (Fin.ext (by simp [u]))
        · exact Or.inl ⟨by simp [u]; omega, le_rfl⟩
      have hAE : (Finset.Iio j : Set (Fin n)) ∪ E ⊆
          ((Finset.univ.filter fun r : Fin n ↦ r.val < j.val + d : Finset (Fin n)) :
            Set (Fin n)) := by
        intro r hr; simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
        rcases hr with hrA | ⟨hrB | hrj, hru⟩
        · simp only [Finset.mem_coe, Finset.mem_Iio, Fin.lt_def] at hrA; omega
        · exact lt_of_le_of_ne hrB.2 fun hval ↦ hru (Fin.ext hval)
        · have hne : r.val ≠ j.val + d := fun hval ↦ hru (Fin.ext hval)
          have hval : r.val = j.val := congrArg Fin.val (Set.mem_singleton_iff.mp hrj)
          omega
      have hstep : blockCondIndep X P ((Finset.Iio j : Set (Fin n)) ∪ E) {v} {u} :=
        hsemi.mono_left hAE (hsemi.symm (isDiscreteMarkovChain_iff.mp hMC (j.val + d) hk))
      have hwu : blockCondIndep X P (Finset.Iio j : Set (Fin n)) {v} (Bd ∪ {j}) := by
        have h1 := (hsemi.weak_union hstep.symm).symm
        rwa [Set.union_sdiff_cancel hu] at h1
      have hBsucc : {r : Fin n | j.val < r.val ∧ r.val ≤ j.val + (d + 1)} = Bd ∪ {v} := by
        ext r
        simp only [Bd, v, Set.mem_ofPred_eq, Set.mem_union, Set.mem_singleton_iff, Fin.ext_iff]
        omega
      rw [hBsucc]
      exact hsemi.contraction ih hwu
    · have hBeq : {r : Fin n | j.val < r.val ∧ r.val ≤ j.val + (d + 1)} = Bd := by
        ext r; simp only [Bd, Set.mem_ofPred_eq]; have := r.isLt; omega
      rwa [hBeq]

/-- **Strict global Markov separation**: in a discrete finite-horizon Markov chain `X`, the
strict past `Finset.Iio j` and the strict future `Finset.Ioi j` are block conditionally
independent given the present state `{j}` under any finite measure `P`. -/
theorem IsDiscreteMarkovChain.blockCondIndep_Iio_Ioi (hMC : IsDiscreteMarkovChain X P)
    (hX : ∀ i, Measurable (X i)) (j : Fin n) :
    blockCondIndep X P (Finset.Iio j : Set (Fin n)) (Finset.Ioi j : Set (Fin n)) {j} := by
  have hbdd := blockCondIndep_Iio_future_bdd hMC hX j n
  have hIoi : {r : Fin n | j.val < r.val ∧ r.val ≤ j.val + n} =
      (Finset.Ioi j : Set (Fin n)) := by
    ext r; simp only [Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_Ioi, Fin.lt_def]
    have := r.isLt; omega
  rwa [hIoi] at hbdd

/-- **Weak global Markov separation**: in a discrete finite-horizon Markov chain `X`, the weak
past `Finset.Iic j` and the weak future `Finset.Ici j` are block conditionally independent given
the present state `{j}` under any finite measure `P`. -/
theorem IsDiscreteMarkovChain.blockCondIndep_Iic_Ici (hMC : IsDiscreteMarkovChain X P)
    (hX : ∀ i, Measurable (X i)) (j : Fin n) :
    blockCondIndep X P (Finset.Iic j : Set (Fin n)) (Finset.Ici j : Set (Fin n)) {j} := by
  rw [← blockCondIndep_sdiff_left_iff hX, ← blockCondIndep_sdiff_right_iff hX]
  have hL : (Finset.Iic j : Set (Fin n)) \ {j} = (Finset.Iio j : Set (Fin n)) := by
    ext r; simp only [Set.mem_sdiff, Finset.mem_coe, Finset.mem_Iic, Set.mem_singleton_iff,
      Finset.mem_Iio, lt_iff_le_and_ne]
  have hR : (Finset.Ici j : Set (Fin n)) \ {j} = (Finset.Ioi j : Set (Fin n)) := by
    ext r; simp only [Set.mem_sdiff, Finset.mem_coe, Finset.mem_Ici, Set.mem_singleton_iff,
      Finset.mem_Ioi, lt_iff_le_and_ne, ne_comm]
  rw [hL, hR]; exact hMC.blockCondIndep_Iio_Ioi hX j

/-- **Subset global Markov separation**: for any coordinate subsets `A ⊆ {r | r ≤ j}` and
`B ⊆ {r | j ≤ r}`, `A` and `B` are block conditionally independent given `{j}`. -/
theorem IsDiscreteMarkovChain.blockCondIndep_of_subset (hMC : IsDiscreteMarkovChain X P)
    (hX : ∀ i, Measurable (X i)) {j : Fin n} {A B : Set (Fin n)}
    (hA : A ⊆ {r : Fin n | r ≤ j}) (hB : B ⊆ {r : Fin n | j ≤ r}) :
    blockCondIndep X P A B {j} := by
  refine (isSemiGraphoid_blockCondIndep (μ := P) hX).mono ?_ ?_ (hMC.blockCondIndep_Iic_Ici hX j)
  · exact hA.trans fun r hr ↦ Finset.mem_coe.mpr (Finset.mem_Iic.mpr hr)
  · exact hB.trans fun r hr ↦ Finset.mem_coe.mpr (Finset.mem_Ici.mpr hr)

/-- **Three-point Markov separation (`blockCondIndep`)**: for `i ≤ j` and `j ≤ k`, `{i}` and
`{k}` are block conditionally independent given `{j}`. -/
theorem IsDiscreteMarkovChain.blockCondIndep_of_le (hMC : IsDiscreteMarkovChain X P)
    (hX : ∀ i, Measurable (X i)) {i j k : Fin n} (hij : i ≤ j) (hjk : j ≤ k) :
    blockCondIndep X P {i} {k} {j} :=
  hMC.blockCondIndep_of_subset hX (Set.singleton_subset_iff.mpr hij)
    (Set.singleton_subset_iff.mpr hjk)

/-- **Forward three-point sub-σ-algebra Markov property**: for `i ≤ j` and `j ≤ k`, `σ(X_i)` and
`σ(X_k)` are conditionally independent given `σ(X_j)` under `P`. -/
theorem IsDiscreteMarkovChain.subsigmaCondIndep_of_le (hMC : IsDiscreteMarkovChain X P)
    (hX : ∀ i, Measurable (X i)) {i j k : Fin n} (hij : i ≤ j) (hjk : j ≤ k) :
    SubsigmaCondIndep (MeasurableSpace.comap (X j) inferInstance)
      (MeasurableSpace.comap (X i) inferInstance)
      (MeasurableSpace.comap (X k) inferInstance) P := by
  have h := hMC.blockCondIndep_of_le hX hij hjk
  rwa [blockCondIndep_iff, blockSigma_singleton_eq_comap_dp, blockSigma_singleton_eq_comap_dp,
    blockSigma_singleton_eq_comap_dp] at h

/-- **Reverse three-point sub-σ-algebra Markov property**: for `k ≤ j` and `j ≤ i`, `σ(X_i)` and
`σ(X_k)` are conditionally independent given `σ(X_j)` under `P`. -/
theorem IsDiscreteMarkovChain.subsigmaCondIndep_of_ge (hMC : IsDiscreteMarkovChain X P)
    (hX : ∀ i, Measurable (X i)) {i j k : Fin n} (hkj : k ≤ j) (hji : j ≤ i) :
    SubsigmaCondIndep (MeasurableSpace.comap (X j) inferInstance)
      (MeasurableSpace.comap (X i) inferInstance)
      (MeasurableSpace.comap (X k) inferInstance) P :=
  (hMC.subsigmaCondIndep_of_le hX hkj hji).symm

end GlobalMarkov

/-! ### 2. Subchain, time-reversal, and stochastic innovation constructors -/

section Constructors

private lemma blockSigma_comp {Ω I J : Type*} {α : J → Type*} [∀ j, MeasurableSpace (α j)]
    (X : ∀ j : J, Ω → α j) (f : I → J) (S : Set I) :
    blockSigma (fun i ↦ X (f i)) S = blockSigma X (f '' S) := by
  refine le_antisymm (blockSigma_le_iff.mpr fun i hi ↦ ?_) (blockSigma_le_iff.mpr ?_)
  · exact measurable_blockSigma_of_mem (Z := X) (Set.mem_image_of_mem f hi)
  · rintro _ ⟨i, hi, rfl⟩; exact measurable_blockSigma_of_mem (Z := fun r ↦ X (f r)) hi

private lemma blockCondIndep_comp {Ω I J : Type*} [MeasurableSpace Ω] {α : J → Type*}
    [∀ j, MeasurableSpace (α j)] (X : ∀ j : J, Ω → α j) (P : Measure Ω) (f : I → J)
    (A B C : Set I) :
    blockCondIndep (fun i ↦ X (f i)) P A B C ↔
      blockCondIndep X P (f '' A) (f '' B) (f '' C) := by
  rw [blockCondIndep_iff, blockCondIndep_iff, blockSigma_comp X f, blockSigma_comp X f,
    blockSigma_comp X f]

private lemma condExp_indicator_eq_const_of_indep {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : @Measure Ω mΩ} [IsProbabilityMeasure P] {m₁ m₂ : MeasurableSpace Ω}
    (hm₁ : m₁ ≤ mΩ) (hm₂ : m₂ ≤ mΩ) (hind : Indep m₁ m₂ P)
    {t : Set Ω} (ht : MeasurableSet[m₁] t) :
    P[t.indicator (fun _ ↦ (1 : ℝ)) | m₂] =ᵐ[P] fun _ ↦ P.real t := by
  refine (ae_eq_condExp_of_forall_setIntegral_eq hm₂
    ((integrable_const (1 : ℝ)).indicator (hm₁ _ ht))
    (fun _ _ _ ↦ (integrable_const _).integrableOn) (fun s hs _ ↦ ?_)
    stronglyMeasurable_const.aestronglyMeasurable).symm
  rw [setIntegral_const, smul_eq_mul, setIntegral_indicator (hm₁ _ ht), setIntegral_const,
    smul_eq_mul, mul_one, Set.inter_comm, Measure.real, Measure.real, Measure.real,
    (Indep_iff m₁ m₂ P).mp hind t s ht hs, ENNReal.toReal_mul, mul_comm]

/-- **Monotone subchain invariance**: pulling back a discrete Markov chain `X` along any monotone
time map `f : Fin m → Fin n` yields a discrete Markov chain `(X (f r))_{r : Fin m}`. -/
theorem IsDiscreteMarkovChain.comp_mono {Ω : Type*} [MeasurableSpace Ω] {n m : ℕ}
    {α : Fin n → Type*} [∀ i, MeasurableSpace (α i)] {X : ∀ i : Fin n, Ω → α i}
    {P : Measure Ω} [IsFiniteMeasure P] (hMC : IsDiscreteMarkovChain X P)
    (hX : ∀ i, Measurable (X i)) {f : Fin m → Fin n} (hf : Monotone f) :
    IsDiscreteMarkovChain (fun r : Fin m ↦ X (f r)) P := by
  rw [isDiscreteMarkovChain_iff]; intro k hk
  rw [blockCondIndep_comp X P f, Set.image_singleton, Set.image_singleton]
  refine (isSemiGraphoid_blockCondIndep (μ := P) hX).symm
    (hMC.blockCondIndep_of_subset hX ?_ (Set.singleton_subset_iff.mpr (hf (Fin.le_def.mpr
      (Nat.le_succ k)))))
  rintro _ ⟨r, hr, rfl⟩
  simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hr
  exact hf (Fin.le_def.mpr (Nat.le_of_lt hr))

/-- **Antitone subchain invariance**: pulling back a discrete Markov chain `X` along any antitone
time map `f : Fin m → Fin n` yields a discrete Markov chain `(X (f r))_{r : Fin m}`. -/
theorem IsDiscreteMarkovChain.comp_anti {Ω : Type*} [MeasurableSpace Ω] {n m : ℕ}
    {α : Fin n → Type*} [∀ i, MeasurableSpace (α i)] {X : ∀ i : Fin n, Ω → α i}
    {P : Measure Ω} [IsFiniteMeasure P] (hMC : IsDiscreteMarkovChain X P)
    (hX : ∀ i, Measurable (X i)) {f : Fin m → Fin n} (hf : Antitone f) :
    IsDiscreteMarkovChain (fun r : Fin m ↦ X (f r)) P := by
  rw [isDiscreteMarkovChain_iff]; intro k hk
  rw [blockCondIndep_comp X P f, Set.image_singleton, Set.image_singleton]
  refine hMC.blockCondIndep_of_subset hX
    (Set.singleton_subset_iff.mpr (hf (Fin.le_def.mpr (Nat.le_succ k)))) ?_
  rintro _ ⟨r, hr, rfl⟩
  simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hr
  exact hf (Fin.le_def.mpr (Nat.le_of_lt hr))

/-- **Time-reversal symmetry**: reversing the time index of a discrete Markov chain `X` along
`Fin.rev : Fin n → Fin n` yields a discrete Markov chain `(X r.rev)_{r : Fin n}`. -/
theorem IsDiscreteMarkovChain.rev {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    {α : Fin n → Type*} [∀ i, MeasurableSpace (α i)] {X : ∀ i : Fin n, Ω → α i}
    {P : Measure Ω} [IsFiniteMeasure P] (hMC : IsDiscreteMarkovChain X P)
    (hX : ∀ i, Measurable (X i)) :
    IsDiscreteMarkovChain (fun r : Fin n ↦ X r.rev) P :=
  hMC.comp_anti hX fun _ _ h ↦ Fin.rev_le_rev.mpr h

/-- **Stochastic innovation step lemma**: if `X_{k+1} = g(X_k, N)` for a measurable transition `g`
and a measurable innovation `N` independent of the prefix `coordBlock X (Finset.Iio (k + 1))`,
then `X_{k+1}` is block conditionally independent of `{j : j < k}` given `{k}`. -/
theorem blockCondIndep_step_of_indep_noise {Ω : Type*} [mΩ : MeasurableSpace Ω] {n : ℕ}
    {α : Fin n → Type*} [∀ i, MeasurableSpace (α i)] {β : Type*} [mβ : MeasurableSpace β]
    {X : ∀ i : Fin n, Ω → α i} {P : Measure Ω} [IsProbabilityMeasure P]
    (hX : ∀ i, Measurable (X i)) {k : ℕ} (hk : k + 1 < n) {N : Ω → β} (hN : Measurable N)
    (hind : IndepFun N (coordBlock X (Finset.Iio ⟨k + 1, hk⟩)) P)
    {g : α ⟨k, Nat.lt_of_succ_lt hk⟩ × β → α ⟨k + 1, hk⟩} (hg : Measurable g)
    (hstep : ∀ ω, X ⟨k + 1, hk⟩ ω = g (X ⟨k, Nat.lt_of_succ_lt hk⟩ ω, N ω)) :
    blockCondIndep X P {⟨k + 1, hk⟩}
      ((Finset.univ.filter fun j : Fin n ↦ j.val < k : Finset (Fin n)) : Set (Fin n))
      {⟨k, Nat.lt_of_succ_lt hk⟩} := by
  let u : Fin n := ⟨k, Nat.lt_of_succ_lt hk⟩
  let v : Fin n := ⟨k + 1, hk⟩
  set S_past : Set (Fin n) :=
    ((Finset.univ.filter fun j : Fin n ↦ j.val < k : Finset (Fin n)) : Set (Fin n))
  have hm_k : blockSigma X {u} ≤ mΩ := blockSigma_le {u} fun i _ ↦ hX i
  have hm_past : blockSigma X S_past ≤ mΩ := blockSigma_le S_past fun i _ ↦ hX i
  have hm_N : MeasurableSpace.comap N mβ ≤ mΩ := hN.comap_le
  have hIio_eq : (Finset.Iio v : Set (Fin n)) = S_past ∪ {u} := by
    ext r
    simp only [S_past, v, u, Finset.mem_coe, Finset.mem_Iio, Set.mem_union, Finset.mem_filter,
      Finset.mem_univ, true_and, Set.mem_singleton_iff, Fin.lt_def, Fin.ext_iff]
    omega
  have hind_sup : Indep (MeasurableSpace.comap N mβ)
      (blockSigma X S_past ⊔ blockSigma X {u}) P := by
    have h1 : Indep (MeasurableSpace.comap N mβ)
        (MeasurableSpace.comap (coordBlock X (Finset.Iio v)) inferInstance) P := hind
    have hcb : coordBlock X (Finset.Iio v) = fun ω ↦ (Finset.Iio v).restrict fun i ↦ X i ω :=
      coordBlock_def X (Finset.Iio v)
    rwa [hcb, ← blockSigma_coe_eq_comap_finset_restrict X (Finset.Iio v), hIio_eq,
      blockSigma_union] at h1
  have hind_k : Indep (MeasurableSpace.comap N mβ) (blockSigma X {u}) P :=
    indep_of_indep_of_le_right hind_sup le_sup_right
  have hCI_N : SubsigmaCondIndep (blockSigma X {u}) (MeasurableSpace.comap N mβ)
      (blockSigma X S_past) P := by
    rw [subsigmaCondIndep_iff_condExp_indicator_eq hm_k hm_N hm_past]; intro t ht
    exact (condExp_indicator_eq_const_of_indep hm_N (sup_le hm_past hm_k) hind_sup ht).trans
      (condExp_indicator_eq_const_of_indep hm_N hm_k hind_k ht).symm
  have hCI_k : SubsigmaCondIndep (blockSigma X {u}) (blockSigma X {u}) (blockSigma X S_past) P :=
    subsigmaCondIndep_of_le_left hm_k le_rfl hm_past
  have hCI_sup : SubsigmaCondIndep (blockSigma X {u})
      (blockSigma X {u} ⊔ MeasurableSpace.comap N mβ) (blockSigma X S_past) P :=
    SubsigmaCondIndep.sup_left hm_k hm_k hm_N hm_past hCI_k (by simpa [sup_idem] using hCI_N)
  have hmeas_v : Measurable[blockSigma X {u} ⊔ MeasurableSpace.comap N mβ] (X v) := by
    rw [funext hstep]
    exact hg.comp (((measurable_blockSigma_of_mem (Set.mem_singleton u)).mono le_sup_left
      le_rfl).prodMk ((comap_measurable N).mono le_sup_right le_rfl))
  rw [blockCondIndep_iff]
  exact hCI_sup.mono_left (blockSigma_le_iff.mpr fun _ hr ↦ Set.mem_singleton_iff.mp hr ▸ hmeas_v)

/-- **Stochastic innovation Markov chain constructor**: if at each step `k + 1 < n` the state
`X_{k+1}` is generated as `g_k(X_k, N_k)` from a measurable innovation `N_k` independent of the
prefix `coordBlock X (Finset.Iio (k + 1))`, then `X` is a discrete Markov chain. -/
theorem isDiscreteMarkovChain_of_step_indep {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    {α : Fin n → Type*} [∀ i, MeasurableSpace (α i)] {β : ℕ → Type*} [∀ k, MeasurableSpace (β k)]
    {X : ∀ i : Fin n, Ω → α i} {P : Measure Ω} [IsProbabilityMeasure P]
    (hX : ∀ i, Measurable (X i)) (N : ∀ k, Ω → β k) (hN : ∀ k, Measurable (N k))
    (hind : ∀ (k : ℕ) (hk : k + 1 < n),
      IndepFun (N k) (coordBlock X (Finset.Iio ⟨k + 1, hk⟩)) P)
    (g : ∀ (k : ℕ) (hk : k + 1 < n), α ⟨k, Nat.lt_of_succ_lt hk⟩ × β k → α ⟨k + 1, hk⟩)
    (hg : ∀ k hk, Measurable (g k hk))
    (hstep : ∀ (k : ℕ) (hk : k + 1 < n) (ω : Ω),
      X ⟨k + 1, hk⟩ ω = g k hk (X ⟨k, Nat.lt_of_succ_lt hk⟩ ω, N k ω)) :
    IsDiscreteMarkovChain X P :=
  fun k hk ↦ blockCondIndep_step_of_indep_noise hX hk (hN k) (hind k hk) (hg k hk) (hstep k hk)

/-- **Deterministic composition Markov chain constructor**: if each state `X_{k+1}` is a
measurable deterministic function `g_k(X_k)` of the preceding state `X_k`, then `X` is a discrete
Markov chain under any finite measure `P`. -/
theorem isDiscreteMarkovChain_of_comp {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    {α : Fin n → Type*} [∀ i, MeasurableSpace (α i)] {X : ∀ i : Fin n, Ω → α i}
    {P : Measure Ω} [IsFiniteMeasure P] (hX : ∀ i, Measurable (X i))
    (g : ∀ (k : ℕ) (hk : k + 1 < n), α ⟨k, Nat.lt_of_succ_lt hk⟩ → α ⟨k + 1, hk⟩)
    (hg : ∀ k hk, Measurable (g k hk))
    (hstep : ∀ (k : ℕ) (hk : k + 1 < n) (ω : Ω),
      X ⟨k + 1, hk⟩ ω = g k hk (X ⟨k, Nat.lt_of_succ_lt hk⟩ ω)) :
    IsDiscreteMarkovChain X P := by
  rw [isDiscreteMarkovChain_iff]; intro k hk; rw [blockCondIndep_iff]
  refine subsigmaCondIndep_of_le_left
    (blockSigma_le _ fun i _ ↦ hX i) (blockSigma_le_iff.mpr ?_) (blockSigma_le _ fun i _ ↦ hX i)
  rintro _ rfl; rw [funext (hstep k hk)]
  exact (hg k hk).comp (measurable_blockSigma_of_mem (Set.mem_singleton _))

end Constructors

/-! ### 3. Information cutoff and the Shannon Data Processing Inequality -/

private lemma condEntropyRVReal_prod_swap_right {Ω α β γ : Type*} [MeasurableSpace Ω]
    [Fintype α] [MeasurableSpace α] [MeasurableSingletonClass α]
    [Fintype β] [MeasurableSpace β] [MeasurableSingletonClass β]
    [Fintype γ] [MeasurableSpace γ] [MeasurableSingletonClass γ]
    {U : Ω → α} {V : Ω → β} {W : Ω → γ} {P : Measure Ω}
    (hU : AEMeasurable U P) (hV : AEMeasurable V P) (hW : AEMeasurable W P) :
    condEntropyRVReal U (fun ω ↦ (V ω, W ω)) P =
      condEntropyRVReal U (fun ω ↦ (W ω, V ω)) P := by
  change condEntropyRVReal U (MeasurableEquiv.prodComm ∘ fun ω ↦ (W ω, V ω)) P = _
  exact condEntropyRVReal_comp_equiv_right MeasurableEquiv.prodComm hU (hW.prodMk hV)

section EntropyCutoff

variable {Ω : Type*} [MeasurableSpace Ω] {n : ℕ} {α : Fin n → Type*}
  [∀ i, Fintype (α i)] [∀ i, MeasurableSpace (α i)] [∀ i, MeasurableSingletonClass (α i)]
  {X : ∀ i : Fin n, Ω → α i} {P : Measure Ω} [IsProbabilityMeasure P]

/-- **Forward conditional mutual information cutoff**: for `i ≤ j` and `j ≤ k` in a
finite-alphabet discrete Markov chain `X`, `I_{P,ℝ}(X_i; X_k ∣ X_j) = 0`. -/
theorem IsDiscreteMarkovChain.condMutualInfoRVReal_eq_zero_of_le
    (hMC : IsDiscreteMarkovChain X P) (hX : ∀ i, Measurable (X i))
    {i j k : Fin n} (hij : i ≤ j) (hjk : j ≤ k) :
    condMutualInfoRVReal (X i) (X k) (X j) P = 0 :=
  (subsigmaCondIndep_comap_iff_condMutualInfoRVReal_eq_zero (hX i) (hX k) (hX j)).mp
    (hMC.subsigmaCondIndep_of_le hX hij hjk)

/-- **Reverse conditional mutual information cutoff**: for `k ≤ j` and `j ≤ i` in a
finite-alphabet discrete Markov chain `X`, `I_{P,ℝ}(X_i; X_k ∣ X_j) = 0`. -/
theorem IsDiscreteMarkovChain.condMutualInfoRVReal_eq_zero_of_ge
    (hMC : IsDiscreteMarkovChain X P) (hX : ∀ i, Measurable (X i))
    {i j k : Fin n} (hkj : k ≤ j) (hji : j ≤ i) :
    condMutualInfoRVReal (X i) (X k) (X j) P = 0 :=
  (subsigmaCondIndep_comap_iff_condMutualInfoRVReal_eq_zero (hX i) (hX k) (hX j)).mp
    (hMC.subsigmaCondIndep_of_ge hX hkj hji)

/-- **Future conditional entropy Markov reduction**: for `i ≤ j` and `j ≤ k`,
`H_{P,ℝ}(X_k ∣ X_i, X_j) = H_{P,ℝ}(X_k ∣ X_j)`. -/
theorem IsDiscreteMarkovChain.condEntropyRVReal_eq_of_le
    (hMC : IsDiscreteMarkovChain X P) (hX : ∀ i, Measurable (X i))
    {i j k : Fin n} (hij : i ≤ j) (hjk : j ≤ k) :
    condEntropyRVReal (X k) (fun ω ↦ (X i ω, X j ω)) P = condEntropyRVReal (X k) (X j) P :=
  condEntropyRVReal_eq_of_subsigmaCondIndep (hX k) (hX i) (hX j)
    (hMC.subsigmaCondIndep_of_ge hX hij hjk)

/-- **Past conditional entropy Markov reduction**: for `i ≤ j` and `j ≤ k`,
`H_{P,ℝ}(X_i ∣ X_k, X_j) = H_{P,ℝ}(X_i ∣ X_j)`. -/
theorem IsDiscreteMarkovChain.condEntropyRVReal_left_eq_of_le
    (hMC : IsDiscreteMarkovChain X P) (hX : ∀ i, Measurable (X i))
    {i j k : Fin n} (hij : i ≤ j) (hjk : j ≤ k) :
    condEntropyRVReal (X i) (fun ω ↦ (X k ω, X j ω)) P = condEntropyRVReal (X i) (X j) P :=
  condEntropyRVReal_eq_of_subsigmaCondIndep (hX i) (hX k) (hX j)
    (hMC.subsigmaCondIndep_of_le hX hij hjk)

/-- **Data-processing gap identity (post-processing form)**: for `i ≤ j` and `j ≤ k`,
`I_{P,ℝ}(X_i; X_j) - I_{P,ℝ}(X_i; X_k) = I_{P,ℝ}(X_i; X_j ∣ X_k)`. -/
theorem IsDiscreteMarkovChain.toReal_mutualInfoRV_sub_eq_condMutualInfoRVReal
    (hMC : IsDiscreteMarkovChain X P) (hX : ∀ i, Measurable (X i))
    {i j k : Fin n} (hij : i ≤ j) (hjk : j ≤ k) :
    (mutualInfoRV (X i) (X j) P).toReal - (mutualInfoRV (X i) (X k) P).toReal =
      condMutualInfoRVReal (X i) (X j) (X k) P := by
  have hswap : condEntropyRVReal (X i) (fun ω ↦ (X j ω, X k ω)) P =
      condEntropyRVReal (X i) (X j) P :=
    (condEntropyRVReal_prod_swap_right (hX i).aemeasurable (hX j).aemeasurable
      (hX k).aemeasurable).trans (hMC.condEntropyRVReal_left_eq_of_le hX hij hjk)
  linarith [toReal_mutualInfoRV_eq_sub_condEntropyRVReal (P := P)
      (hX i).aemeasurable (hX j).aemeasurable,
    toReal_mutualInfoRV_eq_sub_condEntropyRVReal (P := P)
      (hX i).aemeasurable (hX k).aemeasurable,
    condMutualInfoRVReal_eq_cond_sub (P := P)
      (hX i).aemeasurable (hX j).aemeasurable (hX k).aemeasurable, hswap]

/-- **Data-processing gap identity (pre-processing form)**: for `i ≤ j` and `j ≤ k`,
`I_{P,ℝ}(X_j; X_k) - I_{P,ℝ}(X_i; X_k) = I_{P,ℝ}(X_k; X_j ∣ X_i)`. -/
theorem IsDiscreteMarkovChain.toReal_mutualInfoRV_sub_right
    (hMC : IsDiscreteMarkovChain X P) (hX : ∀ i, Measurable (X i))
    {i j k : Fin n} (hij : i ≤ j) (hjk : j ≤ k) :
    (mutualInfoRV (X j) (X k) P).toReal - (mutualInfoRV (X i) (X k) P).toReal =
      condMutualInfoRVReal (X k) (X j) (X i) P := by
  have hswap : condEntropyRVReal (X k) (fun ω ↦ (X j ω, X i ω)) P =
      condEntropyRVReal (X k) (X j) P :=
    (condEntropyRVReal_prod_swap_right (hX k).aemeasurable (hX j).aemeasurable
      (hX i).aemeasurable).trans (hMC.condEntropyRVReal_eq_of_le hX hij hjk)
  rw [mutualInfoRV_comm (hX j).aemeasurable (hX k).aemeasurable,
    mutualInfoRV_comm (hX i).aemeasurable (hX k).aemeasurable]
  linarith [toReal_mutualInfoRV_eq_sub_condEntropyRVReal (P := P)
      (hX k).aemeasurable (hX j).aemeasurable,
    toReal_mutualInfoRV_eq_sub_condEntropyRVReal (P := P)
      (hX k).aemeasurable (hX i).aemeasurable,
    condMutualInfoRVReal_eq_cond_sub (P := P)
      (hX k).aemeasurable (hX j).aemeasurable (hX i).aemeasurable, hswap]

/-- **Equality characterization in the Data Processing Inequality (`condMutualInfoRVReal`)**: for
`i ≤ j` and `j ≤ k` in a finite-alphabet discrete Markov chain `X`,
`I_{P,ℝ}(X_i; X_k) = I_{P,ℝ}(X_i; X_j)` holds if and only if `I_{P,ℝ}(X_i; X_j ∣ X_k) = 0`. -/
theorem IsDiscreteMarkovChain.toReal_mutualInfoRV_eq_left_iff
    (hMC : IsDiscreteMarkovChain X P) (hX : ∀ i, Measurable (X i))
    {i j k : Fin n} (hij : i ≤ j) (hjk : j ≤ k) :
    (mutualInfoRV (X i) (X k) P).toReal = (mutualInfoRV (X i) (X j) P).toReal ↔
      condMutualInfoRVReal (X i) (X j) (X k) P = 0 := by
  have h := hMC.toReal_mutualInfoRV_sub_eq_condMutualInfoRVReal hX hij hjk
  exact ⟨fun heq ↦ by linarith, fun h0 ↦ by linarith⟩

end EntropyCutoff

section MutualInfoDPI

variable {Ω : Type*} [MeasurableSpace Ω] {n : ℕ} {α : Fin n → Type*}
  [∀ i, Finite (α i)] [∀ i, MeasurableSpace (α i)] [∀ i, MeasurableSingletonClass (α i)]
  {X : ∀ i : Fin n, Ω → α i} {P : Measure Ω} [IsProbabilityMeasure P]

/-- **Right joint-pair mutual information collapse**: for `i ≤ j` and `j ≤ k`,
`I_{P,ℝ}(X_i; (X_j, X_k)) = I_{P,ℝ}(X_i; X_j)`. -/
theorem IsDiscreteMarkovChain.toReal_mutualInfoRV_prod_right_eq_of_le
    (hMC : IsDiscreteMarkovChain X P) (hX : ∀ i, Measurable (X i))
    {i j k : Fin n} (hij : i ≤ j) (hjk : j ≤ k) :
    (mutualInfoRV (X i) (fun ω ↦ (X j ω, X k ω)) P).toReal =
      (mutualInfoRV (X i) (X j) P).toReal := by
  let _ := fun r ↦ Fintype.ofFinite (α r)
  rw [toReal_mutualInfoRV_eq_sub_condEntropyRVReal (hX i).aemeasurable
      ((hX j).prodMk (hX k)).aemeasurable,
    toReal_mutualInfoRV_eq_sub_condEntropyRVReal (hX i).aemeasurable (hX j).aemeasurable,
    condEntropyRVReal_prod_swap_right (hX i).aemeasurable (hX j).aemeasurable (hX k).aemeasurable,
    hMC.condEntropyRVReal_left_eq_of_le hX hij hjk]

/-- **Left joint-pair mutual information collapse**: for `i ≤ j` and `j ≤ k`,
`I_{P,ℝ}((X_i, X_j); X_k) = I_{P,ℝ}(X_j; X_k)`. -/
theorem IsDiscreteMarkovChain.toReal_mutualInfoRV_prod_left_eq_of_le
    (hMC : IsDiscreteMarkovChain X P) (hX : ∀ i, Measurable (X i))
    {i j k : Fin n} (hij : i ≤ j) (hjk : j ≤ k) :
    (mutualInfoRV (fun ω ↦ (X i ω, X j ω)) (X k) P).toReal =
      (mutualInfoRV (X j) (X k) P).toReal := by
  let _ := fun r ↦ Fintype.ofFinite (α r)
  rw [mutualInfoRV_comm ((hX i).prodMk (hX j)).aemeasurable (hX k).aemeasurable,
    mutualInfoRV_comm (hX j).aemeasurable (hX k).aemeasurable,
    toReal_mutualInfoRV_eq_sub_condEntropyRVReal (hX k).aemeasurable
      ((hX i).prodMk (hX j)).aemeasurable,
    toReal_mutualInfoRV_eq_sub_condEntropyRVReal (hX k).aemeasurable (hX j).aemeasurable,
    hMC.condEntropyRVReal_eq_of_le hX hij hjk]

/-- **Shannon Data Processing Inequality (post-processing, real-valued)**: for `i ≤ j` and `j ≤ k`
in a finite-alphabet discrete Markov chain `X`, `I_{P,ℝ}(X_i; X_k) ≤ I_{P,ℝ}(X_i; X_j)`. -/
theorem IsDiscreteMarkovChain.toReal_mutualInfoRV_le_left
    (hMC : IsDiscreteMarkovChain X P) (hX : ∀ i, Measurable (X i))
    {i j k : Fin n} (hij : i ≤ j) (hjk : j ≤ k) :
    (mutualInfoRV (X i) (X k) P).toReal ≤ (mutualInfoRV (X i) (X j) P).toReal := by
  let _ := fun r ↦ Fintype.ofFinite (α r)
  linarith [hMC.toReal_mutualInfoRV_sub_eq_condMutualInfoRVReal hX hij hjk,
    condMutualInfoRVReal_nonneg (P := P) (hX i).aemeasurable (hX j).aemeasurable
      (hX k).aemeasurable]

/-- **Shannon Data Processing Inequality (pre-processing, real-valued)**: for `i ≤ j` and `j ≤ k`
in a finite-alphabet discrete Markov chain `X`, `I_{P,ℝ}(X_i; X_k) ≤ I_{P,ℝ}(X_j; X_k)`. -/
theorem IsDiscreteMarkovChain.toReal_mutualInfoRV_le_right
    (hMC : IsDiscreteMarkovChain X P) (hX : ∀ i, Measurable (X i))
    {i j k : Fin n} (hij : i ≤ j) (hjk : j ≤ k) :
    (mutualInfoRV (X i) (X k) P).toReal ≤ (mutualInfoRV (X j) (X k) P).toReal := by
  let _ := fun r ↦ Fintype.ofFinite (α r)
  linarith [hMC.toReal_mutualInfoRV_sub_right hX hij hjk,
    condMutualInfoRVReal_nonneg (P := P) (hX k).aemeasurable (hX j).aemeasurable
      (hX i).aemeasurable]

/-- **Four-step Shannon Data Processing Inequality (real-valued)**: for `i ≤ j`, `j ≤ k`, and
`k ≤ l` in a finite-alphabet discrete Markov chain `X`,
`I_{P,ℝ}(X_i; X_l) ≤ I_{P,ℝ}(X_j; X_k)`. -/
theorem IsDiscreteMarkovChain.toReal_mutualInfoRV_le_of_le
    (hMC : IsDiscreteMarkovChain X P) (hX : ∀ i, Measurable (X i))
    {i j k l : Fin n} (hij : i ≤ j) (hjk : j ≤ k) (hkl : k ≤ l) :
    (mutualInfoRV (X i) (X l) P).toReal ≤ (mutualInfoRV (X j) (X k) P).toReal :=
  (hMC.toReal_mutualInfoRV_le_left hX (hij.trans hjk) hkl).trans
    (hMC.toReal_mutualInfoRV_le_right hX hij hjk)

/-- **Shannon Data Processing Inequality (post-processing, `ℝ≥0∞`-valued)**: for `i ≤ j` and
`j ≤ k` in a finite-alphabet discrete Markov chain `X`, `I_P(X_i; X_k) ≤ I_P(X_i; X_j)`. -/
theorem IsDiscreteMarkovChain.mutualInfoRV_le_left
    (hMC : IsDiscreteMarkovChain X P) (hX : ∀ i, Measurable (X i))
    {i j k : Fin n} (hij : i ≤ j) (hjk : j ≤ k) :
    mutualInfoRV (X i) (X k) P ≤ mutualInfoRV (X i) (X j) P := by
  rw [← ENNReal.ofReal_toReal (mutualInfoRV_ne_top_of_fintype (X i) (X k) P),
    ← ENNReal.ofReal_toReal (mutualInfoRV_ne_top_of_fintype (X i) (X j) P)]
  exact ENNReal.ofReal_le_ofReal (hMC.toReal_mutualInfoRV_le_left hX hij hjk)

/-- **Shannon Data Processing Inequality (pre-processing, `ℝ≥0∞`-valued)**: for `i ≤ j` and
`j ≤ k` in a finite-alphabet discrete Markov chain `X`, `I_P(X_i; X_k) ≤ I_P(X_j; X_k)`. -/
theorem IsDiscreteMarkovChain.mutualInfoRV_le_right
    (hMC : IsDiscreteMarkovChain X P) (hX : ∀ i, Measurable (X i))
    {i j k : Fin n} (hij : i ≤ j) (hjk : j ≤ k) :
    mutualInfoRV (X i) (X k) P ≤ mutualInfoRV (X j) (X k) P := by
  rw [← ENNReal.ofReal_toReal (mutualInfoRV_ne_top_of_fintype (X i) (X k) P),
    ← ENNReal.ofReal_toReal (mutualInfoRV_ne_top_of_fintype (X j) (X k) P)]
  exact ENNReal.ofReal_le_ofReal (hMC.toReal_mutualInfoRV_le_right hX hij hjk)

/-- **Four-step Shannon Data Processing Inequality (`ℝ≥0∞`-valued)**: for `i ≤ j`, `j ≤ k`, and
`k ≤ l` in a finite-alphabet discrete Markov chain `X`, `I_P(X_i; X_l) ≤ I_P(X_j; X_k)`. -/
theorem IsDiscreteMarkovChain.mutualInfoRV_le_of_le
    (hMC : IsDiscreteMarkovChain X P) (hX : ∀ i, Measurable (X i))
    {i j k l : Fin n} (hij : i ≤ j) (hjk : j ≤ k) (hkl : k ≤ l) :
    mutualInfoRV (X i) (X l) P ≤ mutualInfoRV (X j) (X k) P :=
  (hMC.mutualInfoRV_le_left hX (hij.trans hjk) hkl).trans
    (hMC.mutualInfoRV_le_right hX hij hjk)

/-- **Sufficient-statistic characterization of equality in Data Processing**: for `i ≤ j` and
`j ≤ k` in a finite-alphabet discrete Markov chain `X`, `I_P(X_i; X_k) = I_P(X_i; X_j)` holds if
and only if `σ(X_i)` and `σ(X_j)` are conditionally independent given `σ(X_k)` under `P`. -/
theorem IsDiscreteMarkovChain.mutualInfoRV_eq_left_iff_subsigmaCondIndep
    (hMC : IsDiscreteMarkovChain X P) (hX : ∀ i, Measurable (X i))
    {i j k : Fin n} (hij : i ≤ j) (hjk : j ≤ k) :
    mutualInfoRV (X i) (X k) P = mutualInfoRV (X i) (X j) P ↔
      SubsigmaCondIndep (MeasurableSpace.comap (X k) inferInstance)
        (MeasurableSpace.comap (X i) inferInstance)
        (MeasurableSpace.comap (X j) inferInstance) P := by
  let _ := fun r ↦ Fintype.ofFinite (α r)
  rw [← ENNReal.toReal_eq_toReal_iff' (mutualInfoRV_ne_top_of_fintype (X i) (X k) P)
      (mutualInfoRV_ne_top_of_fintype (X i) (X j) P),
    hMC.toReal_mutualInfoRV_eq_left_iff hX hij hjk,
    subsigmaCondIndep_comap_iff_condMutualInfoRVReal_eq_zero (hX i) (hX j) (hX k)]

end MutualInfoDPI

/-! ### 4. Non-vacuity and sharpness witness for the Data Processing Inequality -/

section Witnesses

/-- Non-vacuity and sharpness witness on `Bool × Bool`: a concrete four-step discrete Markov chain
`X_0 → X_1 → X_2 → X_3` simultaneously exhibiting non-vanishing information
`0 < I_{P,ℝ}(X_0; X_2)`, strict data-processing loss `I_{P,ℝ}(X_0; X_2) < I_{P,ℝ}(X_0; X_1)`, and
exact preservation `I_{P,ℝ}(X_0; X_3) = I_{P,ℝ}(X_0; X_2)` under a bijective coordinate swap. -/
theorem exists_fin_four_bool_isDiscreteMarkovChain_strict_dpi :
    ∃ (P : Measure (Bool × Bool)) (X : Fin 4 → Bool × Bool → Bool × Bool),
      IsProbabilityMeasure P ∧ (∀ i, Measurable (X i)) ∧ IsDiscreteMarkovChain X P ∧
        0 < (mutualInfoRV (X 0) (X 2) P).toReal ∧
        (mutualInfoRV (X 0) (X 2) P).toReal < (mutualInfoRV (X 0) (X 1) P).toReal ∧
        (mutualInfoRV (X 0) (X 3) P).toReal = (mutualInfoRV (X 0) (X 2) P).toReal := by
  let μ : Measure Bool := (PMF.uniformFintype Bool).toMeasure
  let P : Measure (Bool × Bool) := μ.prod μ
  let X : Fin 4 → Bool × Bool → Bool × Bool :=
    ![id, Prod.swap, fun p ↦ (p.1, false), fun p ↦ (false, p.1)]
  have hX : ∀ i, Measurable (X i) := fun i ↦ by
    fin_cases i
    · exact measurable_id
    · exact measurable_swap
    · exact measurable_fst.prodMk measurable_const
    · exact measurable_const.prodMk measurable_fst
  let g : ∀ (k : ℕ), k + 1 < 4 → Bool × Bool → Bool × Bool
    | 0, _ => Prod.swap
    | 1, _ => fun q ↦ (q.2, false)
    | 2, _ => Prod.swap
    | _ + 3, hk => absurd hk (by omega)
  have hg : ∀ k hk, Measurable (g k hk) := fun k hk ↦ match k with
    | 0 => measurable_swap
    | 1 => measurable_snd.prodMk measurable_const
    | 2 => measurable_swap
    | _ + 3 => absurd hk (by omega)
  have hstep : ∀ (k : ℕ) (hk : k + 1 < 4) (ω : Bool × Bool),
      X ⟨k + 1, hk⟩ ω = g k hk (X ⟨k, Nat.lt_of_succ_lt hk⟩ ω) := fun k hk _ ↦ match k with
    | 0 => rfl
    | 1 => rfl
    | 2 => rfl
    | _ + 3 => absurd hk (by omega)
  have hMC : IsDiscreteMarkovChain X P := isDiscreteMarkovChain_of_comp hX g hg hstep
  have hHμ : shannonEntropyReal μ = Real.log 2 := by
    rw [shannonEntropyReal_toMeasure, (pmfShannonEntropyReal_eq_log_card_iff _).2 rfl]
    simp only [Fintype.card_bool, Nat.cast_ofNat]
  have hfst : shannonEntropyRVReal Prod.fst P = Real.log 2 := by
    rw [shannonEntropyRVReal_def, Measure.map_fst_prod, measure_univ, one_smul, hHμ]
  have hsnd : shannonEntropyRVReal Prod.snd P = Real.log 2 := by
    rw [shannonEntropyRVReal_def, Measure.map_snd_prod, measure_univ, one_smul, hHμ]
  have hI : ∀ k : Fin 4,
      (mutualInfoRV (X 0) (X k) P).toReal = shannonEntropyRVReal (X k) P := fun k ↦ by
    have hcomp : condEntropyRVReal (X k) (X 0) P = 0 :=
      condEntropyRVReal_comp_self (g := X k) (hX k) (hX 0).aemeasurable
    rw [mutualInfoRV_comm (hX 0).aemeasurable (hX k).aemeasurable,
      toReal_mutualInfoRV_eq_sub_condEntropyRVReal (hX k).aemeasurable (hX 0).aemeasurable,
      hcomp, sub_zero]
  have hI1 : (mutualInfoRV (X 0) (X 1) P).toReal = 2 * Real.log 2 := by
    rw [hI 1]
    have hind : (Prod.snd : Bool × Bool → Bool) ⟂ᵢ[P] Prod.fst :=
      (indepFun_prod (μ := μ) (ν := μ) measurable_id measurable_id).symm
    change shannonEntropyRVReal (fun ω : Bool × Bool ↦ (ω.2, ω.1)) P = _
    rw [(shannonEntropyRVReal_prod_eq_add_iff measurable_snd.aemeasurable
      measurable_fst.aemeasurable).mpr hind, hsnd, hfst, two_mul]
  have hI2 : (mutualInfoRV (X 0) (X 2) P).toReal = Real.log 2 := by
    rw [hI 2]; change shannonEntropyRVReal (fun ω : Bool × Bool ↦ (ω.1, false)) P = _
    rw [shannonEntropyRVReal_prod_eq_left measurable_fst.aemeasurable aemeasurable_const,
      condEntropyRVReal_const_left false measurable_fst.aemeasurable, hfst, add_zero]
  have hI3 : (mutualInfoRV (X 0) (X 3) P).toReal = Real.log 2 := by
    rw [hI 3]; change shannonEntropyRVReal (fun ω : Bool × Bool ↦ (false, ω.1)) P = _
    rw [shannonEntropyRVReal_prod_eq_right aemeasurable_const measurable_fst.aemeasurable,
      condEntropyRVReal_const_left false measurable_fst.aemeasurable, hfst, add_zero]
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  exact ⟨P, X, inferInstance, hX, hMC, by linarith, by linarith, by linarith⟩

end Witnesses

end InformationTheory

end
