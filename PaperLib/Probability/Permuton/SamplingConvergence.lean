module

public import PaperLib.Probability.Permuton.PatternDensity
public import Mathlib.Probability.Distributions.Binomial

import Mathlib.MeasureTheory.Measure.FiniteMeasurePi
import Mathlib.MeasureTheory.Measure.GiryMonad

/-!
# Sampling Convergence, Consistent Permutations, and Descent Concentration

This module builds on `PaperLib.Probability.Permuton.PatternDensity` to formalize consistent
permutation families and sampled descent concentration under standard Lean axioms:

1. **Consistent permutation sequences (`IsConsistentPermSeq`)**: uniform position deletion
   (`uniformDeleteKernel`), double-counting (`patternDensity_eq_avg_deletePos`), consistency of
   `sampledPermLaw`, invariance of expected finite pattern densities, and limit transfer.
2. **Sampled descent densities (`Permuton.descentDensity`), fourth-moment concentration, and
   parameter singularity**: continuity, `[0, 1]` bounds, binomial second/fourth central moment
   bounds, almost-sure convergence, and mutual singularity across distinct parameters.

## Main declarations

* `PatternPerm.patternDensity_eq_avg_deletePos`
* `ProbabilityTheory.Permuton.{isConsistentPermSeq_sampledPermLaw, descentDensity,
  ae_tendsto_descentDensity_of_fourth_moment_le, ae_tendsto_descentDensity_of_map_des_eq_binomial,
  mutuallySingular_of_ae_tendsto_descentDensity}`
* `ProbabilityTheory.{uniformDeleteKernel, IsConsistentPermSeq,
  integral_patternDensity_of_isConsistentPermSeq,
  integral_patternDensity_of_isConsistentPermSeq_of_tendsto_law,
  integral_patternDensity_of_isConsistentPermSeq_of_ae_tendsto, integral_sub_mul_sq_binomial,
  integral_sub_mul_pow_four_binomial_le}`

## References

* Valentin Féray, Kelvin Rivera-Lopez, *The permuton limit of random recursive separable
  permutations*, arXiv:2306.04278 (2023) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter Function MeasureTheory Set Topology
open scoped BoundedContinuousFunction ENNReal NNReal

namespace PatternPerm

private lemma card_embeddings_eq_card_filter_deletePos (π τ : PatternPerm) (hsz : 1 < τ.size)
    (j : Fin τ.size) :
    π.embeddingCount (τ.deletePos hsz j) = ((π.embeddings τ).filter fun f ↦ j ∉ f.img).card := by
  let S := Finset.univ.erase j; have hSne : S.Nonempty := Finset.card_pos.mp (by simp [S]; omega)
  rw [deletePos_eq_subperm τ hsz j hSne, embeddingCount_eq_card, ← Finset.card_univ]
  let embS := τ.subpermEmbedding S hSne
  refine Finset.card_bij (fun (g : PatternEmbedding π (τ.subperm S hSne)) _ ↦ g.trans embS)
    (fun g _ ↦ Finset.mem_filter.mpr ⟨mem_embeddings _, fun hj ↦
      (Finset.mem_erase.mp (τ.img_subpermEmbedding S hSne ▸ g.img_trans_subset embS hj)).1 rfl⟩)
    (fun _ _ _ _ htr ↦ PatternEmbedding.ext fun i ↦
      embS.injective (congrArg (fun f : PatternEmbedding π τ ↦ f i) htr)) fun f hf ↦ ?_
  let g : Fin π.size → Fin S.card := fun i ↦ (S.orderIsoOfFin rfl).symm
    ⟨f i, Finset.mem_erase.mpr ⟨fun hxj ↦ (Finset.mem_filter.mp hf).2 (hxj ▸
      PatternEmbedding.mem_img.mpr ⟨i, rfl⟩), Finset.mem_univ _⟩⟩
  have hge : ∀ i, enumFinset S (g i) = f i := fun i ↦ by
    rw [enumFinset_eq_orderEmbOfFin, ← Finset.coe_orderIsoOfFin_apply]; simp [g]
  exact ⟨⟨OrderEmbedding.ofStrictMono g (fun _ _ hi ↦ (S.orderIsoOfFin rfl).symm.strictMono
      (show (⟨f _, _⟩ : S) < ⟨f _, _⟩ from f.strictMono hi)), fun i₁ i₂ ↦
    (τ.isOrderIsomorphic_subperm S hSne (g i₁) (g i₂)).trans
      (by dsimp only; rw [hge i₁, hge i₂]; exact f.perm_apply_lt_iff i₁ i₂)⟩,
    Finset.mem_univ _, PatternEmbedding.ext hge⟩

/-- **Position-deletion double-counting identity**: for any `π τ : PatternPerm` with
`π.size < τ.size`, `π.patternDensity τ` equals the average of
`π.patternDensity (τ.deletePos hsz j)` over all `j : Fin τ.size`. -/
theorem patternDensity_eq_avg_deletePos (π τ : PatternPerm) (h : π.size < τ.size)
    (hsz : 1 < τ.size := by have := π.size_pos; omega) :
    π.patternDensity τ =
      (τ.size : ℝ)⁻¹ * ∑ j : Fin τ.size, π.patternDensity (τ.deletePos hsz j) := by
  have hkm : π.size ≤ τ.size - 1 := by omega
  have hsum : ∑ j : Fin τ.size, embeddingCount π (τ.deletePos hsz j) =
      (τ.size - π.size) * embeddingCount π τ := by
    simp_rw [card_embeddings_eq_card_filter_deletePos, Finset.card_filter]; rw [Finset.sum_comm]
    have hf : ∀ f : PatternEmbedding π τ,
        ∑ x : Fin τ.size, (if x ∉ f.img then 1 else 0) = τ.size - π.size := fun f ↦ by
      rw [← Finset.card_filter, show (Finset.univ.filter fun j : Fin τ.size ↦ j ∉ f.img) =
          Finset.univ \ f.img by ext; simp, Finset.card_sdiff_of_subset
        (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin, f.card_img]
    have hcard_eq : (π.embeddings τ).card = Fintype.card (PatternEmbedding π τ) := by
      rw [← Finset.card_univ]
      exact Finset.card_bij (fun g _ ↦ g) (fun g _ ↦ mem_embeddings g)
        (fun _ _ _ _ h ↦ h) (fun g _ ↦ ⟨g, Finset.mem_univ g, rfl⟩)
    simp_rw [hf, Finset.sum_const, smul_eq_mul, mul_comm, embeddingCount_eq_card, hcard_eq]
  have hcr : (τ.size : ℝ) * ((τ.size - 1).choose π.size : ℝ) =
      (τ.size.choose π.size : ℝ) * ((τ.size - π.size : ℕ) : ℝ) := by
    exact_mod_cast (by
      have h1 := Nat.add_one_mul_choose_eq (τ.size - 1) (τ.size - 1 - π.size)
      rwa [show τ.size - 1 + 1 = τ.size by omega, Nat.choose_symm hkm,
        show τ.size - 1 - π.size + 1 = τ.size - π.size by omega, Nat.choose_symm h.le] at h1)
  have hdp : (0 : ℝ) < ((τ.size - π.size : ℕ) : ℝ) := by exact_mod_cast Nat.sub_pos_of_lt h
  simp_rw [fun j : Fin τ.size ↦ show π.patternDensity (τ.deletePos hsz j) =
      (embeddingCount π (τ.deletePos hsz j) : ℝ) / ((τ.size - 1).choose π.size : ℝ) from by
        rw [patternDensity_def, size_deletePos, ite_eq_left_iff.mpr fun hn ↦ absurd hkm hn],
    ← Finset.sum_div, ← Nat.cast_sum, hsum, patternDensity_def,
    ite_eq_left_iff.mpr fun hn ↦ absurd h.le hn, Nat.cast_mul, inv_mul_eq_div, div_div,
    mul_comm ((τ.size - 1).choose π.size : ℝ), hcr, mul_comm ((τ.size - π.size : ℕ) : ℝ),
    mul_div_mul_right _ _ hdp.ne']

end PatternPerm

namespace ProbabilityTheory

private lemma integrable_of_mem_Icc {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {f : Ω → ℝ} (hf : Measurable f)
    (hbdd : ∀ ω, 0 ≤ f ω ∧ f ω ≤ 1) : Integrable f P :=
  Integrable.of_bound hf.aestronglyMeasurable 1 <| .of_forall fun ω ↦ by
    rw [Real.norm_eq_abs, abs_of_nonneg (hbdd ω).1]; exact (hbdd ω).2

private lemma measure_ext_of_permsOfSize {k : ℕ} {μ ν : Measure PatternPerm}
    (hμ : μ (PatternPerm.permsOfSize k : Set PatternPerm)ᶜ = 0)
    (hν : ν (PatternPerm.permsOfSize k : Set PatternPerm)ᶜ = 0)
    (heq : ∀ π ∈ PatternPerm.permsOfSize k, μ {π} = ν {π}) : μ = ν := by
  refine Measure.ext_of_singleton fun π ↦ ?_
  by_cases h : π.size = k
  · exact heq π (PatternPerm.mem_permsOfSize.mpr h)
  · have hm : ({π} : Set PatternPerm) ⊆ (PatternPerm.permsOfSize k : Set PatternPerm)ᶜ := by
      simpa using h
    rw [measure_mono_null hm hμ, measure_mono_null hm hν]

private lemma measure_eq_sum_dirac_of_permsOfSize {k : ℕ} (ν : Measure PatternPerm)
    [IsProbabilityMeasure ν] (hsupp : ν (PatternPerm.permsOfSize k : Set PatternPerm)ᶜ = 0) :
    ν = ∑ σ ∈ PatternPerm.permsOfSize k, ENNReal.ofReal (ν.real {σ}) • Measure.dirac σ := by
  refine measure_ext_of_permsOfSize hsupp ?_ fun σ hσ ↦ ?_
  · rw [sum_apply]; exact Finset.sum_eq_zero fun ρ hρ ↦ by
      rw [smul_apply, smul_eq_mul, Measure.dirac_apply' _ .of_discrete,
        Set.indicator_of_notMem (by simp [hρ]), mul_zero]
  · rw [sum_apply, Finset.sum_eq_single σ (fun ρ _ hρσ ↦ by
        rw [smul_apply, smul_eq_mul, Measure.dirac_apply' _ .of_discrete,
          Set.indicator_of_notMem (by simpa using hρσ), mul_zero])
      (fun hnot ↦ absurd hσ hnot)]; simp [ofReal_measureReal]

private lemma integral_finsetSum_ofReal_dirac {ι E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] (s : Finset ι) (w : ι → ℝ) (g : ι → PatternPerm)
    (f : PatternPerm → E) (hw : ∀ i ∈ s, 0 ≤ w i) :
    ∫ x, f x ∂(∑ i ∈ s, ENNReal.ofReal (w i) • Measure.dirac (g i)) =
      ∑ i ∈ s, w i • f (g i) := by
  rw [integral_finsetSum_measure fun _ _ ↦
      (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top]
  exact Finset.sum_congr rfl fun i hi ↦ by
    rw [integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal (hw i hi)]

private lemma bind_finsetSum_ofReal_dirac {ι : Type*} (s : Finset ι) (w : ι → ℝ)
    (g : ι → PatternPerm) {κ : PatternPerm → Measure PatternPerm} (hκ : Measurable κ) :
    (∑ i ∈ s, ENNReal.ofReal (w i) • Measure.dirac (g i)).bind κ =
      ∑ i ∈ s, ENNReal.ofReal (w i) • κ (g i) := by
  ext A -; rw [Measure.bind_apply .of_discrete hκ.aemeasurable, lintegral_finsetSum_measure,
    sum_apply]
  exact Finset.sum_congr rfl fun _ _ ↦ by
    rw [lintegral_smul_measure, lintegral_dirac, smul_apply, smul_eq_mul]

/-! ### 1. Consistent Permutation Sequences and Expected Pattern Densities -/

/-- The one-step uniform position-deletion Markov kernel on `PatternPerm`: for `1 < τ.size`,
deletes a uniformly random position in `Fin τ.size` via `PatternPerm.deletePos` (and fixes
size-`1` permutations). -/
def uniformDeleteKernel (τ : PatternPerm) : Measure PatternPerm :=
  if h : 1 < τ.size then
    ∑ j : Fin τ.size, ENNReal.ofReal (τ.size : ℝ)⁻¹ • Measure.dirac (τ.deletePos h j)
  else Measure.dirac τ

/-- Definitional unfolding of `uniformDeleteKernel`. -/
theorem uniformDeleteKernel_def (τ : PatternPerm) :
    uniformDeleteKernel τ =
      if h : 1 < τ.size then
        ∑ j : Fin τ.size, ENNReal.ofReal (τ.size : ℝ)⁻¹ • Measure.dirac (τ.deletePos h j)
      else Measure.dirac τ := by rfl

/-- `uniformDeleteKernel` is measurable on `PatternPerm`. -/
theorem measurable_uniformDeleteKernel : Measurable uniformDeleteKernel := .of_discrete

/-- For every `τ : PatternPerm`, `uniformDeleteKernel τ` is a probability measure. -/
instance instIsProbabilityMeasureUniformDeleteKernel (τ : PatternPerm) :
    IsProbabilityMeasure (uniformDeleteKernel τ) where
  measure_univ := by
    rw [uniformDeleteKernel_def]; split_ifs
    · have hpos : (0 : ℝ) < τ.size := Nat.cast_pos.mpr τ.size_pos; rw [sum_apply]
      simp only [smul_apply, smul_eq_mul, Measure.dirac_apply' _ .of_discrete, Set.indicator_univ,
        Pi.one_apply, mul_one, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
        mul_inv_cancel₀ hpos.ne', ENNReal.ofReal_one]
    · simp

/-- Integral against `uniformDeleteKernel τ` when `1 < τ.size`. -/
theorem integral_uniformDeleteKernel {τ : PatternPerm} (hsz : 1 < τ.size) (f : PatternPerm → ℝ) :
    ∫ σ, f σ ∂(uniformDeleteKernel τ) =
      (τ.size : ℝ)⁻¹ * ∑ j : Fin τ.size, f (τ.deletePos hsz j) := by
  have hpos : (0 : ℝ) < τ.size := Nat.cast_pos.mpr τ.size_pos
  rw [uniformDeleteKernel_def, dite_eq_left hsz,
    integral_finsetSum_ofReal_dirac _ _ _ _ fun _ _ ↦ inv_nonneg.mpr hpos.le]
  simp only [smul_eq_mul]; rw [← Finset.mul_sum]

/-- A sequence of permutation laws `ν : ℕ → Measure PatternPerm` (indexed so `ν n` is supported on
size `n + 1`) is **consistent** if each `ν n` is a probability measure supported on
`PatternPerm.permsOfSize (n + 1)` and uniform position deletion from `ν (n + 1)` yields `ν n`. -/
def IsConsistentPermSeq (ν : ℕ → Measure PatternPerm) : Prop :=
  (∀ n, IsProbabilityMeasure (ν n)) ∧
    (∀ n, ν n (PatternPerm.permsOfSize (n + 1) : Set PatternPerm)ᶜ = 0) ∧
    (∀ n, (ν (n + 1)).bind uniformDeleteKernel = ν n)

/-- Unfolding characterization of `IsConsistentPermSeq`. -/
@[simp, grind =]
theorem isConsistentPermSeq_iff {ν : ℕ → Measure PatternPerm} :
    IsConsistentPermSeq ν ↔
      (∀ n, IsProbabilityMeasure (ν n)) ∧
        (∀ n, ν n (PatternPerm.permsOfSize (n + 1) : Set PatternPerm)ᶜ = 0) ∧
        (∀ n, (ν (n + 1)).bind uniformDeleteKernel = ν n) := Iff.rfl

private lemma pi_map_succAbove (μ : Measure (ℝ × ℝ)) [IsProbabilityMeasure μ] {n : ℕ}
    (r : Fin (n + 1)) :
    (Measure.pi (fun _ : Fin (n + 1) ↦ μ)).map (fun x (i : Fin n) ↦ x (r.succAbove i)) =
      Measure.pi (fun _ : Fin n ↦ μ) := by
  have hm : Measurable (fun (x : Fin (n + 1) → ℝ × ℝ) (i : Fin n) ↦ x (r.succAbove i)) :=
    Measurable.of_eval fun i ↦ measurable_pi_apply (r.succAbove i)
  refine (Measure.pi_eq (μ := fun _ : Fin n ↦ μ) fun s hs ↦ ?_).symm
  rw [Measure.map_apply hm (MeasurableSet.univ_pi hs)]
  have hpre : (fun (x : Fin (n + 1) → ℝ × ℝ) (i : Fin n) ↦ x (r.succAbove i)) ⁻¹'
      Set.pi Set.univ s = Set.pi Set.univ (r.insertNth Set.univ s) := by
    ext x; simp only [Set.mem_preimage, Set.mem_univ_pi]
    refine ⟨fun h j ↦ ?_, fun h i ↦ by simpa using h (r.succAbove i)⟩
    by_cases hj : j = r
    · subst hj; rw [Fin.insertNth_apply_same]; exact Set.mem_univ _
    · obtain ⟨i, rfl⟩ := Fin.exists_succAbove_eq hj; simpa using h i
  rw [hpre, Measure.pi_pi, Fin.prod_univ_succAbove _ r]; simp

private lemma inducedPatternPerm_succAbove_eq_deletePos {n : ℕ} (hn : 0 < n)
    {x : Fin (n + 1) → ℝ × ℝ} (hx : IsDistinctCoords x) :
    ∃ τ : Equiv.Perm (Fin (n + 1)), ∀ j : Fin (n + 1),
      inducedPatternPerm hn (fun i : Fin n ↦ x ((τ j).succAbove i)) =
        (inducedPatternPerm (Nat.succ_pos n) x).deletePos
          (by rw [size_inducedPatternPerm]; omega)
          (j.cast (size_inducedPatternPerm (Nat.succ_pos n) x).symm) := by
  let σ := inducedPatternPerm (Nat.succ_pos n) x
  have hsz : σ.size = n + 1 := size_inducedPatternPerm (Nat.succ_pos n) x
  have hgt : 1 < σ.size := by rw [hsz]; omega
  obtain ⟨τ, hτ_mono, hiso⟩ :=
    (inducedPatternPerm_eq_iff_of_isDistinctCoords (Nat.succ_pos n) hx hsz).mp rfl
  refine ⟨τ, fun j ↦ ?_⟩
  let r := τ j; let y : Fin n → ℝ × ℝ := fun i ↦ x (r.succAbove i)
  have hy : IsDistinctCoords y := (isDistinctCoords_def y).mpr
    ⟨hx.fst.comp Fin.succAbove_right_injective, hx.snd.comp Fin.succAbove_right_injective⟩
  have hex : ∀ i : Fin n, ∃ u : Fin n, r.succAbove u = τ (j.succAbove i) := fun i ↦
    Fin.exists_succAbove_eq fun h ↦ Fin.succAbove_ne j i (τ.injective h)
  let α := Equiv.ofBijective (fun i ↦ Classical.choose (hex i))
    (Finite.injective_iff_bijective.mp fun _ _ h ↦ Fin.succAbove_right_injective <|
      τ.injective <| (Classical.choose_spec (hex _)).symm.trans <|
        (congrArg r.succAbove h).trans (Classical.choose_spec (hex _)))
  have hm_y : StrictMono (fun i : Fin n ↦ (y (α i)).1) := fun _ _ hi ↦ by
    change (x (r.succAbove (Classical.choose (hex _)))).1 <
      (x (r.succAbove (Classical.choose (hex _)))).1
    rw [Classical.choose_spec (hex _), Classical.choose_spec (hex _)]
    exact hτ_mono (Fin.strictMono_succAbove j hi)
  let τdel := σ.deletePos hgt (j.cast hsz.symm)
  have hsz_del : τdel.size = n :=
    (PatternPerm.size_deletePos σ hgt (j.cast hsz.symm)).trans (by rw [hsz]; simp)
  refine (inducedPatternPerm_eq_iff_of_isDistinctCoords hn hy hsz_del).mpr
    ⟨α, hm_y, fun i₁ i₂ ↦ ?_⟩
  change τdel.perm (i₁.cast hsz_del.symm) < τdel.perm (i₂.cast hsz_del.symm) ↔
    (x (r.succAbove (Classical.choose (hex i₁)))).2 <
      (x (r.succAbove (Classical.choose (hex i₂)))).2
  rw [Classical.choose_spec (hex i₁), Classical.choose_spec (hex i₂)]
  dsimp only [τdel]; rw [PatternPerm.perm_deletePos_lt_iff σ hgt (j.cast hsz.symm)]
  have hpos_eq : ∀ u : Fin n,
      (⟨if (u.cast hsz_del.symm : Fin τdel.size).val < (j.cast hsz.symm : Fin σ.size).val
        then (u.cast hsz_del.symm : Fin τdel.size).val
        else (u.cast hsz_del.symm : Fin τdel.size).val + 1,
        by have h1 := Nat.lt_of_lt_of_eq (u.cast hsz_del.symm : Fin τdel.size).isLt hsz_del
           have h2 := (j.cast hsz.symm : Fin σ.size).isLt; split_ifs <;> omega⟩ : Fin σ.size) =
      (j.succAbove u).cast hsz.symm := fun u ↦ by
    ext; by_cases hlt : (u : ℕ) < (j : ℕ)
    · have h1 : u.castSucc < j := Fin.lt_def.mpr hlt
      simp only [Fin.val_cast, hlt, ↓reduceIte, Fin.succAbove_of_castSucc_lt j u h1,
        Fin.val_castSucc]
    · have h1 : j ≤ u.castSucc := Fin.le_def.mpr (by simpa using hlt)
      simp only [Fin.val_cast, hlt, ↓reduceIte, Fin.succAbove_of_le_castSucc j u h1, Fin.val_succ]
  rw [hpos_eq i₁, hpos_eq i₂]; exact hiso (j.succAbove i₁) (j.succAbove i₂)

/-- **Exchangeable sampling consistency**: for every permuton `μ : Permuton`, its sequence of
sampled permutation laws `n ↦ μ.sampledPermLaw (n + 1) (Nat.succ_pos n)` satisfies
`IsConsistentPermSeq`. -/
theorem Permuton.isConsistentPermSeq_sampledPermLaw (μ : Permuton) :
    IsConsistentPermSeq (fun n ↦ μ.sampledPermLaw (n + 1) (Nat.succ_pos n)) := by
  refine ⟨fun _ ↦ inferInstance,
    fun n ↦ μ.sampledPermLaw_mem_permsOfSize (n + 1) (Nat.succ_pos n), fun n ↦ ?_⟩
  let N := n + 2
  have hbind_supp : ((μ.sampledPermLaw N (by omega)).bind uniformDeleteKernel)
      (PatternPerm.permsOfSize (n + 1) : Set PatternPerm)ᶜ = 0 := by
    rw [μ.sampledPermLaw_eq_sum_dirac N (by omega),
      bind_finsetSum_ofReal_dirac _ _ _ measurable_uniformDeleteKernel, sum_apply]
    refine Finset.sum_eq_zero fun τ hτ ↦ ?_
    have hτ_sz : τ.size = N := PatternPerm.mem_permsOfSize.mp hτ
    rw [smul_apply, smul_eq_mul, uniformDeleteKernel_def]
    split_ifs with hτ_gt
    · rw [sum_apply, Finset.sum_eq_zero fun j _ ↦ by
          rw [smul_apply, smul_eq_mul, Measure.dirac_apply' _ .of_discrete]
          have hmem : τ.deletePos hτ_gt j ∈ PatternPerm.permsOfSize (n + 1) := by
            rw [PatternPerm.mem_permsOfSize, PatternPerm.size_deletePos, hτ_sz]; rfl
          rw [Set.indicator_of_notMem (by simp [hmem]), mul_zero], mul_zero]
    · omega
  refine measure_ext_of_permsOfSize hbind_supp
    (μ.sampledPermLaw_mem_permsOfSize (n + 1) (Nat.succ_pos n)) fun π _ ↦ ?_
  have := isProbabilityMeasure_bind (m := μ.sampledPermLaw N (by omega))
    measurable_uniformDeleteKernel.aemeasurable (.of_forall fun _ ↦ inferInstance)
  change ((μ.sampledPermLaw N (by omega)).bind uniformDeleteKernel) {π} =
    (μ.sampledPermLaw (n + 1) (Nat.succ_pos n)) {π}
  rw [← ofReal_measureReal, ← ofReal_measureReal]; congr 1
  let indπ : PatternPerm → ℝ := Set.indicator {π} 1
  let gDel : PatternPerm → ℝ := fun τ ↦
    if h : 1 < τ.size then (τ.size : ℝ)⁻¹ * ∑ j : Fin τ.size, indπ (τ.deletePos h j) else 0
  let μpi := Measure.pi (fun _ : Fin N ↦ μ.toMeasure)
  have hlhs : ((μ.sampledPermLaw N (by omega)).bind uniformDeleteKernel).real {π} =
      ∫ x, gDel (inducedPatternPerm (by omega : 0 < N) x) ∂μpi := by
    rw [measureReal_def, μ.sampledPermLaw_eq_sum_dirac N (by omega),
      bind_finsetSum_ofReal_dirac _ _ _ measurable_uniformDeleteKernel, sum_apply,
      ENNReal.toReal_sum fun _ _ ↦ by
        rw [smul_apply, smul_eq_mul]
        exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)]
    have hterm : ∀ τ ∈ PatternPerm.permsOfSize N,
        ((ENNReal.ofReal (μ.patternDensity τ) • uniformDeleteKernel τ) {π}).toReal =
          μ.patternDensity τ * gDel τ := fun τ hτ ↦ by
      have hτ_gt : 1 < τ.size := by rw [PatternPerm.mem_permsOfSize.mp hτ]; omega
      rw [smul_apply, smul_eq_mul, ENNReal.toReal_mul,
        ENNReal.toReal_ofReal (μ.patternDensity_nonneg τ), ← measureReal_def,
        ← integral_indicator_one .of_discrete, integral_uniformDeleteKernel hτ_gt]
      change μ.patternDensity τ * ((τ.size : ℝ)⁻¹ * ∑ j : Fin τ.size, indπ _) =
        μ.patternDensity τ * if h : 1 < τ.size then _ else 0
      rw [dite_eq_left hτ_gt]
    rw [Finset.sum_congr rfl hterm, ← show ∫ τ, gDel τ ∂(μ.sampledPermLaw N (by omega)) =
        ∑ τ ∈ PatternPerm.permsOfSize N, μ.patternDensity τ * gDel τ from by
          simpa [smul_eq_mul] using μ.integral_sampledPermLaw (k := N) (by omega) gDel,
      Permuton.sampledPermLaw_def,
      integral_map (measurable_inducedPatternPerm (by omega)).aemeasurable
        (Measurable.of_discrete (f := gDel)).aestronglyMeasurable]
  have hae_avg : (fun x ↦ gDel (inducedPatternPerm (by omega : 0 < N) x)) =ᵐ[μpi] fun x ↦
      (N : ℝ)⁻¹ * ∑ r : Fin N,
        indπ (inducedPatternPerm (Nat.succ_pos n) (fun i ↦ x (r.succAbove i))) := by
    filter_upwards [ae_isDistinctCoords μ N] with x hx
    obtain ⟨τ, hτ⟩ := inducedPatternPerm_succAbove_eq_deletePos (Nat.succ_pos n) hx
    let σx := inducedPatternPerm (Nat.succ_pos (n + 1)) x
    have hsz_x : σx.size = N := size_inducedPatternPerm (Nat.succ_pos (n + 1)) x
    have hgt_x : 1 < σx.size := by rw [hsz_x]; omega
    change (if h : 1 < σx.size then
        (σx.size : ℝ)⁻¹ * ∑ j : Fin σx.size, indπ (σx.deletePos h j) else 0) = _
    rw [dite_eq_left hgt_x]
    have hc : ∀ (m₁ m₂ : ℕ) (hm : m₁ = m₂) (f : Fin m₁ → ℝ),
        (m₁ : ℝ)⁻¹ * ∑ j : Fin m₁, f j = (m₂ : ℝ)⁻¹ * ∑ j : Fin m₂, f (j.cast hm.symm) := by
      rintro m _ rfl f; rfl
    rw [hc σx.size N hsz_x fun j ↦ indπ (σx.deletePos hgt_x j),
      ← Equiv.sum_comp τ.symm fun j : Fin N ↦ indπ (σx.deletePos hgt_x (j.cast hsz_x.symm))]
    exact congrArg ((N : ℝ)⁻¹ * ·) (Finset.sum_congr rfl fun r _ ↦ by
      have h1 := hτ (τ.symm r); simp only [Equiv.apply_symm_apply] at h1
      exact congrArg indπ h1.symm)
  have hm_drop : ∀ r : Fin N,
      Measurable (fun (x : Fin N → ℝ × ℝ) (i : Fin (n + 1)) ↦ x (r.succAbove i)) := fun r ↦
    Measurable.of_eval fun i ↦ measurable_pi_apply (r.succAbove i)
  have hind_r : ∀ r : Fin N, Integrable (fun x : Fin N → ℝ × ℝ ↦
      indπ (inducedPatternPerm (Nat.succ_pos n) (fun i ↦ x (r.succAbove i)))) μpi := fun r ↦
    integrable_of_mem_Icc ((Measurable.of_discrete (f := indπ)).comp
      ((measurable_inducedPatternPerm (Nat.succ_pos n)).comp (hm_drop r)))
      fun _ ↦ ⟨Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _,
        Set.indicator_le_self' (fun _ _ ↦ zero_le_one) _⟩
  rw [hlhs, integral_congr_ae hae_avg, integral_const_mul,
    integral_finsetSum _ fun r _ ↦ hind_r r]
  have heval_r : ∀ r : Fin N,
      ∫ x, indπ (inducedPatternPerm (Nat.succ_pos n) (fun i ↦ x (r.succAbove i))) ∂μpi =
        (μ.sampledPermLaw (n + 1) (Nat.succ_pos n)).real {π} := fun r ↦ by
    have hm1 : Measurable (fun x : Fin (n + 1) → ℝ × ℝ ↦
        indπ (inducedPatternPerm (Nat.succ_pos n) x)) :=
      (Measurable.of_discrete (f := indπ)).comp (measurable_inducedPatternPerm (Nat.succ_pos n))
    rw [← integral_map (hm_drop r).aemeasurable hm1.aestronglyMeasurable
        (f := fun x ↦ indπ (inducedPatternPerm (Nat.succ_pos n) x)),
      pi_map_succAbove μ.toMeasure r,
      ← integral_map (measurable_inducedPatternPerm (Nat.succ_pos n)).aemeasurable
        (Measurable.of_discrete (f := indπ)).aestronglyMeasurable,
      ← Permuton.sampledPermLaw_def, integral_indicator_one .of_discrete]
  simp_rw [heval_r, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [← mul_assoc, inv_mul_cancel₀ (by positivity : (N : ℝ) ≠ 0), one_mul]

/-- **Expected finite pattern density of a consistent permutation sequence**: for any consistent
`ν : ℕ → Measure PatternPerm`, `k ≤ m`, and `π ∈ PatternPerm.permsOfSize (k + 1)`,
`∫ σ, π.patternDensity σ ∂(ν m) = (ν k).real {π}`. -/
theorem integral_patternDensity_of_isConsistentPermSeq {ν : ℕ → Measure PatternPerm}
    (hν : IsConsistentPermSeq ν) {k m : ℕ} (hkm : k ≤ m) {π : PatternPerm}
    (hπ : π ∈ PatternPerm.permsOfSize (k + 1)) :
    ∫ σ, π.patternDensity σ ∂(ν m) = (ν k).real {π} := by
  obtain ⟨hprob, hsupp, hcons⟩ := hν
  have hπ_sz : π.size = k + 1 := PatternPerm.mem_permsOfSize.mp hπ
  induction m, hkm using Nat.le_induction with
  | base =>
    have := hprob k; conv_lhs => rw [measure_eq_sum_dirac_of_permsOfSize (ν k) (hsupp k)]
    rw [integral_finsetSum_ofReal_dirac _ _ _ _ fun _ _ ↦ measureReal_nonneg]
    simp only [smul_eq_mul]
    rw [Finset.sum_eq_single π (fun σ hσ hσπ ↦ by
        have hσ_sz : σ.size = π.size := (PatternPerm.mem_permsOfSize.mp hσ).trans hπ_sz.symm
        rw [PatternPerm.patternDensity_eq_zero_of_not_le
          (fun hle ↦ hσπ (PatternPerm.eq_of_le_of_size_le hle hσ_sz.le).symm), mul_zero])
      fun hnot ↦ absurd hπ hnot, PatternPerm.patternDensity_self, mul_one]
  | succ m _ ih =>
    rw [← ih, ← hcons m]; have := hprob (m + 1)
    conv_rhs =>
      rw [measure_eq_sum_dirac_of_permsOfSize (ν (m + 1)) (hsupp _),
        bind_finsetSum_ofReal_dirac _ _ _ measurable_uniformDeleteKernel,
        integral_finsetSum_measure fun _ _ ↦ (integrable_of_mem_Icc .of_discrete
          fun σ ↦ π.patternDensity_mem_Icc σ).smul_measure ENNReal.ofReal_ne_top]
    conv_lhs =>
      rw [measure_eq_sum_dirac_of_permsOfSize (ν (m + 1)) (hsupp _),
        integral_finsetSum_ofReal_dirac _ _ _ _ fun _ _ ↦ measureReal_nonneg]
    refine Finset.sum_congr rfl fun τ hτ ↦ ?_
    have hτ_sz : τ.size = m + 2 := PatternPerm.mem_permsOfSize.mp hτ
    rw [integral_smul_measure, smul_eq_mul, smul_eq_mul, ENNReal.toReal_ofReal measureReal_nonneg,
      integral_uniformDeleteKernel (by omega),
      ← PatternPerm.patternDensity_eq_avg_deletePos π τ (by omega) (by omega)]

/-- **Limiting expected pattern density under distributional empirical convergence**: if
`σ : ℕ → Ω → PatternPerm` is measurable on `(Ω, P)` with `IsConsistentPermSeq (P.map ∘ σ)`
and the laws `ν n` of `empiricalPermuton (σ n ω).perm` converge weakly to the law `ν_lim` of a
measurable `μ : Ω → Permuton`, then
`∫ ω, (μ ω).patternDensity π ∂P = (P.map (σ (π.size - 1))).real {π}`. -/
theorem integral_patternDensity_of_isConsistentPermSeq_of_tendsto_law
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {σ : ℕ → Ω → PatternPerm} (hσ_meas : ∀ n, Measurable (σ n))
    (hcons : IsConsistentPermSeq (fun n ↦ P.map (σ n)))
    {μ : Ω → Permuton} (hμ : Measurable μ)
    {ν : ℕ → ProbabilityMeasure Permuton} {ν_lim : ProbabilityMeasure Permuton}
    (hν : ∀ n, (ν n : Measure Permuton) = P.map (fun ω ↦ empiricalPermuton (σ n ω).perm))
    (hν_lim : (ν_lim : Measure Permuton) = P.map μ)
    (hlaw : Tendsto ν atTop (𝓝 ν_lim)) (π : PatternPerm) :
    ∫ ω, (μ ω).patternDensity π ∂P = (P.map (σ (π.size - 1))).real {π} := by
  let fπ : Permuton →ᵇ ℝ := BoundedContinuousFunction.mkOfCompact
    ⟨fun ρ ↦ ρ.patternDensity π, Permuton.continuous_patternDensity π⟩
  have hweak := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hlaw) fπ
  have hwn (n : ℕ) : ∫ ρ, fπ ρ ∂(ν n : Measure Permuton) =
      ∫ ω, (empiricalPermuton (σ n ω).perm).patternDensity π ∂P := by
    rw [hν n]; exact integral_map (PatternPerm.measurable_empiricalPermuton.comp
      (hσ_meas n)).aemeasurable fπ.continuous.aestronglyMeasurable
  have hwlim : ∫ ρ, fπ ρ ∂(ν_lim : Measure Permuton) = ∫ ω, (μ ω).patternDensity π ∂P := by
    rw [hν_lim]; exact integral_map hμ.aemeasurable fπ.continuous.aestronglyMeasurable
  simp_rw [hwn, hwlim] at hweak
  have hae_sz : ∀ n, ∀ᵐ ω ∂P, (σ n ω).size = n + 1 := fun n ↦ by
    have hnull := hcons.2.1 n; rw [Measure.map_apply (hσ_meas n) .of_discrete] at hnull
    filter_upwards [ae_iff.mpr hnull] with ω hω; exact PatternPerm.mem_permsOfSize.mp hω
  have hπ_mem : π ∈ PatternPerm.permsOfSize (π.size - 1 + 1) := by
    rw [PatternPerm.mem_permsOfSize]; have := π.size_pos; omega
  have htend_rhs : Tendsto (fun n ↦ ∫ ω, (empiricalPermuton (σ n ω).perm).patternDensity π ∂P)
      atTop (𝓝 ((P.map (σ (π.size - 1))).real {π})) := by
    rw [Metric.tendsto_atTop]; intro ε hε
    obtain ⟨M, hM⟩ := exists_nat_gt ((π.size.choose 2 : ℝ) / ε)
    refine ⟨max (π.size - 1) M, fun n hn ↦ ?_⟩
    have hexp : ∫ ω, π.patternDensity (σ n ω) ∂P = (P.map (σ (π.size - 1))).real {π} := by
      rw [← integral_patternDensity_of_isConsistentPermSeq hcons ((le_max_left _ _).trans hn)
          hπ_mem, integral_map (hσ_meas n).aemeasurable
          (Measurable.of_discrete (f := PatternPerm.patternDensity π)).aestronglyMeasurable]
    have hint1 : Integrable (fun ω ↦ (empiricalPermuton (σ n ω).perm).patternDensity π) P :=
      integrable_of_mem_Icc ((Permuton.measurable_patternDensity π).comp
        (PatternPerm.measurable_empiricalPermuton.comp (hσ_meas n)))
        fun ω ↦ (empiricalPermuton (σ n ω).perm).patternDensity_mem_Icc π
    have hint2 : Integrable (fun ω ↦ π.patternDensity (σ n ω)) P := integrable_of_mem_Icc
      ((Measurable.of_discrete (f := PatternPerm.patternDensity π)).comp (hσ_meas n))
      fun ω ↦ π.patternDensity_mem_Icc (σ n ω)
    rw [Real.dist_eq, ← hexp, ← integral_sub hint1 hint2]
    have hle_err : |∫ ω, ((empiricalPermuton (σ n ω).perm).patternDensity π -
        π.patternDensity (σ n ω)) ∂P| ≤ (π.size.choose 2 : ℝ) / ((n : ℝ) + 1) :=
      abs_integral_le_integral_abs.trans <| by
        simpa using integral_mono_ae (hint1.sub hint2).abs
          (integrable_const ((π.size.choose 2 : ℝ) / ((n : ℝ) + 1))) <| (hae_sz n).mono
            fun ω hω ↦ by simpa [hω] using abs_patternDensity_empiricalPermuton_sub_le π (σ n ω)
    refine hle_err.trans_lt ?_; have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    rw [div_lt_iff₀ hn1_pos]
    have hlt1 : (π.size.choose 2 : ℝ) < (M : ℝ) * ε := (div_lt_iff₀ hε).mp hM
    have hleM : (M : ℝ) < (n : ℝ) + 1 := by
      exact_mod_cast Nat.lt_succ_of_le ((le_max_right _ _).trans hn)
    nlinarith
  exact tendsto_nhds_unique hweak htend_rhs

/-- **Limiting expected pattern density under almost-sure empirical convergence**: if
`σ : ℕ → Ω → PatternPerm` is measurable on `(Ω, P)` with `IsConsistentPermSeq (P.map ∘ σ)`
and `empiricalPermuton (σ n ω).perm → μ ω` almost surely for a measurable `μ : Ω → Permuton`, then
`∫ ω, (μ ω).patternDensity π ∂P = (P.map (σ (π.size - 1))).real {π}`. -/
theorem integral_patternDensity_of_isConsistentPermSeq_of_ae_tendsto
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {σ : ℕ → Ω → PatternPerm} (hσ_meas : ∀ n, Measurable (σ n))
    (hcons : IsConsistentPermSeq (fun n ↦ P.map (σ n)))
    {μ : Ω → Permuton} (hμ : Measurable μ)
    (hconv : ∀ᵐ ω ∂P, Tendsto (fun n ↦ empiricalPermuton (σ n ω).perm) atTop (𝓝 (μ ω)))
    (π : PatternPerm) :
    ∫ ω, (μ ω).patternDensity π ∂P = (P.map (σ (π.size - 1))).real {π} := by
  let ν : ℕ → ProbabilityMeasure Permuton := fun n ↦
    ⟨P.map (fun ω ↦ empiricalPermuton (σ n ω).perm), (Measure.isProbabilityMeasure_map_iff
      (PatternPerm.measurable_empiricalPermuton.comp (hσ_meas n)).aemeasurable).mpr inferInstance⟩
  let ν_lim : ProbabilityMeasure Permuton :=
    ⟨P.map μ, (Measure.isProbabilityMeasure_map_iff hμ.aemeasurable).mpr inferInstance⟩
  refine integral_patternDensity_of_isConsistentPermSeq_of_tendsto_law hσ_meas hcons hμ
    (ν := ν) (ν_lim := ν_lim) (fun _ ↦ rfl) rfl ?_ π
  rw [ProbabilityMeasure.tendsto_iff_forall_integral_tendsto]; intro f
  simp_rw [show ∀ n, ∫ ρ, f ρ ∂(ν n : Measure Permuton) =
      ∫ ω, f (empiricalPermuton (σ n ω).perm) ∂P from fun n ↦ integral_map
        (PatternPerm.measurable_empiricalPermuton.comp (hσ_meas n)).aemeasurable
        f.continuous.aestronglyMeasurable,
    show ∫ ρ, f ρ ∂(ν_lim : Measure Permuton) = ∫ ω, f (μ ω) ∂P from
      integral_map hμ.aemeasurable f.continuous.aestronglyMeasurable]
  exact tendsto_integral_of_dominated_convergence (fun _ ↦ ‖f‖)
    (fun n ↦ (f.continuous.measurable.comp
      (PatternPerm.measurable_empiricalPermuton.comp (hσ_meas n))).aestronglyMeasurable)
    (integrable_const ‖f‖) (fun _ ↦ .of_forall fun _ ↦ f.norm_coe_le_norm _)
    (hconv.mono fun ω hω ↦ (f.continuous.tendsto (μ ω)).comp hω)

/-! ### 2. Sampled Descent Density, Fourth-Moment Concentration, and Parameter Singularity -/

private lemma integral_binomial_succ {m : ℕ} (q : unitInterval) (f : ℕ → ℝ) :
    ∫ k, f k ∂binomial (m + 1) q =
      (1 - (q : ℝ)) * ∫ k, f k ∂binomial m q + (q : ℝ) * ∫ k, f (k + 1) ∂binomial m q := by
  simp_rw [integral_binomial, smul_eq_mul, ← Nat.range_succ_eq_Iic]
  rw [Finset.sum_range_succ' _ (m + 1), Finset.sum_range_succ _ m, Finset.sum_range_succ' _ m,
    Finset.sum_range_succ _ m, mul_add, mul_add, Finset.mul_sum, Finset.mul_sum]
  simp only [Nat.choose_zero_right, Nat.cast_one, pow_zero, one_mul, Nat.sub_zero,
    Nat.succ_sub_succ_eq_sub, Nat.choose_self, Nat.sub_self, mul_one]
  have hsum_eq : ∑ k ∈ Finset.range m,
      ((m + 1).choose (k + 1) : ℝ) * (q : ℝ) ^ (k + 1) * (1 - (q : ℝ)) ^ (m - k) * f (k + 1) =
      (∑ k ∈ Finset.range m, (1 - (q : ℝ)) * ((m.choose (k + 1) : ℝ) * (q : ℝ) ^ (k + 1) *
        (1 - (q : ℝ)) ^ (m - (k + 1)) * f (k + 1))) + (∑ k ∈ Finset.range m,
      (q : ℝ) * ((m.choose k : ℝ) * (q : ℝ) ^ k * (1 - (q : ℝ)) ^ (m - k) * f (k + 1))) := by
    rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkm : k < m := Finset.mem_range.mp hk
    have hch : ((m + 1).choose (k + 1) : ℝ) = (m.choose k : ℝ) + (m.choose (k + 1) : ℝ) := by
      exact_mod_cast Nat.choose_succ_succ m k
    have hpow1 : (1 - (q : ℝ)) ^ (m - k) = (1 - (q : ℝ)) * (1 - (q : ℝ)) ^ (m - (k + 1)) := by
      rw [← pow_succ', show m - (k + 1) + 1 = m - k by omega]
    rw [hch, pow_succ' (q : ℝ) k, hpow1]; ring
  rw [hsum_eq, pow_succ' (q : ℝ) m, pow_succ' (1 - (q : ℝ)) m]; ring

private lemma integral_sub_mul_binomial (m : ℕ) (q : unitInterval) :
    ∫ k : ℕ, ((k : ℝ) - (m : ℝ) * (q : ℝ)) ∂binomial m q = 0 := by
  induction m with
  | zero => simp [binomial_zero]
  | succ m ih =>
    rw [integral_binomial_succ, show (fun k : ℕ ↦ (k : ℝ) - ((m + 1 : ℕ) : ℝ) * (q : ℝ)) =
        fun k : ℕ ↦ ((k : ℝ) - m * (q : ℝ)) - q from funext fun _ ↦ by push_cast; ring,
      show (fun k : ℕ ↦ ((k + 1 : ℕ) : ℝ) - ((m + 1 : ℕ) : ℝ) * (q : ℝ)) =
        fun k : ℕ ↦ ((k : ℝ) - m * (q : ℝ)) + (1 - q) from funext fun _ ↦ by push_cast; ring,
      integral_sub (integrable_binomial _) (integrable_const _),
      integral_add (integrable_binomial _) (integrable_const _), ih]; simp; ring

/-- Exact variance / second central moment of `ProbabilityTheory.binomial m q`. -/
theorem integral_sub_mul_sq_binomial (m : ℕ) (q : unitInterval) :
    ∫ k : ℕ, ((k : ℝ) - (m : ℝ) * (q : ℝ)) ^ 2 ∂binomial m q =
      (m : ℝ) * (q : ℝ) * (1 - (q : ℝ)) := by
  induction m with
  | zero => simp [binomial_zero]
  | succ m ih =>
    rw [integral_binomial_succ, ← integral_const_mul, ← integral_const_mul,
      ← integral_add (integrable_binomial _) (integrable_binomial _),
      show (fun k : ℕ ↦ (1 - (q : ℝ)) * ((k : ℝ) - ((m + 1 : ℕ) : ℝ) * (q : ℝ)) ^ 2 +
          (q : ℝ) * (((k + 1 : ℕ) : ℝ) - ((m + 1 : ℕ) : ℝ) * (q : ℝ)) ^ 2) =
        fun k : ℕ ↦ ((k : ℝ) - (m : ℝ) * (q : ℝ)) ^ 2 + (q : ℝ) * (1 - (q : ℝ)) from
        funext fun _ ↦ by push_cast; ring,
      integral_add (integrable_binomial _) (integrable_const _), ih]; simp; ring

/-- **Centered fourth-moment bound for `ProbabilityTheory.binomial`**: for every `m : ℕ` and
`q : unitInterval`, `∫ k, ((k : ℝ) - m * q) ^ 4 ∂(binomial m q) ≤ 3 * m ^ 2`. -/
theorem integral_sub_mul_pow_four_binomial_le (m : ℕ) (q : unitInterval) :
    ∫ k : ℕ, ((k : ℝ) - (m : ℝ) * (q : ℝ)) ^ 4 ∂binomial m q ≤ 3 * (m : ℝ) ^ 2 := by
  have hq0 : 0 ≤ (q : ℝ) := q.property.1; have hq1 : (q : ℝ) ≤ 1 := q.property.2
  induction m with
  | zero => simp [binomial_zero]
  | succ m ih =>
    rw [integral_binomial_succ, ← integral_const_mul, ← integral_const_mul,
      ← integral_add (integrable_binomial _) (integrable_binomial _), show
      (fun k : ℕ ↦ (1 - (q : ℝ)) * ((k : ℝ) - ((m + 1 : ℕ) : ℝ) * (q : ℝ)) ^ 4 +
          (q : ℝ) * (((k + 1 : ℕ) : ℝ) - ((m + 1 : ℕ) : ℝ) * (q : ℝ)) ^ 4) =
        fun k : ℕ ↦ (((k : ℝ) - (m : ℝ) * (q : ℝ)) ^ 4 + (6 * (q : ℝ) * (1 - (q : ℝ))) *
          ((k : ℝ) - (m : ℝ) * (q : ℝ)) ^ 2) + ((4 * (q : ℝ) * (1 - (q : ℝ)) *
          (1 - 2 * (q : ℝ))) * ((k : ℝ) - (m : ℝ) * (q : ℝ)) +
          (q : ℝ) * (1 - (q : ℝ)) * (1 - 3 * (q : ℝ) + 3 * (q : ℝ) ^ 2)) from
        funext fun _ ↦ by push_cast; ring,
      integral_add (integrable_binomial _) (integrable_binomial _),
      integral_add (integrable_binomial _) (integrable_binomial _),
      integral_add (integrable_binomial _) (integrable_const _), integral_const_mul,
      integral_const_mul, integral_sub_mul_sq_binomial m q, integral_sub_mul_binomial m q,
      integral_const, probReal_univ, smul_eq_mul, one_mul, mul_zero, zero_add]
    have hq_le1 : (q : ℝ) * (1 - (q : ℝ)) ≤ 1 :=
      (mul_le_of_le_one_right hq0 (by linarith)).trans hq1
    have hsq : ((q : ℝ) * (1 - (q : ℝ))) ^ 2 ≤ 1 := by
      nlinarith [mul_nonneg hq0 (sub_nonneg.mpr hq1)]
    have hc2_le : 6 * (q : ℝ) * (1 - (q : ℝ)) * ((m : ℝ) * (q : ℝ) * (1 - (q : ℝ))) ≤
        6 * (m : ℝ) := by
      rw [show 6 * (q : ℝ) * (1 - (q : ℝ)) * ((m : ℝ) * (q : ℝ) * (1 - (q : ℝ))) =
        6 * (m : ℝ) * ((q : ℝ) * (1 - (q : ℝ))) ^ 2 by ring]
      exact (mul_le_mul_of_nonneg_left hsq (by positivity)).trans_eq (mul_one _)
    have hc0_le : (q : ℝ) * (1 - (q : ℝ)) * (1 - 3 * (q : ℝ) + 3 * (q : ℝ) ^ 2) ≤ 3 := by nlinarith
    push_cast; linarith

namespace Permuton

/-- The **normalized sampled descent density** `μ.descentDensity n` of a permuton `μ` at sample
size `n`: `0` for `n ≤ 1`, and `((n - 1 : ℕ) : ℝ)⁻¹ * ∑ π ∈ permsOfSize n, π.des *
μ.patternDensity π` for `1 < n`. -/
def descentDensity (n : ℕ) (μ : Permuton) : ℝ :=
  if n ≤ 1 then 0
  else ((n - 1 : ℕ) : ℝ)⁻¹ * ∑ π ∈ PatternPerm.permsOfSize n, (π.des : ℝ) * μ.patternDensity π

/-- Definitional unfolding of `Permuton.descentDensity`. -/
theorem descentDensity_def (n : ℕ) (μ : Permuton) :
    μ.descentDensity n =
      if n ≤ 1 then 0
      else ((n - 1 : ℕ) : ℝ)⁻¹ *
        ∑ π ∈ PatternPerm.permsOfSize n, (π.des : ℝ) * μ.patternDensity π := by rfl

/-- For `n ≤ 1`, `μ.descentDensity n = 0`. -/
@[simp, grind =]
theorem descentDensity_of_le_one {n : ℕ} (hn : n ≤ 1) (μ : Permuton) :
    μ.descentDensity n = 0 := by rw [descentDensity_def, ite_eq_left_iff.mpr fun h ↦ absurd hn h]

/-- Formula for `μ.descentDensity n` when `1 < n`. -/
theorem descentDensity_of_one_lt {n : ℕ} (hn : 1 < n) (μ : Permuton) :
    μ.descentDensity n = ((n - 1 : ℕ) : ℝ)⁻¹ *
      ∑ π ∈ PatternPerm.permsOfSize n, (π.des : ℝ) * μ.patternDensity π := by
  rw [descentDensity_def, ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hn)]

/-- Integral representation of `μ.descentDensity n` against `μ.sampledPermLaw n` for `1 < n`. -/
theorem descentDensity_eq_integral {n : ℕ} (hn : 1 < n) (μ : Permuton) :
    μ.descentDensity n =
      ((n - 1 : ℕ) : ℝ)⁻¹ * ∫ π, (π.des : ℝ) ∂(μ.sampledPermLaw n (by omega)) := by
  rw [μ.descentDensity_of_one_lt hn, μ.integral_sampledPermLaw (by omega)]
  exact congrArg _ (Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _)

/-- Weak / Wasserstein continuity of `μ ↦ μ.descentDensity n`. -/
theorem continuous_descentDensity (n : ℕ) :
    Continuous (fun μ : Permuton ↦ μ.descentDensity n) := by
  by_cases hn : n ≤ 1
  · simp_rw [descentDensity_of_le_one hn]; exact continuous_const
  · simp_rw [descentDensity_of_one_lt (not_le.mp hn)]
    have hc := continuous_patternDensity; fun_prop

/-- Borel measurability of `μ ↦ μ.descentDensity n`. -/
theorem measurable_descentDensity (n : ℕ) : Measurable (fun μ : Permuton ↦ μ.descentDensity n) :=
  (continuous_descentDensity n).measurable

/-- `μ.descentDensity n` is nonnegative. -/
@[simp]
theorem descentDensity_nonneg (n : ℕ) (μ : Permuton) : 0 ≤ μ.descentDensity n := by
  rw [descentDensity_def]; split_ifs
  · exact le_rfl
  · exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
      (Finset.sum_nonneg fun π _ ↦ mul_nonneg (Nat.cast_nonneg _) (μ.patternDensity_nonneg π))

/-- `μ.descentDensity n` is bounded above by `1`. -/
theorem descentDensity_le_one (n : ℕ) (μ : Permuton) : μ.descentDensity n ≤ 1 := by
  by_cases hn : n ≤ 1
  · rw [descentDensity_of_le_one hn]; exact zero_le_one
  · have hm : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := by exact_mod_cast Nat.sub_pos_of_lt (not_le.mp hn)
    rw [μ.descentDensity_of_one_lt (not_le.mp hn)]
    have hsum : (∑ π ∈ PatternPerm.permsOfSize n, (π.des : ℝ) * μ.patternDensity π) ≤
        ((n - 1 : ℕ) : ℝ) * ∑ π ∈ PatternPerm.permsOfSize n, μ.patternDensity π := by
      rw [Finset.mul_sum]; exact Finset.sum_le_sum fun π hπ ↦ mul_le_mul_of_nonneg_right
        (by exact_mod_cast (PatternPerm.mem_permsOfSize.mp hπ) ▸ π.des_le_pred)
        (μ.patternDensity_nonneg π)
    rw [μ.sum_patternDensity_permsOfSize (by omega), mul_one] at hsum
    exact (mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hm.le)).trans_eq
      (inv_mul_cancel₀ hm.ne')

/-- Every sampled descent density lies in `[0, 1]`. -/
theorem descentDensity_mem_Icc (n : ℕ) (μ : Permuton) :
    μ.descentDensity n ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨μ.descentDensity_nonneg n, μ.descentDensity_le_one n⟩

/-- Vertical reflection complements sampled descent density for `1 < n`. -/
theorem descentDensity_reflectSnd {n : ℕ} (hn : 1 < n) (μ : Permuton) :
    μ.reflectSnd.descentDensity n = 1 - μ.descentDensity n := by
  have hm : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := by exact_mod_cast Nat.sub_pos_of_lt hn
  rw [μ.reflectSnd.descentDensity_of_one_lt hn, μ.descentDensity_of_one_lt hn]
  have hbij : (∑ π ∈ PatternPerm.permsOfSize n, (π.des : ℝ) * μ.reflectSnd.patternDensity π) =
      ∑ ρ ∈ PatternPerm.permsOfSize n, (ρ.complement.des : ℝ) * μ.patternDensity ρ :=
    Finset.sum_bij (fun π _ ↦ π.complement)
      (fun π hπ ↦ PatternPerm.mem_permsOfSize.mpr (by simp [PatternPerm.mem_permsOfSize.mp hπ]))
      (fun _ _ _ _ h ↦ by simpa using congrArg PatternPerm.complement h)
      (fun ρ hρ ↦ ⟨ρ.complement, PatternPerm.mem_permsOfSize.mpr
        (by simp [PatternPerm.mem_permsOfSize.mp hρ]), PatternPerm.complement_complement ρ⟩)
      fun _ _ ↦ by simp [PatternPerm.complement_complement]
  have hdes : ∀ ρ ∈ PatternPerm.permsOfSize n, (ρ.complement.des : ℝ) * μ.patternDensity ρ =
      ((n - 1 : ℕ) : ℝ) * μ.patternDensity ρ - (ρ.des : ℝ) * μ.patternDensity ρ := fun ρ hρ ↦ by
    have ha := ρ.des_complement; rw [PatternPerm.mem_permsOfSize.mp hρ] at ha
    have hr : (ρ.complement.des : ℝ) + (ρ.des : ℝ) = ((n - 1 : ℕ) : ℝ) := by exact_mod_cast ha
    rw [show (ρ.complement.des : ℝ) = ((n - 1 : ℕ) : ℝ) - (ρ.des : ℝ) by linarith, sub_mul]
  rw [hbij, Finset.sum_congr rfl hdes, Finset.sum_sub_distrib, ← Finset.mul_sum,
    μ.sum_patternDensity_permsOfSize (by omega), mul_one, mul_sub, inv_mul_cancel₀ hm.ne']

/-- `Permuton.id` has zero sampled descent density for all `n`. -/
@[simp, grind =]
theorem descentDensity_id (n : ℕ) : Permuton.id.descentDensity n = 0 := by
  by_cases hn : n ≤ 1
  · exact descentDensity_of_le_one hn _
  · rw [descentDensity_of_one_lt (not_le.mp hn), mul_eq_zero]; right
    exact Finset.sum_eq_zero fun π _ ↦ by
      rw [patternDensity_id]; split_ifs with h
      · rw [h, PatternPerm.des_increasingPerm, Nat.cast_zero, zero_mul]
      · exact mul_zero _

/-- `Permuton.antiId` has sampled descent density `1` for all `1 < n`. -/
@[simp, grind =]
theorem descentDensity_antiId {n : ℕ} (hn : 1 < n) : Permuton.antiId.descentDensity n = 1 := by
  rw [← reflectSnd_id, descentDensity_reflectSnd hn, descentDensity_id, sub_zero]

private lemma weighted_sum_pow_four_le {ι : Type*} (s : Finset ι) {w : ι → ℝ}
    (hw : ∀ i ∈ s, 0 ≤ w i) (hsum : ∑ i ∈ s, w i = 1) (g : ι → ℝ) :
    (∑ i ∈ s, w i * g i) ^ 4 ≤ ∑ i ∈ s, w i * g i ^ 4 := by
  have hsq : ∀ h : ι → ℝ, (∑ i ∈ s, w i * h i) ^ 2 ≤ ∑ i ∈ s, w i * h i ^ 2 := fun h ↦ by
    let m := ∑ i ∈ s, w i * h i
    have hnn : 0 ≤ ∑ i ∈ s, w i * (h i - m) ^ 2 :=
      Finset.sum_nonneg fun i hi ↦ mul_nonneg (hw i hi) (sq_nonneg _)
    have hexp : ∑ i ∈ s, w i * (h i - m) ^ 2 = (∑ i ∈ s, w i * h i ^ 2) - m ^ 2 := by
      rw [Finset.sum_congr rfl fun _ _ ↦ show w _ * (h _ - m) ^ 2 =
          w _ * h _ ^ 2 - 2 * m * (w _ * h _) + m ^ 2 * w _ by ring,
        Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hsum]
      dsimp only [m]; ring
    linarith
  calc (∑ i ∈ s, w i * g i) ^ 4 = ((∑ i ∈ s, w i * g i) ^ 2) ^ 2 := by ring
    _ ≤ (∑ i ∈ s, w i * g i ^ 2) ^ 2 := pow_le_pow_left₀ (sq_nonneg _) (hsq g) 2
    _ ≤ ∑ i ∈ s, w i * (g i ^ 2) ^ 2 := hsq (fun i ↦ g i ^ 2)
    _ = ∑ i ∈ s, w i * g i ^ 4 := Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma tsum_ofReal_inv_add_one_sq_le_two :
    ∑' k : ℕ, ENNReal.ofReal (1 / ((k : ℝ) + 1) ^ 2) ≤ ENNReal.ofReal 2 := by
  refine ENNReal.tsum_le_of_sum_range_le fun N ↦ ?_
  rw [← ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ by positivity]; refine ENNReal.ofReal_le_ofReal ?_
  suffices h : ∀ M : ℕ,
      ∑ k ∈ Finset.range (M + 1), (1 / ((k : ℝ) + 1) ^ 2) ≤ 2 - 1 / ((M : ℝ) + 1) by
    cases N with | zero => norm_num | succ M => exact (h M).trans (sub_le_self _ (by positivity))
  intro M; induction M with
  | zero => norm_num
  | succ M ih =>
    rw [Finset.sum_range_succ]
    have h1 : (0 : ℝ) < (M : ℝ) + 1 := by positivity
    have h2 : (0 : ℝ) < (M : ℝ) + 2 := by positivity
    have hs : 1 / ((M : ℝ) + 2) ^ 2 ≤ 1 / ((M : ℝ) + 1) - 1 / ((M : ℝ) + 2) := by
      rw [div_sub_div _ _ h1.ne' h2.ne', div_le_div_iff₀ (sq_pos_of_pos h2) (mul_pos h1 h2)]
      nlinarith
    push_cast at ih ⊢; rw [add_assoc, one_add_one_eq_two] at *; linarith

/-- **Fourth-moment concentration of sampled descent densities**: if `μ : Ω → Permuton` is
measurable on `(Ω, P)` and the centered fourth moment of `π.des` under `(μ ω).sampledPermLaw n`
grows at most like `C * (n - 1) ^ 2` in `P`-expectation for all `n ≥ 2`, then
`(μ ω).descentDensity (n + 2) → q` `P`-almost surely as `n → ∞`. -/
theorem ae_tendsto_descentDensity_of_fourth_moment_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {μ : Ω → Permuton} (hμ : Measurable μ) {q C : ℝ}
    (hmom : ∀ n : ℕ, (hn : 2 ≤ n) →
      ∫ ω, (∫ π, ((π.des : ℝ) - ((n : ℝ) - 1) * q) ^ 4
        ∂((μ ω).sampledPermLaw n (by omega))) ∂P ≤ C * ((n : ℝ) - 1) ^ 2) :
    ∀ᵐ ω ∂P, Tendsto (fun n ↦ (μ ω).descentDensity (n + 2)) atTop (𝓝 q) := by
  let f : ℕ → Ω → ℝ≥0∞ := fun k ω ↦ ENNReal.ofReal (((μ ω).descentDensity (k + 2) - q) ^ 4)
  have hf_m : ∀ k : ℕ, Measurable (f k) := fun k ↦ ((((measurable_descentDensity (k + 2)).comp
    hμ).sub measurable_const).pow_const 4).ennreal_ofReal
  have hstep : ∀ k : ℕ, ∫⁻ ω, f k ω ∂P ≤
      ENNReal.ofReal (max C 0) * ENNReal.ofReal (1 / ((k : ℝ) + 1) ^ 2) := fun k ↦ by
    let m : ℝ := (k : ℝ) + 1; have hm : 0 < m := by positivity
    have hs : (((k + 2 : ℕ) : ℝ) - 1) = m := by push_cast; ring
    have hpt : ∀ ω : Ω, ((μ ω).descentDensity (k + 2) - q) ^ 4 ≤
        (m ^ 4)⁻¹ * ∫ π, ((π.des : ℝ) - (((k + 2 : ℕ) : ℝ) - 1) * q) ^ 4
          ∂((μ ω).sampledPermLaw (k + 2) (by omega)) := fun ω ↦ by
      have hj := weighted_sum_pow_four_le (PatternPerm.permsOfSize (k + 2)) (fun π _ ↦
        (μ ω).patternDensity_nonneg π) ((μ ω).sum_patternDensity_permsOfSize (by omega))
        (fun π ↦ m⁻¹ * ((π.des : ℝ) - m * q))
      have hl : ∑ π ∈ PatternPerm.permsOfSize (k + 2), (μ ω).patternDensity π * (m⁻¹ *
          ((π.des : ℝ) - m * q)) = (μ ω).descentDensity (k + 2) - q := by
        rw [Finset.sum_congr rfl fun π _ ↦ show (μ ω).patternDensity π * (m⁻¹ * ((π.des : ℝ) -
            m * q)) = m⁻¹ * ((π.des : ℝ) * (μ ω).patternDensity π) - q * (μ ω).patternDensity π by
              field_simp [hm.ne'], Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
          (μ ω).sum_patternDensity_permsOfSize (by omega), mul_one,
          (μ ω).descentDensity_of_one_lt (by omega), show ((k + 2 - 1 : ℕ) : ℝ) = m by simp [m]]
      have hr : ∑ π ∈ PatternPerm.permsOfSize (k + 2),
          (μ ω).patternDensity π * (m⁻¹ * ((π.des : ℝ) - m * q)) ^ 4 =
          (m ^ 4)⁻¹ * ∫ π, ((π.des : ℝ) - (((k + 2 : ℕ) : ℝ) - 1) * q) ^ 4
            ∂((μ ω).sampledPermLaw (k + 2) (by omega)) := by
        rw [hs, (μ ω).integral_sampledPermLaw (by omega), Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ ↦ by simp only [smul_eq_mul, mul_pow, inv_pow]; ring
      rwa [hl, hr] at hj
    have hlhs : Integrable (fun ω ↦ ((μ ω).descentDensity (k + 2) - q) ^ 4) P :=
      Integrable.of_bound ((((measurable_descentDensity (k + 2)).comp hμ).sub measurable_const
        ).pow_const 4).aestronglyMeasurable ((1 + |q|) ^ 4) <| .of_forall fun ω ↦ by
          have hd := (μ ω).descentDensity_mem_Icc (k + 2); rw [Real.norm_eq_abs, abs_pow]
          exact pow_le_pow_left₀ (abs_nonneg _) ((abs_sub _ _).trans (add_le_add
            (by rw [abs_of_nonneg hd.1]; exact hd.2) le_rfl)) 4
    have hrhs : Integrable (fun ω ↦ ∫ π, ((π.des : ℝ) - (((k + 2 : ℕ) : ℝ) - 1) * q) ^ 4
        ∂((μ ω).sampledPermLaw (k + 2) (by omega))) P := by
      rw [show (fun ω ↦ ∫ π, ((π.des : ℝ) - (((k + 2 : ℕ) : ℝ) - 1) * q) ^ 4
          ∂((μ ω).sampledPermLaw (k + 2) (by omega))) = fun ω ↦ ∑ π ∈ PatternPerm.permsOfSize
            (k + 2), (μ ω).patternDensity π * ((π.des : ℝ) - (((k + 2 : ℕ) : ℝ) - 1) * q) ^ 4 from
          funext fun ω ↦ by rw [(μ ω).integral_sampledPermLaw (by omega)]; simp [smul_eq_mul]]
      exact integrable_finsetSum _ fun π _ ↦ (integrable_of_mem_Icc
        ((measurable_patternDensity π).comp hμ)
        fun ω ↦ (μ ω).patternDensity_mem_Icc π).mul_const _
    rw [← ofReal_integral_eq_lintegral_ofReal hlhs (.of_forall fun _ ↦ by positivity),
      ← ENNReal.ofReal_mul (le_max_right C 0)]
    refine ENNReal.ofReal_le_ofReal <| (integral_mono hlhs (hrhs.const_mul _) hpt).trans <| by
      rw [integral_const_mul]
      have hm_le : ∫ ω, (∫ π, ((π.des : ℝ) - (((k + 2 : ℕ) : ℝ) - 1) * q) ^ 4
          ∂((μ ω).sampledPermLaw (k + 2) (by omega))) ∂P ≤ max C 0 * m ^ 2 := by
        calc _ ≤ C * (((k + 2 : ℕ) : ℝ) - 1) ^ 2 := hmom (k + 2) (by omega)
          _ = C * m ^ 2 := by rw [hs]
          _ ≤ max C 0 * m ^ 2 := mul_le_mul_of_nonneg_right (le_max_left C 0) (sq_nonneg m)
      exact (mul_le_mul_of_nonneg_left hm_le (by positivity)).trans_eq
        (by dsimp only [m]; field_simp [hm.ne'])
  have hts : (∫⁻ ω, ∑' k : ℕ, f k ω ∂P) < ⊤ := by
    rw [lintegral_tsum fun k ↦ (hf_m k).aemeasurable]
    calc ∑' k : ℕ, ∫⁻ ω, f k ω ∂P
        ≤ ENNReal.ofReal (max C 0) * ∑' k : ℕ, ENNReal.ofReal (1 / ((k : ℝ) + 1) ^ 2) :=
          (tsum_le_tsum hstep).trans_eq ENNReal.tsum_mul_left
      _ ≤ ENNReal.ofReal (max C 0) * ENNReal.ofReal 2 :=
          mul_le_mul_right tsum_ofReal_inv_add_one_sq_le_two _
      _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top
  filter_upwards [ae_lt_top (Measurable.tsum hf_m) hts.ne] with ω hω
  rw [Metric.tendsto_atTop]; intro ε hε
  obtain ⟨N, hN⟩ := (ENNReal.tendsto_atTop_zero.mp (ENNReal.tendsto_atTop_zero_of_tsum_ne_top
    hω.ne)) (ENNReal.ofReal (ε ^ 4 / 2)) (ENNReal.ofReal_pos.mpr (by positivity))
  refine ⟨N, fun k hk ↦ ?_⟩
  have hlt : ((μ ω).descentDensity (k + 2) - q) ^ 4 < ε ^ 4 :=
    (ENNReal.ofReal_lt_ofReal_iff (pow_pos hε 4)).mp
      ((hN k hk).trans_lt ((ENNReal.ofReal_lt_ofReal_iff (pow_pos hε 4)).mpr
        (by linarith [pow_pos hε 4])))
  rw [Real.dist_eq]; refine (pow_lt_pow_iff_left₀ (abs_nonneg _) hε.le (by decide : 4 ≠ 0)).mp ?_
  rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, sq_abs, ← pow_mul]; exact hlt

/-- **Binomial sampled-descent specialization**: if for every `n ≥ 2`, the pushforward of
`annealedSampledPermLaw P μ n` along `PatternPerm.des` equals
`ProbabilityTheory.binomial (n - 1) q` for `q : unitInterval`, then
`(μ ω).descentDensity (n + 2) → q` `P`-almost surely. -/
theorem ae_tendsto_descentDensity_of_map_des_eq_binomial {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {μ : Ω → Permuton} (hμ : Measurable μ)
    (q : unitInterval)
    (hbin : ∀ n : ℕ, (hn : 2 ≤ n) →
      (annealedSampledPermLaw P μ n (by omega)).map PatternPerm.des = binomial (n - 1) q) :
    ∀ᵐ ω ∂P, Tendsto (fun n ↦ (μ ω).descentDensity (n + 2)) atTop (𝓝 (q : ℝ)) := by
  refine ae_tendsto_descentDensity_of_fourth_moment_le hμ (C := 3) fun n hn ↦ ?_
  rw [show ((n : ℝ) - 1) = ((n - 1 : ℕ) : ℝ) by
      rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one], ← integral_annealedSampledPermLaw hμ
        (by omega) (fun π ↦ ((π.des : ℝ) - ((n - 1 : ℕ) : ℝ) * (q : ℝ)) ^ 4)]
  have hint : Integrable (fun k : ℕ ↦ ((k : ℝ) - ((n - 1 : ℕ) : ℝ) * (q : ℝ)) ^ 4)
      ((annealedSampledPermLaw P μ n (by omega)).map PatternPerm.des) := by
    rw [hbin n hn]; exact integrable_binomial _
  rw [← integral_map (Measurable.of_discrete (f := PatternPerm.des)).aemeasurable
    hint.aestronglyMeasurable, hbin n hn]; exact integral_sub_mul_pow_four_binomial_le (n - 1) q

/-- For every `q : ℝ`, the convergence locus
`{μ : Permuton | Tendsto (fun n ↦ μ.descentDensity (n + 2)) atTop (𝓝 q)}` is Borel measurable. -/
theorem measurableSet_setOf_tendsto_descentDensity (q : ℝ) :
    MeasurableSet {μ : Permuton | Tendsto (fun n ↦ μ.descentDensity (n + 2)) atTop (𝓝 q)} :=
  measurableSet_tendsto (𝓝 q) fun n ↦ measurable_descentDensity (n + 2)

/-- **Parameter mutual singularity**: if `P₁, P₂ : Measure Permuton` concentrate almost everywhere
on permutons whose normalized sampled descent densities `μ.descentDensity (n + 2)` converge to
distinct limits `q₁ ≠ q₂`, then `P₁.MutuallySingular P₂`. -/
theorem mutuallySingular_of_ae_tendsto_descentDensity {P₁ P₂ : Measure Permuton} {q₁ q₂ : ℝ}
    (h₁ : ∀ᵐ μ ∂P₁, Tendsto (fun n ↦ μ.descentDensity (n + 2)) atTop (𝓝 q₁))
    (h₂ : ∀ᵐ μ ∂P₂, Tendsto (fun n ↦ μ.descentDensity (n + 2)) atTop (𝓝 q₂))
    (hq : q₁ ≠ q₂) : P₁.MutuallySingular P₂ := by
  have hsub : {μ : Permuton | Tendsto (fun n ↦ μ.descentDensity (n + 2)) atTop (𝓝 q₂)} ⊆
      {μ : Permuton | Tendsto (fun n ↦ μ.descentDensity (n + 2)) atTop (𝓝 q₁)}ᶜ :=
    fun _ hμ₂ hμ₁ ↦ hq (tendsto_nhds_unique hμ₁ hμ₂)
  exact ⟨_, measurableSet_setOf_tendsto_descentDensity q₂,
    measure_mono_null hsub (ae_iff.mp h₁), ae_iff.mp h₂⟩

/-- Concrete non-vacuity check: `Measure.dirac Permuton.id` and `Measure.dirac Permuton.antiId`
are mutually singular via their limiting descent densities `0 ≠ 1`. -/
theorem mutuallySingular_dirac_id_antiId :
    (Measure.dirac Permuton.id).MutuallySingular (Measure.dirac Permuton.antiId) := by
  refine mutuallySingular_of_ae_tendsto_descentDensity (q₁ := 0) (q₂ := 1) ?_ ?_ zero_ne_one
  · rw [ae_dirac_iff (measurableSet_setOf_tendsto_descentDensity 0)]; simp [descentDensity_id]
  · rw [ae_dirac_iff (measurableSet_setOf_tendsto_descentDensity 1)]
    have heq : (fun n : ℕ ↦ Permuton.antiId.descentDensity (n + 2)) = fun _ ↦ (1 : ℝ) :=
      funext fun n ↦ descentDensity_antiId (by omega)
    rw [heq]; exact tendsto_const_nhds

end Permuton

end ProbabilityTheory
