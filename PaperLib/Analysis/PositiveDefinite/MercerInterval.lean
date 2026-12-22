module

public import PaperLib.Analysis.PositiveDefinite.MercerCompleteness

import Mathlib.Topology.Order.ProjIcc

/-!
# Compact-Interval Mercer Expansions, Completeness, and Unit-Interval Witnesses

Specializes `PaperLib.Analysis.PositiveDefinite.MercerEigenbasis` and
`PaperLib.Analysis.PositiveDefinite.MercerCompleteness` to compact real intervals
`Set.Icc a b` (`a < b`) with Lebesgue interval integrals and extensions to `C(ℝ, ℝ)` via
`Set.projIcc`:

1. **Countable compact-interval Mercer expansion (`MeasureTheory.exists_mercerExpansion_Icc`)**:
   strictly positive summable eigenvalues, continuous `L²([a, b])`-orthonormal eigenfunctions in
   `C(ℝ, ℝ)`, trace and Hilbert–Schmidt interval-integral identities, and pointwise, absolute,
   and uniform convergence on `[a, b] × [a, b]`.
2. **Trace-saturated eigenfamily completeness on `[a, b]`
   (`MeasureTheory.mercer_completeness_Icc_of_tsum_eq`)**: any continuous `L²([a, b])`-orthonormal
   positive eigenfamily saturating `∑' j, lam' j = ∫ x in a..b, K' x x` satisfies the
   Hilbert–Schmidt identity and uniform Mercer convergence on `[a, b] × [a, b]`.
3. **Strictly positive-definite `ℕ`-indexed expansion on `[a, b]`
   (`MeasureTheory.exists_nat_mercerExpansion_Icc_of_isStrictlyPosDef`)** and unit-interval
   `[0, 1]` positive/negative witnesses.

## Main declarations

- `MeasureTheory.exists_mercerExpansion_Icc`
- `MeasureTheory.mercer_completeness_Icc_of_tsum_eq`
- `MeasureTheory.exists_nat_mercerExpansion_Icc_of_isStrictlyPosDef`
- `MeasureTheory.not_exists_mercerExpansion_const_neg_one_Icc_zero_one`

## References

* Jieao Zhu, Zijian Zhang, Zhongzhichao Wan, Linglong Dai, *Finite-Time Capacity: Making
  Exceed-Shannon Possible?*, arXiv:2111.00444 (2021) (source licensed under CC0 1.0).
-/

public section

noncomputable section

open Filter Finset Function MeasureTheory Topology
open scoped ENNReal NNReal InnerProductSpace Matrix

namespace MeasureTheory

section MercerExpansionIcc

private def extendIccContinuous {a b : ℝ} (hab : a < b)
    (ψ : C(Set.Icc a b, ℝ)) : C(ℝ, ℝ) :=
  ⟨fun t ↦ ψ (Set.projIcc a b hab.le t), ψ.continuous.comp continuous_projIcc⟩

private lemma extendIccContinuous_apply {a b : ℝ} (hab : a < b) (ψ : C(Set.Icc a b, ℝ))
    (t : Set.Icc a b) : extendIccContinuous hab ψ t = ψ t := by
  simp only [extendIccContinuous, ContinuousMap.coe_mk, Set.projIcc_of_mem hab.le t.property]

private lemma extendIccContinuous_apply_of_mem {a b : ℝ} (hab : a < b) (ψ : C(Set.Icc a b, ℝ))
    {x : ℝ} (hx : x ∈ Set.Icc a b) : extendIccContinuous hab ψ x = ψ ⟨x, hx⟩ :=
  extendIccContinuous_apply hab ψ ⟨x, hx⟩

/-- **Mercer eigenfunction expansion on compact intervals `Set.Icc a b` (`a < b`)**: for any
continuous positive-semidefinite kernel `K : C(Set.Icc a b × Set.Icc a b, ℝ)` extending a real
kernel `K' : ℝ → ℝ → ℝ`, there exist a countable index type `ι` with decidable equality,
strictly positive summable eigenvalues `lam : ι → ℝ`, and continuous eigenfunctions
`φ : ι → C(ℝ, ℝ)` orthonormal in `L²([a, b])` satisfying the interval-integral
eigenfunction equation, trace and Hilbert–Schmidt identities, and pointwise, absolute, and
uniform convergence on `[a, b] × [a, b]`. -/
theorem exists_mercerExpansion_Icc {a b : ℝ} (hab : a < b)
    {K : C(Set.Icc a b × Set.Icc a b, ℝ)} {K' : ℝ → ℝ → ℝ}
    (hK_psd : ∀ (n : ℕ) (x : Fin n → Set.Icc a b),
      (Matrix.of fun i j ↦ K (x i, x j)).PosSemidef)
    (hK : ∀ x y : Set.Icc a b, K (x, y) = K' x y) :
    ∃ (ι : Type) (_ : Countable ι) (_ : DecidableEq ι)
      (lam : ι → ℝ) (φ : ι → C(ℝ, ℝ)),
      (∀ i, 0 < lam i) ∧
      Summable lam ∧
      (∑' i, lam i = ∫ x in a..b, K' x x) ∧
      (∑' i, lam i ^ 2 = ∫ x in a..b, ∫ y in a..b, K' x y ^ 2) ∧
      (∀ i j, ∫ x in a..b, φ i x * φ j x = if i = j then 1 else 0) ∧
      (∀ i, ∀ x ∈ Set.Icc a b, ∫ y in a..b, K' x y * φ i y = lam i * φ i x) ∧
      (∀ x ∈ Set.Icc a b, ∀ y ∈ Set.Icc a b,
        HasSum (fun i ↦ lam i * φ i x * φ i y) (K' x y)) ∧
      (∀ x ∈ Set.Icc a b, ∀ y ∈ Set.Icc a b,
        Summable (fun i ↦ |lam i * φ i x * φ i y|)) ∧
      TendstoUniformlyOn
        (fun f : Finset ι ↦ fun p : ℝ × ℝ ↦ ∑ i ∈ f, lam i * φ i p.1 * φ i p.2)
        (fun p : ℝ × ℝ ↦ K' p.1 p.2) atTop (Set.Icc a b ×ˢ Set.Icc a b) := by
  let μ := Measure.comap (Subtype.val : Set.Icc a b → ℝ) volume
  have hopen := isOpenPosMeasure_comap_subtype_Icc hab
  obtain ⟨ι, hι_count, hι_dec, lam, ψ, hlam_pos, hlam_sum, hlam_tsum, hhs, hψ_orth, hψ_eig,
    hhasSum, habs_summ, hunif⟩ :=
    @exists_mercerExpansion (Set.Icc a b) _ _ _ _ μ _ hopen K hK_psd
  let φ : ι → C(ℝ, ℝ) := fun i ↦ extendIccContinuous hab (ψ i)
  refine ⟨ι, hι_count, hι_dec, lam, φ, hlam_pos, hlam_sum, ?_, ?_, fun i j ↦ ?_,
    fun i x hx ↦ ?_, fun x hx y hy ↦ ?_, fun x hx y hy ↦ ?_, ?_⟩
  · rw [hlam_tsum]
    exact integral_comap_subtype_Icc_eq_intervalIntegral hab.le fun x ↦ hK x x
  · rw [hhs]
    have h1 : ∀ x : Set.Icc a b, (∫ y : Set.Icc a b, K (x, y) ^ 2 ∂μ) =
        ∫ y in a..b, K' x y ^ 2 := fun x ↦
      integral_comap_subtype_Icc_eq_intervalIntegral hab.le fun y ↦ by rw [hK x y]
    exact integral_comap_subtype_Icc_eq_intervalIntegral hab.le (fun x ↦ h1 x)
  · rw [← hψ_orth i j]
    exact (integral_comap_subtype_Icc_eq_intervalIntegral hab.le fun x ↦ by
      simp only [φ, extendIccContinuous_apply]).symm
  · have h2 := hψ_eig i ⟨x, hx⟩
    rw [← extendIccContinuous_apply hab (ψ i) ⟨x, hx⟩] at h2
    rw [← h2]
    exact (integral_comap_subtype_Icc_eq_intervalIntegral hab.le fun y ↦ by
      simp only [φ, extendIccContinuous_apply, hK ⟨x, hx⟩ y]).symm
  · rw [← hK ⟨x, hx⟩ ⟨y, hy⟩]
    exact (hhasSum ⟨x, hx⟩ ⟨y, hy⟩).congr_fun fun i ↦ by
      simp only [φ, extendIccContinuous_apply_of_mem hab _ hx,
        extendIccContinuous_apply_of_mem hab _ hy]
  · exact (habs_summ ⟨x, hx⟩ ⟨y, hy⟩).congr fun i ↦ by
      simp only [φ, extendIccContinuous_apply_of_mem hab _ hx,
        extendIccContinuous_apply_of_mem hab _ hy]
  · rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    filter_upwards [(Metric.tendstoUniformly_iff.1 hunif) ε hε] with f hf p hp
    have h1 := hf (⟨p.1, hp.1⟩, ⟨p.2, hp.2⟩)
    simpa only [φ, extendIccContinuous_apply_of_mem hab _ hp.1,
      extendIccContinuous_apply_of_mem hab _ hp.2, hK ⟨p.1, hp.1⟩ ⟨p.2, hp.2⟩] using h1

/-- **Trace-saturated eigenfamily completeness on `Set.Icc a b` (`a < b`)**: any continuous
`L²([a, b])`-orthonormal family `(lam', φ')` of positive eigenfunctions of `K'` with
`∑' j, lam' j = ∫ x in a..b, K' x x` satisfies the Hilbert–Schmidt norm identity, pointwise
and uniform Mercer convergence on `[a, b]`, and absolute summability. -/
theorem mercer_completeness_Icc_of_tsum_eq {a b : ℝ} (hab : a < b)
    {K : C(Set.Icc a b × Set.Icc a b, ℝ)} {K' : ℝ → ℝ → ℝ}
    (hK_psd : ∀ (n : ℕ) (x : Fin n → Set.Icc a b),
      (Matrix.of fun i j ↦ K (x i, x j)).PosSemidef)
    (hK : ∀ x y : Set.Icc a b, K (x, y) = K' x y)
    {ι' : Type*} [DecidableEq ι'] (lam' : ι' → ℝ) (φ' : ι' → C(ℝ, ℝ))
    (hlam'_pos : ∀ j, 0 < lam' j)
    (hφ'_orth :
      ∀ j₁ j₂, ∫ x in a..b, φ' j₁ x * φ' j₂ x = if j₁ = j₂ then 1 else 0)
    (hφ'_eig : ∀ j, ∀ x ∈ Set.Icc a b, ∫ y in a..b, K' x y * φ' j y = lam' j * φ' j x)
    (hlam'_tsum : ∑' j, lam' j = ∫ x in a..b, K' x x) :
    Summable lam' ∧
      (∑' j, lam' j ^ 2 = ∫ x in a..b, ∫ y in a..b, K' x y ^ 2) ∧
      (∀ x ∈ Set.Icc a b, ∀ y ∈ Set.Icc a b,
        HasSum (fun j ↦ lam' j * φ' j x * φ' j y) (K' x y)) ∧
      (∀ x ∈ Set.Icc a b, ∀ y ∈ Set.Icc a b,
        Summable (fun j ↦ |lam' j * φ' j x * φ' j y|)) ∧
      TendstoUniformlyOn
        (fun f : Finset ι' ↦ fun p : ℝ × ℝ ↦ ∑ j ∈ f, lam' j * φ' j p.1 * φ' j p.2)
        (fun p : ℝ × ℝ ↦ K' p.1 p.2) atTop (Set.Icc a b ×ˢ Set.Icc a b) := by
  let μ := Measure.comap (Subtype.val : Set.Icc a b → ℝ) volume
  have hopen := isOpenPosMeasure_comap_subtype_Icc hab
  let ψ' : ι' → C(Set.Icc a b, ℝ) := fun j ↦
    ⟨fun x : Set.Icc a b ↦ φ' j x.val, (φ' j).continuous.comp continuous_subtypeVal⟩
  have hψ'_orth (j₁ j₂ : ι') : ∫ x : Set.Icc a b, ψ' j₁ x * ψ' j₂ x ∂μ =
      if j₁ = j₂ then 1 else 0 := by
    rw [← hφ'_orth j₁ j₂]
    exact integral_comap_subtype_Icc_eq_intervalIntegral hab.le fun _ ↦ rfl
  have hψ'_eig (j : ι') (x : Set.Icc a b) :
      ∫ y : Set.Icc a b, K (x, y) * ψ' j y ∂μ = lam' j * ψ' j x := by
    have h2 := hφ'_eig j x.val x.property
    change ∫ y in a..b, K' x.val y * φ' j y = lam' j * ψ' j x at h2
    rw [← h2]
    exact integral_comap_subtype_Icc_eq_intervalIntegral hab.le fun y ↦ by
      simp only [ψ', ContinuousMap.coe_mk, hK x y]
  have hψ'_tsum : ∑' j, lam' j = ∫ x : Set.Icc a b, K (x, x) ∂μ := by
    rw [hlam'_tsum]
    exact (integral_comap_subtype_Icc_eq_intervalIntegral hab.le fun x ↦ hK x x).symm
  obtain ⟨hsum, hhs, hhasSum, habs, hunif, _⟩ :=
    @mercer_completeness_of_tsum_eq.{0, _, 0} (Set.Icc a b) _ _ _ _ μ _ hopen K hK_psd
      ι' _ lam' ψ' hlam'_pos hψ'_orth hψ'_eig hψ'_tsum
  refine ⟨hsum, ?_, fun x hx y hy ↦ ?_, fun x hx y hy ↦ ?_, ?_⟩
  · rw [hhs]
    have h1 : ∀ x : Set.Icc a b, (∫ y : Set.Icc a b, K (x, y) ^ 2 ∂μ) =
        ∫ y in a..b, K' x y ^ 2 := fun x ↦
      integral_comap_subtype_Icc_eq_intervalIntegral hab.le fun y ↦ by rw [hK x y]
    exact integral_comap_subtype_Icc_eq_intervalIntegral hab.le (fun x ↦ h1 x)
  · rw [← hK ⟨x, hx⟩ ⟨y, hy⟩]
    exact (hhasSum ⟨x, hx⟩ ⟨y, hy⟩).congr_fun fun j ↦ by
      simp only [ψ', ContinuousMap.coe_mk]
  · exact (habs ⟨x, hx⟩ ⟨y, hy⟩).congr fun j ↦ by
      simp only [ψ', ContinuousMap.coe_mk]
  · rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    filter_upwards [(Metric.tendstoUniformly_iff.1 hunif) ε hε] with f hf p hp
    have h1 := hf (⟨p.1, hp.1⟩, ⟨p.2, hp.2⟩)
    simpa only [ψ', ContinuousMap.coe_mk, hK ⟨p.1, hp.1⟩ ⟨p.2, hp.2⟩] using h1

/-- **Strictly positive-definite `ℕ`-indexed Mercer expansion on `Set.Icc a b` (`a < b`)**:
for any strictly positive-definite continuous kernel `K : C(Set.Icc a b × Set.Icc a b, ℝ)`
extending `K' : ℝ → ℝ → ℝ`, there exist a nonincreasing positive sequence
`lam : ℕ → ℝ` and continuous `L²([a, b])`-orthonormal eigenfunctions `φ : ℕ → C(ℝ, ℝ)` with
full trace, Hilbert–Schmidt norm identity, and uniform convergence of `Finset.range N` partial
sums on `[a, b] × [a, b]`. -/
theorem exists_nat_mercerExpansion_Icc_of_isStrictlyPosDef {a b : ℝ} (hab : a < b)
    {K : C(Set.Icc a b × Set.Icc a b, ℝ)} {K' : ℝ → ℝ → ℝ}
    (hK_spd : Matrix.IsStrictlyPosDef fun x y : Set.Icc a b ↦ K (x, y))
    (hK : ∀ x y : Set.Icc a b, K (x, y) = K' x y) :
    ∃ (lam : ℕ → ℝ) (φ : ℕ → C(ℝ, ℝ)),
      (∀ k, 0 < lam k) ∧
      Antitone lam ∧
      Summable lam ∧
      (∑' k, lam k = ∫ x in a..b, K' x x) ∧
      (∑' k, lam k ^ 2 = ∫ x in a..b, ∫ y in a..b, K' x y ^ 2) ∧
      (∀ j k, ∫ x in a..b, φ j x * φ k x = if j = k then 1 else 0) ∧
      (∀ k, ∀ x ∈ Set.Icc a b, ∫ y in a..b, K' x y * φ k y = lam k * φ k x) ∧
      (∀ x ∈ Set.Icc a b, ∀ y ∈ Set.Icc a b,
        HasSum (fun k ↦ lam k * φ k x * φ k y) (K' x y)) ∧
      (∀ x ∈ Set.Icc a b, ∀ y ∈ Set.Icc a b,
        Summable (fun k ↦ |lam k * φ k x * φ k y|)) ∧
      TendstoUniformlyOn
        (fun N : ℕ ↦ fun p : ℝ × ℝ ↦
          ∑ k ∈ Finset.range N, lam k * φ k p.1 * φ k p.2)
        (fun p : ℝ × ℝ ↦ K' p.1 p.2) atTop (Set.Icc a b ×ˢ Set.Icc a b) := by
  let μ := Measure.comap (Subtype.val : Set.Icc a b → ℝ) volume
  have hopen := isOpenPosMeasure_comap_subtype_Icc hab
  have hinf : Infinite (Set.Icc a b) := Set.infinite_coe_iff.2 (Set.Icc_infinite hab)
  obtain ⟨lam, ψ, hlam_pos, hlam_anti, hlam_sum, hlam_tsum, hhs, hψ_orth, hψ_eig, hhasSum,
    habs_summ, hunif⟩ :=
    @exists_nat_mercerExpansion_of_isStrictlyPosDef (Set.Icc a b) _ _ _ _
      μ _ hinf hopen K hK_spd
  let φ : ℕ → C(ℝ, ℝ) := fun k ↦ extendIccContinuous hab (ψ k)
  refine ⟨lam, φ, hlam_pos, hlam_anti, hlam_sum, ?_, ?_, fun j k ↦ ?_,
    fun k x hx ↦ ?_, fun x hx y hy ↦ ?_, fun x hx y hy ↦ ?_, ?_⟩
  · rw [hlam_tsum]
    exact integral_comap_subtype_Icc_eq_intervalIntegral hab.le fun x ↦ hK x x
  · rw [hhs]
    have h1 : ∀ x : Set.Icc a b, (∫ y : Set.Icc a b, K (x, y) ^ 2 ∂μ) =
        ∫ y in a..b, K' x y ^ 2 := fun x ↦
      integral_comap_subtype_Icc_eq_intervalIntegral hab.le fun y ↦ by rw [hK x y]
    exact integral_comap_subtype_Icc_eq_intervalIntegral hab.le (fun x ↦ h1 x)
  · rw [← hψ_orth j k]
    exact (integral_comap_subtype_Icc_eq_intervalIntegral hab.le fun x ↦ by
      simp only [φ, extendIccContinuous_apply]).symm
  · have h2 := hψ_eig k ⟨x, hx⟩
    rw [← extendIccContinuous_apply hab (ψ k) ⟨x, hx⟩] at h2
    rw [← h2]
    exact (integral_comap_subtype_Icc_eq_intervalIntegral hab.le fun y ↦ by
      simp only [φ, extendIccContinuous_apply, hK ⟨x, hx⟩ y]).symm
  · rw [← hK ⟨x, hx⟩ ⟨y, hy⟩]
    exact (hhasSum ⟨x, hx⟩ ⟨y, hy⟩).congr_fun fun k ↦ by
      simp only [φ, extendIccContinuous_apply_of_mem hab _ hx,
        extendIccContinuous_apply_of_mem hab _ hy]
  · exact (habs_summ ⟨x, hx⟩ ⟨y, hy⟩).congr fun k ↦ by
      simp only [φ, extendIccContinuous_apply_of_mem hab _ hx,
        extendIccContinuous_apply_of_mem hab _ hy]
  · rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    filter_upwards [(Metric.tendstoUniformly_iff.1 hunif) ε hε] with N hN p hp
    have h1 := hN (⟨p.1, hp.1⟩, ⟨p.2, hp.2⟩)
    simpa only [φ, extendIccContinuous_apply_of_mem hab _ hp.1,
      extendIccContinuous_apply_of_mem hab _ hp.2, hK ⟨p.1, hp.1⟩ ⟨p.2, hp.2⟩] using h1

end MercerExpansionIcc

section UnitIntervalExpansionWitnesses

/-- **Positive witness on `Set.Icc (0 : ℝ) 1`**: the constant kernel `K ≡ 1` admits a countable
positive Mercer eigenfunction expansion with `∑' i, lam i = 1`, `∑' i, lam i ^ 2 = 1`, and
pointwise convergence on `[0, 1] × [0, 1]`. -/
private theorem mercerExpansion_const_one_witness_Icc_zero_one :
    ∃ (ι : Type) (_ : Countable ι) (_ : DecidableEq ι) (lam : ι → ℝ)
      (φ : ι → C(ℝ, ℝ)),
      (∀ i, 0 < lam i) ∧
      (∑' i, lam i = 1) ∧
      (∑' i, lam i ^ 2 = 1) ∧
      (∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ Set.Icc (0 : ℝ) 1,
        HasSum (fun i ↦ lam i * φ i x * φ i y) 1) := by
  let K : C(Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1, ℝ) := ContinuousMap.const _ 1
  have hpsd : ∀ (n : ℕ) (x : Fin n → Set.Icc (0 : ℝ) 1),
      (Matrix.of fun i j ↦ K (x i, x j)).PosSemidef := fun n x ↦ by
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (by ext i j; simp [K]) fun c ↦ ?_
    have hsq : star c ⬝ᵥ ((Matrix.of fun i j ↦ K (x i, x j)) *ᵥ c) = (∑ i, c i) ^ 2 := by
      simp only [K, ContinuousMap.const_apply, dotProduct, Matrix.mulVec, Matrix.of_apply,
        Pi.star_apply, RCLike.star_def, RCLike.conj_to_real, one_mul, ← Finset.sum_mul, sq]
    rw [hsq]; exact sq_nonneg _
  obtain ⟨ι, hι_count, hι_dec, lam, φ, hlam_pos, _, hlam_tsum, hhs, _, _, hhasSum, _, _⟩ :=
    exists_mercerExpansion_Icc zero_lt_one hpsd (K' := fun _ _ ↦ (1 : ℝ)) (fun _ _ ↦ rfl)
  simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one, one_pow]
    at hlam_tsum hhs
  exact ⟨ι, hι_count, hι_dec, lam, φ, hlam_pos, hlam_tsum, hhs, hhasSum⟩

/-- **Negative witness on `Set.Icc (0 : ℝ) 1`**: the constant negative kernel `K ≡ -1` admits no
positive-eigenvalue Mercer expansion on `[0, 1]`. -/
theorem not_exists_mercerExpansion_const_neg_one_Icc_zero_one.{u} :
    ¬ ∃ (ι : Type u) (lam : ι → ℝ) (φ : ι → C(ℝ, ℝ)),
      (∀ i, 0 < lam i) ∧
      ∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ Set.Icc (0 : ℝ) 1,
        HasSum (fun i ↦ lam i * φ i x * φ i y) (-1) := by
  rintro ⟨ι, lam, φ, hlam_pos, hhasSum⟩
  have h00 := hhasSum 0 ⟨le_rfl, zero_le_one⟩ 0 ⟨le_rfl, zero_le_one⟩
  have hnn : 0 ≤ (-1 : ℝ) := by
    rw [← h00.tsum_eq]
    exact tsum_nonneg fun i ↦ by
      rw [mul_assoc]; exact mul_nonneg (hlam_pos i).le (mul_self_nonneg _)
  linarith

end UnitIntervalExpansionWitnesses

end MeasureTheory

end
