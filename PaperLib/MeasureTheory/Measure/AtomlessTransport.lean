module

public import PaperLib.MeasureTheory.Measure.Atomless
public import Mathlib.Probability.ProductMeasure
public import TauCeti.Probability.Quantile

import TauCeti.MeasureTheory.Measure.AtomlessStandardBorel.Transport

/-!
# Transport from Arbitrary Atomless Probability Spaces

Every atomless probability space $(\Omega, \mathcal{F}, P)$ (with no topological, countability, or
standard Borel assumptions on $(\Omega, \mathcal{F})$) admits a measurable map to any standard
Borel probability space $(Y, \mathcal{G}, \nu)$ pushing $P$ forward to $\nu$.

The construction factors through Cantor space $\{0, 1\}^{\mathbb{N}}$ (`ℕ → Bool`) equipped with
the fair-coin product measure: Sierpiński's continuum-range theorem
(`MeasureTheory.IsAtomless.exists_subset_measure_eq`) recursively splits $\Omega$ into nested
dyadic measurable partitions of measure $2^{-n}$, whose binary bit-indicator map
$\varphi : \Omega \to (\mathbb{N} \to \mathrm{Bool})$ pushes $P$ forward to the fair-coin product
measure $\mu_{\mathrm{coin}}$ (proved via cylinder-rectangle uniqueness `Measure.eq_infinitePi`).
Since $\mathbb{N} \to \mathrm{Bool}$ is standard Borel and $\mu_{\mathrm{coin}}$ vanishes on
singletons (`NullSingletonClass`), composing $\varphi$ with `TauCeti`'s standard Borel transport
theorem (`MeasureTheory.Measure.exists_measurePreserving_of_nullSingleton`) yields the general
transport theorem on arbitrary atomless spaces.

From this we derive equal-mass finite-measure transport, pushforward law realization, uniform
$(0, 1)$ random variables, Föllmer–Schied's quantile randomization (Lemma A.28) expressing any
real random variable $Z$ as $F_Z^{-1}(U)$ almost surely for a uniform $U \in (0, 1)$, and
non-vacuity and sharpness witnesses showing that atomlessness cannot be omitted.

## Main declarations

- `MeasureTheory.fairCoinBit`, `MeasureTheory.fairCoinMeasure`: the fair Bernoulli bit measure on
  `Bool` and the fair-coin product probability measure on `ℕ → Bool`.
- `MeasureTheory.instIsProbabilityMeasureFairCoinMeasure`,
  `MeasureTheory.instNullSingletonClassFairCoinMeasure`,
  `MeasureTheory.instIsAtomlessFairCoinMeasure`:
  probability, null-singleton, and atomlessness instances for `fairCoinMeasure`.
- `MeasureTheory.IsAtomless.exists_measurePreserving_fairCoin`: every atomless probability space
  admits a measure-preserving map onto `(ℕ → Bool, fairCoinMeasure)`.
- `MeasureTheory.IsAtomless.exists_measurePreserving`: general transport from any atomless
  probability space `(Ω, P)` to any standard Borel probability space `(Y, ν)`.
- `MeasureTheory.IsAtomless.exists_measurePreserving_of_measure_univ_eq`: finite-measure equal-mass
  transport when `[Nonempty Y]`.
- `MeasureTheory.IsAtomless.exists_measurable_map_eq`: pushforward-law realization.
- `MeasureTheory.IsAtomless.exists_uniform_Ioo`: existence of a `Uniform(0, 1)` random variable.
- `MeasureTheory.IsAtomless.exists_uniform_quantile_ae_eq`: Föllmer–Schied Lemma A.28 (quantile
  representation `Z =ᵐ[P] (P.map Z).quantile ∘ U` for a uniform `U` on `(0, 1)`).
- `MeasureTheory.exists_atomless_and_measurePreserving_real`,
  `MeasureTheory.not_exists_measurePreserving_dirac_fairCoinBit`,
  `MeasureTheory.not_exists_measurePreserving_dirac_fairCoin`,
  `MeasureTheory.exists_probabilityMeasure_not_measurePreserving_real`: positive `[Nontrivial]` and
  sharp negative witnesses.

## References

* Yuetian Luo, Rina Foygel Barber, *Is Algorithmic Stability Testable? A Unified Framework under
  Computational Constraints*, arXiv:2405.15107 (2024) (source licensed under CC BY 4.0).
-/

public section

open Set Filter Function ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace MeasureTheory

section FairCoin

/-- The fair Bernoulli probability measure $\frac{1}{2}\delta_{\mathrm{false}} +
\frac{1}{2}\delta_{\mathrm{true}}$ on `Bool`. -/
noncomputable def fairCoinBit : Measure Bool :=
  (2 : ℝ≥0∞)⁻¹ • Measure.dirac false + (2 : ℝ≥0∞)⁻¹ • Measure.dirac true

/-- Defining formula for `MeasureTheory.fairCoinBit`. -/
theorem fairCoinBit_def :
    fairCoinBit = (2 : ℝ≥0∞)⁻¹ • Measure.dirac false + (2 : ℝ≥0∞)⁻¹ • Measure.dirac true := (rfl)

/-- `fairCoinBit` is a probability measure on `Bool`. -/
instance instIsProbabilityMeasureFairCoinBit : IsProbabilityMeasure fairCoinBit where
  measure_univ := by
    rw [fairCoinBit_def, add_apply, smul_apply, smul_apply,
      Measure.dirac_apply_of_mem (mem_univ _), Measure.dirac_apply_of_mem (mem_univ _)]
    simp [ENNReal.inv_two_add_inv_two]

/-- Every singleton in `Bool` has `fairCoinBit` mass `2⁻¹`. -/
@[simp, grind =]
theorem fairCoinBit_singleton (b : Bool) : fairCoinBit {b} = (2 : ℝ≥0∞)⁻¹ := by
  rw [fairCoinBit_def, add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul]
  cases b <;> simp

/-- The fair-coin product probability measure on Cantor space `ℕ → Bool`. -/
noncomputable def fairCoinMeasure : Measure (ℕ → Bool) :=
  Measure.infinitePi fun _ : ℕ ↦ fairCoinBit

/-- Defining formula for `MeasureTheory.fairCoinMeasure`. -/
theorem fairCoinMeasure_def :
    fairCoinMeasure = Measure.infinitePi fun _ : ℕ ↦ fairCoinBit := (rfl)

/-- `fairCoinMeasure` is a probability measure on `ℕ → Bool`. -/
instance instIsProbabilityMeasureFairCoinMeasure : IsProbabilityMeasure fairCoinMeasure := by
  rw [fairCoinMeasure_def]; infer_instance

/-- Evaluation of `fairCoinMeasure` on finite cylinder rectangles. -/
@[simp, grind =]
theorem fairCoinMeasure_pi (s : Finset ℕ) (t : ℕ → Set Bool) :
    fairCoinMeasure ((s : Set ℕ).pi t) = ∏ i ∈ s, fairCoinBit (t i) := by
  rw [fairCoinMeasure_def, Measure.infinitePi_pi _ fun _ _ ↦ MeasurableSet.of_discrete]

/-- Every singleton in `ℕ → Bool` has `fairCoinMeasure` zero. -/
instance instNullSingletonClassFairCoinMeasure : NullSingletonClass fairCoinMeasure where
  measure_singleton x := by
    have htend : Tendsto (fun m : ℕ ↦ ((2 : ℝ≥0∞)⁻¹) ^ m) atTop (𝓝 0) :=
      ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (r := (2 : ℝ≥0∞)⁻¹) (by norm_num)
    refine le_antisymm ?_ bot_le
    refine le_of_tendsto_of_tendsto' tendsto_const_nhds htend fun m ↦ ?_
    have hsub : {x} ⊆ (Finset.range m : Set ℕ).pi (fun k ↦ ({x k} : Set Bool)) := by
      intro f hf k _
      rw [mem_singleton_iff] at hf
      simp [hf]
    have hmeas : fairCoinMeasure ((Finset.range m : Set ℕ).pi (fun k ↦ ({x k} : Set Bool))) =
        ((2 : ℝ≥0∞)⁻¹) ^ m := by
      rw [fairCoinMeasure_pi]
      simp [Finset.prod_const]
    exact hmeas ▸ measure_mono hsub

/-- `fairCoinMeasure` on Cantor space `ℕ → Bool` is atomless. -/
instance instIsAtomlessFairCoinMeasure : IsAtomless fairCoinMeasure :=
  isAtomless_iff_nullSingletonClass.mpr inferInstance

end FairCoin

section DyadicTree

private lemma two_mul_add_bit_lt {n k : ℕ} (hk : k < 2 ^ n) (b : Bool) :
    2 * k + b.toNat < 2 ^ (n + 1) := by
  rw [pow_succ]
  cases b <;> dsimp [Bool.toNat] <;> omega

private lemma div_two_lt_pow {n j : ℕ} (hj : j < 2 ^ (n + 1)) : j / 2 < 2 ^ n := by
  rw [pow_succ] at hj
  omega

private structure DyadicLevel {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (n : ℕ) where
  cell : Fin (2 ^ n) → Set Ω
  meas : ∀ k, MeasurableSet (cell k)
  disj : Pairwise (Disjoint on cell)
  union_eq : (⋃ k, cell k) = univ
  mass : ∀ k, P (cell k) = ((2 : ℝ≥0∞) ^ n)⁻¹

private lemma exists_dyadicLevel_succ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsAtomless P] [IsProbabilityMeasure P] {n : ℕ} (L : DyadicLevel P n) :
    ∃ L' : DyadicLevel P (n + 1), ∀ (k : Fin (2 ^ n)) (b : Bool),
      L'.cell ⟨2 * k.val + b.toNat, two_mul_add_bit_lt k.isLt b⟩ ⊆ L.cell k := by
  classical
  have hhalf : ∀ k : Fin (2 ^ n), ((2 : ℝ≥0∞) ^ (n + 1))⁻¹ ≤ P (L.cell k) := fun k ↦ by
    rw [L.mass k, pow_succ]
    refine ENNReal.inv_le_inv.mpr ?_
    calc (2 : ℝ≥0∞) ^ n = (2 : ℝ≥0∞) ^ n * 1 := (mul_one _).symm
      _ ≤ (2 : ℝ≥0∞) ^ n * 2 := by gcongr; norm_num
  choose left hleft_meas hleft_sub hleft_mass using
    fun k : Fin (2 ^ n) ↦ IsAtomless.exists_subset_measure_eq (L.meas k) (hhalf k)
  let right : Fin (2 ^ n) → Set Ω := fun k ↦ L.cell k \ left k
  have hright_meas : ∀ k, MeasurableSet (right k) := fun k ↦ (L.meas k).diff (hleft_meas k)
  have hright_mass : ∀ k, P (right k) = ((2 : ℝ≥0∞) ^ (n + 1))⁻¹ := fun k ↦ by
    have hfin : P (left k) ≠ ∞ := (measure_lt_top P (left k)).ne
    rw [measure_sdiff (hleft_sub k) (hleft_meas k).nullMeasurableSet hfin, L.mass k, hleft_mass k]
    rw [pow_succ, ENNReal.mul_inv (Or.inl (pow_ne_zero n two_ne_zero))
      (Or.inl (ENNReal.pow_ne_top ENNReal.ofNat_ne_top))]
    have h2 : ((2 : ℝ≥0∞) ^ n)⁻¹ =
        ((2 : ℝ≥0∞) ^ n)⁻¹ * (2 : ℝ≥0∞)⁻¹ + ((2 : ℝ≥0∞) ^ n)⁻¹ * (2 : ℝ≥0∞)⁻¹ := by
      rw [← mul_add, ENNReal.inv_two_add_inv_two, mul_one]
    conv_lhs => enter [1]; rw [h2]
    exact ENNReal.add_sub_cancel_right (by simp [ENNReal.mul_eq_top])
  let cell' : Fin (2 ^ (n + 1)) → Set Ω := fun j ↦
    if hj : j.val % 2 = 0 then left ⟨j.val / 2, div_two_lt_pow j.isLt⟩
    else right ⟨j.val / 2, div_two_lt_pow j.isLt⟩
  have hcell'_even : ∀ k : Fin (2 ^ n),
      cell' ⟨2 * k.val, two_mul_add_bit_lt k.isLt false⟩ = left k := fun k ↦ by
    have hk2 :
        (⟨(2 * k.val) / 2, div_two_lt_pow (two_mul_add_bit_lt k.isLt false)⟩ : Fin (2 ^ n)) = k :=
      Fin.ext (by dsimp; omega)
    simp only [cell', Nat.mul_mod_right, ↓reduceDIte, hk2]
  have hcell'_odd : ∀ k : Fin (2 ^ n),
      cell' ⟨2 * k.val + 1, two_mul_add_bit_lt k.isLt true⟩ = right k := fun k ↦ by
    have hmod : (2 * k.val + 1) % 2 ≠ 0 := by omega
    have hk2 : (⟨(2 * k.val + 1) / 2, div_two_lt_pow (two_mul_add_bit_lt k.isLt true)⟩ :
        Fin (2 ^ n)) = k := Fin.ext (by dsimp; omega)
    simp only [cell', hmod, ↓reduceDIte, hk2]
  refine ⟨⟨cell', ?_, ?_, ?_, ?_⟩, fun k b ↦ ?_⟩
  · intro j; by_cases hj : j.val % 2 = 0 <;> simp [cell', hj, hleft_meas, hright_meas]
  · intro j₁ j₂ hne
    change Disjoint (cell' j₁) (cell' j₂)
    have hsub : ∀ j : Fin (2 ^ (n + 1)),
        cell' j ⊆ L.cell ⟨j.val / 2, div_two_lt_pow j.isLt⟩ := fun j ↦ by
      by_cases hj : j.val % 2 = 0
      · simp [cell', hj, hleft_sub]
      · simp [cell', hj, right, sdiff_subset]
    by_cases hdiv : j₁.val / 2 = j₂.val / 2
    · have hmod : j₁.val % 2 ≠ j₂.val % 2 := fun hm ↦ hne (Fin.ext (by omega))
      have hk : (⟨j₁.val / 2, div_two_lt_pow j₁.isLt⟩ : Fin (2 ^ n)) =
          ⟨j₂.val / 2, div_two_lt_pow j₂.isLt⟩ := Fin.ext hdiv
      by_cases hj₁ : j₁.val % 2 = 0
      · have hj₂ : j₂.val % 2 ≠ 0 := by omega
        simp only [cell', hj₁, hj₂, ↓reduceDIte, hk]
        exact disjoint_sdiff_right
      · have hj₂ : j₂.val % 2 = 0 := by omega
        simp only [cell', hj₁, hj₂, ↓reduceDIte, hk]
        exact disjoint_sdiff_left
    · exact (L.disj (Fin.ne_of_val_ne hdiv)).mono (hsub j₁) (hsub j₂)
  · rw [← L.union_eq]
    refine Subset.antisymm
      (iUnion_subset fun j ↦ subset_iUnion_of_subset ⟨j.val / 2, div_two_lt_pow j.isLt⟩ ?_)
      (iUnion_subset fun k ↦ ?_)
    · by_cases hj : j.val % 2 = 0
      · simp [cell', hj, hleft_sub]
      · simp [cell', hj, right, sdiff_subset]
    · have hu : L.cell k = left k ∪ right k := (union_sdiff_cancel (hleft_sub k)).symm
      rw [hu, ← hcell'_even k, ← hcell'_odd k]
      exact union_subset (subset_iUnion cell' ⟨2 * k.val, two_mul_add_bit_lt k.isLt false⟩)
        (subset_iUnion cell' ⟨2 * k.val + 1, two_mul_add_bit_lt k.isLt true⟩)
  · intro j; by_cases hj : j.val % 2 = 0 <;> simp [cell', hj, hleft_mass, hright_mass]
  · cases b
    · simpa [Bool.toNat, hcell'_even k] using hleft_sub k
    · simp [Bool.toNat, hcell'_odd k, right]

private noncomputable def dyadicTower {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsAtomless P] [IsProbabilityMeasure P] : ∀ n : ℕ, DyadicLevel P n
  | 0 =>
    { cell := fun _ ↦ univ
      meas := fun _ ↦ MeasurableSet.univ
      disj := fun _ _ hij ↦ by exfalso; apply hij; ext; omega
      union_eq := by
        ext ω; simp only [mem_iUnion, mem_univ, iff_true]; exact ⟨⟨0, by simp⟩, trivial⟩
      mass := fun _ ↦ by simp }
  | n + 1 => Classical.choose (exists_dyadicLevel_succ P (dyadicTower P n))

private lemma dyadicTower_succ_sub {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsAtomless P] [IsProbabilityMeasure P] (n : ℕ) (k : Fin (2 ^ n)) (b : Bool) :
    (dyadicTower P (n + 1)).cell ⟨2 * k.val + b.toNat, two_mul_add_bit_lt k.isLt b⟩ ⊆
      (dyadicTower P n).cell k :=
  (Classical.choose_spec (exists_dyadicLevel_succ P (dyadicTower P n))) k b

private lemma dyadicTower_unique_cell {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsAtomless P] [IsProbabilityMeasure P] {n : ℕ} {ω : Ω} :
    ∃! k : Fin (2 ^ n), ω ∈ (dyadicTower P n).cell k := by
  have hmem : ω ∈ ⋃ k, (dyadicTower P n).cell k := by rw [(dyadicTower P n).union_eq]; trivial
  obtain ⟨k, hk⟩ := mem_iUnion.mp hmem
  refine ⟨k, hk, fun j hj ↦ ?_⟩
  by_contra hne
  exact Set.disjoint_left.mp ((dyadicTower P n).disj hne) hj hk

private noncomputable def dyadicIdx {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsAtomless P] [IsProbabilityMeasure P] (n : ℕ) (ω : Ω) : Fin (2 ^ n) :=
  Classical.choose (dyadicTower_unique_cell P (n := n) (ω := ω))

private lemma mem_dyadicIdx {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsAtomless P] [IsProbabilityMeasure P] (n : ℕ) (ω : Ω) :
    ω ∈ (dyadicTower P n).cell (dyadicIdx P n ω) :=
  (Classical.choose_spec (dyadicTower_unique_cell P (n := n) (ω := ω))).1

private lemma eq_dyadicIdx_of_mem {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsAtomless P] [IsProbabilityMeasure P] {n : ℕ} {ω : Ω} {k : Fin (2 ^ n)}
    (hk : ω ∈ (dyadicTower P n).cell k) : k = dyadicIdx P n ω :=
  (Classical.choose_spec (dyadicTower_unique_cell P (n := n) (ω := ω))).2 k hk

private lemma dyadicIdx_succ_div_two {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsAtomless P] [IsProbabilityMeasure P] (n : ℕ) (ω : Ω) :
    (dyadicIdx P (n + 1) ω).val / 2 = (dyadicIdx P n ω).val := by
  let j := dyadicIdx P (n + 1) ω
  have hj : ω ∈ (dyadicTower P (n + 1)).cell j := mem_dyadicIdx P (n + 1) ω
  let k : Fin (2 ^ n) := ⟨j.val / 2, div_two_lt_pow j.isLt⟩
  have hjk : (dyadicTower P (n + 1)).cell j ⊆ (dyadicTower P n).cell k := by
    rcases Nat.mod_two_eq_zero_or_one j.val with hm | hm
    · have hj' : j = ⟨2 * k.val + (false : Bool).toNat, two_mul_add_bit_lt k.isLt false⟩ :=
        Fin.ext (by simp [k]; omega)
      simpa only [hj'] using dyadicTower_succ_sub P n k false
    · have hj' : j = ⟨2 * k.val + (true : Bool).toNat, two_mul_add_bit_lt k.isLt true⟩ :=
        Fin.ext (by simp [k]; omega)
      simpa only [hj'] using dyadicTower_succ_sub P n k true
  have hkeq : k = dyadicIdx P n ω := eq_dyadicIdx_of_mem P (hjk hj)
  exact congrArg Fin.val hkeq

private noncomputable def dyadicBranchBit {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsAtomless P] [IsProbabilityMeasure P] (n : ℕ) (ω : Ω) : Bool :=
  decide ((dyadicIdx P (n + 1) ω).val % 2 = 1)

private noncomputable def dyadicTreeMap {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsAtomless P] [IsProbabilityMeasure P] (ω : Ω) (n : ℕ) : Bool :=
  dyadicBranchBit P n ω

private lemma dyadicBranchBit_eq_true_iff {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsAtomless P] [IsProbabilityMeasure P] (n : ℕ) (ω : Ω) :
    dyadicBranchBit P n ω = true ↔
      ω ∈ ⋃ k : Fin (2 ^ n), (dyadicTower P (n + 1)).cell
        ⟨2 * k.val + 1, two_mul_add_bit_lt k.isLt true⟩ := by
  simp only [dyadicBranchBit, decide_eq_true_eq, mem_iUnion]
  constructor
  · intro hmod
    have hdiv := dyadicIdx_succ_div_two P n ω
    refine ⟨dyadicIdx P n ω, ?_⟩
    have hj : (⟨2 * (dyadicIdx P n ω).val + 1, two_mul_add_bit_lt (dyadicIdx P n ω).isLt true⟩ :
        Fin (2 ^ (n + 1))) = dyadicIdx P (n + 1) ω := Fin.ext (by dsimp; omega)
    rw [hj]
    exact mem_dyadicIdx P (n + 1) ω
  · rintro ⟨k, hk⟩
    have hk_eq := (eq_dyadicIdx_of_mem P hk).symm
    have hkval : (dyadicIdx P (n + 1) ω).val = 2 * k.val + 1 := congrArg Fin.val hk_eq
    omega

private lemma measurable_dyadicTreeMap {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsAtomless P] [IsProbabilityMeasure P] : Measurable (dyadicTreeMap P) := by
  refine measurable_pi_iff.mpr fun n ↦ ?_
  have htrue : (fun ω ↦ dyadicTreeMap P ω n) ⁻¹' {true} =
      ⋃ k : Fin (2 ^ n), (dyadicTower P (n + 1)).cell
        ⟨2 * k.val + 1, two_mul_add_bit_lt k.isLt true⟩ := by
    ext ω; exact dyadicBranchBit_eq_true_iff P n ω
  have hfalse : (fun ω ↦ dyadicTreeMap P ω n) ⁻¹' {false} =
      ((fun ω ↦ dyadicTreeMap P ω n) ⁻¹' {true})ᶜ := by
    ext ω; simp [dyadicTreeMap]
  have hm_true : MeasurableSet ((fun ω ↦ dyadicTreeMap P ω n) ⁻¹' {true}) := by
    rw [htrue]
    exact MeasurableSet.iUnion fun k ↦ (dyadicTower P (n + 1)).meas _
  intro s _
  have hs : s = ∅ ∨ s = {false} ∨ s = {true} ∨ s = univ := by
    by_cases hf : false ∈ s <;> by_cases ht : true ∈ s
    · right; right; right; ext b; cases b <;> simp [hf, ht]
    · right; left; ext b; cases b <;> simp [hf, ht]
    · right; right; left; ext b; cases b <;> simp [hf, ht]
    · left; ext b; cases b <;> simp [hf, ht]
  rcases hs with rfl | rfl | rfl | rfl
  · simp
  · rw [hfalse]; exact hm_true.compl
  · exact hm_true
  · simp only [preimage_univ, MeasurableSet.univ]

private lemma dyadicTreeMap_preimage_pi_range {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsAtomless P] [IsProbabilityMeasure P] (m : ℕ) (x : Fin m → Bool) :
    ∃ k : Fin (2 ^ m),
      dyadicTreeMap P ⁻¹' ((Finset.range m : Set ℕ).pi
        (fun i ↦ if hi : i < m then {x ⟨i, hi⟩} else univ)) =
        (dyadicTower P m).cell k := by
  induction m with
  | zero =>
    refine ⟨⟨0, by simp⟩, ?_⟩
    ext ω
    simp [dyadicTower]
  | succ m ih =>
    obtain ⟨k, hk⟩ := ih (fun i ↦ x ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
    let b : Bool := x ⟨m, Nat.lt_succ_self m⟩
    refine ⟨⟨2 * k.val + b.toNat, two_mul_add_bit_lt k.isLt b⟩, ?_⟩
    ext ω
    have hsplit : (dyadicTreeMap P ω) ∈
          (Finset.range (m + 1) : Set ℕ).pi
            (fun i ↦ if hi : i < m + 1 then {x ⟨i, hi⟩} else univ) ↔
        (dyadicTreeMap P ω ∈ (Finset.range m : Set ℕ).pi
          (fun i ↦ if hi : i < m then {x ⟨i, Nat.lt_succ_of_lt hi⟩} else univ)) ∧
        dyadicBranchBit P m ω = b := by
      simp only [Set.mem_pi, Finset.mem_coe, Finset.mem_range, mem_dite_univ_right]
      constructor
      · intro h
        refine ⟨fun i hi _ ↦ ?_, ?_⟩
        · have := h i (Nat.lt_succ_of_lt hi) (Nat.lt_succ_of_lt hi)
          simpa using this
        · have := h m (Nat.lt_succ_self m) (Nat.lt_succ_self m)
          simpa [b, dyadicTreeMap] using this
      · rintro ⟨h1, h2⟩ i hi _
        rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi' | rfl
        · simpa using h1 i hi' hi'
        · simpa [b, dyadicTreeMap] using h2
    rw [mem_preimage, hsplit]
    have hkmem : (dyadicTreeMap P ω ∈ (Finset.range m : Set ℕ).pi
        (fun i ↦ if hi : i < m then {x ⟨i, Nat.lt_succ_of_lt hi⟩} else univ)) ↔
        ω ∈ (dyadicTower P m).cell k := by
      rw [← mem_preimage, hk]
    rw [hkmem]
    constructor
    · rintro ⟨hωk, hbm⟩
      have hkeq : k = dyadicIdx P m ω := eq_dyadicIdx_of_mem P hωk
      have hdiv := dyadicIdx_succ_div_two P m ω
      have hmod : (dyadicIdx P (m + 1) ω).val % 2 = b.toNat := by
        cases hb : b
        · rw [hb] at hbm
          have hbm' : decide ((dyadicIdx P (m + 1) ω).val % 2 = 1) = false := hbm
          have hne : (dyadicIdx P (m + 1) ω).val % 2 ≠ 1 := decide_eq_false_iff_not.mp hbm'
          change (dyadicIdx P (m + 1) ω).val % 2 = 0
          omega
        · rw [hb] at hbm
          have hbm' : decide ((dyadicIdx P (m + 1) ω).val % 2 = 1) = true := hbm
          exact decide_eq_true_eq.mp hbm'
      have hj : (⟨2 * k.val + b.toNat, two_mul_add_bit_lt k.isLt b⟩ :
          Fin (2 ^ (m + 1))) = dyadicIdx P (m + 1) ω := Fin.ext (by
        have hkval : k.val = (dyadicIdx P m ω).val := congrArg Fin.val hkeq
        dsimp
        omega)
      rw [hj]
      exact mem_dyadicIdx P (m + 1) ω
    · intro hω
      refine ⟨dyadicTower_succ_sub P m k b hω, ?_⟩
      have hjeq : (⟨2 * k.val + b.toNat, two_mul_add_bit_lt k.isLt b⟩ : Fin (2 ^ (m + 1))) =
          dyadicIdx P (m + 1) ω := eq_dyadicIdx_of_mem P hω
      have hjeq_val : 2 * k.val + b.toNat = (dyadicIdx P (m + 1) ω).val := congrArg Fin.val hjeq
      cases hb : b
      · rw [hb] at hjeq_val
        have h0 : (dyadicIdx P (m + 1) ω).val % 2 = 0 := by
          dsimp [Bool.toNat] at hjeq_val; omega
        change decide ((dyadicIdx P (m + 1) ω).val % 2 = 1) = false
        simp [h0]
      · rw [hb] at hjeq_val
        have h1 : (dyadicIdx P (m + 1) ω).val % 2 = 1 := by
          dsimp [Bool.toNat] at hjeq_val; omega
        change decide ((dyadicIdx P (m + 1) ω).val % 2 = 1) = true
        simp [h1]

private lemma measurePreserving_dyadicTreeMap {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsAtomless P] [IsProbabilityMeasure P] :
    MeasurePreserving (dyadicTreeMap P) P fairCoinMeasure := by
  refine ⟨measurable_dyadicTreeMap P, ?_⟩
  rw [fairCoinMeasure_def]
  refine Measure.eq_infinitePi _ fun s t ht ↦ ?_
  classical
  let m : ℕ := s.sup id + 1
  have hs_sub : ∀ i ∈ s, i < m := fun i hi ↦ Nat.lt_succ_of_le (Finset.le_sup (f := id) hi)
  have hpi_eq : (s : Set ℕ).pi t =
      (Finset.range m : Set ℕ).pi (fun i ↦ if i ∈ s then t i else univ) := by
    ext f
    simp only [Set.mem_pi, Finset.mem_coe, Finset.mem_range]
    refine ⟨fun h i _ ↦ by split_ifs with his; exacts [h i his, trivial], fun h i his ↦ ?_⟩
    have := h i (hs_sub i his)
    simpa [his] using this
  let u : ℕ → Set Bool := fun i ↦ if i ∈ s then t i else univ
  have hprod_eq : ∏ i ∈ s, fairCoinBit (t i) = ∏ i ∈ Finset.range m, fairCoinBit (u i) := by
    have hsub : s ⊆ Finset.range m := fun i hi ↦ Finset.mem_range.mpr (hs_sub i hi)
    rw [← Finset.prod_subset hsub]
    · exact Finset.prod_congr rfl fun i hi ↦ by simp [u, hi]
    · intro i _ his
      have huniv : u i = univ := ite_eq_right_iff.mpr fun h ↦ (his h).elim
      rw [huniv]
      exact measure_univ
  rw [Measure.map_apply (measurable_dyadicTreeMap P)
      (MeasurableSet.pi s.countable_toSet fun i hi ↦ ht i hi), hpi_eq, hprod_eq]
  let S : Finset (Fin m → Bool) := Finset.univ.filter fun x ↦ ∀ i : Fin m, x i ∈ u i.val
  have hU_eq : (Finset.range m : Set ℕ).pi u =
      ⋃ x ∈ S, (Finset.range m : Set ℕ).pi
        (fun i ↦ if hi : i < m then {x ⟨i, hi⟩} else univ) := by
    ext f
    simp only [Set.mem_pi, Finset.mem_coe, Finset.mem_range, mem_iUnion, S, Finset.mem_filter,
      Finset.mem_univ, true_and, mem_dite_univ_right]
    constructor
    · intro hf
      refine ⟨fun i ↦ f i.val, fun i ↦ hf i.val i.isLt, fun i hi _ ↦ by simp⟩
    · rintro ⟨x, hx, hfx⟩ i hi
      have hxi : f i = x ⟨i, hi⟩ := hfx i hi hi
      rw [hxi]; exact hx ⟨i, hi⟩
  have hdisj : (S : Set (Fin m → Bool)).PairwiseDisjoint
      (fun x ↦ dyadicTreeMap P ⁻¹' ((Finset.range m : Set ℕ).pi
        (fun i ↦ if hi : i < m then {x ⟨i, hi⟩} else univ))) := by
    intro x _ y _ hxy
    rw [Function.onFun, Set.disjoint_left]
    intro ω hx hy
    apply hxy
    ext ⟨i, hi⟩
    have hx' : dyadicTreeMap P ω i = x ⟨i, hi⟩ := by
      have := hx i (by simp [hi]); simpa [hi] using this
    have hy' : dyadicTreeMap P ω i = y ⟨i, hi⟩ := by
      have := hy i (by simp [hi]); simpa [hi] using this
    exact hx'.symm.trans hy'
  rw [hU_eq, preimage_iUnion₂, measure_biUnion_finset hdisj (fun x _ ↦ ?_)]
  swap
  · obtain ⟨k, hk⟩ := dyadicTreeMap_preimage_pi_range P m x
    rw [hk]; exact (dyadicTower P m).meas k
  have hterm : ∀ x ∈ S, P (dyadicTreeMap P ⁻¹' ((Finset.range m : Set ℕ).pi
      (fun i ↦ if hi : i < m then {x ⟨i, hi⟩} else univ))) =
      ∏ i : Fin m, fairCoinBit {x i} := fun x _ ↦ by
    obtain ⟨k, hk⟩ := dyadicTreeMap_preimage_pi_range P m x
    rw [hk, (dyadicTower P m).mass k]
    simp [fairCoinBit_singleton, Finset.prod_const, ENNReal.inv_pow]
  rw [Finset.sum_congr rfl hterm]
  have hprod_fin : ∏ i ∈ Finset.range m, fairCoinBit (u i) =
      ∏ i : Fin m, fairCoinBit (u i.val) := by
    rw [← Fin.prod_univ_eq_prod_range (fun i ↦ fairCoinBit (u i))]
  rw [hprod_fin]
  have hbit_sum : ∀ i : Fin m, fairCoinBit (u i.val) =
      ∑ b : Bool, if b ∈ u i.val then fairCoinBit {b} else 0 := fun i ↦ by
    have hsplit : u i.val =
        ⋃ b ∈ Finset.univ.filter (fun b : Bool ↦ b ∈ u i.val), ({b} : Set Bool) := by
      ext b; simp
    conv_lhs => rw [hsplit]
    rw [measure_biUnion_finset (fun b₁ _ b₂ _ hb ↦ by simp [hb])
      (fun b _ ↦ measurableSet_singleton b)]
    rw [Finset.sum_filter]
  simp_rw [hbit_sum]
  rw [Fintype.prod_sum]
  calc ∑ x ∈ S, ∏ i, fairCoinBit {x i}
      = ∑ x ∈ S, ∏ i, (if x i ∈ u i.val then fairCoinBit {x i} else 0) := by
        refine Finset.sum_congr rfl fun x hx ↦ Finset.prod_congr rfl fun i _ ↦ ?_
        rw [Finset.mem_filter] at hx
        simp [hx.2 i]
    _ = ∑ x : Fin m → Bool, ∏ i, (if x i ∈ u i.val then fairCoinBit {x i} else 0) := by
        refine Finset.sum_subset (Finset.filter_subset _ Finset.univ) fun x _ hx ↦ ?_
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_forall] at hx
        obtain ⟨i, hi⟩ := hx
        exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])

end DyadicTree

section Transport

/-- **Dyadic-tree representation of an arbitrary atomless probability space**: every atomless
probability space $(\Omega, P)$ (with no topological or standard Borel assumption on $\Omega$)
admits a measure-preserving map $\varphi : \Omega \to (\mathbb{N} \to \mathrm{Bool})$ onto Cantor
space equipped with `fairCoinMeasure`. -/
theorem IsAtomless.exists_measurePreserving_fairCoin {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] [IsAtomless P] :
    ∃ φ : Ω → (ℕ → Bool), MeasurePreserving φ P fairCoinMeasure :=
  ⟨dyadicTreeMap P, measurePreserving_dyadicTreeMap P⟩

/-- **General transport from an arbitrary atomless probability space**: if $(\Omega, P)$ is an
atomless probability space on an arbitrary measurable space $\Omega$ and $(Y, \nu)$ is any standard
Borel probability space, there exists a measure-preserving map $T : \Omega \to Y$ pushing $P$
forward to $\nu$. -/
theorem IsAtomless.exists_measurePreserving {Ω Y : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Y] [StandardBorelSpace Y] (P : Measure Ω) [IsProbabilityMeasure P]
    [IsAtomless P] (ν : Measure Y) [IsProbabilityMeasure ν] :
    ∃ T : Ω → Y, MeasurePreserving T P ν := by
  obtain ⟨φ, hφ⟩ := IsAtomless.exists_measurePreserving_fairCoin P
  obtain ⟨g, hg⟩ := Measure.exists_measurePreserving_of_nullSingleton fairCoinMeasure ν
  exact ⟨g ∘ φ, hg.comp hφ⟩

/-- **Equal-mass finite transport from an arbitrary atomless space**: if $P$ is a finite atomless
measure on an arbitrary measurable space $\Omega$ and $\nu$ is a measure on a nonempty standard
Borel space $Y$ with $P(\Omega) = \nu(Y)$, there exists a measure-preserving map $T : \Omega \to Y$.
-/
theorem IsAtomless.exists_measurePreserving_of_measure_univ_eq {Ω Y : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Y] [StandardBorelSpace Y] [Nonempty Y] (P : Measure Ω) [IsFiniteMeasure P]
    [IsAtomless P] (ν : Measure Y) (h : P Set.univ = ν Set.univ) :
    ∃ T : Ω → Y, MeasurePreserving T P ν := by
  classical
  by_cases hP : P = 0
  · have hν : ν = 0 := Measure.measure_univ_eq_zero.mp (by simpa [hP] using h.symm)
    exact ⟨fun _ ↦ Classical.choice inferInstance, measurable_const, by simp [hP, hν]⟩
  have hP0 : P Set.univ ≠ 0 := Measure.measure_univ_ne_zero.mpr hP
  have hPtop : P Set.univ ≠ ∞ := measure_ne_top P Set.univ
  have : IsProbabilityMeasure ((P Set.univ)⁻¹ • P) :=
    ⟨by simp [smul_apply, ENNReal.inv_mul_cancel hP0 hPtop]⟩
  have : IsProbabilityMeasure ((P Set.univ)⁻¹ • ν) :=
    ⟨by simp [smul_apply, ← h, ENNReal.inv_mul_cancel hP0 hPtop]⟩
  have : IsAtomless ((P Set.univ)⁻¹ • P) := IsAtomless.smul (ENNReal.inv_ne_top.mpr hP0)
  obtain ⟨T, hT⟩ := IsAtomless.exists_measurePreserving ((P Set.univ)⁻¹ • P) ((P Set.univ)⁻¹ • ν)
  exact ⟨T, by simpa [smul_smul, ENNReal.mul_inv_cancel hP0 hPtop] using
    hT.smul_measure (P Set.univ)⟩

/-- **Realization of prescribed laws on an arbitrary atomless probability space**: every probability
measure $\nu$ on a standard Borel space $Y$ is the pushforward `P.map Z` of a measurable map
`Z : Ω → Y`. -/
theorem IsAtomless.exists_measurable_map_eq {Ω Y : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Y] [StandardBorelSpace Y] (P : Measure Ω) [IsProbabilityMeasure P]
    [IsAtomless P] (ν : Measure Y) [IsProbabilityMeasure ν] :
    ∃ Z : Ω → Y, Measurable Z ∧ P.map Z = ν := by
  obtain ⟨Z, hZm, hZmap⟩ := IsAtomless.exists_measurePreserving P ν
  exact ⟨Z, hZm, hZmap⟩

/-- **Existence of a $\mathrm{Uniform}(0, 1)$ random variable**: every atomless probability space
$(\Omega, P)$ supports a measurable random variable $U : \Omega \to \mathbb{R}$ taking values
strictly in $(0, 1)$ whose law is Lebesgue measure restricted to $(0, 1)$. -/
theorem IsAtomless.exists_uniform_Ioo {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] [IsAtomless P] :
    ∃ U : Ω → ℝ, Measurable U ∧ (∀ ω, U ω ∈ Set.Ioo (0 : ℝ) 1) ∧
      P.map U = volume.restrict (Set.Ioo (0 : ℝ) 1) := by
  have hunif : IsProbabilityMeasure (volume.restrict (Set.Ioo (0 : ℝ) 1)) :=
    ⟨by simp [Real.volume_Ioo]⟩
  obtain ⟨V, hVm, hVmap⟩ :=
    IsAtomless.exists_measurable_map_eq P (volume.restrict (Set.Ioo (0 : ℝ) 1))
  let U : Ω → ℝ := fun ω ↦ if V ω ∈ Set.Ioo (0 : ℝ) 1 then V ω else (1 / 2 : ℝ)
  have hUm : Measurable U :=
    Measurable.ite (hVm measurableSet_Ioo) hVm measurable_const
  have hUmem : ∀ ω, U ω ∈ Set.Ioo (0 : ℝ) 1 := fun ω ↦ by
    dsimp only [U]
    split_ifs with h
    · exact h
    · exact ⟨by norm_num, by norm_num⟩
  have hUae : U =ᵐ[P] V := by
    have hnull : P (V ⁻¹' (Set.Ioo (0 : ℝ) 1)ᶜ) = 0 := by
      rw [← Measure.map_apply hVm measurableSet_Ioo.compl, hVmap,
        Measure.restrict_apply measurableSet_Ioo.compl, compl_inter_self, measure_empty]
    filter_upwards [compl_mem_ae_iff.mpr hnull] with ω hω
    have hω' : V ω ∈ Set.Ioo (0 : ℝ) 1 := by simpa using hω
    exact ite_eq_left hω'
  exact ⟨U, hUm, hUmem, (Measure.map_congr hUae).trans hVmap⟩

private lemma countable_atoms_real (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    {z : ℝ | 0 < μ {z}}.Countable := by
  have heq : {z : ℝ | 0 < μ {z}} = {t : ℝ | 0 < μ {a : ℝ | id a = t}} := by ext z; simp
  rw [heq]
  exact Measure.countable_meas_level_set_pos (μ := μ) measurable_id

private lemma cdf_map_quantile_restrict_compl_atoms (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    let S : Set ℝ := {z : ℝ | 0 < μ {z}}
    (((volume.restrict (Ioo (0 : ℝ) 1)).restrict (μ.quantile ⁻¹' Sᶜ)).map
      (cdf μ ∘ μ.quantile)) = (μ.restrict Sᶜ).map (cdf μ) := by
  intro S
  have hS_meas : MeasurableSet Sᶜ := (countable_atoms_real μ).measurableSet.compl
  rw [← Measure.map_map (monotone_cdf μ).measurable (Measure.measurable_quantile μ)]
  congr 1
  ext B hB
  rw [Measure.map_apply (Measure.measurable_quantile μ) hB,
    Measure.restrict_apply ((Measure.measurable_quantile μ) hB), ← preimage_inter,
    ← Measure.map_apply (Measure.measurable_quantile μ) (hB.inter hS_meas),
    Measure.map_quantile_volume_Ioo, Measure.restrict_apply hB]

private lemma cdf_quantile_ae_restrict_compl_atoms (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    let S : Set ℝ := {z : ℝ | 0 < μ {z}}
    (fun u ↦ cdf μ (μ.quantile u)) =ᵐ[(volume.restrict (Ioo (0 : ℝ) 1)).restrict
      (μ.quantile ⁻¹' Sᶜ)] id := by
  intro S
  have hQm : MeasurableSet (μ.quantile ⁻¹' Sᶜ) :=
    (Measure.measurable_quantile μ) (countable_atoms_real μ).measurableSet.compl
  refine (ae_restrict_iff' hQm).mpr ((ae_restrict_iff' measurableSet_Ioo).mpr ?_)
  exact Eventually.of_forall fun u ⟨hu0, hu1⟩ huS ↦
    Measure.cdf_quantile' μ hu0 hu1 (nonpos_iff_eq_zero.mp (not_lt.mp huS))

/-- **Föllmer–Schied quantile randomization on an arbitrary atomless probability space**: given
any measurable real random variable $Z : \Omega \to \mathbb{R}$ on an atomless probability space
$(\Omega, P)$, there exists a measurable $\mathrm{Uniform}(0, 1)$ random variable
$U : \Omega \to \mathbb{R}$ taking values in $(0, 1)$ such that $Z = F_Z^{-1}(U)$ almost surely,
i.e. `(fun ω ↦ (P.map Z).quantile (U ω)) =ᵐ[P] Z`. -/
theorem IsAtomless.exists_uniform_quantile_ae_eq {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] [IsAtomless P] {Z : Ω → ℝ} (hZ : Measurable Z) :
    ∃ U : Ω → ℝ, Measurable U ∧ (∀ ω, U ω ∈ Set.Ioo (0 : ℝ) 1) ∧
      P.map U = volume.restrict (Set.Ioo (0 : ℝ) 1) ∧
      (fun ω ↦ (P.map Z).quantile (U ω)) =ᵐ[P] Z := by
  classical
  let μ : Measure ℝ := P.map Z
  have : IsProbabilityMeasure μ :=
    (Measure.isProbabilityMeasure_map_iff hZ.aemeasurable).mpr inferInstance
  let S : Set ℝ := {z : ℝ | 0 < μ {z}}
  have hS_cnt : S.Countable := countable_atoms_real μ
  have hSc_meas : MeasurableSet Sᶜ := hS_cnt.measurableSet.compl
  have : Countable S := hS_cnt.to_subtype
  let unif : Measure ℝ := volume.restrict (Ioo (0 : ℝ) 1)
  let A : Option S → Set Ω
    | none => Z ⁻¹' Sᶜ
    | some z => Z ⁻¹' {z.val}
  have hAm : ∀ i, MeasurableSet (A i)
    | none => hZ hSc_meas
    | some z => hZ (measurableSet_singleton z.val)
  have hAd : Pairwise (Disjoint on A) := by
    rintro (_ | z₁) (_ | z₂) hne
    · exact (hne rfl).elim
    · exact Disjoint.preimage Z (Set.disjoint_singleton_right.mpr fun h ↦ h z₂.property)
    · exact Disjoint.preimage Z (Set.disjoint_singleton_left.mpr fun h ↦ h z₁.property)
    · exact Disjoint.preimage Z
        (disjoint_singleton.mpr fun h ↦ hne (congrArg some (Subtype.ext h)))
  have hAu : (⋃ i, A i) = univ := by
    ext ω; simp only [mem_iUnion, mem_univ, iff_true]
    exact if h : Z ω ∈ S then ⟨some ⟨Z ω, h⟩, rfl⟩ else ⟨none, h⟩
  let B : Option S → Set ℝ
    | none => μ.quantile ⁻¹' Sᶜ
    | some z => μ.quantile ⁻¹' {z.val}
  let ν : Option S → Measure ℝ := fun i ↦ unif.restrict (B i)
  have hmass_atom : ∀ z : S,
      (P.restrict (A (some z))) univ = (ν (some z)) univ := fun z ↦ by
    rw [Measure.restrict_apply_univ, Measure.restrict_apply_univ]
    dsimp only [A, B]
    rw [← Measure.map_apply hZ (measurableSet_singleton z.val),
      ← Measure.map_apply (Measure.measurable_quantile μ) (measurableSet_singleton z.val),
      Measure.map_quantile_volume_Ioo]
  have hex_atom : ∀ z : S, ∃ Tz : Ω → ℝ,
      MeasurePreserving Tz (P.restrict (A (some z))) (ν (some z)) :=
    fun z ↦
      have : IsAtomless (P.restrict (A (some z))) := IsAtomless.restrict (hAm (some z))
      IsAtomless.exists_measurePreserving_of_measure_univ_eq
        (P.restrict (A (some z))) (ν (some z)) (hmass_atom z)
  choose Tz hTz using hex_atom
  let T : Option S → Ω → ℝ
    | none => fun ω ↦ cdf μ (Z ω)
    | some z => Tz z
  have hT_mp : ∀ i : Option S, MeasurePreserving (T i) (P.restrict (A i)) (ν i) := by
    rintro (_ | z)
    · refine ⟨(monotone_cdf μ).measurable.comp hZ, ?_⟩
      have hmapZ : (P.restrict (Z ⁻¹' Sᶜ)).map Z = μ.restrict Sᶜ := by
        ext E hE
        rw [Measure.map_apply hZ hE, Measure.restrict_apply (hZ hE), ← preimage_inter,
          ← Measure.map_apply hZ (hE.inter hSc_meas), Measure.restrict_apply hE]
      change (P.restrict (Z ⁻¹' Sᶜ)).map (cdf μ ∘ Z) = unif.restrict (μ.quantile ⁻¹' Sᶜ)
      rw [← Measure.map_map (monotone_cdf μ).measurable hZ, hmapZ,
        ← cdf_map_quantile_restrict_compl_atoms μ]
      exact (Measure.map_congr (cdf_quantile_ae_restrict_compl_atoms μ)).trans Measure.map_id
    · exact hTz z
  have hcompat (i j : Option S) (ω : Ω) (hi : ω ∈ A i) (hj : ω ∈ A j) : T i ω = T j ω := by
    by_cases hij : i = j
    · subst hij; rfl
    · exact (Set.disjoint_left.mp (hAd hij) hi hj).elim
  let V : Ω → ℝ := Set.liftCover A (fun i ω ↦ T i ω) hcompat hAu
  have hVm : Measurable V := measurable_liftCover A hAm _
    (fun i ↦ (hT_mp i).measurable.comp measurable_subtypeVal) hcompat hAu
  have hV_cell : ∀ i, MeasurePreserving V (P.restrict (A i)) (ν i) := fun i ↦
    (hT_mp i).congr hVm <| (ae_restrict_mem (hAm i)).mono fun ω hω ↦
      (Set.liftCover_of_mem (f := fun i x ↦ T i x) (hf := hcompat) (hS := hAu) hω).symm
  have hP_sum : P = Measure.sum (fun i ↦ P.restrict (A i)) := by
    rw [← Measure.restrict_iUnion hAd hAm, hAu, Measure.restrict_univ]
  have hV_map : P.map V = unif := by
    have hBm : ∀ i, MeasurableSet (B i)
      | none => (Measure.measurable_quantile μ) hSc_meas
      | some z => (Measure.measurable_quantile μ) (measurableSet_singleton z.val)
    have hBd : Pairwise (Disjoint on B) := by
      rintro (_ | z₁) (_ | z₂) hne
      · exact (hne rfl).elim
      · exact Disjoint.preimage _ (Set.disjoint_singleton_right.mpr fun h ↦ h z₂.property)
      · exact Disjoint.preimage _ (Set.disjoint_singleton_left.mpr fun h ↦ h z₁.property)
      · exact Disjoint.preimage _
          (disjoint_singleton.mpr fun h ↦ hne (congrArg some (Subtype.ext h)))
    have hBu : (⋃ i, B i) = univ := by
      ext u; simp only [mem_iUnion, mem_univ, iff_true]
      exact if h : μ.quantile u ∈ S then ⟨some ⟨μ.quantile u, h⟩, rfl⟩ else ⟨none, h⟩
    have hunif_sum : unif = Measure.sum ν := by
      dsimp only [ν]
      rw [← Measure.restrict_iUnion hBd hBm, hBu, Measure.restrict_univ]
    rw [hP_sum, Measure.map_sum hVm.aemeasurable, hunif_sum]
    exact congrArg Measure.sum (funext fun i ↦ (hV_cell i).map_eq)
  have hqV_cell : ∀ i, (fun ω ↦ μ.quantile (V ω)) =ᵐ[P.restrict (A i)] Z := by
    rintro (_ | z)
    · have h_on_none : V =ᵐ[P.restrict (A none)] fun ω ↦ cdf μ (Z ω) :=
        (ae_restrict_mem (hAm none)).mono fun ω hω ↦
          Set.liftCover_of_mem (S := A) (f := fun i x ↦ T i x) (hf := hcompat) (hS := hAu)
            (i := none) hω
      have hqcdf : (fun ω ↦ μ.quantile (cdf μ (Z ω))) =ᵐ[P] Z :=
        (ae_map_iff hZ.aemeasurable
          (measurableSet_eq_fun ((Measure.measurable_quantile μ).comp (monotone_cdf μ).measurable)
            measurable_id)).mp (Measure.quantile_cdf_ae μ)
      exact (h_on_none.fun_comp μ.quantile).trans (ae_restrict_of_ae hqcdf)
    · have h_mem : ∀ᵐ ω ∂P.restrict (A (some z)), V ω ∈ μ.quantile ⁻¹' {z.val} := by
        rw [ae_iff]
        have h1 : (P.restrict (A (some z))) {ω | V ω ∉ μ.quantile ⁻¹' {z.val}} =
            (ν (some z)) (μ.quantile ⁻¹' {z.val})ᶜ := by
          rw [← (hV_cell (some z)).map_eq,
            Measure.map_apply hVm
              ((Measure.measurable_quantile μ) (measurableSet_singleton z.val)).compl]
          rfl
        rw [h1]
        dsimp only [ν, B]
        rw [Measure.restrict_apply
            ((Measure.measurable_quantile μ) (measurableSet_singleton z.val)).compl,
          compl_inter_self, measure_empty]
      filter_upwards [h_mem, ae_restrict_mem (hAm (some z))] with ω hωq hωZ
      exact (hωq : μ.quantile (V ω) = z.val).trans (hωZ : Z ω = z.val).symm
  have hqV : (fun ω ↦ μ.quantile (V ω)) =ᵐ[P] Z := by
    change ∀ᵐ ω ∂P, μ.quantile (V ω) = Z ω
    rw [hP_sum, Measure.ae_sum_iff]
    exact hqV_cell
  let U : Ω → ℝ := fun ω ↦ if V ω ∈ Ioo (0 : ℝ) 1 then V ω else (1 / 2 : ℝ)
  have hUm : Measurable U := Measurable.ite (hVm measurableSet_Ioo) hVm measurable_const
  have hUmem : ∀ ω, U ω ∈ Ioo (0 : ℝ) 1 := fun ω ↦ by
    dsimp only [U]; split_ifs with h
    · exact h
    · exact ⟨by norm_num, by norm_num⟩
  have hUae : U =ᵐ[P] V := by
    have hnull : P (V ⁻¹' (Ioo (0 : ℝ) 1)ᶜ) = 0 := by
      rw [← Measure.map_apply hVm measurableSet_Ioo.compl, hV_map,
        Measure.restrict_apply measurableSet_Ioo.compl, compl_inter_self, measure_empty]
    filter_upwards [compl_mem_ae_iff.mpr hnull] with ω hω
    have hω' : V ω ∈ Ioo (0 : ℝ) 1 := by simpa using hω
    exact ite_eq_left hω'
  exact ⟨U, hUm, hUmem, (Measure.map_congr hUae).trans hV_map,
    (hUae.fun_comp μ.quantile).trans hqV⟩

end Transport

section Witnesses

/-- Positive `[Nontrivial]` non-vacuity witness on `ℝ`: Lebesgue measure restricted to `[0, 1]` is
an atomless probability measure on the nontrivial space `ℝ` that pushes forward to every standard
Borel probability law (and in particular to `fairCoinMeasure` on `ℕ → Bool`). -/
theorem exists_atomless_and_measurePreserving_real :
    Nontrivial ℝ ∧ ∃ P : Measure ℝ, IsProbabilityMeasure P ∧ IsAtomless P ∧
      ∃ T : ℝ → (ℕ → Bool), MeasurePreserving T P fairCoinMeasure := by
  let P : Measure ℝ := volume.restrict (Icc (0 : ℝ) 1)
  have hprob : IsProbabilityMeasure P := ⟨by simp [P, Real.volume_Icc]⟩
  have hatom : IsAtomless P := IsAtomless.restrict measurableSet_Icc
  exact ⟨inferInstance, P, hprob, hatom, IsAtomless.exists_measurePreserving P fairCoinMeasure⟩

/-- Sharpness of `IsAtomless`: a Dirac point mass `Measure.dirac ω` is a probability measure that
admits no measure-preserving map to the fair Bernoulli coin `fairCoinBit` on `Bool`. -/
theorem not_exists_measurePreserving_dirac_fairCoinBit {Ω : Type*} [MeasurableSpace Ω] (ω : Ω) :
    ¬ ∃ T : Ω → Bool, MeasurePreserving T (Measure.dirac ω) fairCoinBit := by
  rintro ⟨T, hTm, hTmap⟩
  have hmass : (Measure.map T (Measure.dirac ω)) {T ω} = fairCoinBit {T ω} :=
    congrArg (fun μ : Measure Bool ↦ μ {T ω}) hTmap
  rw [Measure.map_dirac' hTm, Measure.dirac_apply_of_mem (mem_singleton _),
    fairCoinBit_singleton] at hmass
  have hne : (1 : ℝ≥0∞) ≠ (2 : ℝ≥0∞)⁻¹ := by
    intro h
    have h2 : (2 : ℝ≥0∞) * 1 = (2 : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ := congrArg (2 * ·) h
    rw [mul_one, ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top] at h2
    norm_num at h2
  exact hne hmass

/-- Sharpness of `IsAtomless`: a Dirac point mass `Measure.dirac ω` is a probability measure that
admits no measure-preserving map to `fairCoinMeasure` on `ℕ → Bool`. -/
theorem not_exists_measurePreserving_dirac_fairCoin {Ω : Type*} [MeasurableSpace Ω] (ω : Ω) :
    ¬ ∃ T : Ω → (ℕ → Bool), MeasurePreserving T (Measure.dirac ω) fairCoinMeasure := by
  rintro ⟨T, hTm, hTmap⟩
  have hmass : (Measure.map T (Measure.dirac ω)) {T ω} = fairCoinMeasure {T ω} :=
    congrArg (fun μ : Measure (ℕ → Bool) ↦ μ {T ω}) hTmap
  rw [Measure.map_dirac' hTm, Measure.dirac_apply_of_mem (mem_singleton _),
    measure_singleton] at hmass
  exact one_ne_zero hmass

/-- Negative `[Nontrivial]` witness on `ℝ`: there exists a probability measure `P` on `ℝ` failing
`IsAtomless` for which transport fails both to the two-point fair coin `fairCoinBit` and to
`fairCoinMeasure`. -/
theorem exists_probabilityMeasure_not_measurePreserving_real :
    Nontrivial ℝ ∧ ∃ P : Measure ℝ, IsProbabilityMeasure P ∧ ¬ IsAtomless P ∧
      (¬ ∃ T : ℝ → Bool, MeasurePreserving T P fairCoinBit) ∧
      (¬ ∃ T : ℝ → (ℕ → Bool), MeasurePreserving T P fairCoinMeasure) :=
  ⟨inferInstance, Measure.dirac 0, inferInstance, not_isAtomless_dirac_real 0,
    not_exists_measurePreserving_dirac_fairCoinBit 0,
    not_exists_measurePreserving_dirac_fairCoin 0⟩

end Witnesses

end MeasureTheory

end
