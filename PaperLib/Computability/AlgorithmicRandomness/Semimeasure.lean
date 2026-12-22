/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Computability.AlgorithmicRandomness.Basic
public import PaperLib.Computability.AlgorithmicRandomness.TreeMartingale

/-!
# Binary Stream Operations, Cylinder Scaling, and Semimeasures

This module develops shift and interleaving transformations on binary Cantor space `ℕ → Bool`,
measure-preserving and cylinder-scaling identities for `Computability.fairCoinMeasure`, and binary
tree semimeasures, cylinder probability measures, left-c.e. semimeasures, supermartingale
duality, and countable convex mixtures on `List Bool`, proved unconditionally under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`) on top of
`PaperLib.Computability.AlgorithmicRandomness.Basic` and
`PaperLib.Computability.AlgorithmicRandomness.TreeMartingale`.

## Main definitions

- `Computability.zeroStream`, `Computability.dropStream`: constant all-`false` binary stream and
  `n`-step tail shift on `ℕ → Bool`.
- `Computability.interleaveStreams`, `Computability.evenStream`, `Computability.oddStream`,
  `Computability.interleaveEquiv`: parity interleaving, even/odd coordinate projections, and the
  canonical product equivalence `(ℕ → Bool) × (ℕ → Bool) ≃ (ℕ → Bool)`.
- `Computability.IsSemimeasure`, `Computability.IsCylinderProbMeasure`,
  `Computability.IsCESemimeasure`: binary tree semimeasures, cylinder probability measures, and
  left-c.e. semimeasures on `List Bool`.
- `Computability.mixtureSemimeasure`: countable weighted mixture `∑' i : ℕ, w i * ν i x` on
  `List Bool`.

## Main results

- `Computability.dropStream_prependWord`,
  `Computability.prependWord_dropStream_of_mem_wordCylinder`,
  `Computability.prependWord_prefixWord_dropStream`, `Computability.measurable_dropStream`,
  `Computability.measurable_evenStream`, `Computability.measurable_oddStream`,
  `Computability.measurable_interleaveStreams`: shift-prepend calculus and Borel measurability.
- `Computability.fairCoinMeasure_map_dropStream`,
  `Computability.fairCoinMeasure_preimage_dropStream`,
  `Computability.fairCoinMeasure_real_preimage_dropStream`,
  `Computability.fairCoinMeasure_inter_wordCylinder_eq`,
  `Computability.fairCoinMeasure_real_inter_wordCylinder_eq`,
  `Computability.two_inv_pow_mul_fairCoinMeasure_preimage_prependWord_le`,
  `Computability.two_inv_pow_mul_fairCoinMeasure_real_preimage_prependWord_le`,
  `Computability.fairCoinMeasure_prod_map_interleaveStreams`,
  `Computability.fairCoinMeasure_preimage_interleaveStreams`,
  `Computability.fairCoinMeasure_real_preimage_interleaveStreams`: shift invariance, cylinder-prefix
  scaling, and product-interleaving invariance of `Computability.fairCoinMeasure`.
- `Computability.isSemimeasure_iff_isSupermartingale`,
  `Computability.isCylinderProbMeasure_iff_isMartingale`, `Computability.IsSemimeasure.anti_prefix`,
  `Computability.IsSemimeasure.sum_stringsOfLength_le_nil`,
  `Computability.IsCylinderProbMeasure.sum_stringsOfLength_eq_one`,
  `Computability.IsSemimeasure.summable_prefixFree`,
  `Computability.IsSemimeasure.tsum_prefixFree_le_nil`: supermartingale/martingale duality, prefix
  antitonicity, level-sum bounds, and Ville-type prefix-free cut inequalities.
- `Computability.summable_mixtureSemimeasure`, `Computability.isSemimeasure_mixtureSemimeasure`,
  `Computability.isCylinderProbMeasure_mixtureSemimeasure`,
  `Computability.mul_le_mixtureSemimeasure`,
  `Computability.isCylinderProbMeasure_measureReal_wordCylinder`,
  `Computability.isCylinderProbMeasure_two_inv_pow_length`,
  `Computability.isCESemimeasure_two_inv_pow_length`,
  `Computability.isCESemimeasure_two_inv_pow_length_succ`,
  `Computability.not_isCylinderProbMeasure_two_inv_pow_length_succ`,
  `Computability.exists_isCylinderProbMeasure`,
  `Computability.exists_isCESemimeasure_not_isCylinderProbMeasure`,
  `Computability.exists_not_isSemimeasure`: closure and dominance of countable convex mixtures,
  induced cylinder probability measures, dyadic benchmarks, and separation witnesses.

## References

* R. G. Downey and D. R. Hirschfeldt, *Algorithmic Randomness and Complexity* (2010), Theory and
  Applications of Computability, Ch. 6, ISBN 978-0-387-95567-4.
* M. Li and P. M. B. Vitányi, *An Introduction to Kolmogorov Complexity and Its Applications*
  (2019), Springer, Cham, Ch. 4 (§4.2, §4.5), ISBN 978-3-030-11297-4.

## Tags

algorithmic randomness, Cantor space, fair-coin measure, semimeasure, cylinder probability measure,
supermartingale, convex mixture
-/

public section

namespace Computability

open InformationTheory
open scoped ENNReal

section StreamOperations

/-- The constant all-`false` binary stream `fun _ ↦ false` on `ℕ → Bool`. -/
@[expose] def zeroStream : ℕ → Bool := fun _ ↦ false

/-- Definitional unfolding of `Computability.zeroStream`. -/
theorem zeroStream_def : zeroStream = fun _ ↦ false := rfl

/-- Pointwise evaluation of `Computability.zeroStream`. -/
@[simp, grind =] theorem zeroStream_apply (n : ℕ) : zeroStream n = false := rfl

/-- Shifting a binary stream `α : ℕ → Bool` by dropping its first `n` coordinates. -/
@[expose] def dropStream (n : ℕ) (α : ℕ → Bool) : ℕ → Bool := fun k ↦ α (n + k)

/-- Definitional unfolding of `Computability.dropStream`. -/
theorem dropStream_def (n : ℕ) (α : ℕ → Bool) : dropStream n α = fun k ↦ α (n + k) := rfl

/-- Pointwise evaluation of `Computability.dropStream`. -/
@[simp, grind =] theorem dropStream_apply (n : ℕ) (α : ℕ → Bool) (k : ℕ) :
    dropStream n α k = α (n + k) := rfl

/-- Dropping `0` coordinates from a binary stream leaves it unchanged. -/
@[simp, grind =] theorem dropStream_zero (α : ℕ → Bool) : dropStream 0 α = α := by ext k; simp

/-- Dropping `m + n` coordinates equals dropping `m` coordinates followed by `n` coordinates. -/
theorem dropStream_add (m n : ℕ) (α : ℕ → Bool) :
    dropStream (m + n) α = dropStream n (dropStream m α) := by ext k; simp [Nat.add_assoc]

/-- Dropping any number of coordinates from `zeroStream` yields `zeroStream`. -/
@[simp, grind =] theorem dropStream_zeroStream (n : ℕ) :
    dropStream n zeroStream = zeroStream := by ext k; simp

/-- Dropping `w.length` coordinates from `PiNat.prependWord w α` recovers `α`. -/
@[simp, grind =] theorem dropStream_prependWord (w : List Bool) (α : ℕ → Bool) :
    dropStream w.length (PiNat.prependWord w α) = α := by
  ext k; simp [PiNat.prependWord_apply_length_add]

/-- Every `α ∈ PiNat.wordCylinder w` equals `PiNat.prependWord w (dropStream w.length α)`. -/
theorem prependWord_dropStream_of_mem_wordCylinder {w : List Bool} {α : ℕ → Bool}
    (hα : α ∈ PiNat.wordCylinder w) : PiNat.prependWord w (dropStream w.length α) = α :=
  PiNat.prependWord_eq_self (PiNat.mem_wordCylinder_iff.mp hα)

/-- Prepending `prefixWord α n` to `dropStream n α` recovers the stream `α`. -/
theorem prependWord_prefixWord_dropStream (n : ℕ) (α : ℕ → Bool) :
    PiNat.prependWord (prefixWord α n) (dropStream n α) = α := by
  have h := prependWord_dropStream_of_mem_wordCylinder (prefixWord_self_mem_wordCylinder α n)
  rwa [length_prefixWord] at h

/-- For every `n : ℕ`, `dropStream n : (ℕ → Bool) → (ℕ → Bool)` is Borel measurable. -/
theorem measurable_dropStream (n : ℕ) : Measurable (dropStream n) :=
  Measurable.of_eval fun k ↦ measurable_pi_apply (n + k)

/-- Interleaving two binary streams `α` and `β` at even and odd coordinates respectively. -/
@[expose] def interleaveStreams (α β : ℕ → Bool) : ℕ → Bool :=
  fun n ↦ if n % 2 = 0 then α (n / 2) else β (n / 2)

/-- Definitional unfolding of `Computability.interleaveStreams`. -/
theorem interleaveStreams_def (α β : ℕ → Bool) :
    interleaveStreams α β = fun n ↦ if n % 2 = 0 then α (n / 2) else β (n / 2) := rfl

/-- Pointwise evaluation of `Computability.interleaveStreams`. -/
theorem interleaveStreams_apply (α β : ℕ → Bool) (n : ℕ) :
    interleaveStreams α β n = if n % 2 = 0 then α (n / 2) else β (n / 2) := rfl

/-- At even indices `2 * k`, `interleaveStreams α β` evaluates to `α k`. -/
@[simp, grind =] theorem interleaveStreams_two_mul (α β : ℕ → Bool) (k : ℕ) :
    interleaveStreams α β (2 * k) = α k := by rw [interleaveStreams_apply]; simp

/-- At odd indices `2 * k + 1`, `interleaveStreams α β` evaluates to `β k`. -/
@[simp, grind =] theorem interleaveStreams_two_mul_add_one (α β : ℕ → Bool) (k : ℕ) :
    interleaveStreams α β (2 * k + 1) = β k := by
  rw [interleaveStreams_apply]
  have hmod : (2 * k + 1) % 2 = 1 := by omega
  have hdiv : (2 * k + 1) / 2 = k := by omega
  simp [hmod, hdiv]

/-- Extracting the subsequence of even coordinates `k ↦ γ (2 * k)` of a binary stream `γ`. -/
@[expose] def evenStream (γ : ℕ → Bool) : ℕ → Bool := fun k ↦ γ (2 * k)

/-- Definitional unfolding of `Computability.evenStream`. -/
theorem evenStream_def (γ : ℕ → Bool) : evenStream γ = fun k ↦ γ (2 * k) := rfl

/-- Pointwise evaluation of `Computability.evenStream`. -/
@[simp, grind =] theorem evenStream_apply (γ : ℕ → Bool) (k : ℕ) :
    evenStream γ k = γ (2 * k) := rfl

/-- Extracting the subsequence of odd coordinates `k ↦ γ (2 * k + 1)` of a binary stream `γ`. -/
@[expose] def oddStream (γ : ℕ → Bool) : ℕ → Bool := fun k ↦ γ (2 * k + 1)

/-- Definitional unfolding of `Computability.oddStream`. -/
theorem oddStream_def (γ : ℕ → Bool) : oddStream γ = fun k ↦ γ (2 * k + 1) := rfl

/-- Pointwise evaluation of `Computability.oddStream`. -/
@[simp, grind =] theorem oddStream_apply (γ : ℕ → Bool) (k : ℕ) :
    oddStream γ k = γ (2 * k + 1) := rfl

/-- Taking even coordinates of `interleaveStreams α β` recovers `α`. -/
@[simp, grind =] theorem evenStream_interleaveStreams (α β : ℕ → Bool) :
    evenStream (interleaveStreams α β) = α := by ext k; simp

/-- Taking odd coordinates of `interleaveStreams α β` recovers `β`. -/
@[simp, grind =] theorem oddStream_interleaveStreams (α β : ℕ → Bool) :
    oddStream (interleaveStreams α β) = β := by ext k; simp

/-- Interleaving `evenStream γ` and `oddStream γ` reconstructs `γ`. -/
@[simp, grind =] theorem interleaveStreams_evenStream_oddStream (γ : ℕ → Bool) :
    interleaveStreams (evenStream γ) (oddStream γ) = γ := by
  ext n; rw [interleaveStreams_apply]
  split_ifs with h
  · rw [evenStream_apply, show 2 * (n / 2) = n by omega]
  · rw [oddStream_apply, show 2 * (n / 2) + 1 = n by omega]

/-- Canonical bijection between `(ℕ → Bool) × (ℕ → Bool)` and `ℕ → Bool` via interleaving. -/
@[expose] def interleaveEquiv : (ℕ → Bool) × (ℕ → Bool) ≃ (ℕ → Bool) where
  toFun p := interleaveStreams p.1 p.2
  invFun γ := (evenStream γ, oddStream γ)
  left_inv p := Prod.ext (evenStream_interleaveStreams p.1 p.2)
    (oddStream_interleaveStreams p.1 p.2)
  right_inv := interleaveStreams_evenStream_oddStream

/-- Definitional characterization of the forward map of `Computability.interleaveEquiv`. -/
theorem interleaveEquiv_def :
    (interleaveEquiv : (ℕ → Bool) × (ℕ → Bool) → (ℕ → Bool)) =
      fun p ↦ interleaveStreams p.1 p.2 := rfl

/-- Evaluation of `Computability.interleaveEquiv` on a pair of binary streams. -/
@[simp, grind =] theorem interleaveEquiv_apply (p : (ℕ → Bool) × (ℕ → Bool)) :
    interleaveEquiv p = interleaveStreams p.1 p.2 := rfl

/-- Evaluation of `Computability.interleaveEquiv.symm` on a binary stream. -/
@[simp, grind =] theorem interleaveEquiv_symm_apply (γ : ℕ → Bool) :
    interleaveEquiv.symm γ = (evenStream γ, oddStream γ) := rfl

/-- The even-coordinate projection `evenStream` is Borel measurable on `ℕ → Bool`. -/
theorem measurable_evenStream : Measurable evenStream :=
  Measurable.of_eval fun k ↦ measurable_pi_apply (2 * k)

/-- The odd-coordinate projection `oddStream` is Borel measurable on `ℕ → Bool`. -/
theorem measurable_oddStream : Measurable oddStream :=
  Measurable.of_eval fun k ↦ measurable_pi_apply (2 * k + 1)

/-- Uncurried stream interleaving `p ↦ interleaveStreams p.1 p.2` is Borel measurable. -/
theorem measurable_interleaveStreams :
    Measurable (fun p : (ℕ → Bool) × (ℕ → Bool) ↦ interleaveStreams p.1 p.2) := by
  refine Measurable.of_eval fun n ↦ ?_
  have hfn : (fun p : (ℕ → Bool) × (ℕ → Bool) ↦ interleaveStreams p.1 p.2 n) =
      if n % 2 = 0 then fun p ↦ p.1 (n / 2) else fun p ↦ p.2 (n / 2) := by
    ext p; rw [interleaveStreams_apply]; split_ifs <;> rfl
  rw [hfn]; split_ifs
  · exact (measurable_pi_apply (n / 2)).comp measurable_fst
  · exact (measurable_pi_apply (n / 2)).comp measurable_snd

end StreamOperations

section FairCoinInvariance

/-- Pushing `fairCoinMeasure` forward along `dropStream n` preserves `fairCoinMeasure`. -/
theorem fairCoinMeasure_map_dropStream (n : ℕ) :
    fairCoinMeasure.map (dropStream n) = fairCoinMeasure := by
  rw [fairCoinMeasure_def]
  refine MeasureTheory.Measure.eq_infinitePi _ fun s t ht ↦ ?_
  rw [MeasureTheory.Measure.map_apply (measurable_dropStream n)
    (.pi s.countable_toSet fun i hi ↦ ht i hi)]
  let s' : Finset ℕ := s.image (n + ·)
  have hpre : dropStream n ⁻¹' Set.pi s t = Set.pi s' (fun j ↦ t (j - n)) := by
    ext α
    simp only [s', Set.mem_preimage, Set.mem_pi, Finset.mem_coe, Finset.mem_image,
      dropStream_apply]
    refine ⟨fun h j ⟨i, hi, hij⟩ ↦ ?_, fun h i hi ↦ ?_⟩
    · subst hij; simpa [Nat.add_sub_cancel_left] using h i hi
    · simpa [Nat.add_sub_cancel_left] using h (n + i) ⟨i, hi, rfl⟩
  rw [hpre, MeasureTheory.Measure.infinitePi_pi _ (fun _ _ ↦ MeasurableSet.of_discrete)]
  rw [Finset.prod_image (fun _ _ _ _ h ↦ Nat.add_left_cancel h)]
  exact Finset.prod_congr rfl fun i _ ↦ by simp

/-- Preimage of measurable `T` under `dropStream n` has the same `fairCoinMeasure` as `T`. -/
theorem fairCoinMeasure_preimage_dropStream (n : ℕ) {T : Set (ℕ → Bool)} (hT : MeasurableSet T) :
    fairCoinMeasure (dropStream n ⁻¹' T) = fairCoinMeasure T := by
  have h := congr_arg (fun μ ↦ μ T) (fairCoinMeasure_map_dropStream n)
  rwa [MeasureTheory.Measure.map_apply (measurable_dropStream n) hT] at h

/-- Real-valued fair-coin measure shift invariance for `dropStream n`. -/
theorem fairCoinMeasure_real_preimage_dropStream (n : ℕ) {T : Set (ℕ → Bool)}
    (hT : MeasurableSet T) :
    fairCoinMeasure.real (dropStream n ⁻¹' T) = fairCoinMeasure.real T := by
  simp only [MeasureTheory.measureReal_def, fairCoinMeasure_preimage_dropStream n hT]

private lemma fairCoinMeasure_smul_restrict_map_dropStream (r : List Bool) :
    ((2 : ℝ≥0∞) ^ r.length) •
      ((fairCoinMeasure.restrict (PiNat.wordCylinder r)).map (dropStream r.length)) =
      fairCoinMeasure := by
  rw [fairCoinMeasure_def]
  refine MeasureTheory.Measure.eq_infinitePi _ fun s t ht ↦ ?_
  have hms : MeasurableSet (Set.pi s t) := .pi s.countable_toSet fun i hi ↦ ht i hi
  rw [smul_apply, smul_eq_mul,
    MeasureTheory.Measure.map_apply (measurable_dropStream r.length) hms,
    MeasureTheory.Measure.restrict_apply (hms.preimage (measurable_dropStream r.length))]
  let s' : Finset ℕ := s.image (r.length + ·)
  let S : Finset ℕ := Finset.range r.length ∪ s'
  let u : ℕ → Set Bool := fun j ↦ if h : j < r.length then {r[j]} else t (j - r.length)
  have hdisj : Disjoint (Finset.range r.length) s' := by
    rw [Finset.disjoint_left]; intro j hj hj'
    rw [Finset.mem_range] at hj
    rcases Finset.mem_image.mp hj' with ⟨i, -, rfl⟩; omega
  have heq : dropStream r.length ⁻¹' Set.pi s t ∩ PiNat.wordCylinder r = Set.pi S u := by
    ext α
    simp only [S, s', Set.mem_inter_iff, Set.mem_preimage, Set.mem_pi, Finset.mem_coe,
      Finset.mem_union, Finset.mem_range, Finset.mem_image, PiNat.mem_wordCylinder_iff,
      dropStream_apply]
    refine ⟨fun ⟨h₁, h₂⟩ j hj ↦ ?_, fun h ↦ ⟨fun i hi ↦ ?_, fun j hj ↦ ?_⟩⟩
    · rcases hj with hj | ⟨i, hi, rfl⟩
      · simp [u, hj, h₂ j hj]
      · have hnl : ¬ r.length + i < r.length := by omega
        simpa [u, hnl, Nat.add_sub_cancel_left] using h₁ i hi
    · have hnl : ¬ r.length + i < r.length := by omega
      have hi' := h (r.length + i) (Or.inr ⟨i, hi, rfl⟩)
      simpa [u, hnl, Nat.add_sub_cancel_left] using hi'
    · have hj' := h j (Or.inl hj); simpa [u, hj] using hj'
  rw [heq, MeasureTheory.Measure.infinitePi_pi _ (fun _ _ ↦ MeasurableSet.of_discrete),
    Finset.prod_union hdisj]
  have hprod₁ : (∏ j ∈ Finset.range r.length, fairCoinBitMeasure (u j)) =
      (2 : ℝ≥0∞)⁻¹ ^ r.length := by
    have hc : (∏ j ∈ Finset.range r.length, fairCoinBitMeasure (u j)) =
        ∏ _j ∈ Finset.range r.length, (2 : ℝ≥0∞)⁻¹ :=
      Finset.prod_congr rfl fun j hj ↦ by simp [u, Finset.mem_range.mp hj]
    rw [hc, Finset.prod_const, Finset.card_range]
  have hprod₂ : (∏ j ∈ s', fairCoinBitMeasure (u j)) = ∏ i ∈ s, fairCoinBitMeasure (t i) := by
    rw [Finset.prod_image (fun _ _ _ _ h ↦ Nat.add_left_cancel h)]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    have hnl : ¬ r.length + i < r.length := by omega
    simp [u, hnl]
  have hpow0 : (2 : ℝ≥0∞) ^ r.length ≠ 0 := pow_ne_zero r.length two_ne_zero
  have hpowtop : (2 : ℝ≥0∞) ^ r.length ≠ ⊤ := ENNReal.pow_ne_top ENNReal.ofNat_ne_top
  rw [hprod₁, hprod₂, ← mul_assoc, ← ENNReal.inv_pow, ENNReal.mul_inv_cancel hpow0 hpowtop,
    one_mul]

/-- **Cylinder-intersection scaling for `fairCoinMeasure`**: for measurable `T : Set (ℕ → Bool)`
and `r : List Bool`, `fairCoinMeasure (T ∩ PiNat.wordCylinder r) = 2⁻¹ ^ r.length *
fairCoinMeasure (PiNat.prependWord r ⁻¹' T)`. -/
theorem fairCoinMeasure_inter_wordCylinder_eq {T : Set (ℕ → Bool)} (hT : MeasurableSet T)
    (r : List Bool) :
    fairCoinMeasure (T ∩ PiNat.wordCylinder r) =
      (2 : ℝ≥0∞)⁻¹ ^ r.length * fairCoinMeasure (PiNat.prependWord r ⁻¹' T) := by
  have hmPre : MeasurableSet (PiNat.prependWord r ⁻¹' T) :=
    hT.preimage (PiNat.measurable_prependWord r)
  have hset : dropStream r.length ⁻¹' (PiNat.prependWord r ⁻¹' T) ∩ PiNat.wordCylinder r =
      T ∩ PiNat.wordCylinder r := by
    ext α; simp only [Set.mem_inter_iff, Set.mem_preimage]
    refine ⟨fun ⟨h₁, h₂⟩ ↦ ⟨?_, h₂⟩, fun ⟨h₁, h₂⟩ ↦ ⟨?_, h₂⟩⟩
    · rwa [prependWord_dropStream_of_mem_wordCylinder h₂] at h₁
    · rwa [prependWord_dropStream_of_mem_wordCylinder h₂]
  have hmeas := congr_arg (fun μ ↦ μ (PiNat.prependWord r ⁻¹' T))
    (fairCoinMeasure_smul_restrict_map_dropStream r)
  simp only [smul_apply, smul_eq_mul,
    MeasureTheory.Measure.map_apply (measurable_dropStream r.length) hmPre,
    MeasureTheory.Measure.restrict_apply (hmPre.preimage (measurable_dropStream r.length)),
    hset] at hmeas
  have hpow0 : (2 : ℝ≥0∞) ^ r.length ≠ 0 := pow_ne_zero r.length two_ne_zero
  have hpowtop : (2 : ℝ≥0∞) ^ r.length ≠ ⊤ := ENNReal.pow_ne_top ENNReal.ofNat_ne_top
  rw [← hmeas, ← mul_assoc, ← ENNReal.inv_pow, ENNReal.inv_mul_cancel hpow0 hpowtop, one_mul]

/-- Real-valued cylinder-intersection scaling identity for `fairCoinMeasure.real`. -/
theorem fairCoinMeasure_real_inter_wordCylinder_eq {T : Set (ℕ → Bool)} (hT : MeasurableSet T)
    (r : List Bool) :
    fairCoinMeasure.real (T ∩ PiNat.wordCylinder r) =
      (2 : ℝ)⁻¹ ^ r.length * fairCoinMeasure.real (PiNat.prependWord r ⁻¹' T) := by
  rw [MeasureTheory.measureReal_def, fairCoinMeasure_inter_wordCylinder_eq hT r,
    ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_inv, ENNReal.toReal_ofNat,
    ← MeasureTheory.measureReal_def]

/-- Dyadic lower bound `2⁻¹ ^ r.length * fairCoinMeasure (PiNat.prependWord r ⁻¹' T) ≤
fairCoinMeasure T` in `ℝ≥0∞` for measurable `T`. -/
theorem two_inv_pow_mul_fairCoinMeasure_preimage_prependWord_le {T : Set (ℕ → Bool)}
    (hT : MeasurableSet T) (r : List Bool) :
    (2 : ℝ≥0∞)⁻¹ ^ r.length * fairCoinMeasure (PiNat.prependWord r ⁻¹' T) ≤
      fairCoinMeasure T := by
  rw [← fairCoinMeasure_inter_wordCylinder_eq hT r]
  exact MeasureTheory.measure_mono Set.inter_subset_left

/-- Dyadic lower bound `2⁻¹ ^ r.length * fairCoinMeasure.real (PiNat.prependWord r ⁻¹' T) ≤
fairCoinMeasure.real T` in `ℝ` for measurable `T`. -/
theorem two_inv_pow_mul_fairCoinMeasure_real_preimage_prependWord_le {T : Set (ℕ → Bool)}
    (hT : MeasurableSet T) (r : List Bool) :
    (2 : ℝ)⁻¹ ^ r.length * fairCoinMeasure.real (PiNat.prependWord r ⁻¹' T) ≤
      fairCoinMeasure.real T := by
  rw [← fairCoinMeasure_real_inter_wordCylinder_eq hT r]
  exact MeasureTheory.measureReal_mono Set.inter_subset_left

/-- Pushing `fairCoinMeasure.prod fairCoinMeasure` forward along `interleaveStreams` yields
`fairCoinMeasure`. -/
theorem fairCoinMeasure_prod_map_interleaveStreams :
    (fairCoinMeasure.prod fairCoinMeasure).map (fun p ↦ interleaveStreams p.1 p.2) =
      fairCoinMeasure := by
  rw [fairCoinMeasure_def]
  refine MeasureTheory.Measure.eq_infinitePi _ fun s t ht ↦ ?_
  rw [MeasureTheory.Measure.map_apply measurable_interleaveStreams
    (.pi s.countable_toSet fun i hi ↦ ht i hi)]
  let s₀ : Finset ℕ := (s.filter (fun i ↦ i % 2 = 0)).image (· / 2)
  let s₁ : Finset ℕ := (s.filter (fun i ↦ ¬ i % 2 = 0)).image (· / 2)
  have hpre : (fun p : (ℕ → Bool) × (ℕ → Bool) ↦ interleaveStreams p.1 p.2) ⁻¹' Set.pi s t =
      Set.pi s₀ (fun k ↦ t (2 * k)) ×ˢ Set.pi s₁ (fun k ↦ t (2 * k + 1)) := by
    ext ⟨α, β⟩
    simp only [s₀, s₁, Set.mem_preimage, Set.mem_prod, Set.mem_pi, Finset.mem_coe,
      Finset.mem_image, Finset.mem_filter]
    refine ⟨fun h ↦ ⟨fun k ⟨i, ⟨hi, hev⟩, hk⟩ ↦ ?_, fun k ⟨i, ⟨hi, hod⟩, hk⟩ ↦ ?_⟩,
      fun ⟨h₀, h₁⟩ i hi ↦ ?_⟩
    · have hi' : 2 * k = i := by omega
      have hmem := h (2 * k) (hi' ▸ hi)
      rwa [interleaveStreams_two_mul] at hmem
    · have hi' : 2 * k + 1 = i := by omega
      have hmem := h (2 * k + 1) (hi' ▸ hi)
      rwa [interleaveStreams_two_mul_add_one] at hmem
    · by_cases hev : i % 2 = 0
      · have hi' : 2 * (i / 2) = i := by omega
        rw [← hi', interleaveStreams_two_mul]
        exact h₀ (i / 2) ⟨i, ⟨hi, hev⟩, rfl⟩
      · have hi' : 2 * (i / 2) + 1 = i := by omega
        rw [← hi', interleaveStreams_two_mul_add_one]
        exact h₁ (i / 2) ⟨i, ⟨hi, hev⟩, rfl⟩
  rw [hpre, MeasureTheory.Measure.prod_prod,
    MeasureTheory.Measure.infinitePi_pi _ (fun _ _ ↦ MeasurableSet.of_discrete),
    MeasureTheory.Measure.infinitePi_pi _ (fun _ _ ↦ MeasurableSet.of_discrete)]
  have hp₀ : (∏ k ∈ s₀, fairCoinBitMeasure (t (2 * k))) =
      ∏ i ∈ s.filter (fun i ↦ i % 2 = 0), fairCoinBitMeasure (t i) := by
    rw [Finset.prod_image (fun i hi j hj hij ↦ by
      have hi' := (Finset.mem_filter.mp hi).2
      have hj' := (Finset.mem_filter.mp hj).2
      omega)]
    exact Finset.prod_congr rfl fun i hi ↦ by
      have hi' := (Finset.mem_filter.mp hi).2
      rw [show 2 * (i / 2) = i by omega]
  have hp₁ : (∏ k ∈ s₁, fairCoinBitMeasure (t (2 * k + 1))) =
      ∏ i ∈ s.filter (fun i ↦ ¬ i % 2 = 0), fairCoinBitMeasure (t i) := by
    rw [Finset.prod_image (fun i hi j hj hij ↦ by
      have hi' := (Finset.mem_filter.mp hi).2
      have hj' := (Finset.mem_filter.mp hj).2
      omega)]
    exact Finset.prod_congr rfl fun i hi ↦ by
      have hi' := (Finset.mem_filter.mp hi).2
      rw [show 2 * (i / 2) + 1 = i by omega]
  rw [hp₀, hp₁, Finset.prod_filter_mul_prod_filter_not]

/-- Product fair-coin measure of `{p | interleaveStreams p.1 p.2 ∈ T}` equals `fairCoinMeasure T`.
-/
theorem fairCoinMeasure_preimage_interleaveStreams {T : Set (ℕ → Bool)} (hT : MeasurableSet T) :
    (fairCoinMeasure.prod fairCoinMeasure) {p | interleaveStreams p.1 p.2 ∈ T} =
      fairCoinMeasure T := by
  have h := congr_arg (fun μ ↦ μ T) fairCoinMeasure_prod_map_interleaveStreams
  rwa [MeasureTheory.Measure.map_apply measurable_interleaveStreams hT] at h

/-- Real-valued product fair-coin measure identity for `{p | interleaveStreams p.1 p.2 ∈ T}`. -/
theorem fairCoinMeasure_real_preimage_interleaveStreams {T : Set (ℕ → Bool)}
    (hT : MeasurableSet T) :
    (fairCoinMeasure.prod fairCoinMeasure).real {p | interleaveStreams p.1 p.2 ∈ T} =
      fairCoinMeasure.real T := by
  simp only [MeasureTheory.measureReal_def, fairCoinMeasure_preimage_interleaveStreams hT]

end FairCoinInvariance

section Semimeasures

/-- A function `ν : List Bool → ℝ` is a *semimeasure* on `List Bool` if `ν [] ≤ 1`, `0 ≤ ν x` for
all `x`, and `ν (x ++ [false]) + ν (x ++ [true]) ≤ ν x` for all `x`. -/
@[expose] def IsSemimeasure (ν : List Bool → ℝ) : Prop :=
  ν [] ≤ 1 ∧ (∀ x : List Bool, 0 ≤ ν x) ∧
    ∀ x : List Bool, ν (x ++ [false]) + ν (x ++ [true]) ≤ ν x

/-- Definitional unfolding of `Computability.IsSemimeasure`. -/
theorem isSemimeasure_def (ν : List Bool → ℝ) :
    IsSemimeasure ν = (ν [] ≤ 1 ∧ (∀ x : List Bool, 0 ≤ ν x) ∧
      ∀ x : List Bool, ν (x ++ [false]) + ν (x ++ [true]) ≤ ν x) := rfl

/-- Logical characterization of `Computability.IsSemimeasure`. -/
@[simp, grind =] theorem isSemimeasure_iff {ν : List Bool → ℝ} :
    IsSemimeasure ν ↔ ν [] ≤ 1 ∧ (∀ x : List Bool, 0 ≤ ν x) ∧
      ∀ x : List Bool, ν (x ++ [false]) + ν (x ++ [true]) ≤ ν x := Iff.rfl

/-- Root upper bound `ν [] ≤ 1` of a binary tree semimeasure. -/
theorem IsSemimeasure.nil_le_one {ν : List Bool → ℝ} (hν : IsSemimeasure ν) : ν [] ≤ 1 := hν.1

/-- Nonnegativity `0 ≤ ν x` of a binary tree semimeasure at every string `x`. -/
theorem IsSemimeasure.nonneg {ν : List Bool → ℝ} (hν : IsSemimeasure ν) (x : List Bool) :
    0 ≤ ν x := hν.2.1 x

/-- Subadditivity `ν (x ++ [false]) + ν (x ++ [true]) ≤ ν x` across the children of `x`. -/
theorem IsSemimeasure.step_le {ν : List Bool → ℝ} (hν : IsSemimeasure ν) (x : List Bool) :
    ν (x ++ [false]) + ν (x ++ [true]) ≤ ν x := hν.2.2 x

/-- A function `μ : List Bool → ℝ` is a *cylinder probability measure* on `List Bool` if
`μ [] = 1`, `0 ≤ μ x` for all `x`, and `μ (x ++ [false]) + μ (x ++ [true]) = μ x` for all `x`. -/
@[expose] def IsCylinderProbMeasure (μ : List Bool → ℝ) : Prop :=
  μ [] = 1 ∧ (∀ x : List Bool, 0 ≤ μ x) ∧
    ∀ x : List Bool, μ (x ++ [false]) + μ (x ++ [true]) = μ x

/-- Definitional unfolding of `Computability.IsCylinderProbMeasure`. -/
theorem isCylinderProbMeasure_def (μ : List Bool → ℝ) :
    IsCylinderProbMeasure μ = (μ [] = 1 ∧ (∀ x : List Bool, 0 ≤ μ x) ∧
      ∀ x : List Bool, μ (x ++ [false]) + μ (x ++ [true]) = μ x) := rfl

/-- Logical characterization of `Computability.IsCylinderProbMeasure`. -/
@[simp, grind =] theorem isCylinderProbMeasure_iff {μ : List Bool → ℝ} :
    IsCylinderProbMeasure μ ↔ μ [] = 1 ∧ (∀ x : List Bool, 0 ≤ μ x) ∧
      ∀ x : List Bool, μ (x ++ [false]) + μ (x ++ [true]) = μ x := Iff.rfl

/-- Root normalization `μ [] = 1` of a cylinder probability measure. -/
theorem IsCylinderProbMeasure.nil_eq_one {μ : List Bool → ℝ} (hμ : IsCylinderProbMeasure μ) :
    μ [] = 1 := hμ.1

/-- Nonnegativity `0 ≤ μ x` of a cylinder probability measure at every string `x`. -/
theorem IsCylinderProbMeasure.nonneg {μ : List Bool → ℝ} (hμ : IsCylinderProbMeasure μ)
    (x : List Bool) : 0 ≤ μ x := hμ.2.1 x

/-- Exact additivity `μ (x ++ [false]) + μ (x ++ [true]) = μ x` across the children of `x`. -/
theorem IsCylinderProbMeasure.step_eq {μ : List Bool → ℝ} (hμ : IsCylinderProbMeasure μ)
    (x : List Bool) : μ (x ++ [false]) + μ (x ++ [true]) = μ x := hμ.2.2 x

/-- Every cylinder probability measure on `List Bool` is a semimeasure. -/
theorem IsCylinderProbMeasure.isSemimeasure {μ : List Bool → ℝ} (hμ : IsCylinderProbMeasure μ) :
    IsSemimeasure μ := ⟨hμ.1.le, hμ.2.1, fun x ↦ (hμ.2.2 x).le⟩

/-- A *left-c.e. semimeasure* on `List Bool` is a semimeasure that is left-c.e. -/
@[expose] def IsCESemimeasure (ν : List Bool → ℝ) : Prop := IsSemimeasure ν ∧ IsLeftCE ν

/-- Definitional unfolding of `Computability.IsCESemimeasure`. -/
theorem isCESemimeasure_def (ν : List Bool → ℝ) :
    IsCESemimeasure ν = (IsSemimeasure ν ∧ IsLeftCE ν) := rfl

/-- Logical characterization of `Computability.IsCESemimeasure`. -/
@[simp, grind =] theorem isCESemimeasure_iff {ν : List Bool → ℝ} :
    IsCESemimeasure ν ↔ IsSemimeasure ν ∧ IsLeftCE ν := Iff.rfl

/-- Underlying semimeasure property of a left-c.e. semimeasure. -/
theorem IsCESemimeasure.isSemimeasure {ν : List Bool → ℝ} (hν : IsCESemimeasure ν) :
    IsSemimeasure ν := hν.1

/-- Underlying left-c.e. regularity of a left-c.e. semimeasure. -/
theorem IsCESemimeasure.isLeftCE {ν : List Bool → ℝ} (hν : IsCESemimeasure ν) :
    IsLeftCE ν := hν.2

/-- **Semimeasure–supermartingale correspondence**: `ν` is a semimeasure iff `ν [] ≤ 1` and
`σ ↦ 2 ^ σ.length * ν σ` is a tree supermartingale. -/
theorem isSemimeasure_iff_isSupermartingale {ν : List Bool → ℝ} :
    IsSemimeasure ν ↔ ν [] ≤ 1 ∧ IsSupermartingale (fun σ ↦ (2 : ℝ) ^ σ.length * ν σ) := by
  rw [isSemimeasure_iff, isSupermartingale_iff]
  refine and_congr_right fun _ ↦ ⟨fun ⟨hnn, hstep⟩ ↦ ⟨fun σ ↦ ?_, fun σ ↦ ?_⟩,
    fun ⟨hnn, hstep⟩ ↦ ⟨fun σ ↦ ?_, fun σ ↦ ?_⟩⟩
  · exact mul_nonneg (by positivity) (hnn σ)
  · simp only [List.length_append, List.length_singleton, pow_succ]
    calc (2 : ℝ) ^ σ.length * 2 * ν (σ ++ [false]) + (2 : ℝ) ^ σ.length * 2 * ν (σ ++ [true])
        = 2 * (2 : ℝ) ^ σ.length * (ν (σ ++ [false]) + ν (σ ++ [true])) := by ring
      _ ≤ 2 * (2 : ℝ) ^ σ.length * ν σ := mul_le_mul_of_nonneg_left (hstep σ) (by positivity)
      _ = 2 * ((2 : ℝ) ^ σ.length * ν σ) := by ring
  · exact nonneg_of_mul_nonneg_right (hnn σ) (by positivity)
  · have h := hstep σ
    simp only [List.length_append, List.length_singleton, pow_succ] at h
    have hmul : 2 * (2 : ℝ) ^ σ.length * (ν (σ ++ [false]) + ν (σ ++ [true])) ≤
        2 * (2 : ℝ) ^ σ.length * ν σ := by linarith
    exact le_of_mul_le_mul_left hmul (by positivity)

/-- Rescaling a semimeasure `ν` by `2 ^ σ.length` produces a tree supermartingale. -/
theorem IsSemimeasure.isSupermartingale_two_pow_mul {ν : List Bool → ℝ} (hν : IsSemimeasure ν) :
    IsSupermartingale (fun σ ↦ (2 : ℝ) ^ σ.length * ν σ) :=
  (isSemimeasure_iff_isSupermartingale.mp hν).2

/-- Rescaling a tree supermartingale `d` (`d [] ≤ 1`) by `2⁻¹ ^ σ.length` gives a semimeasure. -/
theorem IsSupermartingale.isSemimeasure_two_inv_pow_mul {d : List Bool → ℝ}
    (hd : IsSupermartingale d) (h0 : d [] ≤ 1) :
    IsSemimeasure (fun σ ↦ (2 : ℝ)⁻¹ ^ σ.length * d σ) := by
  rw [isSemimeasure_iff_isSupermartingale]
  refine ⟨by simpa using h0, ?_⟩
  have heq : (fun σ : List Bool ↦ (2 : ℝ) ^ σ.length * ((2 : ℝ)⁻¹ ^ σ.length * d σ)) = d := by
    ext σ; rw [← mul_assoc, ← mul_pow, mul_inv_cancel₀ two_ne_zero, one_pow, one_mul]
  rwa [heq]

/-- **Cylinder probability measure–martingale correspondence**: `μ` is a cylinder probability
measure iff `μ [] = 1` and `σ ↦ 2 ^ σ.length * μ σ` is a tree martingale. -/
theorem isCylinderProbMeasure_iff_isMartingale {μ : List Bool → ℝ} :
    IsCylinderProbMeasure μ ↔ μ [] = 1 ∧ IsMartingale (fun σ ↦ (2 : ℝ) ^ σ.length * μ σ) := by
  rw [isCylinderProbMeasure_iff, isMartingale_iff]
  refine and_congr_right fun _ ↦ ⟨fun ⟨hnn, hstep⟩ ↦ ⟨fun σ ↦ ?_, fun σ ↦ ?_⟩,
    fun ⟨hnn, hstep⟩ ↦ ⟨fun σ ↦ ?_, fun σ ↦ ?_⟩⟩
  · exact mul_nonneg (by positivity) (hnn σ)
  · simp only [List.length_append, List.length_singleton, pow_succ]
    linear_combination (2 * (2 : ℝ) ^ σ.length) * hstep σ
  · exact nonneg_of_mul_nonneg_right (hnn σ) (by positivity)
  · have h := hstep σ
    simp only [List.length_append, List.length_singleton, pow_succ] at h
    exact mul_left_cancel₀ (by positivity : (2 : ℝ) * (2 : ℝ) ^ σ.length ≠ 0) (by linarith)

/-- Rescaling a cylinder probability measure `μ` by `2 ^ σ.length` produces a tree martingale. -/
theorem IsCylinderProbMeasure.isMartingale_two_pow_mul {μ : List Bool → ℝ}
    (hμ : IsCylinderProbMeasure μ) :
    IsMartingale (fun σ ↦ (2 : ℝ) ^ σ.length * μ σ) :=
  (isCylinderProbMeasure_iff_isMartingale.mp hμ).2

/-- Rescaling a tree martingale `d` (`d [] = 1`) by `2⁻¹ ^ σ.length` gives a cylinder probability
measure. -/
theorem IsMartingale.isCylinderProbMeasure_two_inv_pow_mul {d : List Bool → ℝ}
    (hd : IsMartingale d) (h0 : d [] = 1) :
    IsCylinderProbMeasure (fun σ ↦ (2 : ℝ)⁻¹ ^ σ.length * d σ) := by
  rw [isCylinderProbMeasure_iff_isMartingale]
  refine ⟨by simpa using h0, ?_⟩
  have heq : (fun σ : List Bool ↦ (2 : ℝ) ^ σ.length * ((2 : ℝ)⁻¹ ^ σ.length * d σ)) = d := by
    ext σ; rw [← mul_assoc, ← mul_pow, mul_inv_cancel₀ two_ne_zero, one_pow, one_mul]
  rwa [heq]

/-- Appending any single bit `b : Bool` does not increase a semimeasure (`ν (x ++ [b]) ≤ ν x`). -/
theorem IsSemimeasure.append_singleton_le {ν : List Bool → ℝ} (hν : IsSemimeasure ν)
    (x : List Bool) (b : Bool) : ν (x ++ [b]) ≤ ν x := by
  cases b <;> linarith [hν.step_le x, hν.nonneg (x ++ [true]), hν.nonneg (x ++ [false])]

/-- Every semimeasure is antitone with respect to the prefix order (`x <+: y → ν y ≤ ν x`). -/
theorem IsSemimeasure.anti_prefix {ν : List Bool → ℝ} (hν : IsSemimeasure ν)
    {x y : List Bool} (h : x <+: y) : ν y ≤ ν x := by
  rcases h with ⟨z, rfl⟩
  induction z using List.reverseRecOn with
  | nil => simp
  | append_singleton z b ih =>
    rw [← List.append_assoc]; exact (hν.append_singleton_le (x ++ z) b).trans ih

/-- Every value of a semimeasure is bounded above by its root value `ν []`. -/
theorem IsSemimeasure.le_nil {ν : List Bool → ℝ} (hν : IsSemimeasure ν) (x : List Bool) :
    ν x ≤ ν [] := hν.anti_prefix List.nil_prefix

/-- Every value of a semimeasure is bounded above by `1`. -/
theorem IsSemimeasure.le_one {ν : List Bool → ℝ} (hν : IsSemimeasure ν) (x : List Bool) :
    ν x ≤ 1 := (hν.le_nil x).trans hν.nil_le_one

/-- For every semimeasure `ν` and length `n : ℕ`, `∑ x ∈ stringsOfLength n, ν x ≤ ν []`. -/
theorem IsSemimeasure.sum_stringsOfLength_le_nil {ν : List Bool → ℝ} (hν : IsSemimeasure ν)
    (n : ℕ) : ∑ x ∈ stringsOfLength n, ν x ≤ ν [] := by
  have hsum := hν.isSupermartingale_two_pow_mul.sum_stringsOfLength_le n
  have hlhs : (∑ x ∈ stringsOfLength n, (2 : ℝ) ^ x.length * ν x) =
      (2 : ℝ) ^ n * ∑ x ∈ stringsOfLength n, ν x := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun x hx ↦ by rw [mem_stringsOfLength.mp hx]
  rw [hlhs, List.length_nil, pow_zero, one_mul] at hsum
  exact le_of_mul_le_mul_left hsum (by positivity)

/-- For every semimeasure `ν` and length `n : ℕ`, `∑ x ∈ stringsOfLength n, ν x ≤ 1`. -/
theorem IsSemimeasure.sum_stringsOfLength_le_one {ν : List Bool → ℝ} (hν : IsSemimeasure ν)
    (n : ℕ) : ∑ x ∈ stringsOfLength n, ν x ≤ 1 :=
  (hν.sum_stringsOfLength_le_nil n).trans hν.nil_le_one

/-- For every cylinder probability measure `μ` and length `n : ℕ`,
`∑ x ∈ stringsOfLength n, μ x = 1`. -/
theorem IsCylinderProbMeasure.sum_stringsOfLength_eq_one {μ : List Bool → ℝ}
    (hμ : IsCylinderProbMeasure μ) (n : ℕ) : ∑ x ∈ stringsOfLength n, μ x = 1 := by
  have hsum := hμ.isMartingale_two_pow_mul.sum_stringsOfLength_eq n
  have hlhs : (∑ x ∈ stringsOfLength n, (2 : ℝ) ^ x.length * μ x) =
      (2 : ℝ) ^ n * ∑ x ∈ stringsOfLength n, μ x := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun x hx ↦ by rw [mem_stringsOfLength.mp hx]
  rw [hlhs, List.length_nil, pow_zero, one_mul, hμ.nil_eq_one, mul_one] at hsum
  exact mul_left_cancel₀ (pow_ne_zero n two_ne_zero) (hsum.trans (mul_one _).symm)

/-- Over any prefix-free set `S : Set (List Bool)`, a semimeasure `ν` is summable in `ℝ`. -/
theorem IsSemimeasure.summable_prefixFree {ν : List Bool → ℝ} (hν : IsSemimeasure ν)
    {S : Set (List Bool)} (hS : IsPrefixFree S) : Summable (fun x : S ↦ ν x.val) :=
  (hν.isSupermartingale_two_pow_mul.summable_two_inv_pow_mul hS).congr fun x ↦ by
    rw [← mul_assoc, ← mul_pow, inv_mul_cancel₀ two_ne_zero, one_pow, one_mul]

/-- Over any prefix-free set `S : Set (List Bool)`, `∑' x : S, ν x.val ≤ ν []`. -/
theorem IsSemimeasure.tsum_prefixFree_le_nil {ν : List Bool → ℝ} (hν : IsSemimeasure ν)
    {S : Set (List Bool)} (hS : IsPrefixFree S) : (∑' x : S, ν x.val) ≤ ν [] := by
  have hle := hν.isSupermartingale_two_pow_mul.tsum_two_inv_pow_mul_le hS
  have heq : (fun x : S ↦ (2 : ℝ)⁻¹ ^ x.val.length * ((2 : ℝ) ^ x.val.length * ν x.val)) =
      fun x : S ↦ ν x.val := by
    ext x; rw [← mul_assoc, ← mul_pow, inv_mul_cancel₀ two_ne_zero, one_pow, one_mul]
  simpa [heq] using hle

/-- Over any prefix-free set `S : Set (List Bool)`, `∑' x : S, ν x.val ≤ 1`. -/
theorem IsSemimeasure.tsum_prefixFree_le_one {ν : List Bool → ℝ} (hν : IsSemimeasure ν)
    {S : Set (List Bool)} (hS : IsPrefixFree S) : (∑' x : S, ν x.val) ≤ 1 :=
  (hν.tsum_prefixFree_le_nil hS).trans hν.nil_le_one

end Semimeasures

section MixtureAndBenchmarks

/-- Countable weighted mixture `∑' i : ℕ, w i * ν i x` of a family `ν : ℕ → List Bool → ℝ`. -/
@[expose] noncomputable def mixtureSemimeasure (w : ℕ → ℝ) (ν : ℕ → List Bool → ℝ)
    (x : List Bool) : ℝ :=
  ∑' i : ℕ, w i * ν i x

/-- Definitional unfolding of `Computability.mixtureSemimeasure`. -/
theorem mixtureSemimeasure_def (w : ℕ → ℝ) (ν : ℕ → List Bool → ℝ) :
    mixtureSemimeasure w ν = fun x ↦ ∑' i : ℕ, w i * ν i x := rfl

/-- Pointwise evaluation of `Computability.mixtureSemimeasure`. -/
@[simp, grind =] theorem mixtureSemimeasure_apply (w : ℕ → ℝ) (ν : ℕ → List Bool → ℝ)
    (x : List Bool) : mixtureSemimeasure w ν x = ∑' i : ℕ, w i * ν i x := rfl

/-- If `w` is nonnegative and summable and each `ν i` is a semimeasure, `i ↦ w i * ν i x` is
summable in `ℝ` at every `x : List Bool`. -/
theorem summable_mixtureSemimeasure {w : ℕ → ℝ} {ν : ℕ → List Bool → ℝ}
    (hw_nonneg : ∀ i : ℕ, 0 ≤ w i) (hw_sum : Summable w)
    (hν : ∀ i : ℕ, IsSemimeasure (ν i)) (x : List Bool) :
    Summable (fun i : ℕ ↦ w i * ν i x) :=
  Summable.of_nonneg_of_le (fun i ↦ mul_nonneg (hw_nonneg i) ((hν i).nonneg x))
    (fun i ↦ mul_le_of_le_one_right (hw_nonneg i) ((hν i).le_one x)) hw_sum

/-- If `w` is nonnegative and summable with `∑' i, w i ≤ 1` and each `ν i` is a semimeasure, then
`mixtureSemimeasure w ν` is a semimeasure. -/
theorem isSemimeasure_mixtureSemimeasure {w : ℕ → ℝ} {ν : ℕ → List Bool → ℝ}
    (hw_nonneg : ∀ i : ℕ, 0 ≤ w i) (hw_sum : Summable w)
    (hw_tsum : ∑' i : ℕ, w i ≤ 1) (hν : ∀ i : ℕ, IsSemimeasure (ν i)) :
    IsSemimeasure (mixtureSemimeasure w ν) := by
  rw [isSemimeasure_iff]; refine ⟨?_, fun x ↦ ?_, fun x ↦ ?_⟩
  · rw [mixtureSemimeasure_apply]
    exact ((summable_mixtureSemimeasure hw_nonneg hw_sum hν []).tsum_le_tsum
      (fun i ↦ mul_le_of_le_one_right (hw_nonneg i) (hν i).nil_le_one) hw_sum).trans hw_tsum
  · rw [mixtureSemimeasure_apply]
    exact tsum_nonneg fun i ↦ mul_nonneg (hw_nonneg i) ((hν i).nonneg x)
  · simp only [mixtureSemimeasure_apply]
    have hsf := summable_mixtureSemimeasure hw_nonneg hw_sum hν (x ++ [false])
    have hst := summable_mixtureSemimeasure hw_nonneg hw_sum hν (x ++ [true])
    have hsx := summable_mixtureSemimeasure hw_nonneg hw_sum hν x
    calc (∑' i : ℕ, w i * ν i (x ++ [false])) + ∑' i : ℕ, w i * ν i (x ++ [true])
        = ∑' i : ℕ, (w i * ν i (x ++ [false]) + w i * ν i (x ++ [true])) :=
          (hsf.tsum_add hst).symm
      _ ≤ ∑' i : ℕ, w i * ν i x :=
          (hsf.add hst).tsum_le_tsum (fun i ↦ by
            rw [← mul_add]
            exact mul_le_mul_of_nonneg_left ((hν i).step_le x) (hw_nonneg i)) hsx

/-- If `w` is nonnegative and summable with `∑' i, w i = 1` and each `μ i` is a cylinder
probability measure, then `mixtureSemimeasure w μ` is a cylinder probability measure. -/
theorem isCylinderProbMeasure_mixtureSemimeasure {w : ℕ → ℝ} {μ : ℕ → List Bool → ℝ}
    (hw_nonneg : ∀ i : ℕ, 0 ≤ w i) (hw_sum : Summable w)
    (hw_tsum : ∑' i : ℕ, w i = 1) (hμ : ∀ i : ℕ, IsCylinderProbMeasure (μ i)) :
    IsCylinderProbMeasure (mixtureSemimeasure w μ) := by
  have hsemi : ∀ i : ℕ, IsSemimeasure (μ i) := fun i ↦ (hμ i).isSemimeasure
  rw [isCylinderProbMeasure_iff]; refine ⟨?_, fun x ↦ ?_, fun x ↦ ?_⟩
  · rw [mixtureSemimeasure_apply]; simp_rw [(hμ _).nil_eq_one, mul_one]; exact hw_tsum
  · rw [mixtureSemimeasure_apply]
    exact tsum_nonneg fun i ↦ mul_nonneg (hw_nonneg i) ((hμ i).nonneg x)
  · simp only [mixtureSemimeasure_apply]
    have hsf := summable_mixtureSemimeasure hw_nonneg hw_sum hsemi (x ++ [false])
    have hst := summable_mixtureSemimeasure hw_nonneg hw_sum hsemi (x ++ [true])
    calc (∑' i : ℕ, w i * μ i (x ++ [false])) + ∑' i : ℕ, w i * μ i (x ++ [true])
        = ∑' i : ℕ, (w i * μ i (x ++ [false]) + w i * μ i (x ++ [true])) :=
          (hsf.tsum_add hst).symm
      _ = ∑' i : ℕ, w i * μ i x := tsum_congr fun i ↦ by rw [← mul_add, (hμ i).step_eq x]

/-- Multiplicative dominance `w j * ν j x ≤ mixtureSemimeasure w ν x` over each component. -/
theorem mul_le_mixtureSemimeasure {w : ℕ → ℝ} {ν : ℕ → List Bool → ℝ}
    (hw_nonneg : ∀ i : ℕ, 0 ≤ w i) (hw_sum : Summable w)
    (hν : ∀ i : ℕ, IsSemimeasure (ν i)) (j : ℕ) (x : List Bool) :
    w j * ν j x ≤ mixtureSemimeasure w ν x := by
  rw [mixtureSemimeasure_apply]
  exact (summable_mixtureSemimeasure hw_nonneg hw_sum hν x).le_tsum j fun i _ ↦
    mul_nonneg (hw_nonneg i) ((hν i).nonneg x)

/-- Every Borel probability measure `P` on Cantor space `ℕ → Bool` induces a cylinder probability
measure `x ↦ P.real (PiNat.wordCylinder x)`. -/
theorem isCylinderProbMeasure_measureReal_wordCylinder (P : MeasureTheory.Measure (ℕ → Bool))
    [MeasureTheory.IsProbabilityMeasure P] :
    IsCylinderProbMeasure (fun x : List Bool ↦ P.real (PiNat.wordCylinder x)) := by
  rw [isCylinderProbMeasure_iff]
  refine ⟨?_, fun _ ↦ MeasureTheory.measureReal_nonneg, fun x ↦ ?_⟩
  · rw [PiNat.wordCylinder_nil, MeasureTheory.probReal_univ]
  · rw [wordCylinder_eq_union_children x,
      MeasureTheory.measureReal_union (disjoint_wordCylinder_children x)
        (PiNat.measurableSet_wordCylinder _), eq_comm]

/-- The uniform dyadic assignment `x ↦ 2⁻¹ ^ x.length` is a cylinder probability measure. -/
theorem isCylinderProbMeasure_two_inv_pow_length :
    IsCylinderProbMeasure (fun x : List Bool ↦ (2 : ℝ)⁻¹ ^ x.length) := by
  simpa only [fairCoinMeasure_real_wordCylinder] using
    isCylinderProbMeasure_measureReal_wordCylinder fairCoinMeasure

private lemma isLeftCE_two_inv_pow_comp {f : List Bool → ℕ} (hf : Computable f) :
    IsLeftCE (fun x : List Bool ↦ (2 : ℝ)⁻¹ ^ f x) := by
  have hce := isLeftCE_ratCast.comp (computable_rat_pow.comp (Computable.const (2⁻¹ : ℚ)) hf)
  have heq : (fun x : List Bool ↦ (((2⁻¹ : ℚ) ^ f x : ℚ) : ℝ)) =
      fun x : List Bool ↦ (2 : ℝ)⁻¹ ^ f x := by ext x; push_cast; rfl
  rwa [heq] at hce

/-- The uniform dyadic measure `x ↦ 2⁻¹ ^ x.length` is a left-c.e. semimeasure. -/
theorem isCESemimeasure_two_inv_pow_length :
    IsCESemimeasure (fun x : List Bool ↦ (2 : ℝ)⁻¹ ^ x.length) :=
  isCESemimeasure_iff.mpr ⟨isCylinderProbMeasure_two_inv_pow_length.isSemimeasure,
    isLeftCE_two_inv_pow_comp Primrec.list_length.to_comp⟩

/-- The defective dyadic function `x ↦ 2⁻¹ ^ (x.length + 1)` is a left-c.e. semimeasure. -/
theorem isCESemimeasure_two_inv_pow_length_succ :
    IsCESemimeasure (fun x : List Bool ↦ (2 : ℝ)⁻¹ ^ (x.length + 1)) := by
  refine isCESemimeasure_iff.mpr ⟨isSemimeasure_iff.mpr ⟨by norm_num, fun _ ↦ by positivity,
    fun x ↦ ?_⟩, isLeftCE_two_inv_pow_comp (Primrec.succ.comp Primrec.list_length).to_comp⟩
  simp only [List.length_append, List.length_singleton, pow_succ]
  have hpow : (0 : ℝ) ≤ (2 : ℝ)⁻¹ ^ x.length := by positivity
  linarith

/-- The defective dyadic semimeasure `x ↦ 2⁻¹ ^ (x.length + 1)` is not a cylinder probability
measure. -/
theorem not_isCylinderProbMeasure_two_inv_pow_length_succ :
    ¬ IsCylinderProbMeasure (fun x : List Bool ↦ (2 : ℝ)⁻¹ ^ (x.length + 1)) := by
  intro hμ; have hnil := hμ.nil_eq_one; norm_num at hnil

/-- Non-vacuity witness: there exists a cylinder probability measure on `List Bool`. -/
theorem exists_isCylinderProbMeasure : ∃ μ : List Bool → ℝ, IsCylinderProbMeasure μ :=
  ⟨fun x ↦ (2 : ℝ)⁻¹ ^ x.length, isCylinderProbMeasure_two_inv_pow_length⟩

/-- Separation witness: there exists a left-c.e. semimeasure that is not a cylinder probability
measure. -/
theorem exists_isCESemimeasure_not_isCylinderProbMeasure :
    ∃ ν : List Bool → ℝ, IsCESemimeasure ν ∧ ¬ IsCylinderProbMeasure ν :=
  ⟨fun x ↦ (2 : ℝ)⁻¹ ^ (x.length + 1), isCESemimeasure_two_inv_pow_length_succ,
    not_isCylinderProbMeasure_two_inv_pow_length_succ⟩

/-- Non-tautology witness: there exists a function `List Bool → ℝ` that is not a semimeasure. -/
theorem exists_not_isSemimeasure : ∃ ν : List Bool → ℝ, ¬ IsSemimeasure ν :=
  ⟨fun _ ↦ 2, fun hν ↦ by linarith [hν.nil_le_one]⟩

end MixtureAndBenchmarks

end Computability
