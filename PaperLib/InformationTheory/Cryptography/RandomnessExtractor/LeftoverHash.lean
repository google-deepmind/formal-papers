module

public import PaperLib.InformationTheory.Cryptography.RandomnessExtractor.Defs
public import PaperLib.InformationTheory.Cryptography.RandomnessExtractor.UniversalHash
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Basic.Real.Basic

import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Leftover Hash Lemma

Collision probability, the $\ell_2$-to-total-variation bound, and the Impagliazzo–Levin–Luby
Leftover Hash Lemma for universal hash families and dyadic universal hash collections on finite
alphabets, proved under standard Lean axioms, together with concrete finite-field extraction over
`GaloisField 2 n` and threshold sharpness lower bounds.

## Main declarations

- `PaperLib.InformationTheory.pmfCollisionProb`, `PaperLib.InformationTheory.pmfCollisionProb_def`,
  `PaperLib.InformationTheory.pmfCollisionProb_nonneg`,
  `PaperLib.InformationTheory.pmfCollisionProb_le_one`,
  `PaperLib.InformationTheory.sum_sq_sub_inv_card_eq_pmfCollisionProb_sub`,
  `PaperLib.InformationTheory.inv_card_le_pmfCollisionProb`,
  `PaperLib.InformationTheory.pmfCollisionProb_uniformFintype`,
  `PaperLib.InformationTheory.pmfCollisionProb_le_pmfMaxProb`,
  `PaperLib.InformationTheory.pmfCollisionProb_le_two_rpow_neg_minEntropy`,
  `PaperLib.InformationTheory.IsMinEntropySource.pmfCollisionProb_le`,
  `PaperLib.InformationTheory.statisticalDistance_uniformFintype_le_half_sqrt`.
- `PaperLib.InformationTheory.hashExtractor`, `PaperLib.InformationTheory.hashExtractor_def`,
  `PaperLib.InformationTheory.hashExtractor_apply`,
  `PaperLib.InformationTheory.pmfCollisionProb_extractorJointPMF_hashExtractor_le`.
- `PaperLib.InformationTheory.IsUniversalHashFamily.statisticalDistance_hashExtractor_le`,
  `PaperLib.InformationTheory.IsUniversalHashFamily.isStrongSeededExtractor_of_card_le`,
  `PaperLib.InformationTheory.IsUniversalHashFamily.isStrongSeededExtractor_half_of_two_pow`,
  `PaperLib.InformationTheory.IsUniversalHashFinset.nonempty_coe`,
  `PaperLib.InformationTheory.IsUniversalHashFinset.isStrongSeededExtractor_half_of_two_pow`,
  `PaperLib.InformationTheory.IsUniversalHashFinset.isStrongSeededExtractor_half_of_equiv`,
  `PaperLib.InformationTheory.isStrongSeededExtractor_gfLinearHashProj`.
- `PaperLib.InformationTheory.exists_isMinEntropySource_statisticalDistance_ge`,
  `PaperLib.InformationTheory.not_isStrongSeededExtractor_of_lt_card`.

## References

* Hayder Tirmazi, *Random Number Generation from Pulsars*, arXiv:2502.18430 (2025) (source
  licensed under CC BY 4.0).
-/

public section

noncomputable section

open scoped BigOperators ENNReal

namespace PaperLib.InformationTheory

/-! ### Collision probability and $\ell_2$-to-TV bound -/

section CollisionProb

/-- Collision probability $\sum_{u \in U} p(u)^2$ of a probability mass function `p` on a finite
type `U`. -/
def pmfCollisionProb {U : Type*} [Fintype U] (p : PMF U) : ℝ :=
  ∑ u : U, (p u).toReal ^ 2

/-- Definitional unfolding of `pmfCollisionProb`. -/
lemma pmfCollisionProb_def {U : Type*} [Fintype U] (p : PMF U) :
    pmfCollisionProb p = ∑ u : U, (p u).toReal ^ 2 := by rfl

/-- Collision probability is nonnegative. -/
theorem pmfCollisionProb_nonneg {U : Type*} [Fintype U] (p : PMF U) :
    0 ≤ pmfCollisionProb p := by
  rw [pmfCollisionProb_def]
  exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- Collision probability is at most `1`. -/
theorem pmfCollisionProb_le_one {U : Type*} [Fintype U] (p : PMF U) :
    pmfCollisionProb p ≤ 1 := by
  rw [pmfCollisionProb_def]
  calc
    ∑ u : U, (p u).toReal ^ 2 ≤ ∑ u : U, (p u).toReal := by
      refine Finset.sum_le_sum fun u _ ↦ ?_
      have h0 : 0 ≤ (p u).toReal := ENNReal.toReal_nonneg
      have h1 : (p u).toReal ≤ 1 := ENNReal.toReal_mono ENNReal.one_ne_top (p.coe_le_one u)
      nlinarith
    _ = 1 := p.sum_toReal_eq_one

/-- Centered $\ell_2$ identity: the squared $\ell_2$ distance from `q` to the uniform distribution
on `Z` equals `pmfCollisionProb q - (Fintype.card Z : ℝ)⁻¹`. -/
theorem sum_sq_sub_inv_card_eq_pmfCollisionProb_sub {Z : Type*} [Fintype Z] [Nonempty Z]
    (q : PMF Z) :
    ∑ z : Z, ((q z).toReal - (Fintype.card Z : ℝ)⁻¹) ^ 2 =
      pmfCollisionProb q - (Fintype.card Z : ℝ)⁻¹ := by
  have hcard_ne : (Fintype.card Z : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hexpand : ∀ z : Z, ((q z).toReal - (Fintype.card Z : ℝ)⁻¹) ^ 2 =
      (q z).toReal ^ 2 - 2 * (Fintype.card Z : ℝ)⁻¹ * (q z).toReal +
        ((Fintype.card Z : ℝ)⁻¹) ^ 2 := fun z ↦ by ring
  simp_rw [hexpand, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul, q.sum_toReal_eq_one, ← pmfCollisionProb_def]
  field_simp
  ring

/-- The uniform distribution minimizes collision probability on `Z`:
`(Fintype.card Z : ℝ)⁻¹ ≤ pmfCollisionProb q`. -/
theorem inv_card_le_pmfCollisionProb {Z : Type*} [Fintype Z] [Nonempty Z] (q : PMF Z) :
    (Fintype.card Z : ℝ)⁻¹ ≤ pmfCollisionProb q := by
  have hnonneg : 0 ≤ ∑ z : Z, ((q z).toReal - (Fintype.card Z : ℝ)⁻¹) ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  rw [sum_sq_sub_inv_card_eq_pmfCollisionProb_sub] at hnonneg
  linarith

/-- Collision probability of `PMF.uniformFintype Z` equals `(Fintype.card Z : ℝ)⁻¹`. -/
@[simp, grind =]
theorem pmfCollisionProb_uniformFintype {Z : Type*} [Fintype Z] [Nonempty Z] :
    pmfCollisionProb (PMF.uniformFintype Z) = (Fintype.card Z : ℝ)⁻¹ := by
  have hcard_ne : (Fintype.card Z : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [pmfCollisionProb_def]
  simp only [PMF.uniformFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  field_simp

/-- Collision probability of `p` is at most its maximum point mass `pmfMaxProb p`. -/
theorem pmfCollisionProb_le_pmfMaxProb {U : Type*} [Fintype U] [Nonempty U] (p : PMF U) :
    pmfCollisionProb p ≤ pmfMaxProb p := by
  rw [pmfCollisionProb_def]
  calc
    ∑ u : U, (p u).toReal ^ 2 = ∑ u : U, (p u).toReal * (p u).toReal :=
      Finset.sum_congr rfl fun u _ ↦ sq _
    _ ≤ ∑ u : U, (p u).toReal * pmfMaxProb p :=
      Finset.sum_le_sum fun u _ ↦ mul_le_mul_of_nonneg_left (le_pmfMaxProb p u)
        ENNReal.toReal_nonneg
    _ = (∑ u : U, (p u).toReal) * pmfMaxProb p := (Finset.sum_mul Finset.univ _ _).symm
    _ = pmfMaxProb p := by rw [p.sum_toReal_eq_one, one_mul]

/-- Any `k`-source `p` has collision probability at most `2 ^ (-k)`. -/
theorem IsMinEntropySource.pmfCollisionProb_le {U : Type*} [Fintype U] [Nonempty U]
    {k : ℝ} {p : PMF U} (hp : IsMinEntropySource k p) :
    pmfCollisionProb p ≤ (2 : ℝ) ^ (-k) :=
  (pmfCollisionProb_le_pmfMaxProb p).trans ((isMinEntropySource_iff_pmfMaxProb_le k p).mp hp)

/-- Collision probability of `p` is at most `2 ^ (-pmfMinEntropyBits p)`. -/
theorem pmfCollisionProb_le_two_rpow_neg_minEntropy {U : Type*} [Fintype U] [Nonempty U]
    (p : PMF U) :
    pmfCollisionProb p ≤ (2 : ℝ) ^ (-pmfMinEntropyBits p) :=
  IsMinEntropySource.pmfCollisionProb_le ((isMinEntropySource_iff _ p).mpr le_rfl)

/-- $\ell_2$-to-total-variation bound: the statistical distance between `q` and
`PMF.uniformFintype Z` is at most `(1 / 2) * √(|Z| * pmfCollisionProb q - 1)`. -/
theorem statisticalDistance_uniformFintype_le_half_sqrt {Z : Type*} [Fintype Z] [Nonempty Z]
    (q : PMF Z) :
    Computability.statisticalDistance q (PMF.uniformFintype Z) ≤
      (1 / 2 : ℝ) * Real.sqrt ((Fintype.card Z : ℝ) * pmfCollisionProb q - 1) := by
  have hcard_ne : (Fintype.card Z : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  let S : ℝ := ∑ z : Z, |(q z).toReal - (Fintype.card Z : ℝ)⁻¹|
  have hS_nonneg : 0 ≤ S := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have hcs : S ^ 2 ≤ (Fintype.card Z : ℝ) * pmfCollisionProb q - 1 := by
    have h1 := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset Z)
      (fun z ↦ |(q z).toReal - (Fintype.card Z : ℝ)⁻¹|) (fun _ ↦ (1 : ℝ))
    simp only [mul_one, one_pow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, sq_abs] at h1
    rw [sum_sq_sub_inv_card_eq_pmfCollisionProb_sub] at h1
    refine h1.trans_eq ?_
    field_simp
  have hsqrt : S ≤ Real.sqrt ((Fintype.card Z : ℝ) * pmfCollisionProb q - 1) := by
    rw [← Real.sqrt_sq hS_nonneg]
    exact Real.sqrt_le_sqrt hcs
  rw [Computability.statisticalDistance_def]
  have hsum : ∑ z : Z, |(q z).toReal - (PMF.uniformFintype Z z).toReal| = S := by
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    simp [PMF.uniformFintype_apply]
  rw [hsum]
  exact mul_le_mul_of_nonneg_left hsqrt (by norm_num)

end CollisionProb

/-! ### Hash extractor and joint collision probability -/

section HashExtractor

/-- View an indexed hash family `H : S → U → V` as a two-argument seeded extractor
`U → S → V` taking input `x : U` and seed `s : S`. -/
def hashExtractor {U S V : Type*} (H : S → U → V) : U → S → V :=
  fun x s ↦ H s x

/-- Definitional unfolding of `hashExtractor`. -/
lemma hashExtractor_def {U S V : Type*} (H : S → U → V) :
    hashExtractor H = fun x s ↦ H s x := by rfl

/-- Pointwise evaluation of `hashExtractor`. -/
@[simp, grind =]
lemma hashExtractor_apply {U S V : Type*} (H : S → U → V) (x : U) (s : S) :
    hashExtractor H x s = H s x := by rfl

private lemma toReal_map_sq {U V : Type*} [Fintype U] [DecidableEq V]
    (p : PMF U) (f : U → V) (v : V) :
    ((p.map f) v).toReal ^ 2 =
      ∑ x₁ : U, ∑ x₂ : U,
        if f x₁ = v ∧ f x₂ = v then (p x₁).toReal * (p x₂).toReal else 0 := by
  have hmap : ((p.map f) v).toReal = ∑ x : U, if f x = v then (p x).toReal else 0 := by
    rw [PMF.map_apply, tsum_fintype, ENNReal.toReal_sum]
    · refine Finset.sum_congr rfl fun x _ ↦ ?_
      by_cases h : f x = v
      · simp [h]
      · simp [h, Ne.symm h]
    · intro x _
      by_cases h : v = f x <;> simp [h, p.apply_ne_top x]
  rw [hmap, sq, Finset.sum_mul]
  refine Finset.sum_congr rfl fun x₁ _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun x₂ _ ↦ ?_
  by_cases h1 : f x₁ = v <;> by_cases h2 : f x₂ = v <;> simp [h1, h2]

private lemma sum_ite_eq_and_eq {U V : Type*} [Fintype V] [DecidableEq V]
    (g : U → V) (x₁ x₂ : U) (c : ℝ) :
    ∑ v : V, (if g x₁ = v ∧ g x₂ = v then c else 0) = if g x₁ = g x₂ then c else 0 := by
  by_cases h : g x₁ = g x₂
  · simp [h]
  · simp only [ite_eq_right_iff.mpr (fun h' ↦ absurd h' h)]
    refine Finset.sum_eq_zero fun v _ ↦ ?_
    exact ite_eq_right_iff.mpr fun ⟨h1, h2⟩ ↦ absurd (h1.trans h2.symm) h

/-- Joint collision probability bound for universal hashing: for any universal hash family
`H : S → U → V` and source `p : PMF U`, the collision probability of `(H_S(X), S)` is at most
`(1 + (|V| - 1) * pmfCollisionProb p) / (|S| * |V|)`. -/
theorem pmfCollisionProb_extractorJointPMF_hashExtractor_le {U S V : Type*}
    [Fintype U] [Fintype S] [Nonempty S] [Fintype V] [Nonempty V]
    {H : S → U → V} (hH : IsUniversalHashFamily H) (p : PMF U) :
    pmfCollisionProb (extractorJointPMF (hashExtractor H) p) ≤
      (1 + ((Fintype.card V : ℝ) - 1) * pmfCollisionProb p) /
        ((Fintype.card S : ℝ) * (Fintype.card V : ℝ)) := by
  classical
  have hS_ne : (Fintype.card S : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hexpand : pmfCollisionProb (extractorJointPMF (hashExtractor H) p) =
      (Fintype.card S : ℝ)⁻¹ *
        ∑ x₁ : U, ∑ x₂ : U,
          (((Finset.univ.filter fun s : S ↦ H s x₁ = H s x₂).card : ℝ) / Fintype.card S) *
            ((p x₁).toReal * (p x₂).toReal) := by
    rw [pmfCollisionProb_def, Fintype.sum_prod_type, Finset.sum_comm]
    have hterm : ∀ (s : S) (v : V),
        (extractorJointPMF (hashExtractor H) p (v, s)).toReal ^ 2 =
          ((Fintype.card S : ℝ)⁻¹) ^ 2 *
            ∑ x₁ : U, ∑ x₂ : U,
              if H s x₁ = v ∧ H s x₂ = v then (p x₁).toReal * (p x₂).toReal else 0 := by
      intro s v
      rw [extractorJointPMF_apply, ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast,
        mul_pow, mul_comm _ (((Fintype.card S : ℝ)⁻¹) ^ 2)]
      congr 1
      simpa [hashExtractor_apply] using toReal_map_sq p (fun u ↦ H s u) v
    simp_rw [hterm, ← Finset.mul_sum]
    have hswapV : ∀ s : S,
        (∑ v : V, ∑ x₁ : U, ∑ x₂ : U,
          if H s x₁ = v ∧ H s x₂ = v then (p x₁).toReal * (p x₂).toReal else 0) =
        ∑ x₁ : U, ∑ x₂ : U,
          if H s x₁ = H s x₂ then (p x₁).toReal * (p x₂).toReal else 0 := by
      intro s
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x₁ _ ↦ ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x₂ _ ↦ sum_ite_eq_and_eq (H s) x₁ x₂ _
    simp_rw [hswapV]
    rw [Finset.sum_comm]
    have hswapS :
        (∑ x₁ : U, ∑ s : S, ∑ x₂ : U,
          if H s x₁ = H s x₂ then (p x₁).toReal * (p x₂).toReal else 0) =
        ∑ x₁ : U, ∑ x₂ : U,
          ((Finset.univ.filter fun s : S ↦ H s x₁ = H s x₂).card : ℝ) *
            ((p x₁).toReal * (p x₂).toReal) := by
      refine Finset.sum_congr rfl fun x₁ _ ↦ ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x₂ _ ↦ ?_
      rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
    rw [hswapS, sq, mul_assoc]
    congr 1
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x₁ _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x₂ _ ↦ ?_
    ring
  rw [hexpand]
  have hpoint : ∀ x₁ x₂ : U,
      (((Finset.univ.filter fun s : S ↦ H s x₁ = H s x₂).card : ℝ) / Fintype.card S) *
          ((p x₁).toReal * (p x₂).toReal) ≤
        (Fintype.card V : ℝ)⁻¹ * ((p x₁).toReal * (p x₂).toReal) +
          if x₁ = x₂ then (1 - (Fintype.card V : ℝ)⁻¹) * (p x₁).toReal ^ 2 else 0 := by
    intro x₁ x₂
    by_cases h : x₁ = x₂
    · subst h
      simp only [Finset.filter_true, Finset.card_univ, div_self hS_ne, one_mul, ↓reduceIte]
      apply le_of_eq
      ring
    · simp only [ite_eq_right_iff.mpr (fun h' ↦ absurd h' h), add_zero]
      refine mul_le_mul_of_nonneg_right ?_
        (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
      have hdiv := (isUniversalHashFamily_iff_div_le.mp hH) x₁ x₂ h
      rwa [one_div] at hdiv
  have hsum_bound :
      ∑ x₁ : U, ∑ x₂ : U,
          (((Finset.univ.filter fun s : S ↦ H s x₁ = H s x₂).card : ℝ) / Fintype.card S) *
            ((p x₁).toReal * (p x₂).toReal) ≤
        (Fintype.card V : ℝ)⁻¹ + (1 - (Fintype.card V : ℝ)⁻¹) * pmfCollisionProb p := by
    calc
      ∑ x₁ : U, ∑ x₂ : U,
          (((Finset.univ.filter fun s : S ↦ H s x₁ = H s x₂).card : ℝ) / Fintype.card S) *
            ((p x₁).toReal * (p x₂).toReal)
          ≤ ∑ x₁ : U, ∑ x₂ : U,
              ((Fintype.card V : ℝ)⁻¹ * ((p x₁).toReal * (p x₂).toReal) +
                if x₁ = x₂ then (1 - (Fintype.card V : ℝ)⁻¹) * (p x₁).toReal ^ 2 else 0) :=
            Finset.sum_le_sum fun x₁ _ ↦ Finset.sum_le_sum fun x₂ _ ↦ hpoint x₁ x₂
      _ = (Fintype.card V : ℝ)⁻¹ * ((∑ x₁ : U, (p x₁).toReal) * (∑ x₂ : U, (p x₂).toReal)) +
            (1 - (Fintype.card V : ℝ)⁻¹) * ∑ x₁ : U, (p x₁).toReal ^ 2 := by
          simp_rw [Finset.sum_add_distrib]
          have h1 :
              (∑ x₁ : U, ∑ x₂ : U, (Fintype.card V : ℝ)⁻¹ * ((p x₁).toReal * (p x₂).toReal)) =
                (Fintype.card V : ℝ)⁻¹ *
                  ((∑ x₁ : U, (p x₁).toReal) * (∑ x₂ : U, (p x₂).toReal)) := by
            simp_rw [← Finset.mul_sum, Finset.sum_mul]
          have h2 :
              (∑ x₁ : U, ∑ x₂ : U,
                  if x₁ = x₂ then (1 - (Fintype.card V : ℝ)⁻¹) * (p x₁).toReal ^ 2 else 0) =
                (1 - (Fintype.card V : ℝ)⁻¹) * ∑ x₁ : U, (p x₁).toReal ^ 2 := by
            simp [← Finset.mul_sum]
          rw [h1, h2]
      _ = (Fintype.card V : ℝ)⁻¹ + (1 - (Fintype.card V : ℝ)⁻¹) * pmfCollisionProb p := by
          rw [p.sum_toReal_eq_one, mul_one, mul_one, pmfCollisionProb_def]
  calc
    (Fintype.card S : ℝ)⁻¹ *
        ∑ x₁ : U, ∑ x₂ : U,
          (((Finset.univ.filter fun s : S ↦ H s x₁ = H s x₂).card : ℝ) / Fintype.card S) *
            ((p x₁).toReal * (p x₂).toReal)
        ≤ (Fintype.card S : ℝ)⁻¹ *
            ((Fintype.card V : ℝ)⁻¹ + (1 - (Fintype.card V : ℝ)⁻¹) * pmfCollisionProb p) :=
          mul_le_mul_of_nonneg_left hsum_bound (inv_nonneg.mpr (Nat.cast_nonneg _))
    _ = (1 + ((Fintype.card V : ℝ) - 1) * pmfCollisionProb p) /
          ((Fintype.card S : ℝ) * (Fintype.card V : ℝ)) := by
        field_simp

end HashExtractor

/-! ### Leftover Hash Lemma -/

section LeftoverHashLemma

private lemma uniformFintype_prod_eq {V S : Type*} [Fintype V] [Nonempty V]
    [Fintype S] [Nonempty S] :
    (PMF.uniformFintype V).prod (PMF.uniformFintype S) = PMF.uniformFintype (V × S) := by
  ext ⟨v, s⟩
  simp only [PMF.prod_apply, PMF.uniformFintype_apply, Fintype.card_prod, Nat.cast_mul]
  rw [ENNReal.mul_inv (Or.inr (ENNReal.natCast_ne_top _)) (Or.inl (ENNReal.natCast_ne_top _)),
    mul_comm]

/-- Leftover Hash Lemma (statistical distance form): for any universal hash family `H : S → U → V`
and source `p : PMF U`, the joint output-seed law `(H_S(X), S)` is within statistical distance
`(1 / 2) * √(|V| * 2 ^ (-pmfMinEntropyBits p))` of the product uniform distribution on `V × S`. -/
theorem IsUniversalHashFamily.statisticalDistance_hashExtractor_le {U S V : Type*}
    [Fintype U] [Nonempty U] [Fintype S] [Nonempty S] [Fintype V] [Nonempty V]
    {H : S → U → V} (hH : IsUniversalHashFamily H) (p : PMF U) :
    Computability.statisticalDistance (extractorJointPMF (hashExtractor H) p)
        ((PMF.uniformFintype V).prod (PMF.uniformFintype S)) ≤
      (1 / 2 : ℝ) * Real.sqrt ((Fintype.card V : ℝ) * (2 : ℝ) ^ (-pmfMinEntropyBits p)) := by
  have hS_ne : (Fintype.card S : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hV_ne : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [uniformFintype_prod_eq]
  refine (statisticalDistance_uniformFintype_le_half_sqrt _).trans ?_
  refine mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) (by norm_num)
  have hcoll := pmfCollisionProb_extractorJointPMF_hashExtractor_le hH p
  have hSV_nonneg : (0 : ℝ) ≤ (Fintype.card (V × S) : ℝ) := Nat.cast_nonneg _
  calc
    (Fintype.card (V × S) : ℝ) * pmfCollisionProb (extractorJointPMF (hashExtractor H) p) - 1
        ≤ (Fintype.card (V × S) : ℝ) *
            ((1 + ((Fintype.card V : ℝ) - 1) * pmfCollisionProb p) /
              ((Fintype.card S : ℝ) * (Fintype.card V : ℝ))) - 1 := by
          linarith [mul_le_mul_of_nonneg_left hcoll hSV_nonneg]
    _ = ((Fintype.card V : ℝ) - 1) * pmfCollisionProb p := by
          rw [Fintype.card_prod, Nat.cast_mul]
          field_simp
          ring
    _ ≤ (Fintype.card V : ℝ) * pmfCollisionProb p := by
          nlinarith [pmfCollisionProb_nonneg p]
    _ ≤ (Fintype.card V : ℝ) * (2 : ℝ) ^ (-pmfMinEntropyBits p) :=
          mul_le_mul_of_nonneg_left (pmfCollisionProb_le_two_rpow_neg_minEntropy p)
            (Nat.cast_nonneg _)

/-- Leftover Hash Lemma (strong extractor form via cardinality bound): if `H : S → U → V` is a
universal hash family, `0 ≤ ε`, and `|V| ≤ 4 * ε ^ 2 * 2 ^ k`, then `hashExtractor H` is a
strong `(k, ε)`-seeded extractor. -/
theorem IsUniversalHashFamily.isStrongSeededExtractor_of_card_le {U S V : Type*}
    [Fintype U] [Nonempty U] [Fintype S] [Nonempty S] [Fintype V] [Nonempty V]
    {H : S → U → V} (hH : IsUniversalHashFamily H) {k ε : ℝ} (hε : 0 ≤ ε)
    (hV : (Fintype.card V : ℝ) ≤ 4 * ε ^ 2 * (2 : ℝ) ^ k) :
    IsStrongSeededExtractor k ε (hashExtractor H) := by
  rw [isStrongSeededExtractor_iff]
  intro p hp
  rw [isMinEntropySource_iff] at hp
  refine (hH.statisticalDistance_hashExtractor_le p).trans ?_
  have hrpow : (2 : ℝ) ^ (-pmfMinEntropyBits p) ≤ (2 : ℝ) ^ (-k) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) (neg_le_neg hp)
  have hinside : (Fintype.card V : ℝ) * (2 : ℝ) ^ (-pmfMinEntropyBits p) ≤ (2 * ε) ^ 2 := by
    calc
      (Fintype.card V : ℝ) * (2 : ℝ) ^ (-pmfMinEntropyBits p)
          ≤ (4 * ε ^ 2 * (2 : ℝ) ^ k) * (2 : ℝ) ^ (-k) :=
            mul_le_mul hV hrpow (Real.rpow_nonneg zero_le_two _) (by positivity)
      _ = (2 * ε) ^ 2 * ((2 : ℝ) ^ k * (2 : ℝ) ^ (-k)) := by ring
      _ = (2 * ε) ^ 2 := by
            rw [← Real.rpow_add zero_lt_two, add_neg_cancel, Real.rpow_zero, mul_one]
  calc
    (1 / 2 : ℝ) * Real.sqrt ((Fintype.card V : ℝ) * (2 : ℝ) ^ (-pmfMinEntropyBits p))
        ≤ (1 / 2 : ℝ) * Real.sqrt ((2 * ε) ^ 2) :=
          mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hinside) (by norm_num)
    _ = ε := by
          rw [Real.sqrt_sq (by linarith)]
          ring

/-- Leftover Hash Lemma (dyadic codomain form): if `H : S → U → V` is a universal hash family,
`|V| = 2 ^ m`, `0 < ε`, and `m ≤ k - 2 * log₂(1 / ε)`, then `hashExtractor H` is a strong
`(k, ε / 2)`-seeded extractor. -/
theorem IsUniversalHashFamily.isStrongSeededExtractor_half_of_two_pow {U S V : Type*}
    [Fintype U] [Nonempty U] [Fintype S] [Nonempty S] [Fintype V] [Nonempty V]
    {H : S → U → V} (hH : IsUniversalHashFamily H) {m : ℕ} (hV : Fintype.card V = 2 ^ m)
    {k ε : ℝ} (hε : 0 < ε) (hm : (m : ℝ) ≤ k - 2 * Real.logb 2 (1 / ε)) :
    IsStrongSeededExtractor k (ε / 2) (hashExtractor H) := by
  refine hH.isStrongSeededExtractor_of_card_le (by linarith) ?_
  have hrpow : (2 : ℝ) ^ (-(2 * Real.logb 2 (1 / ε))) = ε ^ 2 := by
    rw [Real.rpow_neg zero_le_two, mul_comm 2, Real.rpow_mul zero_le_two,
      Real.rpow_logb (by norm_num) (by norm_num) (one_div_pos.mpr hε), Real.rpow_two]
    field_simp
  calc
    (Fintype.card V : ℝ) = (2 : ℝ) ^ (m : ℝ) := by
      rw [hV, Nat.cast_pow, Nat.cast_ofNat, Real.rpow_natCast]
    _ ≤ (2 : ℝ) ^ (k - 2 * Real.logb 2 (1 / ε)) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) hm
    _ = (2 : ℝ) ^ k * (2 : ℝ) ^ (-(2 * Real.logb 2 (1 / ε))) := by
          rw [sub_eq_add_neg, Real.rpow_add zero_lt_two]
    _ = 4 * (ε / 2) ^ 2 * (2 : ℝ) ^ k := by
          rw [hrpow]
          ring

/-- Every dyadic universal hash collection `ℋ` of size `2 ^ d` is nonempty as a subtype `↥ℋ`. -/
theorem IsUniversalHashFinset.nonempty_coe {U V : Type*} [DecidableEq V] [Fintype V]
    {d : ℕ} {ℋ : Finset (U → V)} (hℋ : IsUniversalHashFinset d ℋ) :
    Nonempty ↥ℋ := by
  have hcard : ℋ.card = 2 ^ d := (isUniversalHashFinset_iff.mp hℋ).1
  have hpos : 0 < ℋ.card := by
    rw [hcard]
    positivity
  obtain ⟨h, hh⟩ := Finset.card_pos.mp hpos
  exact ⟨⟨h, hh⟩⟩

/-- Leftover Hash Lemma for dyadic universal hash collections `ℋ`: with seed type `↥ℋ`,
`(x, h) ↦ h x` is a strong `(k, ε / 2)`-seeded extractor whenever `|V| = 2 ^ m`, `0 < ε`, and
`m ≤ k - 2 * log₂(1 / ε)`. -/
theorem IsUniversalHashFinset.isStrongSeededExtractor_half_of_two_pow {U V : Type*}
    [Fintype U] [Nonempty U] [DecidableEq V] [Fintype V] [Nonempty V]
    {d m : ℕ} {ℋ : Finset (U → V)} (hℋ : IsUniversalHashFinset d ℋ)
    (hV : Fintype.card V = 2 ^ m) {k ε : ℝ} (hε : 0 < ε)
    (hm : (m : ℝ) ≤ k - 2 * Real.logb 2 (1 / ε)) :
    @IsStrongSeededExtractor U ↥ℋ V _ _ _ hℋ.nonempty_coe _ _ k (ε / 2)
      (fun x (h : ↥ℋ) ↦ h.val x) := by
  have : Nonempty ↥ℋ := hℋ.nonempty_coe
  have hfam := hℋ.isUniversalHashFamily_of_equiv (Equiv.refl ↥ℋ)
  exact hfam.isStrongSeededExtractor_half_of_two_pow hV hε hm

/-- Leftover Hash Lemma for dyadic universal hash collections `ℋ` indexed by a `d`-bit seed
equivalence `e : (Fin d → Bool) ≃ ↥ℋ`: `(x, s) ↦ (e s) x` is a strong `(k, ε / 2)`-seeded
extractor whenever `|V| = 2 ^ m`, `0 < ε`, and `m ≤ k - 2 * log₂(1 / ε)`. -/
theorem IsUniversalHashFinset.isStrongSeededExtractor_half_of_equiv {U V : Type*}
    [Fintype U] [Nonempty U] [DecidableEq V] [Fintype V] [Nonempty V]
    {d m : ℕ} {ℋ : Finset (U → V)} (hℋ : IsUniversalHashFinset d ℋ)
    (e : (Fin d → Bool) ≃ ↥ℋ) (hV : Fintype.card V = 2 ^ m)
    {k ε : ℝ} (hε : 0 < ε) (hm : (m : ℝ) ≤ k - 2 * Real.logb 2 (1 / ε)) :
    IsStrongSeededExtractor k (ε / 2) (fun x s ↦ (e s).val x) := by
  have : Nonempty ↥ℋ := hℋ.nonempty_coe
  exact (hℋ.isStrongSeededExtractor_half_of_two_pow hV hε hm).comp_seed_equiv e

/-- Concrete Galois-field Leftover Hash corollary: for `n ≠ 0`, `m ≤ n`, `0 < ε`, and
`m ≤ k - 2 * log₂(1 / ε)`, `hashExtractor (gfLinearHashProj n m hn hmn)` is a strong
`(k, ε / 2)`-seeded extractor from `GaloisField 2 n` to `Fin m → Bool`. -/
theorem isStrongSeededExtractor_gfLinearHashProj (n m : ℕ) (hn : n ≠ 0) (hmn : m ≤ n)
    [Fintype (GaloisField 2 n)] {k ε : ℝ} (hε : 0 < ε)
    (hm : (m : ℝ) ≤ k - 2 * Real.logb 2 (1 / ε)) :
    IsStrongSeededExtractor k (ε / 2) (hashExtractor (gfLinearHashProj n m hn hmn)) :=
  (isUniversalHashFamily_gfLinearHashProj n m hn hmn).isStrongSeededExtractor_half_of_two_pow
    (by simp) hε hm

end LeftoverHashLemma

/-! ### Threshold sharpness -/

section ThresholdSharpness

/-- Threshold sharpness for strong seeded extractors: for any map `E : U → S → V` and integer
`1 ≤ K ≤ |U|` with `K < |V|`, the uniform distribution `p` on a `K`-element subset of `U` is a
`(Real.logb 2 K)`-source whose joint output-seed distribution has statistical distance at least
`1 - K / |V|` from the uniform product distribution on `V × S`. -/
theorem exists_isMinEntropySource_statisticalDistance_ge {U S V : Type*}
    [Fintype U] [Nonempty U] [Fintype S] [Nonempty S] [Fintype V] [Nonempty V]
    (E : U → S → V) {K : ℕ} (hK1 : 1 ≤ K) (hKU : K ≤ Fintype.card U)
    (hKV : K < Fintype.card V) :
    ∃ p : PMF U, IsMinEntropySource (Real.logb 2 K) p ∧
      1 - (K : ℝ) / Fintype.card V ≤
        Computability.statisticalDistance (extractorJointPMF E p)
          ((PMF.uniformFintype V).prod (PMF.uniformFintype S)) := by
  classical
  obtain ⟨A, -, hAcard⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset U)) hKU
  have hK_pos_nat : 0 < K := hK1
  have hK_pos : (0 : ℝ) < K := Nat.cast_pos.mpr hK_pos_nat
  have hK_ne_zero : (K : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr hK_pos_nat.ne'
  have hK_ne_top : (K : ℝ≥0∞) ≠ ∞ := ENNReal.natCast_ne_top K
  let p : PMF U :=
    PMF.ofFintype (fun u : U ↦ if u ∈ A then (K : ℝ≥0∞)⁻¹ else 0) (by
      rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter, Finset.sum_const,
        hAcard, nsmul_eq_mul, ENNReal.mul_inv_cancel hK_ne_zero hK_ne_top])
  have hp_source : IsMinEntropySource (Real.logb 2 K) p := by
    rw [isMinEntropySource_iff_forall_le, Real.rpow_neg zero_le_two,
      Real.rpow_logb (by norm_num) (by norm_num) hK_pos]
    intro u
    by_cases hu : u ∈ A
    · simp [p, hu]
    · simp [p, hu, inv_nonneg.mpr hK_pos.le]
  refine ⟨p, hp_source, ?_⟩
  let B : Finset (V × S) :=
    (A ×ˢ (Finset.univ : Finset S)).image fun us : U × S ↦ (E us.1 us.2, us.2)
  have hBcard : (B.card : ℝ) ≤ (K : ℝ) * Fintype.card S := by
    have hle : B.card ≤ K * Fintype.card S := by
      calc
        B.card ≤ (A ×ˢ (Finset.univ : Finset S)).card := Finset.card_image_le
        _ = K * Fintype.card S := by rw [Finset.card_product, Finset.card_univ, hAcard]
    exact_mod_cast hle
  let J : PMF (V × S) := extractorJointPMF E p
  let U_VS : PMF (V × S) := (PMF.uniformFintype V).prod (PMF.uniformFintype S)
  have hJ_zero : ∀ z : V × S, z ∉ B → J z = 0 := by
    intro ⟨v, s⟩ hz
    rw [extractorJointPMF_apply, PMF.map_apply]
    have hsum0 : (∑' u : U, if v = E u s then p u else 0) = 0 := by
      rw [tsum_fintype]
      refine Finset.sum_eq_zero fun u _ ↦ ?_
      by_cases hu : u ∈ A
      · have hne : v ≠ E u s := by
          intro heq
          apply hz
          refine Finset.mem_image.mpr ⟨(u, s), Finset.mem_product.mpr ⟨hu, Finset.mem_univ s⟩, ?_⟩
          exact Prod.ext heq.symm rfl
        simp [hne]
      · simp [p, hu]
    rw [hsum0, zero_mul]
  have hJ_compl : ∑ z ∈ Bᶜ, (J z).toReal = 0 :=
    Finset.sum_eq_zero fun z hz ↦ by
      rw [hJ_zero z (Finset.mem_compl.mp hz), ENNReal.toReal_zero]
  have hJ_B : ∑ z ∈ B, (J z).toReal = 1 := by
    have htot := Finset.sum_add_sum_compl B fun z : V × S ↦ (J z).toReal
    rw [hJ_compl, add_zero, J.sum_toReal_eq_one] at htot
    exact htot
  have hU_val : ∀ z : V × S, (U_VS z).toReal = ((Fintype.card V : ℝ) * Fintype.card S)⁻¹ := by
    intro z
    dsimp only [U_VS]
    rw [uniformFintype_prod_eq, PMF.uniformFintype_apply, ENNReal.toReal_inv,
      ENNReal.toReal_natCast, Fintype.card_prod, Nat.cast_mul]
  have hU_B :
      ∑ z ∈ B, (U_VS z).toReal = (B.card : ℝ) / ((Fintype.card V : ℝ) * Fintype.card S) := by
    simp_rw [hU_val, Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv]
  have hU_compl : ∑ z ∈ Bᶜ, (U_VS z).toReal =
      1 - (B.card : ℝ) / ((Fintype.card V : ℝ) * Fintype.card S) := by
    have htot := Finset.sum_add_sum_compl B fun z : V × S ↦ (U_VS z).toReal
    rw [hU_B, U_VS.sum_toReal_eq_one] at htot
    linarith
  have hdist_lower : 1 - (B.card : ℝ) / ((Fintype.card V : ℝ) * Fintype.card S) ≤
      Computability.statisticalDistance J U_VS := by
    rw [Computability.statisticalDistance_def, ← Finset.sum_add_sum_compl B]
    have h1 : ∑ z ∈ B, ((J z).toReal - (U_VS z).toReal) ≤
        ∑ z ∈ B, |(J z).toReal - (U_VS z).toReal| :=
      Finset.sum_le_sum fun z _ ↦ le_abs_self _
    have h2 : ∑ z ∈ Bᶜ, ((U_VS z).toReal - (J z).toReal) ≤
        ∑ z ∈ Bᶜ, |(J z).toReal - (U_VS z).toReal| := by
      refine Finset.sum_le_sum fun z _ ↦ ?_
      simpa [abs_sub_comm] using le_abs_self ((U_VS z).toReal - (J z).toReal)
    rw [Finset.sum_sub_distrib, hJ_B, hU_B] at h1
    rw [Finset.sum_sub_distrib, hU_compl, hJ_compl, sub_zero] at h2
    linarith
  have hS_ne : (Fintype.card S : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hV_ne : (Fintype.card V : ℝ) ≠ 0 := (Nat.cast_pos.mpr (hK_pos_nat.trans hKV)).ne'
  have hdiv : (B.card : ℝ) / ((Fintype.card V : ℝ) * Fintype.card S) ≤
      (K : ℝ) / Fintype.card V := by
    have h1 : (B.card : ℝ) / ((Fintype.card V : ℝ) * Fintype.card S) ≤
        ((K : ℝ) * Fintype.card S) / ((Fintype.card V : ℝ) * Fintype.card S) :=
      div_le_div_of_nonneg_right hBcard (by positivity)
    refine h1.trans_eq ?_
    field_simp [hS_ne, hV_ne]
  linarith

/-- Sharpness impossibility corollary: if `1 ≤ K ≤ |U|`, `K < |V|`, and
`ε < 1 - K / |V|`, then no map `E : U → S → V` is a strong `(Real.logb 2 K, ε)`-seeded
extractor. -/
theorem not_isStrongSeededExtractor_of_lt_card {U S V : Type*}
    [Fintype U] [Nonempty U] [Fintype S] [Nonempty S] [Fintype V] [Nonempty V]
    (E : U → S → V) {K : ℕ} (hK1 : 1 ≤ K) (hKU : K ≤ Fintype.card U)
    (hKV : K < Fintype.card V) {ε : ℝ} (hε : ε < 1 - (K : ℝ) / Fintype.card V) :
    ¬ IsStrongSeededExtractor (Real.logb 2 K) ε E := by
  intro hE
  obtain ⟨p, hp, hge⟩ := exists_isMinEntropySource_statisticalDistance_ge E hK1 hKU hKV
  have hle := (isStrongSeededExtractor_iff _ _ _).mp hE p hp
  linarith

end ThresholdSharpness

end PaperLib.InformationTheory

end
