module

public import PaperLib.Combinatorics.Additive.SumsetThreshold
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Combinatorics.Pigeonhole

/-!
# Linear-Form Sunflower and Cube-Density Power-Decay Conjectures

This module formalizes canonical open conjectures on polynomial-threshold sunflowers for sparse
vectors over `ZMod p` and inverse-power cube-density bounds for separated modular linear forms,
stated as `Prop` predicates and accompanied by unconditional base cases, sharpness witnesses, and
threshold specializations proved under standard Lean axioms.

Classical set-system sunflower bounds originate with Erdős and Rado, *J. London Math. Soc.* 35
(1960), 85–90, with improved bounds established by Alweiss, Lovett, Wu, and Zhang, *Ann. of Math.
(2)* 194 (2021), 795–842. In the setting of modular linear forms on combinatorial cubes, Thomas
Karam (2024) formulated a polynomial-threshold sunflower conjecture for vectors of bounded support
over `ZMod p` together with inverse-power cube-density decay conjectures under pairwise
sumset-threshold separation:

1. **Linear-form sunflower conjecture over `ZMod p` (`ZMod.LinearFormSunflowerConjectureAt`,
   `ZMod.LinearFormSunflowerConjecture`)**: For `p ≥ 1` and `r ≥ 1`, there exist constants
   `c₁, c₂ > 0` such that any family of `k ≥ c₁ * t ^ c₂` vectors in `Fin n → ZMod p` each with at
   most `r` nonzero coordinates contains a `t`-element subcollection `I` whose supports decompose
   as `X₀ ∪ X i` with `X₀` disjoint from each `X i`, the petals `X i` (`i ∈ I`) pairwise disjoint,
   and all vectors `v i` (`i ∈ I`) agreeing on the core `X₀`. We provide definitional unfolding
   lemmas, equivalence with the relaxed bound `t ≤ I.card`
   (`ZMod.linearFormSunflowerConjectureAt_iff_ge`), and the elimination wrapper
   `ZMod.linearFormSunflowerConjecture_implies_exists_sunflower`.
2. **Unconditional base cases and necessity of `1 ≤ p`
   (`ZMod.linearFormSunflowerConjectureAt_one_left`,
   `ZMod.linearFormSunflowerConjectureAt_zero_right`,
   `ZMod.linearFormSunflowerConjectureAt_one_right`,
   `ZMod.not_linearFormSunflowerConjectureAt_zero`)**: Unconditional proofs at `p = 1` (`c₁ = 1`,
   `c₂ = 1`), `r = 0` (`c₁ = 1`, `c₂ = 1`), and `r = 1` for `p ≥ 1` (`c₁ = p`, `c₂ = 2` via
   pigeonhole), together with a sharpness counterexample refuting `(p, r) = (0, 1)` over `ZMod 0`.
3. **Cube-density power-decay conjectures (`LinearMap.CubeDensityPowerDecayConjecture`,
   `LinearMap.BoundedCardCubeDensityPowerDecayConjecture`,
   `LinearMap.CubeDensityPowerDecayConjecture.boundedCard`)**: Canonical `Prop` predicates asking
   whether the cube density `Finset.cubeDensity S (fun x ↦ ∀ i, φ i x ∈ E i)` decays as
   `C * k ^ (-a)` under pairwise `Finset.transSumsetThreshold` separation of supports, and under
   explicit cardinality bounds `(E i).card ≤ r`, together with the Cauchy–Davenport specialization
   implication from the general threshold conjecture to the bounded-cardinality conjecture.

## Main declarations

* `ZMod.LinearFormSunflowerConjectureAt`, `ZMod.LinearFormSunflowerConjecture`: canonical open
  conjecture predicates for polynomial-threshold sparse-vector sunflowers over `ZMod p`.
* `ZMod.linearFormSunflowerConjectureAt_def`, `ZMod.linearFormSunflowerConjectureAt_iff`,
  `ZMod.linearFormSunflowerConjecture_def`, `ZMod.linearFormSunflowerConjecture_iff`,
  `ZMod.linearFormSunflowerConjectureAt_iff_ge`,
  `ZMod.linearFormSunflowerConjecture_implies_exists_sunflower`: unfolding API, relaxed-size
  equivalence, and elimination wrapper.
* `ZMod.linearFormSunflowerConjectureAt_one_left`,
  `ZMod.linearFormSunflowerConjectureAt_zero_right`,
  `ZMod.linearFormSunflowerConjectureAt_one_right`,
  `ZMod.not_linearFormSunflowerConjectureAt_zero`: unconditional base cases and `p = 0`
  counterexample.
* `LinearMap.CubeDensityPowerDecayConjecture`, `LinearMap.cubeDensityPowerDecayConjecture_def`,
  `LinearMap.cubeDensityPowerDecayConjecture_iff`: inverse-power cube-density decay conjecture
  under pairwise `Finset.transSumsetThreshold` support separation.
* `LinearMap.BoundedCardCubeDensityPowerDecayConjecture`,
  `LinearMap.boundedCardCubeDensityPowerDecayConjecture_def`,
  `LinearMap.boundedCardCubeDensityPowerDecayConjecture_iff`: inverse-power cube-density decay
  conjecture for target sets of bounded cardinality.
* `LinearMap.CubeDensityPowerDecayConjecture.boundedCard`: specialization from
  `LinearMap.CubeDensityPowerDecayConjecture` to
  `LinearMap.BoundedCardCubeDensityPowerDecayConjecture`.

## References

* Thomas Karam, *On small densities defined without pseudorandomness*, arXiv:2405.04391 (2024)
  (source licensed under CC BY 4.0).
-/

public section

open scoped BigOperators

/-! ### The Linear-Form Sunflower Conjecture over `ZMod p` -/

namespace ZMod

section Conjecture

/-- **Linear-form sunflower conjecture at `(p, r)`** (Thomas Karam, 2024): there exist constants
`c₁, c₂ > 0` such that whenever `1 ≤ k`, `1 ≤ t`, `c₁ * t ^ c₂ ≤ k`, and
`v : Fin k → Fin n → ZMod p` is a family of vectors each having at most `r` nonzero coordinates,
there exist `I : Finset (Fin k)` of cardinality `t`, a core `X₀ : Finset (Fin n)`, and petals
`X : Fin k → Finset (Fin n)` disjoint from `X₀` and pairwise disjoint on `I` such that the
support of each `v i` (`i ∈ I`) is `X₀ ∪ X i` and all `v i` (`i ∈ I`) agree on `X₀`. -/
def LinearFormSunflowerConjectureAt (p r : ℕ) : Prop :=
  ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧
    ∀ (n k t : ℕ), 1 ≤ k → 1 ≤ t → c₁ * (t : ℝ) ^ c₂ ≤ (k : ℝ) →
      ∀ (v : Fin k → Fin n → ZMod p),
        (∀ i, (Finset.univ.filter fun j ↦ v i j ≠ 0).card ≤ r) →
        ∃ (I : Finset (Fin k)) (X₀ : Finset (Fin n)) (X : Fin k → Finset (Fin n)),
          I.card = t ∧
          (∀ i ∈ I, Disjoint X₀ (X i)) ∧
          (I : Set (Fin k)).PairwiseDisjoint X ∧
          (∀ i ∈ I, Finset.univ.filter (fun j ↦ v i j ≠ 0) = X₀ ∪ X i) ∧
          (∀ i ∈ I, ∀ j ∈ I, ∀ x ∈ X₀, v i x = v j x)

/-- Definitional unfolding of `ZMod.LinearFormSunflowerConjectureAt`. -/
theorem linearFormSunflowerConjectureAt_def (p r : ℕ) :
    LinearFormSunflowerConjectureAt p r =
      (∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧
        ∀ (n k t : ℕ), 1 ≤ k → 1 ≤ t → c₁ * (t : ℝ) ^ c₂ ≤ (k : ℝ) →
          ∀ (v : Fin k → Fin n → ZMod p),
            (∀ i, (Finset.univ.filter fun j ↦ v i j ≠ 0).card ≤ r) →
            ∃ (I : Finset (Fin k)) (X₀ : Finset (Fin n)) (X : Fin k → Finset (Fin n)),
              I.card = t ∧ (∀ i ∈ I, Disjoint X₀ (X i)) ∧
              (I : Set (Fin k)).PairwiseDisjoint X ∧
              (∀ i ∈ I, Finset.univ.filter (fun j ↦ v i j ≠ 0) = X₀ ∪ X i) ∧
              (∀ i ∈ I, ∀ j ∈ I, ∀ x ∈ X₀, v i x = v j x)) := by rfl

/-- Characterization of `ZMod.LinearFormSunflowerConjectureAt`. -/
theorem linearFormSunflowerConjectureAt_iff (p r : ℕ) :
    LinearFormSunflowerConjectureAt p r ↔
      ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧
        ∀ (n k t : ℕ), 1 ≤ k → 1 ≤ t → c₁ * (t : ℝ) ^ c₂ ≤ (k : ℝ) →
          ∀ (v : Fin k → Fin n → ZMod p),
            (∀ i, (Finset.univ.filter fun j ↦ v i j ≠ 0).card ≤ r) →
            ∃ (I : Finset (Fin k)) (X₀ : Finset (Fin n)) (X : Fin k → Finset (Fin n)),
              I.card = t ∧ (∀ i ∈ I, Disjoint X₀ (X i)) ∧
              (I : Set (Fin k)).PairwiseDisjoint X ∧
              (∀ i ∈ I, Finset.univ.filter (fun j ↦ v i j ≠ 0) = X₀ ∪ X i) ∧
              (∀ i ∈ I, ∀ j ∈ I, ∀ x ∈ X₀, v i x = v j x) := by rfl

/-- **Linear-form sunflower conjecture** (Thomas Karam, 2024): for every modulus `p ≥ 1` and
sparsity bound `r ≥ 1`, `ZMod.LinearFormSunflowerConjectureAt p r` holds. -/
def LinearFormSunflowerConjecture : Prop :=
  ∀ (p r : ℕ), 1 ≤ p → 1 ≤ r → LinearFormSunflowerConjectureAt p r

/-- Definitional unfolding of `ZMod.LinearFormSunflowerConjecture`. -/
theorem linearFormSunflowerConjecture_def :
    LinearFormSunflowerConjecture =
      (∀ (p r : ℕ), 1 ≤ p → 1 ≤ r → LinearFormSunflowerConjectureAt p r) := by rfl

/-- Characterization of `ZMod.LinearFormSunflowerConjecture`. -/
@[simp, grind =]
theorem linearFormSunflowerConjecture_iff :
    LinearFormSunflowerConjecture ↔
      ∀ (p r : ℕ), 1 ≤ p → 1 ≤ r → LinearFormSunflowerConjectureAt p r := by rfl

/-- Equivalence between `ZMod.LinearFormSunflowerConjectureAt p r` and the relaxed formulation
requiring only `t ≤ I.card` in place of `I.card = t`. -/
theorem linearFormSunflowerConjectureAt_iff_ge (p r : ℕ) :
    LinearFormSunflowerConjectureAt p r ↔
      ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧
        ∀ (n k t : ℕ), 1 ≤ k → 1 ≤ t → c₁ * (t : ℝ) ^ c₂ ≤ (k : ℝ) →
          ∀ (v : Fin k → Fin n → ZMod p),
            (∀ i, (Finset.univ.filter fun j ↦ v i j ≠ 0).card ≤ r) →
            ∃ (I : Finset (Fin k)) (X₀ : Finset (Fin n)) (X : Fin k → Finset (Fin n)),
              t ≤ I.card ∧ (∀ i ∈ I, Disjoint X₀ (X i)) ∧
              (I : Set (Fin k)).PairwiseDisjoint X ∧
              (∀ i ∈ I, Finset.univ.filter (fun j ↦ v i j ≠ 0) = X₀ ∪ X i) ∧
              (∀ i ∈ I, ∀ j ∈ I, ∀ x ∈ X₀, v i x = v j x) := by
  refine ⟨?_, ?_⟩
  · rintro ⟨c₁, c₂, hc₁, hc₂, h⟩
    refine ⟨c₁, c₂, hc₁, hc₂, fun n k t hk ht hkt v hv ↦ ?_⟩
    obtain ⟨I, X₀, X, hcard, hdisj, hpair, hsupp, hcoinc⟩ := h n k t hk ht hkt v hv
    exact ⟨I, X₀, X, hcard.ge, hdisj, hpair, hsupp, hcoinc⟩
  · rintro ⟨c₁, c₂, hc₁, hc₂, h⟩
    refine ⟨c₁, c₂, hc₁, hc₂, fun n k t hk ht hkt v hv ↦ ?_⟩
    obtain ⟨I, X₀, X, hcard, hdisj, hpair, hsupp, hcoinc⟩ := h n k t hk ht hkt v hv
    obtain ⟨I', hI'sub, hI'card⟩ := Finset.exists_subset_card_eq hcard
    exact ⟨I', X₀, X, hI'card, fun i hi ↦ hdisj i (hI'sub hi),
      hpair.subset (Finset.coe_subset.mpr hI'sub), fun i hi ↦ hsupp i (hI'sub hi),
      fun i hi j hj x hx ↦ hcoinc i (hI'sub hi) j (hI'sub hj) x hx⟩

/-- Elimination wrapper extracting the polynomial-size sunflower guarantee from
`ZMod.LinearFormSunflowerConjecture` at any `p ≥ 1` and `r ≥ 1`. -/
theorem linearFormSunflowerConjecture_implies_exists_sunflower
    (hconj : LinearFormSunflowerConjecture) {p r : ℕ} (hp : 1 ≤ p) (hr : 1 ≤ r) :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧
      ∀ (n k t : ℕ), 1 ≤ k → 1 ≤ t → c₁ * (t : ℝ) ^ c₂ ≤ (k : ℝ) →
        ∀ (v : Fin k → Fin n → ZMod p),
          (∀ i, (Finset.univ.filter fun j ↦ v i j ≠ 0).card ≤ r) →
          ∃ (I : Finset (Fin k)) (X₀ : Finset (Fin n)) (X : Fin k → Finset (Fin n)),
            I.card = t ∧ (∀ i ∈ I, Disjoint X₀ (X i)) ∧
            (I : Set (Fin k)).PairwiseDisjoint X ∧
            (∀ i ∈ I, Finset.univ.filter (fun j ↦ v i j ≠ 0) = X₀ ∪ X i) ∧
            (∀ i ∈ I, ∀ j ∈ I, ∀ x ∈ X₀, v i x = v j x) :=
  (linearFormSunflowerConjectureAt_iff p r).mp (hconj p r hp hr)

end Conjecture

section BaseCases

private lemma linearFormSunflowerConjectureAt_of_forall_empty {p r : ℕ}
    (hsupp : ∀ (n k : ℕ) (v : Fin k → Fin n → ZMod p),
      (∀ i, (Finset.univ.filter fun j ↦ v i j ≠ 0).card ≤ r) →
      ∀ i, Finset.univ.filter (fun j ↦ v i j ≠ 0) = ∅) :
    LinearFormSunflowerConjectureAt p r := by
  refine ⟨1, 1, one_pos, one_pos, fun n k t _ _ hkt v hv ↦ ?_⟩
  have htk : t ≤ k := Nat.cast_le.mp (show (t : ℝ) ≤ (k : ℝ) by simpa using hkt)
  obtain ⟨I, _, hIcard⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset (Fin k)))
    (by simpa using htk)
  refine ⟨I, ∅, fun _ ↦ ∅, hIcard, fun _ _ ↦ Finset.disjoint_empty_left _,
    fun _ _ _ _ _ ↦ Finset.disjoint_empty_left _, fun i _ ↦ ?_, fun _ _ _ _ _ hx ↦ ?_⟩
  · simpa using hsupp n k v hv i
  · simp at hx

/-- Unconditional `p = 1` base case: over `ZMod 1`, every vector is identically zero, so
`LinearFormSunflowerConjectureAt 1 r` holds with `c₁ = 1`, `c₂ = 1`, `X₀ = ∅`, and `X i = ∅`. -/
theorem linearFormSunflowerConjectureAt_one_left :
    ∀ r : ℕ, LinearFormSunflowerConjectureAt 1 r := fun _ ↦
  linearFormSunflowerConjectureAt_of_forall_empty fun _ _ v _ i ↦ by
    ext j; simp [Subsingleton.elim (v i j) 0]

/-- Unconditional `r = 0` base case: every `0`-sparse vector has empty support, so
`LinearFormSunflowerConjectureAt p 0` holds with `c₁ = 1`, `c₂ = 1`, `X₀ = ∅`, and `X i = ∅`. -/
theorem linearFormSunflowerConjectureAt_zero_right :
    ∀ p : ℕ, LinearFormSunflowerConjectureAt p 0 := fun _ ↦
  linearFormSunflowerConjectureAt_of_forall_empty fun _ _ _ hv i ↦
    Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero (hv i))

/-- Unconditional `r = 1` base case: for every `p ≥ 1`, `LinearFormSunflowerConjectureAt p 1`
holds with `c₁ = p` and `c₂ = 2` by elementary pigeonhole on `1`-sparse vectors. -/
theorem linearFormSunflowerConjectureAt_one_right :
    ∀ p : ℕ, 1 ≤ p → LinearFormSunflowerConjectureAt p 1 := by
  intro p hp
  refine ⟨(p : ℝ), 2, by exact_mod_cast hp, by norm_num, fun n k t _ ht hkt v hv ↦ ?_⟩
  have hkt_nat : p * t ^ 2 ≤ k :=
    Nat.cast_le.mp (show ((p * t ^ 2 : ℕ) : ℝ) ≤ (k : ℝ) by simpa [Real.rpow_ofNat] using hkt)
  let supp : Fin k → Finset (Fin n) := fun i ↦ Finset.univ.filter fun j ↦ v i j ≠ 0
  let I₀ : Finset (Fin k) := Finset.univ.filter fun i ↦ supp i = ∅
  let I₁ : Finset (Fin k) := Finset.univ.filter fun i ↦ (supp i).card = 1
  have hpart : I₀.card + I₁.card = k := by
    have hdisj : Disjoint I₀ I₁ := Finset.disjoint_filter.mpr fun i _ h0 h1 ↦ by simp [h0] at h1
    have hunion : I₀ ∪ I₁ = Finset.univ := by
      ext i
      dsimp only [I₀, I₁]
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      have hle : (supp i).card ≤ 1 := hv i
      rcases Nat.eq_zero_or_pos (supp i).card with h0 | hpos
      · left; exact Finset.card_eq_zero.mp h0
      · right; omega
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fin]
  by_cases hI₀ : t ≤ I₀.card
  · obtain ⟨I, hIsub, hIcard⟩ := Finset.exists_subset_card_eq hI₀
    refine ⟨I, ∅, fun _ ↦ ∅, hIcard, fun _ _ ↦ Finset.disjoint_empty_left _,
      fun _ _ _ _ _ ↦ Finset.disjoint_empty_left _, fun i hi ↦ ?_, fun _ _ _ _ _ hx ↦ ?_⟩
    · simpa [supp] using (Finset.mem_filter.mp (hIsub hi)).2
    · simp at hx
  · have hI₀_lt : I₀.card ≤ t - 1 := by omega
    let S₁ : Finset (Finset (Fin n)) := I₁.image supp
    by_cases hS₁ : t ≤ S₁.card
    · classical
      obtain ⟨S', hS'sub, hS'card⟩ := Finset.exists_subset_card_eq hS₁
      choose pick hpick_mem hpick_supp using fun A : S' ↦ Finset.mem_image.mp (hS'sub A.property)
      have hpick_inj : Function.Injective pick := fun A₁ A₂ heq ↦ Subtype.ext <| calc
        A₁.val = supp (pick A₁) := (hpick_supp A₁).symm
        _ = supp (pick A₂) := congrArg supp heq
        _ = A₂.val := hpick_supp A₂
      let I : Finset (Fin k) := S'.attach.image pick
      refine ⟨I, ∅, supp, ?_, fun _ _ ↦ Finset.disjoint_empty_left _, ?_, ?_, ?_⟩
      · rw [Finset.card_image_of_injective _ hpick_inj, Finset.card_attach, hS'card]
      · intro i₁ hi₁ i₂ hi₂ hne
        obtain ⟨A₁, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hi₁)
        obtain ⟨A₂, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hi₂)
        have hAne : A₁.val ≠ A₂.val := fun heq ↦ hne (congrArg pick (Subtype.ext heq))
        obtain ⟨x₁, hx₁⟩ := Finset.card_eq_one.mp (Finset.mem_filter.mp (hpick_mem A₁)).2
        obtain ⟨x₂, hx₂⟩ := Finset.card_eq_one.mp (Finset.mem_filter.mp (hpick_mem A₂)).2
        have hxne : x₁ ≠ x₂ := fun heq ↦ hAne <| calc
          A₁.val = supp (pick A₁) := (hpick_supp A₁).symm
          _ = {x₁} := hx₁
          _ = {x₂} := by rw [heq]
          _ = supp (pick A₂) := hx₂.symm
          _ = A₂.val := hpick_supp A₂
        change Disjoint (supp (pick A₁)) (supp (pick A₂))
        rw [hx₁, hx₂, Finset.disjoint_singleton]
        exact hxne
      · intro i _; simp [supp]
      · intro _ _ _ _ _ hx; simp at hx
    · have hS₁_lt : S₁.card ≤ t - 1 := by omega
      have hp_ne : NeZero p := ⟨by omega⟩
      let cod : Finset (Finset (Fin n) × ZMod p) := S₁ ×ˢ Finset.univ
      let f : Fin k → Finset (Fin n) × ZMod p := fun i ↦ (supp i, ∑ j : Fin n, v i j)
      have hf_maps : ∀ i ∈ I₁, f i ∈ cod := fun i hi ↦
        Finset.mem_product.mpr ⟨Finset.mem_image_of_mem supp hi, Finset.mem_univ _⟩
      have hcod_mul : cod.card * (t - 1) < I₁.card := by
        have hcod_card : cod.card = S₁.card * p := by
          rw [Finset.card_product, Finset.card_univ, ZMod.card]
        have hmul_le : cod.card * (t - 1) ≤ p * (t - 1) ^ 2 := by
          rw [hcod_card]
          calc S₁.card * p * (t - 1) ≤ (t - 1) * p * (t - 1) := by gcongr
            _ = p * (t - 1) ^ 2 := by ring
        have hlt_nat : p * (t - 1) ^ 2 + (t - 1) < p * t ^ 2 := by
          obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le' ht
          simp only [Nat.add_sub_cancel]
          have hmul_s : s ≤ 2 * p * s := by
            calc s = 1 * s := (one_mul s).symm
              _ ≤ (2 * p) * s := Nat.mul_le_mul_right s (by omega)
          have hsq : p * (s + 1) ^ 2 = p * s ^ 2 + 2 * p * s + p := by ring
          omega
        omega
      obtain ⟨⟨A₀, c₀⟩, hy_mem, hy_card⟩ :=
        Finset.exists_lt_card_fiber_of_mul_lt_card_of_maps_to hf_maps hcod_mul
      obtain ⟨i₀, hi₀_mem, hi₀_eq⟩ := Finset.mem_image.mp (Finset.mem_product.mp hy_mem).1
      obtain ⟨x₀, hx₀⟩ := Finset.card_eq_one.mp (hi₀_eq ▸ (Finset.mem_filter.mp hi₀_mem).2)
      let F : Finset (Fin k) := I₁.filter fun i ↦ f i = (A₀, c₀)
      have hF_card : t ≤ F.card := by dsimp only [F]; omega
      obtain ⟨I, hIsub, hIcard⟩ := Finset.exists_subset_card_eq hF_card
      refine ⟨I, A₀, fun _ ↦ ∅, hIcard, fun _ _ ↦ Finset.disjoint_empty_right _,
        fun _ _ _ _ _ ↦ Finset.disjoint_empty_left _, fun i hi ↦ ?_, fun i hi j hj x hx ↦ ?_⟩
      · have hsi : supp i = A₀ := congrArg Prod.fst (Finset.mem_filter.mp (hIsub hi)).2
        simpa [supp] using hsi
      · obtain rfl : x = x₀ := Finset.mem_singleton.mp (hx₀ ▸ hx)
        have hval : ∀ m ∈ I, v m x = c₀ := fun m hm ↦ by
          have hfm : f m = (A₀, c₀) := (Finset.mem_filter.mp (hIsub hm)).2
          have hsm : supp m = {x} := (congrArg Prod.fst hfm).trans hx₀
          have hsum_m : ∑ y : Fin n, v m y = c₀ := congrArg Prod.snd hfm
          rw [← hsum_m]
          symm
          refine Finset.sum_eq_single x (fun y _ hyx ↦ ?_) (fun h ↦ absurd (Finset.mem_univ x) h)
          by_contra hvy
          exact hyx (Finset.mem_singleton.mp
            (hsm ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ y, hvy⟩))
        exact (hval i hi).trans (hval j hj).symm

/-- Sharpness witness for `1 ≤ p` in `ZMod.LinearFormSunflowerConjecture`: at `p = 0` (`ℤ`),
the `1`-sparse vectors `v i _ = i + 1` on `Fin 1` have pairwise distinct values on `{0}`, so
no `2`-element sunflower exists and `ZMod.LinearFormSunflowerConjectureAt 0 1` is false. -/
theorem not_linearFormSunflowerConjectureAt_zero : ¬ LinearFormSunflowerConjectureAt 0 1 := by
  intro h
  rw [linearFormSunflowerConjectureAt_def] at h
  obtain ⟨c₁, c₂, _, _, h⟩ := h
  let k : ℕ := max 1 (Nat.ceil (c₁ * (2 : ℝ) ^ c₂))
  have hkt : c₁ * (2 : ℝ) ^ c₂ ≤ (k : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast le_max_right 1 (Nat.ceil (c₁ * (2 : ℝ) ^ c₂)))
  let v : Fin k → Fin 1 → ZMod 0 := fun i _ ↦ ((i.val + 1 : ℕ) : ZMod 0)
  have hv : ∀ i, (Finset.univ.filter fun j : Fin 1 ↦ v i j ≠ 0).card ≤ 1 := fun i ↦
    (Finset.card_le_univ _).trans_eq (Fintype.card_fin 1)
  obtain ⟨I, X₀, X, hIcard, _, hpair, hsupp, hcoinc⟩ :=
    h 1 k 2 (le_max_left _ _) (by decide) hkt v hv
  obtain ⟨i₁, hi₁, i₂, hi₂, hne⟩ := Finset.one_lt_card.mp (by omega : 1 < I.card)
  have hnz : ∀ i : Fin k, (0 : Fin 1) ∈ Finset.univ.filter fun j ↦ v i j ≠ 0 := fun i ↦
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
      have hcast : ((i.val + 1 : ℕ) : ZMod 0) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero i.val)
      simpa [v] using hcast⟩
  have h0₁ : (0 : Fin 1) ∈ X₀ ∪ X i₁ := hsupp i₁ hi₁ ▸ hnz i₁
  have h0₂ : (0 : Fin 1) ∈ X₀ ∪ X i₂ := hsupp i₂ hi₂ ▸ hnz i₂
  by_cases hx₀ : (0 : Fin 1) ∈ X₀
  · have heq := hcoinc i₁ hi₁ i₂ hi₂ 0 hx₀
    dsimp only [v] at heq
    have heq_nat : i₁.val + 1 = i₂.val + 1 := Nat.cast_injective (R := ZMod 0) heq
    exact hne (Fin.ext (by omega))
  · have hx₁ : (0 : Fin 1) ∈ X i₁ := (Finset.mem_union.mp h0₁).resolve_left hx₀
    have hx₂ : (0 : Fin 1) ∈ X i₂ := (Finset.mem_union.mp h0₂).resolve_left hx₀
    exact (Finset.disjoint_left.mp (hpair hi₁ hi₂ hne) hx₁) hx₂

end BaseCases

end ZMod

/-! ### Cube-Density Power-Decay Conjectures -/

namespace LinearMap

section PowerDecayConjectures

/-- **Cube-density power-decay conjecture** (Thomas Karam, 2024): for every prime `p` and subset
`S ⊆ ZMod p` with `2 ≤ S.card`, there exist constants `C, a > 0` such that for any family of
`k ≥ 1` proper target sets `E i ≠ Finset.univ` and `ZMod p`-linear forms `φ i` whose pairwise
differences have coordinate support of size at least
`2 * (Finset.univ.sup fun t ↦ Finset.transSumsetThreshold S (E t)) - 1`, the joint cube density
`Finset.cubeDensity S (fun x ↦ ∀ i, φ i x ∈ E i)` is at most `C * k ^ (-a)`. -/
def CubeDensityPowerDecayConjecture : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (S : Finset (ZMod p)), 2 ≤ S.card →
    ∃ C a : ℝ, 0 < C ∧ 0 < a ∧ ∀ (n k : ℕ) (E : Fin k → Finset (ZMod p))
      (φ : Fin k → (Fin n → ZMod p) →ₗ[ZMod p] ZMod p), 1 ≤ k → (∀ i, E i ≠ Finset.univ) →
      (∀ i j, i ≠ j → 2 * (Finset.univ.sup fun t ↦ Finset.transSumsetThreshold S (E t)) - 1 ≤
        (φ j - φ i).zmodSupport.card) →
      Finset.cubeDensity S (fun x ↦ ∀ i, φ i x ∈ E i) ≤ C * (k : ℝ) ^ (-a)

/-- Definitional unfolding of `LinearMap.CubeDensityPowerDecayConjecture`. -/
theorem cubeDensityPowerDecayConjecture_def :
    CubeDensityPowerDecayConjecture =
      (∀ (p : ℕ) [Fact p.Prime] (S : Finset (ZMod p)), 2 ≤ S.card →
        ∃ C a : ℝ, 0 < C ∧ 0 < a ∧ ∀ (n k : ℕ) (E : Fin k → Finset (ZMod p))
          (φ : Fin k → (Fin n → ZMod p) →ₗ[ZMod p] ZMod p), 1 ≤ k → (∀ i, E i ≠ Finset.univ) →
          (∀ i j, i ≠ j →
            2 * (Finset.univ.sup fun t ↦ Finset.transSumsetThreshold S (E t)) - 1 ≤
              (φ j - φ i).zmodSupport.card) →
          Finset.cubeDensity S (fun x ↦ ∀ i, φ i x ∈ E i) ≤ C * (k : ℝ) ^ (-a)) := by rfl

/-- Characterization of `LinearMap.CubeDensityPowerDecayConjecture`. -/
@[simp, grind =]
theorem cubeDensityPowerDecayConjecture_iff :
    CubeDensityPowerDecayConjecture ↔
      ∀ (p : ℕ) [Fact p.Prime] (S : Finset (ZMod p)), 2 ≤ S.card →
        ∃ C a : ℝ, 0 < C ∧ 0 < a ∧ ∀ (n k : ℕ) (E : Fin k → Finset (ZMod p))
          (φ : Fin k → (Fin n → ZMod p) →ₗ[ZMod p] ZMod p), 1 ≤ k → (∀ i, E i ≠ Finset.univ) →
          (∀ i j, i ≠ j →
            2 * (Finset.univ.sup fun t ↦ Finset.transSumsetThreshold S (E t)) - 1 ≤
              (φ j - φ i).zmodSupport.card) →
          Finset.cubeDensity S (fun x ↦ ∀ i, φ i x ∈ E i) ≤ C * (k : ℝ) ^ (-a) := by rfl

/-- **Bounded-cardinality cube-density power-decay conjecture** (Thomas Karam, 2024): for every
prime `p`, subset `S ⊆ ZMod p` with `2 ≤ S.card`, and cardinality bound `1 ≤ r ≤ p - 1`, there
exist constants `C, a > 0` such that for any family of `k ≥ 1` proper target sets `E i` of
cardinality at most `r` and `ZMod p`-linear forms `φ i` whose pairwise differences have support
size at least `2 * ((r - 1) / (S.card - 1)) + 1`, the joint cube density is at most
`C * k ^ (-a)`. -/
def BoundedCardCubeDensityPowerDecayConjecture : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (S : Finset (ZMod p)) (r : ℕ),
    2 ≤ S.card → 1 ≤ r → r ≤ p - 1 →
    ∃ C a : ℝ, 0 < C ∧ 0 < a ∧ ∀ (n k : ℕ) (E : Fin k → Finset (ZMod p))
      (φ : Fin k → (Fin n → ZMod p) →ₗ[ZMod p] ZMod p), 1 ≤ k →
      (∀ i, E i ≠ Finset.univ ∧ (E i).card ≤ r) →
      (∀ i j, i ≠ j → 2 * ((r - 1) / (S.card - 1)) + 1 ≤ (φ j - φ i).zmodSupport.card) →
      Finset.cubeDensity S (fun x ↦ ∀ i, φ i x ∈ E i) ≤ C * (k : ℝ) ^ (-a)

/-- Definitional unfolding of `LinearMap.BoundedCardCubeDensityPowerDecayConjecture`. -/
theorem boundedCardCubeDensityPowerDecayConjecture_def :
    BoundedCardCubeDensityPowerDecayConjecture =
      (∀ (p : ℕ) [Fact p.Prime] (S : Finset (ZMod p)) (r : ℕ),
        2 ≤ S.card → 1 ≤ r → r ≤ p - 1 →
        ∃ C a : ℝ, 0 < C ∧ 0 < a ∧ ∀ (n k : ℕ) (E : Fin k → Finset (ZMod p))
          (φ : Fin k → (Fin n → ZMod p) →ₗ[ZMod p] ZMod p), 1 ≤ k →
          (∀ i, E i ≠ Finset.univ ∧ (E i).card ≤ r) →
          (∀ i j, i ≠ j → 2 * ((r - 1) / (S.card - 1)) + 1 ≤ (φ j - φ i).zmodSupport.card) →
          Finset.cubeDensity S (fun x ↦ ∀ i, φ i x ∈ E i) ≤ C * (k : ℝ) ^ (-a)) := by rfl

/-- Characterization of `LinearMap.BoundedCardCubeDensityPowerDecayConjecture`. -/
@[simp, grind =]
theorem boundedCardCubeDensityPowerDecayConjecture_iff :
    BoundedCardCubeDensityPowerDecayConjecture ↔
      ∀ (p : ℕ) [Fact p.Prime] (S : Finset (ZMod p)) (r : ℕ),
        2 ≤ S.card → 1 ≤ r → r ≤ p - 1 →
        ∃ C a : ℝ, 0 < C ∧ 0 < a ∧ ∀ (n k : ℕ) (E : Fin k → Finset (ZMod p))
          (φ : Fin k → (Fin n → ZMod p) →ₗ[ZMod p] ZMod p), 1 ≤ k →
          (∀ i, E i ≠ Finset.univ ∧ (E i).card ≤ r) →
          (∀ i j, i ≠ j → 2 * ((r - 1) / (S.card - 1)) + 1 ≤ (φ j - φ i).zmodSupport.card) →
          Finset.cubeDensity S (fun x ↦ ∀ i, φ i x ∈ E i) ≤ C * (k : ℝ) ^ (-a) := by rfl

/-- Specialization from `LinearMap.CubeDensityPowerDecayConjecture` to
`LinearMap.BoundedCardCubeDensityPowerDecayConjecture` via the Cauchy–Davenport upper bound on
`Finset.transSumsetThreshold`. -/
theorem CubeDensityPowerDecayConjecture.boundedCard :
    CubeDensityPowerDecayConjecture → BoundedCardCubeDensityPowerDecayConjecture := by
  intro hmain p _ S r hS _ _
  obtain ⟨C, a, hC, ha, hbound⟩ := hmain p S hS
  refine ⟨C, a, hC, ha, fun n k E φ hk hE hsep ↦ hbound n k E φ hk (fun i ↦ (hE i).1) ?_⟩
  intro i j hij
  have hsup : (Finset.univ.sup fun t ↦ Finset.transSumsetThreshold S (E t)) ≤
      (r - 1) / (S.card - 1) + 1 := Finset.sup_le fun t _ ↦
    (Finset.transSumsetThreshold_le S (E t)).trans <| by
      split_ifs with ht
      · exact Nat.add_le_add_right (Nat.div_le_div_right (Nat.sub_le_sub_right (hE t).2 1)) 1
      · exact Nat.zero_le _
  exact (by omega : 2 * (Finset.univ.sup fun t ↦ Finset.transSumsetThreshold S (E t)) - 1 ≤
    2 * ((r - 1) / (S.card - 1)) + 1).trans (hsep i j hij)

end PowerDecayConjectures

end LinearMap
