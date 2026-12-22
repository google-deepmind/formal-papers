/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauCeti.Probability.MarkovChain.Examples.IntegerWalk.Basic
public import TauCeti.Probability.MarkovChain.Period
public import TauCeti.Probability.MarkovChain.RandomWalk

import TauCeti.Probability.Kernel.Invariance

/-!
# Simple Symmetric Random Walks on Integer Lattices

We define the simple symmetric random walk Markov kernel `latticeWalk d` on the `d`-dimensional
integer lattice `Fin d → ℤ` for `d ≥ 1` (`[NeZero d]`), and establish its translation invariance,
symmetry, word-counting representation, 1D intertwining with `integerWalk`, odd-time return
vanishing, counting-measure irreducibility and reversibility, and period `2`.

## Main definitions

- `PaperLib.ProbabilityTheory.latticeSignedBasis`: the `2d` signed standard basis increments
  `± e_i : Fin d → ℤ` indexed by `Fin d × Bool`.
- `PaperLib.ProbabilityTheory.latticeStepMeasure`: the uniform probability distribution on the `2d`
  signed basis vectors of `Fin d → ℤ`.
- `PaperLib.ProbabilityTheory.latticeWalk`: the `d`-dimensional simple symmetric lattice random walk
  Markov kernel `Measure.additiveWalk (latticeStepMeasure d)`.

## Main results

- `PaperLib.ProbabilityTheory.latticeStepMeasure_eq_sum`,
  `PaperLib.ProbabilityTheory.latticeWalk_apply_eq_sum`: explicit uniform-average expansions over
  nearest neighbors `± e_i` and `x ± e_i`.
- `PaperLib.ProbabilityTheory.latticeWalk_pow_add_right`,
  `PaperLib.ProbabilityTheory.latticeWalk_pow_self_eq_zero`,
  `PaperLib.ProbabilityTheory.latticeWalk_pow_symm`: translation invariance and spatial symmetry of
  `m`-step transition probabilities.
- `PaperLib.ProbabilityTheory.latticeWalk_pow_apply_singleton`,
  `PaperLib.ProbabilityTheory.latticeWalk_pow_real_singleton`: word-counting representations of
  `m`-step transition probabilities in `ℝ≥0∞` and `ℝ`.
- `PaperLib.ProbabilityTheory.latticeWalk_one_pow_apply_singleton`,
  `PaperLib.ProbabilityTheory.latticeWalk_one_pow_two_mul_apply_self`: 1D intertwining with
  `integerWalk (1 / 2)` and central-binomial even-time returns.
- `PaperLib.ProbabilityTheory.latticeWalk_pow_odd_apply_self`: odd-time return vanishing by
  coordinate-sum parity.
- `PaperLib.ProbabilityTheory.instIsIrreducibleCountLatticeWalk`,
  `PaperLib.ProbabilityTheory.latticeWalk_isReversible_count`,
  `PaperLib.ProbabilityTheory.latticeWalk_invariant_count`,
  `PaperLib.ProbabilityTheory.latticeWalk_period`: counting-measure irreducibility, reversibility,
  invariance, and period `2`.

## Implementation notes

## References

- G. Pólya, *Über eine Aufgabe der Wahrscheinlichkeitsrechnung betreffend die Irrfahrt im
  Straßennetz*, Math. Ann. **84** (1921), 149–160, `DOI: 10.1007/bf01458701`.
- E. W. Montroll and G. H. Weiss, *Random Walks on Lattices. II*, J. Math. Phys. **6** (1965),
  167–181, `DOI: 10.1063/1.1704269`.
- F. Spitzer, *Principles of Random Walk*, Springer, 1964, `DOI: 10.1007/978-1-4684-6257-9`.
- G. F. Lawler, *Intersections of Random Walks*, Birkhäuser, 1991,
  `DOI: 10.1007/978-1-4612-0771-9`.
- P. Erdős and S. J. Taylor, *Some problems concerning the structure of random walk paths*,
  Acta Math. Acad. Sci. Hungar. **11** (1960), 137–162 (and sequel 1963),
  `DOI: 10.1007/bf02020631`.

## Tags

random walk, integer lattice, Markov kernel, reversibility, irreducibility, period
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory TauCeti.Probability
open scoped ENNReal Finset

namespace PaperLib.ProbabilityTheory

/-! ### Definition of the Simple Symmetric Lattice Walk -/

section WalkDefs

/-- Signed standard basis vector `± e_i` in `Fin d → ℤ` indexed by `(i, b) : Fin d × Bool`,
taking value `+1` at `i` when `b = true`, `-1` at `i` when `b = false`, and `0` elsewhere. -/
def latticeSignedBasis (d : ℕ) (p : Fin d × Bool) : Fin d → ℤ :=
  Pi.single p.1 (if p.2 then 1 else -1)

/-- Definitional expansion of `latticeSignedBasis`. -/
theorem latticeSignedBasis_def (d : ℕ) (p : Fin d × Bool) :
    latticeSignedBasis d p = Pi.single p.1 (if p.2 then 1 else -1) := (rfl)

/-- Coordinate evaluation of `latticeSignedBasis d p` at `j : Fin d`. -/
@[simp, grind =]
theorem latticeSignedBasis_apply (d : ℕ) (p : Fin d × Bool) (j : Fin d) :
    latticeSignedBasis d p j = if j = p.1 then (if p.2 then 1 else -1) else 0 := by
  simp [latticeSignedBasis, Pi.single_apply]

/-- Positive signed basis vector `latticeSignedBasis d (i, true) = Pi.single i 1`. -/
@[simp, grind =]
theorem latticeSignedBasis_true (d : ℕ) (i : Fin d) :
    latticeSignedBasis d (i, true) = Pi.single i 1 := (rfl)

/-- Negative signed basis vector `latticeSignedBasis d (i, false) = -Pi.single i 1`. -/
@[simp, grind =]
theorem latticeSignedBasis_false (d : ℕ) (i : Fin d) :
    latticeSignedBasis d (i, false) = -Pi.single i 1 := by
  ext j
  by_cases hij : j = i <;> simp [latticeSignedBasis, hij]

/-- Negating a signed basis vector flips its Boolean sign bit. -/
@[simp, grind =]
theorem neg_latticeSignedBasis (d : ℕ) (p : Fin d × Bool) :
    -latticeSignedBasis d p = latticeSignedBasis d (p.1, !p.2) := by
  rcases p with ⟨i, b⟩
  ext j
  by_cases hj : j = i <;> cases b <;> simp [latticeSignedBasis, hj]

/-- The signed basis map `Fin d × Bool → (Fin d → ℤ)` is injective. -/
theorem latticeSignedBasis_injective (d : ℕ) : Function.Injective (latticeSignedBasis d) := by
  rintro ⟨i, a⟩ ⟨j, b⟩ hpq
  have hq : latticeSignedBasis d (i, a) j = latticeSignedBasis d (j, b) j := congrFun hpq j
  by_cases hij : i = j
  · subst hij; simp only [latticeSignedBasis_apply, ↓reduceIte] at hq
    cases a <;> cases b <;> simp_all
  · simp only [latticeSignedBasis_apply, Ne.symm hij, ↓reduceIte] at hq
    cases b <;> simp_all

/-- Coordinate sum of any signed basis vector is `± 1`. -/
theorem sum_latticeSignedBasis (d : ℕ) (p : Fin d × Bool) :
    ∑ i : Fin d, latticeSignedBasis d p i = if p.2 then 1 else -1 := by
  simp [latticeSignedBasis]

/-- Uniform distribution on the `2d` signed standard basis vectors `± e_i` of `Fin d → ℤ`
(a probability measure whenever `[NeZero d]`). -/
def latticeStepMeasure (d : ℕ) : Measure (Fin d → ℤ) :=
  (uniformOn (Set.univ : Set (Fin d × Bool))).map (latticeSignedBasis d)

/-- Definitional expansion of `latticeStepMeasure`. -/
theorem latticeStepMeasure_def (d : ℕ) :
    latticeStepMeasure d =
      (uniformOn (Set.univ : Set (Fin d × Bool))).map (latticeSignedBasis d) := (rfl)

/-- The uniform lattice step distribution is a probability measure on `Fin d → ℤ`. -/
instance instIsProbabilityMeasureLatticeStepMeasure (d : ℕ) [NeZero d] :
    IsProbabilityMeasure (latticeStepMeasure d) := by
  have : Nonempty (Fin d × Bool) := ⟨(0, true)⟩
  rw [latticeStepMeasure_def]
  infer_instance

/-- Representation of `latticeStepMeasure d` as the normalized sum of Dirac masses at `± e_i`. -/
theorem latticeStepMeasure_eq_sum (d : ℕ) [NeZero d] :
    latticeStepMeasure d =
      (2 * (d : ℝ≥0∞))⁻¹ •
        ∑ i : Fin d, (Measure.dirac (Pi.single i 1) + Measure.dirac (-Pi.single i 1)) := by
  have : Nonempty (Fin d × Bool) := ⟨(0, true)⟩
  classical
  ext s hs
  rw [latticeStepMeasure_def, Measure.map_apply Measurable.of_discrete hs, uniformOn_univ]
  simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, Nat.cast_mul, Nat.cast_ofNat,
    mul_comm (d : ℝ≥0∞) 2, ENNReal.div_eq_inv_mul, smul_apply, smul_eq_mul, sum_apply,
    add_apply, Measure.dirac_apply' _ hs]
  congr 1
  have hcoe : latticeSignedBasis d ⁻¹' s =
      ↑({p : Fin d × Bool | latticeSignedBasis d p ∈ s} : Finset (Fin d × Bool)) := by
    ext p; simp
  rw [hcoe, Measure.count_apply_finset, Finset.card_filter, Nat.cast_sum]
  simp_rw [Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Fintype.sum_bool, latticeSignedBasis_true, latticeSignedBasis_false]
  by_cases h1 : Pi.single i (1 : ℤ) ∈ s <;> by_cases h2 : -Pi.single i (1 : ℤ) ∈ s <;>
    simp [h1, h2, add_comm]

/-- Singleton mass of `latticeStepMeasure d` at any signed basis vector `± e_i`. -/
@[simp, grind =]
theorem latticeStepMeasure_apply_signedBasis (d : ℕ) [NeZero d] (p : Fin d × Bool) :
    latticeStepMeasure d {latticeSignedBasis d p} = (2 * (d : ℝ≥0∞))⁻¹ := by
  have : Nonempty (Fin d × Bool) := ⟨(0, true)⟩
  rw [latticeStepMeasure_def,
    Measure.map_apply Measurable.of_discrete (measurableSet_singleton _), uniformOn_univ]
  have hpre : latticeSignedBasis d ⁻¹' {latticeSignedBasis d p} = {p} := by
    ext q; simp [(latticeSignedBasis_injective d).eq_iff]
  rw [hpre, Measure.count_singleton]
  simp [Fintype.card_prod, mul_comm (d : ℝ≥0∞) 2, one_div]

/-- Symmetry of the lattice step measure under negation. -/
theorem latticeStepMeasure_map_neg (d : ℕ) [NeZero d] :
    (latticeStepMeasure d).map Neg.neg = latticeStepMeasure d := by
  classical
  ext s hs
  rw [Measure.map_apply Measurable.of_discrete hs, latticeStepMeasure_eq_sum]
  simp only [smul_apply, smul_eq_mul, sum_apply, add_apply,
    Measure.dirac_apply' _ (hs.preimage Measurable.of_discrete), Measure.dirac_apply' _ hs]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have h1 : (Neg.neg ⁻¹' s).indicator (1 : (Fin d → ℤ) → ℝ≥0∞) (Pi.single i 1) =
      s.indicator 1 (-Pi.single i 1) := by by_cases hm : -Pi.single i 1 ∈ s <;> simp [hm]
  have h2 : (Neg.neg ⁻¹' s).indicator (1 : (Fin d → ℤ) → ℝ≥0∞) (-Pi.single i 1) =
      s.indicator 1 (Pi.single i 1) := by by_cases hm : Pi.single i 1 ∈ s <;> simp [hm]
  rw [h1, h2, add_comm]

/-- The `d`-dimensional simple symmetric random walk Markov kernel on `Fin d → ℤ`
(a Markov kernel whenever `[NeZero d]`). -/
def latticeWalk (d : ℕ) : Kernel (Fin d → ℤ) (Fin d → ℤ) :=
  Measure.additiveWalk (latticeStepMeasure d)

/-- Definitional expansion of `latticeWalk`. -/
theorem latticeWalk_def (d : ℕ) :
    latticeWalk d = Measure.additiveWalk (latticeStepMeasure d) := (rfl)

/-- `latticeWalk d` is a Markov transition kernel for `d ≥ 1`. -/
instance instIsMarkovKernelLatticeWalk (d : ℕ) [NeZero d] : IsMarkovKernel (latticeWalk d) := by
  rw [latticeWalk_def]
  infer_instance

/-- Evaluation of `latticeWalk d` at state `x` as the `x`-translate pushforward of
`latticeStepMeasure d`. -/
theorem latticeWalk_apply (d : ℕ) (x : Fin d → ℤ) :
    latticeWalk d x = (latticeStepMeasure d).map (fun z ↦ x + z) := by
  rw [latticeWalk_def, Measure.additiveWalk_apply]

/-- Explicit transition measure of `latticeWalk d` from state `x` as a uniform average over the
`2d` nearest neighbors `x ± e_i`. -/
theorem latticeWalk_apply_eq_sum (d : ℕ) [NeZero d] (x : Fin d → ℤ) :
    latticeWalk d x =
      (2 * (d : ℝ≥0∞))⁻¹ •
        ∑ i : Fin d,
          (Measure.dirac (x + Pi.single i 1) + Measure.dirac (x - Pi.single i 1)) := by
  classical
  ext s hs
  rw [latticeWalk_apply, Measure.map_apply Measurable.of_discrete hs, latticeStepMeasure_eq_sum]
  simp only [smul_apply, smul_eq_mul, sum_apply, add_apply]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Measure.dirac_apply' _ (hs.preimage Measurable.of_discrete),
    Measure.dirac_apply' _ (hs.preimage Measurable.of_discrete),
    Measure.dirac_apply' _ hs, Measure.dirac_apply' _ hs]
  have h1 : ((fun z ↦ x + z) ⁻¹' s).indicator (1 : (Fin d → ℤ) → ℝ≥0∞)
        (Pi.single i 1) = s.indicator 1 (x + Pi.single i 1) := by
    by_cases hm : x + Pi.single i 1 ∈ s <;> simp [hm]
  have h2 : ((fun z ↦ x + z) ⁻¹' s).indicator (1 : (Fin d → ℤ) → ℝ≥0∞)
        (-Pi.single i 1) = s.indicator 1 (x - Pi.single i 1) := by
    by_cases hm : x + -Pi.single i 1 ∈ s <;> simp [hm, sub_eq_add_neg]
  rw [h1, h2]

/-- One-step transition probability from `x` to `y` under `latticeWalk d`. -/
theorem latticeWalk_apply_singleton (d : ℕ) (x y : Fin d → ℤ) :
    latticeWalk d x {y} = latticeStepMeasure d {y - x} := by
  rw [latticeWalk_apply, Measure.map_apply Measurable.of_discrete (measurableSet_singleton y)]
  congr 1; ext z; simp only [Set.mem_preimage, Set.mem_singleton_iff]
  exact ⟨fun h ↦ eq_sub_of_add_eq' h, fun h ↦ by subst h; abel⟩

/-- Stepping from `x` to a nearest neighbor `x + latticeSignedBasis d p` has mass `(2d)⁻¹`. -/
@[simp, grind =]
theorem latticeWalk_apply_add_signedBasis (d : ℕ) [NeZero d] (x : Fin d → ℤ)
    (p : Fin d × Bool) :
    latticeWalk d x {x + latticeSignedBasis d p} = (2 * (d : ℝ≥0∞))⁻¹ := by
  rw [latticeWalk_apply_singleton, add_sub_cancel_left, latticeStepMeasure_apply_signedBasis]

end WalkDefs

/-! ### Basic Properties: Translation Invariance, Symmetry, Parity, Irreducibility, Period
-/

section BasicProps

private lemma two_mul_natCast_ne_top (d : ℕ) : 2 * (d : ℝ≥0∞) ≠ ⊤ :=
  ENNReal.mul_ne_top ENNReal.ofNat_ne_top (ENNReal.natCast_ne_top d)

private lemma latticeStepMeasure_convolutionPower (d : ℕ) [NeZero d] (m : ℕ) :
    (latticeStepMeasure d).convolutionPower m =
      (uniformOn (Set.univ : Set (Fin m → Fin d × Bool))).map
        (fun w : Fin m → Fin d × Bool ↦ ∑ t : Fin m, latticeSignedBasis d (w t)) := by
  have : Nonempty (Fin d × Bool) := ⟨(0, true)⟩
  induction m with
  | zero =>
    ext s hs
    rw [Measure.convolutionPower_zero, Measure.map_apply Measurable.of_discrete hs,
      uniformOn_univ, Measure.dirac_apply' _ hs]
    by_cases h0 : (0 : Fin d → ℤ) ∈ s
    · have hpre :
          (fun _ : Fin 0 → Fin d × Bool ↦ (0 : Fin d → ℤ)) ⁻¹' s = Set.univ := by
        ext w; simp [h0]
      simp [h0, hpre]
    · have hpre : (fun _ : Fin 0 → Fin d × Bool ↦ (0 : Fin d → ℤ)) ⁻¹' s = ∅ := by
        ext w; simp [h0]
      simp [h0, hpre]
  | succ m ih =>
    rw [Measure.convolutionPower_succ, ih]
    apply Measure.ext_of_lintegral
    intro f hf
    rw [Measure.lintegral_conv hf,
      lintegral_map (f := fun z ↦ ∫⁻ b, f (z + b) ∂latticeStepMeasure d)
        Measurable.of_discrete Measurable.of_discrete,
      lintegral_map hf Measurable.of_discrete]
    have hstep (z : Fin d → ℤ) :
        (∫⁻ b, f (z + b) ∂latticeStepMeasure d) =
          ∫⁻ p : Fin d × Bool, f (z + latticeSignedBasis d p)
            ∂uniformOn (Set.univ : Set (Fin d × Bool)) := by
      rw [latticeStepMeasure_def,
        lintegral_map (f := fun b ↦ f (z + b)) (hf.comp Measurable.of_discrete)
          Measurable.of_discrete]
    simp_rw [hstep]
    simp only [lintegral_fintype, uniformOn_univ, Measure.count_singleton, one_div]
    simp only [Fintype.card_pi, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool,
      Finset.prod_const, Finset.card_univ, Nat.cast_pow, Nat.cast_mul, Nat.cast_ofNat]
    let g : (Fin (m + 1) → Fin d × Bool) → ℝ≥0∞ := fun w ↦
      f (∑ t : Fin (m + 1), latticeSignedBasis d (w t)) * (((d : ℝ≥0∞) * 2) ^ (m + 1))⁻¹
    have hsum_equiv :
        (∑ x : (Fin d × Bool) × (Fin m → Fin d × Bool),
          g ((Fin.snocEquiv (fun _ : Fin (m + 1) ↦ Fin d × Bool)) x)) =
        ∑ w : Fin (m + 1) → Fin d × Bool, g w :=
      Equiv.sum_comp (Fin.snocEquiv (fun _ : Fin (m + 1) ↦ Fin d × Bool)) g
    have hlhs :
        (∑ w : Fin m → Fin d × Bool,
          (∑ p : Fin d × Bool, f (∑ t : Fin m, latticeSignedBasis d (w t) +
            latticeSignedBasis d p) * ((d : ℝ≥0∞) * 2)⁻¹) *
          (((d : ℝ≥0∞) * 2) ^ m)⁻¹) =
        ∑ x : (Fin d × Bool) × (Fin m → Fin d × Bool),
          g ((Fin.snocEquiv (fun _ : Fin (m + 1) ↦ Fin d × Bool)) x) := by
      rw [Fintype.sum_prod_type_right]
      refine Finset.sum_congr rfl fun w _ ↦ ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      dsimp only [g]
      rw [Fin.snocEquiv_apply]
      have hsnoc : ∑ t : Fin (m + 1),
          latticeSignedBasis d (Fin.snoc (α := fun _ ↦ Fin d × Bool) w p t) =
          ∑ t : Fin m, latticeSignedBasis d (w t) + latticeSignedBasis d p := by
        rw [Fin.sum_univ_castSucc (f := fun t : Fin (m + 1) ↦
          latticeSignedBasis d (Fin.snoc (α := fun _ ↦ Fin d × Bool) w p t))]
        simp
      have hd2_ne_zero : (d : ℝ≥0∞) * 2 ≠ 0 :=
        mul_ne_zero (Nat.cast_ne_zero.mpr (NeZero.ne d)) two_ne_zero
      have hd2_ne_top : (d : ℝ≥0∞) * 2 ≠ ⊤ :=
        ENNReal.mul_ne_top (ENNReal.natCast_ne_top d) ENNReal.ofNat_ne_top
      rw [hsnoc, pow_succ', ENNReal.mul_inv (Or.inl hd2_ne_zero) (Or.inl hd2_ne_top),
        ENNReal.mul_inv (Or.inl (Nat.cast_ne_zero.mpr (NeZero.ne d)))
          (Or.inl (ENNReal.natCast_ne_top d)), mul_assoc]
    exact hlhs.trans hsum_equiv

/-- Translation invariance of the `m`-step transition probabilities of `latticeWalk d`. -/
@[simp]
theorem latticeWalk_pow_add_right (d : ℕ) (m : ℕ) (x y z : Fin d → ℤ) :
    (latticeWalk d ^ m) (x + z) {y + z} = (latticeWalk d ^ m) x {y} := by
  rw [latticeWalk_def, Measure.additiveWalk_pow,
    Measure.additiveWalk_apply' _ _ (measurableSet_singleton _),
    Measure.additiveWalk_apply' _ _ (measurableSet_singleton _)]
  congr 1; ext b; simp only [Set.mem_preimage, Set.mem_singleton_iff]
  refine ⟨fun h ↦ funext fun i ↦ ?_, fun h ↦ funext fun i ↦ ?_⟩
  · have hi : (x + z + b) i = (y + z) i := congrFun h i
    simp only [Pi.add_apply] at hi ⊢; omega
  · have hi : (x + b) i = y i := congrFun h i
    simp only [Pi.add_apply] at hi ⊢; omega

/-- Return probabilities of `latticeWalk d` are independent of the starting point `x`. -/
theorem latticeWalk_pow_self_eq_zero (d : ℕ) (m : ℕ) (x : Fin d → ℤ) :
    (latticeWalk d ^ m) x {x} = (latticeWalk d ^ m) 0 {0} := by
  simpa using latticeWalk_pow_add_right d m 0 0 x

/-- Word-counting representation of `m`-step transition probabilities of `latticeWalk d` in
`ℝ≥0∞`. -/
theorem latticeWalk_pow_apply_singleton (d : ℕ) [NeZero d] (m : ℕ) (x y : Fin d → ℤ) :
    (latticeWalk d ^ m) x {y} =
      (#{w : Fin m → Fin d × Bool |
          x + ∑ t : Fin m, latticeSignedBasis d (w t) = y} : ℝ≥0∞) /
        (2 * (d : ℝ≥0∞)) ^ m := by
  have : Nonempty (Fin d × Bool) := ⟨(0, true)⟩
  rw [latticeWalk_def, Measure.additiveWalk_pow,
    Measure.additiveWalk_apply' _ _ (measurableSet_singleton y),
    latticeStepMeasure_convolutionPower,
    Measure.map_apply Measurable.of_discrete
      ((measurableSet_singleton y).preimage Measurable.of_discrete),
    uniformOn_univ]
  simp only [Fintype.card_pi, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool,
    Finset.prod_const, Finset.card_univ, Nat.cast_pow, Nat.cast_mul,
    Nat.cast_ofNat, mul_comm (d : ℝ≥0∞) 2]
  congr 1
  have hpre : (fun w : Fin m → Fin d × Bool ↦ ∑ t : Fin m, latticeSignedBasis d (w t)) ⁻¹'
      ((fun b : Fin d → ℤ ↦ x + b) ⁻¹' {y}) =
      ↑({w : Fin m → Fin d × Bool | x + ∑ t : Fin m, latticeSignedBasis d (w t) = y} :
        Finset (Fin m → Fin d × Bool)) := by
    ext w
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Finset.mem_coe, Finset.mem_filter,
      Finset.mem_univ, true_and]
  rw [hpre, Measure.count_apply_finset]

/-- Real-valued word-counting representation of `m`-step transition probabilities of
`latticeWalk d`. -/
theorem latticeWalk_pow_real_singleton (d : ℕ) [NeZero d] (m : ℕ) (x y : Fin d → ℤ) :
    ((latticeWalk d ^ m) x).real {y} =
      (#{w : Fin m → Fin d × Bool |
          x + ∑ t : Fin m, latticeSignedBasis d (w t) = y} : ℝ) /
        (2 * (d : ℝ)) ^ m := by
  rw [measureReal_def, latticeWalk_pow_apply_singleton, ENNReal.toReal_div, ENNReal.toReal_natCast,
    ENNReal.toReal_pow, ENNReal.toReal_mul, ENNReal.toReal_ofNat, ENNReal.toReal_natCast]

/-- Symmetry of `m`-step transition probabilities of `latticeWalk d`. -/
theorem latticeWalk_pow_symm (d : ℕ) [NeZero d] (m : ℕ) (x y : Fin d → ℤ) :
    (latticeWalk d ^ m) x {y} = (latticeWalk d ^ m) y {x} := by
  rw [latticeWalk_pow_apply_singleton, latticeWalk_pow_apply_singleton]
  congr 2
  have hflip : ∀ (u v : Fin d → ℤ) (w : Fin m → Fin d × Bool),
      u + ∑ t : Fin m, latticeSignedBasis d (w t) = v →
      v + ∑ t : Fin m, latticeSignedBasis d ((w t).1, !(w t).2) = u := by
    intro u v w hw
    have hneg : ∑ t : Fin m, latticeSignedBasis d ((w t).1, !(w t).2) =
        -∑ t : Fin m, latticeSignedBasis d (w t) := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun t _ ↦ (neg_latticeSignedBasis d (w t)).symm
    rw [hneg, ← hw]; abel
  apply Finset.card_bij (fun (w : Fin m → Fin d × Bool) _ ↦ fun t ↦ ((w t).1, !(w t).2))
  · intro w hw
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hflip x y w (Finset.mem_filter.mp hw).2⟩
  · intro w₁ _ w₂ _ h
    funext t
    have ht : ((w₁ t).1, !(w₁ t).2) = ((w₂ t).1, !(w₂ t).2) := congrFun h t
    cases h1 : w₁ t with | mk i₁ b₁ =>
    cases h2 : w₂ t with | mk i₂ b₂ =>
    rw [h1, h2] at ht
    exact Prod.ext (Prod.mk.inj ht).1 (Bool.not_inj (Prod.mk.inj ht).2)
  · intro w hw
    refine ⟨fun t ↦ ((w t).1, !(w t).2),
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hflip y x w (Finset.mem_filter.mp hw).2⟩, ?_⟩
    funext t; exact Prod.ext rfl (Bool.not_not (w t).2)

/-- Intertwining of `latticeWalk 1` on `Fin 1 → ℤ` with the symmetric 1D walk
`integerWalk (1/2)`. -/
theorem latticeWalk_one_pow_apply_singleton (m : ℕ) (x y : Fin 1 → ℤ) :
    (latticeWalk 1 ^ m) x {y} = (integerWalk ⟨1 / 2, by norm_num⟩ ^ m) (x 0) {y 0} := by
  let p : unitInterval := ⟨1 / 2, by norm_num⟩
  let e : Kernel (Fin 1 → ℤ) ℤ :=
    Kernel.deterministic (fun v : Fin 1 → ℤ ↦ v 0) Measurable.of_discrete
  have hdirac_ind (z : ℤ) : (fun u : Fin 1 → ℤ ↦ Measure.dirac (u 0) {z}) =
      ({fun _ : Fin 1 ↦ z} : Set (Fin 1 → ℤ)).indicator 1 := by
    ext u
    by_cases hu : u 0 = z
    · have hu' : u = fun _ ↦ z := funext fun i ↦ by fin_cases i; exact hu
      simp [hu']
    · have hu' : u ≠ fun _ ↦ z := fun h ↦ hu (congrFun h 0)
      simp [hu, hu']
  have hintertwine : e ∘ₖ latticeWalk 1 = integerWalk p ∘ₖ e := by
    ext v : 1; apply Measure.ext_iff_singleton.mpr; intro z
    rw [Kernel.comp_apply' _ _ _ (measurableSet_singleton z),
      Kernel.comp_apply' _ _ _ (measurableSet_singleton z)]
    simp only [e, Kernel.deterministic_apply,
      lintegral_dirac' _ (Kernel.measurable_coe _ (measurableSet_singleton z))]
    rw [hdirac_ind z, lintegral_indicator_one (measurableSet_singleton _), latticeWalk_apply_eq_sum,
      Fin.sum_univ_one]
    simp only [Nat.cast_one, mul_one, smul_apply, smul_eq_mul, add_apply,
      Measure.dirac_apply' _ (measurableSet_singleton _)]
    by_cases hplus : z = v 0 + 1
    · subst hplus
      have h1 : v + Pi.single 0 1 = fun _ : Fin 1 ↦ v 0 + 1 :=
        funext fun i ↦ by fin_cases i; simp
      have h2 : v - Pi.single 0 1 ≠ fun _ : Fin 1 ↦ v 0 + 1 := by
        intro h; have := congrFun h 0; simp at this; omega
      rw [integerWalk_apply_add_one]; simp [h1, h2, p, ENNReal.ofReal_inv_of_pos]
    · by_cases hminus : z = v 0 - 1
      · subst hminus
        have h1 : v + Pi.single 0 1 ≠ fun _ : Fin 1 ↦ v 0 - 1 := by
          intro h; have := congrFun h 0; simp at this; omega
        have h2 : v - Pi.single 0 1 = fun _ : Fin 1 ↦ v 0 - 1 :=
          funext fun i ↦ by fin_cases i; simp
        rw [integerWalk_apply_sub_one]
        simp [h1, h2, p, show (1 : ℝ) - 2⁻¹ = 2⁻¹ by norm_num, ENNReal.ofReal_inv_of_pos]
      · have h1 : v + Pi.single 0 1 ≠ fun _ : Fin 1 ↦ z :=
          fun h ↦ hplus (by simpa using (congrFun h 0).symm)
        have h2 : v - Pi.single 0 1 ≠ fun _ : Fin 1 ↦ z :=
          fun h ↦ hminus (by simpa using (congrFun h 0).symm)
        have hzero : integerWalk p (v 0) {z} = 0 := by
          have h0 := integerWalk_pow_apply_singleton_eq_zero p 1 (v 0) z
          rw [pow_one] at h0; apply h0
          rintro ⟨k, hk, hkz⟩
          rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl <;> omega
        simp [h1, h2, hzero]
  have happ : (e ∘ₖ (latticeWalk 1 ^ m)) x {y 0} = ((integerWalk p ^ m) ∘ₖ e) x {y 0} := by
    rw [Kernel.comp_pow_eq_pow_comp_of_comp_eq hintertwine m]
  rw [Kernel.comp_apply' _ _ _ (measurableSet_singleton _),
    Kernel.comp_apply' _ _ _ (measurableSet_singleton _)] at happ
  simp only [e, Kernel.deterministic_apply,
    lintegral_dirac' _ (Kernel.measurable_coe _ (measurableSet_singleton _))] at happ
  have hy_eq : (fun _ : Fin 1 ↦ y 0) = y := funext fun i ↦ by fin_cases i; rfl
  rwa [hdirac_ind (y 0), hy_eq, lintegral_indicator_one (measurableSet_singleton y)] at happ

/-- Even-time return probability of `latticeWalk 1` equals `centralBinom n / 4 ^ n`. -/
theorem latticeWalk_one_pow_two_mul_apply_self (n : ℕ) (x : Fin 1 → ℤ) :
    (latticeWalk 1 ^ (2 * n)) x {x} = ENNReal.ofReal ((n.centralBinom : ℝ) / 4 ^ n) := by
  rw [latticeWalk_one_pow_apply_singleton, integerWalk_pow_even_apply_self]
  congr 1; rw [Nat.centralBinom_eq_two_mul_choose]
  have hp : ((1 / 2 : ℝ)) ^ n * (1 - (1 / 2 : ℝ)) ^ n = 1 / 4 ^ n := by
    rw [← mul_pow, show (1 / 2 : ℝ) * (1 - 1 / 2) = 1 / 4 by norm_num, div_pow, one_pow]
  simpa only [mul_assoc, mul_one_div] using congrArg (((2 * n).choose n : ℝ) * ·) hp

/-- Odd-time return probabilities of `latticeWalk d` vanish in every dimension `d ≥ 1`. -/
@[simp, grind =]
theorem latticeWalk_pow_odd_apply_self (d : ℕ) [NeZero d] (n : ℕ) (x : Fin d → ℤ) :
    (latticeWalk d ^ (2 * n + 1)) x {x} = 0 := by
  rw [latticeWalk_pow_apply_singleton]
  have hempty : ({w : Fin (2 * n + 1) → Fin d × Bool |
      x + ∑ t : Fin (2 * n + 1), latticeSignedBasis d (w t) = x} : Finset _) = ∅ := by
    rw [Finset.filter_eq_empty_iff]
    intro w _ hw
    have h0 : ∑ t : Fin (2 * n + 1), latticeSignedBasis d (w t) = 0 := by
      funext i; have hi := congrFun hw i; simp only [Pi.add_apply] at hi
      simpa using (by omega : (∑ t : Fin (2 * n + 1), latticeSignedBasis d (w t)) i = 0)
    have hsum : ∑ i : Fin d, (∑ t : Fin (2 * n + 1), latticeSignedBasis d (w t)) i = 0 := by
      rw [h0]; simp
    simp_rw [Finset.sum_apply] at hsum; rw [Finset.sum_comm] at hsum
    simp_rw [sum_latticeSignedBasis] at hsum
    let P : Finset (Fin (2 * n + 1)) := {t | (w t).2 = true}
    rw [← Finset.sum_add_sum_compl P] at hsum
    have hP : ∑ t ∈ P, (if (w t).2 = true then (1 : ℤ) else -1) = (#P : ℤ) := by
      have h1 : ∀ t ∈ P, (if (w t).2 = true then (1 : ℤ) else -1) = 1 := fun t ht ↦ by
        simpa [P] using ht
      rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_one]
    have hPc : ∑ t ∈ Pᶜ, (if (w t).2 = true then (1 : ℤ) else -1) = -(#(Pᶜ) : ℤ) := by
      have h2 : ∀ t ∈ Pᶜ, (if (w t).2 = true then (1 : ℤ) else -1) = -1 := fun t ht ↦ by
        have hb : (w t).2 ≠ true := by simpa [P] using ht
        simp [hb]
      rw [Finset.sum_congr rfl h2, Finset.sum_const, nsmul_eq_mul, mul_neg_one]
    rw [hP, hPc] at hsum
    have hcard := Finset.card_add_card_compl P
    rw [Fintype.card_fin] at hcard; omega
  rw [hempty, Finset.card_empty, Nat.cast_zero, ENNReal.zero_div]

private lemma latticeWalk_reaches_add_nat_smul (d : ℕ) [NeZero d] (i : Fin d) (b : Bool) :
    ∀ (k : ℕ) (x : Fin d → ℤ),
      (latticeWalk d).Reaches x (x + (k : ℤ) • latticeSignedBasis d (i, b))
  | 0, x => by simp
  | k + 1, x => by
    have h1 : (latticeWalk d).Reaches x (x + latticeSignedBasis d (i, b)) := by
      apply Kernel.reaches_of_pos; rw [latticeWalk_apply_add_signedBasis]
      exact ENNReal.inv_pos.mpr (two_mul_natCast_ne_top d)
    refine h1.trans ?_
    have heq : (x + latticeSignedBasis d (i, b)) + (k : ℤ) • latticeSignedBasis d (i, b) =
        x + ((k + 1 : ℕ) : ℤ) • latticeSignedBasis d (i, b) := by
      push_cast; rw [add_smul, one_smul]; abel
    rw [← heq]
    exact latticeWalk_reaches_add_nat_smul d i b k (x + latticeSignedBasis d (i, b))

private lemma latticeWalk_reaches_add_zsmul_single (d : ℕ) [NeZero d] (i : Fin d) (c : ℤ)
    (x : Fin d → ℤ) :
    (latticeWalk d).Reaches x (x + c • Pi.single i 1) := by
  rcases Int.eq_nat_or_neg c with ⟨k, rfl | rfl⟩
  · simpa using latticeWalk_reaches_add_nat_smul d i true k x
  · convert latticeWalk_reaches_add_nat_smul d i false k x using 1; ext j; simp

/-- `latticeWalk d` is irreducible with respect to counting measure on `Fin d → ℤ`. -/
instance instIsIrreducibleCountLatticeWalk (d : ℕ) [NeZero d] :
    Kernel.IsIrreducible Measure.count (latticeWalk d) := by
  rw [Kernel.isIrreducible_count_iff_forall_reaches]
  intro x y
  suffices h : ∀ s : Finset (Fin d),
      (latticeWalk d).Reaches x (x + ∑ i ∈ s, (y i - x i) • Pi.single i 1) by
    convert h Finset.univ using 1; ext j; simp [Finset.sum_apply, Pi.single_apply]
  intro s; classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, ← add_comm (∑ j ∈ s, _), ← add_assoc]
    exact ih.trans (latticeWalk_reaches_add_zsmul_single d i (y i - x i) _)

/-- `latticeWalk d` is reversible with respect to counting measure on `Fin d → ℤ`. -/
theorem latticeWalk_isReversible_count (d : ℕ) [NeZero d] :
    (latticeWalk d).IsReversible Measure.count := by
  rw [Kernel.isReversible_iff_singleton]
  intro x y
  have hsym := latticeWalk_pow_symm d 1 x y
  rw [pow_one] at hsym
  rw [Measure.count_singleton, Measure.count_singleton, one_mul, one_mul, hsym]

/-- Counting measure on `Fin d → ℤ` is invariant for `latticeWalk d`. -/
theorem latticeWalk_invariant_count (d : ℕ) [NeZero d] :
    (latticeWalk d).Invariant Measure.count :=
  (latticeWalk_isReversible_count d).invariant

/-- Every state of `latticeWalk d` has period `2`. -/
@[simp, grind =]
theorem latticeWalk_period (d : ℕ) [NeZero d] (x : Fin d → ℤ) :
    (latticeWalk d).period x = 2 := by
  apply Nat.dvd_antisymm
  · apply Kernel.period_dvd_of_mem_returnLengths
    rw [Kernel.mem_returnLengths]
    refine ⟨by omega, ?_⟩
    let y := x + latticeSignedBasis d (0, true)
    have hstep1 : 0 < (latticeWalk d ^ 1) x {y} := by
      rw [pow_one, latticeWalk_apply_add_signedBasis]
      exact ENNReal.inv_pos.mpr (two_mul_natCast_ne_top d)
    have hstep2 : 0 < (latticeWalk d ^ 1) y {x} := by
      have heq : x = y + latticeSignedBasis d (0, false) := by ext j; simp [y]
      rw [pow_one, heq, latticeWalk_apply_add_signedBasis]
      exact ENNReal.inv_pos.mpr (two_mul_natCast_ne_top d)
    exact Kernel.pow_add_apply_pos hstep1 hstep2
  · rw [Kernel.dvd_period_iff]
    intro m hm
    rw [Kernel.mem_returnLengths] at hm
    rcases Nat.even_or_odd' m with ⟨k, rfl | rfl⟩
    · exact dvd_mul_right 2 k
    · exact (hm.2.ne' (latticeWalk_pow_odd_apply_self d k x)).elim

end BasicProps

end PaperLib.ProbabilityTheory
