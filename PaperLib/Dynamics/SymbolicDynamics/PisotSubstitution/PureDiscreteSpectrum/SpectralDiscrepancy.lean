/- Released under Apache 2.0 license as described in the file LICENSE. -/
module

public import PaperLib.Dynamics.SymbolicDynamics.PisotSubstitution.PureDiscreteSpectrum.SpectralContraction
public import PaperLib.Dynamics.SymbolicDynamics.PisotSubstitution.PureDiscreteSpectrum.SpectralPerron
public import PaperLib.Dynamics.SymbolicDynamics.PisotSubstitution.PureDiscreteSpectrum.AlgebraLegalWords

/-!
# Uniform discrepancy on all native legal bi-infinite blocks

Centering a row by its mean against the normalized right Perron vector
annihilates the Perron direction. Summing its absolute scalar iterates over
the finite set of first-level proper prefix populations gives a single
summable majorant for the two endpoint expansions of every block.

## Main results

* `stable_population_majorant` bounds iterated heights simultaneously on a finite set.
* `stable_prefix_digit_majorant` applies that bound to proper prefix populations.
* `native_pisot_legal_block_discrepancy` bounds discrepancies uniformly over legal blocks
  for a primitive irreducible Pisot substitution.

## References

* S. Akiyama, M. Barge, V. Berthé, J.-Y. Lee and A. Siegel, *On the Pisot substitution
  conjecture*, in Mathematics of Aperiodic Order, Progr. Math. 309 (2015), 33–72.
  DOI 10.1007/978-3-0348-0903-0_2.
* Chunqing Liu and Chuyu Liu, *Pure discrete spectrum for irreducible Pisot substitutions*
  (2026).
-/

public section

noncomputable section

open scoped BigOperators Matrix

namespace PaperLib.Pisot.Native

variable {alphabetCard : ℕ} [AlphabetSize alphabetCard]

/-- Length of letter `i` minus the frequency-weighted mean length. -/
@[expose] def centeredLetterRow (ℓ f : Letter → ℝ) (i : Letter) : ℝ := ℓ i - ℓ ⬝ᵥ f

theorem centeredLetterRow_def (ℓ f : Letter → ℝ) (i : Letter) :
    centeredLetterRow ℓ f i = ℓ i - ℓ ⬝ᵥ f := rfl

theorem centeredLetterRow_dot (ℓ f : Letter → ℝ) (hf : (∑ i, f i) = 1) :
    centeredLetterRow ℓ f ⬝ᵥ f = 0 := by
  simp only [centeredLetterRow, dotProduct, sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum,
    hf, mul_one, sub_self]

private theorem incidence_power_on_population (σ : Substitution) (n : ℕ) (d : Population) :
    (((incidence σ).map (Int.castRingHom ℝ)) ^ n).mulVec (fun i ↦ (d i : ℝ)) =
      fun i ↦ (((pushPopulation σ)^[n] d) i : ℝ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', ← Matrix.mulVec_mulVec, ih, Function.iterate_succ_apply']
    exact funext (fun i ↦ ((Int.castRingHom ℝ).map_mulVec (incidence σ) _ i).symm)

private theorem physicalHeight_eq_dotProduct (q : Letter → ℝ) (v : Population) :
    physicalHeight q v = q ⬝ᵥ (fun i ↦ (v i : ℝ)) := by
  simp [physicalHeight_def, Perron.populationHeight_def, dotProduct, Rat.smul_def, mul_comm]

/-- Let `σ` be an irreducible Pisot substitution with eigenvalue `β`, and let `f ≠ 0` be
a right `β`-eigenvector of its incidence matrix. If `q ⬝ᵥ f = 0`, each finite set of populations
`D` admits a nonnegative summable majorant `b` such that
`|physicalHeight q ((pushPopulation σ)^[n] d)| ≤ b n` for every `n` and every `d ∈ D`. -/
theorem stable_population_majorant (σ : Substitution) (β : ℝ)
    (hP : IsIrreduciblePisot σ β) (f q : Letter → ℝ) (hf0 : f ≠ 0)
    (hf : ((incidence σ).map (Int.castRingHom ℝ)).mulVec f = β • f) (hq : q ⬝ᵥ f = 0)
    (D : Finset Population) :
    ∃ b : ℕ → ℝ, (∀ n, 0 ≤ b n) ∧ Summable b ∧
      ∀ n d, d ∈ D → |physicalHeight q ((pushPopulation σ)^[n] d)| ≤ b n := by
  let b (n : ℕ) := ∑ d ∈ D, |physicalHeight q ((pushPopulation σ)^[n] d)|
  refine ⟨b, fun n ↦ Finset.sum_nonneg (fun _ _ ↦ abs_nonneg _), ?_, ?_⟩
  · apply summable_sum
    intro d _
    simpa only [physicalHeight_eq_dotProduct, incidence_power_on_population] using
      summable_stable_row_mulVec σ β hP f q hf0 hf hq (fun i ↦ (d i : ℝ))
  · intro n d hd
    exact Finset.single_le_sum (f := fun v ↦ |physicalHeight q ((pushPopulation σ)^[n] v)|)
      (fun _ _ ↦ abs_nonneg _) hd

/-- A common summable majorant on the exact proper prefix digits used in the
legal-block expansion. Each summand of the majorant is an actual native
population iterate. -/
theorem stable_prefix_digit_majorant (σ : Substitution) (β : ℝ)
    (hP : IsIrreduciblePisot σ β) (f q : Letter → ℝ) (hf0 : f ≠ 0)
    (hf : ((incidence σ).map (Int.castRingHom ℝ)).mulVec f = β • f) (hq : q ⬝ᵥ f = 0) :
    ∃ b : ℕ → ℝ, (∀ n, 0 ≤ b n) ∧ Summable b ∧
      ∀ n d, d ∈ properPrefixDigits σ → |physicalHeight q ((pushPopulation σ)^[n] d)| ≤ b n :=
  stable_population_majorant σ β hP f q hf0 hf hq (properPrefixDigits σ)

/-- From the original matrix hypotheses, a single positive normalized
frequency vector works for all letter weights. For every weight the centered
row powers are absolutely summable, and one constant bounds its discrepancy
on every native point, at every integer start and every natural block length. -/
theorem native_pisot_legal_block_discrepancy (σ : Substitution) (β : ℝ)
    (hprim : IsPrimitive σ) (hP : IsIrreduciblePisot σ β) :
    ∃ f : Letter → ℝ, (∀ i, 0 < f i) ∧ (∑ i, f i) = 1 ∧
      ((incidence σ).map (Int.castRingHom ℝ)).mulVec f = β • f ∧
      ∀ ℓ : Letter → ℝ,
        Summable (fun n : ℕ ↦ ∑ i,
          |(centeredLetterRow ℓ f ᵥ* ((incidence σ).map (Int.castRingHom ℝ)) ^ n) i|) ∧
        ∃ K : ℝ, 0 ≤ K ∧ ∀ (x : Subshift σ) (k : ℤ) (n : ℕ),
          |physicalHeight (centeredLetterRow ℓ f) (population (block x.val k n))| ≤ K := by
  obtain ⟨f, hpos, hsum, hf⟩ := exists_native_perron_frequency σ β hprim hP
  have hf0 : f ≠ 0 := fun h ↦ (hpos 0).ne' (congrFun h 0)
  refine ⟨f, hpos, hsum, hf, fun ℓ ↦ ?_⟩
  have hq := centeredLetterRow_dot ℓ f hsum
  refine ⟨summable_stable_row_powers σ β hP f _ hf0 hf hq, ?_⟩
  obtain ⟨b, hb0, hbs, hb⟩ := stable_prefix_digit_majorant σ β hP f _ hf0 hf hq
  exact ⟨2 * ∑' n, b n, mul_nonneg (by norm_num) (tsum_nonneg hb0),
    legal_block_discrepancy_of_summable σ _ b hb0 hbs hb⟩


end PaperLib.Pisot.Native
