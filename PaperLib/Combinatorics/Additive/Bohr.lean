module

public import Mathlib.Analysis.Fourier.FiniteAbelian.Orthogonality
public import Mathlib.Combinatorics.Additive.Energy

import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality

/-!
# Character Sums, Large Spectra, Bohr Sets, and Bogolyubov's Lemma

This module develops discrete Fourier analysis on finite abelian groups for additive combinatorics:

1. **Subset character sums (`AddChar.charSum`)**: evaluation at empty/singleton sets and the trivial
   character, unit-circle norm bound `‖ψ.charSum A‖ ≤ #A`, and conjugation under negation
   `ψ.charSum (-A) = star (ψ.charSum A)`.
2. **Large spectra (`AddChar.largeSpectrum`)**: the `η`-large spectrum
   `{ψ : AddChar G ℂ | η * #A ≤ ‖ψ.charSum A‖}`, antitonicity in `η`, trivial-character membership
   for `η ≤ 1`, emptiness for `1 < η`, and concrete `ZMod 4` witnesses separating characters inside
   and outside the large spectrum.
3. **Chordal Bohr sets (`AddChar.bohrSet`, `AddChar.bohrFinset`)**: level sets
   `{x : G | ∀ ψ ∈ Γ, ‖ψ x - 1‖ ≤ ρ}`, zero membership, negation symmetry, monotonicity in `(Γ, ρ)`,
   dilated subadditivity `bohrSet Γ ρ₁ + bohrSet Γ ρ₂ ⊆ bohrSet Γ (ρ₁ + ρ₂)`, the quadrant
   pigeonhole bound `Fintype.card G ≤ 4 ^ #Γ * #(bohrFinset Γ (Real.sqrt 2))`, and the general
   `ℓ^∞`-grid pigeonhole bound
   `Fintype.card G ≤ (max 1 ⌈2 * Real.sqrt 2 / ρ⌉₊) ^ (2 * #Γ) * #(bohrFinset Γ ρ)`.
4. **Parseval, Fourier energy, spectrum bound, and three-fold covering**: Parseval's identity
   `∑ ψ, ‖ψ.charSum A‖ ^ 2 = Fintype.card G * #A`, fourth-moment additive energy identities
   `∑ ψ, ‖ψ.charSum A‖ ^ 2 * ‖ψ.charSum B‖ ^ 2 = Fintype.card G * E[A, B]` and
   `∑ ψ, ‖ψ.charSum A‖ ^ 4 = Fintype.card G * E[A]`, the Parseval large-spectrum cardinality bound
   `η ^ 2 * #A * #(largeSpectrum A η) ≤ Fintype.card G`, the Fourier-uniform additive energy bound,
   and three-fold sumset covering `A + B + C = Finset.univ`.
5. **Bogolyubov's lemma (`AddChar.bogolyubovSpectrum`, `AddChar.bogolyubov`)**: for any nonempty
   `A ⊆ G` of density `α = #A / Fintype.card G`, the nontrivial `√(α / 2)`-large spectrum `Γ`
   satisfies `#Γ + 1 ≤ 2 / α ^ 2`, `Fintype.card G ≤ 4 ^ #Γ * #(bohrFinset Γ (Real.sqrt 2))`, and
   `bohrFinset Γ (Real.sqrt 2) ⊆ (A + A) - (A + A)`.

## Main declarations

- `AddChar.charSum`, `AddChar.norm_charSum_le_card`, `AddChar.charSum_neg`
- `AddChar.largeSpectrum`, `AddChar.largeSpectrum_anti`, `AddChar.zero_mem_largeSpectrum`,
  `AddChar.largeSpectrum_eq_empty_of_one_lt`
- `AddChar.bohrSet`, `AddChar.bohrFinset`, `AddChar.neg_bohrSet`, `AddChar.neg_bohrFinset`,
  `AddChar.bohrSet_mono`, `AddChar.bohrFinset_mono`, `AddChar.add_bohrSet_subset`,
  `AddChar.add_bohrFinset_subset`
- `AddChar.sum_norm_charSum_sq`, `AddChar.sum_norm_charSum_sq_mul_sq`,
  `AddChar.sum_norm_charSum_pow_four`, `AddChar.mul_card_largeSpectrum_le`,
  `AddChar.card_mul_addEnergy_le_of_norm_charSum_le`,
  `AddChar.add_add_eq_univ_of_norm_charSum_le`
- `AddChar.card_le_four_pow_mul_card_bohrFinset_sqrt_two`,
  `AddChar.card_le_grid_pow_mul_card_bohrFinset`
- `AddChar.bogolyubovSpectrum`, `AddChar.bogolyubov_card_add_one_le`,
  `AddChar.bogolyubov_card_lt`, `AddChar.bogolyubov_bohrFinset_subset_add_sub_add`,
  `AddChar.bogolyubov`

## References

* James A. Davis, Sophie Huczynska, Laura Johnson, John Polhill, *Denniston partial difference
  sets exist in the odd prime case*, arXiv:2311.00512 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Finset
open scoped BigOperators Pointwise Combinatorics.Additive

namespace AddChar

/-! ### Subset Character Sums, Large Spectra, and Chordal Bohr Sets -/

section CharSumMonoid

variable {G : Type*} [AddCommMonoid G]

/-- The subset character sum `∑ a ∈ A, ψ a` of a finite subset `A ⊆ G` at a complex additive
character `ψ : AddChar G ℂ`. -/
def charSum (ψ : AddChar G ℂ) (A : Finset G) : ℂ :=
  ∑ a ∈ A, ψ a

/-- Definitional unfolding of `AddChar.charSum`. -/
theorem charSum_def (ψ : AddChar G ℂ) (A : Finset G) :
    ψ.charSum A = ∑ a ∈ A, ψ a := rfl

/-- The subset character sum over the empty set is `0`. -/
@[simp, grind =]
theorem charSum_empty (ψ : AddChar G ℂ) : ψ.charSum ∅ = 0 := by
  simp [charSum]

/-- The subset character sum over a singleton `{a}` equals `ψ a`. -/
@[simp, grind =]
theorem charSum_singleton (ψ : AddChar G ℂ) (a : G) : ψ.charSum {a} = ψ a := by
  simp [charSum]

/-- Evaluating the trivial character sum on a finite subset `A` returns `#A`. -/
@[simp, grind =]
theorem zero_charSum (A : Finset G) : (0 : AddChar G ℂ).charSum A = #A := by
  simp [charSum]

end CharSumMonoid

section CharSumFiniteGroup

variable {G : Type*} [AddCommGroup G] [Finite G]

/-- Triangle-inequality bound `‖ψ.charSum A‖ ≤ #A` for a character on a finite abelian group. -/
theorem norm_charSum_le_card (ψ : AddChar G ℂ) (A : Finset G) :
    ‖ψ.charSum A‖ ≤ #A := by
  calc
    ‖ψ.charSum A‖ ≤ ∑ a ∈ A, ‖ψ a‖ := norm_sum_le A _
    _ = ∑ _a ∈ A, (1 : ℝ) := sum_congr rfl fun a _ ↦ ψ.norm_apply a
    _ = #A := by simp

/-- Evaluating `ψ.charSum` on the negated subset `-A` conjugates the character sum. -/
theorem charSum_neg [DecidableEq G] (ψ : AddChar G ℂ) (A : Finset G) :
    ψ.charSum (-A) = star (ψ.charSum A) := by
  rw [charSum, charSum, Finset.neg_def, Finset.sum_image neg_injective.injOn, star_sum]
  exact Finset.sum_congr rfl fun a _ ↦ ψ.map_neg_eq_conj a

end CharSumFiniteGroup

section LargeSpectrum

variable {G : Type*} [AddCommGroup G] [Fintype G]

/-- The `η`-large spectrum `{ψ : AddChar G ℂ | η * #A ≤ ‖ψ.charSum A‖}` of a subset `A ⊆ G`. -/
noncomputable def largeSpectrum (A : Finset G) (η : ℝ) : Finset (AddChar G ℂ) :=
  univ.filter fun ψ ↦ η * #A ≤ ‖ψ.charSum A‖

/-- Definitional unfolding of `AddChar.largeSpectrum`. -/
theorem largeSpectrum_def (A : Finset G) (η : ℝ) :
    largeSpectrum A η = univ.filter fun ψ ↦ η * #A ≤ ‖ψ.charSum A‖ := rfl

/-- Membership characterization of `AddChar.largeSpectrum`. -/
@[simp, grind =]
theorem mem_largeSpectrum_iff {A : Finset G} {η : ℝ} {ψ : AddChar G ℂ} :
    ψ ∈ largeSpectrum A η ↔ η * #A ≤ ‖ψ.charSum A‖ := by
  simp [largeSpectrum]

/-- The `η`-large spectrum is antitone in the threshold parameter `η`. -/
theorem largeSpectrum_anti (A : Finset G) : Antitone (largeSpectrum A) := by
  intro η₁ η₂ hη ψ hψ
  rw [mem_largeSpectrum_iff] at hψ ⊢
  exact (mul_le_mul_of_nonneg_right hη (Nat.cast_nonneg #A)).trans hψ

/-- The trivial character `0` belongs to `largeSpectrum A η` whenever `η ≤ 1`. -/
theorem zero_mem_largeSpectrum {A : Finset G} {η : ℝ} (hη : η ≤ 1) :
    0 ∈ largeSpectrum A η := by
  rw [mem_largeSpectrum_iff, zero_charSum, Complex.norm_natCast]
  nlinarith [Nat.cast_nonneg (α := ℝ) #A]

/-- For nonempty `A` and `1 < η`, the `η`-large spectrum of `A` is empty. -/
theorem largeSpectrum_eq_empty_of_one_lt {A : Finset G} {η : ℝ}
    (hA : A.Nonempty) (hη : 1 < η) :
    largeSpectrum A η = ∅ := by
  rw [eq_empty_iff_forall_notMem]
  intro ψ hψ
  have hle := norm_charSum_le_card ψ A
  have hge := mem_largeSpectrum_iff.mp hψ
  have hpos : (0 : ℝ) < #A := Nat.cast_pos.mpr hA.card_pos
  nlinarith

end LargeSpectrum

section BohrDefs

variable {G : Type*} [AddCommGroup G]

/-- The chordal Bohr set `{x : G | ∀ ψ ∈ Γ, ‖ψ x - 1‖ ≤ ρ}` associated to a finite frequency set
`Γ` of complex additive characters and a real radius `ρ`. -/
def bohrSet (Γ : Finset (AddChar G ℂ)) (ρ : ℝ) : Set G :=
  {x : G | ∀ ψ ∈ Γ, ‖ψ x - 1‖ ≤ ρ}

/-- Definitional unfolding of `AddChar.bohrSet`. -/
theorem bohrSet_def (Γ : Finset (AddChar G ℂ)) (ρ : ℝ) :
    bohrSet Γ ρ = {x : G | ∀ ψ ∈ Γ, ‖ψ x - 1‖ ≤ ρ} := rfl

/-- Membership characterization of `AddChar.bohrSet`. -/
@[simp, grind =]
theorem mem_bohrSet_iff {Γ : Finset (AddChar G ℂ)} {ρ : ℝ} {x : G} :
    x ∈ bohrSet Γ ρ ↔ ∀ ψ ∈ Γ, ‖ψ x - 1‖ ≤ ρ := Iff.rfl

/-- Zero belongs to `bohrSet Γ ρ` whenever `0 ≤ ρ`. -/
theorem zero_mem_bohrSet {Γ : Finset (AddChar G ℂ)} {ρ : ℝ} (hρ : 0 ≤ ρ) :
    0 ∈ bohrSet Γ ρ := by
  simp [hρ]

/-- Monotonicity of `bohrSet`: shrinking the frequency set `Γ` and enlarging the radius `ρ`
enlarges the Bohr set. -/
theorem bohrSet_mono {Γ₁ Γ₂ : Finset (AddChar G ℂ)} {ρ₁ ρ₂ : ℝ}
    (hΓ : Γ₁ ⊆ Γ₂) (hρ : ρ₁ ≤ ρ₂) :
    bohrSet Γ₂ ρ₁ ⊆ bohrSet Γ₁ ρ₂ :=
  fun _ hx ψ hψ ↦ (hx ψ (hΓ hψ)).trans hρ

end BohrDefs

section BohrSetFinite

variable {G : Type*} [AddCommGroup G] [Finite G]

/-- Chordal Bohr sets on a finite abelian group are symmetric under negation. -/
@[simp]
theorem neg_bohrSet (Γ : Finset (AddChar G ℂ)) (ρ : ℝ) :
    -bohrSet Γ ρ = bohrSet Γ ρ := by
  ext x
  simp only [Set.mem_neg, mem_bohrSet_iff]
  refine forall₂_congr fun ψ _ ↦ ?_
  have hnorm : ‖ψ (-x) - 1‖ = ‖ψ x - 1‖ := by
    calc
      ‖ψ (-x) - 1‖ = ‖(starRingEnd ℂ) (ψ x - 1)‖ := by rw [ψ.map_neg_eq_conj, map_sub, map_one]
      _ = ‖ψ x - 1‖ := RCLike.norm_conj _
  rw [hnorm]

/-- Dilated subadditivity `bohrSet Γ ρ₁ + bohrSet Γ ρ₂ ⊆ bohrSet Γ (ρ₁ + ρ₂)` on a finite abelian
group. -/
theorem add_bohrSet_subset (Γ : Finset (AddChar G ℂ)) (ρ₁ ρ₂ : ℝ) :
    bohrSet Γ ρ₁ + bohrSet Γ ρ₂ ⊆ bohrSet Γ (ρ₁ + ρ₂) := by
  rintro _ ⟨x, hx, y, hy, rfl⟩ ψ hψ
  calc
    ‖ψ (x + y) - 1‖ = ‖ψ x * (ψ y - 1) + (ψ x - 1)‖ := by
      rw [ψ.map_add_eq_mul]; ring_nf
    _ ≤ ‖ψ x * (ψ y - 1)‖ + ‖ψ x - 1‖ := norm_add_le _ _
    _ = ‖ψ y - 1‖ + ‖ψ x - 1‖ := by rw [norm_mul, ψ.norm_apply, one_mul]
    _ ≤ ρ₁ + ρ₂ := by linarith [hx ψ hψ, hy ψ hψ]

end BohrSetFinite

section BohrFinset

variable {G : Type*} [AddCommGroup G] [Fintype G]

/-- The chordal Bohr set on a finite abelian group `G` packaged as a `Finset G`. -/
noncomputable def bohrFinset (Γ : Finset (AddChar G ℂ)) (ρ : ℝ) : Finset G :=
  univ.filter fun x ↦ ∀ ψ ∈ Γ, ‖ψ x - 1‖ ≤ ρ

/-- Definitional unfolding of `AddChar.bohrFinset`. -/
theorem bohrFinset_def (Γ : Finset (AddChar G ℂ)) (ρ : ℝ) :
    bohrFinset Γ ρ = univ.filter fun x ↦ ∀ ψ ∈ Γ, ‖ψ x - 1‖ ≤ ρ := rfl

/-- Membership characterization of `AddChar.bohrFinset`. -/
@[simp, grind =]
theorem mem_bohrFinset_iff {Γ : Finset (AddChar G ℂ)} {ρ : ℝ} {x : G} :
    x ∈ bohrFinset Γ ρ ↔ ∀ ψ ∈ Γ, ‖ψ x - 1‖ ≤ ρ := by
  simp [bohrFinset]

/-- Coercing `AddChar.bohrFinset Γ ρ` to `Set G` yields `AddChar.bohrSet Γ ρ`. -/
@[simp]
theorem coe_bohrFinset (Γ : Finset (AddChar G ℂ)) (ρ : ℝ) :
    (bohrFinset Γ ρ : Set G) = bohrSet Γ ρ := by
  ext x
  simp

/-- Zero belongs to `bohrFinset Γ ρ` whenever `0 ≤ ρ`. -/
theorem zero_mem_bohrFinset {Γ : Finset (AddChar G ℂ)} {ρ : ℝ} (hρ : 0 ≤ ρ) :
    0 ∈ bohrFinset Γ ρ := by
  simp [hρ]

/-- Monotonicity of `bohrFinset` in the frequency set `Γ` (antitone) and radius `ρ` (monotone). -/
theorem bohrFinset_mono {Γ₁ Γ₂ : Finset (AddChar G ℂ)} {ρ₁ ρ₂ : ℝ}
    (hΓ : Γ₁ ⊆ Γ₂) (hρ : ρ₁ ≤ ρ₂) :
    bohrFinset Γ₂ ρ₁ ⊆ bohrFinset Γ₁ ρ₂ := by
  rw [← coe_subset, coe_bohrFinset, coe_bohrFinset]
  exact bohrSet_mono hΓ hρ

/-- Negation symmetry `-bohrFinset Γ ρ = bohrFinset Γ ρ` on a finite abelian group. -/
@[simp]
theorem neg_bohrFinset [DecidableEq G] (Γ : Finset (AddChar G ℂ)) (ρ : ℝ) :
    -bohrFinset Γ ρ = bohrFinset Γ ρ := by
  apply coe_injective
  rw [Finset.coe_neg, coe_bohrFinset, neg_bohrSet]

/-- Dilated subadditivity `bohrFinset Γ ρ₁ + bohrFinset Γ ρ₂ ⊆ bohrFinset Γ (ρ₁ + ρ₂)`. -/
theorem add_bohrFinset_subset [DecidableEq G] (Γ : Finset (AddChar G ℂ)) (ρ₁ ρ₂ : ℝ) :
    bohrFinset Γ ρ₁ + bohrFinset Γ ρ₂ ⊆ bohrFinset Γ (ρ₁ + ρ₂) := by
  rw [← coe_subset, Finset.coe_add, coe_bohrFinset, coe_bohrFinset, coe_bohrFinset]
  exact add_bohrSet_subset Γ ρ₁ ρ₂

end BohrFinset

/-! ### Non-Vacuity and Non-Tautology Witnesses on `ZMod 4` -/

private lemma zmod_four_one_apply_one :
    (zmodAddEquiv (1 : ZMod 4)) (1 : ZMod 4) = Complex.I := by
  rw [zmodAddEquiv_apply]
  change (zmod 4 ((1 : ℤ) : ZMod 4) ((1 : ℤ) : ZMod 4) : ℂ) = Complex.I
  rw [zmod_intCast, Circle.coe_exp]
  have hdiv : ((2 * Real.pi * ((1 : ℤ) * (1 : ℤ) / (4 : ℕ)) : ℝ) : ℂ) * Complex.I =
      Real.pi / 2 * Complex.I := by push_cast; ring
  rw [hdiv, Complex.exp_pi_div_two_mul_I]

private lemma zmod_four_one_apply_two :
    (zmodAddEquiv (1 : ZMod 4)) (2 : ZMod 4) = -1 := by
  have h : (2 : ZMod 4) = 1 + 1 := rfl
  rw [h, map_add_eq_mul, zmod_four_one_apply_one]
  simp

/-- Non-vacuity and non-tautology witness on the nontrivial group `ZMod 4`: for `A = {0, 2}` and
`η = 1 / 2`, the character `zmodAddEquiv 2` lies in `largeSpectrum A (1 / 2)` while
`zmodAddEquiv 1` does not. -/
theorem exists_mem_and_notMem_largeSpectrum_zmod_four :
    ∃ (A : Finset (ZMod 4)) (ψ₁ ψ₂ : AddChar (ZMod 4) ℂ),
      ψ₁ ≠ 0 ∧ ψ₁ ∈ largeSpectrum A (1 / 2) ∧ ψ₂ ∉ largeSpectrum A (1 / 2) := by
  refine ⟨{0, 2}, zmodAddEquiv 2, zmodAddEquiv 1, ?_, ?_, ?_⟩
  · intro h0
    have := zmodAddEquiv.injective (h0.trans (map_zero zmodAddEquiv).symm)
    revert this; decide
  · rw [mem_largeSpectrum_iff]
    have hcard : #({0, 2} : Finset (ZMod 4)) = 2 := by decide
    have h2 : zmodAddEquiv (2 : ZMod 4) = zmodAddEquiv 1 + zmodAddEquiv 1 :=
      zmodAddEquiv.map_add 1 1
    have hval : (zmodAddEquiv (2 : ZMod 4)).charSum {0, 2} = 2 := by
      rw [charSum_def, sum_pair (by decide), map_zero_eq_one, h2, AddChar.add_apply,
        zmod_four_one_apply_two]
      norm_num
    rw [hcard, hval]
    norm_num
  · rw [mem_largeSpectrum_iff]
    have hcard : #({0, 2} : Finset (ZMod 4)) = 2 := by decide
    have hval : (zmodAddEquiv (1 : ZMod 4)).charSum {0, 2} = 0 := by
      rw [charSum_def, sum_pair (by decide), map_zero_eq_one, zmod_four_one_apply_two]
      ring
    rw [hcard, hval, norm_zero]
    norm_num

/-- Non-vacuity and non-tautology witness on the nontrivial group `ZMod 4`: for the singleton
frequency set `Γ = {zmodAddEquiv 1}` and radius `ρ = 1`, `0 ∈ bohrSet Γ 1` whereas
`2 ∉ bohrSet Γ 1`. -/
theorem exists_mem_and_notMem_bohrSet_zmod_four :
    ∃ (Γ : Finset (AddChar (ZMod 4) ℂ)) (x y : ZMod 4),
      x ∈ bohrSet Γ 1 ∧ y ∉ bohrSet Γ 1 := by
  refine ⟨{zmodAddEquiv 1}, 0, 2, zero_mem_bohrSet zero_le_one, ?_⟩
  rw [mem_bohrSet_iff]
  push Not
  refine ⟨zmodAddEquiv 1, mem_singleton_self _, ?_⟩
  rw [zmod_four_one_apply_two]
  norm_num

/-! ### Parseval Identity, Fourth-Moment Energy, Spectrum Bound, and Three-Fold Mixing -/

private lemma norm_charSum_sq_eq {G : Type*} [AddCommGroup G] [Finite G]
    (ψ : AddChar G ℂ) (A : Finset G) :
    (‖ψ.charSum A‖ ^ 2 : ℂ) = ∑ x ∈ A ×ˢ A, ψ (x.1 - x.2) := by
  rw [← Complex.mul_conj', charSum, map_sum, sum_mul]
  simp_rw [mul_sum, ← sum_product']
  refine sum_congr rfl fun x _ ↦ ?_
  rw [← ψ.map_neg_eq_conj, ← ψ.map_add_eq_mul, sub_eq_add_neg]

private lemma norm_sub_one_sq_eq_two_sub_two_re {z : ℂ} (hz : ‖z‖ = 1) :
    ‖z - 1‖ ^ 2 = 2 - 2 * z.re := by
  rw [Complex.sq_norm, Complex.normSq_sub, Complex.normSq_one, ← Complex.sq_norm, hz,
    map_one, mul_one]
  ring

section Parseval

variable {G : Type*} [AddCommGroup G] [Fintype G]

/-- **Parseval's identity** for subset character sums on a finite abelian group:
`∑ ψ, ‖ψ.charSum A‖ ^ 2 = Fintype.card G * #A`. -/
theorem sum_norm_charSum_sq (A : Finset G) :
    ∑ ψ : AddChar G ℂ, ‖ψ.charSum A‖ ^ 2 = (Fintype.card G : ℝ) * #A := by
  classical
  apply Complex.ofReal_injective
  push_cast
  simp_rw [norm_charSum_sq_eq]
  rw [sum_comm]
  simp_rw [sum_apply_eq_ite, sub_eq_zero]
  rw [sum_ite, sum_const, nsmul_eq_mul, sum_const_zero, add_zero]
  have hdiag : #{x ∈ A ×ˢ A | x.1 = x.2} = #A := by
    rw [← card_image_of_injOn (f := Prod.fst)]
    · congr 1; ext a; simp
    · rintro ⟨a₁, a₂⟩ h₁ ⟨b₁, b₂⟩ h₂ (rfl : a₁ = b₁)
      simp only [mem_coe, mem_filter, mem_product] at h₁ h₂
      exact Prod.ext rfl (h₁.2.symm.trans h₂.2)
  rw [hdiag, mul_comm]

/-- **Large-spectrum cardinality bound**: for every `0 ≤ η`,
`η ^ 2 * #A * #(largeSpectrum A η) ≤ Fintype.card G`. -/
theorem mul_card_largeSpectrum_le {A : Finset G} {η : ℝ} (hη : 0 ≤ η) :
    η ^ 2 * #A * #(largeSpectrum A η) ≤ Fintype.card G := by
  rcases A.eq_empty_or_nonempty with rfl | hA
  · simp
  have hApos : (0 : ℝ) < #A := Nat.cast_pos.mpr hA.card_pos
  have h0 : 0 ≤ η * #A := mul_nonneg hη hApos.le
  have hsum : (#(largeSpectrum A η) : ℝ) * (η * #A) ^ 2 ≤
      ∑ ψ : AddChar G ℂ, ‖ψ.charSum A‖ ^ 2 := by
    calc
      (#(largeSpectrum A η) : ℝ) * (η * #A) ^ 2
        = ∑ _ψ ∈ largeSpectrum A η, (η * #A) ^ 2 := by simp
      _ ≤ ∑ ψ ∈ largeSpectrum A η, ‖ψ.charSum A‖ ^ 2 :=
        sum_le_sum fun ψ hψ ↦ sq_le_sq' (by linarith [norm_nonneg (ψ.charSum A)])
          (mem_largeSpectrum_iff.mp hψ)
      _ ≤ ∑ ψ : AddChar G ℂ, ‖ψ.charSum A‖ ^ 2 :=
        sum_le_univ_sum_of_nonneg fun ψ ↦ sq_nonneg _
  rw [sum_norm_charSum_sq] at hsum
  nlinarith

end Parseval

section ParsevalAndEnergy

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

/-- **Fourier additive energy identity** for two subsets `A, B ⊆ G`:
`∑ ψ, ‖ψ.charSum A‖ ^ 2 * ‖ψ.charSum B‖ ^ 2 = Fintype.card G * E[A, B]`. -/
theorem sum_norm_charSum_sq_mul_sq (A B : Finset G) :
    ∑ ψ : AddChar G ℂ, ‖ψ.charSum A‖ ^ 2 * ‖ψ.charSum B‖ ^ 2 =
      (Fintype.card G : ℝ) * E[A, B] := by
  apply Complex.ofReal_injective
  push_cast
  simp_rw [norm_charSum_sq_eq]
  have hprod : ∀ ψ : AddChar G ℂ,
      (∑ x ∈ A ×ˢ A, ψ (x.1 - x.2)) * ∑ y ∈ B ×ˢ B, ψ (y.1 - y.2) =
        ∑ z ∈ (A ×ˢ A) ×ˢ B ×ˢ B, ψ (z.1.1 - z.1.2) * ψ (z.2.1 - z.2.2) := by
    intro ψ
    rw [sum_mul]
    simp_rw [mul_sum]
    rw [← sum_product']
  simp_rw [hprod]
  rw [sum_comm]
  have hterm : ∀ x : (G × G) × G × G,
      ∑ ψ : AddChar G ℂ, ψ (x.1.1 - x.1.2) * ψ (x.2.1 - x.2.2) =
        if x.1.1 + x.2.1 = x.1.2 + x.2.2 then (Fintype.card G : ℂ) else 0 := by
    intro x
    simp_rw [← map_add_eq_mul, show x.1.1 - x.1.2 + (x.2.1 - x.2.2) =
      (x.1.1 + x.2.1) - (x.1.2 + x.2.2) by abel, sum_apply_eq_ite, sub_eq_zero]
  simp_rw [hterm]
  rw [sum_ite, sum_const, nsmul_eq_mul, sum_const_zero, add_zero, mul_comm]
  rfl

/-- **Fourth-moment Fourier identity** for the additive energy `E[A]` of a single subset `A ⊆ G`:
`∑ ψ, ‖ψ.charSum A‖ ^ 4 = Fintype.card G * E[A]`. -/
theorem sum_norm_charSum_pow_four (A : Finset G) :
    ∑ ψ : AddChar G ℂ, ‖ψ.charSum A‖ ^ 4 = (Fintype.card G : ℝ) * E[A] := by
  simpa only [show ∀ x : ℝ, x ^ 2 * x ^ 2 = x ^ 4 by intro x; ring] using
    sum_norm_charSum_sq_mul_sq A A

/-- **Fourier-uniform additive energy bound**: if `0 ≤ M` bounds `‖ψ.charSum A‖` at every
nontrivial character `ψ ≠ 0`, then
`Fintype.card G * E[A] ≤ #A ^ 4 + M ^ 2 * Fintype.card G * #A`. -/
theorem card_mul_addEnergy_le_of_norm_charSum_le {A : Finset G} {M : ℝ} (hM : 0 ≤ M)
    (hψ : ∀ ψ : AddChar G ℂ, ψ ≠ 0 → ‖ψ.charSum A‖ ≤ M) :
    (Fintype.card G : ℝ) * E[A] ≤ (#A : ℝ) ^ 4 + M ^ 2 * Fintype.card G * #A := by
  classical
  rw [← sum_norm_charSum_pow_four, ← sum_erase_add _ _ (mem_univ (0 : AddChar G ℂ)),
    zero_charSum, Complex.norm_natCast, add_comm]
  have hbound : ∑ ψ ∈ univ.erase (0 : AddChar G ℂ), ‖ψ.charSum A‖ ^ 4 ≤
      M ^ 2 * ∑ ψ : AddChar G ℂ, ‖ψ.charSum A‖ ^ 2 :=
    calc
      ∑ ψ ∈ univ.erase (0 : AddChar G ℂ), ‖ψ.charSum A‖ ^ 4
        ≤ ∑ ψ ∈ univ.erase (0 : AddChar G ℂ), M ^ 2 * ‖ψ.charSum A‖ ^ 2 := by
          refine sum_le_sum fun ψ hmem ↦ ?_
          have hle := hψ ψ (mem_erase.mp hmem).1
          have hsq : ‖ψ.charSum A‖ ^ 2 ≤ M ^ 2 :=
            sq_le_sq' (by linarith [norm_nonneg (ψ.charSum A)]) hle
          calc
            ‖ψ.charSum A‖ ^ 4 = ‖ψ.charSum A‖ ^ 2 * ‖ψ.charSum A‖ ^ 2 := by ring
            _ ≤ M ^ 2 * ‖ψ.charSum A‖ ^ 2 :=
              mul_le_mul_of_nonneg_right hsq (sq_nonneg _)
      _ = M ^ 2 * ∑ ψ ∈ univ.erase (0 : AddChar G ℂ), ‖ψ.charSum A‖ ^ 2 := by rw [mul_sum]
      _ ≤ M ^ 2 * ∑ ψ : AddChar G ℂ, ‖ψ.charSum A‖ ^ 2 :=
        mul_le_mul_of_nonneg_left
          (sum_le_univ_sum_of_nonneg fun ψ ↦ sq_nonneg _) (sq_nonneg M)
  rw [sum_norm_charSum_sq, ← mul_assoc] at hbound
  linarith

/-- **Three-fold sumset covering**: if `A, B, C ⊆ G` are nonempty, `‖ψ.charSum C‖ ≤ M` for every
nontrivial character `ψ ≠ 0`, and `M ^ 2 * (Fintype.card G) ^ 2 < #A * #B * #C ^ 2`, then
`A + B + C = Finset.univ`. -/
theorem add_add_eq_univ_of_norm_charSum_le {A B C : Finset G} {M : ℝ}
    (hA : A.Nonempty) (hB : B.Nonempty) (hC : C.Nonempty)
    (hψ : ∀ ψ : AddChar G ℂ, ψ ≠ 0 → ‖ψ.charSum C‖ ≤ M)
    (hM : M ^ 2 * (Fintype.card G : ℝ) ^ 2 < #A * #B * (#C : ℝ) ^ 2) :
    A + B + C = univ := by
  classical
  rcases subsingleton_or_nontrivial G with hsub | hnt
  · obtain ⟨a, ha⟩ := hA
    obtain ⟨b, hb⟩ := hB
    obtain ⟨c, hc⟩ := hC
    ext g
    simp only [mem_univ, iff_true]
    rw [Subsingleton.elim g (a + b + c)]
    exact add_mem_add (add_mem_add ha hb) hc
  have hM0 : 0 ≤ M := by
    obtain ⟨x, y, hxy⟩ := exists_pair_ne G
    obtain ⟨ψ, hψ1⟩ := exists_apply_ne_zero.mpr (sub_ne_zero.mpr hxy)
    have hψ0 : ψ ≠ 0 := fun h0 ↦ hψ1 (h0 ▸ AddChar.zero_apply _)
    exact (norm_nonneg _).trans (hψ ψ hψ0)
  ext g
  simp only [mem_univ, iff_true]
  by_contra hg
  have hrep_zero : ∀ a ∈ A, ∀ b ∈ B, ∀ c ∈ C, a + b + c ≠ g := by
    intro a ha b hb c hc heq
    exact hg (heq ▸ add_mem_add (add_mem_add ha hb) hc)
  have horth : ∑ ψ : AddChar G ℂ, ψ.charSum A * ψ.charSum B * ψ.charSum C * star (ψ g) = 0 := by
    calc
      ∑ ψ : AddChar G ℂ, ψ.charSum A * ψ.charSum B * ψ.charSum C * star (ψ g)
        = ∑ ψ : AddChar G ℂ, ∑ x ∈ (A ×ˢ B) ×ˢ C, ψ (x.1.1 + x.1.2 + x.2 - g) := by
          refine sum_congr rfl fun ψ _ ↦ ?_
          have hab : ψ.charSum A * ψ.charSum B = ∑ ab ∈ A ×ˢ B, ψ ab.1 * ψ ab.2 := by
            rw [charSum, charSum, sum_mul]
            simp_rw [mul_sum]
            rw [← sum_product']
          have habc : ψ.charSum A * ψ.charSum B * ψ.charSum C =
              ∑ x ∈ (A ×ˢ B) ×ˢ C, ψ x.1.1 * ψ x.1.2 * ψ x.2 := by
            rw [hab, charSum, sum_mul]
            simp_rw [mul_sum]
            rw [← sum_product']
          rw [habc, sum_mul]
          refine sum_congr rfl fun x _ ↦ ?_
          change ψ x.1.1 * ψ x.1.2 * ψ x.2 * (starRingEnd ℂ) (ψ g) =
            ψ (x.1.1 + x.1.2 + x.2 - g)
          rw [← ψ.map_neg_eq_conj, ← ψ.map_add_eq_mul, ← ψ.map_add_eq_mul,
            ← ψ.map_add_eq_mul, sub_eq_add_neg]
      _ = ∑ x ∈ (A ×ˢ B) ×ˢ C, ∑ ψ : AddChar G ℂ, ψ (x.1.1 + x.1.2 + x.2 - g) := sum_comm
      _ = 0 := by
          refine sum_eq_zero fun x hx ↦ ?_
          simp only [mem_product] at hx
          rw [sum_apply_eq_ite, ite_eq_right_iff.mpr fun h0 ↦
            False.elim (hrep_zero x.1.1 hx.1.1 x.1.2 hx.1.2 x.2 hx.2 (sub_eq_zero.mp h0))]
  rw [← add_sum_erase _ _ (mem_univ (0 : AddChar G ℂ)), zero_charSum, zero_charSum,
    zero_charSum, AddChar.zero_apply, star_one, mul_one] at horth
  have hmain_eq : ((#A : ℂ) * #B * #C) =
      -∑ ψ ∈ univ.erase (0 : AddChar G ℂ),
        ψ.charSum A * ψ.charSum B * ψ.charSum C * star (ψ g) :=
    eq_neg_of_add_eq_zero_left horth
  have hnorm_main : (#A : ℝ) * #B * #C ≤
      M * ∑ ψ ∈ univ.erase (0 : AddChar G ℂ), ‖ψ.charSum A‖ * ‖ψ.charSum B‖ := by
    have h1 : ‖((#A : ℂ) * #B * #C)‖ = (#A : ℝ) * #B * #C := by
      rw [← Nat.cast_mul, ← Nat.cast_mul, Complex.norm_natCast]
      push_cast; rfl
    rw [← h1, hmain_eq, norm_neg]
    calc
      ‖∑ ψ ∈ univ.erase (0 : AddChar G ℂ),
          ψ.charSum A * ψ.charSum B * ψ.charSum C * star (ψ g)‖
        ≤ ∑ ψ ∈ univ.erase (0 : AddChar G ℂ),
            ‖ψ.charSum A * ψ.charSum B * ψ.charSum C * star (ψ g)‖ := norm_sum_le _ _
      _ ≤ ∑ ψ ∈ univ.erase (0 : AddChar G ℂ),
            M * (‖ψ.charSum A‖ * ‖ψ.charSum B‖) := by
          refine sum_le_sum fun ψ hmem ↦ ?_
          rw [norm_mul, norm_mul, norm_mul, norm_star, ψ.norm_apply, mul_one,
            mul_comm _ (‖ψ.charSum C‖)]
          exact mul_le_mul_of_nonneg_right (hψ ψ (mem_erase.mp hmem).1)
            (mul_nonneg (norm_nonneg _) (norm_nonneg _))
      _ = M * ∑ ψ ∈ univ.erase (0 : AddChar G ℂ), ‖ψ.charSum A‖ * ‖ψ.charSum B‖ := by
          rw [mul_sum]
  have hcs : (∑ ψ ∈ univ.erase (0 : AddChar G ℂ), ‖ψ.charSum A‖ * ‖ψ.charSum B‖) ^ 2 ≤
      (Fintype.card G : ℝ) ^ 2 * #A * #B := by
    calc
      (∑ ψ ∈ univ.erase (0 : AddChar G ℂ), ‖ψ.charSum A‖ * ‖ψ.charSum B‖) ^ 2
        ≤ (∑ ψ : AddChar G ℂ, ‖ψ.charSum A‖ * ‖ψ.charSum B‖) ^ 2 := by
          refine sq_le_sq' ?_ (sum_le_univ_sum_of_nonneg fun ψ ↦ by positivity)
          linarith [sum_nonneg fun (ψ : AddChar G ℂ) (_ : ψ ∈ univ.erase 0) ↦
            mul_nonneg (norm_nonneg (ψ.charSum A)) (norm_nonneg (ψ.charSum B)),
            sum_nonneg fun (ψ : AddChar G ℂ) (_ : ψ ∈ univ) ↦
            mul_nonneg (norm_nonneg (ψ.charSum A)) (norm_nonneg (ψ.charSum B))]
      _ ≤ (∑ ψ : AddChar G ℂ, ‖ψ.charSum A‖ ^ 2) * ∑ ψ : AddChar G ℂ, ‖ψ.charSum B‖ ^ 2 :=
          sum_mul_sq_le_sq_mul_sq univ _ _
      _ = (Fintype.card G : ℝ) ^ 2 * #A * #B := by
          rw [sum_norm_charSum_sq, sum_norm_charSum_sq]; ring
  have hsq_main : ((#A : ℝ) * #B * #C) ^ 2 ≤
      M ^ 2 * ((Fintype.card G : ℝ) ^ 2 * #A * #B) := by
    calc
      ((#A : ℝ) * #B * #C) ^ 2
        ≤ (M * ∑ ψ ∈ univ.erase (0 : AddChar G ℂ), ‖ψ.charSum A‖ * ‖ψ.charSum B‖) ^ 2 := by
          refine sq_le_sq' ?_ hnorm_main
          have : 0 ≤ (#A : ℝ) * #B * #C := by positivity
          have : 0 ≤ M * ∑ ψ ∈ univ.erase (0 : AddChar G ℂ),
              ‖ψ.charSum A‖ * ‖ψ.charSum B‖ :=
            mul_nonneg hM0 (sum_nonneg fun _ _ ↦ by positivity)
          linarith
      _ = M ^ 2 * (∑ ψ ∈ univ.erase (0 : AddChar G ℂ), ‖ψ.charSum A‖ * ‖ψ.charSum B‖) ^ 2 := by
          ring
      _ ≤ M ^ 2 * ((Fintype.card G : ℝ) ^ 2 * #A * #B) :=
          mul_le_mul_of_nonneg_left hcs (sq_nonneg M)
  have hABpos : (0 : ℝ) < #A * #B :=
    mul_pos (Nat.cast_pos.mpr hA.card_pos) (Nat.cast_pos.mpr hB.card_pos)
  nlinarith

end ParsevalAndEnergy

/-! ### Quadrant and Grid Pigeonhole Density Bounds for Bohr Sets -/

section BohrPigeonhole

variable {G : Type*} [AddCommGroup G] [Fintype G]

private lemma card_le_card_mul_bohrFinset_of_sig {α : Type*} [Fintype α]
    (Γ : Finset (AddChar G ℂ)) (ρ : ℝ) (f : G → α)
    (hf : ∀ x y : G, f x = f y → ∀ ψ ∈ Γ, ‖ψ (x - y) - 1‖ ≤ ρ) :
    Fintype.card G ≤ Fintype.card α * #(bohrFinset Γ ρ) := by
  classical
  have hpart : Fintype.card G = ∑ a : α, #{x : G | f x = a} := by
    simp [← card_univ, card_eq_sum_card_fiberwise (f := f) (s := univ) (t := univ)]
  rw [hpart]
  calc
    ∑ a : α, #{x : G | f x = a}
      ≤ ∑ _a : α, #(bohrFinset Γ ρ) := by
        refine sum_le_sum fun a _ ↦ ?_
        rcases ({x : G | f x = a} : Finset G).eq_empty_or_nonempty with hemp | ⟨x₀, hx₀⟩
        · simp [hemp]
        · have hx₀' : f x₀ = a := (mem_filter.mp hx₀).2
          refine card_le_card_of_injOn (fun x ↦ x - x₀) (fun x hx ↦ ?_)
            (fun x₁ _ x₂ _ hsub ↦ sub_left_injective hsub)
          simp only [mem_coe, mem_filter, mem_univ, true_and, mem_bohrFinset_iff] at hx ⊢
          exact hf x x₀ (hx.trans hx₀'.symm)
    _ = Fintype.card α * #(bohrFinset Γ ρ) := by simp

/-- **Quadrant pigeonhole bound**: for any finite frequency set `Γ` on a finite abelian group `G`,
`Fintype.card G ≤ 4 ^ #Γ * #(bohrFinset Γ (Real.sqrt 2))`. -/
theorem card_le_four_pow_mul_card_bohrFinset_sqrt_two (Γ : Finset (AddChar G ℂ)) :
    Fintype.card G ≤ 4 ^ #Γ * #(bohrFinset Γ (Real.sqrt 2)) := by
  classical
  let q : ℂ → Bool × Bool := fun z ↦ (decide (0 ≤ z.re), decide (0 ≤ z.im))
  let Q : G → (Γ → Bool × Bool) := fun x ψ ↦ q (ψ.val x)
  have hcard : Fintype.card (Γ → Bool × Bool) = 4 ^ #Γ := by simp
  rw [← hcard]
  refine card_le_card_mul_bohrFinset_of_sig Γ (Real.sqrt 2) Q ?_
  intro x y hxy ψ hψ
  have hq : q (ψ x) = q (ψ y) := congr_fun hxy ⟨ψ, hψ⟩
  have hre : 0 ≤ (ψ x).re ↔ 0 ≤ (ψ y).re := by
    simpa [q, Prod.ext_iff] using (Prod.ext_iff.mp hq).1
  have him : 0 ≤ (ψ x).im ↔ 0 ≤ (ψ y).im := by
    simpa [q, Prod.ext_iff] using (Prod.ext_iff.mp hq).2
  have hre_mul : 0 ≤ (ψ x).re * (ψ y).re := by
    by_cases hx : 0 ≤ (ψ x).re
    · exact mul_nonneg hx (hre.mp hx)
    · exact mul_nonneg_of_nonpos_of_nonpos (le_of_not_ge hx) (le_of_not_ge (hx ∘ hre.mpr))
  have him_mul : 0 ≤ (ψ x).im * (ψ y).im := by
    by_cases hx : 0 ≤ (ψ x).im
    · exact mul_nonneg hx (him.mp hx)
    · exact mul_nonneg_of_nonpos_of_nonpos (le_of_not_ge hx) (le_of_not_ge (hx ∘ him.mpr))
  have hsub_eq : ψ (x - y) = ψ x * (starRingEnd ℂ) (ψ y) := by
    rw [sub_eq_add_neg, ψ.map_add_eq_mul, ψ.map_neg_eq_conj]
  have hre_prod : 0 ≤ (ψ (x - y)).re := by
    rw [hsub_eq, Complex.mul_re, Complex.conj_re, Complex.conj_im]
    linarith
  have hsq : ‖ψ (x - y) - 1‖ ^ 2 ≤ 2 := by
    rw [norm_sub_one_sq_eq_two_sub_two_re (ψ.norm_apply _)]
    linarith
  exact Real.le_sqrt_of_sq_le hsq

private noncomputable def gridBin (K : ℕ) (hK : 0 < K) (t : ℝ) : Fin K :=
  ⟨min (K - 1) ⌊(t + 1) * (K : ℝ) / 2⌋₊,
    Nat.lt_of_le_of_lt (Nat.min_le_left _ _) (Nat.sub_lt hK Nat.zero_lt_one)⟩

private lemma abs_sub_le_of_gridBin_eq {K : ℕ} (hK : 0 < K) {t₁ t₂ : ℝ}
    (ht₁ : t₁ ∈ Set.Icc (-1 : ℝ) 1) (ht₂ : t₂ ∈ Set.Icc (-1 : ℝ) 1)
    (heq : gridBin K hK t₁ = gridBin K hK t₂) :
    |t₁ - t₂| ≤ 2 / (K : ℝ) := by
  have hKpos : (0 : ℝ) < K := Nat.cast_pos.mpr hK
  set i := (gridBin K hK t₁).val
  have hbin : ∀ t ∈ Set.Icc (-1 : ℝ) 1, (gridBin K hK t).val = i →
      (i : ℝ) ≤ (t + 1) * K / 2 ∧ (t + 1) * K / 2 ≤ (i : ℝ) + 1 := by
    intro t ht hti
    have hnn : 0 ≤ (t + 1) * K / 2 := by
      have : 0 ≤ t + 1 := by linarith [ht.1]
      positivity
    have htop : (t + 1) * K / 2 ≤ K := by
      have : t + 1 ≤ 2 := by linarith [ht.2]
      calc
        (t + 1) * K / 2 ≤ 2 * K / 2 := by gcongr
        _ = K := by ring
    dsimp [gridBin] at hti
    set n := ⌊(t + 1) * (K : ℝ) / 2⌋₊
    rcases le_total (K - 1) n with hkn | hnk
    · have hi_eq : K - 1 = i := by simpa [min_eq_left hkn] using hti
      have hcast : ((K - 1 : ℕ) : ℝ) = (K : ℝ) - 1 := by
        rw [Nat.cast_sub hK, Nat.cast_one]
      constructor
      · have hle : ((K - 1 : ℕ) : ℝ) ≤ (t + 1) * K / 2 :=
          (Nat.cast_le.mpr hkn).trans (Nat.floor_le hnn)
        rwa [hi_eq] at hle
      · rw [← hi_eq, hcast]
        linarith
    · have hi_eq : n = i := by simpa [min_eq_right hnk] using hti
      rw [← hi_eq]
      exact ⟨Nat.floor_le hnn, (Nat.lt_floor_add_one _).le⟩
  obtain ⟨hl₁, hu₁⟩ := hbin t₁ ht₁ rfl
  obtain ⟨hl₂, hu₂⟩ := hbin t₂ ht₂ (congr_arg Fin.val heq.symm)
  have hdiff : |(t₁ - t₂) * K| ≤ 2 :=
    abs_le.mpr ⟨by linarith, by linarith⟩
  rw [abs_mul, abs_of_pos hKpos] at hdiff
  rwa [le_div_iff₀ hKpos]

/-- **General `ℓ^∞`-grid pigeonhole bound**: for every `0 < ρ` and finite frequency set `Γ`,
`Fintype.card G ≤ (max 1 ⌈2 * Real.sqrt 2 / ρ⌉₊) ^ (2 * #Γ) * #(bohrFinset Γ ρ)`. -/
theorem card_le_grid_pow_mul_card_bohrFinset {Γ : Finset (AddChar G ℂ)} {ρ : ℝ} (hρ : 0 < ρ) :
    Fintype.card G ≤ (max 1 ⌈2 * Real.sqrt 2 / ρ⌉₊) ^ (2 * #Γ) * #(bohrFinset Γ ρ) := by
  classical
  set K : ℕ := max 1 ⌈2 * Real.sqrt 2 / ρ⌉₊
  have hK : 0 < K := Nat.lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)
  have hK_ge : 2 * Real.sqrt 2 / ρ ≤ K :=
    (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right 1 _))
  have hKpos : (0 : ℝ) < K := Nat.cast_pos.mpr hK
  have hrad : 2 * Real.sqrt 2 / K ≤ ρ := by
    rw [div_le_iff₀ hKpos]
    have := (div_le_iff₀ hρ).mp hK_ge
    linarith
  let c : ℂ → Fin K × Fin K := fun z ↦ (gridBin K hK z.re, gridBin K hK z.im)
  let C : G → (Γ → Fin K × Fin K) := fun x ψ ↦ c (ψ.val x)
  have hcard : Fintype.card (Γ → Fin K × Fin K) = K ^ (2 * #Γ) := by
    simp [pow_mul, sq]
  rw [← hcard]
  refine card_le_card_mul_bohrFinset_of_sig Γ ρ C ?_
  intro x y hxy ψ hψ
  have hc : c (ψ x) = c (ψ y) := congr_fun hxy ⟨ψ, hψ⟩
  have hre_mem : ∀ g : G, (ψ g).re ∈ Set.Icc (-1 : ℝ) 1 := fun g ↦ by
    have := Complex.abs_re_le_norm (ψ g)
    rw [ψ.norm_apply] at this
    exact abs_le.mp this
  have him_mem : ∀ g : G, (ψ g).im ∈ Set.Icc (-1 : ℝ) 1 := fun g ↦ by
    have := Complex.abs_im_le_norm (ψ g)
    rw [ψ.norm_apply] at this
    exact abs_le.mp this
  have hre_diff : |(ψ x).re - (ψ y).re| ≤ 2 / K :=
    abs_sub_le_of_gridBin_eq hK (hre_mem x) (hre_mem y) (Prod.ext_iff.mp hc).1
  have him_diff : |(ψ x).im - (ψ y).im| ≤ 2 / K :=
    abs_sub_le_of_gridBin_eq hK (him_mem x) (him_mem y) (Prod.ext_iff.mp hc).2
  have hnorm_eq : ‖ψ (x - y) - 1‖ = ‖ψ x - ψ y‖ := by
    calc
      ‖ψ (x - y) - 1‖ = ‖ψ y‖ * ‖ψ (x - y) - 1‖ := by rw [ψ.norm_apply, one_mul]
      _ = ‖ψ y * (ψ (x - y) - 1)‖ := (norm_mul _ _).symm
      _ = ‖ψ x - ψ y‖ := by
          congr 1
          rw [mul_sub, mul_one, ← ψ.map_add_eq_mul, add_sub_cancel]
  rw [hnorm_eq]
  have hsq : ‖ψ x - ψ y‖ ^ 2 ≤ (2 * Real.sqrt 2 / K) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    have hre_sq : ((ψ x - ψ y).re) ^ 2 ≤ (2 / (K : ℝ)) ^ 2 := by
      rw [Complex.sub_re, ← sq_abs]
      exact sq_le_sq' (by linarith [abs_nonneg ((ψ x).re - (ψ y).re)]) hre_diff
    have him_sq : ((ψ x - ψ y).im) ^ 2 ≤ (2 / (K : ℝ)) ^ 2 := by
      rw [Complex.sub_im, ← sq_abs]
      exact sq_le_sq' (by linarith [abs_nonneg ((ψ x).im - (ψ y).im)]) him_diff
    have hrhs : (2 * Real.sqrt 2 / (K : ℝ)) ^ 2 = (2 / (K : ℝ)) ^ 2 + (2 / (K : ℝ)) ^ 2 := by
      rw [div_pow, mul_pow, Real.sq_sqrt (by norm_num)]
      ring
    rw [hrhs, ← sq ((ψ x - ψ y).re), ← sq ((ψ x - ψ y).im)]
    linarith
  have hle_grid : ‖ψ x - ψ y‖ ≤ 2 * Real.sqrt 2 / K := by
    have hpos_rhs : 0 ≤ 2 * Real.sqrt 2 / (K : ℝ) := by positivity
    nlinarith [norm_nonneg (ψ x - ψ y)]
  exact hle_grid.trans hrad

end BohrPigeonhole

/-! ### Bogolyubov's Lemma -/

section BogolyubovDefs

variable {G : Type*} [AddCommGroup G] [Fintype G]

/-- The nontrivial Bogolyubov large spectrum
`(largeSpectrum A (Real.sqrt (((#A : ℝ) / Fintype.card G) / 2))).erase 0` of a subset `A ⊆ G`. -/
noncomputable def bogolyubovSpectrum (A : Finset G) : Finset (AddChar G ℂ) :=
  (largeSpectrum A (Real.sqrt (((#A : ℝ) / Fintype.card G) / 2))).erase 0

/-- Definitional unfolding of `AddChar.bogolyubovSpectrum`. -/
theorem bogolyubovSpectrum_def (A : Finset G) :
    bogolyubovSpectrum A =
      (largeSpectrum A (Real.sqrt (((#A : ℝ) / Fintype.card G) / 2))).erase 0 := rfl

/-- Membership characterization of `AddChar.bogolyubovSpectrum`. -/
@[simp, grind =]
theorem mem_bogolyubovSpectrum_iff {A : Finset G} {ψ : AddChar G ℂ} :
    ψ ∈ bogolyubovSpectrum A ↔
      ψ ≠ 0 ∧ Real.sqrt (((#A : ℝ) / Fintype.card G) / 2) * #A ≤ ‖ψ.charSum A‖ := by
  simp [bogolyubovSpectrum]

end BogolyubovDefs

section BogolyubovCard

variable {G : Type*} [AddCommGroup G] [Fintype G]

/-- Upper bound `#(bogolyubovSpectrum A) + 1 ≤ 2 / α ^ 2` on the Bogolyubov frequency set of a
nonempty subset `A ⊆ G` of density `α = #A / Fintype.card G`. -/
theorem bogolyubov_card_add_one_le {A : Finset G} (hA : A.Nonempty) :
    (#(bogolyubovSpectrum A) : ℝ) + 1 ≤ 2 / ((#A : ℝ) / Fintype.card G) ^ 2 := by
  set α : ℝ := (#A : ℝ) / Fintype.card G
  set η : ℝ := Real.sqrt (α / 2)
  have hGpos : (0 : ℝ) < Fintype.card G := by
    have : Nonempty G := ⟨hA.choose⟩
    exact Nat.cast_pos.mpr Fintype.card_pos
  have hApos : (0 : ℝ) < #A := Nat.cast_pos.mpr hA.card_pos
  have hαpos : 0 < α := div_pos hApos hGpos
  have hαle : α ≤ 1 := (div_le_one hGpos).mpr (Nat.cast_le.mpr (card_le_univ A))
  have hηle : η ≤ 1 := by
    rw [Real.sqrt_le_one]
    linarith
  have h0mem : (0 : AddChar G ℂ) ∈ largeSpectrum A η := zero_mem_largeSpectrum hηle
  have hcard : ((#(largeSpectrum A η) : ℕ) : ℝ) = (#(bogolyubovSpectrum A) : ℝ) + 1 := by
    have := card_erase_add_one h0mem
    exact_mod_cast this.symm
  have hspec := mul_card_largeSpectrum_le (A := A) (Real.sqrt_nonneg (α / 2))
  rw [Real.sq_sqrt (by positivity), hcard] at hspec
  rw [le_div_iff₀ (sq_pos_of_pos hαpos)]
  have hαG : α * Fintype.card G = #A := div_mul_cancel₀ _ hGpos.ne'
  nlinarith

/-- Strict dimension bound `#(bogolyubovSpectrum A) < 2 / α ^ 2` for a nonempty subset `A ⊆ G` of
density `α = #A / Fintype.card G`. -/
theorem bogolyubov_card_lt {A : Finset G} (hA : A.Nonempty) :
    (#(bogolyubovSpectrum A) : ℝ) < 2 / ((#A : ℝ) / Fintype.card G) ^ 2 := by
  linarith [bogolyubov_card_add_one_le hA]

end BogolyubovCard

section Bogolyubov

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

/-- Inclusion `bohrFinset (bogolyubovSpectrum A) (Real.sqrt 2) ⊆ (A + A) - (A + A)` in Bogolyubov's
lemma for a nonempty subset `A ⊆ G`. -/
theorem bogolyubov_bohrFinset_subset_add_sub_add {A : Finset G} (hA : A.Nonempty) :
    bohrFinset (bogolyubovSpectrum A) (Real.sqrt 2) ⊆ (A + A) - (A + A) := by
  classical
  set α : ℝ := (#A : ℝ) / Fintype.card G
  set η : ℝ := Real.sqrt (α / 2)
  set Γ := bogolyubovSpectrum A
  have hGpos : (0 : ℝ) < Fintype.card G := by
    have : Nonempty G := ⟨hA.choose⟩
    exact Nat.cast_pos.mpr Fintype.card_pos
  have hApos : (0 : ℝ) < #A := Nat.cast_pos.mpr hA.card_pos
  have hαpos : 0 < α := div_pos hApos hGpos
  intro x hx
  by_contra hx_not
  have hrep : ∀ a₁ ∈ A, ∀ a₂ ∈ A, ∀ a₃ ∈ A, ∀ a₄ ∈ A, (a₁ + a₂) - (a₃ + a₄) ≠ x := by
    intro a₁ ha₁ a₂ ha₂ a₃ ha₃ a₄ ha₄ heq
    exact hx_not (heq ▸ sub_mem_sub (add_mem_add ha₁ ha₂) (add_mem_add ha₃ ha₄))
  have horth : ∑ ψ : AddChar G ℂ, (‖ψ.charSum A‖ ^ 4 : ℂ) * star (ψ x) = 0 := by
    calc
      ∑ ψ : AddChar G ℂ, (‖ψ.charSum A‖ ^ 4 : ℂ) * star (ψ x)
        = ∑ ψ : AddChar G ℂ, ∑ y ∈ (A ×ˢ A) ×ˢ (A ×ˢ A),
            ψ ((y.1.1 + y.2.1) - (y.1.2 + y.2.2) - x) := by
          refine sum_congr rfl fun ψ _ ↦ ?_
          have h4 : (‖ψ.charSum A‖ ^ 4 : ℂ) =
              (‖ψ.charSum A‖ ^ 2 : ℂ) * (‖ψ.charSum A‖ ^ 2 : ℂ) := by ring
          rw [h4, norm_charSum_sq_eq, sum_mul]
          simp_rw [mul_sum]
          rw [← sum_product', sum_mul]
          refine sum_congr rfl fun y _ ↦ ?_
          change ψ (y.1.1 - y.1.2) * ψ (y.2.1 - y.2.2) * (starRingEnd ℂ) (ψ x) =
            ψ ((y.1.1 + y.2.1) - (y.1.2 + y.2.2) - x)
          rw [← ψ.map_neg_eq_conj, ← ψ.map_add_eq_mul, ← ψ.map_add_eq_mul]
          congr 1
          abel
      _ = ∑ y ∈ (A ×ˢ A) ×ˢ (A ×ˢ A), ∑ ψ : AddChar G ℂ,
            ψ ((y.1.1 + y.2.1) - (y.1.2 + y.2.2) - x) := sum_comm
      _ = 0 := by
          refine sum_eq_zero fun y hy ↦ ?_
          simp only [mem_product] at hy
          rw [sum_apply_eq_ite, ite_eq_right_iff.mpr fun h0 ↦
            False.elim (hrep y.1.1 hy.1.1 y.2.1 hy.2.1 y.1.2 hy.1.2 y.2.2 hy.2.2
              (sub_eq_zero.mp h0))]
  have hre_zero : ∑ ψ : AddChar G ℂ, ‖ψ.charSum A‖ ^ 4 * (ψ x).re = 0 := by
    have h0 := congr_arg Complex.re horth
    rw [Complex.zero_re, Complex.re_sum] at h0
    refine (sum_congr rfl fun ψ _ ↦ ?_).trans h0
    have hre : (((‖ψ.charSum A‖ ^ 4 : ℝ) : ℂ) * (starRingEnd ℂ) (ψ x)).re =
        ‖ψ.charSum A‖ ^ 4 * (ψ x).re := by
      rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.conj_re, zero_mul, sub_zero]
    exact hre.symm.trans (by push_cast; rfl)
  set Δ : Finset (AddChar G ℂ) := (univ.erase 0) \ Γ
  have hsplit : ∑ ψ : AddChar G ℂ, ‖ψ.charSum A‖ ^ 4 * (ψ x).re =
      (#A : ℝ) ^ 4 + ∑ ψ ∈ Γ, ‖ψ.charSum A‖ ^ 4 * (ψ x).re +
        ∑ ψ ∈ Δ, ‖ψ.charSum A‖ ^ 4 * (ψ x).re := by
    have hΓsub : Γ ⊆ univ.erase 0 := by
      intro ψ hψ
      exact mem_erase.mpr ⟨(mem_bogolyubovSpectrum_iff.mp hψ).1, mem_univ _⟩
    rw [← add_sum_erase _ _ (mem_univ (0 : AddChar G ℂ)), zero_charSum, Complex.norm_natCast,
      AddChar.zero_apply, Complex.one_re, mul_one, ← sum_sdiff hΓsub, add_comm (∑ ψ ∈ Δ, _),
      add_assoc]
  have hΓ_nn : 0 ≤ ∑ ψ ∈ Γ, ‖ψ.charSum A‖ ^ 4 * (ψ x).re := by
    refine sum_nonneg fun ψ hψ ↦ mul_nonneg (by positivity) ?_
    have hbohr := (mem_bohrFinset_iff.mp hx) ψ hψ
    have hsq : ‖ψ x - 1‖ ^ 2 ≤ 2 := by
      have := sq_le_sq' (by linarith [norm_nonneg (ψ x - 1), Real.sqrt_nonneg 2]) hbohr
      rwa [Real.sq_sqrt (by norm_num)] at this
    rw [norm_sub_one_sq_eq_two_sub_two_re (ψ.norm_apply x)] at hsq
    linarith
  have hΔ_lb : -(α / 2 * (#A : ℝ) ^ 2 * ∑ ψ ∈ Δ, ‖ψ.charSum A‖ ^ 2) ≤
      ∑ ψ ∈ Δ, ‖ψ.charSum A‖ ^ 4 * (ψ x).re := by
    rw [mul_sum, ← sum_neg_distrib]
    refine sum_le_sum fun ψ hψ ↦ ?_
    have hψ_ne : ψ ≠ 0 := (mem_erase.mp (sdiff_subset hψ)).1
    have hψ_not : ψ ∉ Γ := (mem_sdiff.mp hψ).2
    have hlt : ‖ψ.charSum A‖ < η * #A := by
      by_contra hge
      exact hψ_not (mem_bogolyubovSpectrum_iff.mpr ⟨hψ_ne, le_of_not_gt hge⟩)
    have hsq_le : ‖ψ.charSum A‖ ^ 2 ≤ α / 2 * (#A : ℝ) ^ 2 := by
      have h1 : ‖ψ.charSum A‖ ^ 2 ≤ (η * #A) ^ 2 :=
        sq_le_sq' (by linarith [norm_nonneg (ψ.charSum A), Real.sqrt_nonneg (α / 2)]) hlt.le
      rwa [mul_pow, Real.sq_sqrt (by positivity)] at h1
    have hre_ge : -1 ≤ (ψ x).re := by
      have := Complex.abs_re_le_norm (ψ x)
      rw [ψ.norm_apply] at this
      exact (abs_le.mp this).1
    have hpow4 : ‖ψ.charSum A‖ ^ 4 ≤ α / 2 * (#A : ℝ) ^ 2 * ‖ψ.charSum A‖ ^ 2 := by
      calc
        ‖ψ.charSum A‖ ^ 4 = ‖ψ.charSum A‖ ^ 2 * ‖ψ.charSum A‖ ^ 2 := by ring
        _ ≤ (α / 2 * (#A : ℝ) ^ 2) * ‖ψ.charSum A‖ ^ 2 :=
          mul_le_mul_of_nonneg_right hsq_le (sq_nonneg _)
    nlinarith [pow_nonneg (norm_nonneg (ψ.charSum A)) 4]
  have hΔ_parseval : ∑ ψ ∈ Δ, ‖ψ.charSum A‖ ^ 2 ≤ (Fintype.card G : ℝ) * #A - (#A : ℝ) ^ 2 := by
    have h0_not : (0 : AddChar G ℂ) ∉ Δ := fun h0 ↦ (mem_erase.mp (sdiff_subset h0)).1 rfl
    have hsub : insert (0 : AddChar G ℂ) Δ ⊆ univ := subset_univ _
    have hle := sum_le_sum_of_subset_of_nonneg hsub fun ψ _ _ ↦ sq_nonneg (‖ψ.charSum A‖)
    rw [sum_insert h0_not, zero_charSum, Complex.norm_natCast, sum_norm_charSum_sq] at hle
    linarith
  have hαG : α * Fintype.card G = #A := div_mul_cancel₀ _ hGpos.ne'
  have hA4_pos : 0 < (#A : ℝ) ^ 4 := by positivity
  have hA2_pos : 0 < (#A : ℝ) ^ 2 := by positivity
  have hub : α / 2 * (#A : ℝ) ^ 2 * ∑ ψ ∈ Δ, ‖ψ.charSum A‖ ^ 2 < (#A : ℝ) ^ 4 := by
    calc
      α / 2 * (#A : ℝ) ^ 2 * ∑ ψ ∈ Δ, ‖ψ.charSum A‖ ^ 2
        ≤ α / 2 * (#A : ℝ) ^ 2 * ((Fintype.card G : ℝ) * #A - (#A : ℝ) ^ 2) :=
          mul_le_mul_of_nonneg_left hΔ_parseval (by positivity)
      _ = (#A : ℝ) ^ 4 / 2 - α / 2 * (#A : ℝ) ^ 4 := by
          have : α * (Fintype.card G : ℝ) * #A = (#A : ℝ) ^ 2 := by
            rw [hαG]; ring
          nlinarith
      _ < (#A : ℝ) ^ 4 := by nlinarith
  linarith

/-- **Bogolyubov's lemma**: for any nonempty subset `A` of a finite abelian group `G` of density
`α = #A / Fintype.card G`, the nontrivial `√(α / 2)`-large spectrum `Γ = bogolyubovSpectrum A`
satisfies `#Γ + 1 ≤ 2 / α ^ 2`, `Fintype.card G ≤ 4 ^ #Γ * #(bohrFinset Γ (Real.sqrt 2))`, and
`bohrFinset Γ (Real.sqrt 2) ⊆ (A + A) - (A + A)`. -/
theorem bogolyubov {A : Finset G} (hA : A.Nonempty) :
    (#(bogolyubovSpectrum A) : ℝ) + 1 ≤ 2 / ((#A : ℝ) / Fintype.card G) ^ 2 ∧
      Fintype.card G ≤ 4 ^ #(bogolyubovSpectrum A) *
        #(bohrFinset (bogolyubovSpectrum A) (Real.sqrt 2)) ∧
      bohrFinset (bogolyubovSpectrum A) (Real.sqrt 2) ⊆ (A + A) - (A + A) :=
  ⟨bogolyubov_card_add_one_le hA,
    card_le_four_pow_mul_card_bohrFinset_sqrt_two (bogolyubovSpectrum A),
    bogolyubov_bohrFinset_subset_add_sub_add hA⟩

end Bogolyubov

end AddChar
