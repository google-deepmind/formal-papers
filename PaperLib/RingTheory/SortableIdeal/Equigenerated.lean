module

public import PaperLib.RingTheory.MvPolynomial.MonomialIdeal

/-!
# Equigenerated Monomial Ideals and Minimal Generator Counts

Defines the minimal monomial generator count `MvPolynomial.monomialGenCount`, equigenerated monomial
ideals of fixed degree (`MvPolynomial.IsEquigeneratedOfDeg`), and equigenerated monomial ideals
(`MvPolynomial.IsEquigenerated`). Establishes explicit formulas for `⊥` and `⊤`, minimal bases
and generator counts of ideals spanned by uniform-degree exponents and their squares, preservation
of equigeneration under ideal powers `I ^ k`, and the degree lower bound on exponents in `I ^ k`.

## Main declarations

- `MvPolynomial.monomialGenCount`, `MvPolynomial.minimalMonomialExponents_bot`,
  `MvPolynomial.minimalMonomialFinset_bot`, `MvPolynomial.monomialGenCount_bot`,
  `MvPolynomial.minimalMonomialExponents_top`, `MvPolynomial.minimalMonomialFinset_top`,
  `MvPolynomial.monomialGenCount_top`: minimal generator counts and extreme-ideal evaluations.
- `MvPolynomial.IsEquigeneratedOfDeg`, `MvPolynomial.IsEquigenerated`,
  `MvPolynomial.IsEquigeneratedOfDeg.isEquigenerated`: equigenerated monomial ideal predicates.
- `MvPolynomial.minimalMonomialFinset_span_eq_of_degree_eq`,
  `MvPolynomial.monomialGenCount_span_eq_of_degree_eq`,
  `MvPolynomial.isEquigeneratedOfDeg_span_of_degree_eq`,
  `MvPolynomial.minimalMonomialFinset_span_sq_of_degree_eq`,
  `MvPolynomial.monomialGenCount_span_sq_of_degree_eq`: uniform-degree span formulas.
- `MvPolynomial.IsEquigeneratedOfDeg.pow`, `MvPolynomial.IsEquigeneratedOfDeg.sq`,
  `MvPolynomial.IsEquigeneratedOfDeg.monomialGenCount_sq`,
  `MvPolynomial.IsEquigeneratedOfDeg.mul_le_degree_of_mem`: powers and square generator count.

## References

* Guangjun Zhu, Yakun Zhao, Yijun Cui, *Freiman $t$-spread principal Borel ideals*,
  arXiv:2107.05435 (2021) (source licensed under CC BY 4.0).
-/

public section

namespace MvPolynomial
open Finsupp

/-! ### 1. Minimal generator count and equigenerated monomial ideals -/

section Equigenerated
section Semiring
variable {σ R : Type*} [CommSemiring R]

/-- Minimal monomial generator count `μ(I) = (minimalMonomialFinset I).card` of an ideal `I` in
`MvPolynomial σ R` (requiring `[Finite σ]` for `minimalMonomialFinset`). -/
@[expose]
noncomputable def monomialGenCount [Finite σ] (I : Ideal (MvPolynomial σ R)) : ℕ :=
  (minimalMonomialFinset I).card

lemma monomialGenCount_def [Finite σ] (I : Ideal (MvPolynomial σ R)) :
    monomialGenCount I = (minimalMonomialFinset I).card := rfl

/-- Over `[Nontrivial R]`, the zero ideal has no minimal monomial exponents. -/
theorem minimalMonomialExponents_bot [Nontrivial R] :
    minimalMonomialExponents (⊥ : Ideal (MvPolynomial σ R)) = ∅ := by
  ext α; simp [minimalMonomialExponents_def]

/-- Over `[Finite σ]` and `[Nontrivial R]`, the zero ideal has empty `minimalMonomialFinset`. -/
theorem minimalMonomialFinset_bot [Finite σ] [Nontrivial R] :
    minimalMonomialFinset (⊥ : Ideal (MvPolynomial σ R)) = ∅ := by
  rw [← Finset.coe_inj, coe_minimalMonomialFinset, Finset.coe_empty, minimalMonomialExponents_bot]

@[simp, grind =] theorem monomialGenCount_bot [Finite σ] [Nontrivial R] :
    monomialGenCount (⊥ : Ideal (MvPolynomial σ R)) = 0 := by
  rw [monomialGenCount_def, minimalMonomialFinset_bot, Finset.card_empty]

/-- The unit ideal `⊤` has `{0}` as its minimal monomial exponents. -/
theorem minimalMonomialExponents_top :
    minimalMonomialExponents (⊤ : Ideal (MvPolynomial σ R)) = {0} := by
  ext α; rw [mem_minimalMonomialExponents_iff, minimal_iff, monomialUpperSet_top]
  simp only [UpperSet.mem_bot, true_and, Set.mem_singleton_iff]; exact ⟨fun h ↦
    bot_unique (le_of_eq (h trivial bot_le)), fun h β _ hβα ↦ by subst h; exact (le_bot_iff.mp
      hβα).symm⟩

/-- Over `[Finite σ]`, `minimalMonomialFinset ⊤ = {0}`. -/
theorem minimalMonomialFinset_top [Finite σ] :
    minimalMonomialFinset (⊤ : Ideal (MvPolynomial σ R)) = {0} := by
  rw [← Finset.coe_inj, coe_minimalMonomialFinset, Finset.coe_singleton,
    minimalMonomialExponents_top]

@[simp, grind =] theorem monomialGenCount_top [Finite σ] :
    monomialGenCount (⊤ : Ideal (MvPolynomial σ R)) = 1 := by
  rw [monomialGenCount_def, minimalMonomialFinset_top, Finset.card_singleton]

/-- A monomial ideal `I` of `MvPolynomial σ R` is equigenerated of degree `d` when `I` is a
monomial ideal and every minimal monomial exponent in `minimalMonomialExponents I` has total
degree `d`. -/
@[expose]
def IsEquigeneratedOfDeg (d : ℕ) (I : Ideal (MvPolynomial σ R)) : Prop :=
  IsMonomialIdeal I ∧ ∀ α ∈ minimalMonomialExponents I, α.degree = d

lemma isEquigeneratedOfDeg_def (d : ℕ) (I : Ideal (MvPolynomial σ R)) : IsEquigeneratedOfDeg d I =
    (IsMonomialIdeal I ∧ ∀ α ∈ minimalMonomialExponents I, α.degree = d) := rfl

lemma isEquigeneratedOfDeg_iff {d : ℕ} {I : Ideal (MvPolynomial σ R)} :
    IsEquigeneratedOfDeg d I ↔ IsMonomialIdeal I ∧
      ∀ α ∈ minimalMonomialExponents I, α.degree = d := Iff.rfl

/-- A monomial ideal `I` of `MvPolynomial σ R` is equigenerated if it is equigenerated of some
total degree `d : ℕ`. -/
@[expose]
def IsEquigenerated (I : Ideal (MvPolynomial σ R)) : Prop :=
  IsMonomialIdeal I ∧ ∃ d : ℕ, ∀ α ∈ minimalMonomialExponents I, α.degree = d

lemma isEquigenerated_def (I : Ideal (MvPolynomial σ R)) : IsEquigenerated I =
    (IsMonomialIdeal I ∧ ∃ d : ℕ, ∀ α ∈ minimalMonomialExponents I, α.degree = d) := rfl

lemma isEquigenerated_iff {I : Ideal (MvPolynomial σ R)} : IsEquigenerated I ↔
    IsMonomialIdeal I ∧ ∃ d : ℕ, ∀ α ∈ minimalMonomialExponents I, α.degree = d := Iff.rfl

lemma IsEquigeneratedOfDeg.isEquigenerated {d : ℕ} {I : Ideal (MvPolynomial σ R)}
    (hI : IsEquigeneratedOfDeg d I) : IsEquigenerated I := ⟨hI.1, d, hI.2⟩

/-- Coordinatewise domination `α ≤ β` together with equal total degree forces `α = β`. -/
lemma eq_of_le_of_degree_eq {α β : σ →₀ ℕ} (hle : α ≤ β) (hdeg : α.degree = β.degree) :
    α = β := by
  classical
  obtain ⟨δ, rfl⟩ := exists_add_of_le hle
  rw [map_add, Nat.left_eq_add, Finsupp.degree_eq_zero_iff] at hdeg; rw [hdeg, add_zero]

lemma isAntichain_of_degree_eq {B : Set (σ →₀ ℕ)} {d : ℕ} (hB : ∀ α ∈ B, α.degree = d) :
    IsAntichain (· ≤ ·) B :=
  fun _ hα _ hβ hne hle ↦ hne (eq_of_le_of_degree_eq hle ((hB _ hα).trans (hB _ hβ).symm))

end Semiring

section Nontrivial
variable {σ R : Type*} [CommSemiring R] [Nontrivial R]

lemma minimalMonomialExponents_span_eq_of_degree_eq {B : Set (σ →₀ ℕ)} {d : ℕ}
    (hB : ∀ α ∈ B, α.degree = d) : minimalMonomialExponents
      (Ideal.span ((fun α : σ →₀ ℕ ↦ monomial α (1 : R)) '' B)) = B :=
  ((isMonomialIdeal_span_monomial_image B).eq_minimalMonomialExponents_iff.mpr
    ⟨isAntichain_of_degree_eq hB, rfl⟩).symm

/-- If `B : Finset (σ →₀ ℕ)` consists of exponents of uniform total degree `d`, then the ideal
`I` spanned by `{monomial α 1 | α ∈ B}` has `minimalMonomialFinset I = B`. -/
theorem minimalMonomialFinset_span_eq_of_degree_eq [Finite σ] {B : Finset (σ →₀ ℕ)} {d : ℕ}
    (hB : ∀ α ∈ B, α.degree = d) : minimalMonomialFinset
      (Ideal.span ((fun α : σ →₀ ℕ ↦ monomial α (1 : R)) '' (B : Set (σ →₀ ℕ)))) = B := by
  rw [← Finset.coe_inj, coe_minimalMonomialFinset]; exact
    minimalMonomialExponents_span_eq_of_degree_eq hB

/-- If `B : Finset (σ →₀ ℕ)` consists of exponents of uniform total degree `d`, then the ideal `I`
spanned by `{monomial α 1 | α ∈ B}` satisfies `monomialGenCount I = B.card`. -/
theorem monomialGenCount_span_eq_of_degree_eq [Finite σ] {B : Finset (σ →₀ ℕ)} {d : ℕ}
    (hB : ∀ α ∈ B, α.degree = d) : monomialGenCount
      (Ideal.span ((fun α : σ →₀ ℕ ↦ monomial α (1 : R)) '' (B : Set (σ →₀ ℕ)))) = B.card := by
  rw [monomialGenCount_def, minimalMonomialFinset_span_eq_of_degree_eq hB]

/-- If `B : Set (σ →₀ ℕ)` consists of exponents of uniform total degree `d`, then the ideal
spanned by `{monomial α 1 | α ∈ B}` is equigenerated of degree `d`. -/
theorem isEquigeneratedOfDeg_span_of_degree_eq {B : Set (σ →₀ ℕ)} {d : ℕ}
    (hB : ∀ α ∈ B, α.degree = d) :
    IsEquigeneratedOfDeg d (Ideal.span ((fun α : σ →₀ ℕ ↦ monomial α (1 : R)) '' B)) :=
  ⟨isMonomialIdeal_span_monomial_image B, fun α hα ↦
    hB α ((minimalMonomialExponents_span_eq_of_degree_eq (R := R) hB) ▸ hα)⟩

/-- If `B : Finset (σ →₀ ℕ)` consists of exponents of uniform total degree `d`, then the square of
`I = Ideal.span ((fun α ↦ monomial α 1) '' B)` has minimal exponent finset `B.image₂ (· + ·) B`. -/
theorem minimalMonomialFinset_span_sq_of_degree_eq [Finite σ] {B : Finset (σ →₀ ℕ)} {d : ℕ}
    (hB : ∀ α ∈ B, α.degree = d) : minimalMonomialFinset
      ((Ideal.span ((fun α : σ →₀ ℕ ↦ monomial α (1 : R)) '' (B : Set (σ →₀ ℕ)))) ^ 2) =
      by classical exact Finset.image₂ (· + ·) B B := by
  classical
  rw [sq, span_monomial_image_mul_span_monomial_image, ← Finset.coe_image₂]
  refine minimalMonomialFinset_span_eq_of_degree_eq (d := 2 * d) fun γ hγ ↦ ?_
  obtain ⟨α, hα, β, hβ, rfl⟩ := Finset.mem_image₂.mp hγ; rw [map_add, hB α hα, hB β hβ, two_mul]

/-- If `B : Finset (σ →₀ ℕ)` consists of exponents of uniform total degree `d`, then the square of
`I = Ideal.span ((fun α ↦ monomial α 1) '' B)` has minimal generator count
`(Finset.image₂ (· + ·) B B).card`. -/
theorem monomialGenCount_span_sq_of_degree_eq [Finite σ] {B : Finset (σ →₀ ℕ)} {d : ℕ}
    (hB : ∀ α ∈ B, α.degree = d) : monomialGenCount
      ((Ideal.span ((fun α : σ →₀ ℕ ↦ monomial α (1 : R)) '' (B : Set (σ →₀ ℕ)))) ^ 2) =
      by classical exact (Finset.image₂ (· + ·) B B).card := by
  classical
  rw [monomialGenCount_def, minimalMonomialFinset_span_sq_of_degree_eq hB]

/-- Every power `I ^ k` (`k ≥ 1`) of a monomial ideal equigenerated of degree `d` is equigenerated
of degree `k * d`. -/
theorem IsEquigeneratedOfDeg.pow {d : ℕ} {I : Ideal (MvPolynomial σ R)}
    (hI : IsEquigeneratedOfDeg d I) {k : ℕ} (hk : 1 ≤ k) :
    IsEquigeneratedOfDeg (k * d) (I ^ k) := by
  induction k with
  | zero => omega
  | succ m ih =>
    rcases m with _ | m; · simpa only [zero_add, pow_one, one_mul] using hI
    · have ihm := ih (by omega); rw [show I ^ (m + 2) = Ideal.span ((fun γ : σ →₀ ℕ ↦
          monomial γ (1 : R)) '' Set.image2 (· + ·) (minimalMonomialExponents (I ^ (m + 1)))
            (minimalMonomialExponents I)) by
        rw [pow_succ, ← span_monomial_image_mul_span_monomial_image,
          ← ihm.1.eq_span_minimalMonomialExponents, ← hI.1.eq_span_minimalMonomialExponents]]
      refine isEquigeneratedOfDeg_span_of_degree_eq (d := (m + 2) * d) ?_
      rintro _ ⟨α, hα, β, hβ, rfl⟩; rw [map_add, ihm.2 α hα, hI.2 β hβ]; ring

/-- The square `I ^ 2` of an equigenerated monomial ideal of degree `d` is equigenerated of
degree `2 * d`. -/
theorem IsEquigeneratedOfDeg.sq {d : ℕ} {I : Ideal (MvPolynomial σ R)}
    (hI : IsEquigeneratedOfDeg d I) : IsEquigeneratedOfDeg (2 * d) (I ^ 2) := hI.pow (by omega)

/-- For any equigenerated monomial ideal `I` of degree `d`, the minimal monomial generator count of
`I ^ 2` equals the cardinality of the sumset `B + B` of `B = minimalMonomialFinset I`. -/
theorem IsEquigeneratedOfDeg.monomialGenCount_sq [Finite σ] {d : ℕ}
    {I : Ideal (MvPolynomial σ R)} (hI : IsEquigeneratedOfDeg d I) :
    monomialGenCount (I ^ 2) = by
      classical
      exact (Finset.image₂ (· + ·) (minimalMonomialFinset I) (minimalMonomialFinset I)).card := by
  classical
  conv_lhs => rw [hI.1.eq_span_minimalMonomialFinset]
  exact monomialGenCount_span_sq_of_degree_eq fun α hα ↦
    hI.2 α (mem_minimalMonomialFinset_iff.mp hα)

/-- If `I` is a monomial ideal equigenerated of degree `d`, then every exponent
`β ∈ monomialUpperSet (I ^ k)` has total degree at least `k * d`. -/
theorem IsEquigeneratedOfDeg.mul_le_degree_of_mem {d : ℕ} {I : Ideal (MvPolynomial σ R)}
    (hI : IsEquigeneratedOfDeg d I) {k : ℕ} {β : σ →₀ ℕ}
    (hβ : β ∈ monomialUpperSet (I ^ k)) : k * d ≤ β.degree := by
  rcases k with _ | k
  · simp
  · obtain ⟨α, hα, hαβ⟩ := exists_minimalMonomialExponents_le hβ
    rw [← (hI.pow (Nat.succ_pos k)).2 α hα]; exact le_trans (Finset.sum_le_sum fun i _ ↦ hαβ i)
      (Finset.sum_le_sum_of_subset (Finsupp.support_mono hαβ))

end Nontrivial
end Equigenerated

end MvPolynomial
