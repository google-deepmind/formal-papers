module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Matrix.Basic
public import Mathlib.NumberTheory.GaussSum
public import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic

import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality
import TauCeti.InformationTheory.Coding.CharacterSum
import TauCeti.NumberTheory.GaussSum.Basic

/-!
# Finite-Field Quadratic Gauss Sums, Dot-Product Incidence, and Orthogonal Quadruples

This module develops three reusable additive-combinatorial and finite-field Fourier tools:

1. **Finite-field quadratic Gauss sums**: defines `AddChar.quadGaussSum ψ α = ∑ z, ψ (α * z ^ 2)`
   for an additive character `ψ : AddChar R ℂ` on a finite commutative ring `R`, establishes the
   link-by-link reduction over a finite field of odd characteristic to the multiplicative Gauss sum
   `gaussSum ((quadraticChar F).ringHomComp (Int.castRingHom ℂ)) ψ`, deduces the exact modulus
   `‖ψ.quadGaussSum α‖ = √|F| = |F| ^ (1 / 2)` via `TauCeti.norm_gaussSum`, and exhibits a
   sharpness witness on `ZMod 3` showing that `α ≠ 0` cannot be dropped.
2. **Hart–Iosevich finite-field dot-product incidence discrepancy**: defines the dot-product
   incidence set `Finset.dotProdIncidenceFinset E G t` and count `Finset.dotProdIncidenceCard E G t`
   over a commutative ring, proves the discrepancy bound
   `|N(E, G; t) - |E| * |G| / |F|| ≤ √(|E| * |G|) * |F| ^ ((n - 1) / 2)` for every nonzero `t` over
   any finite field `F` using character orthogonality (`AddChar.sum_apply_dotProduct`) and
   Cauchy–Schwarz, and deduces the threshold existence theorem
   `Finset.exists_dotProduct_eq_of_card_mul_card_gt` whenever `|F| ^ (n + 1) < |E| * |G|`.
3. **Orthogonal-quadruple and orthogonal-triple energy bounds**: defines
   `Finset.orthQuadrupleFinset`, `Finset.orthQuadrupleCard`, `Finset.orthTripleFinset`, and
   `Finset.orthTripleCard` over a ring `R`, proves the exact projection identity relating orthogonal
   quadruples to constrained triples and the monotonicity `orthQuadrupleCard Z ≤ orthTripleCard Z`,
   establishes the sharp monic-quadratic fiber upper bound
   `orthQuadrupleCard Z ≤ orthTripleCard Z ≤ 2 * |Z| ^ 2 * |R| ^ (n - 1)` for `1 ≤ n` over any
   finite integral domain `R`, and provides concrete nontrivial separation witnesses on `ZMod 3`.

## Main declarations

* `AddChar.quadGaussSum`, `AddChar.quadGaussSum_def`, `AddChar.quadGaussSum_zero_right`,
  `AddChar.quadGaussSum_one`: quadratic Gauss sum for an additive character on a finite commutative
  ring.
* `AddChar.quadGaussSum_eq_sum_quadraticChar_mul`, `AddChar.sum_quadraticChar_mul_apply_mul_eq`,
  `AddChar.sum_quadraticChar_mul_apply_mul_eq_of_ringChar_ne_two`,
  `AddChar.quadraticChar_mul_sum_eq_quadraticChar_mul_quadGaussSum`,
  `AddChar.quadGaussSum_eq_quadraticChar_mul`, `AddChar.quadGaussSum_one_eq_gaussSum`,
  `AddChar.norm_quadGaussSum_eq_sqrt`, `AddChar.norm_quadGaussSum_eq_rpow_half`,
  `AddChar.quadGaussSum_zero_ne_quadraticChar_mul_zmod_three`: link-by-link quadratic Gauss sum
  evaluations, exact modulus `√|F|`, and `ZMod 3` sharpness witness.
* `Finset.dotProdIncidenceFinset`, `Finset.dotProdIncidenceCard`,
  `Finset.abs_dotProdIncidenceCard_sub_le`, `Finset.exists_dotProduct_eq_of_card_mul_card_gt`:
  Hart–Iosevich finite-field dot-product incidence discrepancy and threshold existence.
* `Finset.orthQuadrupleFinset`, `Finset.orthQuadrupleCard`, `Finset.card_sq_le_orthQuadrupleCard`,
  `Finset.orthTripleFinset`, `Finset.orthTripleCard`, `Finset.orthQuadrupleCard_eq_card_triples`,
  `Finset.orthQuadrupleCard_le_orthTripleCard`, `Finset.orthTripleCard_le`,
  `Finset.orthQuadrupleCard_le`: orthogonal-quadruple and orthogonal-triple energy bounds.
* `Finset.dotProdIncidenceCard_zmod_three_witness`,
  `Finset.orthQuadrupleCard_lt_orthTripleCard_zmod_three`,
  `Finset.card_sq_lt_orthQuadrupleCard_zmod_three`: nontrivial separation witnesses on `ZMod 3`.
-/

@[expose] public section

open Finset
open scoped BigOperators

namespace AddChar

/-! ### Finite-field quadratic Gauss sums -/

section QuadGaussSumRing

variable {R : Type*} [CommRing R] [Fintype R]

/-- The quadratic Gauss sum `∑ z : R, ψ (α * z ^ 2)` associated to a complex additive character
`ψ` on a finite commutative ring `R` and a dilation parameter `α : R`. -/
def quadGaussSum (ψ : AddChar R ℂ) (α : R) : ℂ :=
  ∑ z : R, ψ (α * z ^ 2)

/-- Unfolding identity for `AddChar.quadGaussSum`. -/
theorem quadGaussSum_def (ψ : AddChar R ℂ) (α : R) :
    ψ.quadGaussSum α = ∑ z : R, ψ (α * z ^ 2) := rfl

@[simp]
theorem quadGaussSum_zero_right (ψ : AddChar R ℂ) :
    ψ.quadGaussSum 0 = Fintype.card R := by
  simp [quadGaussSum_def]

@[simp]
theorem quadGaussSum_one (α : R) :
    (1 : AddChar R ℂ).quadGaussSum α = Fintype.card R := by
  simp [quadGaussSum_def]

end QuadGaussSumRing

section QuadGaussSumField

variable {F : Type*} [Field F] [Fintype F]

/-- Over a finite field of odd characteristic, the quadratic Gauss sum of a nontrivial additive
character `ψ` at a nonzero dilation `α` equals `∑ z : F, quadraticChar F z * ψ (α * z)`. -/
theorem quadGaussSum_eq_sum_quadraticChar_mul [DecidableEq F] (hF : ringChar F ≠ 2)
    {ψ : AddChar F ℂ} (hψ : ψ ≠ 1) {α : F} (hα : α ≠ 0) :
    ψ.quadGaussSum α = ∑ z : F, (quadraticChar F z : ℂ) * ψ (α * z) := by
  have hfiber :
      ∑ z : F, ψ (α * z ^ 2) =
        ∑ y : F, (#(univ.filter fun z : F ↦ z ^ 2 = y) : ℂ) * ψ (α * y) := by
    rw [← Finset.sum_fiberwise_of_maps_to (t := univ) (g := fun z : F ↦ z ^ 2)
      (fun _ _ ↦ mem_univ _)]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    exact Finset.sum_congr rfl fun z hz ↦ by rw [(mem_filter.mp hz).2]
  have hcard (y : F) :
      (#(univ.filter fun z : F ↦ z ^ 2 = y) : ℂ) = (quadraticChar F y : ℂ) + 1 := by
    have hset : univ.filter (fun z : F ↦ z ^ 2 = y) = {z : F | z ^ 2 = y}.toFinset := by
      ext z; simp
    rw [hset]
    exact_mod_cast quadraticChar_card_sqrts hF y
  have hzero : ∑ y : F, ψ (α * y) = 0 := by
    have hmul : ∑ y : F, ψ (y * α) = 0 := by
      simpa [hα] using AddChar.sum_mulShift (ψ := ψ) α (AddChar.IsPrimitive.of_ne_one hψ)
    simpa [mul_comm] using hmul
  rw [quadGaussSum_def, hfiber]
  simp_rw [hcard, add_mul, one_mul, Finset.sum_add_distrib, hzero, add_zero]

/-- Reindexing by `w = α * z` pulls out `quadraticChar F α` from the character sum
`∑ z : F, quadraticChar F z * ψ (α * z)` for every nonzero `α : F`, in arbitrary characteristic
and for every additive character `ψ`. -/
theorem sum_quadraticChar_mul_apply_mul_eq [DecidableEq F] (ψ : AddChar F ℂ) {α : F}
    (hα : α ≠ 0) :
    ∑ z : F, (quadraticChar F z : ℂ) * ψ (α * z) =
      (quadraticChar F α : ℂ) * ∑ z : F, (quadraticChar F z : ℂ) * ψ z := by
  have hsq : quadraticChar F α * quadraticChar F α = 1 := by
    simpa [pow_two] using quadraticChar_sq_one hα
  rw [Finset.mul_sum]
  refine Fintype.sum_bijective (fun z : F ↦ α * z) (mulLeft_bijective₀ α hα) _ _ fun z ↦ ?_
  have hq : quadraticChar F z = quadraticChar F α * quadraticChar F (α * z) := by
    rw [map_mul, ← mul_assoc, hsq, one_mul]
  rw [hq]
  push_cast
  ring

/-- Over a finite field of odd characteristic, `∑ z : F, quadraticChar F z * ψ (α * z)` factors
as `quadraticChar F α * ∑ z : F, quadraticChar F z * ψ z` for every additive character `ψ` and
every `α : F` (including `α = 0`). -/
theorem sum_quadraticChar_mul_apply_mul_eq_of_ringChar_ne_two [DecidableEq F]
    (hF : ringChar F ≠ 2) (ψ : AddChar F ℂ) (α : F) :
    ∑ z : F, (quadraticChar F z : ℂ) * ψ (α * z) =
      (quadraticChar F α : ℂ) * ∑ z : F, (quadraticChar F z : ℂ) * ψ z := by
  by_cases hα : α = 0
  · subst hα
    have hsum : (∑ z : F, (quadraticChar F z : ℂ)) = 0 := by
      exact_mod_cast quadraticChar_sum_zero hF
    simp only [zero_mul, map_zero_eq_one, mul_one, quadraticChar_zero, Int.cast_zero, hsum]
  · exact sum_quadraticChar_mul_apply_mul_eq ψ hα

/-- Over a finite field of odd characteristic and for a nontrivial additive character `ψ`,
multiplying the `quadraticChar` sum by `quadraticChar F α` matches `quadraticChar F α *
ψ.quadGaussSum 1` for every `α : F`. -/
theorem quadraticChar_mul_sum_eq_quadraticChar_mul_quadGaussSum [DecidableEq F]
    (hF : ringChar F ≠ 2) {ψ : AddChar F ℂ} (hψ : ψ ≠ 1) (α : F) :
    (quadraticChar F α : ℂ) * ∑ z : F, (quadraticChar F z : ℂ) * ψ z =
      (quadraticChar F α : ℂ) * ψ.quadGaussSum 1 := by
  have h1 := quadGaussSum_eq_sum_quadraticChar_mul hF hψ (one_ne_zero : (1 : F) ≠ 0)
  simp only [one_mul] at h1
  rw [← h1]

/-- Over a finite field of odd characteristic, the quadratic Gauss sum of a nontrivial additive
character `ψ` at a nonzero dilation `α` scales by `quadraticChar F α`:
`ψ.quadGaussSum α = quadraticChar F α * ψ.quadGaussSum 1`. -/
theorem quadGaussSum_eq_quadraticChar_mul [DecidableEq F] (hF : ringChar F ≠ 2)
    {ψ : AddChar F ℂ} (hψ : ψ ≠ 1) {α : F} (hα : α ≠ 0) :
    ψ.quadGaussSum α = (quadraticChar F α : ℂ) * ψ.quadGaussSum 1 := by
  rw [quadGaussSum_eq_sum_quadraticChar_mul hF hψ hα,
    sum_quadraticChar_mul_apply_mul_eq ψ hα,
    quadraticChar_mul_sum_eq_quadraticChar_mul_quadGaussSum hF hψ α]

/-- Over a finite field of odd characteristic, the unscaled quadratic Gauss sum `ψ.quadGaussSum 1`
of a nontrivial additive character `ψ` equals the multiplicative Gauss sum of
`(quadraticChar F).ringHomComp (Int.castRingHom ℂ)` against `ψ`. -/
theorem quadGaussSum_one_eq_gaussSum [DecidableEq F] (hF : ringChar F ≠ 2)
    {ψ : AddChar F ℂ} (hψ : ψ ≠ 1) :
    ψ.quadGaussSum 1 = gaussSum ((quadraticChar F).ringHomComp (Int.castRingHom ℂ)) ψ := by
  rw [quadGaussSum_eq_sum_quadraticChar_mul hF hψ one_ne_zero]
  simp [gaussSum]

/-- Over a finite field of odd characteristic, the quadratic Gauss sum of a nontrivial additive
character `ψ` at any nonzero `α : F` has complex modulus `√|F|`. -/
theorem norm_quadGaussSum_eq_sqrt (hF : ringChar F ≠ 2) {ψ : AddChar F ℂ} (hψ : ψ ≠ 1)
    {α : F} (hα : α ≠ 0) :
    ‖ψ.quadGaussSum α‖ = √(Fintype.card F) := by
  classical
  have hχ_ne : (quadraticChar F).ringHomComp (Int.castRingHom ℂ) ≠ 1 := by
    intro h1
    apply quadraticChar_ne_one hF
    ext x
    have hx := DFunLike.congr_fun h1 (x : F)
    simp only [MulChar.ringHomComp_apply, Int.coe_castRingHom, MulChar.one_apply_coe] at hx ⊢
    exact_mod_cast hx
  have hnorm_q : ‖(quadraticChar F α : ℂ)‖ = 1 := by
    rcases quadraticChar_dichotomy hα with h | h <;> simp [h]
  rw [quadGaussSum_eq_quadraticChar_mul hF hψ hα, quadGaussSum_one_eq_gaussSum hF hψ, norm_mul,
    hnorm_q, one_mul]
  exact TauCeti.norm_gaussSum hχ_ne (AddChar.IsPrimitive.of_ne_one hψ)

/-- Real-power form of `AddChar.norm_quadGaussSum_eq_sqrt`: `‖ψ.quadGaussSum α‖ = |F| ^ (1 / 2)`. -/
theorem norm_quadGaussSum_eq_rpow_half (hF : ringChar F ≠ 2) {ψ : AddChar F ℂ} (hψ : ψ ≠ 1)
    {α : F} (hα : α ≠ 0) :
    ‖ψ.quadGaussSum α‖ = (Fintype.card F : ℝ) ^ ((1 : ℝ) / 2) := by
  rw [norm_quadGaussSum_eq_sqrt hF hψ hα, Real.sqrt_eq_rpow]

/-- Sharpness witness over `ZMod 3`: there exists a nontrivial additive character `ψ` on `ZMod 3`
for which `quadGaussSum_eq_quadraticChar_mul` fails at `α = 0` (`3 ≠ 0`). -/
theorem quadGaussSum_zero_ne_quadraticChar_mul_zmod_three :
    ∃ ψ : AddChar (ZMod 3) ℂ,
      ψ ≠ 1 ∧ ψ.quadGaussSum 0 ≠ (quadraticChar (ZMod 3) 0 : ℂ) * ψ.quadGaussSum 1 := by
  refine ⟨AddChar.zmodAddEquiv (1 : ZMod 3), ?_, ?_⟩
  · intro h1
    have h0 : AddChar.zmodAddEquiv (1 : ZMod 3) = AddChar.zmodAddEquiv (0 : ZMod 3) := by
      rw [map_zero]
      exact h1
    exact one_ne_zero (AddChar.zmodAddEquiv.injective h0)
  · simp

end QuadGaussSumField

end AddChar

namespace Finset

/-! ### Hart–Iosevich finite-field dot-product incidence discrepancy -/

section DotProdIncidenceDefs

variable {n : ℕ} {R : Type*} [CommRing R] [DecidableEq R]

/-- The finite set of dot-product incidences `{(x, y) ∈ E × G | x ⬝ᵥ y = t}` at level `t : R`. -/
def dotProdIncidenceFinset (E G : Finset (Fin n → R)) (t : R) :
    Finset ((Fin n → R) × (Fin n → R)) :=
  (E ×ˢ G).filter fun p ↦ dotProduct p.1 p.2 = t

/-- Unfolding identity for `Finset.dotProdIncidenceFinset`. -/
theorem dotProdIncidenceFinset_def (E G : Finset (Fin n → R)) (t : R) :
    dotProdIncidenceFinset E G t = (E ×ˢ G).filter fun p ↦ dotProduct p.1 p.2 = t := rfl

/-- The number of dot-product incidences `|{(x, y) ∈ E × G | x ⬝ᵥ y = t}|`. -/
def dotProdIncidenceCard (E G : Finset (Fin n → R)) (t : R) : ℕ :=
  #(dotProdIncidenceFinset E G t)

/-- Unfolding identity for `Finset.dotProdIncidenceCard`. -/
theorem dotProdIncidenceCard_def (E G : Finset (Fin n → R)) (t : R) :
    dotProdIncidenceCard E G t = #(dotProdIncidenceFinset E G t) := rfl

@[simp, grind =]
theorem mem_dotProdIncidenceFinset_iff (E G : Finset (Fin n → R)) (t : R)
    (p : (Fin n → R) × (Fin n → R)) :
    p ∈ dotProdIncidenceFinset E G t ↔ p.1 ∈ E ∧ p.2 ∈ G ∧ dotProduct p.1 p.2 = t := by
  simp [dotProdIncidenceFinset_def, and_assoc]

@[simp]
theorem dotProdIncidenceCard_empty_left (G : Finset (Fin n → R)) (t : R) :
    dotProdIncidenceCard (∅ : Finset (Fin n → R)) G t = 0 := by
  simp [dotProdIncidenceCard_def, dotProdIncidenceFinset_def]

@[simp]
theorem dotProdIncidenceCard_empty_right (E : Finset (Fin n → R)) (t : R) :
    dotProdIncidenceCard E (∅ : Finset (Fin n → R)) t = 0 := by
  simp [dotProdIncidenceCard_def, dotProdIncidenceFinset_def]

end DotProdIncidenceDefs

section DotProdIncidenceField

variable {n : ℕ} {F : Type*} [Field F]

/-- Existence of a nontrivial complex additive character on any finite field. -/
private lemma exists_nontrivial_addChar [Finite F] : ∃ ψ : AddChar F ℂ, ψ ≠ 1 := by
  have := Fintype.ofFinite F
  have hcard : 1 < Fintype.card (AddChar F ℂ) := by
    rw [AddChar.card_eq]
    exact Fintype.one_lt_card
  exact Fintype.exists_ne_of_one_lt_card hcard 1

/-- Complex conjugation of a complex additive character on a finite field equals evaluation at the
negated argument. -/
private lemma starRingEnd_addChar_apply [Finite F] (ψ : AddChar F ℂ) (a : F) :
    starRingEnd ℂ (ψ a) = ψ (-a) := by
  have hchar : 0 < ringChar F := Nat.pos_of_ne_zero (CharP.ringChar_ne_zero_of_finite F)
  rw [AddChar.starComp_apply hchar, AddChar.inv_apply', AddChar.map_neg_eq_inv]

variable [Fintype F]

/-- Sum of `ψ (s * b)` over nonzero `s : F` equals `|F| - 1` when `b = 0` and `-1` otherwise. -/
private lemma sum_erase_zero_mulShift [DecidableEq F] {ψ : AddChar F ℂ} (hψ : ψ.IsPrimitive)
    (b : F) :
    ∑ s ∈ univ.erase (0 : F), ψ (s * b) =
      if b = 0 then (Fintype.card F : ℂ) - 1 else -1 := by
  have htot := AddChar.sum_mulShift (ψ := ψ) b hψ
  rw [← Finset.add_sum_erase _ _ (mem_univ (0 : F)), zero_mul, AddChar.map_zero_eq_one] at htot
  split_ifs at htot ⊢ with hb
  · exact eq_sub_of_add_eq' htot
  · rw [Nat.cast_zero] at htot
    exact eq_neg_of_add_eq_zero_right htot

/-- Real-part upper bound for the diagonal/off-diagonal character weight arising in the
Hart–Iosevich second-moment expansion. -/
private lemma re_inner_dotProd_weight_le [DecidableEq F] {ψ : AddChar F ℂ} (hψ : ψ.IsPrimitive)
    {t : F} (ht : t ≠ 0) (y₁ y₂ : Fin n → F) :
    (∑ s₁ ∈ univ.erase (0 : F), ∑ s₂ ∈ univ.erase (0 : F),
        if s₁ • y₁ = s₂ • y₂ then ψ (t * (s₂ - s₁)) else 0).re ≤
      if y₁ = y₂ then (Fintype.card F : ℝ) else 0 := by
  have hq : (2 : ℝ) ≤ (Fintype.card F : ℝ) := by
    exact_mod_cast Fintype.one_lt_card (α := F)
  by_cases hy₂ : y₂ = 0
  · subst hy₂
    by_cases hy₁ : y₁ = 0
    · subst hy₁
      have hfactor :
          (∑ s₁ ∈ univ.erase (0 : F), ∑ s₂ ∈ univ.erase (0 : F),
              if s₁ • (0 : Fin n → F) = s₂ • (0 : Fin n → F) then ψ (t * (s₂ - s₁)) else 0) =
            (∑ s₁ ∈ univ.erase (0 : F), ψ (s₁ * (-t))) *
              ∑ s₂ ∈ univ.erase (0 : F), ψ (s₂ * t) := by
        rw [Finset.sum_mul_sum]
        refine Finset.sum_congr rfl fun s₁ _ ↦ Finset.sum_congr rfl fun s₂ _ ↦ ?_
        simp only [smul_zero, ite_true, ← AddChar.map_add_eq_mul]
        congr 1; ring
      rw [hfactor, sum_erase_zero_mulShift hψ (-t), sum_erase_zero_mulShift hψ t]
      simp only [neg_ne_zero.mpr ht, ht, ite_false, neg_one_mul, neg_neg, Complex.one_re, ite_true]
      linarith
    · have hzero :
          (∑ s₁ ∈ univ.erase (0 : F), ∑ s₂ ∈ univ.erase (0 : F),
              if s₁ • y₁ = s₂ • (0 : Fin n → F) then ψ (t * (s₂ - s₁)) else 0) = 0 :=
        Finset.sum_eq_zero fun s₁ hs₁ ↦ Finset.sum_eq_zero fun s₂ _ ↦ by
          simp [(mem_erase.mp hs₁).1, hy₁]
      rw [hzero]
      simp [hy₁]
  · by_cases hcol : ∃ c : F, y₁ = c • y₂
    · rcases hcol with ⟨c, rfl⟩
      by_cases hc : c = 0
      · subst hc
        have hzero :
            (∑ s₁ ∈ univ.erase (0 : F), ∑ s₂ ∈ univ.erase (0 : F),
                if s₁ • ((0 : F) • y₂) = s₂ • y₂ then ψ (t * (s₂ - s₁)) else 0) = 0 :=
          Finset.sum_eq_zero fun s₁ _ ↦ Finset.sum_eq_zero fun s₂ hs₂ ↦ by
            have hne : (0 : Fin n → F) ≠ s₂ • y₂ := (smul_ne_zero (mem_erase.mp hs₂).1 hy₂).symm
            simp [hne]
        rw [hzero]
        simp [Ne.symm hy₂]
      · have hcollapse :
            (∑ s₁ ∈ univ.erase (0 : F), ∑ s₂ ∈ univ.erase (0 : F),
                if s₁ • (c • y₂) = s₂ • y₂ then ψ (t * (s₂ - s₁)) else 0) =
              ∑ s₁ ∈ univ.erase (0 : F), ψ (s₁ * (t * (c - 1))) := by
          refine Finset.sum_congr rfl fun s₁ hs₁ ↦ ?_
          have heq_iff (s₂ : F) : s₁ • (c • y₂) = s₂ • y₂ ↔ s₁ * c = s₂ := by
            rw [smul_smul, ← sub_eq_zero, ← sub_smul, smul_eq_zero, sub_eq_zero]
            exact or_iff_left hy₂
          have hstep :
              (∑ s₂ ∈ univ.erase (0 : F),
                  if s₁ • (c • y₂) = s₂ • y₂ then ψ (t * (s₂ - s₁)) else 0) =
                ∑ s₂ ∈ univ.erase (0 : F), if s₁ * c = s₂ then ψ (t * (s₂ - s₁)) else 0 :=
            Finset.sum_congr rfl fun s₂ _ ↦ by simp only [heq_iff]
          rw [hstep, Finset.sum_ite_eq (univ.erase (0 : F)) (s₁ * c),
            ite_eq_left (mem_erase.mpr ⟨mul_ne_zero (mem_erase.mp hs₁).1 hc, mem_univ _⟩)]
          congr 1; ring
        rw [hcollapse, sum_erase_zero_mulShift hψ (t * (c - 1))]
        by_cases hc1 : c = 1
        · subst hc1
          simp only [sub_self, mul_zero, ite_true, one_smul, Complex.sub_re, Complex.natCast_re,
            Complex.one_re]
          linarith
        · have hne_vec : c • y₂ ≠ y₂ := fun h ↦
            smul_ne_zero (sub_ne_zero.mpr hc1) hy₂ (by rwa [sub_smul, one_smul, sub_eq_zero])
          simp [mul_ne_zero ht (sub_ne_zero.mpr hc1), hne_vec]
    · have hzero :
          (∑ s₁ ∈ univ.erase (0 : F), ∑ s₂ ∈ univ.erase (0 : F),
              if s₁ • y₁ = s₂ • y₂ then ψ (t * (s₂ - s₁)) else 0) = 0 :=
        Finset.sum_eq_zero fun s₁ hs₁ ↦ Finset.sum_eq_zero fun s₂ _ ↦ by
          have hs₁0 : s₁ ≠ 0 := (mem_erase.mp hs₁).1
          have hne : s₁ • y₁ ≠ s₂ • y₂ := fun h ↦ hcol ⟨s₁⁻¹ * s₂, by
            simpa [smul_smul, inv_mul_cancel₀ hs₁0] using congrArg (s₁⁻¹ • ·) h⟩
          simp [hne]
      have hne_vec : y₁ ≠ y₂ := fun h ↦ hcol ⟨1, by simp [h]⟩
      rw [hzero]
      simp [hne_vec]

/-- Expresses `|F| * N(E, G; t) - |E| * |G|` as a sum of nontrivial additive character weights
over `x ∈ E`. -/
private lemma dotProd_discrepancy_eq_sum [DecidableEq F] {ψ : AddChar F ℂ} (hψ : ψ.IsPrimitive)
    (E G : Finset (Fin n → F)) (t : F) :
    (((Fintype.card F : ℝ) * (dotProdIncidenceCard E G t : ℝ) -
        (#E : ℝ) * (#G : ℝ) : ℝ) : ℂ) =
      ∑ x ∈ E, ∑ s ∈ univ.erase (0 : F), ψ (-(t * s)) * ∑ y ∈ G, ψ (s * dotProduct x y) := by
  have hcount :
      (Fintype.card F : ℂ) * (dotProdIncidenceCard E G t : ℂ) =
        ∑ x ∈ E, ∑ y ∈ G, ∑ s : F, ψ (s * (dotProduct x y - t)) := by
    have h1 :
        (∑ x ∈ E, ∑ y ∈ G, ∑ s : F, ψ (s * (dotProduct x y - t))) =
          ∑ p ∈ E ×ˢ G, if dotProduct p.1 p.2 = t then (Fintype.card F : ℂ) else 0 := by
      rw [Finset.sum_product]
      refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
      rw [AddChar.sum_mulShift (ψ := ψ) (dotProduct x y - t) hψ]
      simp only [sub_eq_zero, Nat.cast_ite, Nat.cast_zero]
    rw [h1, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm,
      dotProdIncidenceCard_def, dotProdIncidenceFinset_def]
  have hsplit :
      (∑ x ∈ E, ∑ y ∈ G, ∑ s : F, ψ (s * (dotProduct x y - t))) =
        (#E : ℂ) * (#G : ℂ) +
          ∑ x ∈ E, ∑ s ∈ univ.erase (0 : F), ψ (-(t * s)) * ∑ y ∈ G, ψ (s * dotProduct x y) := by
    have hinner (x : Fin n → F) :
        (∑ y ∈ G, ∑ s : F, ψ (s * (dotProduct x y - t))) =
          (#G : ℂ) +
            ∑ s ∈ univ.erase (0 : F), ψ (-(t * s)) * ∑ y ∈ G, ψ (s * dotProduct x y) := by
      have hstep (y : Fin n → F) :
          (∑ s : F, ψ (s * (dotProduct x y - t))) =
            1 + ∑ s ∈ univ.erase (0 : F), ψ (-(t * s)) * ψ (s * dotProduct x y) := by
        rw [← Finset.add_sum_erase _ _ (mem_univ (0 : F)), zero_mul, AddChar.map_zero_eq_one]
        congr 1
        refine Finset.sum_congr rfl fun s _ ↦ ?_
        rw [← AddChar.map_add_eq_mul]; congr 1; ring
      simp_rw [hstep, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_one]
      congr 1
      rw [Finset.sum_comm]
      simp only [Finset.mul_sum]
    simp_rw [hinner, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
  have hsub :
      (Fintype.card F : ℂ) * (dotProdIncidenceCard E G t : ℂ) - (#E : ℂ) * (#G : ℂ) =
        ∑ x ∈ E, ∑ s ∈ univ.erase (0 : F), ψ (-(t * s)) * ∑ y ∈ G, ψ (s * dotProduct x y) := by
    rw [hcount, hsplit]; ring
  simpa using hsub

/-- Second-moment upper bound `∑ x : Fin n → F, ‖f x‖ ^ 2 ≤ |F| ^ (n + 1) * |G|` via
`AddChar.sum_apply_dotProduct` and `re_inner_dotProd_weight_le`. -/
private lemma sum_norm_sq_dotProdError_le [DecidableEq F] {ψ : AddChar F ℂ} (hψ : ψ.IsPrimitive)
    (G : Finset (Fin n → F)) {t : F} (ht : t ≠ 0) :
    ∑ x : Fin n → F,
        ‖∑ s ∈ univ.erase (0 : F), ψ (-(t * s)) * ∑ y ∈ G, ψ (s * dotProduct x y)‖ ^ 2 ≤
      (Fintype.card F : ℝ) ^ (n + 1) * (#G : ℝ) := by
  let f : (Fin n → F) → ℂ := fun x ↦
    ∑ s ∈ univ.erase (0 : F), ψ (-(t * s)) * ∑ y ∈ G, ψ (s * dotProduct x y)
  have hterm (x : Fin n → F) :
      ((‖f x‖ ^ 2 : ℝ) : ℂ) =
        ∑ y₁ ∈ G, ∑ y₂ ∈ G, ∑ s₁ ∈ univ.erase (0 : F), ∑ s₂ ∈ univ.erase (0 : F),
          ψ (t * (s₂ - s₁)) * ψ ((s₁ • y₁ - s₂ • y₂) ⬝ᵥ x) := by
    push_cast
    rw [← Complex.conj_mul']
    have hconj :
        starRingEnd ℂ (f x) =
          ∑ s₂ ∈ univ.erase (0 : F), ψ (t * s₂) * ∑ y₂ ∈ G, ψ (-(s₂ * dotProduct x y₂)) := by
      simp only [f, map_sum, map_mul, starRingEnd_addChar_apply, neg_neg]
    rw [hconj]
    simp only [f, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    conv_lhs =>
      arg 2; ext y₁
      conv => arg 2; ext s₁; rw [Finset.sum_comm]
      rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y₁ _ ↦ Finset.sum_congr rfl fun y₂ _ ↦
      Finset.sum_congr rfl fun s₁ _ ↦ Finset.sum_congr rfl fun s₂ _ ↦ ?_
    have hmul :
        ψ (t * s₂) * ψ (-(s₂ * dotProduct x y₂)) *
            (ψ (-(t * s₁)) * ψ (s₁ * dotProduct x y₁)) =
          ψ (-(t * s₁) + t * s₂) * ψ (s₁ * dotProduct x y₁ + -(s₂ * dotProduct x y₂)) := by
      simp only [AddChar.map_add_eq_mul]; ring
    rw [hmul]
    congr 1
    · congr 1; ring
    · congr 1
      rw [sub_dotProduct, smul_dotProduct, smul_dotProduct, dotProduct_comm y₁ x,
        dotProduct_comm y₂ x, smul_eq_mul, smul_eq_mul, sub_eq_add_neg]
  have hcomplex :
      ((∑ x : Fin n → F, ‖f x‖ ^ 2 : ℝ) : ℂ) =
        (Fintype.card F : ℂ) ^ n *
          ∑ y₁ ∈ G, ∑ y₂ ∈ G, ∑ s₁ ∈ univ.erase (0 : F), ∑ s₂ ∈ univ.erase (0 : F),
            if s₁ • y₁ = s₂ • y₂ then ψ (t * (s₂ - s₁)) else 0 := by
    rw [Complex.ofReal_sum]
    simp_rw [hterm]
    rw [Finset.sum_comm]
    conv_lhs =>
      arg 2; ext y₁; rw [Finset.sum_comm]
      arg 2; ext y₂; rw [Finset.sum_comm]
      arg 2; ext s₁; rw [Finset.sum_comm]
    simp_rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun y₁ _ ↦ Finset.sum_congr rfl fun y₂ _ ↦
      Finset.sum_congr rfl fun s₁ _ ↦ Finset.sum_congr rfl fun s₂ _ ↦ ?_
    rw [← Finset.mul_sum, AddChar.sum_apply_dotProduct hψ (s₁ • y₁ - s₂ • y₂), Fintype.card_fin]
    simp only [sub_eq_zero]
    split_ifs <;> ring
  have hre := congrArg Complex.re hcomplex
  simp only [Complex.ofReal_re] at hre
  have hcast : ((Fintype.card F : ℂ) ^ n) = (((Fintype.card F : ℝ) ^ n : ℝ) : ℂ) := by simp
  rw [hcast, Complex.re_ofReal_mul, Complex.re_sum] at hre
  have hre' :
      ∑ x : Fin n → F, ‖f x‖ ^ 2 =
        (Fintype.card F : ℝ) ^ n *
          ∑ y₁ ∈ G, ∑ y₂ ∈ G,
            (∑ s₁ ∈ univ.erase (0 : F), ∑ s₂ ∈ univ.erase (0 : F),
              if s₁ • y₁ = s₂ • y₂ then ψ (t * (s₂ - s₁)) else 0).re := by
    simpa [Complex.re_sum] using hre
  rw [hre']
  have hsum_le :
      (∑ y₁ ∈ G, ∑ y₂ ∈ G,
          (∑ s₁ ∈ univ.erase (0 : F), ∑ s₂ ∈ univ.erase (0 : F),
            if s₁ • y₁ = s₂ • y₂ then ψ (t * (s₂ - s₁)) else 0).re) ≤
        (Fintype.card F : ℝ) * (#G : ℝ) := by
    calc
      _ ≤ ∑ y₁ ∈ G, ∑ y₂ ∈ G, if y₁ = y₂ then (Fintype.card F : ℝ) else 0 :=
            Finset.sum_le_sum fun y₁ _ ↦ Finset.sum_le_sum fun y₂ _ ↦
              re_inner_dotProd_weight_le hψ ht y₁ y₂
      _ = ∑ _y₁ ∈ G, (Fintype.card F : ℝ) :=
            Finset.sum_congr rfl fun y₁ hy₁ ↦ by
              rw [Finset.sum_ite_eq G y₁, ite_eq_left hy₁]
      _ = (Fintype.card F : ℝ) * (#G : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
  calc
    (Fintype.card F : ℝ) ^ n * _ ≤ (Fintype.card F : ℝ) ^ n * ((Fintype.card F : ℝ) * (#G : ℝ)) :=
      mul_le_mul_of_nonneg_left hsum_le (pow_nonneg (Nat.cast_nonneg _) n)
    _ = (Fintype.card F : ℝ) ^ (n + 1) * (#G : ℝ) := by rw [pow_succ]; ring

/-- **Hart–Iosevich finite-field dot-product incidence discrepancy**: for subsets
`E, G ⊆ Fin n → F` over a finite field `F` and any nonzero `t : F`,
`|N(E, G; t) - |E| * |G| / |F|| ≤ √(|E| * |G|) * |F| ^ ((n - 1) / 2)`. -/
theorem abs_dotProdIncidenceCard_sub_le [DecidableEq F]
    (E G : Finset (Fin n → F)) {t : F} (ht : t ≠ 0) :
    |(dotProdIncidenceCard E G t : ℝ) - (#E : ℝ) * (#G : ℝ) / (Fintype.card F : ℝ)| ≤
      √((#E : ℝ) * (#G : ℝ)) * (Fintype.card F : ℝ) ^ (((n : ℝ) - 1) / 2) := by
  obtain ⟨ψ, hψ_ne⟩ := exists_nontrivial_addChar (F := F)
  have hψ : ψ.IsPrimitive := AddChar.IsPrimitive.of_ne_one hψ_ne
  set q : ℝ := (Fintype.card F : ℝ)
  have hq_pos : 0 < q := Nat.cast_pos.mpr Fintype.card_pos
  let f : (Fin n → F) → ℂ := fun x ↦
    ∑ s ∈ univ.erase (0 : F), ψ (-(t * s)) * ∑ y ∈ G, ψ (s * dotProduct x y)
  have hR_eq := dotProd_discrepancy_eq_sum hψ E G t
  have hL2 := sum_norm_sq_dotProdError_le hψ G ht
  have hnorm_sq :
      |q * (dotProdIncidenceCard E G t : ℝ) - (#E : ℝ) * (#G : ℝ)| ^ 2 ≤
        (#E : ℝ) * (#G : ℝ) * q ^ (n + 1) := by
    have htri :
        |q * (dotProdIncidenceCard E G t : ℝ) - (#E : ℝ) * (#G : ℝ)| ≤ ∑ x ∈ E, ‖f x‖ := by
      have h1 :
          |q * (dotProdIncidenceCard E G t : ℝ) - (#E : ℝ) * (#G : ℝ)| = ‖∑ x ∈ E, f x‖ := by
        rw [← hR_eq, Complex.norm_real, Real.norm_eq_abs]
      rw [h1]
      exact norm_sum_le E f
    calc
      |q * (dotProdIncidenceCard E G t : ℝ) - (#E : ℝ) * (#G : ℝ)| ^ 2
          ≤ (∑ x ∈ E, ‖f x‖) ^ 2 := by gcongr
      _ ≤ (#E : ℝ) * ∑ x ∈ E, ‖f x‖ ^ 2 := sq_sum_le_card_mul_sum_sq
      _ ≤ (#E : ℝ) * ∑ x : Fin n → F, ‖f x‖ ^ 2 :=
            mul_le_mul_of_nonneg_left
              (Finset.sum_le_univ_sum_of_nonneg fun x ↦ sq_nonneg ‖f x‖) (Nat.cast_nonneg _)
      _ ≤ (#E : ℝ) * (q ^ (n + 1) * (#G : ℝ)) :=
            mul_le_mul_of_nonneg_left hL2 (Nat.cast_nonneg _)
      _ = (#E : ℝ) * (#G : ℝ) * q ^ (n + 1) := by ring
  have hsqrt_le :
      |q * (dotProdIncidenceCard E G t : ℝ) - (#E : ℝ) * (#G : ℝ)| ≤
        √((#E : ℝ) * (#G : ℝ)) * q ^ (((n : ℝ) + 1) / 2) := by
    have hrhs_sq :
        (√((#E : ℝ) * (#G : ℝ)) * q ^ (((n : ℝ) + 1) / 2)) ^ 2 =
          (#E : ℝ) * (#G : ℝ) * q ^ (n + 1) := by
      rw [mul_pow, Real.sq_sqrt (by positivity), ← Real.rpow_natCast (q ^ _),
        ← Real.rpow_mul hq_pos.le]
      have hexp : (((n : ℝ) + 1) / 2) * (2 : ℕ) = ((n + 1 : ℕ) : ℝ) := by push_cast; ring
      rw [hexp, Real.rpow_natCast]
    have hnonneg : 0 ≤ √((#E : ℝ) * (#G : ℝ)) * q ^ (((n : ℝ) + 1) / 2) := by positivity
    nlinarith [sq_nonneg (|q * (dotProdIncidenceCard E G t : ℝ) - (#E : ℝ) * (#G : ℝ)| -
      √((#E : ℝ) * (#G : ℝ)) * q ^ (((n : ℝ) + 1) / 2)), hnorm_sq, hrhs_sq,
      abs_nonneg (q * (dotProdIncidenceCard E G t : ℝ) - (#E : ℝ) * (#G : ℝ))]
  have hdiv_lhs :
      |(dotProdIncidenceCard E G t : ℝ) - (#E : ℝ) * (#G : ℝ) / q| =
        |q * (dotProdIncidenceCard E G t : ℝ) - (#E : ℝ) * (#G : ℝ)| / q := by
    conv_rhs => arg 2; rw [← abs_of_pos hq_pos]
    rw [← abs_div]
    congr 1
    field_simp [hq_pos.ne']
  have hdiv_rhs : q ^ (((n : ℝ) + 1) / 2) / q = q ^ (((n : ℝ) - 1) / 2) := by
    conv_lhs => arg 2; rw [← Real.rpow_one q]
    rw [← Real.rpow_sub hq_pos]
    congr 1; ring
  rw [hdiv_lhs, ← hdiv_rhs, ← mul_div_assoc]
  exact div_le_div_of_nonneg_right hsqrt_le hq_pos.le

/-- **Hart–Iosevich dot-product existence threshold**: if `E, G ⊆ Fin n → F` satisfy
`|F| ^ (n + 1) < |E| * |G|`, then every nonzero `t : F` is realized as `dotProduct x y = t`
with `x ∈ E` and `y ∈ G`. -/
theorem exists_dotProduct_eq_of_card_mul_card_gt
    {E G : Finset (Fin n → F)} {t : F} (ht : t ≠ 0)
    (hEG : (Fintype.card F : ℝ) ^ (n + 1) < (#E : ℝ) * (#G : ℝ)) :
    ∃ x ∈ E, ∃ y ∈ G, dotProduct x y = t := by
  classical
  set q : ℝ := (Fintype.card F : ℝ)
  have hq_pos : 0 < q := Nat.cast_pos.mpr Fintype.card_pos
  have hEG_pos : 0 < (#E : ℝ) * (#G : ℝ) := lt_trans (pow_pos hq_pos (n + 1)) hEG
  have hpos : 0 < dotProdIncidenceCard E G t := by
    by_contra h0
    have hzero : dotProdIncidenceCard E G t = 0 := Nat.eq_zero_of_not_pos h0
    have hdisc := abs_dotProdIncidenceCard_sub_le E G ht
    rw [hzero, Nat.cast_zero, zero_sub, abs_neg,
      abs_of_nonneg (div_nonneg hEG_pos.le hq_pos.le)] at hdisc
    have hsq : ((#E : ℝ) * (#G : ℝ) / q) ^ 2 ≤
        (√((#E : ℝ) * (#G : ℝ)) * q ^ (((n : ℝ) - 1) / 2)) ^ 2 := by gcongr
    have hrhs :
        (√((#E : ℝ) * (#G : ℝ)) * q ^ (((n : ℝ) - 1) / 2)) ^ 2 =
          (#E : ℝ) * (#G : ℝ) * q ^ ((n : ℝ) - 1) := by
      rw [mul_pow, Real.sq_sqrt hEG_pos.le, ← Real.rpow_natCast (q ^ _),
        ← Real.rpow_mul hq_pos.le]
      congr 2; push_cast; ring
    have hq_pow : q ^ ((n : ℝ) - 1) * q ^ 2 = q ^ (n + 1) := by
      rw [← Real.rpow_natCast q 2, ← Real.rpow_add hq_pos, ← Real.rpow_natCast q (n + 1)]
      congr 1; push_cast; ring
    rw [hrhs, div_pow, div_le_iff₀ (pow_pos hq_pos 2), mul_assoc, hq_pow] at hsq
    exact not_lt_of_ge (by nlinarith [hsq, hEG_pos] : (#E : ℝ) * (#G : ℝ) ≤ q ^ (n + 1)) hEG
  have hcard_pos : 0 < #(dotProdIncidenceFinset E G t) := by
    simpa [dotProdIncidenceCard_def] using hpos
  obtain ⟨⟨x, y⟩, hxy⟩ := Finset.card_pos.mp hcard_pos
  rw [mem_dotProdIncidenceFinset_iff] at hxy
  exact ⟨x, hxy.1, y, hxy.2.1, hxy.2.2⟩

end DotProdIncidenceField

/-! ### Orthogonal quadruples and dot-product energy bounds -/

section OrthQuadrupleDefs

variable {n : ℕ} {R : Type*} [Ring R] [DecidableEq R]

/-- The finite set of orthogonal quadruples `((v, w), (x, y)) ∈ (Z × Z) × (Z × Z)` satisfying
`v + w = x + y` and `dotProduct v w = dotProduct x y`. -/
def orthQuadrupleFinset (Z : Finset (Fin n → R)) :
    Finset (((Fin n → R) × (Fin n → R)) × ((Fin n → R) × (Fin n → R))) :=
  ((Z ×ˢ Z) ×ˢ (Z ×ˢ Z)).filter fun p ↦
    p.1.1 + p.1.2 = p.2.1 + p.2.2 ∧ dotProduct p.1.1 p.1.2 = dotProduct p.2.1 p.2.2

/-- Unfolding identity for `Finset.orthQuadrupleFinset`. -/
theorem orthQuadrupleFinset_def (Z : Finset (Fin n → R)) :
    orthQuadrupleFinset Z =
      ((Z ×ˢ Z) ×ˢ (Z ×ˢ Z)).filter fun p ↦
        p.1.1 + p.1.2 = p.2.1 + p.2.2 ∧ dotProduct p.1.1 p.1.2 = dotProduct p.2.1 p.2.2 := rfl

/-- The number of orthogonal quadruples in `Z`. -/
def orthQuadrupleCard (Z : Finset (Fin n → R)) : ℕ :=
  #(orthQuadrupleFinset Z)

/-- Unfolding identity for `Finset.orthQuadrupleCard`. -/
theorem orthQuadrupleCard_def (Z : Finset (Fin n → R)) :
    orthQuadrupleCard Z = #(orthQuadrupleFinset Z) := rfl

@[simp, grind =]
theorem mem_orthQuadrupleFinset_iff (Z : Finset (Fin n → R))
    (p : ((Fin n → R) × (Fin n → R)) × ((Fin n → R) × (Fin n → R))) :
    p ∈ orthQuadrupleFinset Z ↔
      p.1.1 ∈ Z ∧ p.1.2 ∈ Z ∧ p.2.1 ∈ Z ∧ p.2.2 ∈ Z ∧
        p.1.1 + p.1.2 = p.2.1 + p.2.2 ∧ dotProduct p.1.1 p.1.2 = dotProduct p.2.1 p.2.2 := by
  simp [orthQuadrupleFinset_def, and_assoc]

@[simp]
theorem orthQuadrupleCard_empty :
    orthQuadrupleCard (∅ : Finset (Fin n → R)) = 0 := by
  simp [orthQuadrupleCard_def, orthQuadrupleFinset_def]

/-- Every diagonal pair `((v, w), (v, w))` with `v, w ∈ Z` is an orthogonal quadruple, so
`#Z ^ 2 ≤ orthQuadrupleCard Z`. -/
theorem card_sq_le_orthQuadrupleCard (Z : Finset (Fin n → R)) :
    #Z ^ 2 ≤ orthQuadrupleCard Z := by
  rw [orthQuadrupleCard_def, sq, ← card_product]
  refine Finset.card_le_card_of_injOn (fun vw ↦ (vw, vw)) ?_ fun _ _ _ _ h ↦ (Prod.mk.inj h).1
  intro vw hvw
  rw [Finset.mem_coe, mem_product] at hvw
  simp [hvw.1, hvw.2]

/-- The finite set of orthogonal triples `((v, w), x) ∈ (Z × Z) × Z` satisfying
`dotProduct v w = dotProduct x (v + w - x)`. -/
def orthTripleFinset (Z : Finset (Fin n → R)) :
    Finset (((Fin n → R) × (Fin n → R)) × (Fin n → R)) :=
  ((Z ×ˢ Z) ×ˢ Z).filter fun p ↦
    dotProduct p.1.1 p.1.2 = dotProduct p.2 (p.1.1 + p.1.2 - p.2)

/-- Unfolding identity for `Finset.orthTripleFinset`. -/
theorem orthTripleFinset_def (Z : Finset (Fin n → R)) :
    orthTripleFinset Z =
      ((Z ×ˢ Z) ×ˢ Z).filter fun p ↦
        dotProduct p.1.1 p.1.2 = dotProduct p.2 (p.1.1 + p.1.2 - p.2) := rfl

/-- The number of orthogonal triples in `Z`. -/
def orthTripleCard (Z : Finset (Fin n → R)) : ℕ :=
  #(orthTripleFinset Z)

/-- Unfolding identity for `Finset.orthTripleCard`. -/
theorem orthTripleCard_def (Z : Finset (Fin n → R)) :
    orthTripleCard Z = #(orthTripleFinset Z) := rfl

@[simp, grind =]
theorem mem_orthTripleFinset_iff (Z : Finset (Fin n → R))
    (p : ((Fin n → R) × (Fin n → R)) × (Fin n → R)) :
    p ∈ orthTripleFinset Z ↔
      p.1.1 ∈ Z ∧ p.1.2 ∈ Z ∧ p.2 ∈ Z ∧
        dotProduct p.1.1 p.1.2 = dotProduct p.2 (p.1.1 + p.1.2 - p.2) := by
  simp [orthTripleFinset_def, and_assoc]

@[simp]
theorem orthTripleCard_empty :
    orthTripleCard (∅ : Finset (Fin n → R)) = 0 := by
  simp [orthTripleCard_def, orthTripleFinset_def]

/-- Exact projection identity: orthogonal quadruples in `Z` are in bijection with orthogonal
triples `((v, w), x)` in `Z` whose fourth point `v + w - x` lies in `Z`. -/
theorem orthQuadrupleCard_eq_card_triples (Z : Finset (Fin n → R)) :
    orthQuadrupleCard Z =
      #((orthTripleFinset Z).filter fun p ↦ p.1.1 + p.1.2 - p.2 ∈ Z) := by
  rw [orthQuadrupleCard_def]
  refine Finset.card_bij (fun p _ ↦ (p.1, p.2.1)) ?_ ?_ ?_
  · intro p hp
    rw [mem_orthQuadrupleFinset_iff] at hp
    rcases hp with ⟨hv, hw, hx, hy, hsum, hdot⟩
    have hy_eq : p.1.1 + p.1.2 - p.2.1 = p.2.2 := by rw [hsum, add_sub_cancel_left]
    rw [mem_filter, mem_orthTripleFinset_iff]
    exact ⟨⟨hv, hw, hx, by rw [hy_eq]; exact hdot⟩, by rw [hy_eq]; exact hy⟩
  · intro p₁ hp₁ p₂ hp₂ heq
    rw [mem_orthQuadrupleFinset_iff] at hp₁ hp₂
    have h1 : p₁.1 = p₂.1 := (Prod.mk.inj heq).1
    have h21 : p₁.2.1 = p₂.2.1 := (Prod.mk.inj heq).2
    have h22 : p₁.2.2 = p₂.2.2 := by
      have hs1 : p₁.1.1 + p₁.1.2 - p₁.2.1 = p₁.2.2 := by rw [hp₁.2.2.2.2.1, add_sub_cancel_left]
      have hs2 : p₂.1.1 + p₂.1.2 - p₂.2.1 = p₂.2.2 := by rw [hp₂.2.2.2.2.1, add_sub_cancel_left]
      rw [← hs1, ← hs2, h1, h21]
    exact Prod.ext h1 (Prod.ext h21 h22)
  · intro q hq
    rw [mem_filter, mem_orthTripleFinset_iff] at hq
    rcases hq with ⟨⟨hv, hw, hx, hdot⟩, hy⟩
    refine ⟨(q.1, (q.2, q.1.1 + q.1.2 - q.2)), ?_, rfl⟩
    rw [mem_orthQuadrupleFinset_iff]
    exact ⟨hv, hw, hx, hy, (add_sub_cancel _ _).symm, hdot⟩

/-- Dropping the fourth-point membership constraint gives
`orthQuadrupleCard Z ≤ orthTripleCard Z`. -/
theorem orthQuadrupleCard_le_orthTripleCard (Z : Finset (Fin n → R)) :
    orthQuadrupleCard Z ≤ orthTripleCard Z := by
  rw [orthQuadrupleCard_eq_card_triples, orthTripleCard_def]
  exact Finset.card_filter_le _ _

end OrthQuadrupleDefs

section OrthQuadrupleDomain

variable {n : ℕ} {R : Type*} [CommRing R] [IsDomain R] [Fintype R] [DecidableEq R]

/-- A monic quadratic equation `a ^ 2 - b * a + c = 0` over an integral domain has at most two
solutions. -/
private lemma card_monic_quad_roots_le_two (b c : R) :
    #(univ.filter fun a : R ↦ a ^ 2 - b * a + c = 0) ≤ 2 := by
  set S := univ.filter fun a : R ↦ a ^ 2 - b * a + c = 0
  rcases S.eq_empty_or_nonempty with hS | ⟨a₁, ha₁⟩
  · simp [hS]
  · have ha₁_eq : a₁ ^ 2 - b * a₁ + c = 0 := (mem_filter.mp ha₁).2
    have hsub : S ⊆ {a₁, b - a₁} := by
      intro a ha
      have ha_eq : a ^ 2 - b * a + c = 0 := (mem_filter.mp ha).2
      have hfac : (a - a₁) * (a + a₁ - b) = 0 := by
        calc
          (a - a₁) * (a + a₁ - b) = (a ^ 2 - b * a + c) - (a₁ ^ 2 - b * a₁ + c) := by ring
          _ = 0 := by rw [ha_eq, ha₁_eq, sub_self]
      rcases mul_eq_zero.mp hfac with h1 | h2
      · exact mem_insert.mpr (Or.inl (sub_eq_zero.mp h1))
      · exact mem_insert.mpr (Or.inr (mem_singleton.mpr (eq_sub_of_add_eq (sub_eq_zero.mp h2))))
    exact (Finset.card_le_card hsub).trans Finset.card_le_two

/-- For fixed `v, w : Fin n → R` with `1 ≤ n` over a finite integral domain `R`, at most
`2 * |R| ^ (n - 1)` vectors `x : Fin n → R` satisfy `dotProduct v w = dotProduct x (v + w - x)`. -/
private lemma card_orthTriple_fiber_le (hn : 1 ≤ n) (v w : Fin n → R) :
    #(univ.filter fun x : Fin n → R ↦ dotProduct v w = dotProduct x (v + w - x)) ≤
      2 * (Fintype.card R) ^ (n - 1) := by
  let i₀ : Fin n := ⟨0, hn⟩
  let e : (Fin n → R) ≃ R × ({j : Fin n // j ≠ i₀} → R) := Equiv.piSplitAt i₀ (fun _ ↦ R)
  have hcard_eq :
      #(univ.filter fun x : Fin n → R ↦ dotProduct v w = dotProduct x (v + w - x)) =
        ∑ y : {j : Fin n // j ≠ i₀} → R,
          #(univ.filter fun a : R ↦
            dotProduct v w = dotProduct (e.symm (a, y)) (v + w - e.symm (a, y))) := by
    have hbij :
        #(univ.filter fun x : Fin n → R ↦ dotProduct v w = dotProduct x (v + w - x)) =
          #(univ.filter fun p : R × ({j : Fin n // j ≠ i₀} → R) ↦
            dotProduct v w = dotProduct (e.symm p) (v + w - e.symm p)) :=
      Finset.card_bij (fun x _ ↦ e x)
        (fun x hx ↦ mem_filter.mpr ⟨mem_univ _, by simpa using (mem_filter.mp hx).2⟩)
        (fun _ _ _ _ h ↦ e.injective h)
        (fun p hp ↦ ⟨e.symm p, mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hp).2⟩,
          e.apply_symm_apply p⟩)
    rw [hbij, Finset.card_filter, Fintype.sum_prod_type_right]
    exact Finset.sum_congr rfl fun _ _ ↦ (Finset.card_filter _ _).symm
  rw [hcard_eq]
  have hfiber_le (y : {j : Fin n // j ≠ i₀} → R) :
      #(univ.filter fun a : R ↦
          dotProduct v w = dotProduct (e.symm (a, y)) (v + w - e.symm (a, y))) ≤ 2 := by
    let c : R :=
      v i₀ * w i₀ + ∑ j : {j : Fin n // j ≠
        i₀}, (v j.val * w j.val - y j * (v j.val + w j.val - y j))
    have hpred (a : R) :
        dotProduct v w = dotProduct (e.symm (a, y)) (v + w - e.symm (a, y)) ↔
          a ^ 2 - (v i₀ + w i₀) * a + c = 0 := by
      have hdiff :
          dotProduct v w - dotProduct (e.symm (a, y)) (v + w - e.symm (a, y)) =
            a ^ 2 - (v i₀ + w i₀) * a + c := by
        simp only [dotProduct, ← Finset.sum_sub_distrib, Pi.add_apply, Pi.sub_apply]
        rw [← Finset.add_sum_erase _ _ (mem_univ i₀)]
        have hi₀ : e.symm (a, y) i₀ = a := by simp [e]
        have hrest :
            (∑ j ∈ univ.erase i₀,
                (v j * w j - e.symm (a, y) j * (v j + w j - e.symm (a, y) j))) =
              ∑ j : {j : Fin n // j ≠
                i₀}, (v j.val * w j.val - y j * (v j.val + w j.val - y j)) := by
          rw [Finset.sum_subtype (univ.erase i₀) (p := (· ≠ i₀)) (fun _ ↦ by simp)]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          have hj : e.symm (a, y) j.val = y j := by simp [e, Equiv.piSplitAt_symm_apply, j.property]
          rw [hj]
        rw [hi₀, hrest]
        dsimp only [c]; ring
      rw [← sub_eq_zero, hdiff]
    have hset :
        (univ.filter fun a : R ↦
            dotProduct v w = dotProduct (e.symm (a, y)) (v + w - e.symm (a, y))) =
          univ.filter fun a : R ↦ a ^ 2 - (v i₀ + w i₀) * a + c = 0 := by
      ext a; simp only [mem_filter, mem_univ, true_and, hpred]
    rw [hset]
    exact card_monic_quad_roots_le_two (v i₀ + w i₀) c
  calc
    _ ≤ ∑ _y : {j : Fin n // j ≠ i₀} → R, 2 := Finset.sum_le_sum fun y _ ↦ hfiber_le y
    _ = 2 * (Fintype.card R) ^ (n - 1) := by
          rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm, Fintype.card_fun,
            Fintype.card_subtype_compl, Fintype.card_subtype_eq, Fintype.card_fin]

/-- **Orthogonal-triple energy upper bound**: for `1 ≤ n` over any finite integral domain `R`,
every subset `Z ⊆ Fin n → R` satisfies `orthTripleCard Z ≤ 2 * #Z ^ 2 * |R| ^ (n - 1)`. -/
theorem orthTripleCard_le (hn : 1 ≤ n) (Z : Finset (Fin n → R)) :
    orthTripleCard Z ≤ 2 * (#Z) ^ 2 * (Fintype.card R) ^ (n - 1) := by
  rw [orthTripleCard_def, orthTripleFinset_def, Finset.card_filter, Finset.sum_product]
  calc
    ∑ vw ∈ Z ×ˢ Z, ∑ x ∈ Z,
        (if dotProduct vw.1 vw.2 = dotProduct x (vw.1 + vw.2 - x) then 1 else 0)
        ≤ ∑ vw ∈ Z ×ˢ Z,
            #(univ.filter fun x : Fin n → R ↦
              dotProduct vw.1 vw.2 = dotProduct x (vw.1 + vw.2 - x)) := by
          refine Finset.sum_le_sum fun vw _ ↦ ?_
          rw [Finset.card_filter]
          exact Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _
    _ ≤ ∑ _vw ∈ Z ×ˢ Z, (2 * (Fintype.card R) ^ (n - 1)) :=
          Finset.sum_le_sum fun vw _ ↦ card_orthTriple_fiber_le hn vw.1 vw.2
    _ = 2 * (#Z) ^ 2 * (Fintype.card R) ^ (n - 1) := by
          rw [Finset.sum_const, smul_eq_mul, card_product, ← sq]; ring

/-- **Orthogonal-quadruple energy upper bound**: for `1 ≤ n` over any finite integral domain `R`,
every subset `Z ⊆ Fin n → R` satisfies `orthQuadrupleCard Z ≤ 2 * #Z ^ 2 * |R| ^ (n - 1)`. -/
theorem orthQuadrupleCard_le (hn : 1 ≤ n) (Z : Finset (Fin n → R)) :
    orthQuadrupleCard Z ≤ 2 * (#Z) ^ 2 * (Fintype.card R) ^ (n - 1) :=
  (orthQuadrupleCard_le_orthTripleCard Z).trans (orthTripleCard_le hn Z)

end OrthQuadrupleDomain

/-! ### Nontrivial separation witnesses on `ZMod 3` -/

section Witnesses

/-- Concrete non-vacuity and separation witness for dot-product incidence on `Fin 2 → ZMod 3`:
there exist subsets `E, G` exceeding the Hart–Iosevich threshold `3 ^ (2 + 1) < #E * #G` with
positive incidence count at `t = 1`, as well as nonempty subsets with zero incidence at `t = 1`. -/
theorem dotProdIncidenceCard_zmod_three_witness :
    (∃ E G : Finset (Fin 2 → ZMod 3),
      (Fintype.card (ZMod 3) : ℝ) ^ (2 + 1) < (#E : ℝ) * (#G : ℝ) ∧
        0 < dotProdIncidenceCard E G 1) ∧
    (∃ E G : Finset (Fin 2 → ZMod 3),
      E.Nonempty ∧ G.Nonempty ∧ dotProdIncidenceCard E G 1 = 0) := by
  refine ⟨⟨univ, univ, ?_, ?_⟩,
    ⟨{![0, 0]}, {![1, 0]}, singleton_nonempty _, singleton_nonempty _, ?_⟩⟩
  · norm_num [Fintype.card_fun, ZMod.card]
  · rw [dotProdIncidenceCard_def, Finset.card_pos]
    refine ⟨(![1, 0], ![1, 0]), ?_⟩
    rw [mem_dotProdIncidenceFinset_iff]
    exact ⟨mem_univ _, mem_univ _, by decide⟩
  · rw [dotProdIncidenceCard_def, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro p hp
    rw [mem_dotProdIncidenceFinset_iff, mem_singleton, mem_singleton] at hp
    rcases hp with ⟨h1, h2, hdot⟩
    rw [h1, h2] at hdot
    revert hdot; decide

/-- Concrete separation witness on `Fin 2 → ZMod 3`: the three-point set
`{![0, 0], ![1, 1], ![1, 0]}` satisfies `0 < orthQuadrupleCard Z < orthTripleCard Z`, because
`((![0, 0], ![1, 1]), ![1, 0])` is an orthogonal triple whose fourth point `![0, 1]` lies outside
the set. -/
theorem orthQuadrupleCard_lt_orthTripleCard_zmod_three :
    ∃ Z : Finset (Fin 2 → ZMod 3),
      0 < orthQuadrupleCard Z ∧ orthQuadrupleCard Z < orthTripleCard Z := by
  let Z : Finset (Fin 2 → ZMod 3) := {![0, 0], ![1, 1], ![1, 0]}
  refine ⟨Z, lt_of_lt_of_le
      (pow_pos (Finset.card_pos.mpr ⟨(![0, 0] : Fin 2 → ZMod 3), by simp [Z]⟩) 2)
      (card_sq_le_orthQuadrupleCard Z), ?_⟩
  rw [orthQuadrupleCard_eq_card_triples, orthTripleCard_def]
  refine Finset.card_lt_card (Finset.filter_ssubset.mpr ⟨((![0, 0], ![1, 1]), ![1, 0]), ?_, ?_⟩)
  · rw [mem_orthTripleFinset_iff]
    exact ⟨by simp [Z], by simp [Z], by simp [Z], by decide⟩
  · intro hmem
    rw [(by decide : (![0, 0] + ![1, 1] - ![1, 0] : Fin 2 → ZMod 3) = ![0, 1])] at hmem
    simp only [Z, mem_insert, mem_singleton] at hmem
    rcases hmem with h | h | h
    · exact (by decide : (![0, 1] : Fin 2 → ZMod 3) ≠ ![0, 0]) h
    · exact (by decide : (![0, 1] : Fin 2 → ZMod 3) ≠ ![1, 1]) h
    · exact (by decide : (![0, 1] : Fin 2 → ZMod 3) ≠ ![1, 0]) h

/-- Concrete separation witness on `Fin 2 → ZMod 3`: the four-point rectangle
`{![0, 0], ![1, 1], ![1, 0], ![0, 1]}` strictly exceeds the diagonal lower bound
`#Z ^ 2 < orthQuadrupleCard Z`. -/
theorem card_sq_lt_orthQuadrupleCard_zmod_three :
    ∃ Z : Finset (Fin 2 → ZMod 3), #Z ^ 2 < orthQuadrupleCard Z := by
  let Z : Finset (Fin 2 → ZMod 3) := {![0, 0], ![1, 1], ![1, 0], ![0, 1]}
  refine ⟨Z, ?_⟩
  rw [orthQuadrupleCard_def, sq, ← card_product]
  rw [← Finset.card_image_of_injective (Z ×ˢ Z)
    (f := fun vw : (Fin 2 → ZMod 3) × (Fin 2 → ZMod 3) ↦ (vw, vw))
    fun _ _ h ↦ (Prod.mk.inj h).1]
  refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩)
  · intro p hp
    rcases mem_image.mp hp with ⟨vw, hvw, rfl⟩
    rw [mem_product] at hvw
    simp [hvw.1, hvw.2]
  · intro heq
    have hmem : ((![0, 0], ![1, 1]), (![1, 0], ![0, 1])) ∈ orthQuadrupleFinset Z := by
      rw [mem_orthQuadrupleFinset_iff]
      exact ⟨by simp [Z], by simp [Z], by simp [Z], by simp [Z], by decide, by decide⟩
    rw [← heq, mem_image] at hmem
    rcases hmem with ⟨vw, _, hvw⟩
    exact (by decide : (![0, 0] : Fin 2 → ZMod 3) ≠ ![1, 0])
      ((congrArg (fun p ↦ p.1.1) hvw).symm.trans (congrArg (fun p ↦ p.2.1) hvw))

end Witnesses

end Finset
