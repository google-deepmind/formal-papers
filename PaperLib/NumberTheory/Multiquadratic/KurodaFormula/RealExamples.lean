module

public import PaperLib.NumberTheory.Multiquadratic.CompositumDiscriminant
public import PaperLib.NumberTheory.Multiquadratic.IntegralBasis.IndexFormula
public import PaperLib.NumberTheory.Multiquadratic.UnitIndex.Defs
public import Mathlib.NumberTheory.NumberField.ClassNumber
public import TauCeti.NumberTheory.Multiquadratic.Prime.Radicands
public import TauCeti.NumberTheory.NumberField.IntegralSqrt

import PaperLib.NumberTheory.Multiquadratic.KurodaFormula.Basic
import TauCeti.Algebra.Squarefree
import TauCeti.NumberTheory.NumberField.ClassNumber.RingEquiv
import TauCeti.NumberTheory.NumberField.ClassNumber.SmallDiscriminant
import TauCeti.NumberTheory.NumberField.Quadratic.RamifiedPrimesClassGroup
import TauCeti.RingTheory.Norm.Quadratic

/-!
# Worked Totally Real Biquadratic Evaluations of Kuroda's and Herglotz's Formulas

Small-discriminant quadratic class-number helpers and the complete worked totally real biquadratic
evaluation on $\mathbb{Q}(\sqrt{2}, \sqrt{3})$ (`BiquadraticSqrtTwoThree`):
$h(\mathbb{Q}(\sqrt{2})) = h(\mathbb{Q}(\sqrt{3})) = h(\mathbb{Q}(\sqrt{6})) = 1$,
$Q(\mathbb{Q}(\sqrt{2}, \sqrt{3})) = 4$, $h(\mathbb{Q}(\sqrt{2}, \sqrt{3})) = 1$, together with
the explicit units $\eta_1 = \frac{\sqrt{2} + \sqrt{6}}{2}$ and $\eta_2 = \sqrt{2} + \sqrt{3}$.

## Main declarations

- `adjoin_integralSqrt_eq_top`, `classNumber_adjoin_sq_eq_one_of_le_nine`,
  `classNumber_adjoin_lift_eq`.
- `classNumber_eq_one_of_sq_eq_six`, `classNumber_adjoin_sqrt_two`,
  `classNumber_adjoin_sqrt_three`, `classNumber_adjoin_sqrt_six`.
- `unitIndex_biquadraticSqrtTwoThree`, `classNumber_biquadraticSqrtTwoThree`,
  `isPrincipalIdealRing_biquadraticSqrtTwoThree`.
- `firstUnitBiquadraticSqrtTwoThree`, `firstUnitBiquadraticSqrtTwoThree_def`,
  `coe_firstUnitBiquadraticSqrtTwoThree`, `sq_coe_firstUnitBiquadraticSqrtTwoThree`.
- `secondUnitBiquadraticSqrtTwoThree`, `secondUnitBiquadraticSqrtTwoThree_def`,
  `coe_secondUnitBiquadraticSqrtTwoThree`, `sq_coe_secondUnitBiquadraticSqrtTwoThree`.
-/

public section

open IntermediateField Ideal Module NumberField NumberField.InfinitePlace
open scoped NumberField TauCeti.Multiquadratic

namespace TauCeti.Multiquadratic

/-! ### 1. Quadratic class-number and norm helpers -/

section QuadraticHelpers

/-- In a quadratic number field $F / \mathbb{Q}$ containing $r$ with $r^2 = d \in \mathbb{Z}$
non-square in $\mathbb{Q}$, the integral square root `NumberField.integralSqrt hr` generates $F$
as a $\mathbb{Q}$-algebra. -/
theorem adjoin_integralSqrt_eq_top {F : Type*} [Field F] [NumberField F]
    (hfin : finrank ℚ F = 2) {d : ℤ} {r : F} (hr : r ^ 2 = algebraMap ℤ F d)
    (hnsq : ¬ IsSquare ((d : ℤ) : ℚ)) :
    Algebra.adjoin ℚ {(NumberField.integralSqrt hr : F)} = ⊤ := by
  have hrQ : r ^ 2 = algebraMap ℚ F (d : ℚ) := by
    rw [hr, IsScalarTower.algebraMap_apply ℤ ℚ F]; simp
  have hadj : adjoin ℚ {r} = ⊤ := eq_of_le_of_finrank_eq le_top <| by
    rw [IntermediateField.finrank_top', hfin]
    exact TauCeti.IntermediateField.finrank_adjoin_simple_eq_two_of_not_isSquare hrQ hnsq
  rw [RingOfIntegers.coe_eq_algebraMap, NumberField.algebraMap_integralSqrt hr,
    ← adjoin_simple_toSubalgebra_of_isAlgebraic (Algebra.IsAlgebraic.isAlgebraic r), hadj]; rfl

/-- Any quadratic extension $\mathbb{Q}(x)$ with $x^2 = d \in \mathbb{Z}$ squarefree non-square and
$|D_d| \le 9$ has class number $1$. -/
theorem classNumber_adjoin_sq_eq_one_of_le_nine {L : Type*} [Field L] [CharZero L]
    {d : ℤ} {x : L} (hsf : Squarefree d) (hx : x ^ 2 = algebraMap ℚ L (d : ℚ))
    (hnsq : ¬ IsSquare ((d : ℤ) : ℚ)) (hle : (fundamentalDiscriminant d).natAbs ≤ 9) :
    let _ : NumberField ℚ⟮x⟯ := numberField_adjoin_of_sq_eq hx
    classNumber ℚ⟮x⟯ = 1 := by
  let _ : NumberField ℚ⟮x⟯ := numberField_adjoin_of_sq_eq hx
  exact classNumber_eq_one_iff.mpr <|
    TauCeti.NumberField.isPrincipalIdealRing_of_finrank_eq_two_of_natAbs_discr_le_nine
      (TauCeti.IntermediateField.finrank_adjoin_simple_eq_two_of_not_isSquare hx hnsq)
      (by rwa [discr_adjoin_sq_eq hsf hx hnsq])

private lemma classNumber_adjoin_sq_eq_one_of_pos_le_fifteen {L : Type*} [Field L] [CharZero L]
    {d : ℤ} {x : L} (hsf : Squarefree d) (hx : x ^ 2 = algebraMap ℚ L (d : ℚ))
    (hnsq : ¬ IsSquare ((d : ℤ) : ℚ)) (hpos : 0 < fundamentalDiscriminant d)
    (hle : (fundamentalDiscriminant d).natAbs ≤ 15) :
    let _ : NumberField ℚ⟮x⟯ := numberField_adjoin_of_sq_eq hx
    classNumber ℚ⟮x⟯ = 1 := by
  let _ : NumberField ℚ⟮x⟯ := numberField_adjoin_of_sq_eq hx
  have hfin := TauCeti.IntermediateField.finrank_adjoin_simple_eq_two_of_not_isSquare hx hnsq
  have hd := discr_adjoin_sq_eq hsf hx hnsq
  let _ : IsTotallyReal ℚ⟮x⟯ :=
    (discr_pos_iff_isTotallyReal_of_finrank_eq_two hfin).mp (hd.symm ▸ hpos)
  open TauCeti.NumberField in
  exact classNumber_eq_one_iff.mpr <|
    isPrincipalIdealRing_of_finrank_eq_two_of_nrComplexPlaces_eq_zero_of_natAbs_discr_le_fifteen
      hfin (IsTotallyReal.nrComplexPlaces_eq_zero ℚ⟮x⟯) (by rwa [hd])

/-- For $z \in K \subseteq L$ with $z^2 \in \mathbb{Q}$, the quadratic subfield $\mathbb{Q}(z)$
taken inside $K$ has the same class number as $\mathbb{Q}(z)$ taken inside $L$. -/
theorem classNumber_adjoin_lift_eq {L : Type*} [Field L] [CharZero L]
    {K : IntermediateField ℚ L} [NumberField K] {z : K} {r : ℚ}
    (hz : z ^ 2 = algebraMap ℚ K r) :
    let _ : NumberField ℚ⟮(z : L)⟯ :=
      numberField_adjoin_of_sq_eq (r := r) (by simpa using congrArg Subtype.val hz)
    classNumber ℚ⟮z⟯ = classNumber ℚ⟮(z : L)⟯ := by
  let _ : NumberField ℚ⟮(z : L)⟯ :=
    numberField_adjoin_of_sq_eq (r := r) (by simpa using congrArg Subtype.val hz)
  have hlift : IntermediateField.lift ℚ⟮z⟯ = ℚ⟮(z : L)⟯ := by rw [lift_adjoin_simple]
  exact ((liftAlgEquiv ℚ⟮z⟯).trans (equivOfEq hlift)).toRingEquiv.classNumber_eq

/-- **Class number one of $\mathbb{Q}(\sqrt{6})$:** any quadratic number field containing a square
root of $6$ has class number $1$. -/
theorem classNumber_eq_one_of_sq_eq_six {F : Type*} [Field F] [NumberField F]
    (hfin : finrank ℚ F = 2) {r : F} (hr : r ^ 2 = 6) : classNumber F = 1 := by
  classical
  have hrZ : r ^ 2 = algebraMap ℤ F 6 := by simp [hr]
  let θ : 𝓞 F := NumberField.integralSqrt hrZ
  have hsf6 : Squarefree (6 : ℤ) := (show (6 : ℤ) = 2 * 3 by norm_num) ▸ squarefree_mul_iff.mpr
    ⟨(Int.isCoprime_iff_gcd_eq_one.mpr (by decide)).isRelPrime,
      Int.prime_two.squarefree, Int.prime_three.squarefree⟩
  have hnsq6 : ¬ IsSquare ((6 : ℤ) : ℚ) :=
    hsf6.isSquare_intCast_rat_iff_eq_one.not.mpr (by decide)
  have hdisc : NumberField.discr F = 24 := by
    simpa using NumberField.discr_eq_four_mul_of_mod_four_ne_one
      (NumberField.minpoly_integralSqrt hrZ hnsq6)
      (adjoin_integralSqrt_eq_top hfin hrZ hnsq6) hsf6 (by omega)
  let _ : IsTotallyReal F := (discr_pos_iff_isTotallyReal_of_finrank_eq_two hfin).mp (by omega)
  have hram : 2 ∈ ramifiedPrimes F := by
    rw [mem_ramifiedPrimes_iff_dvd_discr (K := F) Nat.prime_two, hdisc]; norm_num
  have hM : (4 / Real.pi) ^ nrComplexPlaces F *
      ((finrank ℚ F).factorial / (finrank ℚ F) ^ (finrank ℚ F) *
        Real.sqrt |(NumberField.discr F : ℝ)|) < 3 := by
    rw [IsTotallyReal.nrComplexPlaces_eq_zero, hfin, hdisc]; norm_num [Nat.factorial]
    rw [show (1 / 2 : ℝ) * Real.sqrt 24 < 3 ↔ Real.sqrt 24 < 6 by
      constructor <;> intro h <;> linarith, Real.sqrt_lt' (by norm_num)]; norm_num
  let _ : (span {(2 : ℤ)} : Ideal ℤ).IsPrime :=
    (Ideal.span_singleton_prime (by norm_num)).mpr (Int.prime_iff_natAbs_prime.mpr Nat.prime_two)
  obtain ⟨⟨P, hPprime, hPover⟩⟩ :=
    (inferInstance : Nonempty ((span {(2 : ℤ)} : Ideal ℤ).primesOver (𝓞 F)))
  let _ := hPprime; let _ := hPover
  have hnorm_α : (Algebra.norm ℤ (2 + θ : 𝓞 F)).natAbs = 2 := by
    have : Algebra.IsQuadraticExtension ℚ F := ⟨hfin⟩
    have hrQ : r ^ 2 = algebraMap ℚ F (6 : ℚ) := by simp [hr]
    have hr_notMem : r ∉ Set.range (algebraMap ℚ F) := fun ⟨q, hq⟩ ↦
      hnsq6 ⟨q, FaithfulSMul.algebraMap_injective ℚ F (by rw [map_mul, hq, ← sq, hrQ]; simp)⟩
    have hcoe : ((2 + θ : 𝓞 F) : F) = algebraMap ℚ F 2 + algebraMap ℚ F 1 * r := by
      rw [RingOfIntegers.coe_eq_algebraMap, map_add, map_ofNat,
        NumberField.algebraMap_integralSqrt]; simp
    have hnormQ : Algebra.norm ℚ ((2 + θ : 𝓞 F) : F) = -2 := by
      rw [hcoe, Algebra.IsQuadraticExtension.norm_algebraMap_add_algebraMap_mul_of_sq_eq
        hr_notMem hrQ 1 2]
      norm_num
    have hZ : Algebra.norm ℤ (2 + θ : 𝓞 F) = -2 := by
      exact_mod_cast (Algebra.coe_norm_int (2 + θ : 𝓞 F)).trans hnormQ
    rw [hZ]; rfl
  have hspanP : span ({2 + θ} : Set (𝓞 F)) = P :=
    TauCeti.NumberField.eq_of_absNorm_eq_of_mem_ramifiedPrimes hfin hram P _
      ((Ideal.absNorm_span_singleton (2 + θ)).trans hnorm_α)
  rw [NumberField.classNumber, Fintype.card_eq_one_iff]; refine ⟨1, fun C ↦ ?_⟩
  open TauCeti.NumberField in
  exact (class_eq_one_or_eq_classGroupMk0_primeAboveTwo_of_minkowskiBound_lt_three
    hfin hram hM P C).elim id fun hC ↦
    hC.trans ((ClassGroup.mk0_eq_one_iff _).mpr ⟨2 + θ, hspanP.symm⟩)

end QuadraticHelpers

/-! ### 2. Worked totally real biquadratic evaluation on $\mathbb{Q}(\sqrt{2}, \sqrt{3})$
( (c)(i)) -/

section BiquadraticSqrtTwoThreeExamples

/-- The real quadratic field $\mathbb{Q}(\sqrt{2}) \subseteq \mathbb{R}$ has class number $1$. -/
theorem classNumber_adjoin_sqrt_two :
    let _ : NumberField ℚ⟮Real.sqrt 2⟯ := numberField_adjoin_of_sq_eq (sq_sqrt_natCast 2)
    classNumber ℚ⟮Real.sqrt 2⟯ = 1 :=
  classNumber_adjoin_sq_eq_one_of_le_nine Int.prime_two.squarefree (sq_sqrt_natCast 2)
    (Rat.isSquare_intCast_iff.not.mpr Int.prime_two.not_isSquare)
    (by rw [fundamentalDiscriminant_of_mod_four_ne_one (by omega)]; omega)

/-- The real quadratic field $\mathbb{Q}(\sqrt{3}) \subseteq \mathbb{R}$ has class number $1$. -/
theorem classNumber_adjoin_sqrt_three :
    let _ : NumberField ℚ⟮Real.sqrt 3⟯ := numberField_adjoin_of_sq_eq (sq_sqrt_natCast 3)
    classNumber ℚ⟮Real.sqrt 3⟯ = 1 :=
  classNumber_adjoin_sq_eq_one_of_pos_le_fifteen Int.prime_three.squarefree (sq_sqrt_natCast 3)
    (Rat.isSquare_intCast_iff.not.mpr Int.prime_three.not_isSquare)
    (by rw [fundamentalDiscriminant_of_mod_four_ne_one (by omega)]; omega)
    (by rw [fundamentalDiscriminant_of_mod_four_ne_one (by omega)]; omega)

/-- The real quadratic field $\mathbb{Q}(\sqrt{6}) \subseteq \mathbb{R}$ has class number $1$. -/
theorem classNumber_adjoin_sqrt_six :
    let _ : NumberField ℚ⟮Real.sqrt 6⟯ := numberField_adjoin_of_sq_eq (sq_sqrt_natCast 6)
    classNumber ℚ⟮Real.sqrt 6⟯ = 1 := by
  have hx : Real.sqrt 6 ^ 2 = algebraMap ℚ ℝ ((6 : ℤ) : ℚ) := sq_sqrt_natCast 6
  have hnsq6 : ¬ IsSquare ((6 : ℤ) : ℚ) := by
    have h := not_isSquare_prod_primes_of_injective (![2, 3] : Fin 2 → ℕ) (by decide) (by decide)
      {0, 1} (by simp)
    rw [Finset.prod_pair (by decide)] at h; norm_num at h ⊢; exact h
  let _ : NumberField ℚ⟮Real.sqrt 6⟯ := numberField_adjoin_of_sq_eq hx
  exact classNumber_eq_one_of_sq_eq_six
    (TauCeti.IntermediateField.finrank_adjoin_simple_eq_two_of_not_isSquare hx hnsq6)
    (r := (⟨Real.sqrt 6, mem_adjoin_simple_self ℚ (Real.sqrt 6)⟩ : ℚ⟮Real.sqrt 6⟯))
    (Subtype.ext (Real.sq_sqrt (by norm_num)))

private lemma biquadraticSqrtTwoThree_herglotz_eval :
    unitIndex BiquadraticSqrtTwoThree = 4 ∧ classNumber BiquadraticSqrtTwoThree = 1 := by
  let x : BiquadraticSqrtTwoThree := ⟨Real.sqrt 2, subset_adjoin ℚ _ (by simp)⟩
  let y : BiquadraticSqrtTwoThree := ⟨Real.sqrt 3, subset_adjoin ℚ _ (by simp)⟩
  have hx : x ^ 2 = algebraMap ℚ _ 2 := Subtype.ext (Real.sq_sqrt (by norm_num))
  have hy : y ^ 2 = algebraMap ℚ _ 3 := Subtype.ext (Real.sq_sqrt (by norm_num))
  have ha : ¬ IsSquare (2 : ℚ) := by
    simpa using Rat.isSquare_intCast_iff.not.mpr Int.prime_two.not_isSquare
  have hb : ¬ IsSquare (3 : ℚ) := by
    simpa using Rat.isSquare_intCast_iff.not.mpr Int.prime_three.not_isSquare
  have hnsq6 : ¬ IsSquare (6 : ℚ) := by
    have h := not_isSquare_prod_primes_of_injective (![2, 3] : Fin 2 → ℕ) (by decide) (by decide)
      {0, 1} (by simp)
    rw [Finset.prod_pair (by decide)] at h; norm_num at h ⊢; exact h
  have hab : ¬ IsSquare ((2 : ℚ) * 3) := by
    rw [show (2 : ℚ) * 3 = 6 by norm_num]; exact hnsq6
  let _ : IsTotallyReal BiquadraticSqrtTwoThree := ⟨fun w ↦ by
    rw [InfinitePlace.isReal_iff, ComplexEmbedding.isReal_iff]
    obtain ⟨σ, hσ⟩ := NumberField.ComplexEmbedding.exists_comp_symm_eq_of_comp_eq (k := ℚ)
      (Complex.ofRealHom.comp (adjoin ℚ ({Real.sqrt 2, Real.sqrt 3} : Set ℝ)).val.toRingHom)
      w.embedding (by ext; simp)
    rw [← hσ]; ext z; simp⟩
  have htop : ℚ⟮x, y⟯ = ⊤ := eq_top_iff.mpr fun ⟨z, hz⟩ _ ↦ by
    obtain ⟨u, hu_mem, hu_eq⟩ := (IntermediateField.mem_map _).mp
      (show z ∈ (ℚ⟮x, y⟯).map (adjoin ℚ ({Real.sqrt 2, Real.sqrt 3} : Set ℝ)).val by
        rw [adjoin_map, show (adjoin ℚ ({Real.sqrt 2, Real.sqrt 3} : Set ℝ)).val '' ({x, y} : Set _)
          = {Real.sqrt 2, Real.sqrt 3} by ext w; simp [x, y]]; exact hz)
    exact (Subtype.ext hu_eq : u = ⟨z, hz⟩) ▸ hu_mem
  obtain ⟨hQ_mem, hherg⟩ := herglotz_classNumber_biquadratic_of_isTotallyReal hx hy ha hb hab htop
  have hxy : (x * y) ^ 2 = algebraMap ℚ BiquadraticSqrtTwoThree 6 := by
    rw [mul_pow, hx, hy, ← map_mul]; norm_num
  have hh3 : classNumber ℚ⟮x * y⟯ = 1 := classNumber_eq_one_of_sq_eq_six
    (TauCeti.IntermediateField.finrank_adjoin_simple_eq_two_of_not_isSquare hxy hnsq6)
    (r := (⟨x * y, mem_adjoin_simple_self ℚ (x * y)⟩ : ℚ⟮x * y⟯))
    (Subtype.ext (by change (x * y) ^ 2 = 6; simpa using hxy))
  rw [(classNumber_adjoin_lift_eq hx).trans classNumber_adjoin_sqrt_two,
    (classNumber_adjoin_lift_eq hy).trans classNumber_adjoin_sqrt_three, hh3,
    mul_one, mul_one, mul_one] at hherg
  have hpos := classNumber_pos BiquadraticSqrtTwoThree
  simp only [Finset.mem_insert, Finset.mem_singleton] at hQ_mem; omega

/-- **Worked example ( (c)(i)): $Q(\mathbb{Q}(\sqrt{2},
\sqrt{3})) = 4$.** -/
theorem unitIndex_biquadraticSqrtTwoThree : unitIndex BiquadraticSqrtTwoThree = 4 :=
  biquadraticSqrtTwoThree_herglotz_eval.1

/-- **Worked example ( (c)(i)): $h(\mathbb{Q}(\sqrt{2},
\sqrt{3})) = 1$.** -/
theorem classNumber_biquadraticSqrtTwoThree : classNumber BiquadraticSqrtTwoThree = 1 :=
  biquadraticSqrtTwoThree_herglotz_eval.2

/-- $\mathcal{O}_{\mathbb{Q}(\sqrt{2}, \sqrt{3})}$ is a principal ideal domain. -/
theorem isPrincipalIdealRing_biquadraticSqrtTwoThree :
    IsPrincipalIdealRing (𝓞 BiquadraticSqrtTwoThree) :=
  classNumber_eq_one_iff.mp classNumber_biquadraticSqrtTwoThree

private lemma sq_half_sqrt_two_add_sqrt_six :
    ((Real.sqrt 2 + Real.sqrt 6) / 2) ^ 2 = 2 + Real.sqrt 3 := by
  rw [show Real.sqrt 6 = Real.sqrt 2 * Real.sqrt 3 by rw [← Real.sqrt_mul (by norm_num)]; norm_num]
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  linear_combination (1 / 4 : ℝ) * (1 + Real.sqrt 3) ^ 2 * h2 + (1 / 2 : ℝ) * h3

/-- The explicit unit $\eta_1 = \frac{\sqrt{2} + \sqrt{6}}{2} \in
\mathcal{O}_{\mathbb{Q}(\sqrt{2}, \sqrt{3})}^\times$, whose square is $2 + \sqrt{3}$. -/
@[expose] noncomputable def firstUnitBiquadraticSqrtTwoThree : (𝓞 BiquadraticSqrtTwoThree)ˣ :=
  Units.mkOfMulEqOne halfSqrtTwoAddSqrtSix
    (4 * halfSqrtTwoAddSqrtSix - halfSqrtTwoAddSqrtSix ^ 3) <|
      RingOfIntegers.ext <| Subtype.ext <| by
      change ((Real.sqrt 2 + Real.sqrt 6) / 2) *
        (4 * ((Real.sqrt 2 + Real.sqrt 6) / 2) - ((Real.sqrt 2 + Real.sqrt 6) / 2) ^ 3) = 1
      have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
      linear_combination -(((Real.sqrt 2 + Real.sqrt 6) / 2) ^ 2 - 2 + Real.sqrt 3) *
        sq_half_sqrt_two_add_sqrt_six - h3

/-- Ring-of-integers coercion of `firstUnitBiquadraticSqrtTwoThree`. -/
theorem firstUnitBiquadraticSqrtTwoThree_def :
    (firstUnitBiquadraticSqrtTwoThree : 𝓞 BiquadraticSqrtTwoThree) = halfSqrtTwoAddSqrtSix := rfl

/-- Real coercion of `firstUnitBiquadraticSqrtTwoThree`. -/
@[simp, grind =] theorem coe_firstUnitBiquadraticSqrtTwoThree :
    ((firstUnitBiquadraticSqrtTwoThree : BiquadraticSqrtTwoThree) : ℝ) =
      (Real.sqrt 2 + Real.sqrt 6) / 2 := rfl

/-- The square of $\eta_1 = \frac{\sqrt{2} + \sqrt{6}}{2}$ equals $2 + \sqrt{3}$. -/
theorem sq_coe_firstUnitBiquadraticSqrtTwoThree :
    (((firstUnitBiquadraticSqrtTwoThree ^ 2 : (𝓞 BiquadraticSqrtTwoThree)ˣ) :
      BiquadraticSqrtTwoThree) : ℝ) = 2 + Real.sqrt 3 :=
  sq_half_sqrt_two_add_sqrt_six

/-- The explicit unit $\eta_2 = \sqrt{2} + \sqrt{3} \in \mathcal{O}_{\mathbb{Q}(\sqrt{2},
\sqrt{3})}^\times$, whose square is $5 + 2\sqrt{6}$. -/
@[expose] noncomputable def secondUnitBiquadraticSqrtTwoThree : (𝓞 BiquadraticSqrtTwoThree)ˣ :=
  let r2 : BiquadraticSqrtTwoThree := ⟨Real.sqrt 2, subset_adjoin ℚ _ (by simp)⟩
  let r3 : BiquadraticSqrtTwoThree := ⟨Real.sqrt 3, subset_adjoin ℚ _ (by simp)⟩
  let θ2 := NumberField.integralSqrt (x := r2) (d := 2) (Subtype.ext (Real.sq_sqrt (by norm_num)))
  let θ3 := NumberField.integralSqrt (x := r3) (d := 3) (Subtype.ext (Real.sq_sqrt (by norm_num)))
  Units.mkOfMulEqOne (θ2 + θ3) (θ3 - θ2) <| RingOfIntegers.ext <| by
    push_cast
    simp only [θ2, θ3, RingOfIntegers.coe_eq_algebraMap, NumberField.algebraMap_integralSqrt]
    apply Subtype.ext; change (Real.sqrt 2 + Real.sqrt 3) * (Real.sqrt 3 - Real.sqrt 2) = 1
    linear_combination Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3) -
      Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)

/-- Ring-of-integers coercion of `secondUnitBiquadraticSqrtTwoThree`. -/
theorem secondUnitBiquadraticSqrtTwoThree_def :
    (secondUnitBiquadraticSqrtTwoThree : 𝓞 BiquadraticSqrtTwoThree) =
      NumberField.integralSqrt (x := (⟨Real.sqrt 2, subset_adjoin ℚ _ (by simp)⟩ :
        BiquadraticSqrtTwoThree)) (d := 2) (Subtype.ext (Real.sq_sqrt (by norm_num))) +
      NumberField.integralSqrt (x := (⟨Real.sqrt 3, subset_adjoin ℚ _ (by simp)⟩ :
        BiquadraticSqrtTwoThree)) (d := 3) (Subtype.ext (Real.sq_sqrt (by norm_num))) := rfl

/-- Real coercion of `secondUnitBiquadraticSqrtTwoThree`. -/
@[simp, grind =] theorem coe_secondUnitBiquadraticSqrtTwoThree :
    ((secondUnitBiquadraticSqrtTwoThree : BiquadraticSqrtTwoThree) : ℝ) =
      Real.sqrt 2 + Real.sqrt 3 := by
  change (((secondUnitBiquadraticSqrtTwoThree : 𝓞 BiquadraticSqrtTwoThree) :
    BiquadraticSqrtTwoThree) : ℝ) = _
  rw [secondUnitBiquadraticSqrtTwoThree_def]; push_cast
  simp only [RingOfIntegers.coe_eq_algebraMap, NumberField.algebraMap_integralSqrt]

/-- The square of $\eta_2 = \sqrt{2} + \sqrt{3}$ equals $5 + 2\sqrt{6}$. -/
theorem sq_coe_secondUnitBiquadraticSqrtTwoThree :
    (((secondUnitBiquadraticSqrtTwoThree ^ 2 : (𝓞 BiquadraticSqrtTwoThree)ˣ) :
      BiquadraticSqrtTwoThree) : ℝ) = 5 + 2 * Real.sqrt 6 := by
  change ((secondUnitBiquadraticSqrtTwoThree : BiquadraticSqrtTwoThree) : ℝ) ^ 2 = _
  rw [coe_secondUnitBiquadraticSqrtTwoThree,
    show Real.sqrt 6 = Real.sqrt 2 * Real.sqrt 3 by rw [← Real.sqrt_mul (by norm_num)]; norm_num]
  linear_combination Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2) +
    Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)

end BiquadraticSqrtTwoThreeExamples

end TauCeti.Multiquadratic

end
