module

public import PaperLib.NumberTheory.PartialDedekindZeta.Defs
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Basic.Real.Sign
public import Mathlib.NumberTheory.ArithmeticFunction.Misc
public import TauCeti.NumberTheory.NumberField.Quadratic.Model

import Mathlib.Algebra.Group.Subgroup.Pointwise
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.NumberTheory.FundamentalDiscriminant
import Mathlib.NumberTheory.NumberField.Discriminant.Basic
import Mathlib.NumberTheory.NumberField.QuadraticField.Basic
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Topology.Algebra.InfiniteSum.Order
import PaperLib.NumberTheory.ZetaValue.PartialZetaShintani
import PaperLib.NumberTheory.ZetaValue.ReducedFormZeta
import PaperLib.NumberTheory.ZetaValue.ShintaniConeSeries
import TauCeti.NumberTheory.ArithmeticDirichletSeries.Estimates
import TauCeti.NumberTheory.ArithmeticDirichletSeries.Trivial
import TauCeti.NumberTheory.LFunctions.DedekindZeta.Quadratic
import TauCeti.NumberTheory.NumberField.InfinitePlace.Basic
import TauCeti.NumberTheory.NumberField.Quadratic.DedekindZeta
import TauCeti.NumberTheory.NumberField.Quadratic.Norm
import TauCeti.NumberTheory.NumberField.Units.Dirichlet
import TauCeti.NumberTheory.NumberField.Units.Regulator.Basic
import TauCeti.NumberTheory.NumberField.WorkedExamples.Sqrt2.Ramification
import TauCeti.NumberTheory.NumberField.WorkedExamples.Sqrt2.Units

/-!
# Lang's Partial Zeta Formula and the Siegel–Zagier Formula at $s = -1$

This module defines H. Lang's rational partial-zeta expression `NumberField.langPartialZetaFormula`
and the Siegel–Zagier divisor sum `NumberField.siegelZagierZetaFormula` for real quadratic number
fields at $s = -1$, proves their unconditional symmetries, $\mathbb{Q}(\sqrt{2})$ evaluation, and
normalization-sharpness counterexample under standard Lean axioms, proves the Siegel–Zagier
divisor-sum formula `NumberField.dedekindZetaC_neg_one_eq_siegel_zagier` and its rational,
class-sum, and even-discriminant consequences directly under standard Lean axioms via Zagier's
reduced-form Shintani cone zeta decomposition, and proves H. Lang's (1968) partial zeta theorem
`NumberField.partialDedekindZetaC_neg_one_eq_lang` and its direct-class, rationality, and
class-number-one consequences unconditionally under standard Lean axioms via unimodular Shintani
cone cycles and the weight-$4$ $\mathrm{GL}_2(\mathbb{Z})$ Eisenstein $1$-cocycle.

## Main declarations

- `NumberField.realSignRat`, `NumberField.realSignRat_def`, `NumberField.realSignRat_of_pos`,
  `NumberField.realSignRat_of_neg`, `NumberField.realSignRat_zero`, `NumberField.realSignRat_neg`,
  `NumberField.cast_realSignRat`: rational sign function on $\mathbb{R}$.
- `NumberField.langPartialZetaFormula`, `NumberField.langPartialZetaFormula_def`,
  `NumberField.siegelZagierZetaFormula`, `NumberField.siegelZagierZetaFormula_def`,
  `NumberField.siegelZagierZetaFormula_eq_sum_Icc`, `NumberField.siegelZagierZetaFormula_four_mul`,
  `NumberField.siegelZagierZetaFormula_four_mul_eq_sum_Icc`: Lang's partial zeta invariant
  $\mathcal{L}_K(\iota, \varepsilon, \mathfrak{a}, b) \in \mathbb{Q}$ and Siegel–Zagier's divisor
  sum $\mathcal{Z}(D) \in \mathbb{Q}$ with bounded `Finset.Icc` and $D = 4d$ reductions.
- `NumberField.langPartialZetaFormula_neg_unit`, `NumberField.langPartialZetaFormula_inv_unit`,
  `NumberField.siegelZagierZetaFormula_eight`,
  `NumberField.sqrtTwoRealEmbedding`, `NumberField.sqrtTwoRealEmbedding_apply`,
  `NumberField.sqrtTwoFundUnit`, `NumberField.sqrtTwoUnitIdealBasis`,
  `NumberField.closure_sqrtTwoFundUnit_sup_torsion_eq_top`,
  `NumberField.one_lt_abs_sqrtTwoRealEmbedding_sqrtTwoFundUnit`,
  `NumberField.langPartialZetaFormula_sqrt_two_eq_one_div_twelve`,
  `NumberField.not_forall_eq_langPartialZetaFormula_without_abs_gt_one`: torsion-sign invariance,
  unit-inversion antisymmetry, $D = 8$ ($\mathbb{Q}(\sqrt{2})$) witness and agreement $\mathcal{L} =
  \mathcal{Z}(8) = 1/12$, and sharpness of $|\iota(\varepsilon)| > 1$, all proved under standard
  Lean axioms.
- `NumberField.partialDedekindZetaC_neg_one_eq_lang`: Lang's real quadratic partial zeta formula
  $\zeta_K(-1, A) = \mathcal{L}_K(\iota, \varepsilon, \mathfrak{a}, b)$, proved under standard Lean
  axioms.
- `NumberField.partialDedekindZetaC_neg_one_of_mk0_eq`,
  `NumberField.exists_rat_partialDedekindZetaC_neg_one`: direct-class formula for
  $\mathfrak{a} \in A$ and rationality $\zeta_K(-1, A) \in \mathbb{Q}$.
- `NumberField.dedekindZetaC_neg_one_eq_siegel_zagier`,
  `NumberField.dedekindZetaC_neg_one_eq_siegelZagierZetaFormula`,
  `NumberField.sum_partialDedekindZetaC_neg_one_eq_siegel_zagier`,
  `NumberField.dedekindZetaC_neg_one_of_discr_eq_four_mul`: Siegel–Zagier divisor-sum formula
  $\zeta_K(-1) = \mathcal{Z}(D)$ and its rational, class-group summation, and $D = 4d$
  specializations, proved under standard Lean axioms.
- `NumberField.langPartialZetaFormula_eq_siegelZagierZetaFormula_of_subsingleton`: class-number-one
  equality $\mathcal{L}_K = \mathcal{Z}(D)$.

## References

* H. Lang, *Über eine Gattung elementar-arithmetischer Klasseninvarianten reell-quadratischer
  Zahlkörper*, Journal für die reine und angewandte Mathematik **233** (1968), 123–175,
  DOI: `10.1515/crll.1968.233.123`.
* C. L. Siegel, *Berechnung von Zetafunktionen an ganzzahligen Stellen*, Nachr. Akad. Wiss.
  Göttingen Math.-Phys. Kl. II **10** (1969), 87–102; reprinted in *Gesammelte Abhandlungen*,
  Vol. IV, Springer, Berlin, 1979, pp. 82–97, DOI: `10.1007/978-3-642-61867-3_7`.
* H. Cohen, *Sums involving the values at negative integers of $L$-functions of quadratic
  characters*, Mathematische Annalen **217** (1975), 271–285, DOI: `10.1007/bf01436180`.
* D. Zagier, *A Kronecker limit formula for real quadratic fields*, Mathematische Annalen
  **213** (1975), 153–184, DOI: `10.1007/bf01343950`.
* D. Zagier, *On the values at negative integers of the zeta-function of a real quadratic field*,
  L'Enseignement Mathématique (2) **22** (1976), 55–95, DOI: `10.5169/seals-48175`,
  zbMATH: `0334.12021`.
* T. Shintani, *On evaluation of zeta functions of totally real algebraic number fields at
  non-positive integers*, J. Fac. Sci. Univ. Tokyo Sect. IA Math. **23** (1976), 393–417,
  DOI: `10.15083/00039702`, zbMATH: `0349.12007`.
* D. Zagier, *Zetafunktionen und quadratische Körper: Eine Einführung in die höhere Zahlentheorie*,
  Hochschultext, Springer-Verlag, Berlin–Heidelberg–New York, 1981,
  DOI: `10.1007/978-3-642-61829-1`, ISBN: `978-3-540-10603-6`.
* Kalyan Chakraborty, Azizul Hoque, *Fields with small class group in the family
  $\mathbb{Q}(\sqrt{9m^2+2m})$*, arXiv:2504.02319 (2025) (source licensed under CC BY 4.0).
-/

public section

open scoped nonZeroDivisors NumberField

namespace NumberField

/-! ### 1. Rational Sign, Lang's Expression, and the Siegel–Zagier Sum -/

section Definitions

/-- Rational sign function $\mathbb{R} \to \mathbb{Q}$ taking value $1$ on $(0, \infty)$, $-1$ on
$(-\infty, 0)$, and $0$ at $0$. -/
@[expose] noncomputable def realSignRat (x : ℝ) : ℚ :=
  if 0 < x then 1 else if x < 0 then -1 else 0

/-- Definitional unfolding of `NumberField.realSignRat`. -/
theorem realSignRat_def (x : ℝ) :
    realSignRat x = if 0 < x then 1 else if x < 0 then -1 else 0 := rfl

/-- On strictly positive reals, `NumberField.realSignRat` equals `1`. -/
@[simp, grind =]
theorem realSignRat_of_pos {x : ℝ} (hx : 0 < x) : realSignRat x = 1 := by
  rw [realSignRat_def]; split_ifs; linarith

/-- On strictly negative reals, `NumberField.realSignRat` equals `-1`. -/
@[simp, grind =]
theorem realSignRat_of_neg {x : ℝ} (hx : x < 0) : realSignRat x = -1 := by
  rw [realSignRat_def]; split_ifs <;> linarith

/-- At zero, `NumberField.realSignRat` equals `0`. -/
@[simp, grind =]
theorem realSignRat_zero : realSignRat 0 = 0 := by
  rw [realSignRat_def]; split_ifs <;> first | rfl | linarith

/-- Oddness of `NumberField.realSignRat`: `realSignRat (-x) = -realSignRat x`. -/
@[simp, grind =]
theorem realSignRat_neg (x : ℝ) : realSignRat (-x) = -realSignRat x := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · rw [realSignRat_of_neg hx, realSignRat_of_pos (neg_pos.mpr hx)]; norm_num
  · simp
  · rw [realSignRat_of_pos hx, realSignRat_of_neg (neg_lt_zero.mpr hx)]

/-- Coercing `NumberField.realSignRat x` to `ℝ` recovers `Real.sign x`. -/
@[simp, grind =]
theorem cast_realSignRat (x : ℝ) : (realSignRat x : ℝ) = Real.sign x := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · rw [realSignRat_of_neg hx, Real.sign_of_neg hx]; norm_num
  · simp
  · rw [realSignRat_of_pos hx, Real.sign_of_pos hx]; norm_num

/-- Lang's rational expression $\mathcal{L}_K(\iota, \varepsilon, \mathfrak{a}, b) \in \mathbb{Q}$
for the partial Dedekind zeta value $\zeta_K(-1, [\mathfrak{a}]^{-1})$ of a real quadratic field
$K$ with real embedding $\iota : K \hookrightarrow \mathbb{R}$, fundamental unit
$\varepsilon \in \mathcal{O}_K^\times$, nonzero integral ideal $\mathfrak{a}$, and ordered
$\mathbb{Z}$-basis $b = (r_1, r_2)$ of $\mathfrak{a}$. -/
@[expose] noncomputable def langPartialZetaFormula (K : Type*) [Field K] [NumberField K]
    (ι : K →+* ℝ) (ε : (𝓞 K)ˣ) (𝔞 : (Ideal (𝓞 K))⁰)
    (b : Module.Basis (Fin 2) ℤ (𝔞 : Ideal (𝓞 K))) : ℚ :=
  let M := unitBasisMatrix b (ε : 𝓞 K)
  let a := M 0 0
  let c := M 1 0
  let d := M 1 1
  (realSignRat (ι (quadraticBasisDelta K b)) *
      Algebra.norm ℚ ((((b 1 : (𝔞 : Ideal (𝓞 K))) : 𝓞 K) : K)) /
      (360 * (Ideal.absNorm (𝔞 : Ideal (𝓞 K)) : ℚ) * (c : ℚ) ^ 3)) *
    (((a : ℚ) + (d : ℚ)) ^ 3 - 6 * ((a : ℚ) + (d : ℚ)) * (Algebra.norm ℤ (ε : 𝓞 K) : ℚ) -
      240 * (c : ℚ) ^ 3 * (c.sign : ℚ) * GaussSum.apostolCarlitzDedekindSum 1 3 a c +
      180 * (a : ℚ) * (c : ℚ) ^ 3 * (c.sign : ℚ) * GaussSum.apostolCarlitzDedekindSum 2 2 a c -
      240 * (c : ℚ) ^ 3 * (c.sign : ℚ) * GaussSum.apostolCarlitzDedekindSum 1 3 d c +
      180 * (d : ℚ) * (c : ℚ) ^ 3 * (c.sign : ℚ) * GaussSum.apostolCarlitzDedekindSum 2 2 d c)

/-- Definitional unfolding of `NumberField.langPartialZetaFormula`. -/
theorem langPartialZetaFormula_def (K : Type*) [Field K] [NumberField K]
    (ι : K →+* ℝ) (ε : (𝓞 K)ˣ) (𝔞 : (Ideal (𝓞 K))⁰)
    (b : Module.Basis (Fin 2) ℤ (𝔞 : Ideal (𝓞 K))) :
    langPartialZetaFormula K ι ε 𝔞 b =
      (realSignRat (ι (quadraticBasisDelta K b)) *
          Algebra.norm ℚ ((((b 1 : (𝔞 : Ideal (𝓞 K))) : 𝓞 K) : K)) /
          (360 * (Ideal.absNorm (𝔞 : Ideal (𝓞 K)) : ℚ) *
            (unitBasisMatrix b (ε : 𝓞 K) 1 0 : ℚ) ^ 3)) *
        (((unitBasisMatrix b (ε : 𝓞 K) 0 0 : ℚ) + (unitBasisMatrix b (ε : 𝓞 K) 1 1 : ℚ)) ^ 3 -
          6 * ((unitBasisMatrix b (ε : 𝓞 K) 0 0 : ℚ) + (unitBasisMatrix b (ε : 𝓞 K) 1 1 : ℚ)) *
            (Algebra.norm ℤ (ε : 𝓞 K) : ℚ) -
          240 * (unitBasisMatrix b (ε : 𝓞 K) 1 0 : ℚ) ^ 3 *
            ((unitBasisMatrix b (ε : 𝓞 K) 1 0).sign : ℚ) *
            GaussSum.apostolCarlitzDedekindSum 1 3
              (unitBasisMatrix b (ε : 𝓞 K) 0 0) (unitBasisMatrix b (ε : 𝓞 K) 1 0) +
          180 * (unitBasisMatrix b (ε : 𝓞 K) 0 0 : ℚ) *
            (unitBasisMatrix b (ε : 𝓞 K) 1 0 : ℚ) ^ 3 *
            ((unitBasisMatrix b (ε : 𝓞 K) 1 0).sign : ℚ) *
            GaussSum.apostolCarlitzDedekindSum 2 2
              (unitBasisMatrix b (ε : 𝓞 K) 0 0) (unitBasisMatrix b (ε : 𝓞 K) 1 0) -
          240 * (unitBasisMatrix b (ε : 𝓞 K) 1 0 : ℚ) ^ 3 *
            ((unitBasisMatrix b (ε : 𝓞 K) 1 0).sign : ℚ) *
            GaussSum.apostolCarlitzDedekindSum 1 3
              (unitBasisMatrix b (ε : 𝓞 K) 1 1) (unitBasisMatrix b (ε : 𝓞 K) 1 0) +
          180 * (unitBasisMatrix b (ε : 𝓞 K) 1 1 : ℚ) *
            (unitBasisMatrix b (ε : 𝓞 K) 1 0 : ℚ) ^ 3 *
            ((unitBasisMatrix b (ε : 𝓞 K) 1 0).sign : ℚ) *
            GaussSum.apostolCarlitzDedekindSum 2 2
              (unitBasisMatrix b (ε : 𝓞 K) 1 1) (unitBasisMatrix b (ε : 𝓞 K) 1 0)) := rfl

/-- The Siegel–Zagier divisor-sum rational expression
$\mathcal{Z}(D) = \frac{1}{60} \sum_{|b| < \sqrt{D},\, b^2 \equiv D \pmod{4}}
\sigma_1((D - b^2)/4) \in \mathbb{Q}$. -/
@[expose] noncomputable def siegelZagierZetaFormula (D : ℤ) : ℚ :=
  (1 / 60 : ℚ) *
    ∑ᶠ b : {b : ℤ // |(b : ℝ)| < Real.sqrt (D : ℝ) ∧ b ^ 2 ≡ D [ZMOD 4]},
      (ArithmeticFunction.sigma 1 ((D - b.val ^ 2) / 4).toNat : ℚ)

/-- Definitional unfolding of `NumberField.siegelZagierZetaFormula`. -/
theorem siegelZagierZetaFormula_def (D : ℤ) :
    siegelZagierZetaFormula D =
      (1 / 60 : ℚ) *
        ∑ᶠ b : {b : ℤ // |(b : ℝ)| < Real.sqrt (D : ℝ) ∧ b ^ 2 ≡ D [ZMOD 4]},
          (ArithmeticFunction.sigma 1 ((D - b.val ^ 2) / 4).toNat : ℚ) := rfl

private lemma abs_cast_lt_sqrt_iff {b D : ℤ} :
    |(b : ℝ)| < Real.sqrt (D : ℝ) ↔ b ^ 2 < D := by
  rw [Real.lt_sqrt (abs_nonneg _), sq_abs]
  exact_mod_cast Iff.rfl

private lemma mem_Icc_natAbs_of_sq_lt {b D : ℤ} (h : b ^ 2 < D) :
    b ∈ Finset.Icc (-(D.natAbs : ℤ)) (D.natAbs : ℤ) := by
  have hD : 0 < D := lt_of_le_of_lt (sq_nonneg b) h
  have hD_nat : (D.natAbs : ℤ) = D := Int.natAbs_of_nonneg hD.le
  have hb_le : |b| ≤ b ^ 2 := by
    by_cases hb0 : b = 0
    · subst hb0; simp
    · have h1 : 1 ≤ |b| := Int.one_le_abs hb0
      nlinarith [sq_abs b]
  rw [Finset.mem_Icc, hD_nat]
  exact abs_le.mp (hb_le.trans h.le)

private lemma finite_siegelZagierSubtype (D : ℤ) :
    Finite {b : ℤ // |(b : ℝ)| < Real.sqrt (D : ℝ) ∧ b ^ 2 ≡ D [ZMOD 4]} := by
  let S : Finset ℤ :=
    (Finset.Icc (-(D.natAbs : ℤ)) (D.natAbs : ℤ)).filter
      (fun b : ℤ ↦ b ^ 2 < D ∧ b ^ 2 ≡ D [ZMOD 4])
  refine Finite.of_injective
    (fun b : {b : ℤ // |(b : ℝ)| < Real.sqrt (D : ℝ) ∧ b ^ 2 ≡ D [ZMOD 4]} ↦
      (⟨b.val, Finset.mem_filter.mpr
        ⟨mem_Icc_natAbs_of_sq_lt (abs_cast_lt_sqrt_iff.mp b.property.1),
          abs_cast_lt_sqrt_iff.mp b.property.1, b.property.2⟩⟩ : S)) ?_
  rintro ⟨a, ha⟩ ⟨b, hb⟩ h
  cases h
  rfl

private lemma mem_Icc_of_sq_lt {ℓ d : ℤ} (h : ℓ ^ 2 < d) :
    ℓ ∈ Finset.Icc (-d) d := by
  have h1 : |ℓ| ≤ ℓ ^ 2 := by
    by_cases h0 : ℓ = 0
    · subst h0; simp
    · have hge : 1 ≤ |ℓ| := Int.one_le_abs h0
      nlinarith [sq_abs ℓ]
  exact Finset.mem_Icc.mpr (abs_le.mp (h1.trans h.le))

private lemma finite_evenDiscrSubtype (d : ℤ) :
    Finite {ℓ : ℤ // |(ℓ : ℝ)| < Real.sqrt (d : ℝ)} := by
  let S : Finset ℤ := (Finset.Icc (-d) d).filter (fun ℓ : ℤ ↦ ℓ ^ 2 < d)
  refine Finite.of_injective
    (fun ℓ : {ℓ : ℤ // |(ℓ : ℝ)| < Real.sqrt (d : ℝ)} ↦
      (⟨ℓ.val, Finset.mem_filter.mpr
        ⟨mem_Icc_of_sq_lt (abs_cast_lt_sqrt_iff.mp ℓ.property),
          abs_cast_lt_sqrt_iff.mp ℓ.property⟩⟩ : S)) ?_
  rintro ⟨a, ha⟩ ⟨b, hb⟩ h
  cases h
  rfl

/-- Finite `Finset.Icc` evaluation of `NumberField.siegelZagierZetaFormula`. -/
theorem siegelZagierZetaFormula_eq_sum_Icc (D : ℤ) :
    siegelZagierZetaFormula D =
      (1 / 60 : ℚ) *
        ∑ b ∈ (Finset.Icc (-(D.natAbs : ℤ)) (D.natAbs : ℤ)).filter
            (fun b : ℤ ↦ b ^ 2 < D ∧ b ^ 2 ≡ D [ZMOD 4]),
          (ArithmeticFunction.sigma 1 ((D - b ^ 2) / 4).toNat : ℚ) := by
  classical
  let _ : Finite {b : ℤ // |(b : ℝ)| < Real.sqrt (D : ℝ) ∧ b ^ 2 ≡ D [ZMOD 4]} :=
    finite_siegelZagierSubtype D
  let _ : Fintype {b : ℤ // |(b : ℝ)| < Real.sqrt (D : ℝ) ∧ b ^ 2 ≡ D [ZMOD 4]} :=
    Fintype.ofFinite _
  rw [siegelZagierZetaFormula_def, finsum_eq_sum_of_fintype]
  congr 1
  refine Finset.sum_nbij (fun b ↦ b.val) (fun b _ ↦ Finset.mem_filter.mpr
      ⟨mem_Icc_natAbs_of_sq_lt (abs_cast_lt_sqrt_iff.mp b.property.1),
        abs_cast_lt_sqrt_iff.mp b.property.1, b.property.2⟩)
    (fun _ _ _ _ h ↦ Subtype.ext h)
    (fun b hb ↦ ⟨⟨b, abs_cast_lt_sqrt_iff.mpr (Finset.mem_filter.mp hb).2.1,
      (Finset.mem_filter.mp hb).2.2⟩, Finset.mem_univ _, rfl⟩)
    (fun _ _ ↦ rfl)

/-- Even-discriminant reindexing of `NumberField.siegelZagierZetaFormula (4 * d)` for `0 < d`:
every integer solution of `b ^ 2 ≡ 4 * d [ZMOD 4]` is even (`b = 2 * ℓ`), reducing the sum to
`|ℓ| < √d` and `σ₁(d - ℓ²)`. -/
theorem siegelZagierZetaFormula_four_mul {d : ℤ} (hd : 0 < d) :
    siegelZagierZetaFormula (4 * d) =
      (1 / 60 : ℚ) *
        ∑ᶠ ℓ : {ℓ : ℤ // |(ℓ : ℝ)| < Real.sqrt (d : ℝ)},
          (ArithmeticFunction.sigma 1 (d - ℓ.val ^ 2).toNat : ℚ) := by
  have hd_pos : 0 < 4 * d := by omega
  have h2dvd : ∀ {b : ℤ}, b ^ 2 ≡ 4 * d [ZMOD 4] → 2 ∣ b := by
    intro b hb
    obtain ⟨k, hk⟩ := hb.symm.dvd
    have h4 : 4 ∣ b ^ 2 := ⟨k + d, by linarith⟩
    have hmod : b % 2 = 0 := by
      have hm4 : b % 4 = 0 ∨ b % 4 = 1 ∨ b % 4 = 2 ∨ b % 4 = 3 := by omega
      rcases h4 with ⟨m, hm⟩
      set q := b / 4
      have hb4 : b = 4 * q + b % 4 := (Int.mul_ediv_add_emod b 4).symm
      rcases hm4 with h | h | h | h <;> rw [h] at hb4
      · omega
      · have hsq : b ^ 2 = 4 * (4 * q ^ 2 + 2 * q) + 1 := by
          calc b ^ 2 = (4 * q + 1) ^ 2 := by rw [hb4]
            _ = 4 * (4 * q ^ 2 + 2 * q) + 1 := by ring
        omega
      · omega
      · have hsq : b ^ 2 = 4 * (4 * q ^ 2 + 6 * q + 2) + 1 := by
          calc b ^ 2 = (4 * q + 3) ^ 2 := by rw [hb4]
            _ = 4 * (4 * q ^ 2 + 6 * q + 2) + 1 := by ring
        omega
    exact Int.dvd_of_emod_eq_zero hmod
  have hsqrt4 : Real.sqrt ((4 * d : ℤ) : ℝ) = 2 * Real.sqrt (d : ℝ) := by
    rw [Int.cast_mul, Int.cast_ofNat, Real.sqrt_mul (by norm_num),
      show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  let e : {ℓ : ℤ // |(ℓ : ℝ)| < Real.sqrt (d : ℝ)} ≃
      {b : ℤ // |(b : ℝ)| < Real.sqrt ((4 * d : ℤ) : ℝ) ∧ b ^ 2 ≡ 4 * d [ZMOD 4]} :=
    { toFun := fun ℓ ↦
        ⟨2 * ℓ.val, by
          rw [hsqrt4, Int.cast_mul, Int.cast_ofNat, abs_mul, abs_of_pos (by norm_num)]
          exact mul_lt_mul_of_pos_left ℓ.property (by norm_num),
          Int.modEq_iff_dvd.mpr ⟨d - ℓ.val ^ 2, by ring⟩⟩
      invFun := fun b ↦
        ⟨b.val / 2, by
          have hb_pos : |(b.val : ℝ)| < 2 * Real.sqrt (d : ℝ) := hsqrt4 ▸ b.property.1
          obtain ⟨ℓ, hℓ⟩ := h2dvd b.property.2
          rw [hℓ, Int.mul_ediv_cancel_left _ (by decide)]
          rw [hℓ, Int.cast_mul, Int.cast_ofNat, abs_mul, abs_of_pos (by norm_num)] at hb_pos
          linarith [Real.sqrt_pos.mpr (show (0 : ℝ) < (d : ℝ) by exact_mod_cast hd),
            Real.sqrt_pos.mpr (show (0 : ℝ) < ((4 * d : ℤ) : ℝ) by exact_mod_cast hd_pos)]⟩
      left_inv := fun ℓ ↦ Subtype.ext (Int.mul_ediv_cancel_left _ (by decide))
      right_inv := fun b ↦ by
        obtain ⟨ℓ, hℓ⟩ := h2dvd b.property.2
        refine Subtype.ext ?_
        change 2 * (b.val / 2) = b.val
        rw [hℓ, Int.mul_ediv_cancel_left _ (by decide)] }
  rw [siegelZagierZetaFormula_def, ← finsum_comp_equiv e.symm]
  congr 1
  refine finsum_congr fun b ↦ ?_
  have hb_eq : (e.symm b).val = b.val / 2 := rfl
  obtain ⟨ℓ, hℓ⟩ := h2dvd b.property.2
  have hdiv : b.val / 2 = ℓ := by rw [hℓ, Int.mul_ediv_cancel_left _ (by decide)]
  rw [hb_eq, hdiv, hℓ]
  have hsimp : (4 * d - (2 * ℓ) ^ 2) / 4 = d - ℓ ^ 2 := by
    rw [show 4 * d - (2 * ℓ) ^ 2 = 4 * (d - ℓ ^ 2) by ring]
    exact Int.mul_ediv_cancel_left _ (by decide)
  rw [hsimp]

/-- Finite `Finset.Icc` evaluation of `NumberField.siegelZagierZetaFormula (4 * d)` for
`0 < d`. -/
theorem siegelZagierZetaFormula_four_mul_eq_sum_Icc {d : ℤ} (hd : 0 < d) :
    siegelZagierZetaFormula (4 * d) =
      (1 / 60 : ℚ) *
        ∑ ℓ ∈ (Finset.Icc (-d) d).filter (fun ℓ : ℤ ↦ ℓ ^ 2 < d),
          (ArithmeticFunction.sigma 1 (d - ℓ ^ 2).toNat : ℚ) := by
  classical
  let _ : Finite {ℓ : ℤ // |(ℓ : ℝ)| < Real.sqrt (d : ℝ)} := finite_evenDiscrSubtype d
  let _ : Fintype {ℓ : ℤ // |(ℓ : ℝ)| < Real.sqrt (d : ℝ)} := Fintype.ofFinite _
  rw [siegelZagierZetaFormula_four_mul hd, finsum_eq_sum_of_fintype]
  congr 1
  refine Finset.sum_nbij (fun ℓ ↦ ℓ.val) (fun ℓ _ ↦ Finset.mem_filter.mpr
      ⟨mem_Icc_of_sq_lt (abs_cast_lt_sqrt_iff.mp ℓ.property),
        abs_cast_lt_sqrt_iff.mp ℓ.property⟩)
    (fun _ _ _ _ h ↦ Subtype.ext h)
    (fun ℓ hℓ ↦ ⟨⟨ℓ, abs_cast_lt_sqrt_iff.mpr (Finset.mem_filter.mp hℓ).2⟩,
      Finset.mem_univ _, rfl⟩)
    (fun _ _ ↦ rfl)

end Definitions

/-! ### 2. Symmetries, Base-Case Evaluation at $D = 8$, and Sharpness -/

section SymmetriesAndWitness

/-- **Torsion-sign invariance of Lang's expression**: replacing $\varepsilon$ by $-\varepsilon$
leaves `NumberField.langPartialZetaFormula` unchanged. -/
theorem langPartialZetaFormula_neg_unit (K : Type*) [Field K] [NumberField K]
    (ι : K →+* ℝ) (ε : (𝓞 K)ˣ) (𝔞 : (Ideal (𝓞 K))⁰)
    (b : Module.Basis (Fin 2) ℤ (𝔞 : Ideal (𝓞 K))) :
    langPartialZetaFormula K ι (-ε) 𝔞 b = langPartialZetaFormula K ι ε 𝔞 b := by
  set M := unitBasisMatrix b (ε : 𝓞 K)
  set a := M 0 0
  set c := M 1 0
  set d := M 1 1
  have hM : unitBasisMatrix b ((-ε : (𝓞 K)ˣ) : 𝓞 K) = -M := by
    rw [Units.val_neg, unitBasisMatrix_neg]
  have ha' : unitBasisMatrix b ((-ε : (𝓞 K)ˣ) : 𝓞 K) 0 0 = -a := by rw [hM]; rfl
  have hc' : unitBasisMatrix b ((-ε : (𝓞 K)ˣ) : 𝓞 K) 1 0 = -c := by rw [hM]; rfl
  have hd' : unitBasisMatrix b ((-ε : (𝓞 K)ˣ) : 𝓞 K) 1 1 = -d := by rw [hM]; rfl
  have hnorm : Algebra.norm ℤ ((-ε : (𝓞 K)ˣ) : 𝓞 K) = Algebra.norm ℤ (ε : 𝓞 K) := by
    rw [← det_unitBasisMatrix_eq_norm b, ← det_unitBasisMatrix_eq_norm b, hM, Matrix.det_fin_two,
      Matrix.det_fin_two]
    simp only [Matrix.neg_apply]
    ring
  rw [langPartialZetaFormula_def, langPartialZetaFormula_def, ha', hc', hd', hnorm]
  change (realSignRat (ι (quadraticBasisDelta K b)) *
      Algebra.norm ℚ ((((b 1 : (𝔞 : Ideal (𝓞 K))) : 𝓞 K) : K)) /
      (360 * (Ideal.absNorm (𝔞 : Ideal (𝓞 K)) : ℚ) * ((-c : ℤ) : ℚ) ^ 3)) *
    ((((-a : ℤ) : ℚ) + ((-d : ℤ) : ℚ)) ^ 3 -
      6 * (((-a : ℤ) : ℚ) + ((-d : ℤ) : ℚ)) * (Algebra.norm ℤ (ε : 𝓞 K) : ℚ) -
      240 * ((-c : ℤ) : ℚ) ^ 3 * ((-c).sign : ℚ) *
        GaussSum.apostolCarlitzDedekindSum 1 3 (-a) (-c) +
      180 * ((-a : ℤ) : ℚ) * ((-c : ℤ) : ℚ) ^ 3 * ((-c).sign : ℚ) *
        GaussSum.apostolCarlitzDedekindSum 2 2 (-a) (-c) -
      240 * ((-c : ℤ) : ℚ) ^ 3 * ((-c).sign : ℚ) *
        GaussSum.apostolCarlitzDedekindSum 1 3 (-d) (-c) +
      180 * ((-d : ℤ) : ℚ) * ((-c : ℤ) : ℚ) ^ 3 * ((-c).sign : ℚ) *
        GaussSum.apostolCarlitzDedekindSum 2 2 (-d) (-c)) =
    (realSignRat (ι (quadraticBasisDelta K b)) *
        Algebra.norm ℚ ((((b 1 : (𝔞 : Ideal (𝓞 K))) : 𝓞 K) : K)) /
        (360 * (Ideal.absNorm (𝔞 : Ideal (𝓞 K)) : ℚ) * (c : ℚ) ^ 3)) *
      (((a : ℚ) + (d : ℚ)) ^ 3 - 6 * ((a : ℚ) + (d : ℚ)) * (Algebra.norm ℤ (ε : 𝓞 K) : ℚ) -
        240 * (c : ℚ) ^ 3 * (c.sign : ℚ) * GaussSum.apostolCarlitzDedekindSum 1 3 a c +
        180 * (a : ℚ) * (c : ℚ) ^ 3 * (c.sign : ℚ) * GaussSum.apostolCarlitzDedekindSum 2 2 a c -
        240 * (c : ℚ) ^ 3 * (c.sign : ℚ) * GaussSum.apostolCarlitzDedekindSum 1 3 d c +
        180 * (d : ℚ) * (c : ℚ) ^ 3 * (c.sign : ℚ) * GaussSum.apostolCarlitzDedekindSum 2 2 d c)
  simp only [Int.cast_neg, Int.sign_neg, GaussSum.apostolCarlitzDedekindSum_neg_right,
    GaussSum.apostolCarlitzDedekindSum_neg_left]
  rw [show (-1 : ℚ) ^ 3 = -1 by norm_num, show (-1 : ℚ) ^ 2 = 1 by norm_num]
  set S := realSignRat (ι (quadraticBasisDelta K b)) *
    Algebra.norm ℚ ((((b 1 : (𝔞 : Ideal (𝓞 K))) : 𝓞 K) : K))
  set N := 360 * (Ideal.absNorm (𝔞 : Ideal (𝓞 K)) : ℚ) * (c : ℚ) ^ 3
  rw [show 360 * (Ideal.absNorm (𝔞 : Ideal (𝓞 K)) : ℚ) * (-(c : ℚ)) ^ 3 = -N by
    dsimp [N]; ring, div_neg]
  ring

/-- **Unit-inversion antisymmetry of Lang's expression**: replacing $\varepsilon$ by
$\varepsilon^{-1}$ negates `NumberField.langPartialZetaFormula`. -/
theorem langPartialZetaFormula_inv_unit (K : Type*) [Field K] [NumberField K]
    (ι : K →+* ℝ) (ε : (𝓞 K)ˣ) (𝔞 : (Ideal (𝓞 K))⁰)
    (b : Module.Basis (Fin 2) ℤ (𝔞 : Ideal (𝓞 K))) :
    langPartialZetaFormula K ι ε⁻¹ 𝔞 b = -langPartialZetaFormula K ι ε 𝔞 b := by
  set M := unitBasisMatrix b (ε : 𝓞 K)
  set M' := unitBasisMatrix b ((ε⁻¹ : (𝓞 K)ˣ) : 𝓞 K)
  set a := M 0 0
  set m01 := M 0 1
  set c := M 1 0
  set d := M 1 1
  set Δ := M.det
  have hM'M : M' * M = 1 := by
    dsimp [M, M']
    rw [← unitBasisMatrix_mul b ((ε⁻¹ : (𝓞 K)ˣ) : 𝓞 K) (ε : 𝓞 K),
      show ((ε⁻¹ : (𝓞 K)ˣ) : 𝓞 K) * (ε : 𝓞 K) = 1 from by
        rw [← Units.val_mul, inv_mul_cancel, Units.val_one],
      unitBasisMatrix_one]
  have hΔ_det : Δ = a * d - m01 * c := Matrix.det_fin_two M
  have hΔ_norm : Δ = Algebra.norm ℤ (ε : 𝓞 K) := det_unitBasisMatrix_eq_norm b (ε : 𝓞 K)
  have hunit_Δ : IsUnit Δ := by
    rw [hΔ_norm]
    exact ε.isUnit.map (Algebra.norm ℤ)
  have hΔ_cases : Δ = 1 ∨ Δ = -1 := Int.isUnit_iff.mp hunit_Δ
  have hΔsq : Δ * Δ = 1 := by rcases hΔ_cases with h | h <;> rw [h] <;> decide
  let N₀ : Matrix (Fin 2) (Fin 2) ℤ := Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => Δ * d
    | 0, 1 => -Δ * m01
    | 1, 0 => -Δ * c
    | 1, 1 => Δ * a
  have hMN₀ : M * N₀ = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply, N₀, Matrix.of_apply,
        Fin.isValue]
    · change a * (Δ * d) + m01 * (-Δ * c) = 1
      linear_combination -Δ * hΔ_det + hΔsq
    · change a * (-Δ * m01) + m01 * (Δ * a) = 0
      ring
    · change c * (Δ * d) + d * (-Δ * c) = 0
      ring
    · change c * (-Δ * m01) + d * (Δ * a) = 1
      linear_combination -Δ * hΔ_det + hΔsq
  have hM'_eq : M' = N₀ := by
    calc M' = M' * 1 := (Matrix.mul_one M').symm
      _ = M' * (M * N₀) := by rw [hMN₀]
      _ = (M' * M) * N₀ := (Matrix.mul_assoc M' M N₀).symm
      _ = 1 * N₀ := by rw [hM'M]
      _ = N₀ := Matrix.one_mul N₀
  have ha' : unitBasisMatrix b ((ε⁻¹ : (𝓞 K)ˣ) : 𝓞 K) 0 0 = Δ * d := by
    change M' 0 0 = Δ * d; rw [hM'_eq]; rfl
  have hc' : unitBasisMatrix b ((ε⁻¹ : (𝓞 K)ˣ) : 𝓞 K) 1 0 = -Δ * c := by
    change M' 1 0 = -Δ * c; rw [hM'_eq]; rfl
  have hd' : unitBasisMatrix b ((ε⁻¹ : (𝓞 K)ˣ) : 𝓞 K) 1 1 = Δ * a := by
    change M' 1 1 = Δ * a; rw [hM'_eq]; rfl
  have hnorm' : Algebra.norm ℤ ((ε⁻¹ : (𝓞 K)ˣ) : 𝓞 K) = Δ := by
    rw [← det_unitBasisMatrix_eq_norm b]
    change M'.det = Δ
    have hmul_det : M'.det * M.det = 1 := by
      rw [← Matrix.det_mul, hM'M, Matrix.det_one]
    rcases hΔ_cases with h | h <;> change M'.det * Δ = 1 at hmul_det <;> rw [h] at hmul_det ⊢ <;>
      linarith
  rw [langPartialZetaFormula_def, langPartialZetaFormula_def, ha', hc', hd', hnorm', ← hΔ_norm]
  change (realSignRat (ι (quadraticBasisDelta K b)) *
      Algebra.norm ℚ ((((b 1 : (𝔞 : Ideal (𝓞 K))) : 𝓞 K) : K)) /
      (360 * (Ideal.absNorm (𝔞 : Ideal (𝓞 K)) : ℚ) * (( -Δ * c : ℤ) : ℚ) ^ 3)) *
    ((((Δ * d : ℤ) : ℚ) + ((Δ * a : ℤ) : ℚ)) ^ 3 -
      6 * (((Δ * d : ℤ) : ℚ) + ((Δ * a : ℤ) : ℚ)) * (Δ : ℚ) -
      240 * ((-Δ * c : ℤ) : ℚ) ^ 3 * ((-Δ * c).sign : ℚ) *
        GaussSum.apostolCarlitzDedekindSum 1 3 (Δ * d) (-Δ * c) +
      180 * ((Δ * d : ℤ) : ℚ) * ((-Δ * c : ℤ) : ℚ) ^ 3 * ((-Δ * c).sign : ℚ) *
        GaussSum.apostolCarlitzDedekindSum 2 2 (Δ * d) (-Δ * c) -
      240 * ((-Δ * c : ℤ) : ℚ) ^ 3 * ((-Δ * c).sign : ℚ) *
        GaussSum.apostolCarlitzDedekindSum 1 3 (Δ * a) (-Δ * c) +
      180 * ((Δ * a : ℤ) : ℚ) * ((-Δ * c : ℤ) : ℚ) ^ 3 * ((-Δ * c).sign : ℚ) *
        GaussSum.apostolCarlitzDedekindSum 2 2 (Δ * a) (-Δ * c)) =
    -((realSignRat (ι (quadraticBasisDelta K b)) *
        Algebra.norm ℚ ((((b 1 : (𝔞 : Ideal (𝓞 K))) : 𝓞 K) : K)) /
        (360 * (Ideal.absNorm (𝔞 : Ideal (𝓞 K)) : ℚ) * (c : ℚ) ^ 3)) *
      (((a : ℚ) + (d : ℚ)) ^ 3 - 6 * ((a : ℚ) + (d : ℚ)) * (Δ : ℚ) -
        240 * (c : ℚ) ^ 3 * (c.sign : ℚ) * GaussSum.apostolCarlitzDedekindSum 1 3 a c +
        180 * (a : ℚ) * (c : ℚ) ^ 3 * (c.sign : ℚ) * GaussSum.apostolCarlitzDedekindSum 2 2 a c -
        240 * (c : ℚ) ^ 3 * (c.sign : ℚ) * GaussSum.apostolCarlitzDedekindSum 1 3 d c +
        180 * (d : ℚ) * (c : ℚ) ^ 3 * (c.sign : ℚ) * GaussSum.apostolCarlitzDedekindSum 2 2 d c))
  rcases hΔ_cases with hΔ | hΔ <;> rw [hΔ]
  · simp only [one_mul, neg_one_mul, Int.cast_neg, Int.cast_one, Int.sign_neg,
      GaussSum.apostolCarlitzDedekindSum_neg_right]
    set S := realSignRat (ι (quadraticBasisDelta K b)) *
      Algebra.norm ℚ ((((b 1 : (𝔞 : Ideal (𝓞 K))) : 𝓞 K) : K))
    set D := 360 * (Ideal.absNorm (𝔞 : Ideal (𝓞 K)) : ℚ) * (c : ℚ) ^ 3
    rw [show 360 * (Ideal.absNorm (𝔞 : Ideal (𝓞 K)) : ℚ) * (-(c : ℚ)) ^ 3 = -D by
      dsimp [D]; ring, div_neg]
    ring
  · simp only [neg_mul, one_mul, neg_neg, Int.cast_neg, Int.cast_one,
      GaussSum.apostolCarlitzDedekindSum_neg_left]
    rw [show (-1 : ℚ) ^ 3 = -1 by norm_num, show (-1 : ℚ) ^ 2 = 1 by norm_num]
    ring

/-- Explicit evaluation $\mathcal{Z}(8) = \frac{1}{12}$ of `NumberField.siegelZagierZetaFormula`. -/
theorem siegelZagierZetaFormula_eight : siegelZagierZetaFormula 8 = 1 / 12 := by
  rw [show (8 : ℤ) = 4 * 2 by decide, siegelZagierZetaFormula_four_mul_eq_sum_Icc (by decide)]
  have hfilt : (Finset.Icc (-2 : ℤ) 2).filter (fun ℓ : ℤ ↦ ℓ ^ 2 < 2) = {-1, 0, 1} := by decide
  rw [hfilt, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
  have h1 : (2 - (-1 : ℤ) ^ 2).toNat = 1 := by decide
  have h0 : (2 - (0 : ℤ) ^ 2).toNat = 2 := by decide
  have h2 : (2 - (1 : ℤ) ^ 2).toNat = 1 := by decide
  have hsig2 : ArithmeticFunction.sigma 1 2 = 3 := by
    rw [show (2 : ℕ) = 2 ^ 1 by decide,
      ArithmeticFunction.sigma_one_apply_prime_pow Nat.prime_two]
    norm_num [Finset.sum_range_succ]
  rw [h1, h0, h2, ArithmeticFunction.sigma_one, hsig2]
  norm_num

section SqrtTwoWitness

/-- `(2 : ℤ)` is not a square in `ℤ`. -/
scoped instance fact_not_isSquare_two_int : Fact (¬ IsSquare (2 : ℤ)) :=
  ⟨Int.prime_two.not_isSquare⟩

/-- `(2 : ℚ)` is not a square in `ℚ`. -/
scoped instance fact_not_isSquare_two_rat : Fact (¬ IsSquare (2 : ℚ)) :=
  ⟨Rat.isSquare_intCast_iff.not.mpr Int.prime_two.not_isSquare⟩

private lemma sqrtTwo_minpoly_omega :
    minpoly ℤ (integralSqrt
      (QuadraticAlgebra.omega_sq_eq_algebraMap_int (d := (2 : ℤ)))) =
      Polynomial.X ^ 2 - 2 := by
  rw [QuadraticAlgebra.minpoly_integralSqrt_omega]; simp

private lemma sqrtTwo_adjoin_omega :
    Algebra.adjoin ℚ {((integralSqrt
      (QuadraticAlgebra.omega_sq_eq_algebraMap_int (d := (2 : ℤ))) :
        𝓞 (QuadraticAlgebra ℚ (2 : ℚ) 0)) : QuadraticAlgebra ℚ (2 : ℚ) 0)} = ⊤ :=
  QuadraticAlgebra.adjoin_integralSqrt_omega

/-- The canonical real embedding `QuadraticAlgebra ℚ 2 0 →+* ℝ` sending `√2` to `Real.sqrt 2`. -/
noncomputable def sqrtTwoRealEmbedding : QuadraticAlgebra ℚ (2 : ℚ) 0 →+* ℝ :=
  (QuadraticAlgebra.lift
    ⟨Real.sqrt 2, by rw [Algebra.smul_def, mul_one, ← sq, Real.sq_sqrt (by norm_num)]; norm_num⟩ :
      QuadraticAlgebra ℚ (2 : ℚ) 0 →ₐ[ℚ] ℝ).toRingHom

/-- Coordinate evaluation of `NumberField.sqrtTwoRealEmbedding`. -/
@[simp, grind =]
theorem sqrtTwoRealEmbedding_apply (z : QuadraticAlgebra ℚ (2 : ℚ) 0) :
    sqrtTwoRealEmbedding z = (z.re : ℝ) + (z.im : ℝ) * Real.sqrt 2 := by
  simp [sqrtTwoRealEmbedding, QuadraticAlgebra.lift_apply_apply, Algebra.smul_def]

/-- The fundamental unit `1 + √2` in `𝓞 (QuadraticAlgebra ℚ 2 0)`. -/
noncomputable def sqrtTwoFundUnit : (𝓞 (QuadraticAlgebra ℚ (2 : ℚ) 0))ˣ :=
  let θ : 𝓞 (QuadraticAlgebra ℚ (2 : ℚ) 0) :=
    integralSqrt (QuadraticAlgebra.omega_sq_eq_algebraMap_int (d := (2 : ℤ)))
  have hsq : θ ^ 2 = 2 := by
    rw [integralSqrt_sq, map_ofNat]
  ⟨1 + θ, θ - 1, by linear_combination hsq, by linear_combination hsq⟩

private lemma coe_sqrtTwoFundUnit :
    (sqrtTwoFundUnit : 𝓞 (QuadraticAlgebra ℚ (2 : ℚ) 0)) =
      1 + integralSqrt
        (QuadraticAlgebra.omega_sq_eq_algebraMap_int (d := (2 : ℤ))) := rfl

private lemma sqrtTwo_squarefree : Squarefree (2 : ℤ) := Int.prime_two.squarefree

private lemma sqrtTwo_mod_four : (2 : ℤ) % 4 ≠ 1 := by decide

private noncomputable def sqrtTwoUnitIdealEquiv :
    ((1 : (Ideal (𝓞 (QuadraticAlgebra ℚ (2 : ℚ) 0)))⁰) :
      Ideal (𝓞 (QuadraticAlgebra ℚ (2 : ℚ) 0))) ≃ₗ[ℤ] (Fin 2 → ℤ) :=
  let eℤ : 𝓞 (QuadraticAlgebra ℚ (2 : ℚ) 0) ≃ₐ[ℤ] QuadraticAlgebra ℤ 2 0 :=
    QuadraticAlgebra.ringOfIntegersEquiv (d := (2 : ℤ)) sqrtTwo_squarefree sqrtTwo_mod_four
  { toFun := fun x ↦ ![ (eℤ (x : 𝓞 _)).re, (eℤ (x : 𝓞 _)).im ]
    map_add' := fun x y ↦ by ext i; fin_cases i <;> simp
    map_smul' := fun r x ↦ by ext i; fin_cases i <;> simp [zsmul_eq_mul]
    invFun := fun v ↦
      ⟨eℤ.symm ⟨v 0, v 1⟩, by
        change eℤ.symm ⟨v 0, v 1⟩ ∈ (1 : Ideal (𝓞 (QuadraticAlgebra ℚ (2 : ℚ) 0)))
        rw [Ideal.one_eq_top]
        exact Submodule.mem_top⟩
    left_inv := fun x ↦ Subtype.ext (by
      dsimp only
      have h : (⟨![(eℤ (x : 𝓞 _)).re, (eℤ (x : 𝓞 _)).im] 0,
            ![(eℤ (x : 𝓞 _)).re, (eℤ (x : 𝓞 _)).im] 1⟩ : QuadraticAlgebra ℤ 2 0) =
          eℤ (x : 𝓞 _) := by ext <;> rfl
      rw [h, eℤ.symm_apply_apply])
    right_inv := fun v ↦ by ext i; fin_cases i <;> simp }

/-- The integral basis `(1, √2)` of the unit ideal `1 : (Ideal (𝓞 (QuadraticAlgebra ℚ 2 0)))⁰`
constructed from `QuadraticAlgebra.ringOfIntegersEquiv`. -/
noncomputable def sqrtTwoUnitIdealBasis :
    Module.Basis (Fin 2) ℤ
      ((1 : (Ideal (𝓞 (QuadraticAlgebra ℚ (2 : ℚ) 0)))⁰) :
        Ideal (𝓞 (QuadraticAlgebra ℚ (2 : ℚ) 0))) :=
  Module.Basis.ofEquivFun sqrtTwoUnitIdealEquiv

private lemma sqrtTwoUnitIdealEquiv_symm_apply (v : Fin 2 → ℤ) :
    (sqrtTwoUnitIdealEquiv.symm v : 𝓞 (QuadraticAlgebra ℚ (2 : ℚ) 0)) =
      (QuadraticAlgebra.ringOfIntegersEquiv (d := (2 : ℤ))
        sqrtTwo_squarefree sqrtTwo_mod_four).symm ⟨v 0, v 1⟩ := rfl

private lemma sqrtTwoUnitIdealBasis_zero :
    (sqrtTwoUnitIdealBasis 0 : 𝓞 (QuadraticAlgebra ℚ (2 : ℚ) 0)) = 1 := by
  rw [sqrtTwoUnitIdealBasis, Module.Basis.coe_ofEquivFun]
  dsimp only
  rw [sqrtTwoUnitIdealEquiv_symm_apply]
  simp only [Pi.single_eq_same, Pi.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0)]
  exact map_one (QuadraticAlgebra.ringOfIntegersEquiv (d := (2 : ℤ))
    sqrtTwo_squarefree sqrtTwo_mod_four).symm

private lemma sqrtTwoUnitIdealBasis_one :
    (sqrtTwoUnitIdealBasis 1 : 𝓞 (QuadraticAlgebra ℚ (2 : ℚ) 0)) =
      integralSqrt
        (QuadraticAlgebra.omega_sq_eq_algebraMap_int (d := (2 : ℤ))) := by
  rw [sqrtTwoUnitIdealBasis, Module.Basis.coe_ofEquivFun]
  dsimp only
  rw [sqrtTwoUnitIdealEquiv_symm_apply]
  simp only [Pi.single_eq_same, Pi.single_eq_of_ne (by decide : (0 : Fin 2) ≠ 1)]
  exact QuadraticAlgebra.ringOfIntegersEquiv_symm_omega sqrtTwo_squarefree sqrtTwo_mod_four

private lemma unitBasisMatrix_sqrtTwoFundUnit :
    unitBasisMatrix sqrtTwoUnitIdealBasis
        (sqrtTwoFundUnit : 𝓞 (QuadraticAlgebra ℚ (2 : ℚ) 0)) 0 0 = 1 ∧
      unitBasisMatrix sqrtTwoUnitIdealBasis
        (sqrtTwoFundUnit : 𝓞 (QuadraticAlgebra ℚ (2 : ℚ) 0)) 0 1 = 1 ∧
      unitBasisMatrix sqrtTwoUnitIdealBasis
        (sqrtTwoFundUnit : 𝓞 (QuadraticAlgebra ℚ (2 : ℚ) 0)) 1 0 = 2 ∧
      unitBasisMatrix sqrtTwoUnitIdealBasis
        (sqrtTwoFundUnit : 𝓞 (QuadraticAlgebra ℚ (2 : ℚ) 0)) 1 1 = 1 := by
  set eℤ : 𝓞 (QuadraticAlgebra ℚ (2 : ℚ) 0) ≃ₐ[ℤ] QuadraticAlgebra ℤ 2 0 :=
    QuadraticAlgebra.ringOfIntegersEquiv (d := (2 : ℤ)) sqrtTwo_squarefree sqrtTwo_mod_four
  have hε : (sqrtTwoFundUnit : 𝓞 (QuadraticAlgebra ℚ (2 : ℚ) 0)) = eℤ.symm ⟨1, 1⟩ := by
    apply eℤ.injective
    rw [eℤ.apply_symm_apply, coe_sqrtTwoFundUnit, map_add, map_one,
      ← QuadraticAlgebra.ringOfIntegersEquiv_symm_omega sqrtTwo_squarefree sqrtTwo_mod_four,
      eℤ.apply_symm_apply]
    ext <;> rfl
  have hrepr : ∀ i j : Fin 2,
      unitBasisMatrix sqrtTwoUnitIdealBasis
        (sqrtTwoFundUnit : 𝓞 (QuadraticAlgebra ℚ (2 : ℚ) 0)) i j =
      if j = 0 then
        (eℤ ((sqrtTwoFundUnit : 𝓞 _) * (sqrtTwoUnitIdealBasis i : 𝓞 _))).re
      else
        (eℤ ((sqrtTwoFundUnit : 𝓞 _) * (sqrtTwoUnitIdealBasis i : 𝓞 _))).im := by
    intro i j
    rw [unitBasisMatrix_apply, sqrtTwoUnitIdealBasis,
      Module.Basis.ofEquivFun_repr_apply sqrtTwoUnitIdealEquiv]
    dsimp only [sqrtTwoUnitIdealEquiv]
    fin_cases j <;> rfl
  have h0 : eℤ ((sqrtTwoFundUnit : 𝓞 _) * (sqrtTwoUnitIdealBasis 0 : 𝓞 _)) = ⟨1, 1⟩ := by
    rw [sqrtTwoUnitIdealBasis_zero, mul_one, hε, eℤ.apply_symm_apply]
  have h1 : eℤ ((sqrtTwoFundUnit : 𝓞 _) * (sqrtTwoUnitIdealBasis 1 : 𝓞 _)) = ⟨2, 1⟩ := by
    rw [sqrtTwoUnitIdealBasis_one, hε,
      ← QuadraticAlgebra.ringOfIntegersEquiv_symm_omega sqrtTwo_squarefree sqrtTwo_mod_four,
      ← map_mul, eℤ.apply_symm_apply]
    ext <;> simp
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hrepr 0 0, h0]; rfl
  · rw [hrepr 0 1, h0]; rfl
  · rw [hrepr 1 0, h1]; rfl
  · rw [hrepr 1 1, h1]; rfl

private lemma sqrtTwo_eval_1_12 :
    langPartialZetaFormula (QuadraticAlgebra ℚ (2 : ℚ) 0)
      sqrtTwoRealEmbedding sqrtTwoFundUnit 1 sqrtTwoUnitIdealBasis = 1 / 12 := by
  have hm := unitBasisMatrix_sqrtTwoFundUnit
  have hmin : minpoly ℤ ((integralSqrt
      (QuadraticAlgebra.omega_sq_eq_algebraMap_int (d := (2 : ℤ)))) :
        𝓞 (QuadraticAlgebra ℚ (2 : ℚ) 0)) = Polynomial.X ^ 2 - Polynomial.C (2 : ℤ) :=
    QuadraticAlgebra.minpoly_integralSqrt_omega
  have hnorm_eps : Algebra.norm ℤ (sqrtTwoFundUnit : 𝓞 (QuadraticAlgebra ℚ (2 : ℚ) 0)) = -1 := by
    rw [← det_unitBasisMatrix_eq_norm sqrtTwoUnitIdealBasis, Matrix.det_fin_two,
      hm.1, hm.2.1, hm.2.2.1, hm.2.2.2]
    norm_num
  have hnorm_b1 : Algebra.norm ℚ
      ((((sqrtTwoUnitIdealBasis 1 : ((1 : (Ideal (𝓞 (QuadraticAlgebra ℚ (2 : ℚ) 0)))⁰) :
        Ideal (𝓞 (QuadraticAlgebra ℚ (2 : ℚ) 0)))) :
        𝓞 (QuadraticAlgebra ℚ (2 : ℚ) 0)) : QuadraticAlgebra ℚ (2 : ℚ) 0)) = -2 := by
    rw [sqrtTwoUnitIdealBasis_one, norm_gen_eq_neg_radicand hmin sqrtTwo_adjoin_omega]
    norm_num
  have hδ : quadraticBasisDelta (QuadraticAlgebra ℚ (2 : ℚ) 0) sqrtTwoUnitIdealBasis =
      ⟨0, -2⟩ := by
    rw [quadraticBasisDelta_def, sqrtTwoUnitIdealBasis_zero, sqrtTwoUnitIdealBasis_one,
      show (((1 : 𝓞 (QuadraticAlgebra ℚ (2 : ℚ) 0)) : QuadraticAlgebra ℚ (2 : ℚ) 0)) = 1 from
        rfl,
      quadraticTraceConj_one (QuadraticAlgebra.finrank_eq_two _ _), one_mul, one_mul,
      RingOfIntegers.coe_eq_algebraMap, algebraMap_integralSqrt]
    have htr : Algebra.trace ℚ (QuadraticAlgebra ℚ (2 : ℚ) 0)
        (QuadraticAlgebra.omega : QuadraticAlgebra ℚ (2 : ℚ) 0) = 0 := by
      have htr' := trace_gen_eq_zero (K := QuadraticAlgebra ℚ (2 : ℚ) 0) hmin
      rwa [RingOfIntegers.coe_eq_algebraMap, algebraMap_integralSqrt] at htr'
    rw [quadraticTraceConj_def, htr, map_zero, zero_sub]
    ext <;> simp [sub_eq_add_neg]; norm_num
  have hsgn : realSignRat (sqrtTwoRealEmbedding
      (quadraticBasisDelta (QuadraticAlgebra ℚ (2 : ℚ) 0) sqrtTwoUnitIdealBasis)) = -1 := by
    rw [hδ]
    apply realSignRat_of_neg
    rw [sqrtTwoRealEmbedding_apply]
    have hsq2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
    simp only [Rat.cast_zero, Rat.cast_neg, Rat.cast_ofNat, zero_add]
    nlinarith
  have habsNorm : Ideal.absNorm ((1 : (Ideal (𝓞 (QuadraticAlgebra ℚ (2 : ℚ) 0)))⁰) :
      Ideal (𝓞 (QuadraticAlgebra ℚ (2 : ℚ) 0))) = 1 := by
    change Ideal.absNorm (1 : Ideal (𝓞 (QuadraticAlgebra ℚ (2 : ℚ) 0))) = 1
    rw [Ideal.one_eq_top, Ideal.absNorm_top]
  have hs13 : GaussSum.apostolCarlitzDedekindSum 1 3 1 2 = 0 := by
    rw [show (2 : ℤ) = ((2 : ℕ) : ℤ) by rfl,
      GaussSum.apostolCarlitzDedekindSum_one_three_one (by decide : 0 < 2)]
    norm_num
  have hs22 : GaussSum.apostolCarlitzDedekindSum 2 2 1 2 = 5 / 144 := by
    rw [show (2 : ℤ) = ((2 : ℕ) : ℤ) by rfl,
      GaussSum.apostolCarlitzDedekindSum_two_two_one (by decide : 0 < 2)]
    norm_num
  rw [langPartialZetaFormula_def, hm.1, hm.2.2.1, hm.2.2.2, hnorm_eps, hnorm_b1, hsgn, habsNorm,
    hs13, hs22, show Int.sign (2 : ℤ) = 1 from rfl]
  norm_num

/-- The unit `1 + √2` generates `(𝓞 (QuadraticAlgebra ℚ 2 0))ˣ` modulo torsion. -/
theorem closure_sqrtTwoFundUnit_sup_torsion_eq_top :
    Subgroup.closure {sqrtTwoFundUnit} ⊔
      NumberField.Units.torsion (QuadraticAlgebra ℚ (2 : ℚ) 0) = ⊤ :=
  TauCeti.NumberField.Sqrt2.closure_sup_torsion_eq_top
    sqrtTwo_minpoly_omega sqrtTwo_adjoin_omega rfl

/-- The embedding `NumberField.sqrtTwoRealEmbedding` maps `1 + √2` to `1 + √2 > 1`. -/
theorem one_lt_abs_sqrtTwoRealEmbedding_sqrtTwoFundUnit :
    1 < |sqrtTwoRealEmbedding
      ((sqrtTwoFundUnit : 𝓞 (QuadraticAlgebra ℚ (2 : ℚ) 0)) :
        QuadraticAlgebra ℚ (2 : ℚ) 0)| := by
  have hval : sqrtTwoRealEmbedding
      ((sqrtTwoFundUnit : 𝓞 (QuadraticAlgebra ℚ (2 : ℚ) 0)) :
        QuadraticAlgebra ℚ (2 : ℚ) 0) = 1 + Real.sqrt 2 := by
    rw [coe_sqrtTwoFundUnit, RingOfIntegers.coe_eq_algebraMap, map_add, map_one,
      algebraMap_integralSqrt, map_add, map_one, sqrtTwoRealEmbedding_apply,
      show (QuadraticAlgebra.omega : QuadraticAlgebra ℚ (2 : ℚ) 0).re = 0 from rfl,
      show (QuadraticAlgebra.omega : QuadraticAlgebra ℚ (2 : ℚ) 0).im = 1 from rfl]
    norm_num
  have hsq2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  rw [hval, abs_of_pos (by linarith)]
  linarith

/-- **Unconditional $\mathbb{Q}(\sqrt{2})$ base-case agreement ($D = 8$)** under standard Lean
axioms: Lang's partial zeta expression for `K = QuadraticAlgebra ℚ 2 0` at the canonical real
embedding, fundamental unit `1 + √2`, unit ideal `1`, and `(1, √2)` basis equals `1 / 12`,
matching `siegelZagierZetaFormula (NumberField.discr K) = siegelZagierZetaFormula 8 = 1 / 12`. -/
theorem langPartialZetaFormula_sqrt_two_eq_one_div_twelve :
    langPartialZetaFormula (QuadraticAlgebra ℚ (2 : ℚ) 0)
        sqrtTwoRealEmbedding sqrtTwoFundUnit 1 sqrtTwoUnitIdealBasis = 1 / 12 ∧
      (1 / 12 : ℚ) =
        siegelZagierZetaFormula (NumberField.discr (QuadraticAlgebra ℚ (2 : ℚ) 0)) := by
  have hdiscr : NumberField.discr (QuadraticAlgebra ℚ (2 : ℚ) 0) = 8 :=
    TauCeti.NumberField.Sqrt2.discr_eq_eight sqrtTwo_minpoly_omega sqrtTwo_adjoin_omega
  refine ⟨sqrtTwo_eval_1_12, ?_⟩
  rw [hdiscr, siegelZagierZetaFormula_eight]

/-- **Sharpness of $|\iota(\varepsilon)| > 1$ in Lang's formula** (under standard Lean axioms):
on `K = QuadraticAlgebra ℚ 2 0`, both `ε₁ = 1 + √2` and `ε₂ = ε₁⁻¹ = -1 + √2` generate
`(𝓞 K)ˣ` modulo `NumberField.Units.torsion K`, yet `langPartialZetaFormula` evaluates to `1 / 12`
at `ε₁` and `-1 / 12` at `ε₂`, so
`TauCeti.LFunctions.partialZeta (TauCeti.GlobalNumberFields.Modulus.one K) 1 (-1)` cannot equal
`(langPartialZetaFormula K ι ε 𝔞 b : ℂ)` for every generator modulo torsion without the
normalization `1 < |ι ε|`. -/
theorem not_forall_eq_langPartialZetaFormula_without_abs_gt_one :
    ∃ (ι : QuadraticAlgebra ℚ (2 : ℚ) 0 →+* ℝ)
      (𝔞 : (Ideal (𝓞 (QuadraticAlgebra ℚ (2 : ℚ) 0)))⁰)
      (b : Module.Basis (Fin 2) ℤ (𝔞 : Ideal (𝓞 (QuadraticAlgebra ℚ (2 : ℚ) 0))))
      (ε₁ ε₂ : (𝓞 (QuadraticAlgebra ℚ (2 : ℚ) 0))ˣ),
      Subgroup.closure {ε₁} ⊔ NumberField.Units.torsion (QuadraticAlgebra ℚ (2 : ℚ) 0) = ⊤ ∧
      Subgroup.closure {ε₂} ⊔ NumberField.Units.torsion (QuadraticAlgebra ℚ (2 : ℚ) 0) = ⊤ ∧
      langPartialZetaFormula (QuadraticAlgebra ℚ (2 : ℚ) 0) ι ε₁ 𝔞 b = 1 / 12 ∧
      langPartialZetaFormula (QuadraticAlgebra ℚ (2 : ℚ) 0) ι ε₂ 𝔞 b = -1 / 12 ∧
      ¬ (∀ ε : (𝓞 (QuadraticAlgebra ℚ (2 : ℚ) 0))ˣ,
          Subgroup.closure {ε} ⊔
            NumberField.Units.torsion (QuadraticAlgebra ℚ (2 : ℚ) 0) = ⊤ →
          TauCeti.LFunctions.partialZeta
              (TauCeti.GlobalNumberFields.Modulus.one (QuadraticAlgebra ℚ (2 : ℚ) 0)) 1 (-1) =
            (langPartialZetaFormula (QuadraticAlgebra ℚ (2 : ℚ) 0) ι ε 𝔞 b : ℂ)) := by
  have hgen1 : Subgroup.closure {sqrtTwoFundUnit} ⊔
      NumberField.Units.torsion (QuadraticAlgebra ℚ (2 : ℚ) 0) = ⊤ :=
    closure_sqrtTwoFundUnit_sup_torsion_eq_top
  have hgen2 : Subgroup.closure {sqrtTwoFundUnit⁻¹} ⊔
      NumberField.Units.torsion (QuadraticAlgebra ℚ (2 : ℚ) 0) = ⊤ := by
    simpa [Subgroup.closure_singleton_inv] using hgen1
  have heval2 : langPartialZetaFormula (QuadraticAlgebra ℚ (2 : ℚ) 0)
      sqrtTwoRealEmbedding sqrtTwoFundUnit⁻¹ 1 sqrtTwoUnitIdealBasis = -1 / 12 := by
    rw [langPartialZetaFormula_inv_unit, sqrtTwo_eval_1_12]
    norm_num
  refine ⟨sqrtTwoRealEmbedding, 1, sqrtTwoUnitIdealBasis, sqrtTwoFundUnit, sqrtTwoFundUnit⁻¹,
    hgen1, hgen2, sqrtTwo_eval_1_12, heval2, fun hforall ↦ ?_⟩
  have h1 := hforall sqrtTwoFundUnit hgen1
  have h2 := hforall sqrtTwoFundUnit⁻¹ hgen2
  rw [sqrtTwo_eval_1_12] at h1
  rw [heval2] at h2
  have heq : ((1 / 12 : ℚ) : ℂ) = ((-1 / 12 : ℚ) : ℂ) := h1.symm.trans h2
  norm_num at heq

end SqrtTwoWitness

end SymmetriesAndWitness

/-! ### 3. H. Lang's Real Quadratic Partial Zeta Theorem and Corollaries -/

section LangTheorem

/-- **Lang's real quadratic partial zeta formula at $s = -1$** (H. Lang, *J. Reine Angew. Math.*
**233** (1968), 123–175, Satz on p. 159): for every real quadratic number field $K$, real embedding
$\iota : K \hookrightarrow \mathbb{R}$, fundamental unit $\varepsilon \in \mathcal{O}_K^\times$
generating $\mathcal{O}_K^\times$ modulo torsion with $|\iota(\varepsilon)| > 1$, ideal class
$A \in \mathrm{Cl}(\mathcal{O}_K)$, nonzero integral ideal $\mathfrak{a} \in A^{-1}$, and
ordered $\mathbb{Z}$-basis $b = (r_1, r_2)$ of $\mathfrak{a}$, the meromorphically continued
partial Dedekind zeta value $\zeta_K(-1, A)$ equals
`NumberField.langPartialZetaFormula K ι ε 𝔞 b`. -/
@[nolint unusedArguments]
theorem partialDedekindZetaC_neg_one_eq_lang
    (K : Type*) [Field K] [NumberField K] [IsTotallyReal K]
    (hK : Module.finrank ℚ K = 2)
    (ι : K →+* ℝ) (ε : (𝓞 K)ˣ)
    (hε : Subgroup.closure {ε} ⊔ NumberField.Units.torsion K = ⊤)
    (hε_gt : 1 < |ι ((ε : 𝓞 K) : K)|)
    (A : ClassGroup (𝓞 K)) (𝔞 : (Ideal (𝓞 K))⁰)
    (h𝔞 : ClassGroup.mk0 𝔞 = A⁻¹)
    (b : Module.Basis (Fin 2) ℤ (𝔞 : Ideal (𝓞 K))) :
    TauCeti.LFunctions.partialZeta (TauCeti.GlobalNumberFields.Modulus.one K)
        (TauCeti.GlobalNumberFields.oneEquivClassGroup.symm A) (-1) =
      (langPartialZetaFormula K ι ε 𝔞 b : ℂ) := by
  rw [PaperLib.NumberTheory.partialDedekindZetaC_neg_one_eq_cocycle K hK ι ε hε hε_gt A 𝔞 h𝔞 b]
  congr 1
  set M := PaperLib.NumberTheory.unitBasisGL b ε
  set Q := PaperLib.NumberTheory.idealBasisForm K 𝔞 b
  have hnt : ε ∉ NumberField.Units.torsion K := by
    intro htor
    obtain ⟨n, hn, hpow⟩ := isOfFinOrder_iff_pow_eq_one.mp ((CommGroup.mem_torsion ε).mp htor)
    have h1 : (ι ((ε : 𝓞 K) : K)) ^ n = 1 := by
      have hcoe : (((ε ^ n : (𝓞 K)ˣ) : 𝓞 K) : K) = 1 := by simp [hpow]
      simpa [map_pow] using congrArg ι hcoe
    have habs : |ι ((ε : 𝓞 K) : K)| ^ n = 1 := by rw [← abs_pow, h1, abs_one]
    exact (one_lt_pow₀ hε_gt hn.ne').ne' habs
  have hc0 : unitBasisMatrix b (ε : 𝓞 K) 1 0 ≠ 0 :=
    right_ne_zero_of_mul (mul_offDiag_unitBasisMatrix_ne_zero b hnt)
  have hc : M 1 0 ≠ 0 := by rw [PaperLib.NumberTheory.val_unitBasisGL]; exact hc0
  have heig : M • Q = ((M.det : ℤ) : ℚ) • Q := by
    rw [PaperLib.NumberTheory.det_unitBasisGL]
    exact PaperLib.NumberTheory.quadFormAct_unitBasisGL hK 𝔞 b ε
  have hcol := PaperLib.NumberTheory.weightFourCocycle_eigen_collapse hc heig
  have hsgn : (if 0 < ι (quadraticBasisDelta K b) then (1 : ℚ) else -1) =
      realSignRat (ι (quadraticBasisDelta K b)) := by
    rcases lt_or_gt_of_ne (map_quadraticBasisDelta_ne_zero b ι) with hlt | hgt
    · simp only [not_lt.mpr hlt.le, ↓reduceIte, realSignRat_of_neg hlt]
    · simp only [hgt, ↓reduceIte, realSignRat_of_pos hgt]
  have hdet_ne : (Algebra.norm ℤ (ε : 𝓞 K) : ℚ) ≠ 0 := by
    rcases Int.isUnit_iff.mp (ε.isUnit.map (Algebra.norm ℤ)) with h | h <;> simp [h]
  have hcQ : (unitBasisMatrix b (ε : 𝓞 K) 1 0 : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hc0
  have hN_ne : (Ideal.absNorm (𝔞 : Ideal (𝓞 K)) : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr
      (mt Ideal.absNorm_eq_zero_iff.mp (mem_nonZeroDivisors_iff_ne_zero.mp 𝔞.property))
  rw [hcol, hsgn]
  simp only [M, Q, PaperLib.NumberTheory.det_unitBasisGL, PaperLib.NumberTheory.idealBasisForm_c,
    PaperLib.NumberTheory.val_unitBasisGL]
  dsimp only [langPartialZetaFormula]; field_simp [hdet_ne, hcQ, hN_ne]

/-- **Direct-class form of Lang's partial zeta formula at $s = -1$**: when $\mathfrak{a} \in A$
directly (instead of $A^{-1}$), quadratic class-inversion symmetry
$\zeta_K(-1, A) = \zeta_K(-1, A^{-1})$ yields
$\zeta_K(-1, A) = \mathcal{L}_K(\iota, \varepsilon, \mathfrak{a}, b)$. -/
theorem partialDedekindZetaC_neg_one_of_mk0_eq
    (K : Type*) [Field K] [NumberField K] [IsTotallyReal K]
    (hK : Module.finrank ℚ K = 2)
    (ι : K →+* ℝ) (ε : (𝓞 K)ˣ)
    (hε : Subgroup.closure {ε} ⊔ NumberField.Units.torsion K = ⊤)
    (hε_gt : 1 < |ι ((ε : 𝓞 K) : K)|)
    (A : ClassGroup (𝓞 K)) (𝔞 : (Ideal (𝓞 K))⁰)
    (h𝔞 : ClassGroup.mk0 𝔞 = A)
    (b : Module.Basis (Fin 2) ℤ (𝔞 : Ideal (𝓞 K))) :
    TauCeti.LFunctions.partialZeta (TauCeti.GlobalNumberFields.Modulus.one K)
        (TauCeti.GlobalNumberFields.oneEquivClassGroup.symm A) (-1) =
      (langPartialZetaFormula K ι ε 𝔞 b : ℂ) := by
  rw [← partialZeta_one_inv_of_finrank_eq_two hK
    (TauCeti.GlobalNumberFields.oneEquivClassGroup.symm A) (-1), ← map_inv]
  exact partialDedekindZetaC_neg_one_eq_lang K hK ι ε hε hε_gt A⁻¹ 𝔞 (by simpa using h𝔞) b

/-- **Rationality of real quadratic partial Dedekind zeta values at $s = -1$**: for every real
quadratic field $K$ and every ideal class $A \in \mathrm{Cl}(\mathcal{O}_K)$,
$\zeta_K(-1, A) \in \mathbb{Q}$. -/
theorem exists_rat_partialDedekindZetaC_neg_one
    (K : Type*) [Field K] [NumberField K] [IsTotallyReal K]
    (hK : Module.finrank ℚ K = 2) (A : ClassGroup (𝓞 K)) :
    ∃ q : ℚ, TauCeti.LFunctions.partialZeta (TauCeti.GlobalNumberFields.Modulus.one K)
        (TauCeti.GlobalNumberFields.oneEquivClassGroup.symm A) (-1) = (q : ℂ) := by
  obtain ⟨w⟩ := (inferInstance : Nonempty (NumberField.InfinitePlace K))
  have hw : w.IsReal := IsTotallyReal.isReal w
  let ι : K →+* ℝ := NumberField.InfinitePlace.embedding_of_isReal hw
  have hr : NumberField.Units.rank K = 1 :=
    NumberField.Units.rank_eq_one_of_finrank_eq_two_of_isReal hK hw
  obtain ⟨ε₀, hε₀⟩ := NumberField.Units.exists_closure_sup_torsion_eq_top_of_rank_eq_one hr
  have hε₀_ne_one : |ι ((ε₀ : 𝓞 K) : K)| ≠ 1 := by
    intro heq
    have hwε : w ((ε₀ : 𝓞 K) : K) = 1 := by
      rw [← NumberField.InfinitePlace.norm_embedding_of_isReal hw, Real.norm_eq_abs, heq]
    have hmul := TauCeti.NumberField.Units.mult_abs_log_eq_index_mul_regulator hr ε₀ w
    rw [hε₀, Subgroup.index_top, Nat.cast_one, one_mul, hwε, Real.log_one, abs_zero,
      mul_zero] at hmul
    exact (NumberField.Units.regulator_pos K).ne' hmul.symm
  have hε₀_pos : 0 < |ι ((ε₀ : 𝓞 K) : K)| := by
    refine abs_pos.mpr ((map_ne_zero_iff ι ι.injective).mpr ?_)
    exact RingOfIntegers.coe_ne_zero_iff.mpr (Units.ne_zero ε₀)
  let ε : (𝓞 K)ˣ := if 1 < |ι ((ε₀ : 𝓞 K) : K)| then ε₀ else ε₀⁻¹
  have hε : Subgroup.closure {ε} ⊔ NumberField.Units.torsion K = ⊤ := by
    dsimp only [ε]
    split_ifs
    · exact hε₀
    · rwa [Subgroup.closure_singleton_inv]
  have hε_gt : 1 < |ι ((ε : 𝓞 K) : K)| := by
    dsimp only [ε]
    split_ifs with h
    · exact h
    · have hlt : |ι ((ε₀ : 𝓞 K) : K)| < 1 := lt_of_le_of_ne (not_lt.mp h) hε₀_ne_one
      have hcoe : (((ε₀⁻¹ : (𝓞 K)ˣ) : 𝓞 K) : K) = (((ε₀ : 𝓞 K) : K))⁻¹ := by
        refine eq_inv_of_mul_eq_one_left ?_
        rw [RingOfIntegers.coe_eq_algebraMap, RingOfIntegers.coe_eq_algebraMap, ← map_mul,
          ← Units.val_mul, inv_mul_cancel, Units.val_one, map_one]
      rw [hcoe, map_inv₀, abs_inv]
      exact (one_lt_inv₀ hε₀_pos).mpr hlt
  obtain ⟨𝔞, h𝔞⟩ := ClassGroup.mk0_surjective A⁻¹
  have hcard : Fintype.card (Module.Free.ChooseBasisIndex ℤ (𝓞 K)) = 2 := by
    rw [← Module.finrank_eq_card_chooseBasisIndex, NumberField.RingOfIntegers.rank, hK]
  let b₁ : Module.Basis (Fin 2) ℤ (𝓞 K) :=
    (NumberField.RingOfIntegers.basis K).reindex (Fintype.equivFinOfCardEq hcard)
  let b : Module.Basis (Fin 2) ℤ (𝔞 : Ideal (𝓞 K)) :=
    Ideal.selfBasis b₁ (𝔞 : Ideal (𝓞 K)) (mem_nonZeroDivisors_iff_ne_zero.mp 𝔞.property)
  exact ⟨langPartialZetaFormula K ι ε 𝔞 b,
    partialDedekindZetaC_neg_one_eq_lang K hK ι ε hε hε_gt A 𝔞 h𝔞 b⟩

end LangTheorem

/-! ### 4. The Siegel–Zagier Divisor-Sum Theorem and Corollaries -/

section SiegelZagierTheorem

private lemma realQuad_discr_props
    (K : Type*) [Field K] [NumberField K] [IsTotallyReal K]
    (hK : Module.finrank ℚ K = 2) :
    0 < NumberField.discr K ∧ Int.IsFundamentalDiscr (NumberField.discr K) ∧
      ¬ IsSquare (NumberField.discr K) := by
  have hD_pos : 0 < NumberField.discr K :=
    (NumberField.InfinitePlace.even_nrComplexPlaces_iff_zero_lt_discr K).mp
      (by rw [IsTotallyReal.nrComplexPlaces_eq_zero K]; exact Even.zero)
  have hD_fund : Int.IsFundamentalDiscr (NumberField.discr K) :=
    @NumberField.QuadraticField.isFundamentalDiscr_discr K _ _ ⟨hK⟩
  have hD_nsq : ¬ IsSquare (NumberField.discr K) := by
    rintro ⟨m, hm⟩
    have hgt : 2 < |NumberField.discr K| := NumberField.abs_discr_gt_two (by omega)
    have hmn : m.natAbs ≠ 1 := fun h1 ↦ by
      have hsq : |m * m| = 1 := by rw [abs_mul, Int.abs_eq_natAbs, h1]; norm_num
      rw [← hm] at hsq; omega
    set p : ℕ := m.natAbs.minFac
    have hp : Nat.Prime p := Nat.minFac_prime hmn
    obtain ⟨k, hk⟩ := Int.ofNat_dvd_left.mpr (Nat.minFac_dvd m.natAbs)
    have hD_eq : NumberField.discr K = (p : ℤ) ^ 2 * k ^ 2 := by rw [hm, hk]; ring
    have hk_mod : k ^ 2 % 4 = 0 ∨ k ^ 2 % 4 = 1 := by
      have h4 : k % 4 = 0 ∨ k % 4 = 1 ∨ k % 4 = 2 ∨ k % 4 = 3 := by omega
      rcases h4 with h | h | h | h <;>
        [left; right; left; right] <;> (rw [sq, Int.mul_emod, h]; decide)
    exact (Int.isFundamentalDiscr_iff_forall_prime.mp hD_fund).2 p hp ⟨k ^ 2, hD_eq, hk_mod⟩
  exact ⟨hD_pos, hD_fund, hD_nsq⟩

private lemma reducedForm_roots_pos {D a b c : ℤ} (hD_pos : 0 < D)
    (hf : (a, b, c) ∈ PaperLib.NumberTheory.reducedFormFinset D) :
    0 < ((b : ℝ) + Real.sqrt (D : ℝ)) / (2 * (a : ℝ)) ∧
      0 < ((b : ℝ) - Real.sqrt (D : ℝ)) / (2 * (a : ℝ)) := by
  obtain ⟨ha, hb, _, _, hb2, _⟩ := (PaperLib.NumberTheory.mem_reducedFormFinset hD_pos).mp hf
  have haR : (0 : ℝ) < (a : ℝ) := by exact_mod_cast ha
  have hbR : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb
  have hD_R : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD_pos
  have hsq : Real.sqrt (D : ℝ) < (b : ℝ) := by
    have h1 : (D : ℝ) < (b : ℝ) ^ 2 := by exact_mod_cast hb2
    nlinarith [Real.sq_sqrt hD_R.le, Real.sqrt_nonneg (D : ℝ)]
  exact ⟨div_pos (by linarith [Real.sqrt_nonneg (D : ℝ)]) (by linarith),
    div_pos (by linarith) (by linarith)⟩

private lemma reducedForm_cone_eval {D a b c : ℤ} (hD_pos : 0 < D)
    (hf : (a, b, c) ∈ PaperLib.NumberTheory.reducedFormFinset D) (p q : ℕ) :
    let α := ((b : ℝ) + Real.sqrt (D : ℝ)) / (2 * (a : ℝ))
    let β := ((b : ℝ) - Real.sqrt (D : ℝ)) / (2 * (a : ℝ))
    (a : ℝ) * ((((p + 1 : ℕ) : ℝ) + (q : ℝ) * α) * (((p + 1 : ℕ) : ℝ) + (q : ℝ) * β)) =
      (a : ℝ) * ((p + 1 : ℕ) : ℝ) ^ 2 + (b : ℝ) * ((p + 1 : ℕ) : ℝ) * (q : ℝ) +
        (c : ℝ) * (q : ℝ) ^ 2 := by
  obtain ⟨ha, _, _, hdisc, _, _⟩ := (PaperLib.NumberTheory.mem_reducedFormFinset hD_pos).mp hf
  have haR : (a : ℝ) ≠ 0 := Int.cast_ne_zero.mpr ha.ne'
  have hdiscR : (b : ℝ) ^ 2 - 4 * (a : ℝ) * (c : ℝ) = (D : ℝ) := by exact_mod_cast hdisc
  have hsq : Real.sqrt (D : ℝ) ^ 2 = (D : ℝ) := Real.sq_sqrt (by exact_mod_cast hD_pos.le)
  dsimp only
  field_simp [haR]
  linear_combination (q : ℝ) ^ 2 * (hdiscR - hsq)

private lemma shintaniConeZeta_neg_one_reducedForm {D a b c : ℤ} (hD_pos : 0 < D)
    (hf : (a, b, c) ∈ PaperLib.NumberTheory.reducedFormFinset D) :
    (a : ℂ) * PaperLib.NumberTheory.shintaniConeZeta
        (((b : ℝ) + Real.sqrt (D : ℝ)) / (2 * (a : ℝ)))
        (((b : ℝ) - Real.sqrt (D : ℝ)) / (2 * (a : ℝ))) (-1) =
      ((((b : ℚ) ^ 3 - 6 * (a : ℚ) * (b : ℚ) * (c : ℚ)) / (1440 * (a : ℚ) ^ 2) +
        ((b : ℚ) ^ 3 - 6 * (a : ℚ) * (b : ℚ) * (c : ℚ)) / (1440 * (c : ℚ) ^ 2) +
        (b : ℚ) / 144 : ℚ) : ℂ) := by
  obtain ⟨hα, hβ⟩ := reducedForm_roots_pos hD_pos hf
  obtain ⟨ha, _, hc, hdisc, _, _⟩ := (PaperLib.NumberTheory.mem_reducedFormFinset hD_pos).mp hf
  rw [PaperLib.NumberTheory.shintaniConeZeta_neg_one hα hβ]
  have haR : (a : ℝ) ≠ 0 := Int.cast_ne_zero.mpr ha.ne'
  have hcR : (c : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hc.ne'
  have hdiscR : (b : ℝ) ^ 2 - 4 * (a : ℝ) * (c : ℝ) = (D : ℝ) := by exact_mod_cast hdisc
  have hsq : Real.sqrt (D : ℝ) ^ 2 = (D : ℝ) := Real.sq_sqrt (by exact_mod_cast hD_pos.le)
  set αf := ((b : ℝ) + Real.sqrt (D : ℝ)) / (2 * (a : ℝ))
  set βf := ((b : ℝ) - Real.sqrt (D : ℝ)) / (2 * (a : ℝ))
  have hsum : αf + βf = (b : ℝ) / (a : ℝ) := by dsimp only [αf, βf]; ring
  have hprod : αf * βf = (c : ℝ) / (a : ℝ) := by
    dsimp only [αf, βf]; field_simp [haR]; linear_combination hdiscR - hsq
  have hreal :
      (a : ℝ) * (((αf + βf) ^ 3 - 6 * (αf + βf) * αf * βf) / 1440 +
        ((αf + βf) ^ 3 - 6 * (αf + βf) * αf * βf) / (1440 * αf ^ 2 * βf ^ 2) +
        (αf + βf) / 144) =
      (((b : ℝ) ^ 3 - 6 * (a : ℝ) * (b : ℝ) * (c : ℝ)) / (1440 * (a : ℝ) ^ 2) +
        ((b : ℝ) ^ 3 - 6 * (a : ℝ) * (b : ℝ) * (c : ℝ)) / (1440 * (c : ℝ) ^ 2) +
        (b : ℝ) / 144) := by
    rw [show 6 * (αf + βf) * αf * βf = 6 * (αf + βf) * (αf * βf) by ring,
      show 1440 * αf ^ 2 * βf ^ 2 = 1440 * (αf * βf) ^ 2 by ring, hsum, hprod]
    field_simp [haR, hcR]
  have hcast : ((a : ℂ)) = ((a : ℝ) : ℂ) := by norm_cast
  rw [hcast, ← Complex.ofReal_mul, hreal]
  push_cast
  rfl

private lemma dedekindZetaC_eq_shintani_of_real_gt_one
    (K : Type*) [Field K] [NumberField K] [IsTotallyReal K]
    (hK : Module.finrank ℚ K = 2) {σ : ℝ} (hσ : 1 < σ) :
    let D := NumberField.discr K
    let S := PaperLib.NumberTheory.reducedFormFinset D
    TauCeti.LFunctions.dedekindZetaC K (σ : ℂ) =
      ∑ f ∈ S, (f.1 : ℂ) ^ (-(σ : ℂ)) *
        PaperLib.NumberTheory.shintaniConeZeta
          (((f.2.1 : ℝ) + Real.sqrt (D : ℝ)) / (2 * (f.1 : ℝ)))
          (((f.2.1 : ℝ) - Real.sqrt (D : ℝ)) / (2 * (f.1 : ℝ))) (σ : ℂ) := by
  classical
  dsimp only
  set D := NumberField.discr K
  set S := PaperLib.NumberTheory.reducedFormFinset D
  obtain ⟨hD_pos, hD_fund, hD_nsq⟩ := realQuad_discr_props K hK
  have hσ_ne1 : (σ : ℂ) ≠ 1 := fun h ↦ by
    have := congrArg Complex.re h; simp at this; linarith
  have hlhs_series :
      TauCeti.LFunctions.dedekindZetaC K (σ : ℂ) =
        ((∑' n : ℕ, if n = 0 then (0 : ℝ) else
          (TauCeti.dedekindZetaCoeff K n : ℝ) * (n : ℝ) ^ (-σ) : ℝ) : ℂ) := by
    rw [TauCeti.LFunctions.dedekindZetaC_eq_riemannZeta_mul_LFunction hK hσ_ne1,
      ← TauCeti.NumberField.dedekindZeta_eq_riemannZeta_mul_LFunction hK (by simpa using hσ),
      TauCeti.dedekindZeta_eq_LSeries_dedekindZetaCoeff K (σ : ℂ), LSeries, Complex.ofReal_tsum]
    refine tsum_congr fun n ↦ ?_
    by_cases hn : n = 0
    · simp [hn]
    · simp only [hn, ↓reduceIte, LSeries.term_of_ne_zero hn, Complex.ofReal_mul]
      rw [Complex.ofReal_cpow (Nat.cast_nonneg n), Complex.ofReal_neg, Complex.cpow_neg,
        div_eq_mul_inv]
      norm_cast
  let α : ℤ × ℤ × ℤ → ℝ := fun f ↦ ((f.2.1 : ℝ) + Real.sqrt (D : ℝ)) / (2 * (f.1 : ℝ))
  let β : ℤ × ℤ × ℤ → ℝ := fun f ↦ ((f.2.1 : ℝ) - Real.sqrt (D : ℝ)) / (2 * (f.1 : ℝ))
  let term : (ℤ × ℤ × ℤ) → ℕ → ℕ → ℝ := fun f p q ↦
    ((((p + 1 : ℕ) : ℝ) + (q : ℝ) * α f) * (((p + 1 : ℕ) : ℝ) + (q : ℝ) * β f)) ^ (-σ)
  have hrhs_series :
      ∑ f ∈ S, (f.1 : ℂ) ^ (-(σ : ℂ)) *
        PaperLib.NumberTheory.shintaniConeZeta (α f) (β f) (σ : ℂ) =
      ((∑ f ∈ S, (f.1 : ℝ) ^ (-σ) * ∑' p : ℕ, ∑' q : ℕ, term f p q : ℝ) : ℂ) := by
    rw [Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun f hf ↦ ?_
    obtain ⟨hα, hβ⟩ := reducedForm_roots_pos hD_pos hf
    obtain ⟨ha, _, _, _, _, _⟩ := (PaperLib.NumberTheory.mem_reducedFormFinset hD_pos).mp hf
    have haR : (0 : ℝ) ≤ (f.1 : ℝ) := by exact_mod_cast ha.le
    rw [PaperLib.NumberTheory.shintaniConeZeta_eq_tsum_of_real_gt_one hα hβ hσ,
      Complex.ofReal_mul, Complex.ofReal_cpow haR, Complex.ofReal_neg]
    push_cast
    simp only [term, α, β, Nat.cast_add, Nat.cast_one]
    rfl
  rw [hlhs_series, hrhs_series]
  congr 1
  let lhsTerm : ℕ → ℝ := fun n ↦
    if n = 0 then 0 else (TauCeti.dedekindZetaCoeff K n : ℝ) * (n : ℝ) ^ (-σ)
  have hlhs_nn : ∀ n, 0 ≤ lhsTerm n := fun n ↦ by
    dsimp only [lhsTerm]
    split_ifs
    · exact le_rfl
    · exact mul_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  have hlhs_sum : Summable lhsTerm := by
    have hsumC : LSeriesSummable (fun n ↦ (TauCeti.dedekindZetaCoeff K n : ℂ)) (σ : ℂ) :=
      (TauCeti.LSeriesSummable_dedekindZetaCoeff_iff K).mpr (by simpa using hσ)
    refine hsumC.norm.congr fun n ↦ ?_
    dsimp only [lhsTerm]
    rw [LSeries.norm_term_eq]
    by_cases hn : n = 0
    · simp [hn]
    · simp only [hn, ↓reduceIte, Complex.norm_natCast, Complex.ofReal_re,
        Real.rpow_neg (Nat.cast_nonneg n), div_eq_mul_inv]
  let Q : (ℤ × ℤ × ℤ) → ℕ → ℕ → ℕ := fun f p q ↦
    (f.1 * ((p + 1 : ℕ) : ℤ) ^ 2 + f.2.1 * ((p + 1 : ℕ) : ℤ) * (q : ℤ) +
      f.2.2 * (q : ℤ) ^ 2).toNat
  have hQ_pos : ∀ f ∈ S, ∀ p q : ℕ, 0 < Q f p q := fun f hf p q ↦ by
    obtain ⟨ha, hb, hc, _, _, _⟩ := (PaperLib.NumberTheory.mem_reducedFormFinset hD_pos).mp hf
    have h1 : (0 : ℤ) < f.1 * ((p + 1 : ℕ) : ℤ) ^ 2 := by positivity
    have h2 : (0 : ℤ) ≤ f.2.1 * ((p + 1 : ℕ) : ℤ) * (q : ℤ) := by positivity
    have h3 : (0 : ℤ) ≤ f.2.2 * (q : ℤ) ^ 2 := by positivity
    dsimp only [Q]; omega
  have hQ_rpow : ∀ f ∈ S, ∀ p q : ℕ,
      (Q f p q : ℝ) ^ (-σ) = (f.1 : ℝ) ^ (-σ) * term f p q := fun f hf p q ↦ by
    obtain ⟨ha, hb, hc, _, _, _⟩ := (PaperLib.NumberTheory.mem_reducedFormFinset hD_pos).mp hf
    obtain ⟨hα, hβ⟩ := reducedForm_roots_pos hD_pos hf
    have hnn : (0 : ℤ) ≤ f.1 * ((p + 1 : ℕ) : ℤ) ^ 2 +
        f.2.1 * ((p + 1 : ℕ) : ℤ) * (q : ℤ) + f.2.2 * (q : ℤ) ^ 2 := by positivity
    have hcastR : (Q f p q : ℝ) = (f.1 : ℝ) * ((p + 1 : ℕ) : ℝ) ^ 2 +
        (f.2.1 : ℝ) * ((p + 1 : ℕ) : ℝ) * (q : ℝ) + (f.2.2 : ℝ) * (q : ℝ) ^ 2 := by
      have h1 : ((Q f p q : ℕ) : ℝ) = (((Q f p q : ℕ) : ℤ) : ℝ) := by norm_cast
      rw [h1, Int.toNat_of_nonneg hnn]; push_cast; ring
    rw [hcastR, ← reducedForm_cone_eval hD_pos hf p q,
      Real.mul_rpow (by exact_mod_cast ha.le) (by positivity)]
  let g : (↑S × (ℕ × ℕ)) → ℕ := fun x ↦ Q x.1.val x.2.1 x.2.2
  have henn_eq :
      (∑' n : ℕ, ENNReal.ofReal (lhsTerm n)) =
        ∑ f ∈ S, ENNReal.ofReal ((f.1 : ℝ) ^ (-σ)) *
          ∑' p : ℕ, ∑' q : ℕ, ENNReal.ofReal (term f p q) := by
    have hfib := tsum_fiberwise (fun x : ↑S × (ℕ × ℕ) ↦ ENNReal.ofReal ((g x : ℝ) ^ (-σ))) g
    have hlhs_fib :
        ∑' n : ℕ, ∑' x : {x : ↑S × (ℕ × ℕ) // g x = n}, ENNReal.ofReal ((g x.val : ℝ) ^ (-σ)) =
        ∑' n : ℕ, ENNReal.ofReal (lhsTerm n) := by
      refine tsum_congr fun n ↦ ?_
      by_cases hn : n = 0
      · subst hn
        let _ : IsEmpty {x : ↑S × (ℕ × ℕ) // g x = 0} :=
          ⟨fun x ↦ (hQ_pos x.val.1.val x.val.1.property x.val.2.1 x.val.2.2).ne' x.property⟩
        simp [lhsTerm]
      · have hn_pos : 0 < n := Nat.pos_of_ne_zero hn
        let F := S.sigma fun f ↦ (Finset.Icc 1 n ×ˢ Finset.range (n + 1)).filter fun pq ↦
          f.1 * (pq.1 : ℤ) ^ 2 + f.2.1 * (pq.1 : ℤ) * (pq.2 : ℤ) +
            f.2.2 * (pq.2 : ℤ) ^ 2 = (n : ℤ)
        have hF_card : F.card = TauCeti.dedekindZetaCoeff K n := by
          apply Nat.cast_injective (R := ℤ)
          rw [Finset.card_sigma, Nat.cast_sum,
            TauCeti.NumberField.dedekindZetaCoeff_eq_sum_divisors hK hn]
          exact
            (PaperLib.NumberTheory.sum_divisors_fundamentalDiscriminantChar_eq_card_reducedForm_repr
              hD_pos hD_fund hD_nsq hn_pos).symm
        let e : {x : ↑S × (ℕ × ℕ) // g x = n} ≃ ↑F :=
          { toFun := fun x ↦
              ⟨⟨x.val.1.val, (x.val.2.1 + 1, x.val.2.2)⟩, by
                rcases x with ⟨⟨⟨f, hf⟩, ⟨p, q⟩⟩, hgx⟩
                obtain ⟨ha, hb, hc, _, _, _⟩ :=
                  (PaperLib.NumberTheory.mem_reducedFormFinset hD_pos).mp hf
                have hnn : (0 : ℤ) ≤ f.1 * ((p + 1 : ℕ) : ℤ) ^ 2 +
                    f.2.1 * ((p + 1 : ℕ) : ℤ) * (q : ℤ) + f.2.2 * (q : ℤ) ^ 2 := by positivity
                have hrep : f.1 * ((p + 1 : ℕ) : ℤ) ^ 2 +
                    f.2.1 * ((p + 1 : ℕ) : ℤ) * (q : ℤ) + f.2.2 * (q : ℤ) ^ 2 = (n : ℤ) := by
                  have h1 : ((Q f p q : ℕ) : ℤ) = (n : ℤ) := by exact_mod_cast hgx
                  rwa [Int.toNat_of_nonneg hnn] at h1
                have ha1 : 1 ≤ f.1 := Int.add_one_le_iff.mpr ha
                have hc1 : 1 ≤ f.2.2 := Int.add_one_le_iff.mpr hc
                have hsqp : ((p + 1 : ℕ) : ℤ) ≤ ((p + 1 : ℕ) : ℤ) ^ 2 := by
                  exact_mod_cast Nat.le_self_pow (by decide : 2 ≠ 0) (p + 1)
                have hsqq : (q : ℤ) ≤ (q : ℤ) ^ 2 := by
                  exact_mod_cast Nat.le_self_pow (by decide : 2 ≠ 0) q
                have h1p : ((p + 1 : ℕ) : ℤ) ^ 2 ≤ f.1 * ((p + 1 : ℕ) : ℤ) ^ 2 :=
                  le_mul_of_one_le_left (sq_nonneg _) ha1
                have h1q : (q : ℤ) ^ 2 ≤ f.2.2 * (q : ℤ) ^ 2 :=
                  le_mul_of_one_le_left (sq_nonneg _) hc1
                have h2 : 0 ≤ f.2.1 * ((p + 1 : ℕ) : ℤ) * (q : ℤ) := by positivity
                have h3 : 0 ≤ f.2.2 * (q : ℤ) ^ 2 := by positivity
                have h4 : 0 ≤ f.1 * ((p + 1 : ℕ) : ℤ) ^ 2 := by positivity
                rw [Finset.mem_sigma, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc,
                  Finset.mem_range]
                dsimp only
                exact ⟨hf, ⟨⟨by omega, by omega⟩, by omega⟩, hrep⟩⟩
            invFun := fun y ↦
              ⟨⟨⟨y.val.1, (Finset.mem_sigma.mp y.property).1⟩, (y.val.2.1 - 1, y.val.2.2)⟩, by
                have hy := y.property
                rw [Finset.mem_sigma, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc,
                  Finset.mem_range] at hy
                dsimp only [g, Q]
                rw [Nat.sub_add_cancel hy.2.1.1.1, hy.2.2]
                exact Int.toNat_natCast n⟩
            left_inv := fun x ↦ by
              rcases x with ⟨⟨⟨f, hf⟩, ⟨p, q⟩⟩, hgx⟩
              apply Subtype.ext; simp
            right_inv := fun y ↦ by
              rcases y with ⟨⟨f, ⟨p, q⟩⟩, hy⟩
              have hp1 : 1 ≤ p := by
                rw [Finset.mem_sigma, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hy
                exact hy.2.1.1.1
              apply Subtype.ext
              exact Sigma.ext rfl (heq_of_eq (Prod.ext (Nat.sub_add_cancel hp1) rfl)) }
        have hconst :
            ∑' x : {x : ↑S × (ℕ × ℕ) // g x = n}, ENNReal.ofReal ((g x.val : ℝ) ^ (-σ)) =
            ∑' _ : ↑F, ENNReal.ofReal ((n : ℝ) ^ (-σ)) := by
          rw [← e.tsum_eq]; exact tsum_congr fun x ↦ by rw [x.property]
        rw [hconst, tsum_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_coe, hF_card,
          nsmul_eq_mul]
        simp only [lhsTerm, hn, ↓reduceIte]
        rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
    have hrhs_fib :
        ∑' x : ↑S × (ℕ × ℕ), ENNReal.ofReal ((g x : ℝ) ^ (-σ)) =
        ∑ f ∈ S, ENNReal.ofReal ((f.1 : ℝ) ^ (-σ)) *
          ∑' p : ℕ, ∑' q : ℕ, ENNReal.ofReal (term f p q) := by
      rw [tsum_prod', tsum_fintype, Finset.univ_eq_attach, ← Finset.sum_attach S]
      refine Finset.sum_congr rfl fun f _ ↦ ?_
      rw [tsum_prod', ← ENNReal.tsum_mul_left]
      refine tsum_congr fun p ↦ ?_
      rw [← ENNReal.tsum_mul_left]
      refine tsum_congr fun q ↦ ?_
      obtain ⟨ha, _, _, _, _, _⟩ :=
        (PaperLib.NumberTheory.mem_reducedFormFinset hD_pos).mp f.property
      dsimp only [g]
      rw [hQ_rpow f.val f.property p q,
        ENNReal.ofReal_mul (Real.rpow_nonneg (by exact_mod_cast ha.le) _)]
    exact hlhs_fib.symm.trans (hfib.trans hrhs_fib)
  have hlhs_enn :
      ENNReal.ofReal (∑' n : ℕ, lhsTerm n) = ∑' n : ℕ, ENNReal.ofReal (lhsTerm n) :=
    ENNReal.ofReal_tsum_of_nonneg hlhs_nn hlhs_sum
  have hrhs_ne_top :
      ∑ f ∈ S, ENNReal.ofReal ((f.1 : ℝ) ^ (-σ)) *
        ∑' p : ℕ, ∑' q : ℕ, ENNReal.ofReal (term f p q) ≠ ⊤ := by
    rw [← henn_eq, ← hlhs_enn]; exact ENNReal.ofReal_ne_top
  have hterm_nn : ∀ f ∈ S, ∀ p q : ℕ, 0 ≤ term f p q := fun f hf p q ↦ by
    obtain ⟨hα, hβ⟩ := reducedForm_roots_pos hD_pos hf
    exact Real.rpow_nonneg (by positivity) _
  have hrhs_enn :
      ENNReal.ofReal (∑ f ∈ S, (f.1 : ℝ) ^ (-σ) * ∑' p : ℕ, ∑' q : ℕ, term f p q) =
      ∑ f ∈ S, ENNReal.ofReal ((f.1 : ℝ) ^ (-σ)) *
        ∑' p : ℕ, ∑' q : ℕ, ENNReal.ofReal (term f p q) := by
    have hf_ne_top : ∀ f ∈ S,
        ∑' p : ℕ, ∑' q : ℕ, ENNReal.ofReal (term f p q) ≠ ⊤ := fun f hf htop ↦ by
      have hmul_ne := ne_top_of_le_ne_top hrhs_ne_top
        (Finset.single_le_sum (fun _ _ ↦ zero_le) hf)
      obtain ⟨ha, _, _, _, _, _⟩ := (PaperLib.NumberTheory.mem_reducedFormFinset hD_pos).mp hf
      have ha_pos : (0 : ℝ) < (f.1 : ℝ) ^ (-σ) := Real.rpow_pos_of_pos (by exact_mod_cast ha) _
      rw [htop, ENNReal.mul_top (ENNReal.ofReal_pos.mpr ha_pos).ne'] at hmul_ne
      exact hmul_ne rfl
    rw [ENNReal.ofReal_sum_of_nonneg (s := S) (fun f hf ↦ by
      obtain ⟨ha, _, _, _, _, _⟩ := (PaperLib.NumberTheory.mem_reducedFormFinset hD_pos).mp hf
      exact mul_nonneg (Real.rpow_nonneg (by exact_mod_cast ha.le) _)
        (tsum_nonneg fun p ↦ tsum_nonneg fun q ↦ hterm_nn f hf p q))]
    refine Finset.sum_congr rfl fun f hf ↦ ?_
    obtain ⟨ha, _, _, _, _, _⟩ := (PaperLib.NumberTheory.mem_reducedFormFinset hD_pos).mp hf
    rw [ENNReal.ofReal_mul (Real.rpow_nonneg (by exact_mod_cast ha.le) _)]
    congr 1
    have hq_enn : ∀ p : ℕ,
        ENNReal.ofReal (∑' q : ℕ, term f p q) = ∑' q : ℕ, ENNReal.ofReal (term f p q) := fun p ↦ by
      have hp_ne : ∑' q : ℕ, ENNReal.ofReal (term f p q) ≠ ⊤ :=
        ne_top_of_le_ne_top (hf_ne_top f hf)
          (le_tsum (fun p' ↦ ∑' q : ℕ, ENNReal.ofReal (term f p' q)) p)
      have hsum_q : Summable (term f p) :=
        (ENNReal.summable_toReal hp_ne).congr fun q ↦ ENNReal.toReal_ofReal (hterm_nn f hf p q)
      exact ENNReal.ofReal_tsum_of_nonneg (hterm_nn f hf p) hsum_q
    have hp_ne2 : ∑' p : ℕ, ENNReal.ofReal (∑' q : ℕ, term f p q) ≠ ⊤ := by
      simpa only [hq_enn] using hf_ne_top f hf
    have hsum_p : Summable fun p : ℕ ↦ ∑' q : ℕ, term f p q :=
      (ENNReal.summable_toReal hp_ne2).congr fun p ↦
        ENNReal.toReal_ofReal (tsum_nonneg fun q ↦ hterm_nn f hf p q)
    rw [ENNReal.ofReal_tsum_of_nonneg (fun p ↦ tsum_nonneg fun q ↦ hterm_nn f hf p q) hsum_p]
    exact tsum_congr hq_enn
  exact (ENNReal.ofReal_eq_ofReal_iff (tsum_nonneg hlhs_nn) (Finset.sum_nonneg fun f hf ↦ by
    obtain ⟨ha, _, _, _, _, _⟩ := (PaperLib.NumberTheory.mem_reducedFormFinset hD_pos).mp hf
    exact mul_nonneg (Real.rpow_nonneg (by exact_mod_cast ha.le) _)
      (tsum_nonneg fun p ↦ tsum_nonneg fun q ↦ hterm_nn f hf p q))).mp
    (hlhs_enn.trans (henn_eq.trans hrhs_enn.symm))

/-- **Siegel–Zagier divisor-sum formula for $\zeta_K(-1)$** (C. L. Siegel, *Nachr. Akad. Wiss.
Göttingen Math.-Phys. Kl. II* **10** (1969), pp. 87–102; D. Zagier, *L'Enseignement Mathématique*
(2), vol. 22 (1976), pp. 55–95, p. 76; see also D. Zagier, *Zetafunktionen und quadratische
Körper*, Springer-Verlag, Berlin, 1981, §9, Satz 2): for every real quadratic number field $K$ of
discriminant $D = \mathrm{discr}(K)$,
$\zeta_K(-1) = \frac{1}{60} \sum_{|b| < \sqrt{D},\, b^2 \equiv D \pmod{4}}
\sigma_1((D - b^2)/4)$. -/
theorem dedekindZetaC_neg_one_eq_siegel_zagier
    (K : Type*) [Field K] [NumberField K] [IsTotallyReal K]
    (hK : Module.finrank ℚ K = 2) :
    TauCeti.LFunctions.dedekindZetaC K (-1) =
      (1 / 60 : ℂ) *
        ∑ᶠ b : {b : ℤ // |(b : ℝ)| < Real.sqrt (NumberField.discr K : ℝ) ∧
            b ^ 2 ≡ NumberField.discr K [ZMOD 4]},
          (ArithmeticFunction.sigma 1 ((NumberField.discr K - b.val ^ 2) / 4).toNat : ℂ) := by
  classical
  set D := NumberField.discr K
  set S := PaperLib.NumberTheory.reducedFormFinset D
  obtain ⟨hD_pos, hD_fund, hD_nsq⟩ := realQuad_discr_props K hK
  let Ω : Set ℂ := {s : ℂ | -(3 / 2 : ℝ) < s.re ∧ s ≠ 1 ∧ s ≠ 1 / 2 ∧ s ≠ -(1 / 2)}
  let F : ℂ → ℂ := fun s ↦
    ∑ f ∈ S, (f.1 : ℂ) ^ (-s) *
      PaperLib.NumberTheory.shintaniConeZeta
        (((f.2.1 : ℝ) + Real.sqrt (D : ℝ)) / (2 * (f.1 : ℝ)))
        (((f.2.1 : ℝ) - Real.sqrt (D : ℝ)) / (2 * (f.1 : ℝ))) s
  have hΩ_open : IsOpen Ω := by
    have h1 : IsOpen {s : ℂ | -(3 / 2 : ℝ) < s.re} :=
      isOpen_lt continuous_const Complex.continuous_re
    have h2 : IsOpen ({(1 : ℂ), (1 / 2 : ℂ), -(1 / 2 : ℂ)}ᶜ) :=
      (isClosed_singleton.union (isClosed_singleton.union isClosed_singleton)).isOpen_compl
    convert h1.inter h2 using 1
    ext s; simp [Ω, not_or]
  have hζ_an : AnalyticOnNhd ℂ (TauCeti.LFunctions.dedekindZetaC K) Ω := by
    rw [Complex.analyticOnNhd_iff_differentiableOn hΩ_open]
    intro s hs
    let χ : DirichletCharacter ℂ (NumberField.discr K).natAbs :=
      (TauCeti.Multiquadratic.fundamentalDiscriminantChar (NumberField.discr K)
        hD_fund).ringHomComp (Int.castRingHom ℂ)
    have hdiff_prod : DifferentiableAt ℂ (fun z ↦ riemannZeta z * χ.LFunction z) s :=
      (differentiableAt_riemannZeta hs.2.1).mul (χ.differentiableAt_LFunction s (Or.inl hs.2.1))
    have hev : (fun z ↦ riemannZeta z * χ.LFunction z) =ᶠ[nhds s]
        TauCeti.LFunctions.dedekindZetaC K := by
      filter_upwards [isOpen_ne.mem_nhds hs.2.1] with z hz
      exact (TauCeti.LFunctions.dedekindZetaC_eq_riemannZeta_mul_LFunction hK hz).symm
    exact (hdiff_prod.congr_of_eventuallyEq hev.symm).differentiableWithinAt
  have hF_an : AnalyticOnNhd ℂ F Ω := by
    refine Finset.analyticOnNhd_fun_sum S fun f hf ↦ ?_
    obtain ⟨hα, hβ⟩ := reducedForm_roots_pos hD_pos hf
    obtain ⟨ha, _, _, _, _, _⟩ := (PaperLib.NumberTheory.mem_reducedFormFinset hD_pos).mp hf
    have haC : (f.1 : ℂ) ≠ 0 := Int.cast_ne_zero.mpr ha.ne'
    have hpow_an : AnalyticOnNhd ℂ (fun s : ℂ ↦ (f.1 : ℂ) ^ (-s)) Ω := by
      have heq : (fun s : ℂ ↦ (f.1 : ℂ) ^ (-s)) =
          fun s : ℂ ↦ Complex.exp (Complex.log (f.1 : ℂ) * (-s)) := by
        ext s; exact Complex.cpow_def_of_ne_zero haC (-s)
      rw [heq]; intro s _; exact (analyticAt_const.mul analyticAt_id.neg).cexp
    exact hpow_an.mul (PaperLib.NumberTheory.analyticOnNhd_shintaniConeZeta hα hβ)
  have hfreq : ∃ᶠ z in nhdsWithin (2 : ℂ) {(2 : ℂ)}ᶜ,
      TauCeti.LFunctions.dedekindZetaC K z = F z := by
    rw [Filter.frequently_iff]
    intro U hU
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhdsWithin_iff.mp hU
    let σ : ℝ := 2 + ε / 2
    have hmem : (σ : ℂ) ∈ U := hball ⟨by
      rw [Metric.mem_ball, Complex.dist_eq]
      have hsub : (σ : ℂ) - 2 = ((ε / 2 : ℝ) : ℂ) := by push_cast [σ]; ring
      rw [hsub, Complex.norm_of_nonneg (by linarith : (0 : ℝ) ≤ ε / 2)]
      linarith, fun h ↦ by
      have := congrArg Complex.re h; simp [σ] at this; linarith⟩
    exact ⟨(σ : ℂ), hmem,
      dedekindZetaC_eq_shintani_of_real_gt_one K hK (by dsimp only [σ]; linarith)⟩
  have heq_neg1 : TauCeti.LFunctions.dedekindZetaC K (-1) = F (-1) :=
    hζ_an.eqOn_of_preconnected_of_frequently_eq hF_an
      PaperLib.NumberTheory.isPreconnected_shintaniDomain
      ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩ hfreq
      ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩
  rw [heq_neg1]
  -- Evaluate F (-1) via shintaniConeZeta_neg_one and Zagier telescoping
  have hF_eval : F (-1) =
      ((∑ f ∈ S,
          (((f.2.1 : ℚ) ^ 3 - 6 * (f.1 : ℚ) * (f.2.1 : ℚ) * (f.2.2 : ℚ)) /
              (1440 * (f.1 : ℚ) ^ 2) +
            ((f.2.1 : ℚ) ^ 3 - 6 * (f.1 : ℚ) * (f.2.1 : ℚ) * (f.2.2 : ℚ)) /
              (1440 * (f.2.2 : ℚ) ^ 2) +
            (f.2.1 : ℚ) / 144) : ℚ) : ℂ) := by
    dsimp only [F]
    rw [Rat.cast_sum]
    refine Finset.sum_congr rfl fun f hf ↦ ?_
    rw [neg_neg, Complex.cpow_one]
    exact shintaniConeZeta_neg_one_reducedForm hD_pos hf
  rw [hF_eval, PaperLib.NumberTheory.sum_reducedForm_shintaniNegOne_eq_siegelZagier hD_pos hD_nsq]
  have hSZ :
      (1 / 60 : ℚ) *
        ∑ k ∈ (Finset.Icc (-D) D).filter (fun k : ℤ ↦ k ^ 2 < D ∧ k ^ 2 ≡ D [ZMOD 4]),
          (ArithmeticFunction.sigma 1 ((D - k ^ 2) / 4).toNat : ℚ) =
      siegelZagierZetaFormula D := by
    rw [siegelZagierZetaFormula_eq_sum_Icc D, Int.natAbs_of_nonneg hD_pos.le]
  rw [hSZ]
  let _ : Finite {b : ℤ // |(b : ℝ)| < Real.sqrt (D : ℝ) ∧ b ^ 2 ≡ D [ZMOD 4]} :=
    finite_siegelZagierSubtype D
  let _ : Fintype {b : ℤ // |(b : ℝ)| < Real.sqrt (D : ℝ) ∧ b ^ 2 ≡ D [ZMOD 4]} :=
    Fintype.ofFinite _
  rw [siegelZagierZetaFormula_def, Rat.cast_mul, finsum_eq_sum_of_fintype,
    finsum_eq_sum_of_fintype, Rat.cast_sum]
  push_cast
  norm_num

/-- Identification of `TauCeti.LFunctions.dedekindZetaC K (-1)` with the cast of the rational
divisor sum `NumberField.siegelZagierZetaFormula (NumberField.discr K)` for every real quadratic
number field `K`. -/
theorem dedekindZetaC_neg_one_eq_siegelZagierZetaFormula
    (K : Type*) [Field K] [NumberField K] [IsTotallyReal K]
    (hK : Module.finrank ℚ K = 2) :
    TauCeti.LFunctions.dedekindZetaC K (-1) =
      (siegelZagierZetaFormula (NumberField.discr K) : ℂ) := by
  classical
  let _ : Finite {b : ℤ // |(b : ℝ)| < Real.sqrt (NumberField.discr K : ℝ) ∧
      b ^ 2 ≡ NumberField.discr K [ZMOD 4]} :=
    finite_siegelZagierSubtype (NumberField.discr K)
  let _ : Fintype {b : ℤ // |(b : ℝ)| < Real.sqrt (NumberField.discr K : ℝ) ∧
      b ^ 2 ≡ NumberField.discr K [ZMOD 4]} :=
    Fintype.ofFinite _
  rw [dedekindZetaC_neg_one_eq_siegel_zagier K hK, siegelZagierZetaFormula_def, Rat.cast_mul,
    finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype, Rat.cast_sum]
  push_cast
  norm_num

/-- **Class-group sum identity at $s = -1$**: summing the partial Dedekind zeta values
`TauCeti.LFunctions.partialZeta (Modulus.one K) (oneEquivClassGroup.symm A) (-1)` over all
$A \in \mathrm{Cl}(\mathcal{O}_K)$ recovers
`NumberField.siegelZagierZetaFormula (NumberField.discr K)`. -/
theorem sum_partialDedekindZetaC_neg_one_eq_siegel_zagier
    (K : Type*) [Field K] [NumberField K] [IsTotallyReal K]
    (hK : Module.finrank ℚ K = 2) :
    ∑ A : ClassGroup (𝓞 K),
      TauCeti.LFunctions.partialZeta (TauCeti.GlobalNumberFields.Modulus.one K)
        (TauCeti.GlobalNumberFields.oneEquivClassGroup.symm A) (-1) =
      (siegelZagierZetaFormula (NumberField.discr K) : ℂ) := by
  let _ : Fintype (TauCeti.GlobalNumberFields.RayClassGroup
      (TauCeti.GlobalNumberFields.Modulus.one K)) :=
    Fintype.ofEquiv (ClassGroup (𝓞 K))
      TauCeti.GlobalNumberFields.oneEquivClassGroup.symm.toEquiv
  exact (Fintype.sum_equiv TauCeti.GlobalNumberFields.oneEquivClassGroup.symm.toEquiv _
      (fun c ↦ TauCeti.LFunctions.partialZeta (TauCeti.GlobalNumberFields.Modulus.one K) c (-1))
      fun _ ↦ rfl).trans <|
    (TauCeti.LFunctions.sum_partialZeta_of_modulus_one (by norm_num : (-1 : ℂ) ≠ 1)).trans
      (dedekindZetaC_neg_one_eq_siegelZagierZetaFormula K hK)

/-- **Even-discriminant Siegel–Zagier formula at $s = -1$**: when a real quadratic number field $K$
has discriminant $D = 4d$ with $0 < d$,
$\zeta_K(-1) = \frac{1}{60} \sum_{|\ell| < \sqrt{d}} \sigma_1(d - \ell^2)$. -/
theorem dedekindZetaC_neg_one_of_discr_eq_four_mul
    (K : Type*) [Field K] [NumberField K] [IsTotallyReal K]
    (hK : Module.finrank ℚ K = 2) {d : ℤ} (hd : 0 < d)
    (hdiscr : NumberField.discr K = 4 * d) :
    TauCeti.LFunctions.dedekindZetaC K (-1) =
      (1 / 60 : ℂ) *
        ∑ᶠ ℓ : {ℓ : ℤ // |(ℓ : ℝ)| < Real.sqrt (d : ℝ)},
          (ArithmeticFunction.sigma 1 (d - ℓ.val ^ 2).toNat : ℂ) := by
  classical
  let _ : Finite {ℓ : ℤ // |(ℓ : ℝ)| < Real.sqrt (d : ℝ)} := finite_evenDiscrSubtype d
  let _ : Fintype {ℓ : ℤ // |(ℓ : ℝ)| < Real.sqrt (d : ℝ)} := Fintype.ofFinite _
  rw [dedekindZetaC_neg_one_eq_siegelZagierZetaFormula K hK, hdiscr,
    siegelZagierZetaFormula_four_mul hd, Rat.cast_mul, finsum_eq_sum_of_fintype,
    finsum_eq_sum_of_fintype, Rat.cast_sum]
  push_cast
  norm_num

/-- **Class-number-one Lang–Siegel equality**: when $h_K = 1$
(`Subsingleton (ClassGroup (𝓞 K))`), Lang's partial zeta invariant equals Siegel–Zagier's
divisor sum:
`NumberField.langPartialZetaFormula K ι ε 𝔞 b = NumberField.siegelZagierZetaFormula (discr K)`. -/
theorem langPartialZetaFormula_eq_siegelZagierZetaFormula_of_subsingleton
    (K : Type*) [Field K] [NumberField K] [IsTotallyReal K]
    [Subsingleton (ClassGroup (𝓞 K))]
    (hK : Module.finrank ℚ K = 2)
    (ι : K →+* ℝ) (ε : (𝓞 K)ˣ)
    (hε : Subgroup.closure {ε} ⊔ NumberField.Units.torsion K = ⊤)
    (hε_gt : 1 < |ι ((ε : 𝓞 K) : K)|)
    (𝔞 : (Ideal (𝓞 K))⁰) (b : Module.Basis (Fin 2) ℤ (𝔞 : Ideal (𝓞 K))) :
    langPartialZetaFormula K ι ε 𝔞 b = siegelZagierZetaFormula (NumberField.discr K) := by
  apply Rat.cast_injective (α := ℂ)
  rw [← partialDedekindZetaC_neg_one_eq_lang K hK ι ε hε hε_gt (ClassGroup.mk0 𝔞)⁻¹ 𝔞
      (inv_inv _).symm b,
    partialZeta_one_of_subsingleton _ (by norm_num),
    dedekindZetaC_neg_one_eq_siegelZagierZetaFormula K hK]

end SiegelZagierTheorem

end NumberField
