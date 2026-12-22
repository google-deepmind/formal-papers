module

public import Mathlib.Data.Nat.Squarefree
public import TauCeti.NumberTheory.EffectiveBounds.HermiteCount.Basic
import Mathlib.NumberTheory.Chebyshev

/-!
# Fixed-Degree Polynomial Hermite–Minkowski Count and Square-Free Arithmetic Progressions

This module establishes two unconditional effective counting estimates used across analytic and
algebraic number theory:

1. **Fixed-degree polynomial Hermite–Minkowski count**: inside any characteristic-zero ambient
   field $A / \mathbb{Q}$, the number of finite-dimensional subfields $K \subseteq A$ with
   $[K : \mathbb{Q}] \le d$ and $|d_K| \le X$ is bounded explicitly by a polynomial $C_d X^{d(d+1)}$
   in $X$ for every fixed degree bound $d \ge 1$ and $X \ge 1$.
2. **Primorial bound and square-free integers in arithmetic progressions**: Chebyshev's bound
   $\prod_{p \le N} p \le \exp((\log 4) N)$ together with an elementary sieve lower bound
   $\#\{1 \le n \le T : \mu^2(n) = 1,\; n \equiv a \pmod M\} \ge \frac{T}{4 M} - \sqrt{T} - 1$
   for $\gcd(a, M) = 1$, and its asymptotic corollary $\ge T^{1 - \varepsilon}$ for moduli
   $M \le \exp(C \sqrt{\log T})$.

## Main declarations

* `PaperLib.NumberField.fixedDegreeCoeffBound`,
  `PaperLib.NumberField.fixedDegreeCoeffBound_def`,
  `PaperLib.NumberField.fixedDegreeCoeffBound_zero_left`,
  `PaperLib.NumberField.fixedDegreeCoeffBound_mono_right`,
  `PaperLib.NumberField.fixedDegreeCoeffBound_le_mul_pow`
* `PaperLib.NumberField.exists_mem_rootSet_eq_adjoin_of_finrank_le_abs_discr_le`
* `PaperLib.NumberField.finite_setOf_finrank_le_natAbs_discr_le`
* `PaperLib.NumberField.ncard_setOf_finrank_le_natAbs_discr_le_le_hermiteCountBound`
* `PaperLib.NumberField.ncard_setOf_finrank_le_natAbs_discr_le_le_pow`
* `PaperLib.NumberField.exists_ncard_setOf_finrank_le_natAbs_discr_le_le_pow`
* `PaperLib.NumberField.ncard_setOf_finrank_le_natAbs_discr_le_le_poly`
* `PaperLib.NumberField.setOf_finrank_le_one_natAbs_discr_le_one_eq_singleton`,
  `PaperLib.NumberField.ncard_setOf_finrank_le_one_natAbs_discr_le_one`,
  `PaperLib.NumberField.ncard_setOf_finrank_le_one_natAbs_discr_le_one_rat`
* `PaperLib.NumberField.prod_primes_le_le_exp`
* `PaperLib.NumberField.card_squarefree_modEq_ge`
* `PaperLib.NumberField.exists_card_squarefree_modEq_ge_rpow`
* `PaperLib.NumberField.filter_squarefree_modEq_ten_three_one`,
  `PaperLib.NumberField.card_squarefree_modEq_ten_three_one`
-/

public section

open Module Polynomial NumberField NumberField.InfinitePlace
open NumberField.mixedEmbedding NumberField.hermiteTheorem TauCeti.IntermediateField
open scoped IntermediateField NNReal ENNReal

namespace PaperLib.NumberField

/-! ### Fixed-Degree Polynomial Hermite–Minkowski Count -/

/-- Explicit height bound for the $\mathbb{Z}$-minimal polynomial of a Minkowski primitive
integral generator of a number field $K$ with $[K : \mathbb{Q}] \le d$ and $|d_K| \le N$.
Setting $B = \sqrt{N} \cdot 2^d + 1$ and $M = \max(\sqrt{1 + B^2}, 1)$, this is
$\lceil M^d \binom{d}{\lfloor d/2 \rfloor} \rceil$. -/
noncomputable def fixedDegreeCoeffBound (d N : ℕ) : ℕ :=
  ⌈(max (Real.sqrt (1 + (Real.sqrt N * (2 : ℝ) ^ d + 1) ^ 2)) 1) ^ d *
    (d.choose (d / 2) : ℝ)⌉₊

/-- Defining formula for `PaperLib.NumberField.fixedDegreeCoeffBound`. -/
theorem fixedDegreeCoeffBound_def (d N : ℕ) :
    fixedDegreeCoeffBound d N =
      ⌈(max (Real.sqrt (1 + (Real.sqrt N * (2 : ℝ) ^ d + 1) ^ 2)) 1) ^ d *
        (d.choose (d / 2) : ℝ)⌉₊ := by
  rw [fixedDegreeCoeffBound]

/-- At degree bound $d = 0$, the fixed-degree coefficient bound evaluates to $1$. -/
@[simp]
theorem fixedDegreeCoeffBound_zero_left (N : ℕ) : fixedDegreeCoeffBound 0 N = 1 := by
  simp [fixedDegreeCoeffBound_def]

/-- The fixed-degree coefficient bound is monotone in the discriminant threshold $N$. -/
theorem fixedDegreeCoeffBound_mono_right {d N₁ N₂ : ℕ} (hN : N₁ ≤ N₂) :
    fixedDegreeCoeffBound d N₁ ≤ fixedDegreeCoeffBound d N₂ := by
  rw [fixedDegreeCoeffBound_def, fixedDegreeCoeffBound_def]
  exact Nat.ceil_mono (by gcongr)

/-- Polynomial upper bound in $X \ge 1$ on `fixedDegreeCoeffBound d N` whenever $N \le X$:
`fixedDegreeCoeffBound d N ≤ ((2^d + 2)^d * d.choose (d / 2) + 1) * X^d`. -/
theorem fixedDegreeCoeffBound_le_mul_pow (d N : ℕ) {X : ℝ}
    (hX : 1 ≤ X) (hNX : (N : ℝ) ≤ X) :
    (fixedDegreeCoeffBound d N : ℝ) ≤
      ((2 ^ d + 2 : ℝ) ^ d * (d.choose (d / 2) : ℝ) + 1) * X ^ d := by
  rw [fixedDegreeCoeffBound_def]
  set B : ℝ := Real.sqrt N * (2 : ℝ) ^ d + 1
  have hB_nonneg : 0 ≤ B := by positivity
  have hsqrtN : Real.sqrt N ≤ X := Real.sqrt_le_iff.mpr ⟨by linarith, by nlinarith⟩
  have hB_le : B ≤ ((2 : ℝ) ^ d + 1) * X := by
    have : (0 : ℝ) ≤ (2 : ℝ) ^ d := by positivity
    nlinarith
  have hsqrtB : Real.sqrt (1 + B ^ 2) ≤ 1 + B :=
    Real.sqrt_le_iff.mpr ⟨by linarith, by nlinarith⟩
  have hM_le : max (Real.sqrt (1 + B ^ 2)) 1 ≤ ((2 : ℝ) ^ d + 2) * X := by
    refine max_le (by linarith) ?_
    have : (1 : ℝ) ≤ (2 : ℝ) ^ d := one_le_pow₀ (by norm_num)
    nlinarith
  have hbase_nonneg : 0 ≤ max (Real.sqrt (1 + B ^ 2)) 1 := zero_le_one.trans (le_max_right _ _)
  have hterm : (max (Real.sqrt (1 + B ^ 2)) 1) ^ d * (d.choose (d / 2) : ℝ) ≤
      ((2 : ℝ) ^ d + 2) ^ d * (d.choose (d / 2) : ℝ) * X ^ d :=
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hbase_nonneg hM_le d) (by positivity)).trans_eq
      (by rw [mul_pow]; ring)
  have hceil := (Nat.ceil_lt_add_one (a := (max (Real.sqrt (1 + B ^ 2)) 1) ^ d *
    (d.choose (d / 2) : ℝ)) (by positivity)).le
  have hXpow : (1 : ℝ) ≤ X ^ d := one_le_pow₀ hX
  linarith

private theorem minkowskiBound_lt_fixedDegree {K : Type*} [Field K] [NumberField K]
    {d N : ℕ} (hd : finrank ℚ K ≤ d) (hK : |discr K| ≤ (N : ℤ)) :
    minkowskiBound K ↑1 < (NNReal.sqrt N * (2 : ℝ≥0) ^ d + 1 : ℝ≥0) := by
  have hlt : (NNReal.sqrt N * (2 : ℝ≥0) ^ d + 1 : ℝ≥0) - 1 <
      NNReal.sqrt N * (2 : ℝ≥0) ^ d + 1 := by
    simp_rw [add_tsub_cancel_right, lt_add_iff_pos_right, zero_lt_one]
  refine lt_of_le_of_lt ?_ (ENNReal.coe_lt_coe.mpr hlt)
  rw [minkowskiBound, volume_fundamentalDomain_fractionalIdealLatticeBasis,
    add_tsub_cancel_right, Units.val_one, FractionalIdeal.absNorm_one, Rat.cast_one,
    ENNReal.ofReal_one, one_mul, mixedEmbedding.finrank, volume_fundamentalDomain_latticeBasis,
    ENNReal.coe_mul, ENNReal.coe_pow, ENNReal.coe_ofNat,
    show (NNReal.sqrt N : ℝ≥0∞) = (1 : ℝ≥0∞) * NNReal.sqrt N by rw [one_mul]]
  gcongr
  · exact pow_le_one₀ (by positivity) (by simp)
  · rwa [← NNReal.coe_le_coe, coe_nnNorm, Int.norm_eq_abs, ← Int.cast_abs,
      NNReal.coe_natCast, ← Int.cast_natCast, Int.cast_le]
  · exact one_le_two

private theorem exists_primitive_element_infinitePlace_le_fixedDegree
    {K : Type*} [Field K] [NumberField K] {d N : ℕ}
    (hd : finrank ℚ K ≤ d) (hK : |discr K| ≤ (N : ℤ)) :
    ∃ a : 𝓞 K, ℚ⟮(a : K)⟯ = ⊤ ∧
      ∀ w : InfinitePlace K,
        w (a : K) ≤ max (Real.sqrt (1 + (Real.sqrt N * (2 : ℝ) ^ d + 1) ^ 2)) 1 := by
  classical
  set B : ℝ≥0 := NNReal.sqrt N * (2 : ℝ≥0) ^ d + 1
  have hB_coe : (B : ℝ) = Real.sqrt N * (2 : ℝ) ^ d + 1 := by simp [B, Real.coe_sqrt]
  obtain ⟨w₀⟩ := (inferInstance : Nonempty (InfinitePlace K))
  have hBM : (B : ℝ) ≤ Real.sqrt (1 + (B : ℝ) ^ 2) := Real.le_sqrt_of_sq_le (by linarith)
  have hmink : minkowskiBound K ↑1 < B := minkowskiBound_lt_fixedDegree hd hK
  by_cases hw₀ : IsReal w₀
  · have hlt : minkowskiBound K ↑1 < convexBodyLTFactor K * B :=
      hmink.trans_le (le_mul_of_one_le_left' (mod_cast one_le_convexBodyLTFactor K))
    obtain ⟨a, ha₁, ha₂⟩ := exists_primitive_element_lt_of_isReal K hw₀ hlt
    refine ⟨a, ha₁, fun w ↦ ?_⟩
    have hw : w (a : K) < max (B : ℝ) 1 := by simpa [NNReal.coe_max] using ha₂ w
    rw [← hB_coe]; exact hw.le.trans (max_le_max hBM le_rfl)
  · rw [not_isReal_iff_isComplex] at hw₀
    have hlt : minkowskiBound K ↑1 < convexBodyLT'Factor K * B :=
      hmink.trans_le (le_mul_of_one_le_left' (mod_cast one_le_convexBodyLT'Factor K))
    obtain ⟨a, ha₁, ha₂⟩ := exists_primitive_element_lt_of_isComplex K hw₀ hlt
    exact ⟨a, ha₁, fun w ↦ by rw [← hB_coe]; exact (ha₂ w).le.trans (le_max_left _ _)⟩

private theorem abs_coeff_minpoly_le_fixedDegreeCoeffBound
    {K : Type*} [Field K] [NumberField K] {d N : ℕ} {a : 𝓞 K}
    (hd : finrank ℚ K ≤ d)
    (hnorm : ∀ φ : K →+* ℂ,
      ‖φ (a : K)‖ ≤ max (Real.sqrt (1 + (Real.sqrt N * (2 : ℝ) ^ d + 1) ^ 2)) 1)
    (i : ℕ) :
    |(minpoly ℤ (a : K)).coeff i| ≤ (fixedDegreeCoeffBound d N : ℤ) := by
  rw [← @Int.cast_le ℝ, fixedDegreeCoeffBound_def]
  refine (Eq.trans_le ?_ (Embeddings.coeff_bdd_of_norm_le hnorm i)).trans ?_
  · simp only [minpoly.isIntegrallyClosed_eq_field_fractions' ℚ a.isIntegral_coe, coeff_map,
      eq_intCast, Int.norm_cast_rat, Int.norm_eq_abs, Int.cast_abs]
  · rw [max_eq_left (le_max_right _ _)]
    refine le_trans (mul_le_mul (pow_le_pow_right₀ (le_max_right _ _) hd) ?_
      (by positivity) (by positivity)) (Nat.le_ceil _)
    exact_mod_cast (Nat.choose_le_choose _ hd).trans (Nat.choose_le_middle _ _)

section AmbientField

variable (A : Type*) [Field A] [CharZero A]

/-- **Fixed-degree effective Hermite–Minkowski, generating step.** Every finite-dimensional
subfield $K \subseteq A$ over $\mathbb{Q}$ with $[K : \mathbb{Q}] \le d$ and $|d_K| \le N$ is
generated over $\mathbb{Q}$ by a root in $A$ of an integer polynomial of degree at most $d$ and
coefficient height at most `fixedDegreeCoeffBound d N`. -/
theorem exists_mem_rootSet_eq_adjoin_of_finrank_le_abs_discr_le [DecidableEq A] {d N : ℕ}
    (K : IntermediateField ℚ A) (hK₀ : FiniteDimensional ℚ K)
    (hd : finrank ℚ K ≤ d)
    (hK : have : _root_.NumberField K := @NumberField.mk _ _ inferInstance hK₀
      |discr K| ≤ (N : ℤ)) :
    ∃ x ∈ (⋃ (f : ℤ[X]) (_ : f.natDegree ≤ d ∧
        ∀ i, |f.coeff i| ≤ (fixedDegreeCoeffBound d N : ℤ)),
        ((f.map (algebraMap ℤ A)).roots.toFinset : Set A)),
      (K : IntermediateField ℚ A) = ℚ⟮x⟯ := by
  classical
  have : CharZero K := SubsemiringClass.instCharZero K
  have : _root_.NumberField K := @NumberField.mk _ _ inferInstance hK₀
  obtain ⟨a, ha₁, haM⟩ := exists_primitive_element_infinitePlace_le_fixedDegree hd hK
  refine ⟨a, ?_, ?_⟩
  · have hdeg : (minpoly ℤ (a : K)).natDegree ≤ d := by
      have hprim := ha₁
      rw [Field.primitive_element_iff_minpoly_natDegree_eq,
        minpoly.isIntegrallyClosed_eq_field_fractions' ℚ a.isIntegral_coe,
        (minpoly.monic a.isIntegral_coe).natDegree_map] at hprim
      exact hprim.symm ▸ hd
    have hcoeff := abs_coeff_minpoly_le_fixedDegreeCoeffBound hd ((le_iff_le (a : K) _).mp haM)
    refine Set.mem_iUnion.mpr
      ⟨minpoly ℤ (a : K), Set.mem_iUnion.mpr ⟨⟨hdeg, hcoeff⟩, ?_⟩⟩
    have hroot : ((minpoly ℤ (a : K)).map (algebraMap ℤ A)).IsRoot (a : A) := by
      rw [Polynomial.IsRoot.def, Polynomial.eval_map, ← Polynomial.aeval_def]
      exact (aeval_algebraMap_eq_zero_iff A (a : K) _).mpr (minpoly.aeval ℤ (a : K))
    exact Finset.mem_coe.mpr (Multiset.mem_toFinset.mpr (Polynomial.mem_roots'.mpr
      ⟨((minpoly.monic a.isIntegral_coe).map (algebraMap ℤ A)).ne_zero, hroot⟩))
  · exact ((IntermediateField.lift_adjoin_simple ℚ K (a : K)).symm.trans
      ((congr_arg (IntermediateField.lift (F := K)) ha₁).trans
        (IntermediateField.lift_top ℚ K))).symm

/-- **Fixed-degree Hermite–Minkowski finiteness.** Inside any characteristic-zero ambient field
$A / \mathbb{Q}$, the set of finite-dimensional subfields $K \subseteq A$ with
$[K : \mathbb{Q}] \le d$ and $|d_K| \le X$ is finite. -/
theorem finite_setOf_finrank_le_natAbs_discr_le (d : ℕ) (X : ℝ) :
    {K : {F : IntermediateField ℚ A // FiniteDimensional ℚ F} |
        Module.finrank ℚ K.val ≤ d ∧
        have : _root_.NumberField K.val := @NumberField.mk _ _ inferInstance K.property
        ((NumberField.discr K.val).natAbs : ℝ) ≤ X}.Finite := by
  refine (NumberField.finite_of_discr_bdd A ⌊max X 0⌋₊).subset ?_
  rintro ⟨K, hK₀⟩ ⟨_, hX⟩
  have : _root_.NumberField K := @NumberField.mk _ _ inferInstance hK₀
  change |discr K| ≤ (⌊max X 0⌋₊ : ℤ)
  rw [Int.abs_eq_natAbs]
  exact_mod_cast Nat.le_floor (hX.trans (le_max_left X 0))

/-- **Fixed-degree effective Hermite–Minkowski count (integer threshold).** Inside any
characteristic-zero ambient field $A / \mathbb{Q}$, the number of finite-dimensional subfields
$K \subseteq A$ with $[K : \mathbb{Q}] \le d$ and $|d_K| \le N$ is at most
`hermiteCountBound d (fixedDegreeCoeffBound d N)`. -/
theorem ncard_setOf_finrank_le_natAbs_discr_le_le_hermiteCountBound (d N : ℕ) :
    {K : {F : IntermediateField ℚ A // FiniteDimensional ℚ F} |
        Module.finrank ℚ K.val ≤ d ∧
        have : _root_.NumberField K.val := @NumberField.mk _ _ inferInstance K.property
        (NumberField.discr K.val).natAbs ≤ N}.ncard ≤
      hermiteCountBound d (fixedDegreeCoeffBound d N) := by
  classical
  set C := fixedDegreeCoeffBound d N
  set S := {K : {F : IntermediateField ℚ A // FiniteDimensional ℚ F} |
      Module.finrank ℚ K.val ≤ d ∧
      have : _root_.NumberField K.val := @NumberField.mk _ _ inferInstance K.property
      (NumberField.discr K.val).natAbs ≤ N}
  have hsub : Subtype.val '' S ⊆
      (fun x : A ↦ (ℚ⟮x⟯ : IntermediateField ℚ A)) '' ⋃ (f : ℤ[X])
        (_ : f.natDegree ≤ d ∧ ∀ i, |f.coeff i| ≤ (C : ℤ)),
        ((f.map (algebraMap ℤ A)).roots.toFinset : Set A) := by
    rintro E ⟨⟨K, hK₀⟩, ⟨hd, hdiscr⟩, rfl⟩
    have : _root_.NumberField K := @NumberField.mk _ _ inferInstance hK₀
    have habs : |discr K| ≤ (N : ℤ) := by rw [Int.abs_eq_natAbs]; exact_mod_cast hdiscr
    obtain ⟨x, hx, hKx⟩ :=
      exists_mem_rootSet_eq_adjoin_of_finrank_le_abs_discr_le A K hK₀ hd habs
    exact ⟨x, hx, hKx.symm⟩
  calc S.ncard = (Subtype.val '' S).ncard :=
        (Set.ncard_image_of_injective S Subtype.val_injective).symm
    _ ≤ _ := Set.ncard_le_ncard hsub
        (finite_image_adjoin_simple_biUnion_roots_natDegree_le_abs_intCoeff_le A d C)
    _ ≤ (2 * C + 1) ^ (d + 1) * d :=
        ncard_image_adjoin_simple_biUnion_roots_natDegree_le_abs_intCoeff_le A d C
    _ = hermiteCountBound d C := (hermiteCountBound_def d C).symm

/-- **Fixed-degree polynomial Hermite–Minkowski count (explicit exponent $d(d+1)$).** For every
ambient characteristic-zero field $A$, degree bound $d \in \mathbb{N}$, and real $X \ge 1$, the
number of finite-dimensional subfields $K \subseteq A$ with $[K : \mathbb{Q}] \le d$ and
$|d_K| \le X$ is bounded explicitly by
$(2 ((2^d + 2)^d \binom{d}{\lfloor d/2 \rfloor}) + 3)^{d+1} d \cdot X^{d(d+1)}$. -/
theorem ncard_setOf_finrank_le_natAbs_discr_le_le_pow (d : ℕ) {X : ℝ} (hX : 1 ≤ X) :
    ({K : {F : IntermediateField ℚ A // FiniteDimensional ℚ F} |
        Module.finrank ℚ K.val ≤ d ∧
        have : _root_.NumberField K.val := @NumberField.mk _ _ inferInstance K.property
        ((NumberField.discr K.val).natAbs : ℝ) ≤ X}.ncard : ℝ) ≤
      ((2 * ((2 ^ d + 2) ^ d * d.choose (d / 2)) + 3) ^ (d + 1) * d : ℝ) *
        X ^ (d * (d + 1)) := by
  set N : ℕ := ⌊X⌋₊
  have hX0 : 0 ≤ X := zero_le_one.trans hX
  have hset_eq :
      {K : {F : IntermediateField ℚ A // FiniteDimensional ℚ F} |
          Module.finrank ℚ K.val ≤ d ∧
          have : _root_.NumberField K.val := @NumberField.mk _ _ inferInstance K.property
          ((NumberField.discr K.val).natAbs : ℝ) ≤ X} =
        {K : {F : IntermediateField ℚ A // FiniteDimensional ℚ F} |
          Module.finrank ℚ K.val ≤ d ∧
          have : _root_.NumberField K.val := @NumberField.mk _ _ inferInstance K.property
          (NumberField.discr K.val).natAbs ≤ N} := by
    ext ⟨K, hK₀⟩
    simp only [Set.mem_ofPred_eq]
    have : _root_.NumberField K := @NumberField.mk _ _ inferInstance hK₀
    exact and_congr_right fun _ ↦ (Nat.le_floor_iff hX0).symm
  rw [hset_eq]
  refine (Nat.cast_le.mpr
    (ncard_setOf_finrank_le_natAbs_discr_le_le_hermiteCountBound A d N)).trans ?_
  rw [hermiteCountBound_def]
  push_cast
  have hC := fixedDegreeCoeffBound_le_mul_pow d N hX (Nat.floor_le hX0)
  have hXpow : (1 : ℝ) ≤ X ^ d := one_le_pow₀ hX
  have h2C : 2 * (fixedDegreeCoeffBound d N : ℝ) + 1 ≤
      (2 * ((2 ^ d + 2 : ℝ) ^ d * (d.choose (d / 2) : ℝ)) + 3) * X ^ d := by linarith
  calc (2 * (fixedDegreeCoeffBound d N : ℝ) + 1) ^ (d + 1) * (d : ℝ)
      ≤ ((2 * ((2 ^ d + 2 : ℝ) ^ d * (d.choose (d / 2) : ℝ)) + 3) * X ^ d) ^ (d + 1) *
          (d : ℝ) := by gcongr
    _ = (2 * ((2 ^ d + 2 : ℝ) ^ d * (d.choose (d / 2) : ℝ)) + 3) ^ (d + 1) * (d : ℝ) *
          X ^ (d * (d + 1)) := by rw [mul_pow, ← pow_mul]; ring

/-- At $d = 1$ and $X = 1$, the only finite-dimensional subfield of $A$ with
$[K : \mathbb{Q}] \le 1$ and $|d_K| \le 1$ is the bottom subfield $\mathbb{Q} = \bot$. -/
theorem setOf_finrank_le_one_natAbs_discr_le_one_eq_singleton :
    {K : {F : IntermediateField ℚ A // FiniteDimensional ℚ F} |
        Module.finrank ℚ K.val ≤ 1 ∧
        have : _root_.NumberField K.val := @NumberField.mk _ _ inferInstance K.property
        ((NumberField.discr K.val).natAbs : ℝ) ≤ 1} =
      {⟨⊥, inferInstance⟩} := by
  ext ⟨K, hK₀⟩
  simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, Subtype.mk.injEq]
  have hbot : Module.finrank ℚ (⊥ : IntermediateField ℚ A) = 1 :=
    IntermediateField.finrank_bot
  constructor
  · rintro ⟨hd, _⟩
    have hpos : 0 < Module.finrank ℚ K := Module.finrank_pos
    have hsub : (⊥ : IntermediateField ℚ A).toSubmodule = K.toSubmodule :=
      Submodule.eq_of_le_of_finrank_eq
        (fun x hx ↦ (bot_le : (⊥ : IntermediateField ℚ A) ≤ K) hx)
        (by change Module.finrank ℚ (⊥ : IntermediateField ℚ A) = Module.finrank ℚ K; omega)
    ext x; exact SetLike.ext_iff.mp hsub.symm x
  · rintro rfl
    refine ⟨hbot.le, ?_⟩
    have : _root_.NumberField (⊥ : IntermediateField ℚ A) :=
      @NumberField.mk _ _ inferInstance hK₀
    rw [NumberField.discr_eq_discr_of_algEquiv _ (IntermediateField.botEquiv ℚ A),
      NumberField.discr_rat]
    norm_num

/-- Non-vacuity witness at $d = 1, X = 1$: in every characteristic-zero field $A$, the count of
number fields $K \subseteq A$ with $[K : \mathbb{Q}] \le 1$ and $|d_K| \le 1$ equals $1$. -/
theorem ncard_setOf_finrank_le_one_natAbs_discr_le_one :
    {K : {F : IntermediateField ℚ A // FiniteDimensional ℚ F} |
        Module.finrank ℚ K.val ≤ 1 ∧
        have : _root_.NumberField K.val := @NumberField.mk _ _ inferInstance K.property
        ((NumberField.discr K.val).natAbs : ℝ) ≤ 1}.ncard = 1 := by
  rw [setOf_finrank_le_one_natAbs_discr_le_one_eq_singleton, Set.ncard_singleton]

end AmbientField

universe u

/-- **Fixed-degree polynomial Hermite–Minkowski count with explicit exponent $d(d+1)$.** For every
$d \ge 1$, there exists a positive constant $C > 0$ depending only on $d$ such that for every
ambient characteristic-zero field $A$ and every $X \ge 1$, at most $C X^{d(d+1)}$ subfields
$K \subseteq A$ satisfy $[K : \mathbb{Q}] \le d$ and $|d_K| \le X$. -/
theorem exists_ncard_setOf_finrank_le_natAbs_discr_le_le_pow {d : ℕ} (hd : 1 ≤ d) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (A : Type u) [Field A] [CharZero A] (X : ℝ), 1 ≤ X →
        ({K : {F : IntermediateField ℚ A // FiniteDimensional ℚ F} |
            Module.finrank ℚ K.val ≤ d ∧
            have : _root_.NumberField K.val := @NumberField.mk _ _ inferInstance K.property
            ((NumberField.discr K.val).natAbs : ℝ) ≤ X}.ncard : ℝ) ≤
          C * X ^ (d * (d + 1)) := by
  refine ⟨((2 * ((2 ^ d + 2) ^ d * d.choose (d / 2)) + 3) ^ (d + 1) * d : ℝ), ?_,
    fun A _ _ X hX ↦ ncard_setOf_finrank_le_natAbs_discr_le_le_pow A d hX⟩
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  positivity

/-- **Fixed-degree polynomial Hermite–Minkowski count.** For every $d \ge 1$, there exist $C > 0$
and an integer exponent $E \ge 1$ depending only on $d$ such that for every ambient
characteristic-zero field $A$ and every $X \ge 1$, at most $C X^E$ subfields $K \subseteq A$
satisfy $[K : \mathbb{Q}] \le d$ and $|d_K| \le X$. -/
theorem ncard_setOf_finrank_le_natAbs_discr_le_le_poly {d : ℕ} (hd : 1 ≤ d) :
    ∃ C : ℝ, 0 < C ∧ ∃ E : ℕ, 0 < E ∧
      ∀ (A : Type u) [Field A] [CharZero A] (X : ℝ), 1 ≤ X →
        ({K : {F : IntermediateField ℚ A // FiniteDimensional ℚ F} |
            Module.finrank ℚ K.val ≤ d ∧
            have : _root_.NumberField K.val := @NumberField.mk _ _ inferInstance K.property
            ((NumberField.discr K.val).natAbs : ℝ) ≤ X}.ncard : ℝ) ≤
          C * X ^ E := by
  obtain ⟨C, hC, hbound⟩ := exists_ncard_setOf_finrank_le_natAbs_discr_le_le_pow.{u} hd
  exact ⟨C, hC, d * (d + 1), by positivity, hbound⟩

/-- Concrete witness over $A = \mathbb{Q}$ at $d = 1, X = 1$: the unique subfield is $\mathbb{Q}$
itself, so the count is $1$. -/
theorem ncard_setOf_finrank_le_one_natAbs_discr_le_one_rat :
    {K : {F : IntermediateField ℚ ℚ // FiniteDimensional ℚ F} |
        Module.finrank ℚ K.val ≤ 1 ∧
        have : _root_.NumberField K.val := @NumberField.mk _ _ inferInstance K.property
        ((NumberField.discr K.val).natAbs : ℝ) ≤ 1}.ncard = 1 :=
  ncard_setOf_finrank_le_one_natAbs_discr_le_one ℚ

/-! ### Primorial Bound and Square-Free Integers in Arithmetic Progressions -/

/-- **Chebyshev primorial upper bound.** For every $N \in \mathbb{N}$, the product of all primes
$p \le N$ satisfies $\prod_{p \le N} p \le \exp((\log 4) N)$. -/
theorem prod_primes_le_le_exp (N : ℕ) :
    ∏ p ∈ (Finset.Icc 1 N).filter Nat.Prime, (p : ℝ) ≤ Real.exp (Real.log 4 * N) := by
  have hfilter :
      (Finset.Icc 1 N).filter Nat.Prime = (Finset.Ioc 0 ⌊(N : ℝ)⌋₊).filter Nat.Prime := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc, Nat.floor_natCast]
    exact and_congr_left fun _ ↦ by omega
  have hprod :
      ∏ p ∈ (Finset.Icc 1 N).filter Nat.Prime, (p : ℝ) = Real.exp (Chebyshev.theta N) := by
    rw [Chebyshev.theta, ← hfilter, Real.exp_sum]
    refine Finset.prod_congr rfl fun p hp ↦ (Real.exp_log ?_).symm
    exact_mod_cast (Finset.mem_filter.mp hp).2.pos
  rw [hprod]
  exact Real.exp_le_exp.mpr (Chebyshev.theta_le_log4_mul_x (Nat.cast_nonneg N))

private theorem sum_inv_sq_Icc_le_sub (K : ℕ) (hK : 2 ≤ K) :
    ∑ n ∈ Finset.Icc 2 K, (1 : ℝ) / (n : ℝ) ^ 2 ≤ 3 / 4 - 1 / (K : ℝ) := by
  induction K, hK using Nat.le_induction with
  | base => simp only [Finset.Icc_self, Finset.sum_singleton]; norm_num
  | succ k hk ih =>
    rw [Finset.sum_Icc_succ_top (by omega : 2 ≤ k + 1)]
    have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
    have hk1_pos : (0 : ℝ) < (k : ℝ) + 1 := by linarith
    have hstep :
        (1 : ℝ) / ((k + 1 : ℕ) : ℝ) ^ 2 ≤ 1 / (k : ℝ) - 1 / ((k + 1 : ℕ) : ℝ) := by
      push_cast
      rw [div_sub_div _ _ hk_pos.ne' hk1_pos.ne', one_mul, mul_one,
        div_le_div_iff₀ (sq_pos_of_pos hk1_pos) (mul_pos hk_pos hk1_pos)]
      nlinarith
    linarith

private theorem sum_inv_sq_Icc_le (K : ℕ) :
    ∑ n ∈ Finset.Icc 2 K, (1 : ℝ) / (n : ℝ) ^ 2 ≤ 3 / 4 := by
  rcases lt_or_ge K 2 with hK | hK
  · rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty]; norm_num
  · have : (0 : ℝ) ≤ 1 / (K : ℝ) := by positivity
    linarith [sum_inv_sq_Icc_le_sub K hK]

private theorem div_le_card_Icc_filter_modEq (T M a : ℕ) (hM : 1 ≤ M) :
    T / M ≤ ((Finset.Icc 1 T).filter (fun n ↦ n ≡ a [MOD M])).card := by
  set r := a % M
  have hr_lt : r < M := Nat.mod_lt a (by omega)
  let f : ℕ → ℕ := if r = 0 then fun k ↦ (k + 1) * M else fun k ↦ r + k * M
  have hf_inj : Set.InjOn f (Finset.range (T / M) : Set ℕ) := by
    intro k₁ _ k₂ _ heq
    dsimp only [f] at heq; split_ifs at heq with hr0 <;> dsimp only at heq
    · have := Nat.eq_of_mul_eq_mul_right (by omega : 0 < M) heq; omega
    · exact Nat.eq_of_mul_eq_mul_right (by omega : 0 < M) (by omega)
  have hf_maps : Set.MapsTo f (Finset.range (T / M) : Set ℕ)
      (((Finset.Icc 1 T).filter (fun n ↦ n ≡ a [MOD M])) : Set ℕ) := by
    intro k hk
    have hmul_le : (k + 1) * M ≤ T :=
      (Nat.mul_le_mul_right M (Nat.succ_le_of_lt (Finset.mem_range.mp hk))).trans
        (Nat.div_mul_le_self T M)
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc]
    dsimp only [f]; split_ifs with hr0 <;> dsimp only
    · refine ⟨⟨by nlinarith, hmul_le⟩, ?_⟩
      change (k + 1) * M % M = a % M; rw [Nat.mul_mod_left, ← hr0]
    · refine ⟨⟨by omega, by nlinarith⟩, ?_⟩
      change (r + k * M) % M = a % M; rw [Nat.add_mul_mod_self_right, Nat.mod_mod]
  simpa [Finset.card_range] using Finset.card_le_card_of_injOn f hf_maps hf_inj

private theorem card_Icc_filter_sq_dvd_modEq_le (T M a p : ℕ)
    (hp : Nat.Prime p) (hpM : ¬p ∣ M) :
    ((Finset.Icc 1 T).filter (fun n ↦ p ^ 2 ∣ n ∧ n ≡ a [MOD M])).card ≤
      T / (p ^ 2 * M) + 1 := by
  have hcop : Nat.Coprime (p ^ 2) M := (hp.coprime_iff_not_dvd.mpr hpM).pow_left 2
  set S := (Finset.Icc 1 T).filter (fun n ↦ p ^ 2 ∣ n ∧ n ≡ a [MOD M])
  have hinj : Set.InjOn (fun n ↦ n / (p ^ 2 * M)) (S : Set ℕ) := by
    intro n₁ hn₁ n₂ hn₂ hdiv
    dsimp only at hdiv
    simp only [S, Finset.mem_coe, Finset.mem_filter] at hn₁ hn₂
    have hmodp : n₁ ≡ n₂ [MOD p ^ 2] :=
      (Nat.modEq_zero_iff_dvd.mpr hn₁.2.1).trans (Nat.modEq_zero_iff_dvd.mpr hn₂.2.1).symm
    have hmod : n₁ ≡ n₂ [MOD p ^ 2 * M] :=
      (Nat.modEq_and_modEq_iff_modEq_mul hcop).mp ⟨hmodp, hn₁.2.2.trans hn₂.2.2.symm⟩
    calc n₁ = p ^ 2 * M * (n₁ / (p ^ 2 * M)) + n₁ % (p ^ 2 * M) := (Nat.div_add_mod _ _).symm
      _ = p ^ 2 * M * (n₂ / (p ^ 2 * M)) + n₂ % (p ^ 2 * M) := by rw [hdiv, hmod]
      _ = n₂ := Nat.div_add_mod _ _
  have hmaps : Set.MapsTo (fun n ↦ n / (p ^ 2 * M)) (S : Set ℕ)
      ((Finset.range (T / (p ^ 2 * M) + 1)) : Set ℕ) := fun n hn ↦ by
    simp only [S, Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc] at hn
    simp only [Finset.mem_coe, Finset.mem_range, Nat.lt_succ_iff]
    exact Nat.div_le_div_right hn.1.2
  simpa [Finset.card_range] using Finset.card_le_card_of_injOn _ hmaps hinj

/-- **Elementary sieve lower bound for square-free integers in arithmetic progressions.** For all
$T, M, a \in \mathbb{N}$ with $M \ge 1$ and $\gcd(a, M) = 1$,
$\#\{1 \le n \le T : \text{Squarefree}(n),\; n \equiv a \pmod M\} \ge
\frac{1}{4} \frac{T}{M} - \sqrt{T} - 1$. -/
theorem card_squarefree_modEq_ge (T M a : ℕ) (hM : 1 ≤ M) (hcop : Nat.Coprime a M) :
    (1 / 4 : ℝ) * (T : ℝ) / (M : ℝ) - Real.sqrt T - 1 ≤
      (((Finset.Icc 1 T).filter (fun n ↦ Squarefree n ∧ n ≡ a [MOD M])).card : ℝ) := by
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
  set S := (Finset.Icc 1 T).filter (fun n ↦ n ≡ a [MOD M])
  set S_sf := (Finset.Icc 1 T).filter (fun n ↦ Squarefree n ∧ n ≡ a [MOD M])
  set S_bad := (Finset.Icc 1 T).filter (fun n ↦ ¬Squarefree n ∧ n ≡ a [MOD M])
  have hsplit : (S.card : ℝ) = (S_sf.card : ℝ) + (S_bad.card : ℝ) := by
    have hdisj : Disjoint S_sf S_bad := Finset.disjoint_left.mpr fun n h1 h2 ↦ by
      simp only [S_sf, S_bad, Finset.mem_filter] at h1 h2; exact h2.2.1 h1.2.1
    have hunion : S_sf ∪ S_bad = S := by
      ext n; simp only [S, S_sf, S_bad, Finset.mem_union, Finset.mem_filter]; tauto
    exact_mod_cast (by rw [← hunion, Finset.card_union_of_disjoint hdisj] :
      S.card = S_sf.card + S_bad.card)
  have hS_lb : (T : ℝ) / (M : ℝ) - 1 ≤ (S.card : ℝ) := by
    have hdiv_lt : (T : ℝ) / (M : ℝ) < (T / M : ℕ) + 1 := by
      rw [div_lt_iff₀ hM_pos]
      have := Nat.div_add_mod T M; have := Nat.mod_lt T (by omega : 0 < M)
      exact_mod_cast (by nlinarith : T < (T / M + 1) * M)
    have hcard : ((T / M : ℕ) : ℝ) ≤ (S.card : ℝ) := by
      exact_mod_cast div_le_card_Icc_filter_modEq T M a hM
    linarith
  set P := (Finset.Icc 1 (Nat.sqrt T)).filter (fun p ↦ Nat.Prime p ∧ ¬p ∣ M)
  let B : ℕ → Finset ℕ := fun p ↦
    (Finset.Icc 1 T).filter (fun n ↦ p ^ 2 ∣ n ∧ n ≡ a [MOD M])
  have hbad_sub : S_bad ⊆ P.biUnion B := by
    intro n hn
    simp only [S_bad, Finset.mem_filter, Finset.mem_Icc] at hn
    have hnot : ¬∀ p, Nat.Prime p → ¬p * p ∣ n := by
      rw [← Nat.squarefree_iff_prime_squarefree]; exact hn.2.1
    push Not at hnot
    obtain ⟨p, hp, hpp⟩ := hnot
    have hp2 : p ^ 2 ∣ n := by simpa [sq] using hpp
    have hp_le : p ≤ Nat.sqrt T :=
      Nat.le_sqrt.mpr <| (Nat.le_of_dvd (by omega : 0 < n) hpp).trans hn.1.2
    have hpM : ¬p ∣ M := fun hdvdM ↦ by
      have hpn : p ∣ n := (dvd_pow_self p (by decide : 2 ≠ 0)).trans hp2
      have hpa : p ∣ a := Nat.dvd_iff_mod_eq_zero.mpr <| by
        rw [← hn.2.2.of_dvd hdvdM]; exact Nat.dvd_iff_mod_eq_zero.mp hpn
      exact hp.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd hpa hdvdM)
    exact Finset.mem_biUnion.mpr ⟨p,
      by simp only [P, Finset.mem_filter, Finset.mem_Icc]
         exact ⟨⟨hp.one_lt.le, hp_le⟩, hp, hpM⟩,
      by simp only [B, Finset.mem_filter, Finset.mem_Icc]; exact ⟨hn.1, hp2, hn.2.2⟩⟩
  have hP_sub : P ⊆ Finset.Icc 2 (Nat.sqrt T) := fun p hp ↦ by
    simp only [P, Finset.mem_filter, Finset.mem_Icc] at hp ⊢; exact ⟨hp.2.1.two_le, hp.1.2⟩
  have hP_card : (P.card : ℝ) ≤ Real.sqrt T :=
    (Nat.cast_le.mpr ((Finset.card_filter_le _ _).trans
      (by simp : (Finset.Icc 1 (Nat.sqrt T)).card ≤ Nat.sqrt T))).trans
      (Real.le_sqrt_of_sq_le (by exact_mod_cast (by simpa [sq] using Nat.sqrt_le T)))
  have hbad_ub : (S_bad.card : ℝ) ≤ (3 / 4 : ℝ) * ((T : ℝ) / (M : ℝ)) + Real.sqrt T := by
    have h1 : (S_bad.card : ℝ) ≤ ∑ p ∈ P, ((B p).card : ℝ) := by
      exact_mod_cast (Finset.card_le_card hbad_sub).trans Finset.card_biUnion_le
    have h2 : ∑ p ∈ P, ((B p).card : ℝ) ≤
        ∑ p ∈ P, ((T : ℝ) / (M : ℝ) * (1 / (p : ℝ) ^ 2) + 1) := by
      refine Finset.sum_le_sum fun p hp ↦ ?_
      simp only [P, Finset.mem_filter] at hp
      have hcard_p : ((B p).card : ℝ) ≤ ((T / (p ^ 2 * M) : ℕ) : ℝ) + 1 := by
        exact_mod_cast card_Icc_filter_sq_dvd_modEq_le T M a p hp.2.1 hp.2.2
      have hdiv_le : ((T / (p ^ 2 * M) : ℕ) : ℝ) ≤
          (T : ℝ) / (M : ℝ) * (1 / (p : ℝ) ^ 2) := by
        have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.2.1.pos
        have hEq : (T : ℝ) / (M : ℝ) * (1 / (p : ℝ) ^ 2) =
            (T : ℝ) / ((p : ℝ) ^ 2 * (M : ℝ)) := by ring
        rw [hEq, le_div_iff₀ (by positivity : (0 : ℝ) < (p : ℝ) ^ 2 * (M : ℝ))]
        exact_mod_cast Nat.div_mul_le_self T (p ^ 2 * M)
      linarith
    have h3 : ∑ p ∈ P, ((T : ℝ) / (M : ℝ) * (1 / (p : ℝ) ^ 2) + 1) =
        (T : ℝ) / (M : ℝ) * (∑ p ∈ P, (1 : ℝ) / (p : ℝ) ^ 2) + (P.card : ℝ) := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul, mul_one]
    have hsum_inv : ∑ p ∈ P, (1 : ℝ) / (p : ℝ) ^ 2 ≤ 3 / 4 :=
      (Finset.sum_le_sum_of_subset_of_nonneg hP_sub (fun _ _ _ ↦ by positivity)).trans
        (sum_inv_sq_Icc_le (Nat.sqrt T))
    have hTM_nonneg : 0 ≤ (T : ℝ) / (M : ℝ) := by positivity
    calc (S_bad.card : ℝ)
        ≤ (T : ℝ) / (M : ℝ) * (∑ p ∈ P, (1 : ℝ) / (p : ℝ) ^ 2) + (P.card : ℝ) := by
          linarith
      _ ≤ (T : ℝ) / (M : ℝ) * (3 / 4) + Real.sqrt T := by gcongr
      _ = (3 / 4 : ℝ) * ((T : ℝ) / (M : ℝ)) + Real.sqrt T := by ring
  have : (1 / 4 : ℝ) * (T : ℝ) / (M : ℝ) = (1 / 4 : ℝ) * ((T : ℝ) / (M : ℝ)) := by ring
  linarith

/-- **Asymptotic square-free count in arithmetic progressions of subexponential modulus.** For
every $C \in \mathbb{R}$ and $\varepsilon > 0$, there exists $T_0 \in \mathbb{N}$ such that for all
$T \ge T_0$, $M \ge 1$ with $M \le \exp(C \sqrt{\log T})$, and $\gcd(a, M) = 1$, there are at
least $T^{1 - \varepsilon}$ square-free integers $n \in [1, T]$ congruent to $a \pmod M$. -/
theorem exists_card_squarefree_modEq_ge_rpow (C : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ T₀ : ℕ, ∀ T M a : ℕ, T₀ ≤ T → 1 ≤ M →
      (M : ℝ) ≤ Real.exp (C * Real.sqrt (Real.log T)) → Nat.Coprime a M →
      (T : ℝ) ^ (1 - ε) ≤
        (((Finset.Icc 1 T).filter (fun n ↦ Squarefree n ∧ n ≡ a [MOD M])).card : ℝ) := by
  set δ : ℝ := min ε (1 / 4)
  have hδ_pos : 0 < δ := lt_min hε (by norm_num)
  set B : ℝ := max 1 ((Real.log 12 + C) / δ)
  refine ⟨max 1 ⌈Real.exp (B ^ 2)⌉₊, fun T M a hT hM hM_le hcop ↦ ?_⟩
  have hT_ge1 : (1 : ℝ) ≤ (T : ℝ) := by
    exact_mod_cast (le_max_left 1 ⌈Real.exp (B ^ 2)⌉₊).trans hT
  have hT_pos : (0 : ℝ) < (T : ℝ) := zero_lt_one.trans_le hT_ge1
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
  set x : ℝ := Real.sqrt (Real.log T)
  have hB_le_x : B ≤ x := by
    rw [← Real.sqrt_sq (zero_le_one.trans (le_max_left _ _) : 0 ≤ B)]
    refine Real.sqrt_le_sqrt ?_
    rw [← Real.log_exp (B ^ 2)]
    exact Real.log_le_log (Real.exp_pos _) <| (Nat.le_ceil _).trans <| by
      exact_mod_cast (le_max_right 1 ⌈Real.exp (B ^ 2)⌉₊).trans hT
  have hx_sq : x ^ 2 = Real.log T := Real.sq_sqrt (Real.log_nonneg hT_ge1)
  have hquad : Real.log 12 + C * x ≤ δ * Real.log T := by
    have h1 : Real.log 12 + C ≤ δ * x := by
      linarith [(div_le_iff₀ hδ_pos).mp ((le_max_right _ _).trans hB_le_x)]
    have h2 : Real.log 12 ≤ Real.log 12 * x :=
      le_mul_of_one_le_right (Real.log_nonneg (by norm_num)) ((le_max_left _ _).trans hB_le_x)
    have h3 := mul_le_mul_of_nonneg_right h1 (Real.sqrt_nonneg (Real.log T))
    nlinarith
  have h12_exp : 12 * Real.exp (C * x) ≤ (T : ℝ) ^ δ := by
    rw [show 12 * Real.exp (C * x) = Real.exp (Real.log 12 + C * x) by
        rw [Real.exp_add, Real.exp_log (by norm_num)],
      show (T : ℝ) ^ δ = Real.exp (δ * Real.log T) by
        rw [Real.rpow_def_of_pos hT_pos, mul_comm]]
    exact Real.exp_le_exp.mpr hquad
  have h3_le : 3 * (T : ℝ) ^ (1 - δ) ≤ (1 / 4 : ℝ) * (T : ℝ) / Real.exp (C * x) := by
    rw [le_div_iff₀ (Real.exp_pos _)]
    have hmul := mul_le_mul_of_nonneg_left h12_exp (Real.rpow_nonneg hT_pos.le (1 - δ))
    rw [← Real.rpow_add hT_pos, sub_add_cancel, Real.rpow_one] at hmul; linarith
  have hsqrt_le : Real.sqrt T ≤ (T : ℝ) ^ (1 - δ) := by
    rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_le hT_ge1 (by linarith [min_le_right ε (1 / 4)])
  have hone_le : (1 : ℝ) ≤ (T : ℝ) ^ (1 - δ) := by
    simpa [Real.rpow_zero] using Real.rpow_le_rpow_of_exponent_le hT_ge1
      (by linarith [min_le_right ε (1 / 4)] : (0 : ℝ) ≤ 1 - δ)
  have heps_le : (T : ℝ) ^ (1 - ε) ≤ (T : ℝ) ^ (1 - δ) :=
    Real.rpow_le_rpow_of_exponent_le hT_ge1 (by linarith [min_le_left ε (1 / 4)])
  have hdiv_mono :
      (1 / 4 : ℝ) * (T : ℝ) / Real.exp (C * x) ≤ (1 / 4 : ℝ) * (T : ℝ) / (M : ℝ) :=
    div_le_div_of_nonneg_left (by positivity) hM_pos hM_le
  linarith [card_squarefree_modEq_ge T M a hM hcop]

/-- Concrete witness for square-free integers in an arithmetic progression: among $1 \le n \le 10$
with $n \equiv 1 \pmod 3$, the square-free elements are precisely $\{1, 7, 10\}$ (excluding
$4 = 2^2$). -/
theorem filter_squarefree_modEq_ten_three_one :
    (Finset.Icc 1 10).filter (fun n ↦ Squarefree n ∧ n ≡ 1 [MOD 3]) = {1, 7, 10} := by
  have h4 : ¬Squarefree (4 : ℕ) := fun h ↦ by
    have h2 := h 2 (by norm_num : 2 * 2 ∣ 4); norm_num at h2
  have h7 : Squarefree (7 : ℕ) := (by decide : Nat.Prime 7).squarefree
  have h10 : Squarefree (10 : ℕ) := by
    rw [show (10 : ℕ) = 2 * 5 by norm_num]
    exact (Nat.squarefree_mul (by decide : Nat.Coprime 2 5)).mpr
      ⟨Nat.prime_two.squarefree, (by decide : Nat.Prime 5).squarefree⟩
  ext n; simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton]
  refine ⟨fun ⟨⟨hlo, hhi⟩, hsf, hmod⟩ ↦ ?_, fun h ↦ ?_⟩
  · change n % 3 = 1 at hmod
    rcases (by omega : n = 1 ∨ n = 4 ∨ n = 7 ∨ n = 10) with rfl | rfl | rfl | rfl
    exacts [Or.inl rfl, absurd hsf h4, Or.inr (Or.inl rfl), Or.inr (Or.inr rfl)]
  · rcases h with rfl | rfl | rfl
    exacts [⟨⟨by omega, by omega⟩, squarefree_one, by decide⟩,
      ⟨⟨by omega, by omega⟩, h7, by decide⟩, ⟨⟨by omega, by omega⟩, h10, by decide⟩]

/-- Concrete cardinality witness at $T = 10, M = 3, a = 1$: there are exactly $3$ square-free
integers in $[1, 10]$ congruent to $1 \pmod 3$. -/
theorem card_squarefree_modEq_ten_three_one :
    ((Finset.Icc 1 10).filter (fun n ↦ Squarefree n ∧ n ≡ 1 [MOD 3])).card = 3 := by
  rw [filter_squarefree_modEq_ten_three_one]; decide

end PaperLib.NumberField

end
