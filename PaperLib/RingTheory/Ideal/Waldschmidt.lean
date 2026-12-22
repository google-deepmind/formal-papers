module

public import PaperLib.AlgebraicGeometry.ProjectiveSpectrum.ZeroDimPoints
public import PaperLib.RingTheory.Ideal.SymbolicPower
public import Mathlib.Analysis.Subadditive
public import TauCeti.RingTheory.MvPolynomial.OrderAt

import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import TauCeti.RingTheory.MvPolynomial.Ideal

/-!
# Symbolic-Power Homogeneity, Initial Degree, Waldschmidt Constants, and Bézout Line-Divisibility

This module develops graded symbolic-power invariants and projective symbolic-power geometry across
four parts:

1. **Homogeneity of symbolic powers (`Ideal`)**: over any `ℕ`-graded commutative ring `A`, symbolic
   powers `P.symbolicPow n` of homogeneous prime ideals `P` and minimal-prime symbolic powers
   `I.minimalSymbolicPow n` of homogeneous ideals `I` remain homogeneous
   (`Ideal.IsHomogeneous.symbolicPow`, `Ideal.IsHomogeneous.minimalSymbolicPow`), and symbolic
   powers of principal prime ideals in an integral domain coincide with ordinary powers
   (`Ideal.symbolicPow_span_singleton_eq_pow`).
2. **Initial degree and Waldschmidt constant (`Ideal`)**: defines `Ideal.initialDegree 𝒜 I : ℕ∞`
   and `Ideal.waldschmidtConstant 𝒜 I : ℝ`, establishes basic monotonicity and subadditivity API,
   and proves Fekete convergence
   `((I.minimalSymbolicPow m).initialDegree 𝒜).toNat / (m : ℝ) → I.waldschmidtConstant 𝒜` for
   nonzero homogeneous ideals in an `ℕ`-graded integral domain
   (`Ideal.tendsto_initialDegree_minimalSymbolicPow_div`).
3. **Symbolic powers of projective point ideals and Bézout line-divisibility (`MvPolynomial`)**:
   characterizes inclusion and minimal primes of finite intersections of homogeneous point
   evaluation ideals (`MvPolynomial.homogEvalIdeal_le_iff`,
   `MvPolynomial.minimalPrimes_iInf_homogEvalIdeal`,
   `MvPolynomial.mem_minimalSymbolicPow_iInf_homogEvalIdeal_iff`), equates membership in
   `(homogEvalIdeal v).toIdeal.symbolicPow m` with affine vanishing order `orderAt` in any standard
   chart (`MvPolynomial.mem_symbolicPow_homogEvalIdeal_iff_orderAt`) via maximal-ideal Taylor shift
   (`MvPolynomial.mem_symbolicPow_evalIdeal_iff_orderAt`), and proves projective Bézout
   line-divisibility (`MvPolynomial.linearForm_dvd_of_mem_symbolicPow`).
4. **Concrete `[Nontrivial]` witnesses over `ℚ`**: computes `initialDegree` and
   `waldschmidtConstant` for a single projective point (`1`) and for three non-collinear points in
   `ℙ²_ℚ` (`initialDegree = 2`, `initialDegree (I^{(2)}) = 3`, `waldschmidtConstant = 3/2`),
   together with a Bézout line-divisibility witness and a sharpness counterexample at
   `d = ∑ p ∈ S, m p`.

## Main declarations

* `Ideal.IsHomogeneous.symbolicPow`, `Ideal.IsHomogeneous.minimalSymbolicPow`,
  `Ideal.symbolicPow_span_singleton_eq_pow`.
* `Ideal.initialDegree`, `Ideal.initialDegree_def`, `Ideal.initialDegree_bot`,
  `Ideal.initialDegree_top`, `Ideal.initialDegree_eq_top_iff`,
  `Ideal.initialDegree_eq_top_iff_of_isHomogeneous`,
  `Ideal.initialDegree_ne_top_iff_of_isHomogeneous`, `Ideal.le_initialDegree_iff`,
  `Ideal.initialDegree_le_of_mem`, `Ideal.initialDegree_anti`,
  `Ideal.exists_mem_graded_ne_zero_of_initialDegree_eq`, `Ideal.initialDegree_mul_le`,
  `Ideal.initialDegree_minimalSymbolicPow_add_le`.
* `Ideal.waldschmidtConstant`, `Ideal.waldschmidtConstant_def`,
  `Ideal.waldschmidtConstant_nonneg`, `Ideal.waldschmidtConstant_le_div`,
  `Ideal.le_waldschmidtConstant_iff`, `Ideal.waldschmidtConstant_le_initialDegree`,
  `Ideal.tendsto_initialDegree_minimalSymbolicPow_div`.
* `MvPolynomial.instIsPrimeHomogEvalIdeal`, `MvPolynomial.homogEvalIdeal_le_iff`,
  `MvPolynomial.homogEvalIdeal_eq_iff`, `MvPolynomial.minimalPrimes_iInf_homogEvalIdeal`,
  `MvPolynomial.mem_minimalSymbolicPow_iInf_homogEvalIdeal_iff`.
* `MvPolynomial.evalIdeal`, `MvPolynomial.evalIdeal_def`, `MvPolynomial.mem_evalIdeal_iff`,
  `MvPolynomial.evalIdeal_eq_span_X_sub_C`, `MvPolynomial.instIsMaximalEvalIdeal`,
  `MvPolynomial.mem_pow_evalIdeal_iff_orderAt`,
  `MvPolynomial.mem_symbolicPow_evalIdeal_iff_orderAt`,
  `MvPolynomial.mem_symbolicPow_homogEvalIdeal_iff_orderAt`.
* `MvPolynomial.linearForm_dvd_of_mem_symbolicPow`,
  `MvPolynomial.linearForm_dvd_of_mem_minimalSymbolicPow`.
* `Ideal.initialDegree_and_waldschmidtConstant_point_rat`,
  `Ideal.initialDegree_and_waldschmidtConstant_threePoints_rat`,
  `MvPolynomial.linearForm_dvd_witness_rat`, `MvPolynomial.linearForm_dvd_sharpness_rat`.

## References

* Jake Kettinger, Shahriyar Roshan-Zamir, *On the algebraic properties of the Böröczky
  configuration*, arXiv:2510.17029 (2025) (source licensed under CC0 1.0).
-/

@[expose] public section

/-! ### 1. Homogeneity of symbolic powers and principal prime symbolic powers -/

namespace Ideal

section HomogeneousSymbolicPow

variable {σ A : Type*} [CommRing A] [SetLike σ A] [AddSubmonoidClass σ A]
  {𝒜 : ℕ → σ} [GradedRing 𝒜]

/-- Every symbolic power `P.symbolicPow n` of a homogeneous prime ideal `P` in an `ℕ`-graded
commutative ring is homogeneous. -/
theorem IsHomogeneous.symbolicPow {P : Ideal A} [P.IsPrime] (hP : P.IsHomogeneous 𝒜) (n : ℕ) :
    (P.symbolicPow n).IsHomogeneous 𝒜 := by
  rcases eq_or_ne n 0 with rfl | hn
  · rw [symbolicPow_zero]
    exact IsHomogeneous.top 𝒜
  · have hprim : (P.symbolicPow n).IsPPrimary P :=
      ⟨isPrimary_symbolicPow hn, radical_symbolicPow hn⟩
    have hcore_pprim : ((P.symbolicPow n).homogeneousCore 𝒜).toIdeal.IsPPrimary P := by
      simpa only [hP.toIdeal_homogeneousCore_eq_self] using hprim.homogeneousCore (𝒜 := 𝒜)
    have hpow_le : P ^ n ≤ ((P.symbolicPow n).homogeneousCore 𝒜).toIdeal := by
      rw [← (hP.pow n).toIdeal_homogeneousCore_eq_self]
      exact homogeneousCore_mono 𝒜 (pow_le_symbolicPow P n)
    have hsym_le : P.symbolicPow n ≤ ((P.symbolicPow n).homogeneousCore 𝒜).toIdeal :=
      symbolicPow_le_of_isPrimary hcore_pprim.isPrimary hcore_pprim.radical_eq hpow_le
    exact (IsHomogeneous.iff_eq 𝒜 (P.symbolicPow n)).mpr
      (le_antisymm (toIdeal_homogeneousCore_le 𝒜 (P.symbolicPow n)) hsym_le)

/-- Every minimal-prime symbolic power `I.minimalSymbolicPow n` of a homogeneous ideal `I` in an
`ℕ`-graded commutative ring is homogeneous. -/
theorem IsHomogeneous.minimalSymbolicPow {I : Ideal A} (hI : I.IsHomogeneous 𝒜) (n : ℕ) :
    (I.minimalSymbolicPow n).IsHomogeneous 𝒜 := by
  rw [minimalSymbolicPow_def]
  exact IsHomogeneous.iInf fun p ↦ (hI.isHomogeneous_of_mem_minimalPrimes p.property).symbolicPow n

end HomogeneousSymbolicPow

section PrincipalPrimeSymbolicPow

/-- Every symbolic power of a principal prime ideal `Ideal.span {π}` in an integral domain
coincides with its ordinary power `Ideal.span {π} ^ m`. -/
theorem symbolicPow_span_singleton_eq_pow {R : Type*} [CommRing R] [IsDomain R]
    {π : R} [(span {π}).IsPrime] (m : ℕ) :
    (span {π}).symbolicPow m = span {π} ^ m := by
  refine le_antisymm ?_ (pow_le_symbolicPow _ m)
  intro x hx
  induction m generalizing x with
  | zero =>
    rw [pow_zero, one_eq_top]
    exact Submodule.mem_top
  | succ m ih =>
    obtain ⟨s, hs, hsm⟩ := mem_symbolicPow_iff.mp hx
    have hx_mem : x ∈ span {π} := by
      have h1 : s * x ∈ span {π} := (pow_le_self (Nat.succ_ne_zero m)) hsm
      exact ((IsPrime.mem_or_mem inferInstance) h1).resolve_left hs
    obtain ⟨y, hy⟩ := mem_span_singleton.mp hx_mem
    rcases eq_or_ne π 0 with rfl | hπ0
    · rw [zero_mul] at hy
      rw [hy]
      exact zero_mem _
    · have hpow : span {π} ^ (m + 1) = span {π ^ (m + 1)} := span_singleton_pow π (m + 1)
      have hpow_m : span {π} ^ m = span {π ^ m} := span_singleton_pow π m
      rw [hpow, mem_span_singleton] at hsm
      obtain ⟨z, hz⟩ := hsm
      have hcancel : s * y = z * π ^ m := by
        apply mul_right_cancel₀ hπ0
        calc
          s * y * π = s * x := by rw [hy]; ring
          _ = π ^ (m + 1) * z := hz
          _ = z * π ^ m * π := by rw [pow_succ]; ring
      have hy_mem : y ∈ span {π} ^ m := by
        refine ih (mem_symbolicPow_iff.mpr ⟨s, hs, ?_⟩)
        rw [hpow_m, mem_span_singleton]
        exact ⟨z, by rw [hcancel, mul_comm]⟩
      rw [pow_succ', hy]
      exact mul_mem_mul (subset_span (Set.mem_singleton π)) hy_mem

end PrincipalPrimeSymbolicPow

/-! ### 2. Initial degree and Waldschmidt constant -/

section InitialDegree

variable {σ A : Type*} [Semiring A] [SetLike σ A]

/-- The **initial degree** $\alpha(I)$ of an ideal `I` in an `ℕ`-graded ring `A`, defined in
`ℕ∞` as the infimum of degrees `d : ℕ` admitting a nonzero homogeneous element `f ∈ I ∩ 𝒜 d`
(and `⊤` if `I` contains no nonzero homogeneous element). -/
noncomputable def initialDegree (𝒜 : ℕ → σ) (I : Ideal A) : ℕ∞ :=
  sInf ((Nat.cast : ℕ → ℕ∞) '' {d : ℕ | ∃ f ∈ I, f ∈ 𝒜 d ∧ f ≠ 0})

/-- Definitional expansion of `Ideal.initialDegree`. -/
theorem initialDegree_def (𝒜 : ℕ → σ) (I : Ideal A) :
    I.initialDegree 𝒜 = sInf ((Nat.cast : ℕ → ℕ∞) '' {d : ℕ | ∃ f ∈ I, f ∈ 𝒜 d ∧ f ≠ 0}) :=
  rfl

/-- The initial degree of the zero ideal `⊥` is `⊤`. -/
@[simp, grind =]
theorem initialDegree_bot (𝒜 : ℕ → σ) : (⊥ : Ideal A).initialDegree 𝒜 = ⊤ := by
  rw [initialDegree_def]
  have hempty : {d : ℕ | ∃ f ∈ (⊥ : Ideal A), f ∈ 𝒜 d ∧ f ≠ 0} = ∅ :=
    Set.eq_empty_iff_forall_notMem.mpr fun _ ⟨_, hf, _, hf0⟩ ↦ hf0 (mem_bot.mp hf)
  rw [hempty, Set.image_empty, sInf_empty]

/-- Over a nontrivial `ℕ`-graded ring, the initial degree of the unit ideal `⊤` is `0`. -/
@[simp, grind =]
theorem initialDegree_top [AddSubmonoidClass σ A] {𝒜 : ℕ → σ} [GradedRing 𝒜] [Nontrivial A] :
    (⊤ : Ideal A).initialDegree 𝒜 = 0 :=
  le_antisymm
    (sInf_le ⟨0, ⟨1, Submodule.mem_top, SetLike.GradedOne.one_mem, one_ne_zero⟩, rfl⟩)
    zero_le

/-- `I.initialDegree 𝒜 = ⊤` if and only if `I` contains no nonzero homogeneous element. -/
theorem initialDegree_eq_top_iff (𝒜 : ℕ → σ) (I : Ideal A) :
    I.initialDegree 𝒜 = ⊤ ↔ ∀ d : ℕ, ∀ f ∈ I, f ∈ 𝒜 d → f = 0 := by
  rw [initialDegree_def, sInf_eq_top]
  constructor
  · intro h d f hfI hf𝒜
    by_contra hf0
    exact ENat.natCast_ne_top d (h (d : ℕ∞) ⟨d, ⟨f, hfI, hf𝒜, hf0⟩, rfl⟩)
  · rintro h _ ⟨d, ⟨f, hfI, hf𝒜, hf0⟩, rfl⟩
    exact absurd (h d f hfI hf𝒜) hf0

/-- For a homogeneous ideal `I`, `I.initialDegree 𝒜 = ⊤` if and only if `I = ⊥`. -/
theorem initialDegree_eq_top_iff_of_isHomogeneous [AddSubmonoidClass σ A] {𝒜 : ℕ → σ}
    [GradedRing 𝒜] {I : Ideal A} (hI : I.IsHomogeneous 𝒜) :
    I.initialDegree 𝒜 = ⊤ ↔ I = ⊥ := by
  rw [initialDegree_eq_top_iff]
  refine ⟨fun h ↦ eq_bot_iff.mpr fun f hf ↦ ?_, fun h d f hf _ ↦ mem_bot.mp (h ▸ hf)⟩
  classical
  rw [← DirectSum.sum_support_decompose 𝒜 f]
  exact Finset.sum_eq_zero fun d _ ↦
    h d _ (hI d hf) (SetLike.coe_mem (DirectSum.decompose 𝒜 f d))

/-- For a homogeneous ideal `I`, `I.initialDegree 𝒜 ≠ ⊤` if and only if `I ≠ ⊥`. -/
theorem initialDegree_ne_top_iff_of_isHomogeneous [AddSubmonoidClass σ A] {𝒜 : ℕ → σ}
    [GradedRing 𝒜] {I : Ideal A} (hI : I.IsHomogeneous 𝒜) :
    I.initialDegree 𝒜 ≠ ⊤ ↔ I ≠ ⊥ :=
  not_congr (initialDegree_eq_top_iff_of_isHomogeneous hI)

/-- Lower-bound characterization of `I.initialDegree 𝒜`: `n ≤ I.initialDegree 𝒜` iff every
homogeneous element of `I` of degree strictly below `n` is zero. -/
theorem le_initialDegree_iff (𝒜 : ℕ → σ) (I : Ideal A) {n : ℕ∞} :
    n ≤ I.initialDegree 𝒜 ↔ ∀ d : ℕ, (d : ℕ∞) < n → ∀ f ∈ I, f ∈ 𝒜 d → f = 0 := by
  rw [initialDegree_def, le_sInf_iff]
  constructor
  · intro h d hd f hfI hf𝒜
    by_contra hf0
    exact (h (d : ℕ∞) ⟨d, ⟨f, hfI, hf𝒜, hf0⟩, rfl⟩).not_gt hd
  · rintro h _ ⟨d, ⟨f, hfI, hf𝒜, hf0⟩, rfl⟩
    by_contra! hd
    exact hf0 (h d hd f hfI hf𝒜)

/-- Any nonzero homogeneous element `f ∈ I ∩ 𝒜 d` bounds `I.initialDegree 𝒜` above by `d`. -/
theorem initialDegree_le_of_mem {𝒜 : ℕ → σ} {I : Ideal A} {d : ℕ} {f : A}
    (hfI : f ∈ I) (hf𝒜 : f ∈ 𝒜 d) (hf0 : f ≠ 0) :
    I.initialDegree 𝒜 ≤ d :=
  sInf_le ⟨d, ⟨f, hfI, hf𝒜, hf0⟩, rfl⟩

/-- `Ideal.initialDegree 𝒜` is antitone with respect to ideal inclusion. -/
theorem initialDegree_anti (𝒜 : ℕ → σ) : Antitone (initialDegree (A := A) 𝒜) := by
  intro I J hIJ
  exact sInf_le_sInf fun _ ⟨d, ⟨f, hfI, hf𝒜, hf0⟩, ha⟩ ↦ ⟨d, ⟨f, hIJ hfI, hf𝒜, hf0⟩, ha⟩

/-- If `I.initialDegree 𝒜 = d` for a natural number `d`, then `I` contains a nonzero homogeneous
element of degree `d`. -/
theorem exists_mem_graded_ne_zero_of_initialDegree_eq {𝒜 : ℕ → σ} {I : Ideal A} {d : ℕ}
    (hd : I.initialDegree 𝒜 = d) :
    ∃ f ∈ I, f ∈ 𝒜 d ∧ f ≠ 0 := by
  have hnot : ¬ ((d + 1 : ℕ) : ℕ∞) ≤ I.initialDegree 𝒜 := by
    rw [hd]
    exact_mod_cast Nat.not_succ_le_self d
  rw [le_initialDegree_iff] at hnot
  push Not at hnot
  obtain ⟨d', hd', f, hfI, hf𝒜, hf0⟩ := hnot
  have hle : (d : ℕ∞) ≤ d' := hd ▸ initialDegree_le_of_mem hfI hf𝒜 hf0
  have hd_eq : d' = d :=
    le_antisymm (Nat.lt_succ_iff.mp (Nat.cast_lt.mp hd')) (Nat.cast_le.mp hle)
  exact ⟨f, hfI, hd_eq ▸ hf𝒜, hf0⟩

/-- Over an `ℕ`-graded semiring without zero divisors, `(I * J).initialDegree 𝒜` is bounded above
by `I.initialDegree 𝒜 + J.initialDegree 𝒜`. -/
theorem initialDegree_mul_le [AddSubmonoidClass σ A] [NoZeroDivisors A] {𝒜 : ℕ → σ} [GradedRing 𝒜]
    (I J : Ideal A) :
    (I * J).initialDegree 𝒜 ≤ I.initialDegree 𝒜 + J.initialDegree 𝒜 := by
  by_cases hI : I.initialDegree 𝒜 = ⊤
  · simp [hI]
  by_cases hJ : J.initialDegree 𝒜 = ⊤
  · simp [hJ]
  obtain ⟨d₁, hd₁⟩ := ENat.ne_top_iff_exists.mp hI
  obtain ⟨d₂, hd₂⟩ := ENat.ne_top_iff_exists.mp hJ
  obtain ⟨f, hfI, hf𝒜, hf0⟩ := exists_mem_graded_ne_zero_of_initialDegree_eq hd₁.symm
  obtain ⟨g, hgJ, hg𝒜, hg0⟩ := exists_mem_graded_ne_zero_of_initialDegree_eq hd₂.symm
  rw [← hd₁, ← hd₂, ← Nat.cast_add]
  exact initialDegree_le_of_mem (mul_mem_mul hfI hgJ) (SetLike.GradedMul.mul_mem hf𝒜 hg𝒜)
    (mul_ne_zero hf0 hg0)

end InitialDegree

section WaldschmidtConstant

variable {σ A : Type*} [CommSemiring A] [SetLike σ A]

/-- Subadditivity of `initialDegree` along minimal-prime symbolic powers over a commutative
semiring without zero divisors. -/
theorem initialDegree_minimalSymbolicPow_add_le [AddSubmonoidClass σ A] [NoZeroDivisors A]
    {𝒜 : ℕ → σ} [GradedRing 𝒜] (I : Ideal A) (m n : ℕ) :
    (I.minimalSymbolicPow (m + n)).initialDegree 𝒜 ≤
      (I.minimalSymbolicPow m).initialDegree 𝒜 + (I.minimalSymbolicPow n).initialDegree 𝒜 :=
  (initialDegree_anti 𝒜 (minimalSymbolicPow_mul_le I m n)).trans (initialDegree_mul_le _ _)

/-- The **Waldschmidt constant** $\widehat{\alpha}(I)$ of an ideal `I` in an `ℕ`-graded
commutative ring, defined as the infimum $\inf_{m \ge 1} \alpha(I^{(m)}) / m$. -/
noncomputable def waldschmidtConstant (𝒜 : ℕ → σ) (I : Ideal A) : ℝ :=
  sInf ((fun m : ℕ ↦ (((I.minimalSymbolicPow m).initialDegree 𝒜).toNat : ℝ) / (m : ℝ)) ''
    Set.Ici 1)

/-- Definitional expansion of `Ideal.waldschmidtConstant`. -/
theorem waldschmidtConstant_def (𝒜 : ℕ → σ) (I : Ideal A) :
    I.waldschmidtConstant 𝒜 =
      sInf ((fun m : ℕ ↦ (((I.minimalSymbolicPow m).initialDegree 𝒜).toNat : ℝ) / (m : ℝ)) ''
        Set.Ici 1) :=
  rfl

/-- The Waldschmidt constant of any ideal is nonnegative. -/
theorem waldschmidtConstant_nonneg (𝒜 : ℕ → σ) (I : Ideal A) :
    0 ≤ I.waldschmidtConstant 𝒜 := by
  rw [waldschmidtConstant_def]
  exact le_csInf ⟨_, Set.mem_image_of_mem _ (Set.mem_Ici.mpr le_rfl)⟩
    (by rintro _ ⟨m, -, rfl⟩; positivity)

/-- Upper bound on the Waldschmidt constant by the `m`-th normalized symbolic initial degree for
any `m ≠ 0`. -/
theorem waldschmidtConstant_le_div (𝒜 : ℕ → σ) (I : Ideal A) {m : ℕ} (hm : m ≠ 0) :
    I.waldschmidtConstant 𝒜 ≤
      (((I.minimalSymbolicPow m).initialDegree 𝒜).toNat : ℝ) / (m : ℝ) := by
  rw [waldschmidtConstant_def]
  exact csInf_le ⟨0, by rintro _ ⟨k, -, rfl⟩; positivity⟩
    ⟨m, Set.mem_Ici.mpr (Nat.one_le_iff_ne_zero.mpr hm), rfl⟩

/-- Lower-bound characterization of the Waldschmidt constant: `c ≤ I.waldschmidtConstant 𝒜` iff
`c ≤ α(I^{(m)}) / m` for every `m ≠ 0`. -/
theorem le_waldschmidtConstant_iff (𝒜 : ℕ → σ) (I : Ideal A) {c : ℝ} :
    c ≤ I.waldschmidtConstant 𝒜 ↔
      ∀ m : ℕ, m ≠ 0 → c ≤ (((I.minimalSymbolicPow m).initialDegree 𝒜).toNat : ℝ) / (m : ℝ) := by
  rw [waldschmidtConstant_def,
    le_csInf_iff ⟨0, by rintro _ ⟨k, -, rfl⟩; positivity⟩
      ⟨_, Set.mem_image_of_mem _ (Set.mem_Ici.mpr le_rfl)⟩]
  exact ⟨fun h m hm ↦
    h _ (Set.mem_image_of_mem _ (Set.mem_Ici.mpr (Nat.one_le_iff_ne_zero.mpr hm))),
    by rintro h _ ⟨m, hm, rfl⟩; exact h m (Nat.pos_iff_ne_zero.mp hm)⟩

/-- For any ideal `I` of finite initial degree (`I.initialDegree 𝒜 ≠ ⊤`), the Waldschmidt
constant is bounded above by the initial degree `((I.initialDegree 𝒜).toNat : ℝ)`. -/
theorem waldschmidtConstant_le_initialDegree {𝒜 : ℕ → σ} {I : Ideal A}
    (hI : I.initialDegree 𝒜 ≠ ⊤) :
    I.waldschmidtConstant 𝒜 ≤ ((I.initialDegree 𝒜).toNat : ℝ) := by
  have h1 : (I.minimalSymbolicPow 1).initialDegree 𝒜 ≤ I.initialDegree 𝒜 := by
    rw [minimalSymbolicPow_one_eq_radical]
    exact initialDegree_anti 𝒜 le_radical
  have hnat : ((I.minimalSymbolicPow 1).initialDegree 𝒜).toNat ≤ (I.initialDegree 𝒜).toNat :=
    ENat.toNat_le_of_le_natCast (by rwa [ENat.natCast_toNat hI])
  have hdiv := waldschmidtConstant_le_div 𝒜 I one_ne_zero
  simp only [Nat.cast_one, div_one] at hdiv
  exact hdiv.trans (Nat.cast_le.mpr hnat)

end WaldschmidtConstant

section FeketeConvergence

variable {σ A : Type*} [CommRing A] [IsDomain A] [SetLike σ A] [AddSubmonoidClass σ A]
  {𝒜 : ℕ → σ} [GradedRing 𝒜]

/-- **Fekete convergence of the Waldschmidt constant.** For any nonzero homogeneous ideal `I` in an
`ℕ`-graded integral domain `A`, the normalized symbolic initial degrees
`((I.minimalSymbolicPow m).initialDegree 𝒜).toNat / m` converge to `I.waldschmidtConstant 𝒜` as
`m → ∞`. -/
theorem tendsto_initialDegree_minimalSymbolicPow_div {I : Ideal A} (hI : I.IsHomogeneous 𝒜)
    (hbot : I ≠ ⊥) :
    Filter.Tendsto
      (fun m : ℕ ↦ (((I.minimalSymbolicPow m).initialDegree 𝒜).toNat : ℝ) / (m : ℝ))
      Filter.atTop (nhds (I.waldschmidtConstant 𝒜)) := by
  let u : ℕ → ℝ := fun m ↦ (((I.minimalSymbolicPow m).initialDegree 𝒜).toNat : ℝ)
  have hne_top (m : ℕ) : (I.minimalSymbolicPow m).initialDegree 𝒜 ≠ ⊤ := by
    refine (initialDegree_ne_top_iff_of_isHomogeneous (hI.minimalSymbolicPow m)).mpr ?_
    rcases eq_or_ne m 0 with rfl | _
    · rw [minimalSymbolicPow_zero]
      exact top_ne_bot
    · obtain ⟨x, hxI, hx0⟩ := (Submodule.ne_bot_iff I).mp hbot
      intro heq
      have hpow : x ^ m ∈ I.minimalSymbolicPow m :=
        pow_le_minimalSymbolicPow I m (pow_mem_pow hxI m)
      rw [heq, mem_bot] at hpow
      exact pow_ne_zero m hx0 hpow
  have hsub : Subadditive u := by
    intro m n
    have hle : ((I.minimalSymbolicPow (m + n)).initialDegree 𝒜).toNat ≤
        ((I.minimalSymbolicPow m).initialDegree 𝒜).toNat +
          ((I.minimalSymbolicPow n).initialDegree 𝒜).toNat := by
      rw [← Nat.cast_le (α := ℕ∞), Nat.cast_add, ENat.natCast_toNat (hne_top _),
        ENat.natCast_toNat (hne_top _), ENat.natCast_toNat (hne_top _)]
      exact initialDegree_minimalSymbolicPow_add_le (𝒜 := 𝒜) I m n
    dsimp only [u]
    rw [← Nat.cast_add]
    exact Nat.cast_le.mpr hle
  have hbdd : BddBelow (Set.range fun m : ℕ ↦ u m / (m : ℝ)) :=
    ⟨0, by rintro _ ⟨m, rfl⟩; positivity⟩
  have hlim_eq : hsub.lim = I.waldschmidtConstant 𝒜 := by
    refine le_antisymm ?_ ?_
    · rw [waldschmidtConstant_def]
      exact le_csInf ⟨_, Set.mem_image_of_mem _ (Set.mem_Ici.mpr le_rfl)⟩
        (by rintro _ ⟨m, hm, rfl⟩; exact hsub.lim_le_div hbdd (Nat.pos_iff_ne_zero.mp hm))
    · refine ge_of_tendsto (hsub.tendsto_lim hbdd) ?_
      filter_upwards [Filter.eventually_ge_atTop 1] with m hm
      exact waldschmidtConstant_le_div 𝒜 I (Nat.pos_iff_ne_zero.mp hm)
  rw [← hlim_eq]
  exact hsub.tendsto_lim hbdd

end FeketeConvergence

end Ideal

/-! ### 3. Symbolic powers of point-evaluation ideals and projective Bézout line-divisibility -/

namespace MvPolynomial

attribute [local instance] MvPolynomial.gradedAlgebra

section PointEvaluationSymbolicPowers

/-- Over an integral domain `K`, `(homogEvalIdeal v).toIdeal` is prime. -/
instance instIsPrimeHomogEvalIdeal {σ K : Type*} [CommRing K] [IsDomain K] (v : σ → K) :
    (homogEvalIdeal v).toIdeal.IsPrime :=
  isPrime_homogEvalIdeal v

/-- For a nonzero vector `v : σ → K` over a field `K`, `homogEvalIdeal v ≤ homogEvalIdeal w`
holds if and only if `w = c • v` for some `c : K`. -/
theorem homogEvalIdeal_le_iff {σ K : Type*} [Field K] {v w : σ → K} (hv : v ≠ 0) :
    homogEvalIdeal v ≤ homogEvalIdeal w ↔ ∃ c : K, w = c • v := by
  refine ⟨fun hle ↦ ?_, ?_⟩
  · obtain ⟨a, ha⟩ := Function.ne_iff.mp hv
    refine ⟨w a / v a, funext fun b ↦ ?_⟩
    let L : MvPolynomial σ K := C (v a) * X b - C (v b) * X a
    have hL_hom : L.IsHomogeneous 1 :=
      ((isHomogeneous_X K b).C_mul (v a)).sub ((isHomogeneous_X K a).C_mul (v b))
    have hLv : L ∈ homogEvalIdeal v :=
      (mem_homogEvalIdeal_iff_of_isHomogeneous v hL_hom).mpr (by simp [L, mul_comm])
    have hLw : eval w L = 0 :=
      (mem_homogEvalIdeal_iff_of_isHomogeneous w hL_hom).mp (hle hLv)
    simp only [L, map_sub, map_mul, eval_C, eval_X, Pi.smul_apply, smul_eq_mul] at hLw ⊢
    rw [div_mul_eq_mul_div, eq_div_iff ha]
    linear_combination hLw
  · rintro ⟨c, rfl⟩
    rcases eq_or_ne c 0 with rfl | hc
    · intro p hp d
      rw [zero_smul]
      rcases d with _ | k
      · have h0 : eval v (homogeneousComponent 0 p) = 0 := hp 0
        rw [homogeneousComponent_zero] at h0 ⊢
        simpa using h0
      · rw [eval_zero]
        exact (homogeneousComponent_isHomogeneous (k + 1) p).constantCoeff_eq_zero
          (Nat.succ_ne_zero k)
    · exact (homogEvalIdeal_smul v hc).symm.le

/-- Two nonzero coordinate vectors `v, w : σ → K` define the same homogeneous point-evaluation
ideal if and only if they are scalar multiples of one another. -/
theorem homogEvalIdeal_eq_iff {σ K : Type*} [Field K] {v w : σ → K} (hv : v ≠ 0) (hw : w ≠ 0) :
    homogEvalIdeal v = homogEvalIdeal w ↔ ∃ c : K, w = c • v := by
  refine ⟨fun h ↦ (homogEvalIdeal_le_iff hv).mp h.le, ?_⟩
  rintro ⟨c, rfl⟩
  have hc : c ≠ 0 := fun h0 ↦ hw (by simp [h0])
  exact (homogEvalIdeal_smul v hc).symm

/-- The minimal primes of a finite intersection `⨅ i, (homogEvalIdeal (v i)).toIdeal` of
pairwise non-proportional nonzero projective points are precisely the individual point-evaluation
ideals `(homogEvalIdeal (v i)).toIdeal`. -/
theorem minimalPrimes_iInf_homogEvalIdeal {ι σ K : Type*} [Field K] [Finite ι]
    {v : ι → (σ → K)} (hv : ∀ i, v i ≠ 0)
    (hsep : ∀ i j, i ≠ j → ¬ ∃ c : K, v i = c • v j) :
    (⨅ i : ι, (homogEvalIdeal (v i)).toIdeal).minimalPrimes =
      Set.range (fun i ↦ (homogEvalIdeal (v i)).toIdeal) := by
  classical
  cases nonempty_fintype ι with | intro _ =>
  let P : ι → Ideal (MvPolynomial σ K) := fun i ↦ (homogEvalIdeal (v i)).toIdeal
  have hI_eq : ⨅ i : ι, P i = Finset.univ.inf P := (Finset.inf_univ_eq_iInf P).symm
  ext Q
  constructor
  · intro hQ
    have hinf : Finset.univ.inf P ≤ Q := hI_eq ▸ hQ.1.2
    obtain ⟨i, -, hPiQ⟩ := hQ.1.1.inf_le'.mp hinf
    exact ⟨i, (le_antisymm (hQ.2 ⟨isPrime_homogEvalIdeal (v i), iInf_le P i⟩ hPiQ) hPiQ).symm⟩
  · rintro ⟨i, rfl⟩
    refine ⟨⟨isPrime_homogEvalIdeal (v i), iInf_le P i⟩, fun Q ⟨hQ_prime, hIQ⟩ hQPi ↦ ?_⟩
    obtain ⟨j, -, hPjQ⟩ := hQ_prime.inf_le'.mp (hI_eq ▸ hIQ)
    have hij : j = i := by
      by_contra hji
      have hle : homogEvalIdeal (v j) ≤ homogEvalIdeal (v i) := hPjQ.trans hQPi
      exact hsep i j (Ne.symm hji) ((homogEvalIdeal_le_iff (hv j)).mp hle)
    exact hij ▸ hPjQ

/-- Membership in the `m`-th minimal-prime symbolic power of a finite intersection of pairwise
non-proportional projective point ideals is equivalent to membership in the `m`-th symbolic power
at each point. -/
theorem mem_minimalSymbolicPow_iInf_homogEvalIdeal_iff {ι σ K : Type*} [Field K] [Finite ι]
    {v : ι → (σ → K)} (hv : ∀ i, v i ≠ 0)
    (hsep : ∀ i j, i ≠ j → ¬ ∃ c : K, v i = c • v j) (m : ℕ) (F : MvPolynomial σ K) :
    F ∈ (⨅ i : ι, (homogEvalIdeal (v i)).toIdeal).minimalSymbolicPow m ↔
      ∀ i : ι, F ∈ (homogEvalIdeal (v i)).toIdeal.symbolicPow m := by
  rw [Ideal.mem_minimalSymbolicPow_iff_forall, minimalPrimes_iInf_homogEvalIdeal hv hsep]
  constructor
  · intro h i
    exact h (homogEvalIdeal (v i)).toIdeal ⟨i, rfl⟩
  · rintro h Q _ ⟨i, rfl⟩
    exact h i

/-- **Affine point-evaluation ideal** `evalIdeal a = RingHom.ker (eval a)` in `MvPolynomial σ K`. -/
noncomputable def evalIdeal {σ K : Type*} [CommSemiring K] (a : σ → K) :
    Ideal (MvPolynomial σ K) :=
  RingHom.ker (eval a)

/-- Definitional expansion of `MvPolynomial.evalIdeal`. -/
theorem evalIdeal_def {σ K : Type*} [CommSemiring K] (a : σ → K) :
    evalIdeal a = RingHom.ker (eval a) :=
  rfl

/-- Membership in `evalIdeal a`: `p ∈ evalIdeal a` iff `eval a p = 0`. -/
@[simp, grind =]
theorem mem_evalIdeal_iff {σ K : Type*} [CommSemiring K] (a : σ → K) {p : MvPolynomial σ K} :
    p ∈ evalIdeal a ↔ eval a p = 0 :=
  Iff.rfl

private lemma evalIdeal_eq_comap_taylorEquiv {σ R : Type*} [CommRing R] (a : σ → R) :
    evalIdeal a = (idealOfVars σ R).comap (taylorEquiv a).toRingHom := by
  ext p
  rw [mem_evalIdeal_iff, Ideal.mem_comap, ← ker_constantCoeff (σ := σ) (R := R), RingHom.mem_ker,
    RingEquiv.coe_toRingHom, AlgEquiv.coe_toRingEquiv, coe_taylorEquiv, constantCoeff_taylor]

/-- Explicit linear-generator form of the affine point ideal:
`evalIdeal a = Ideal.span (Set.range fun i ↦ X i - C (a i))`. -/
theorem evalIdeal_eq_span_X_sub_C {σ R : Type*} [CommRing R] (a : σ → R) :
    evalIdeal a = Ideal.span (Set.range fun i ↦ X i - C (a i)) :=
  ker_eval a

/-- Over a field `K`, the affine point-evaluation ideal `evalIdeal a` is maximal. -/
instance instIsMaximalEvalIdeal {σ K : Type*} [Field K] (a : σ → K) :
    (evalIdeal a).IsMaximal := by
  rw [evalIdeal_def]
  exact RingHom.ker_isMaximal_of_surjective (eval a) fun r ↦ ⟨C r, by simp⟩

/-- Membership in `(evalIdeal a) ^ m` over any commutative ring `R` is characterized by vanishing
order `m ≤ p.orderAt a`. -/
theorem mem_pow_evalIdeal_iff_orderAt {σ R : Type*} [CommRing R] (a : σ → R) (m : ℕ)
    (p : MvPolynomial σ R) :
    p ∈ evalIdeal a ^ m ↔ (m : ℕ∞) ≤ p.orderAt a := by
  have hcomap_map (J : Ideal (MvPolynomial σ R)) :
      J.comap (taylorEquiv a).toRingHom = J.map (taylorEquiv a).symm.toRingHom := by
    refine Ideal.ext fun q ↦ ?_
    rw [Ideal.mem_comap, Ideal.mem_map_iff_of_surjective (taylorEquiv a).symm.toRingHom
      (taylorEquiv a).symm.surjective]
    exact ⟨fun hq ↦ ⟨_, hq, (taylorEquiv a).symm_apply_apply q⟩,
      fun ⟨x, hx, hxq⟩ ↦ by
        rw [← hxq, RingEquiv.coe_toRingHom, AlgEquiv.coe_toRingEquiv,
          RingEquiv.coe_toRingHom, AlgEquiv.coe_toRingEquiv, AlgEquiv.apply_symm_apply]
        exact hx⟩
  have hpow : evalIdeal a ^ m = (idealOfVars σ R ^ m).comap (taylorEquiv a).toRingHom := by
    rw [evalIdeal_eq_comap_taylorEquiv a, hcomap_map, hcomap_map, Ideal.map_pow]
  rw [hpow, Ideal.mem_comap, RingEquiv.coe_toRingHom, AlgEquiv.coe_toRingEquiv, coe_taylorEquiv,
    mem_pow_idealOfVars_iff', le_orderAt_iff]
  simp only [Nat.cast_lt]

/-- Over a field `K`, `(evalIdeal a).symbolicPow m = evalIdeal a ^ m` and membership is
characterized by `(m : ℕ∞) ≤ p.orderAt a`. -/
theorem mem_symbolicPow_evalIdeal_iff_orderAt {σ K : Type*} [Field K] (a : σ → K) (m : ℕ)
    (p : MvPolynomial σ K) :
    p ∈ (evalIdeal a).symbolicPow m ↔ (m : ℕ∞) ≤ p.orderAt a := by
  rw [Ideal.symbolicPow_eq_pow_of_isMaximal (evalIdeal a) m, mem_pow_evalIdeal_iff_orderAt]

private lemma mem_symbolicPow_homogEvalIdeal_iff_exists_homog {σ K : Type*} [Field K]
    (v : σ → K) {m d : ℕ} {F : MvPolynomial σ K} (hF : F.IsHomogeneous d) :
    F ∈ (homogEvalIdeal v).toIdeal.symbolicPow m ↔
      ∃ (r : ℕ) (H : MvPolynomial σ K), H.IsHomogeneous r ∧ eval v H ≠ 0 ∧
        H * F ∈ (homogEvalIdeal v).toIdeal ^ m := by
  refine ⟨fun hF_sym ↦ ?_, ?_⟩
  · obtain ⟨S, hS_not, hSF⟩ := Ideal.mem_symbolicPow_iff.mp hF_sym
    have hS' : ∃ r : ℕ, eval v (homogeneousComponent r S) ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hS_not ((mem_homogEvalIdeal_iff v).mpr hall)
    obtain ⟨r, hr⟩ := hS'
    have hhom_pow : ((homogEvalIdeal v).toIdeal ^ m).IsHomogeneous (homogeneousSubmodule σ K) :=
      (homogEvalIdeal v).isHomogeneous.pow m
    have hcomp_mem : homogeneousComponent (r + d) (S * F) ∈ (homogEvalIdeal v).toIdeal ^ m :=
      homogeneousComponent_mem_of_mem hhom_pow hSF (r + d)
    rw [hF.homogeneousComponent_mul_right S (r + d)] at hcomp_mem
    simp only [Nat.le_add_left, ↓reduceIte, Nat.add_sub_cancel] at hcomp_mem
    exact ⟨r, homogeneousComponent r S, homogeneousComponent_isHomogeneous r S, hr, hcomp_mem⟩
  · rintro ⟨r, H, hH_hom, hHv, hHF⟩
    refine Ideal.mem_symbolicPow_iff.mpr ⟨H, ?_, hHF⟩
    intro hH_mem
    exact hHv ((mem_homogEvalIdeal_iff_of_isHomogeneous v hH_hom).mp hH_mem)

/-- **Projective symbolic-power order characterization.** For a homogeneous polynomial
`F : MvPolynomial (Fin (n + 1)) K` of degree `d`, a point `v : Fin (n + 1) → K` with `v k ≠ 0`,
and its affine chart coordinates `a := fun j ↦ v (k.succAbove j) / v k`, `F` lies in
`(homogEvalIdeal v).toIdeal.symbolicPow m` if and only if the affine dehomogenization
`TauCeti.dehomogenize k F` has vanishing order at least `m` at `a`. -/
theorem mem_symbolicPow_homogEvalIdeal_iff_orderAt {K : Type*} [Field K] {n d : ℕ}
    {F : MvPolynomial (Fin (n + 1)) K} (hF : F.IsHomogeneous d) (v : Fin (n + 1) → K)
    (k : Fin (n + 1)) (hk : v k ≠ 0) (m : ℕ) :
    F ∈ (homogEvalIdeal v).toIdeal.symbolicPow m ↔
      (m : ℕ∞) ≤ (TauCeti.dehomogenize k F).orderAt (fun j ↦ v (k.succAbove j) / v k) := by
  let a : Fin n → K := fun j ↦ v (k.succAbove j) / v k
  have hv_smul : k.insertNth 1 a = (v k)⁻¹ • v := Fin.insertNth_one_div_eq_inv_smul k v hk
  have hid_eq : homogEvalIdeal v = homogEvalIdeal (k.insertNth 1 a) := by
    rw [hv_smul]
    exact (homogEvalIdeal_smul v (inv_ne_zero hk)).symm
  have hsym_iff : F ∈ (homogEvalIdeal v).toIdeal.symbolicPow m ↔
      F ∈ (homogEvalIdeal (k.insertNth 1 a)).toIdeal.symbolicPow m := by
    simp only [Ideal.mem_symbolicPow_iff, hid_eq]
  rw [hsym_iff, ← mem_symbolicPow_evalIdeal_iff_orderAt a m (TauCeti.dehomogenize k F),
    Ideal.symbolicPow_eq_pow_of_isMaximal (evalIdeal a) m]
  let P := homogEvalIdeal (k.insertNth 1 a)
  have hmap_eq : P.toIdeal.map (TauCeti.dehomogenize (R := K) k).toRingHom = evalIdeal a := by
    refine le_antisymm (Ideal.map_le_iff_le_comap.mpr fun G hG ↦ ?_) ?_
    · rw [Ideal.mem_comap, mem_evalIdeal_iff, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
        TauCeti.eval_dehomogenize, ← sum_homogeneousComponent G, map_sum]
      exact Finset.sum_eq_zero fun r _ ↦ hG r
    · rw [evalIdeal_eq_span_X_sub_C, Ideal.span_le]
      rintro _ ⟨j, rfl⟩
      let L : MvPolynomial (Fin (n + 1)) K := X (k.succAbove j) - C (a j) * X k
      have hL_hom : L.IsHomogeneous 1 :=
        (isHomogeneous_X K _).sub ((isHomogeneous_X K k).C_mul (a j))
      have hL_mem : L ∈ P.toIdeal := by
        rw [HomogeneousIdeal.mem_iff, mem_homogEvalIdeal_iff_of_isHomogeneous _ hL_hom]
        simp [L]
      have hL_deh : TauCeti.dehomogenize k L = X j - C (a j) := by
        simp [L]
      dsimp only
      rw [← hL_deh]
      exact Ideal.mem_map_of_mem (TauCeti.dehomogenize (R := K) k).toRingHom hL_mem
  have hmap_pow : (P.toIdeal ^ m).map (TauCeti.dehomogenize (R := K) k).toRingHom =
      evalIdeal a ^ m := by
    rw [Ideal.map_pow, hmap_eq]
  constructor
  · intro hF_sym
    obtain ⟨r, H, hH_hom, hHv, hHF⟩ :=
      (mem_symbolicPow_homogEvalIdeal_iff_exists_homog (k.insertNth 1 a) hF).mp hF_sym
    have hmul_mem : TauCeti.dehomogenize k H * TauCeti.dehomogenize k F ∈ evalIdeal a ^ m := by
      rw [← map_mul, ← hmap_pow]
      exact Ideal.mem_map_of_mem _ hHF
    have hH_not : TauCeti.dehomogenize k H ∉ evalIdeal a := by
      rw [mem_evalIdeal_iff, TauCeti.eval_dehomogenize]
      exact hHv
    have hsym_mem : TauCeti.dehomogenize k F ∈ (evalIdeal a).symbolicPow m :=
      Ideal.mem_symbolicPow_iff.mpr ⟨TauCeti.dehomogenize k H, hH_not, hmul_mem⟩
    rwa [Ideal.symbolicPow_eq_pow_of_isMaximal (evalIdeal a) m] at hsym_mem
  · intro hdeh
    rw [← hmap_pow, AlgHom.toRingHom_eq_coe] at hdeh
    obtain ⟨N, hpow⟩ := MvPolynomial.exists_X_pow_mul_mem_of_dehomogenize_mem (P ^ m) k hF hdeh
    refine Ideal.mem_symbolicPow_iff.mpr ⟨X k ^ N, ?_, hpow⟩
    intro hmem
    have hev := (mem_homogEvalIdeal_iff_of_isHomogeneous _ (isHomogeneous_X_pow k N)).mp hmem
    simp at hev

end PointEvaluationSymbolicPowers

section ProjectiveBezout

private noncomputable def mvFinOneEquivPoly (K : Type*) [CommSemiring K] :
    MvPolynomial (Fin 1) K ≃ₐ[K] Polynomial K :=
  AlgEquiv.ofAlgHom (aeval (fun _ ↦ Polynomial.X)) (Polynomial.aeval (X 0))
    (by ext1; simp)
    (algHom_ext fun i ↦ by rw [Fin.eq_zero i]; simp)

private lemma homogEvalIdeal_fin_two_eq_span {K : Type*} [Field K] (w : Fin 2 → K) (hw : w ≠ 0) :
    (homogEvalIdeal w).toIdeal = Ideal.span {C (w 1) * X 0 - C (w 0) * X 1} := by
  let Lw : MvPolynomial (Fin 2) K := C (w 1) * X 0 - C (w 0) * X 1
  have hLw_hom : Lw.IsHomogeneous 1 :=
    ((isHomogeneous_X K 0).C_mul (w 1)).sub ((isHomogeneous_X K 1).C_mul (w 0))
  refine le_antisymm ?_ (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr ?_))
  · intro G hG
    rw [← sum_homogeneousComponent G]
    refine Ideal.sum_mem _ fun e _ ↦ ?_
    have hGe_hom : (homogeneousComponent e G).IsHomogeneous e :=
      homogeneousComponent_isHomogeneous e G
    have hGe_eval : eval w (homogeneousComponent e G) = 0 := hG e
    rcases eq_or_ne (homogeneousComponent e G) 0 with h0 | hne
    · rw [h0]
      exact Ideal.zero_mem _
    · rcases Nat.eq_zero_or_pos e with rfl | he_pos
      · exfalso
        have hC : homogeneousComponent 0 G = C (G.coeff 0) := homogeneousComponent_zero G
        rw [hC, eval_C] at hGe_eval
        rw [hC, hGe_eval, map_zero] at hne
        exact hne rfl
      · obtain ⟨k, hk⟩ := Function.ne_iff.mp hw
        let a : K := w (k.succAbove 0) / w k
        let g : MvPolynomial (Fin 1) K := TauCeti.dehomogenize k (homogeneousComponent e G)
        have hg_eval : eval (fun _ ↦ a) g = 0 := by
          have ha_eq : (fun j : Fin 1 ↦ w (k.succAbove j) / w k) = fun _ ↦ a := by
            ext j; rw [Fin.eq_zero j]
          dsimp only [g]
          rw [← ha_eq, TauCeti.eval_dehomogenize_div k hGe_hom w hk, hGe_eval, mul_zero]
        let e₁ := mvFinOneEquivPoly K
        have he₁_eval : (e₁ g).eval a = 0 := by
          have h_ev : ∀ p : MvPolynomial (Fin 1) K, (e₁ p).eval a = eval (fun _ ↦ a) p := by
            intro p
            induction p using MvPolynomial.induction_on with
            | C r => simp [e₁, mvFinOneEquivPoly]
            | add p₁ p₂ hp₁ hp₂ => simp [hp₁, hp₂]
            | mul_X p₁ i hp₁ =>
              rw [map_mul, map_mul, Polynomial.eval_mul, hp₁]
              simp [e₁, mvFinOneEquivPoly]
          exact (h_ev g).trans hg_eval
        obtain ⟨q₀, hq₀⟩ := Polynomial.dvd_iff_isRoot.mpr he₁_eval
        let q : MvPolynomial (Fin 1) K := e₁.symm q₀
        have hg_eq : g = (X 0 - C a) * q := by
          apply e₁.injective
          have hsub : e₁ (X 0 - C a) = Polynomial.X - Polynomial.C a := by
            simp [e₁, mvFinOneEquivPoly]
          rw [map_mul, hsub, e₁.apply_symm_apply q₀, hq₀]
        have hq0 : q ≠ 0 := by
          intro hq_zero
          rw [hq_zero, mul_zero] at hg_eq
          exact hne (TauCeti.dehomogenize_injOn k e hGe_hom (isHomogeneous_zero _ _ e)
            (by simpa [g] using hg_eq))
        have hq₀0 : q₀ ≠ 0 := fun h ↦ hq0 (by simp [q, h])
        have hq_deg : q.totalDegree ≤ e - 1 := by
          have hq_le : q.totalDegree ≤ q₀.natDegree := by
            have hq_eq : q = Polynomial.aeval (X (R := K) 0) q₀ := rfl
            rw [hq_eq, Polynomial.aeval_def, Polynomial.eval₂_eq_sum]
            refine totalDegree_finsetSum_le fun j hj ↦ ?_
            have hX : ((X (R := K) 0 : MvPolynomial (Fin 1) K) ^ j).totalDegree ≤ j := by simp
            exact (totalDegree_mul _ _).trans
              (by simpa using hX.trans (Polynomial.le_natDegree_of_mem_supp _ hj))
          have hg_le : (e₁ g).natDegree ≤ g.totalDegree := by
            have h := aeval_natDegree_le g (le_rfl) (fun _ : Fin 1 ↦ Polynomial.X)
              (n := 1) (fun _ ↦ by simp)
            simpa [e₁, mvFinOneEquivPoly, aeval_def, Polynomial.algebraMap_eq] using h
          have h1 : 1 + q₀.natDegree = (e₁ g).natDegree := by
            rw [hq₀, Polynomial.natDegree_mul (Polynomial.X_sub_C_ne_zero a) hq₀0,
              Polynomial.natDegree_X_sub_C]
          have h2 : (e₁ g).natDegree ≤ e :=
            hg_le.trans ((TauCeti.totalDegree_dehomogenize_le k _).trans hGe_hom.totalDegree_le)
          omega
        obtain ⟨Q, hQ_hom, hQ_deh⟩ := TauCeti.exists_isHomogeneous_dehomogenize_eq k hq_deg
        let L' : MvPolynomial (Fin 2) K := X (k.succAbove 0) - C a * X k
        have hL'_hom : L'.IsHomogeneous 1 :=
          (isHomogeneous_X K _).sub ((isHomogeneous_X K k).C_mul a)
        have hL'Q_hom : (L' * Q).IsHomogeneous e := by
          simpa only [Nat.add_sub_cancel' he_pos] using hL'_hom.mul hQ_hom
        have hG_eq : homogeneousComponent e G = L' * Q := by
          apply TauCeti.dehomogenize_injOn k e hGe_hom hL'Q_hom
          simp [g, L', map_mul, map_sub, hQ_deh, hg_eq]
        have hL'_mem : L' ∈ Ideal.span {Lw} := by
          have hk_cases : k = 0 ∨ k = 1 := by fin_cases k <;> simp
          rcases hk_cases with rfl | rfl
          · have hinv : (C (w 0)⁻¹ : MvPolynomial (Fin 2) K) * C (w 0) = 1 := by
              rw [← map_mul, inv_mul_cancel₀ hk, map_one]
            have hL'_eq : L' = (-C (w 0)⁻¹) * Lw := by
              dsimp only [L', Lw, a]
              rw [Fin.succAbove_zero, Fin.succ_zero_eq_one, div_eq_inv_mul, map_mul]
              rw [neg_mul, mul_sub, ← mul_assoc, ← mul_assoc, hinv, one_mul]
              ring
            exact hL'_eq ▸ Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_singleton Lw))
          · have hinv : (C (w 1)⁻¹ : MvPolynomial (Fin 2) K) * C (w 1) = 1 := by
              rw [← map_mul, inv_mul_cancel₀ hk, map_one]
            have hL'_eq : L' = C (w 1)⁻¹ * Lw := by
              dsimp only [L', Lw, a]
              have hs10 : (1 : Fin 2).succAbove 0 = 0 := rfl
              rw [hs10, div_eq_inv_mul, map_mul, mul_sub, ← mul_assoc, ← mul_assoc, hinv, one_mul]
            exact hL'_eq ▸ Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_singleton Lw))
        rw [hG_eq]
        exact Ideal.mul_mem_right _ _ hL'_mem
  · exact (mem_homogEvalIdeal_iff_of_isHomogeneous w hLw_hom).mpr (by simp [Lw]; ring)

private lemma dvd_of_prime_pow_dvd_mul_of_not_dvd {R : Type*} [CommRing R] [IsDomain R]
    {π A Q : R} (hπ : Prime π) (hA : ¬ π ∣ A) (k : ℕ) (hk : π ^ k ∣ A * Q) :
    π ^ k ∣ Q := by
  induction k generalizing Q with
  | zero => simp
  | succ k ih =>
    have h1 : π ∣ A * Q := (dvd_pow_self π (Nat.succ_ne_zero k)).trans hk
    have hQ : π ∣ Q := (hπ.dvd_or_dvd h1).resolve_left hA
    obtain ⟨Q', rfl⟩ := hQ
    have hmul : π ^ k ∣ A * Q' := by
      obtain ⟨z, hz⟩ := hk
      refine ⟨z, ?_⟩
      apply mul_left_cancel₀ hπ.ne_zero
      calc
        π * (A * Q') = A * (π * Q') := by ring
        _ = π ^ (k + 1) * z := hz
        _ = π * (π ^ k * z) := by rw [pow_succ']; ring
    obtain ⟨w, hw⟩ := ih hmul
    exact ⟨w, by rw [hw]; ring⟩

private lemma prime_pow_dvd_prod_of_nonassoc {R : Type*} [CommRing R] [IsDomain R]
    {α : Type*} (S : Finset α) (L : α → R) (m : α → ℕ) (G : R)
    (hprime : ∀ p ∈ S, Prime (L p))
    (hnondiv : ∀ p ∈ S, ∀ q ∈ S, p ≠ q → ¬ L p ∣ L q)
    (hdvd : ∀ p ∈ S, L p ^ m p ∣ G) :
    (∏ p ∈ S, L p ^ m p) ∣ G := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a S ha ih =>
    rw [Finset.prod_insert ha]
    have hS_prod : (∏ p ∈ S, L p ^ m p) ∣ G :=
      ih (fun p hp ↦ hprime p (Finset.mem_insert_of_mem hp))
        (fun p hp q hq hpq ↦ hnondiv p (Finset.mem_insert_of_mem hp)
          q (Finset.mem_insert_of_mem hq) hpq)
        (fun p hp ↦ hdvd p (Finset.mem_insert_of_mem hp))
    obtain ⟨Q, hQ⟩ := hS_prod
    have hPa : Prime (L a) := hprime a (Finset.mem_insert_self a S)
    have hnot_prod : ¬ L a ∣ ∏ p ∈ S, L p ^ m p := by
      have hsub : ∀ T : Finset α, T ⊆ S → (L a ∣ ∏ p ∈ T, L p ^ m p) → False := by
        intro T
        induction T using Finset.induction_on with
        | empty => intro _ h1; exact hPa.not_dvd_one h1
        | insert b T hb ihT =>
          intro hsub hdiv
          rw [Finset.prod_insert hb] at hdiv
          rcases hPa.dvd_or_dvd hdiv with hb_pow | hT
          · have hb_mem : b ∈ S := hsub (Finset.mem_insert_self b T)
            exact hnondiv a (Finset.mem_insert_self a S) b (Finset.mem_insert_of_mem hb_mem)
              (fun h ↦ ha (h ▸ hb_mem)) (hPa.dvd_of_dvd_pow hb_pow)
          · exact ihT (fun x hx ↦ hsub (Finset.mem_insert_of_mem hx)) hT
      exact fun h ↦ hsub S Finset.Subset.rfl h
    have ha_Q : L a ^ m a ∣ Q :=
      dvd_of_prime_pow_dvd_mul_of_not_dvd hPa hnot_prod (m a)
        (hQ ▸ hdvd a (Finset.mem_insert_self a S))
    obtain ⟨R₀, rfl⟩ := ha_Q
    exact ⟨R₀, by rw [hQ]; ring⟩

/-- **Projective Bézout line-divisibility.** Let `L` be a nonzero homogeneous linear form and `F` a
homogeneous polynomial of degree `d` in `K[X₀, X₁, X₂]` over any field `K`. If `S` is a finite
family of pairwise non-proportional nonzero vectors `v p ∈ K³` lying on `L = 0` such that
`F ∈ (homogEvalIdeal (v p)).toIdeal.symbolicPow (m p)` for all `p ∈ S` and `d < ∑ p ∈ S, m p`,
then `L ∣ F`. -/
theorem linearForm_dvd_of_mem_symbolicPow {K α : Type*} [Field K] {d : ℕ}
    {L F : MvPolynomial (Fin 3) K} (hL_hom : L.IsHomogeneous 1) (hL0 : L ≠ 0)
    (hF_hom : F.IsHomogeneous d) {S : Finset α} {v : α → (Fin 3 → K)} {m : α → ℕ}
    (hv : ∀ p ∈ S, v p ≠ 0)
    (hsep : ∀ p ∈ S, ∀ q ∈ S, p ≠ q → ¬ ∃ c : K, v p = c • v q)
    (hL_eval : ∀ p ∈ S, eval (v p) L = 0)
    (hF_mem : ∀ p ∈ S, F ∈ (homogEvalIdeal (v p)).toIdeal.symbolicPow (m p))
    (hd : d < ∑ p ∈ S, m p) :
    L ∣ F := by
  let c : Fin 3 → K := fun i ↦ L.coeff (Finsupp.single i 1)
  have hL_sum : L = ∑ i : Fin 3, C (c i) * X i := by
    have h1 : homogeneousComponent 1 L = L := homogeneousComponent_eq_self hL_hom
    rw [← h1, homogeneousComponent_one_eq_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [smul_eq_C_mul]
  have hex_k : ∃ k : Fin 3, c k ≠ 0 := by
    by_contra! h0
    apply hL0
    rw [hL_sum]
    exact Finset.sum_eq_zero fun i _ ↦ by simp [h0 i]
  obtain ⟨k, hk⟩ := hex_k
  let j₀ : Fin 3 := k.succAbove 0
  let j₁ : Fin 3 := k.succAbove 1
  let g : Fin 3 → MvPolynomial (Fin 2) K :=
    k.insertNth (-(C (c j₀ / c k) * X 0 + C (c j₁ / c k) * X 1)) X
  let φ : MvPolynomial (Fin 3) K →ₐ[K] MvPolynomial (Fin 2) K := aeval g
  have hg_hom : ∀ i : Fin 3, (g i).IsHomogeneous 1 := by
    intro i
    refine Fin.succAboveCases k ?_ (fun r ↦ ?_) i
    · simp only [g, Fin.insertNth_apply_same]
      exact (((isHomogeneous_X K 0).C_mul _).add ((isHomogeneous_X K 1).C_mul _)).neg
    · simp only [g, Fin.insertNth_apply_succAbove]
      exact isHomogeneous_X K r
  have hφ_hom : ∀ {e : ℕ} {G : MvPolynomial (Fin 3) K},
      G.IsHomogeneous e → (φ G).IsHomogeneous e := fun {e G} hG ↦ by
    simpa only [one_mul] using hG.aeval g hg_hom
  have hL_mod : ∀ G : MvPolynomial (Fin 3) K,
      G - rename k.succAbove (φ G) ∈ Ideal.span {L} := by
    intro G
    induction G using MvPolynomial.induction_on with
    | C r => simp [φ]
    | add p q hp hq =>
      have heq : p + q - rename k.succAbove (φ (p + q)) =
          (p - rename k.succAbove (φ p)) + (q - rename k.succAbove (φ q)) := by
        rw [map_add, map_add]; ring
      exact heq ▸ Ideal.add_mem _ hp hq
    | mul_X p i hp =>
      have hXi : X i - rename k.succAbove (φ (X i)) ∈ Ideal.span {L} := by
        refine Fin.succAboveCases k ?_ (fun r ↦ ?_) i
        · simp only [φ, aeval_X, g, Fin.insertNth_apply_same, map_neg, map_add, map_mul,
            rename_C, rename_X]
          have hL_exp : L = C (c k) * X k + C (c j₀) * X j₀ + C (c j₁) * X j₁ := by
            conv_lhs => rw [hL_sum]
            rw [Fin.sum_univ_succAbove _ k, Fin.sum_univ_two]
            simp only [j₀, j₁]; ring
          have hdiff : X k - -(C (c j₀ / c k) * X j₀ + C (c j₁ / c k) * X j₁) =
              C (c k)⁻¹ * L := by
            have hinv : (C (c k)⁻¹ : MvPolynomial (Fin 3) K) * C (c k) = 1 := by
              rw [← map_mul, inv_mul_cancel₀ hk, map_one]
            have hdiv0 : (C (c k)⁻¹ : MvPolynomial (Fin 3) K) * C (c j₀) = C (c j₀ / c k) := by
              rw [← map_mul, div_eq_inv_mul, mul_comm]
            have hdiv1 : (C (c k)⁻¹ : MvPolynomial (Fin 3) K) * C (c j₁) = C (c j₁ / c k) := by
              rw [← map_mul, div_eq_inv_mul, mul_comm]
            rw [hL_exp, mul_add, mul_add, ← mul_assoc, ← mul_assoc, ← mul_assoc, hinv, one_mul,
              hdiv0, hdiv1]
            ring
          rw [hdiff]
          exact Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_singleton L))
        · simp [φ, g]
      have heq : p * X i - rename k.succAbove (φ (p * X i)) =
          (p - rename k.succAbove (φ p)) * X i +
            rename k.succAbove (φ p) * (X i - rename k.succAbove (φ (X i))) := by
        rw [map_mul, map_mul]; ring
      exact heq ▸ Ideal.add_mem _ (Ideal.mul_mem_right _ _ hp) (Ideal.mul_mem_left _ _ hXi)
  have hφ_zero_dvd : φ F = 0 → L ∣ F := by
    intro h0
    have hmem := hL_mod F
    rw [h0, map_zero, sub_zero] at hmem
    exact Ideal.mem_span_singleton.mp hmem
  let w : α → (Fin 2 → K) := fun p j ↦ v p (k.succAbove j)
  have hL_eval_eq (u : Fin 3 → K) :
      eval u L = c k * u k + c j₀ * u j₀ + c j₁ * u j₁ := by
    conv_lhs => rw [hL_sum]
    rw [map_sum, Fin.sum_univ_succAbove _ k, Fin.sum_univ_two]
    simp [j₀, j₁, add_assoc]
  have heval_φ (p : α) (hp : p ∈ S) (G : MvPolynomial (Fin 3) K) :
      eval (w p) (φ G) = eval (v p) G := by
    have hcomp : (aeval (w p)).comp φ = aeval (v p) := by
      refine algHom_ext fun i ↦ ?_
      refine Fin.succAboveCases k ?_ (fun r ↦ ?_) i
      · simp only [AlgHom.comp_apply, φ, aeval_X, g, Fin.insertNth_apply_same, map_neg, map_add,
          map_mul, aeval_C, Algebra.algebraMap_self, RingHom.id_apply]
        have hev := hL_eval p hp
        rw [hL_eval_eq] at hev
        have hw0 : w p 0 = v p j₀ := rfl
        have hw1 : w p 1 = v p j₁ := rfl
        rw [hw0, hw1]
        field_simp [hk]
        linear_combination -hev
      · simp [φ, g, w]
    simpa [aeval_eq_eval] using AlgHom.congr_fun hcomp G
  have hw_ne : ∀ p ∈ S, w p ≠ 0 := by
    intro p hp hw0
    have hv0 : v p j₀ = 0 := congr_fun hw0 0
    have hv1 : v p j₁ = 0 := congr_fun hw0 1
    have hev := hL_eval p hp
    rw [hL_eval_eq, hv0, hv1, mul_zero, mul_zero, add_zero, add_zero, mul_eq_zero] at hev
    have hvk : v p k = 0 := hev.resolve_left hk
    apply hv p hp
    ext i
    refine Fin.succAboveCases k hvk (fun r ↦ ?_) i
    exact congr_fun hw0 r
  have hw_sep : ∀ p ∈ S, ∀ q ∈ S, p ≠ q → ¬ ∃ t : K, w p = t • w q := by
    rintro p hp q hq hpq ⟨t, ht⟩
    apply hsep p hp q hq hpq
    refine ⟨t, funext fun i ↦ ?_⟩
    refine Fin.succAboveCases k ?_ (fun r ↦ ?_) i
    · have hp_ev := hL_eval p hp
      have hq_ev := hL_eval q hq
      rw [hL_eval_eq] at hp_ev hq_ev
      have h0 : v p j₀ = t * v q j₀ := congr_fun ht 0
      have h1 : v p j₁ = t * v q j₁ := congr_fun ht 1
      have hdiff : c k * (v p k - t * v q k) = 0 := by
        linear_combination hp_ev - t * hq_ev - c j₀ * h0 - c j₁ * h1
      simp only [Pi.smul_apply, smul_eq_mul]
      exact sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_left hk)
    · exact congr_fun ht r
  let Lp : α → MvPolynomial (Fin 2) K := fun p ↦ C (w p 1) * X 0 - C (w p 0) * X 1
  have hLp_hom : ∀ p, (Lp p).IsHomogeneous 1 := fun p ↦
    ((isHomogeneous_X K 0).C_mul (w p 1)).sub ((isHomogeneous_X K 1).C_mul (w p 0))
  have hfin2 (r : Fin 2) : r = 0 ∨ r = 1 := by fin_cases r <;> simp
  have hLp_ne : ∀ p ∈ S, Lp p ≠ 0 := by
    intro p hp h0
    have hc0 : (Lp p).coeff (Finsupp.single 0 1) = w p 1 := by
      simp [Lp, coeff_C_mul, coeff_X, Finsupp.single_left_inj one_ne_zero]
    have hc1 : (Lp p).coeff (Finsupp.single 1 1) = -w p 0 := by
      simp [Lp, coeff_C_mul, coeff_X, Finsupp.single_left_inj one_ne_zero]
    rw [h0] at hc0 hc1
    simp only [AddMonoidAlgebra.coeff_zero] at hc0 hc1
    apply hw_ne p hp
    ext r
    rcases hfin2 r with rfl | rfl
    · exact neg_eq_zero.mp hc1.symm
    · exact hc0.symm
  have hLp_prime : ∀ p ∈ S, Prime (Lp p) := by
    intro p hp
    rw [← Ideal.span_singleton_prime (hLp_ne p hp),
      ← homogEvalIdeal_fin_two_eq_span (w p) (hw_ne p hp)]
    exact isPrime_homogEvalIdeal (w p)
  have hLp_nondiv : ∀ p ∈ S, ∀ q ∈ S, p ≠ q → ¬ Lp p ∣ Lp q := by
    intro p hp q hq hpq hdvd_pq
    have hmem : Lp q ∈ (homogEvalIdeal (w p)).toIdeal := by
      rw [homogEvalIdeal_fin_two_eq_span (w p) (hw_ne p hp)]
      exact Ideal.mem_span_singleton.mpr hdvd_pq
    have hev : eval (w p) (Lp q) = 0 :=
      (mem_homogEvalIdeal_iff_of_isHomogeneous (w p) (hLp_hom q)).mp hmem
    simp only [Lp, map_sub, map_mul, eval_C, eval_X] at hev
    apply hw_sep p hp q hq hpq
    by_cases hwq0 : w q 0 = 0
    · have hwq1 : w q 1 ≠ 0 := fun h1 ↦ hw_ne q hq <| by
        ext r
        rcases hfin2 r with rfl | rfl <;> assumption
      rw [hwq0, zero_mul, sub_zero, mul_eq_zero] at hev
      have hwp0 : w p 0 = 0 := hev.resolve_left hwq1
      refine ⟨w p 1 / w q 1, funext fun r ↦ ?_⟩
      rcases hfin2 r with rfl | rfl <;> simp [hwp0, hwq0, div_mul_cancel₀ _ hwq1]
    · refine ⟨w p 0 / w q 0, funext fun r ↦ ?_⟩
      rcases hfin2 r with rfl | rfl
      · simp [div_mul_cancel₀ _ hwq0]
      · simp only [Pi.smul_apply, smul_eq_mul]
        field_simp [hwq0]
        linear_combination -hev
  have hLp_pow_dvd : ∀ p ∈ S, Lp p ^ m p ∣ φ F := by
    intro p hp
    have hmap_le : (homogEvalIdeal (v p)).toIdeal.map φ.toRingHom ≤
        (homogEvalIdeal (w p)).toIdeal := by
      rw [Ideal.map_le_iff_le_comap]
      intro G hG
      rw [Ideal.mem_comap, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, HomogeneousIdeal.mem_iff,
        ← sum_homogeneousComponent G, map_sum]
      refine Ideal.sum_mem _ fun r _ ↦ ?_
      rw [HomogeneousIdeal.mem_iff, mem_homogEvalIdeal_iff_of_isHomogeneous (w p)
        (hφ_hom (homogeneousComponent_isHomogeneous r G)), heval_φ p hp]
      exact hG r
    obtain ⟨r, H, hH_hom, hHv, hHF⟩ :=
      (mem_symbolicPow_homogEvalIdeal_iff_exists_homog (v p) hF_hom).mp (hF_mem p hp)
    have hmul_mem : φ H * φ F ∈ (homogEvalIdeal (w p)).toIdeal ^ m p := by
      rw [← map_mul]
      have hpow_map : φ (H * F) ∈ Ideal.map φ.toRingHom (homogEvalIdeal (v p)).toIdeal ^ m p := by
        rw [← Ideal.map_pow]
        exact Ideal.mem_map_of_mem φ.toRingHom hHF
      exact Ideal.pow_right_mono hmap_le (m p) hpow_map
    have hH_not : φ H ∉ (homogEvalIdeal (w p)).toIdeal := by
      intro hmem
      have h0 := (mem_homogEvalIdeal_iff_of_isHomogeneous (w p) (hφ_hom hH_hom)).mp hmem
      rw [heval_φ p hp] at h0
      exact hHv h0
    have hsp : (homogEvalIdeal (w p)).toIdeal = Ideal.span {Lp p} :=
      homogEvalIdeal_fin_two_eq_span (w p) (hw_ne p hp)
    have : (Ideal.span {Lp p}).IsPrime := hsp ▸ isPrime_homogEvalIdeal (w p)
    have hφF_span : φ F ∈ (Ideal.span {Lp p}).symbolicPow (m p) :=
      Ideal.mem_symbolicPow_iff.mpr ⟨φ H, hsp ▸ hH_not, hsp ▸ hmul_mem⟩
    rw [Ideal.symbolicPow_span_singleton_eq_pow, Ideal.span_singleton_pow,
      Ideal.mem_span_singleton] at hφF_span
    exact hφF_span
  have hprod_dvd : (∏ p ∈ S, Lp p ^ m p) ∣ φ F :=
    prime_pow_dvd_prod_of_nonassoc S Lp m (φ F) hLp_prime hLp_nondiv hLp_pow_dvd
  apply hφ_zero_dvd
  by_contra hφ0
  obtain ⟨Q, hQ⟩ := hprod_dvd
  have hQ0 : Q ≠ 0 := by
    rintro rfl
    rw [mul_zero] at hQ
    exact hφ0 hQ
  have hprod_ne : (∏ p ∈ S, Lp p ^ m p) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun p hp ↦ pow_ne_zero (m p) (hLp_ne p hp)
  have hprod_hom : (∏ p ∈ S, Lp p ^ m p).IsHomogeneous (∑ p ∈ S, m p) :=
    IsHomogeneous.prod S (fun p ↦ Lp p ^ m p) m fun p _ ↦ by
      simpa only [one_mul] using (hLp_hom p).pow (m p)
  have hdeg_eq : (φ F).totalDegree = (∏ p ∈ S, Lp p ^ m p).totalDegree + Q.totalDegree := by
    rw [hQ, totalDegree_mul_of_isDomain hprod_ne hQ0]
  rw [(hφ_hom hF_hom).totalDegree hφ0, hprod_hom.totalDegree hprod_ne] at hdeg_eq
  omega

/-- Projective Bézout line-divisibility for minimal-prime symbolic powers: if a homogeneous form
`F` of degree `d` lies in `(⨅ i, (homogEvalIdeal (v i)).toIdeal).minimalSymbolicPow k` at
`Fintype.card ι` pairwise non-proportional nonzero points on `L = 0` and `d < Fintype.card ι * k`,
then `L ∣ F`. -/
theorem linearForm_dvd_of_mem_minimalSymbolicPow {K ι : Type*} [Field K] [Fintype ι] {d k : ℕ}
    {L F : MvPolynomial (Fin 3) K} (hL_hom : L.IsHomogeneous 1) (hL0 : L ≠ 0)
    (hF_hom : F.IsHomogeneous d) {v : ι → (Fin 3 → K)} (hv : ∀ i, v i ≠ 0)
    (hsep : ∀ i j, i ≠ j → ¬ ∃ c : K, v i = c • v j)
    (hL_eval : ∀ i, eval (v i) L = 0)
    (hF_mem : F ∈ (⨅ i : ι, (homogEvalIdeal (v i)).toIdeal).minimalSymbolicPow k)
    (hd : d < Fintype.card ι * k) :
    L ∣ F := by
  refine linearForm_dvd_of_mem_symbolicPow hL_hom hL0 hF_hom (S := Finset.univ)
    (fun i _ ↦ hv i) (fun i _ j _ hij ↦ hsep i j hij) (fun i _ ↦ hL_eval i)
    (fun i _ ↦ (mem_minimalSymbolicPow_iInf_homogEvalIdeal_iff hv hsep k F).mp hF_mem i) ?_
  simpa using hd

end ProjectiveBezout

end MvPolynomial

/-! ### 4. Concrete `[Nontrivial]` witnesses over `ℚ` -/

section Witnesses

attribute [local instance] MvPolynomial.gradedAlgebra

private lemma threePoints_projPlane_rat_valid :
    let v : Fin 3 → (Fin 3 → ℚ) := ![![1, 0, 0], ![0, 1, 0], ![0, 0, 1]]
    (∀ i, v i ≠ 0) ∧ (∀ i j, i ≠ j → ¬ ∃ c : ℚ, v i = c • v j) := by
  refine ⟨fun i h0 ↦ ?_, fun i j hij ⟨c, hc⟩ ↦ ?_⟩
  · fin_cases i
    · exact one_ne_zero (congr_fun h0 0)
    · exact one_ne_zero (congr_fun h0 1)
    · exact one_ne_zero (congr_fun h0 2)
  · fin_cases i <;> fin_cases j
    · exact hij rfl
    · have h0 := congr_fun hc 0; simp at h0
    · have h0 := congr_fun hc 0; simp at h0
    · have h1 := congr_fun hc 1; simp at h1
    · exact hij rfl
    · have h1 := congr_fun hc 1; simp at h1
    · have h2 := congr_fun hc 2; simp at h2
    · have h2 := congr_fun hc 2; simp at h2
    · exact hij rfl

/-- Over `ℚ`, the homogeneous ideal `P = (homogEvalIdeal ![1, 0, 0]).toIdeal` in `ℚ[X₀, X₁, X₂]`
has initial degree `1`, symbolic initial degrees `α(P^{(m)}) = m` for all `m ≥ 1`, and
Waldschmidt constant `1`. -/
theorem Ideal.initialDegree_and_waldschmidtConstant_point_rat :
    let 𝒜 := MvPolynomial.homogeneousSubmodule (Fin 3) ℚ
    let P := (MvPolynomial.homogEvalIdeal (![1, 0, 0] : Fin 3 → ℚ)).toIdeal
    P.initialDegree 𝒜 = 1 ∧
      (∀ m : ℕ, m ≠ 0 → (P.minimalSymbolicPow m).initialDegree 𝒜 = m) ∧
      P.waldschmidtConstant 𝒜 = 1 := by
  intro 𝒜 P
  have hP_sym (m : ℕ) (hm : m ≠ 0) : (P.minimalSymbolicPow m).initialDegree 𝒜 = m := by
    have hprime : P.IsPrime := MvPolynomial.isPrime_homogEvalIdeal _
    rw [Ideal.minimalSymbolicPow_of_isPrime]
    refine le_antisymm ?_ ?_
    · refine Ideal.initialDegree_le_of_mem ?_
        ((MvPolynomial.mem_homogeneousSubmodule m _).mpr (MvPolynomial.isHomogeneous_X_pow 1 m))
        (pow_ne_zero m (MvPolynomial.X_ne_zero 1))
      refine Ideal.pow_le_symbolicPow P m (Ideal.pow_mem_pow ?_ m)
      rw [HomogeneousIdeal.mem_iff,
        MvPolynomial.mem_homogEvalIdeal_iff_of_isHomogeneous _ (MvPolynomial.isHomogeneous_X ℚ 1)]
      simp
    · rw [Ideal.le_initialDegree_iff]
      intro d hd f hfP hf𝒜
      by_contra hf0
      have hf_hom : f.IsHomogeneous d := (MvPolynomial.mem_homogeneousSubmodule d f).mp hf𝒜
      have hdeh_ne : TauCeti.dehomogenize (0 : Fin 3) f ≠ 0 := fun h0 ↦
        hf0 (TauCeti.dehomogenize_injOn 0 d hf_hom (MvPolynomial.isHomogeneous_zero _ _ d)
          (by simpa using h0))
      have hord : (m : ℕ∞) ≤ (TauCeti.dehomogenize (0 : Fin 3) f).orderAt 0 := by
        have h := (MvPolynomial.mem_symbolicPow_homogEvalIdeal_iff_orderAt hf_hom
          (![1, 0, 0] : Fin 3 → ℚ) 0 (by simp) m).mp hfP
        convert h using 2
        ext j
        fin_cases j <;> simp
      have hle : (m : ℕ∞) ≤ d := hord.trans <|
        (MvPolynomial.orderAt_le_totalDegree hdeh_ne 0).trans <|
          by exact_mod_cast (TauCeti.totalDegree_dehomogenize_le 0 f).trans hf_hom.totalDegree_le
      exact (lt_of_le_of_lt hle hd).false
  have h1 := hP_sym 1 one_ne_zero
  rw [Ideal.minimalSymbolicPow_of_isPrime, Ideal.symbolicPow_one] at h1
  refine ⟨h1, hP_sym, ?_⟩
  · refine le_antisymm ?_ ?_
    · have h := Ideal.waldschmidtConstant_le_div 𝒜 P one_ne_zero
      rw [hP_sym 1 one_ne_zero, ENat.toNat_natCast, Nat.cast_one, div_one] at h
      exact h
    · rw [Ideal.le_waldschmidtConstant_iff]
      intro m hm
      rw [hP_sym m hm, ENat.toNat_natCast, div_self (Nat.cast_ne_zero.mpr hm)]

private lemma threePoints_deg_bound {m d : ℕ} {f : MvPolynomial (Fin 3) ℚ}
    (hf_hom : f.IsHomogeneous d) (hf0 : f ≠ 0)
    (hf_mem : f ∈ (⨅ i : Fin 3,
      (MvPolynomial.homogEvalIdeal
        (![![1, 0, 0], ![0, 1, 0], ![0, 0, 1]] i : Fin 3 → ℚ)).toIdeal).minimalSymbolicPow m) :
    3 * m ≤ 2 * d := by
  let v : Fin 3 → (Fin 3 → ℚ) := ![![1, 0, 0], ![0, 1, 0], ![0, 0, 1]]
  have hvalid := threePoints_projPlane_rat_valid
  obtain ⟨s, hs⟩ := MvPolynomial.support_nonempty.mpr hf0
  have hs_deg : s.degree = d := by
    rw [Finsupp.degree_eq_weight_one]
    exact hf_hom (MvPolynomial.mem_support_iff.mp hs)
  have hsym :=
    (MvPolynomial.mem_minimalSymbolicPow_iInf_homogEvalIdeal_iff hvalid.1 hvalid.2 m f).mp hf_mem
  have hchart (k : Fin 3) : m ≤ s (k.succAbove 0) + s (k.succAbove 1) := by
    have hk1 : v k k = 1 := by fin_cases k <;> rfl
    have hvk_ne : v k k ≠ 0 := by rw [hk1]; exact one_ne_zero
    have hord :=
      (MvPolynomial.mem_symbolicPow_homogEvalIdeal_iff_orderAt hf_hom (v k) k hvk_ne m).mp (hsym k)
    have ha0 : (fun j : Fin 2 ↦ v k (k.succAbove j) / v k k) = 0 := by
      ext j
      fin_cases k <;> fin_cases j <;> norm_num [v, Fin.succAbove]
    rw [ha0, MvPolynomial.le_orderAt_iff] at hord
    let t : Fin 2 →₀ ℕ := Finsupp.equivFunOnFinite.symm (s ∘ k.succAbove)
    have hcoeff : (TauCeti.dehomogenize k f).coeff t ≠ 0 := by
      rw [TauCeti.coeff_dehomogenize_of_isHomogeneous hf_hom k hs_deg]
      exact MvPolynomial.mem_support_iff.mp hs
    have hle : (m : ℕ∞) ≤ t.degree := by
      by_contra! hlt
      exact hcoeff (by simpa [MvPolynomial.taylor_zero] using hord t hlt)
    have ht_deg : t.degree = s (k.succAbove 0) + s (k.succAbove 1) := by
      rw [Finsupp.degree_eq_sum, Fin.sum_univ_two]
      simp [t]
    exact ht_deg ▸ (Nat.cast_le.mp hle)
  have h0 := hchart 0
  have h1 := hchart 1
  have h2 := hchart 2
  have hs_sum : s 0 + s 1 + s 2 = d := by
    rw [← hs_deg, Finsupp.degree_eq_sum, Fin.sum_univ_three]
  have h01 : (1 : Fin 3).succAbove 0 = 0 := rfl
  have h11 : (1 : Fin 3).succAbove 1 = 2 := rfl
  have h20 : (2 : Fin 3).succAbove 0 = 0 := rfl
  have h21 : (2 : Fin 3).succAbove 1 = 1 := rfl
  simp only [Fin.succAbove_zero, Fin.succ_zero_eq_one, Fin.succ_one_eq_two,
    h01, h11, h20, h21] at h0 h1 h2
  omega

/-- Over `ℚ`, the homogeneous ideal `I` of the three coordinate points
`[1:0:0], [0:1:0], [0:0:1]` in `ℙ²_ℚ` has initial degree `2`, second symbolic initial degree `3`,
and Waldschmidt constant `3 / 2` (strictly smaller than its initial degree `2`). -/
theorem Ideal.initialDegree_and_waldschmidtConstant_threePoints_rat :
    let 𝒜 := MvPolynomial.homogeneousSubmodule (Fin 3) ℚ
    let v : Fin 3 → (Fin 3 → ℚ) := ![![1, 0, 0], ![0, 1, 0], ![0, 0, 1]]
    let I := ⨅ i : Fin 3, (MvPolynomial.homogEvalIdeal (v i)).toIdeal
    I.initialDegree 𝒜 = 2 ∧
      (I.minimalSymbolicPow 2).initialDegree 𝒜 = 3 ∧
      I.waldschmidtConstant 𝒜 = 3 / 2 := by
  intro 𝒜 v I
  have hvalid := threePoints_projPlane_rat_valid
  have hmem_I : MvPolynomial.X 0 * MvPolynomial.X 1 ∈ I := by
    simp only [I, Ideal.mem_iInf, HomogeneousIdeal.mem_iff]
    intro i
    rw [MvPolynomial.mem_homogEvalIdeal_iff_of_isHomogeneous _
      ((MvPolynomial.isHomogeneous_X ℚ 0).mul (MvPolynomial.isHomogeneous_X ℚ 1))]
    fin_cases i <;> simp [v]
  have hI_deg2 : I.initialDegree 𝒜 = 2 := by
    refine le_antisymm ?_ ?_
    · refine Ideal.initialDegree_le_of_mem hmem_I ?_
        (mul_ne_zero (MvPolynomial.X_ne_zero 0) (MvPolynomial.X_ne_zero 1))
      exact (MvPolynomial.mem_homogeneousSubmodule 2 _).mpr
        ((MvPolynomial.isHomogeneous_X ℚ 0).mul (MvPolynomial.isHomogeneous_X ℚ 1))
    · rw [Ideal.le_initialDegree_iff]
      intro d hd f hfI hf𝒜
      by_contra hf0
      have hf_sym : f ∈ I.minimalSymbolicPow 1 := by
        rw [Ideal.minimalSymbolicPow_one_eq_radical]
        exact Ideal.le_radical hfI
      have hbd := threePoints_deg_bound ((MvPolynomial.mem_homogeneousSubmodule d f).mp hf𝒜)
        hf0 hf_sym
      have hd2 : d < 2 := by exact_mod_cast hd
      omega
  have hmem_sym2 : MvPolynomial.X 0 * MvPolynomial.X 1 * MvPolynomial.X 2 ∈
      I.minimalSymbolicPow 2 := by
    rw [MvPolynomial.mem_minimalSymbolicPow_iInf_homogEvalIdeal_iff hvalid.1 hvalid.2 2]
    have hX_mem {i j : Fin 3} (hij : i ≠ j) :
        (MvPolynomial.X j : MvPolynomial (Fin 3) ℚ) ∈
          (MvPolynomial.homogEvalIdeal (v i)).toIdeal := by
      rw [HomogeneousIdeal.mem_iff, MvPolynomial.mem_homogEvalIdeal_iff_of_isHomogeneous _
        (MvPolynomial.isHomogeneous_X ℚ j)]
      fin_cases i <;> fin_cases j <;> simp_all [v]
    have hX_not {i : Fin 3} :
        (MvPolynomial.X i : MvPolynomial (Fin 3) ℚ) ∉
          (MvPolynomial.homogEvalIdeal (v i)).toIdeal := by
      intro hmem
      have hev := (MvPolynomial.mem_homogEvalIdeal_iff_of_isHomogeneous _
        (MvPolynomial.isHomogeneous_X ℚ i)).mp hmem
      fin_cases i <;> simp [v] at hev
    intro i
    refine Ideal.mem_symbolicPow_iff.mpr ⟨MvPolynomial.X i, hX_not, ?_⟩
    have hi_cases : i = 0 ∨ i = 1 ∨ i = 2 := by fin_cases i <;> simp
    rcases hi_cases with rfl | rfl | rfl
    · have hprod : MvPolynomial.X (0 : Fin 3) *
          (MvPolynomial.X 0 * MvPolynomial.X 1 * MvPolynomial.X 2) =
          (MvPolynomial.X 0 : MvPolynomial (Fin 3) ℚ) ^ 2 *
            (MvPolynomial.X 1 * MvPolynomial.X 2) := by
        ring
      rw [hprod, pow_two]
      exact Ideal.mul_mem_left _ _
        (Ideal.mul_mem_mul (hX_mem (by decide : (0 : Fin 3) ≠ 1))
          (hX_mem (by decide : (0 : Fin 3) ≠ 2)))
    · have hprod : MvPolynomial.X (1 : Fin 3) *
          (MvPolynomial.X 0 * MvPolynomial.X 1 * MvPolynomial.X 2) =
          (MvPolynomial.X 1 : MvPolynomial (Fin 3) ℚ) ^ 2 *
            (MvPolynomial.X 0 * MvPolynomial.X 2) := by
        ring
      rw [hprod, pow_two]
      exact Ideal.mul_mem_left _ _
        (Ideal.mul_mem_mul (hX_mem (by decide : (1 : Fin 3) ≠ 0))
          (hX_mem (by decide : (1 : Fin 3) ≠ 2)))
    · have hprod : MvPolynomial.X (2 : Fin 3) *
          (MvPolynomial.X 0 * MvPolynomial.X 1 * MvPolynomial.X 2) =
          (MvPolynomial.X 2 : MvPolynomial (Fin 3) ℚ) ^ 2 *
            (MvPolynomial.X 0 * MvPolynomial.X 1) := by
        ring
      rw [hprod, pow_two]
      exact Ideal.mul_mem_left _ _
        (Ideal.mul_mem_mul (hX_mem (by decide : (2 : Fin 3) ≠ 0))
          (hX_mem (by decide : (2 : Fin 3) ≠ 1)))
  have hI_sym2 : (I.minimalSymbolicPow 2).initialDegree 𝒜 = 3 := by
    refine le_antisymm ?_ ?_
    · refine Ideal.initialDegree_le_of_mem hmem_sym2 ?_
        (mul_ne_zero (mul_ne_zero (MvPolynomial.X_ne_zero 0) (MvPolynomial.X_ne_zero 1))
          (MvPolynomial.X_ne_zero 2))
      exact (MvPolynomial.mem_homogeneousSubmodule 3 _).mpr
        (((MvPolynomial.isHomogeneous_X ℚ 0).mul (MvPolynomial.isHomogeneous_X ℚ 1)).mul
          (MvPolynomial.isHomogeneous_X ℚ 2))
    · rw [Ideal.le_initialDegree_iff]
      intro d hd f hf_sym hf𝒜
      by_contra hf0
      have hbd := threePoints_deg_bound ((MvPolynomial.mem_homogeneousSubmodule d f).mp hf𝒜)
        hf0 hf_sym
      have hd3 : d < 3 := by exact_mod_cast hd
      omega
  refine ⟨hI_deg2, hI_sym2, le_antisymm ?_ ?_⟩
  · have h := Ideal.waldschmidtConstant_le_div 𝒜 I (by decide : (2 : ℕ) ≠ 0)
    rw [hI_sym2] at h
    simpa using h
  · rw [Ideal.le_waldschmidtConstant_iff]
    intro m hm
    have hI_hom : I.IsHomogeneous 𝒜 :=
      Ideal.IsHomogeneous.iInf fun i ↦ (MvPolynomial.homogEvalIdeal (v i)).isHomogeneous
    have hI_sym_ne_top : (I.minimalSymbolicPow m).initialDegree 𝒜 ≠ ⊤ := by
      refine (Ideal.initialDegree_ne_top_iff_of_isHomogeneous (hI_hom.minimalSymbolicPow m)).mpr ?_
      intro heq
      have hmem : (MvPolynomial.X 0 * MvPolynomial.X 1) ^ m ∈ I.minimalSymbolicPow m :=
        Ideal.pow_le_minimalSymbolicPow I m (Ideal.pow_mem_pow hmem_I m)
      rw [heq, Ideal.mem_bot] at hmem
      exact pow_ne_zero m (mul_ne_zero (MvPolynomial.X_ne_zero 0) (MvPolynomial.X_ne_zero 1)) hmem
    obtain ⟨d, hd⟩ := ENat.ne_top_iff_exists.mp hI_sym_ne_top
    obtain ⟨f, hf_sym, hf𝒜, hf0⟩ := Ideal.exists_mem_graded_ne_zero_of_initialDegree_eq hd.symm
    have hbd := threePoints_deg_bound ((MvPolynomial.mem_homogeneousSubmodule d f).mp hf𝒜)
      hf0 hf_sym
    rw [← hd, ENat.toNat_natCast]
    have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hm)
    rw [le_div_iff₀ hm_pos]
    have hbdR : (3 : ℝ) * m ≤ 2 * d := by exact_mod_cast hbd
    linarith

/-- Concrete projective Bézout line-divisibility witness over `ℚ`: on `L = X 2` in `ℚ[X₀, X₁, X₂]`,
the degree-3 form `F = X 2 * X 1 * (X 0 - X 1)` belongs to the second symbolic power at
`[1:0:0]` and `[1:1:0]`, and `linearForm_dvd_of_mem_symbolicPow` yields `X 2 ∣ F`. -/
theorem MvPolynomial.linearForm_dvd_witness_rat :
    let L : MvPolynomial (Fin 3) ℚ := MvPolynomial.X 2
    let F : MvPolynomial (Fin 3) ℚ := MvPolynomial.X 2 * MvPolynomial.X 1 *
      (MvPolynomial.X 0 - MvPolynomial.X 1)
    let v : Fin 2 → (Fin 3 → ℚ) := ![![1, 0, 0], ![1, 1, 0]]
    let m : Fin 2 → ℕ := ![2, 2]
    F ≠ 0 ∧ F.IsHomogeneous 3 ∧
      (∀ i, F ∈ (MvPolynomial.homogEvalIdeal (v i)).toIdeal.symbolicPow (m i)) ∧
      L ∣ F := by
  intro L F v m
  have hF_hom : F.IsHomogeneous 3 :=
    ((isHomogeneous_X ℚ 2).mul (isHomogeneous_X ℚ 1)).mul
      ((isHomogeneous_X ℚ 0).sub (isHomogeneous_X ℚ 1))
  have hF_ne : F ≠ 0 := by
    intro h0
    have hev := congrArg (eval ![2, 1, 1]) h0
    simp [F] at hev
    norm_num at hev
  have hv : ∀ i, v i ≠ 0 := fun i h0 ↦ by
    fin_cases i
    · exact one_ne_zero (congr_fun h0 0)
    · exact one_ne_zero (congr_fun h0 0)
  have hsep : ∀ i j, i ≠ j → ¬ ∃ c : ℚ, v i = c • v j := by
    rintro i j hij ⟨c, hc⟩
    fin_cases i <;> fin_cases j
    · exact hij rfl
    · have h0 := congr_fun hc 0; have h1 := congr_fun hc 1; simp [v] at h0 h1; linarith
    · have h0 := congr_fun hc 0; have h1 := congr_fun hc 1; simp [v] at h0 h1
    · exact hij rfl
  have hF_mem : ∀ i, F ∈ (homogEvalIdeal (v i)).toIdeal.symbolicPow (m i) := by
    intro i
    fin_cases i
    · refine Ideal.pow_le_symbolicPow _ 2 ?_
      have hF_eq : F = (X 2 * X 1) * (X 0 - X 1) := rfl
      rw [hF_eq, pow_two]
      refine Ideal.mul_mem_right _ _ (Ideal.mul_mem_mul ?_ ?_)
      · rw [HomogeneousIdeal.mem_iff,
          mem_homogEvalIdeal_iff_of_isHomogeneous _ (isHomogeneous_X ℚ 2)]
        simp [v]
      · rw [HomogeneousIdeal.mem_iff,
          mem_homogEvalIdeal_iff_of_isHomogeneous _ (isHomogeneous_X ℚ 1)]
        simp [v]
    · refine Ideal.pow_le_symbolicPow _ 2 ?_
      have hF_eq : F = (X 2 * (X 0 - X 1)) * X 1 := by simp [F]; ring
      rw [hF_eq, pow_two]
      refine Ideal.mul_mem_right _ _ (Ideal.mul_mem_mul ?_ ?_)
      · rw [HomogeneousIdeal.mem_iff,
          mem_homogEvalIdeal_iff_of_isHomogeneous _ (isHomogeneous_X ℚ 2)]
        simp [v]
      · rw [HomogeneousIdeal.mem_iff, mem_homogEvalIdeal_iff_of_isHomogeneous _
          ((isHomogeneous_X ℚ 0).sub (isHomogeneous_X ℚ 1))]
        simp [v]
  refine ⟨hF_ne, hF_hom, hF_mem, ?_⟩
  exact linearForm_dvd_of_mem_symbolicPow (isHomogeneous_X ℚ 2) (X_ne_zero 2) hF_hom
    (S := Finset.univ) (m := m) (fun i _ ↦ hv i) (fun i _ j _ hij ↦ hsep i j hij)
    (fun i _ ↦ by fin_cases i <;> simp [L, v]) (fun i _ ↦ hF_mem i) (by decide)

/-- Sharpness counterexample for `MvPolynomial.linearForm_dvd_of_mem_symbolicPow` at
`d = ∑ p ∈ S, m p = 4`: in `ℚ[X₀, X₁, X₂]`, `F = X 0 ^ 2 * X 1 ^ 2` is homogeneous of degree `4`,
lies in the second symbolic power at `[1:0:0]` and `[0:1:0]` on `L = X 2`, yet `¬ (X 2 ∣ F)`. -/
theorem MvPolynomial.linearForm_dvd_sharpness_rat :
    let L : MvPolynomial (Fin 3) ℚ := MvPolynomial.X 2
    let F : MvPolynomial (Fin 3) ℚ := MvPolynomial.X 0 ^ 2 * MvPolynomial.X 1 ^ 2
    let v : Fin 2 → (Fin 3 → ℚ) := ![![1, 0, 0], ![0, 1, 0]]
    let m : Fin 2 → ℕ := ![2, 2]
    F.IsHomogeneous 4 ∧ 4 = ∑ i : Fin 2, m i ∧
      (∀ i, v i ≠ 0) ∧
      (∀ i j, i ≠ j → ¬ ∃ c : ℚ, v i = c • v j) ∧
      (∀ i, eval (v i) L = 0) ∧
      (∀ i, F ∈ (homogEvalIdeal (v i)).toIdeal.symbolicPow (m i)) ∧
      ¬ L ∣ F := by
  intro L F v m
  have hF_hom : F.IsHomogeneous 4 :=
    ((isHomogeneous_X_pow 0 2).mul (isHomogeneous_X_pow 1 2))
  have hv : ∀ i, v i ≠ 0 := fun i h0 ↦ by
    fin_cases i
    · exact one_ne_zero (congr_fun h0 0)
    · exact one_ne_zero (congr_fun h0 1)
  have hsep : ∀ i j, i ≠ j → ¬ ∃ c : ℚ, v i = c • v j := by
    rintro i j hij ⟨c, hc⟩
    fin_cases i <;> fin_cases j
    · exact hij rfl
    · have h0 := congr_fun hc 0; simp [v] at h0
    · have h1 := congr_fun hc 1; simp [v] at h1
    · exact hij rfl
  have hF_mem : ∀ i, F ∈ (homogEvalIdeal (v i)).toIdeal.symbolicPow (m i) := by
    intro i
    fin_cases i
    · refine Ideal.pow_le_symbolicPow _ 2 ?_
      have hmem : (X 1 : MvPolynomial (Fin 3) ℚ) ∈ (homogEvalIdeal (v 0)).toIdeal := by
        rw [HomogeneousIdeal.mem_iff,
          mem_homogEvalIdeal_iff_of_isHomogeneous _ (isHomogeneous_X ℚ 1)]
        simp [v]
      exact Ideal.mul_mem_left _ _ (Ideal.pow_mem_pow hmem 2)
    · refine Ideal.pow_le_symbolicPow _ 2 ?_
      have hmem : (X 0 : MvPolynomial (Fin 3) ℚ) ∈ (homogEvalIdeal (v 1)).toIdeal := by
        rw [HomogeneousIdeal.mem_iff,
          mem_homogEvalIdeal_iff_of_isHomogeneous _ (isHomogeneous_X ℚ 0)]
        simp [v]
      exact Ideal.mul_mem_right _ _ (Ideal.pow_mem_pow hmem 2)
  refine ⟨hF_hom, by decide, hv, hsep, fun i ↦ by fin_cases i <;> simp [L, v], hF_mem, ?_⟩
  rintro ⟨Q, hQ⟩
  have hev := congrArg (eval ![1, 1, 0]) hQ
  simp [L, F] at hev

end Witnesses

