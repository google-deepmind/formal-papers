module

public import PaperLib.InformationTheory.Coding.ReedSolomon
public import Mathlib.Algebra.Polynomial.Div
public import Mathlib.Algebra.Polynomial.HasseDeriv
public import Mathlib.Data.Fintype.Card
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.RingTheory.Polynomial.Basic

import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.RingTheory.Coprime.Lemmas

/-!
# Univariate Multiplicity Codes

This module formalizes order-$s$ univariate multiplicity codes (`multiplicityCode`) over arbitrary
commutative semirings/fields and finite coordinate sets. Rather than evaluating a polynomial on
shifted orbits as in folded Reed–Solomon codes, the multiplicity encoder evaluates a polynomial
together with its first $s - 1$ Hasse derivatives at each point $\alpha_i$, producing
vector-valued symbols in `Fin s → F`. Consequently, injectivity and optimal parameters require
only that the evaluation points $\alpha : \iota \to F$ be pairwise distinct
(`Function.Injective α`), without requiring $|F| \ge s |\iota|$ or avoiding $0$.

## Main declarations

* `InformationTheory.eval_hasseDeriv_eq_zero_of_pow_dvd`,
  `InformationTheory.pow_X_sub_C_dvd_of_eval_hasseDeriv_eq_zero`,
  `InformationTheory.pow_X_sub_C_dvd_iff_eval_hasseDeriv_eq_zero`,
  `InformationTheory.pow_X_sub_C_dvd_hasseDeriv`,
  `InformationTheory.le_rootMultiplicity_of_eval_hasseDeriv_eq_zero`,
  `InformationTheory.le_rootMultiplicity_hasseDeriv`,
  `InformationTheory.prod_pow_X_sub_C_dvd_of_eval_hasseDeriv_eq_zero`: characteristic-free
  characterization of root multiplicity and $(X - C a)^s$-divisibility via vanishing Hasse
  derivatives, together with divisibility of higher Hasse derivatives and coprime product
  divisibility across distinct evaluation points.
* `InformationTheory.multEvalLinearMap`: the `F`-linear multiplicity evaluation encoder
  `Polynomial.degreeLT F k →ₗ[F] (ι → Fin s → F)` sending `f` to
  `fun i j ↦ (Polynomial.hasseDeriv (j : ℕ) f.1).eval (α i)`, with `multEvalLinearMap_def` and
  `multEvalLinearMap_apply`.
* `InformationTheory.multiplicityCode`: the order-`s` univariate multiplicity code
  `LinearMap.range (multEvalLinearMap s α k) : Submodule F (ι → Fin s → F)`, with
  `multiplicityCode_def`, `mem_multiplicityCode`, `multiplicityCode_mono`, and
  `multiplicityCode_zero`.
* `InformationTheory.multiplicityCode_one_iff_reedSolomonCode`: canonical `s = 1` bridge to
  `TauCeti.reedSolomonCode`.
* `InformationTheory.injective_multEvalLinearMap`, `InformationTheory.multEncodingEquiv`,
  `InformationTheory.coe_multEncodingEquiv_apply`,
  `InformationTheory.multEvalLinearMap_multEncodingEquiv_symm`,
  `InformationTheory.finrank_multiplicityCode`,
  `InformationTheory.multiplicityCode_eq_top_of_mul_card_le`,
  `InformationTheory.multiplicityCode_ne_bot`: injectivity of encoding, bundled linear encoding
  equivalence `Polynomial.degreeLT F k ≃ₗ[F] multiplicityCode s α k`, exact `F`-dimension `k` for
  `k ≤ s * Fintype.card ι`, and surjectivity for `s * Fintype.card ι ≤ k`.
* `InformationTheory.card_zero_filter_multEvalLinearMap_mul_lt`,
  `InformationTheory.card_zero_filter_multEvalLinearMap_le`,
  `InformationTheory.card_sub_div_le_hammingNorm_multEvalLinearMap`,
  `InformationTheory.hammingMinDist_multiplicityCode`: multiplicity Hamming weight bound and exact
  minimum distance `Fintype.card ι - (k - 1) / s` for `1 ≤ s`, `1 ≤ k ≤ s * Fintype.card ι`.
* `InformationTheory.finrank_multiplicityCode_zmod_five`,
  `InformationTheory.hammingMinDist_multiplicityCode_zmod_five`: concrete non-vacuity witness with
  `s = 2`, `n = 3`, `k = 3`, and `α = ![0, 1, 2]` over `ZMod 5`.

## References

* S. Kopparty, S. Saraf, and S. Yekhanin, *High-rate codes with sublinear-time decoding*,
  J. ACM 61 (2014), no. 5, Art. 28.
* S. Kopparty, *List-decoding multiplicity codes*, Theory Comput. 11 (2015), 149–182.
* Yeyuan Chen, Zihan Zhang, *Explicit Folded Reed-Solomon and Multiplicity Codes Achieve Relaxed
  Generalized Singleton Bounds*, arXiv:2408.15925 (2025) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Polynomial

namespace InformationTheory

/-! ### Hasse-derivative divisibility and root multiplicity -/

section HasseDivisibility

/-- If `(X - C a) ^ s ∣ f` over a commutative ring `F`, then every Hasse derivative of `f` of
order `j < s` vanishes at `a`. -/
theorem eval_hasseDeriv_eq_zero_of_pow_dvd {F : Type*} [CommRing F]
    {f : F[X]} {a : F} {s j : ℕ}
    (hdvd : (X - C a) ^ s ∣ f) (hj : j < s) :
    (hasseDeriv j f).eval a = 0 := by
  rcases hdvd with ⟨g, rfl⟩
  have hX : Polynomial.taylor a (X - C a) = X := by
    simp [map_sub]
  rw [← Polynomial.taylor_coeff, Polynomial.taylor_mul, Polynomial.taylor_pow, hX,
    Polynomial.coeff_X_pow_mul']
  exact ite_eq_right (not_le_of_gt hj)

/-- Over any commutative ring `F`, if the first `s` Hasse derivatives of `f` vanish at `a`, then
`(X - C a) ^ s` divides `f`. -/
theorem pow_X_sub_C_dvd_of_eval_hasseDeriv_eq_zero {F : Type*} [CommRing F]
    {f : F[X]} {a : F} {s : ℕ}
    (hf : ∀ i < s, (hasseDeriv i f).eval a = 0) :
    (X - C a) ^ s ∣ f := by
  rw [← Polynomial.sum_taylor_eq f a, Polynomial.sum_def]
  refine Finset.dvd_sum fun i hi ↦ ?_
  have hne : (Polynomial.taylor a f).coeff i ≠ 0 := Polynomial.mem_support_iff.mp hi
  have hle : s ≤ i := by
    by_contra hlt
    exact hne (by rw [Polynomial.taylor_coeff]; exact hf i (Nat.lt_of_not_ge hlt))
  exact dvd_mul_of_dvd_right (pow_dvd_pow (X - C a) hle) _

/-- Characterization of `(X - C a) ^ s ∣ f` over any commutative ring `F` in terms of the
vanishing of the first `s` Hasse derivatives of `f` at `a`. -/
theorem pow_X_sub_C_dvd_iff_eval_hasseDeriv_eq_zero {F : Type*} [CommRing F]
    {f : F[X]} {a : F} {s : ℕ} :
    (X - C a) ^ s ∣ f ↔ ∀ i < s, (hasseDeriv i f).eval a = 0 :=
  ⟨fun h _ hi ↦ eval_hasseDeriv_eq_zero_of_pow_dvd h hi,
    pow_X_sub_C_dvd_of_eval_hasseDeriv_eq_zero⟩

/-- If the first `s` Hasse derivatives of `f` vanish at `a`, then for every `j : ℕ`,
`(X - C a) ^ (s - j)` divides `hasseDeriv j f`. -/
theorem pow_X_sub_C_dvd_hasseDeriv {F : Type*} [CommRing F]
    {f : F[X]} {a : F} {s : ℕ}
    (hf : ∀ i < s, (hasseDeriv i f).eval a = 0) (j : ℕ) :
    (X - C a) ^ (s - j) ∣ hasseDeriv j f := by
  refine pow_X_sub_C_dvd_of_eval_hasseDeriv_eq_zero fun k hk ↦ ?_
  have hcomp :=
    DFunLike.congr_fun (Polynomial.hasseDeriv_comp (R := F) k j) f
  simp only [LinearMap.comp_apply, LinearMap.smul_apply] at hcomp
  rw [hcomp, ← Polynomial.coe_evalRingHom, map_nsmul, Polynomial.coe_evalRingHom,
    hf (k + j) (by omega), smul_zero]

/-- If `f ≠ 0` and the first `s` Hasse derivatives of `f` vanish at `a`, then `a` is a root of `f`
of multiplicity at least `s`. -/
theorem le_rootMultiplicity_of_eval_hasseDeriv_eq_zero {F : Type*} [CommRing F]
    {f : F[X]} {a : F} {s : ℕ}
    (hf0 : f ≠ 0) (hf : ∀ i < s, (hasseDeriv i f).eval a = 0) :
    s ≤ f.rootMultiplicity a :=
  (Polynomial.le_rootMultiplicity_iff hf0).mpr (pow_X_sub_C_dvd_of_eval_hasseDeriv_eq_zero hf)

/-- If `hasseDeriv j f ≠ 0` and the first `s` Hasse derivatives of `f` vanish at `a`, then `a` is
a root of `hasseDeriv j f` of multiplicity at least `s - j`. -/
theorem le_rootMultiplicity_hasseDeriv {F : Type*} [CommRing F]
    {f : F[X]} {a : F} {s j : ℕ}
    (hjf : hasseDeriv j f ≠ 0) (hf : ∀ i < s, (hasseDeriv i f).eval a = 0) :
    s - j ≤ (hasseDeriv j f).rootMultiplicity a :=
  (Polynomial.le_rootMultiplicity_iff hjf).mpr (pow_X_sub_C_dvd_hasseDeriv hf j)

/-- Over a field `F`, if `α : ι → F` is injective and the first `s` Hasse derivatives of `f`
vanish at `α i` for every `i ∈ Z`, then `∏ i ∈ Z, (X - C (α i)) ^ s` divides `f`. -/
theorem prod_pow_X_sub_C_dvd_of_eval_hasseDeriv_eq_zero {ι F : Type*} [Field F]
    {α : ι → F} (hα : Function.Injective α) {Z : Finset ι} {f : F[X]} {s : ℕ}
    (hf : ∀ i ∈ Z, ∀ j < s, (hasseDeriv j f).eval (α i) = 0) :
    (∏ i ∈ Z, (X - C (α i)) ^ s) ∣ f := by
  refine Finset.prod_dvd_of_coprime ?_ fun i hi ↦
    pow_X_sub_C_dvd_of_eval_hasseDeriv_eq_zero (hf i hi)
  intro i₁ _ i₂ _ hne
  exact (Polynomial.pairwise_coprime_X_sub_C hα hne).pow

end HasseDivisibility

/-! ### Univariate multiplicity encoder and code -/

section Definitions

variable {ι F : Type*} [CommSemiring F]

/-- The **univariate multiplicity evaluation map** `F[X]_{< k} →ₗ[F] (ι → Fin s → F)` sending a
degree-bounded polynomial `f ∈ Polynomial.degreeLT F k` to the tuple of evaluated Hasse
derivatives `fun i j ↦ (Polynomial.hasseDeriv (j : ℕ) f.1).eval (α i)`. -/
def multEvalLinearMap (s : ℕ) (α : ι → F) (k : ℕ) :
    Polynomial.degreeLT F k →ₗ[F] (ι → Fin s → F) where
  toFun f i j := (Polynomial.hasseDeriv (j : ℕ) f.val).eval (α i)
  map_add' f g := by ext i j; simp
  map_smul' c f := by ext i j; simp [Polynomial.eval_smul]

/-- Explicit linear-map constructor equation for `multEvalLinearMap`. -/
theorem multEvalLinearMap_def (s : ℕ) (α : ι → F) (k : ℕ) :
    multEvalLinearMap s α k =
      { toFun := fun f i j ↦ (Polynomial.hasseDeriv (j : ℕ) f.val).eval (α i)
        map_add' := fun f g ↦ by ext i j; simp
        map_smul' := fun c f ↦ by ext i j; simp [Polynomial.eval_smul] } := (rfl)

/-- Pointwise evaluation of `multEvalLinearMap s α k` on a degree-bounded polynomial `f` at
evaluation coordinate `i` and Hasse-derivative order `j`. -/
@[simp, grind =]
theorem multEvalLinearMap_apply (s : ℕ) (α : ι → F) (k : ℕ)
    (f : Polynomial.degreeLT F k) (i : ι) (j : Fin s) :
    multEvalLinearMap s α k f i j = (Polynomial.hasseDeriv (j : ℕ) f.val).eval (α i) := (rfl)

/-- The **order-$s$ univariate multiplicity code** `multiplicityCode s α k ≤ (ι → Fin s → F)` of
degree bound `k` associated to multiplicity order `s` and evaluation locus `α : ι → F`. -/
def multiplicityCode (s : ℕ) (α : ι → F) (k : ℕ) :
    Submodule F (ι → Fin s → F) :=
  LinearMap.range (multEvalLinearMap s α k)

/-- `multiplicityCode s α k` is the range of `multEvalLinearMap s α k`. -/
theorem multiplicityCode_def (s : ℕ) (α : ι → F) (k : ℕ) :
    multiplicityCode s α k = LinearMap.range (multEvalLinearMap s α k) := (rfl)

/-- A word `x : ι → Fin s → F` belongs to `multiplicityCode s α k` if and only if it arises from
evaluating the first `s` Hasse derivatives of some polynomial `f ∈ Polynomial.degreeLT F k` at all
points `α i`. -/
@[simp, grind =]
theorem mem_multiplicityCode {s : ℕ} {α : ι → F} {k : ℕ}
    {x : ι → Fin s → F} :
    x ∈ multiplicityCode s α k ↔
      ∃ f : F[X], f ∈ Polynomial.degreeLT F k ∧
        ∀ i (j : Fin s), (Polynomial.hasseDeriv (j : ℕ) f).eval (α i) = x i j := by
  rw [multiplicityCode_def, LinearMap.mem_range]
  constructor
  · rintro ⟨⟨f, hf⟩, rfl⟩
    exact ⟨f, hf, fun _ _ ↦ rfl⟩
  · rintro ⟨f, hf, hfx⟩
    exact ⟨⟨f, hf⟩, funext₂ hfx⟩

/-- Multiplicity codes are monotone in the degree bound `k`. -/
@[gcongr]
theorem multiplicityCode_mono (s : ℕ) (α : ι → F) {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) :
    multiplicityCode s α k₁ ≤ multiplicityCode s α k₂ := by
  intro x hx
  obtain ⟨f, hf, hfx⟩ := mem_multiplicityCode.mp hx
  exact mem_multiplicityCode.mpr ⟨f, Polynomial.degreeLT_mono hk hf, hfx⟩

/-- At degree bound `k = 0`, `multiplicityCode s α 0` is the zero submodule `⊥`. -/
@[simp]
theorem multiplicityCode_zero (s : ℕ) (α : ι → F) :
    multiplicityCode s α 0 = ⊥ := by
  refine (Submodule.eq_bot_iff _).mpr fun x hx ↦ ?_
  obtain ⟨f, hf, hfx⟩ := mem_multiplicityCode.mp hx
  rw [Polynomial.mem_degreeLT, Nat.cast_zero] at hf
  have hf0 : f = 0 := Polynomial.degree_eq_bot.mp (by
    cases hdeg : f.degree with
    | bot => rfl
    | coe d =>
      rw [hdeg] at hf
      exact absurd hf (not_lt.mpr (WithBot.coe_le_coe.mpr (Nat.zero_le d))))
  ext i j
  simpa [hf0] using (hfx i j).symm

end Definitions

/-! ### Comparison with standard Reed–Solomon codes (`s = 1`) -/

section OrderOne

/-- For multiplicity order `s = 1`, membership in `multiplicityCode 1 α k` coincides with
membership of the flattened word `fun i ↦ x i 0` in `TauCeti.reedSolomonCode α k`. -/
theorem multiplicityCode_one_iff_reedSolomonCode {ι F : Type*} [Field F]
    {α : ι → F} {k : ℕ} {x : ι → Fin 1 → F} :
    x ∈ multiplicityCode 1 α k ↔ (fun i ↦ x i 0) ∈ TauCeti.reedSolomonCode α k := by
  rw [mem_multiplicityCode, TauCeti.mem_reedSolomonCode]
  refine exists_congr fun f ↦ and_congr_right fun _ ↦ ?_
  constructor
  · intro h i
    simpa using h i 0
  · intro h i j
    fin_cases j
    simpa using h i

end OrderOne

/-! ### Injectivity, dimension, surjectivity, and minimum Hamming distance -/

section Parameters

variable {ι F : Type*} [Field F]

private theorem monic_prod_pow_X_sub_C (α : ι → F) (S : Finset ι) (s : ℕ) :
    (∏ i ∈ S, (X - C (α i)) ^ s).Monic :=
  monic_prod_of_monic _ _ fun _ _ ↦ (monic_X_sub_C _).pow s

private theorem natDegree_prod_pow_X_sub_C (α : ι → F) (S : Finset ι) (s : ℕ) :
    (∏ i ∈ S, (X - C (α i)) ^ s).natDegree = S.card * s := by
  rw [natDegree_prod_of_monic _ _ fun _ _ ↦ (monic_X_sub_C _).pow s]
  have hterm : ∀ i ∈ S, ((X - C (α i)) ^ s).natDegree = s := fun i _ ↦ by
    rw [(monic_X_sub_C (α i)).natDegree_pow, natDegree_X_sub_C, mul_one]
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul]

variable [Fintype ι]

/-- When `α : ι → F` is injective and `k ≤ s * Fintype.card ι`, the multiplicity evaluation map
`multEvalLinearMap s α k` is injective because any polynomial in its kernel is divisible by
`∏ i : ι, (X - C (α i)) ^ s`, which has degree `s * Fintype.card ι ≥ k`. -/
theorem injective_multEvalLinearMap {s : ℕ} {α : ι → F}
    (hα : Function.Injective α) {k : ℕ} (hk : k ≤ s * Fintype.card ι) :
    Function.Injective (multEvalLinearMap s α k) := by
  rw [injective_iff_map_eq_zero]
  rintro ⟨f, hf⟩ h0
  ext1
  by_contra hf0
  have hdvd : (∏ i ∈ (Finset.univ : Finset ι), (X - C (α i)) ^ s) ∣ f := by
    refine prod_pow_X_sub_C_dvd_of_eval_hasseDeriv_eq_zero hα fun i _ j hj ↦ ?_
    exact congrFun (congrFun h0 i) ⟨j, hj⟩
  have hle := Polynomial.natDegree_le_of_dvd hdvd hf0
  rw [natDegree_prod_pow_X_sub_C, Finset.card_univ, mul_comm] at hle
  have hlt : f.natDegree < k :=
    (Polynomial.natDegree_lt_iff_degree_lt hf0).mpr (Polynomial.mem_degreeLT.mp hf)
  omega

/-- Bundled `F`-linear encoding isomorphism
`Polynomial.degreeLT F k ≃ₗ[F] multiplicityCode s α k` when `α : ι → F` is injective and
`k ≤ s * Fintype.card ι`. -/
def multEncodingEquiv {s : ℕ} {α : ι → F}
    (hα : Function.Injective α) {k : ℕ} (hk : k ≤ s * Fintype.card ι) :
    Polynomial.degreeLT F k ≃ₗ[F] multiplicityCode s α k :=
  LinearEquiv.ofInjective (multEvalLinearMap s α k) (injective_multEvalLinearMap hα hk)

/-- Coercing `multEncodingEquiv hα hk f` to a word yields `multEvalLinearMap s α k f`. -/
@[simp]
theorem coe_multEncodingEquiv_apply {s : ℕ} {α : ι → F}
    (hα : Function.Injective α) {k : ℕ} (hk : k ≤ s * Fintype.card ι)
    (f : Polynomial.degreeLT F k) :
    (multEncodingEquiv hα hk f : ι → Fin s → F) = multEvalLinearMap s α k f := (rfl)

/-- Applying `multEvalLinearMap s α k` to the inverse encoding of a codeword
`x ∈ multiplicityCode s α k` recovers the underlying word `x.1`. -/
@[simp]
theorem multEvalLinearMap_multEncodingEquiv_symm {s : ℕ} {α : ι → F}
    (hα : Function.Injective α) {k : ℕ} (hk : k ≤ s * Fintype.card ι)
    (x : multiplicityCode s α k) :
    multEvalLinearMap s α k ((multEncodingEquiv hα hk).symm x) = x.val := by
  rw [← coe_multEncodingEquiv_apply hα hk, LinearEquiv.apply_symm_apply]

/-- When `α : ι → F` is injective and `k ≤ s * Fintype.card ι`, `multiplicityCode s α k` has
exact `F`-dimension `k`. -/
@[simp]
theorem finrank_multiplicityCode {s : ℕ} {α : ι → F}
    (hα : Function.Injective α) {k : ℕ} (hk : k ≤ s * Fintype.card ι) :
    Module.finrank F (multiplicityCode s α k) = k := by
  rw [← (multEncodingEquiv hα hk).finrank_eq, (Polynomial.degreeLTEquiv F k).finrank_eq,
    Module.finrank_fin_fun]

/-- When `s * Fintype.card ι ≤ k` and `α : ι → F` is injective, Hermite interpolation (via
dimension counting on `multiplicityCode s α (s * Fintype.card ι)`) shows that
`multiplicityCode s α k` fills the entire ambient space `⊤`. -/
theorem multiplicityCode_eq_top_of_mul_card_le {s : ℕ} {α : ι → F}
    (hα : Function.Injective α) {k : ℕ} (hk : s * Fintype.card ι ≤ k) :
    multiplicityCode s α k = ⊤ := by
  have htop : multiplicityCode s α (s * Fintype.card ι) = ⊤ := by
    refine Submodule.eq_top_of_finrank_eq ?_
    rw [finrank_multiplicityCode hα le_rfl, Module.finrank_pi_fintype]
    simp [mul_comm]
  exact top_unique (htop.symm.trans_le (multiplicityCode_mono s α hk))

/-- For `1 ≤ k ≤ s * Fintype.card ι` and `α : ι → F` injective, `multiplicityCode s α k` is
nonzero (`≠ ⊥`). -/
theorem multiplicityCode_ne_bot {s : ℕ} {α : ι → F}
    (hα : Function.Injective α) {k : ℕ} (hk1 : 1 ≤ k) (hk : k ≤ s * Fintype.card ι) :
    multiplicityCode s α k ≠ ⊥ := by
  intro h
  have hdim := finrank_multiplicityCode hα hk
  rw [h, finrank_bot] at hdim
  omega

/-- A nonzero polynomial `f ∈ Polynomial.degreeLT F k` evaluated under `multEvalLinearMap s α k`
vanishes on a set `Z` of coordinates satisfying `Z.card * s < k`. -/
theorem card_zero_filter_multEvalLinearMap_mul_lt [DecidableEq F]
    (s : ℕ) {α : ι → F} (hα : Function.Injective α) {k : ℕ}
    {f : Polynomial.degreeLT F k} (hf0 : f ≠ 0) :
    (Finset.univ.filter fun i ↦ multEvalLinearMap s α k f i = 0).card * s < k := by
  have hf_val : f.val ≠ 0 := Subtype.coe_injective.ne hf0
  have hdeg : f.val.natDegree < k :=
    (Polynomial.natDegree_lt_iff_degree_lt hf_val).mpr (Polynomial.mem_degreeLT.mp f.property)
  let Z : Finset ι := Finset.univ.filter fun i ↦ multEvalLinearMap s α k f i = 0
  have hdvd : (∏ i ∈ Z, (X - C (α i)) ^ s) ∣ f.val := by
    refine prod_pow_X_sub_C_dvd_of_eval_hasseDeriv_eq_zero hα fun i hi j hj ↦ ?_
    have hzero : multEvalLinearMap s α k f i = 0 := (Finset.mem_filter.mp hi).2
    exact congrFun hzero ⟨j, hj⟩
  have hle := Polynomial.natDegree_le_of_dvd hdvd hf_val
  rw [natDegree_prod_pow_X_sub_C] at hle
  exact hle.trans_lt hdeg

/-- When `1 ≤ s`, a nonzero polynomial `f ∈ Polynomial.degreeLT F k` evaluated under
`multEvalLinearMap s α k` vanishes on at most `(k - 1) / s` coordinates. -/
theorem card_zero_filter_multEvalLinearMap_le [DecidableEq F]
    {s : ℕ} (hs : 1 ≤ s) {α : ι → F} (hα : Function.Injective α) {k : ℕ}
    {f : Polynomial.degreeLT F k} (hf0 : f ≠ 0) :
    (Finset.univ.filter fun i ↦ multEvalLinearMap s α k f i = 0).card ≤ (k - 1) / s := by
  have hmul := card_zero_filter_multEvalLinearMap_mul_lt s hα hf0
  exact (Nat.le_div_iff_mul_le hs).mpr (by omega)

/-- Every nonzero polynomial `f ∈ Polynomial.degreeLT F k` evaluates under
`multEvalLinearMap s α k` to a codeword of Hamming weight at least
`Fintype.card ι - (k - 1) / s`. -/
theorem card_sub_div_le_hammingNorm_multEvalLinearMap [DecidableEq F]
    {s : ℕ} (hs : 1 ≤ s) {α : ι → F} (hα : Function.Injective α) {k : ℕ}
    {f : Polynomial.degreeLT F k} (hf0 : f ≠ 0) :
    Fintype.card ι - (k - 1) / s ≤ hammingNorm (multEvalLinearMap s α k f) := by
  have hle := card_zero_filter_multEvalLinearMap_le hs hα hf0
  have hpart := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset ι)) (fun i ↦ multEvalLinearMap s α k f i = 0)
  rw [Finset.card_univ] at hpart
  have hwt : hammingNorm (multEvalLinearMap s α k f) =
      (Finset.univ.filter fun i ↦ ¬ multEvalLinearMap s α k f i = 0).card := (rfl)
  rw [← hwt] at hpart
  omega

/-- When `1 ≤ s`, `1 ≤ k ≤ s * Fintype.card ι`, and `α : ι → F` is injective, the minimum Hamming
distance of `multiplicityCode s α k` over the alphabet `Fin s → F` equals
`Fintype.card ι - (k - 1) / s`. -/
@[simp]
theorem hammingMinDist_multiplicityCode [DecidableEq F]
    {s : ℕ} (hs : 1 ≤ s) {α : ι → F} (hα : Function.Injective α)
    {k : ℕ} (hk1 : 1 ≤ k) (hk : k ≤ s * Fintype.card ι) :
    (multiplicityCode s α k : Set (ι → Fin s → F)).hammingMinDist =
      Fintype.card ι - (k - 1) / s := by
  have hne : multiplicityCode s α k ≠ ⊥ := multiplicityCode_ne_bot hα hk1 hk
  have hne_add : (multiplicityCode s α k).toAddSubgroup ≠ ⊥ :=
    fun h ↦ hne (Submodule.toAddSubgroup_injective h)
  have hlb : Fintype.card ι - (k - 1) / s ≤
      (multiplicityCode s α k : Set (ι → Fin s → F)).hammingMinDist := by
    have hlb' : Fintype.card ι - (k - 1) / s ≤
        ((multiplicityCode s α k).toAddSubgroup : Set (ι → Fin s → F)).hammingMinDist := by
      rw [Set.le_hammingMinDist_iff_hammingNorm hne_add]
      intro x hx hx0
      rw [Submodule.mem_toAddSubgroup, multiplicityCode_def, LinearMap.mem_range] at hx
      obtain ⟨f, rfl⟩ := hx
      have hf0 : f ≠ 0 := fun h ↦ hx0 (by simp [h])
      exact card_sub_div_le_hammingNorm_multEvalLinearMap hs hα hf0
    simpa only [Submodule.coe_toAddSubgroup] using hlb'
  refine le_antisymm ?_ hlb
  have hm_lt : (k - 1) / s < Fintype.card ι := by
    rw [Nat.div_lt_iff_lt_mul hs, mul_comm]
    omega
  obtain ⟨S, -, hScard⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset ι)) hm_lt.le
  let p : F[X] := ∏ i ∈ S, (X - C (α i)) ^ s
  have hp0 : p ≠ 0 := (monic_prod_pow_X_sub_C α S s).ne_zero
  have hp_deg : p.natDegree = ((k - 1) / s) * s := by
    rw [natDegree_prod_pow_X_sub_C, hScard]
  have hp_mem : p ∈ Polynomial.degreeLT F k := by
    rw [Polynomial.mem_degreeLT, Polynomial.degree_eq_natDegree hp0, hp_deg]
    exact Nat.cast_lt.mpr (by have := Nat.div_mul_le_self (k - 1) s; omega)
  let x := multEvalLinearMap s α k ⟨p, hp_mem⟩
  have hx_mem : x ∈ (multiplicityCode s α k : Set (ι → Fin s → F)) := ⟨⟨p, hp_mem⟩, rfl⟩
  have hx0 : x ≠ 0 := by
    intro h0
    have hp_sub : (⟨p, hp_mem⟩ : Polynomial.degreeLT F k) = 0 :=
      injective_multEvalLinearMap hα hk (by simpa [x] using h0)
    exact hp0 (congrArg Subtype.val hp_sub)
  have hmin_le := Set.hammingMinDist_le_hammingNorm
    (multiplicityCode s α k).zero_mem hx_mem hx0
  have hS_sub : S ⊆ Finset.univ.filter fun i ↦ x i = 0 := by
    intro i hiS
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ i, funext fun j ↦ ?_⟩
    simp only [x, multEvalLinearMap_apply]
    exact eval_hasseDeriv_eq_zero_of_pow_dvd
      (Finset.dvd_prod_of_mem (fun r ↦ (X - C (α r)) ^ s) hiS) j.isLt
  have hpart := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset ι)) (fun i ↦ x i = 0)
  rw [Finset.card_univ] at hpart
  have hwt : hammingNorm x = (Finset.univ.filter fun i ↦ ¬ x i = 0).card := (rfl)
  have hScard_le : (k - 1) / s ≤ (Finset.univ.filter fun i ↦ x i = 0).card := by
    rw [← hScard]
    exact Finset.card_le_card hS_sub
  omega

end Parameters

/-! ### Concrete `[3, 3, 2]` multiplicity code witness over `ZMod 5` -/

section ConcreteWitness

/-- Local primality fact for `5`, used to synthesize `Field (ZMod 5)` in the concrete witnesses
below without leaking a global instance. -/
private local instance instFactPrimeFive : Fact (Nat.Prime 5) := ⟨by decide⟩

private theorem injective_evalPoints_zmod_five :
    Function.Injective (![0, 1, 2] : Fin 3 → ZMod 5) := by
  intro i₁ i₂ h
  revert h
  fin_cases i₁ <;> fin_cases i₂ <;> decide

/-- Non-vacuity witness: the order-`2` multiplicity code
`multiplicityCode 2 (![0, 1, 2] : Fin 3 → ZMod 5) 3` has `ZMod 5`-dimension `3`. -/
theorem finrank_multiplicityCode_zmod_five :
    Module.finrank (ZMod 5) (multiplicityCode 2 (![0, 1, 2] : Fin 3 → ZMod 5) 3) = 3 :=
  finrank_multiplicityCode injective_evalPoints_zmod_five (by simp)

/-- The order-`2` multiplicity code `multiplicityCode 2 (![0, 1, 2] : Fin 3 → ZMod 5) 3` has
minimum Hamming distance `2` over `Fin 2 → ZMod 5`. -/
theorem hammingMinDist_multiplicityCode_zmod_five :
    (multiplicityCode 2 (![0, 1, 2] : Fin 3 → ZMod 5) 3 :
      Set (Fin 3 → Fin 2 → ZMod 5)).hammingMinDist = 2 := by
  simpa using hammingMinDist_multiplicityCode (by omega : 1 ≤ 2)
    injective_evalPoints_zmod_five (by omega : 1 ≤ 3) (by simp)

end ConcreteWitness

end InformationTheory
