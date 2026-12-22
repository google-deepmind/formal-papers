module

public import PaperLib.Combinatorics.LatticePath.ContinuedFraction
public import PaperLib.RingTheory.PowerSeries.BinomialTransform
public import PaperLib.RingTheory.PowerSeries.StieltjesFraction

/-!
# Contraction, Generalized Binomial Transform on J-Fractions, and Standard S-Fractions

This module establishes several algebraic tools for formal Stieltjes and Jacobi continued fractions
in `R⟦X⟧` under standard Lean axioms:

* Even contraction of S-fractions into J-fractions (`PowerSeries.sFraction_eq_jFraction`),
  specializing `PowerSeries.tFraction_eq_jFraction_of_odd_zero`.
* Bridges between `PowerSeries.stieltjesUnit` / `PowerSeries.stieltjesFraction` and
  `PowerSeries.sFraction`.
* The generalized `ξ`-binomial transform `PowerSeries.xiBinomSeq` and
  `PowerSeries.xiBinomTransform`, its Euler substitution identity
  `(1 - C ξ * X) * xiBinomTransform ξ G`, composition law `B_ξ ∘ B_η = B_{ξ+η}`, and its action
  `γ_k ↦ γ_k + ξ` on J-fractions.
* Standard S-fraction coefficient sequences `PowerSeries.IsStandardSFrac`, canonical truncation
  `PowerSeries.toStandardSFrac`, uniqueness over fields, coefficientwise monotonicity and
  nonnegativity for nonnegative parameters, and Wall's `(1 - x)` S-fraction difference identity.

## Main declarations

* `PowerSeries.stieltjesUnit_eq_sFraction`, `PowerSeries.stieltjesFraction_eq_C_mul_sFraction`,
  `PowerSeries.sFraction_eq_jFraction`
* `PowerSeries.xiBinomSeq`, `PowerSeries.xiBinomTransform`,
  `PowerSeries.one_sub_C_mul_X_mul_xiBinomTransform`,
  `PowerSeries.xiBinomTransform_xiBinomTransform`, `PowerSeries.xiBinomTransform_jFraction`
* `PowerSeries.IsStandardSFrac`, `PowerSeries.toStandardSFrac`,
  `PowerSeries.eq_of_sFraction_eq_of_standard`, `PowerSeries.coeff_sFraction_mono`,
  `PowerSeries.sFraction_wall_diff_eq`

## References

* Alan D. Sokal, James Walrad, *Continued-fraction characterization of Stieltjes moment
  sequences with support in $[\xi, \infty)$*, arXiv:2404.12131 (2024) (source licensed under CC
  BY 4.0).
-/

public section

open scoped BigOperators

namespace PowerSeries

open PaperLib.PowerSeries

section ContractionAndBridge

variable {R : Type*} [CommRing R]

/-- Identification of `PowerSeries.stieltjesUnit` with `PowerSeries.sFraction`. -/
theorem stieltjesUnit_eq_sFraction (d : ℕ → R) : stieltjesUnit d = sFraction d := by
  have h : ∀ k, stieltjesUnit (fun j ↦ d (k + j)) *
      (1 - C (d k) * X * stieltjesUnit (fun j ↦ d (k + 1 + j))) = 1 := fun k ↦ by
    have hm := stieltjesUnit_mul_one_sub (fun j ↦ d (k + j))
    have htail : (fun j ↦ d (k + (j + 1))) = fun j ↦ d (k + 1 + j) :=
      funext fun j ↦ congrArg d (by omega)
    simpa [htail] using hm
  simpa using eq_sFraction_of_shift h

/-- Identification of `PowerSeries.stieltjesFraction c` with `C (c 0) * sFraction (c (· + 1))`. -/
theorem stieltjesFraction_eq_C_mul_sFraction (c : ℕ → R) :
    stieltjesFraction c = C (c 0) * sFraction (fun k ↦ c (k + 1)) := by
  rw [stieltjesFraction_def, stieltjesUnit_eq_sFraction]

/-- **Even contraction of S-fractions**: over any commutative ring `R`, `sFraction α` equals
`jFraction γ β` with `γ 0 = α 0`, `γ (k + 1) = α (2 * k + 1) + α (2 * k + 2)`, and
`β k = α (2 * k) * α (2 * k + 1)`. -/
theorem sFraction_eq_jFraction (α : ℕ → R) :
    sFraction α =
      jFraction
        (fun k ↦ match k with
          | 0 => α 0
          | k' + 1 => α (2 * k' + 1) + α (2 * k' + 2))
        (fun k ↦ α (2 * k) * α (2 * k + 1)) := by
  rw [← tFraction_zero_eq_sFraction, tFraction_eq_jFraction_of_odd_zero (fun _ ↦ rfl)]
  congr 1
  funext k
  cases k <;> simp

end ContractionAndBridge

section XiBinomialTransform

section CommSemiringSeq

variable {R : Type*} [CommSemiring R]

/-- Generalized `ξ`-binomial transform of a sequence `a : ℕ → R`:
`xiBinomSeq ξ a n = ∑ k ∈ Finset.range (n + 1), (Nat.choose n k : R) * ξ ^ (n - k) * a k`. -/
def xiBinomSeq (ξ : R) (a : ℕ → R) (n : ℕ) : R :=
  ∑ k ∈ Finset.range (n + 1), (Nat.choose n k : R) * ξ ^ (n - k) * a k

/-- Definitional expansion of `PowerSeries.xiBinomSeq`. -/
theorem xiBinomSeq_def (ξ : R) (a : ℕ → R) (n : ℕ) :
    xiBinomSeq ξ a n =
      ∑ k ∈ Finset.range (n + 1), (Nat.choose n k : R) * ξ ^ (n - k) * a k := by
  rfl

/-- Evaluation of `PowerSeries.xiBinomSeq` at index `n`. -/
theorem xiBinomSeq_apply (ξ : R) (a : ℕ → R) (n : ℕ) :
    xiBinomSeq ξ a n =
      ∑ k ∈ Finset.range (n + 1), (Nat.choose n k : R) * ξ ^ (n - k) * a k := by
  rfl

/-- Base index `n = 0` of `PowerSeries.xiBinomSeq`. -/
@[simp, grind =]
theorem xiBinomSeq_zero (ξ : R) (a : ℕ → R) : xiBinomSeq ξ a 0 = a 0 := by
  simp [xiBinomSeq_apply]

/-- Generalized `ξ = 0` parameter specialization of `PowerSeries.xiBinomSeq`. -/
@[simp, grind =]
theorem xiBinomSeq_zero_param (a : ℕ → R) (n : ℕ) : xiBinomSeq 0 a n = a n := by
  rw [xiBinomSeq_apply, Finset.sum_eq_single n]
  · simp
  · intro k hk hne
    have hkn : k < n := by have := Finset.mem_range.mp hk; omega
    rw [zero_pow (Nat.sub_ne_zero_of_lt hkn), mul_zero, zero_mul]
  · intro hn; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self n)) hn

/-- Composition law for `PowerSeries.xiBinomSeq`:
`xiBinomSeq ξ (xiBinomSeq η a) = xiBinomSeq (ξ + η) a`. -/
theorem xiBinomSeq_xiBinomSeq (ξ η : R) (a : ℕ → R) (n : ℕ) :
    xiBinomSeq ξ (xiBinomSeq η a) n = xiBinomSeq (ξ + η) a n := by
  simp only [xiBinomSeq_apply, Finset.mul_sum]
  rw [Finset.sum_sigma']
  let t : Finset (Σ _j : ℕ, ℕ) :=
    Finset.sigma (Finset.range (n + 1)) fun j ↦ Finset.range (j + 1)
  have hswap : ∑ x ∈ t,
        (Nat.choose n x.1 : R) * ξ ^ (n - x.1) *
          ((Nat.choose x.1 x.2 : R) * η ^ (x.1 - x.2) * a x.2) =
      ∑ k ∈ Finset.range (n + 1),
        (∑ j ∈ Finset.Icc k n,
          (Nat.choose n j : R) * (Nat.choose j k : R) *
            ξ ^ (n - j) * η ^ (j - k)) * a k := by
    let u : Finset (Σ _k : ℕ, ℕ) :=
      Finset.sigma (Finset.range (n + 1)) fun k ↦ Finset.Icc k n
    have heqv := Finset.sum_bij (s := t) (t := u)
      (f := fun x : Σ _j : ℕ, ℕ ↦
        (Nat.choose n x.1 : R) * ξ ^ (n - x.1) *
          ((Nat.choose x.1 x.2 : R) * η ^ (x.1 - x.2) * a x.2))
      (g := fun y : Σ _k : ℕ, ℕ ↦
        (Nat.choose n y.2 : R) * (Nat.choose y.2 y.1 : R) *
          ξ ^ (n - y.2) * η ^ (y.2 - y.1) * a y.1)
      (fun x _ ↦ ⟨x.2, x.1⟩)
      (fun x hx ↦ by
        simp only [t, u, Finset.mem_sigma, Finset.mem_range, Finset.mem_Icc] at hx ⊢
        omega)
      (fun x₁ _ x₂ _ h ↦ by
        rcases x₁ with ⟨a₁, b₁⟩
        rcases x₂ with ⟨a₂, b₂⟩
        simp only [Sigma.mk.inj_iff, heq_eq_eq] at h
        rw [h.1, h.2])
      (fun y hy ↦ by
        simp only [u, Finset.mem_sigma, Finset.mem_range, Finset.mem_Icc] at hy
        exact ⟨⟨y.2, y.1⟩, by
          simp only [t, Finset.mem_sigma, Finset.mem_range]
          omega, rfl⟩)
      (fun x _ ↦ by dsimp only; ring)
    rw [heqv]
    dsimp only [u]
    rw [← Finset.sum_sigma' (f := fun k j ↦
      (Nat.choose n j : R) * (Nat.choose j k : R) * ξ ^ (n - j) * η ^ (j - k) * a k)]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.sum_mul]
  change ∑ x ∈ t, _ = _ at hswap
  rw [hswap]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have hchoose : ∑ j ∈ Finset.Icc k n,
        (Nat.choose n j : R) * (Nat.choose j k : R) * ξ ^ (n - j) * η ^ (j - k) =
      (Nat.choose n k : R) * (ξ + η) ^ (n - k) := by
    have hbin : (ξ + η) ^ (n - k) =
        ∑ m ∈ Finset.range (n - k + 1),
          ξ ^ m * η ^ (n - k - m) * (Nat.choose (n - k) m : R) :=
      add_pow ξ η (n - k)
    rw [hbin, Finset.mul_sum]
    refine Finset.sum_bij (s := Finset.Icc k n) (t := Finset.range (n - k + 1))
      (fun j _ ↦ n - j)
      (fun j hj ↦ Finset.mem_range.mpr (by simp only [Finset.mem_Icc] at hj; omega))
      (fun j₁ hj₁ j₂ hj₂ h ↦ by
        simp only [Finset.mem_Icc] at hj₁ hj₂; omega)
      (fun m hm ↦ ⟨n - m, Finset.mem_Icc.mpr (by simp only [Finset.mem_range] at hm; omega),
        by simp only [Finset.mem_range] at hm; omega⟩)
      (fun j hj ↦ ?_)
    have hkj : k ≤ j := (Finset.mem_Icc.mp hj).1
    have hjn : j ≤ n := (Finset.mem_Icc.mp hj).2
    have hcm : Nat.choose n j * Nat.choose j k =
        Nat.choose n k * Nat.choose (n - k) (n - j) := by
      have h1 := Nat.choose_mul (n := n) hkj
      have h2 : Nat.choose (n - k) (j - k) = Nat.choose (n - k) (n - j) := by
        rw [show n - j = (n - k) - (j - k) by omega]
        exact (Nat.choose_symm (by omega : j - k ≤ n - k)).symm
      rw [h1, h2]
    have hcmR : (Nat.choose n j : R) * (Nat.choose j k : R) =
        (Nat.choose n k : R) * (Nat.choose (n - k) (n - j) : R) := by
      simpa using congrArg (Nat.cast : ℕ → R) hcm
    rw [show n - k - (n - j) = j - k by omega]
    calc
      (Nat.choose n j : R) * (Nat.choose j k : R) * ξ ^ (n - j) * η ^ (j - k)
        = (Nat.choose n k : R) * (Nat.choose (n - k) (n - j) : R) *
            ξ ^ (n - j) * η ^ (j - k) := by rw [hcmR]
      _ = (Nat.choose n k : R) * (ξ ^ (n - j) * η ^ (j - k) *
            (Nat.choose (n - k) (n - j) : R)) := by ring
  rw [hchoose]

end CommSemiringSeq

section CommRingSeries

variable {R : Type*} [CommRing R]

/-- Parameter `ξ = 1` specializes `PowerSeries.xiBinomSeq` to `PowerSeries.posBinomTransformSeq`. -/
@[simp, grind =]
theorem xiBinomSeq_one_param (a : ℕ → R) (n : ℕ) :
    xiBinomSeq 1 a n = posBinomTransformSeq a n := by
  rw [xiBinomSeq_apply, posBinomTransformSeq_def]
  simp

/-- Generalized `ξ`-binomial transform on `R⟦X⟧`, sending `∑ a_k X^k` to
`∑_n (∑_{k ≤ n} \binom{n}{k} ξ^{n - k} a_k) X^n`. -/
noncomputable def xiBinomTransform (ξ : R) (G : R⟦X⟧) : R⟦X⟧ :=
  mk (xiBinomSeq ξ fun k ↦ coeff k G)

/-- Definitional expansion of `PowerSeries.xiBinomTransform`. -/
theorem xiBinomTransform_def (ξ : R) (G : R⟦X⟧) :
    xiBinomTransform ξ G = mk (xiBinomSeq ξ fun k ↦ coeff k G) := by
  rfl

/-- Coefficient formula for `PowerSeries.xiBinomTransform`. -/
@[simp, grind =]
theorem coeff_xiBinomTransform (ξ : R) (G : R⟦X⟧) (n : ℕ) :
    coeff n (xiBinomTransform ξ G) =
      ∑ k ∈ Finset.range (n + 1), (Nat.choose n k : R) * ξ ^ (n - k) * coeff k G := by
  rw [xiBinomTransform_def, coeff_mk, xiBinomSeq_apply]

/-- Constant coefficient preservation under `PowerSeries.xiBinomTransform`. -/
@[simp, grind =]
theorem constantCoeff_xiBinomTransform (ξ : R) (G : R⟦X⟧) :
    constantCoeff (xiBinomTransform ξ G) = constantCoeff G := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_xiBinomTransform]
  simp [coeff_zero_eq_constantCoeff_apply]

/-- Specialization `ξ = 0` of `PowerSeries.xiBinomTransform` is the identity. -/
@[simp]
theorem xiBinomTransform_zero_param (G : R⟦X⟧) : xiBinomTransform 0 G = G := by
  ext n
  rw [xiBinomTransform_def, coeff_mk, xiBinomSeq_zero_param]

/-- Specialization `ξ = 1` of `PowerSeries.xiBinomTransform` is `PowerSeries.posBinomTransform`. -/
@[simp]
theorem xiBinomTransform_one_param (G : R⟦X⟧) : xiBinomTransform 1 G = posBinomTransform G := by
  ext n
  rw [coeff_xiBinomTransform, coeff_posBinomTransform]
  simp

/-- Additivity of `PowerSeries.xiBinomTransform`. -/
theorem xiBinomTransform_add (ξ : R) (G₁ G₂ : R⟦X⟧) :
    xiBinomTransform ξ (G₁ + G₂) = xiBinomTransform ξ G₁ + xiBinomTransform ξ G₂ := by
  ext n
  simp only [coeff_xiBinomTransform, map_add, mul_add, Finset.sum_add_distrib]

/-- Scalar-linearity of `PowerSeries.xiBinomTransform`. -/
theorem xiBinomTransform_smul (ξ a : R) (G : R⟦X⟧) :
    xiBinomTransform ξ (a • G) = a • xiBinomTransform ξ G := by
  ext n
  simp only [coeff_xiBinomTransform, coeff_smul, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ by ring

/-- Naturality of `PowerSeries.xiBinomTransform` under ring homomorphisms. -/
theorem map_xiBinomTransform {S : Type*} [CommRing S] (f : R →+* S) (ξ : R) (G : R⟦X⟧) :
    map f (xiBinomTransform ξ G) = xiBinomTransform (f ξ) (map f G) := by
  ext n
  simp [coeff_map]

/-- Composition law for `PowerSeries.xiBinomTransform`. -/
theorem xiBinomTransform_xiBinomTransform (ξ η : R) (G : R⟦X⟧) :
    xiBinomTransform ξ (xiBinomTransform η G) = xiBinomTransform (ξ + η) G := by
  ext n
  rw [xiBinomTransform_def, coeff_mk]
  have hfun : (fun k ↦ coeff k (xiBinomTransform η G)) = xiBinomSeq η (fun k ↦ coeff k G) := by
    funext k
    rw [xiBinomTransform_def, coeff_mk]
  rw [hfun, xiBinomSeq_xiBinomSeq, xiBinomTransform_def, coeff_mk]

/-- Two-sided inverse identity for `PowerSeries.xiBinomTransform`:
`xiBinomTransform (-ξ) (xiBinomTransform ξ G) = G`. -/
@[simp]
theorem xiBinomTransform_neg_xiBinomTransform (ξ : R) (G : R⟦X⟧) :
    xiBinomTransform (-ξ) (xiBinomTransform ξ G) = G := by
  rw [xiBinomTransform_xiBinomTransform, neg_add_cancel, xiBinomTransform_zero_param]

/-- Complementary inverse identity `xiBinomTransform ξ (xiBinomTransform (-ξ) G) = G`. -/
@[simp]
theorem xiBinomTransform_xiBinomTransform_neg (ξ : R) (G : R⟦X⟧) :
    xiBinomTransform ξ (xiBinomTransform (-ξ) G) = G := by
  rw [xiBinomTransform_xiBinomTransform, add_neg_cancel, xiBinomTransform_zero_param]

private lemma sum_range_add_choose (k m : ℕ) :
    ∑ i ∈ Finset.range (m + 1), Nat.choose (i + k) k = Nat.choose (m + k + 1) (k + 1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih, show m + 1 + k = m + k + 1 by omega,
      show m + k + 1 + 1 = m + k + 2 by omega, add_comm (Nat.choose (m + k + 1) (k + 1)),
      Nat.choose_succ_succ (m + k + 1) k]

private lemma coeff_invOfUnit_one_sub_C_mul_X (ξ : R) (m : ℕ) :
    coeff m (invOfUnit (1 - C ξ * X : R⟦X⟧) 1) = ξ ^ m := by
  have h1X : (1 - C ξ * X : R⟦X⟧) * invOfUnit (1 - C ξ * X : R⟦X⟧) 1 = 1 :=
    mul_invOfUnit (1 - C ξ * X) 1 (by simp)
  induction m with
  | zero => simp [coeff_zero_eq_constantCoeff]
  | succ m ih =>
    have hc := congrArg (coeff (m + 1)) h1X
    rw [sub_mul, one_mul, map_sub, coeff_one, ite_eq_right (Nat.succ_ne_zero m),
      mul_assoc, coeff_C_mul, coeff_succ_X_mul, ih, sub_eq_zero] at hc
    rw [hc, pow_succ']

private lemma coeff_invOfUnit_one_sub_C_mul_X_pow (ξ : R) (k m : ℕ) :
    coeff m ((invOfUnit (1 - C ξ * X : R⟦X⟧) 1) ^ (k + 1)) =
      (Nat.choose (m + k) k : R) * ξ ^ m := by
  induction k generalizing m with
  | zero => simpa using coeff_invOfUnit_one_sub_C_mul_X ξ m
  | succ k ih =>
    rw [pow_succ, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    have hsum : ∑ i ∈ Finset.range (m + 1),
          coeff i (invOfUnit (1 - C ξ * X : R⟦X⟧) 1 ^ (k + 1)) *
            coeff (m - i) (invOfUnit (1 - C ξ * X : R⟦X⟧) 1) =
        ∑ i ∈ Finset.range (m + 1), (Nat.choose (i + k) k : R) * ξ ^ m := by
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have him : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      rw [ih i, coeff_invOfUnit_one_sub_C_mul_X ξ (m - i), mul_assoc, ← pow_add,
        Nat.add_sub_cancel' him]
    rw [hsum, ← Finset.sum_mul, ← Nat.cast_sum, sum_range_add_choose]
    rfl

/-- Generalized Euler substitution identity for `PowerSeries.xiBinomTransform`:
`(1 - C ξ * X) * xiBinomTransform ξ G = G.subst (X * invOfUnit (1 - C ξ * X : R⟦X⟧) 1)`. -/
theorem one_sub_C_mul_X_mul_xiBinomTransform (ξ : R) (G : R⟦X⟧) :
    (1 - C ξ * X) * xiBinomTransform ξ G =
      G.subst (X * invOfUnit (1 - C ξ * X : R⟦X⟧) 1) := by
  let I : R⟦X⟧ := invOfUnit (1 - C ξ * X : R⟦X⟧) 1
  let U : R⟦X⟧ := X * I
  have h1X : (1 - C ξ * X : R⟦X⟧) * I = 1 := mul_invOfUnit (1 - C ξ * X) 1 (by simp)
  suffices h : xiBinomTransform ξ G = I * G.subst U by
    calc
      (1 - C ξ * X) * xiBinomTransform ξ G = (1 - C ξ * X) * (I * G.subst U) := by rw [h]
      _ = ((1 - C ξ * X) * I) * G.subst U := by ring
      _ = G.subst U := by rw [h1X, one_mul]
  have hU0 : constantCoeff U = 0 := by simp [U]
  have hsub : HasSubst U := HasSubst.of_constantCoeff_zero' hU0
  ext q
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  have hcoeff_U : ∀ j ≤ q, coeff j (G.subst U) =
      ∑ d ∈ Finset.range (q + 1), coeff d G * coeff j (U ^ d) := by
    intro j hj
    rw [coeff_subst' hsub, finsum_eq_sum_of_support_subset (s := Finset.range (q + 1))]
    · refine Finset.sum_congr rfl fun d _ ↦ by rw [smul_eq_mul]
    · intro d hd
      rw [Function.mem_support, ne_eq, smul_eq_mul] at hd
      rw [Finset.mem_coe, Finset.mem_range]
      by_contra hle
      have hord : ((d : ℕ) : ℕ∞) ≤ (U ^ d).order :=
        le_order_pow_of_constantCoeff_eq_zero d hU0
      have hcz : coeff j (U ^ d) = 0 :=
        coeff_of_lt_order j (lt_of_lt_of_le (Nat.cast_lt.mpr (by omega)) hord)
      exact hd (by rw [hcz, mul_zero])
  have hlhs : ∑ x ∈ Finset.range (q + 1), coeff x I * coeff (q - x) (G.subst U) =
      ∑ d ∈ Finset.range (q + 1),
        coeff d G * ∑ x ∈ Finset.range (q + 1), coeff x I * coeff (q - x) (U ^ d) := by
    calc
      ∑ x ∈ Finset.range (q + 1), coeff x I * coeff (q - x) (G.subst U)
        = ∑ x ∈ Finset.range (q + 1),
            coeff x I * ∑ d ∈ Finset.range (q + 1), coeff d G * coeff (q - x) (U ^ d) :=
          Finset.sum_congr rfl fun x hx ↦ by
            rw [hcoeff_U (q - x) (by have := Finset.mem_range.mp hx; omega)]
      _ = ∑ d ∈ Finset.range (q + 1),
            coeff d G * ∑ x ∈ Finset.range (q + 1), coeff x I * coeff (q - x) (U ^ d) := by
          simp_rw [Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun d _ ↦ Finset.sum_congr rfl fun x _ ↦ by ring
  rw [hlhs, coeff_xiBinomTransform]
  refine Finset.sum_congr rfl fun d hd ↦ ?_
  have hdq : d ≤ q := Nat.lt_succ_iff.mp (Finset.mem_range.mp hd)
  have hprod : ∑ x ∈ Finset.range (q + 1), coeff x I * coeff (q - x) (U ^ d) =
      coeff q (I * U ^ d) := by
    rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  rw [hprod, show I * U ^ d = X ^ d * I ^ (d + 1) by dsimp only [U]; rw [mul_pow, pow_succ]; ring,
    coeff_X_pow_mul', ite_eq_left hdq, coeff_invOfUnit_one_sub_C_mul_X_pow ξ d (q - d),
    show q - d + d = q by omega]
  ring

/-- **Action of the generalized `ξ`-binomial transform on J-fractions**: applying
`PowerSeries.xiBinomTransform ξ` to `jFraction γ β` shifts every diagonal parameter by `ξ`
while leaving all off-diagonal parameters `β` unchanged. -/
theorem xiBinomTransform_jFraction (ξ : R) (γ β : ℕ → R) :
    xiBinomTransform ξ (jFraction γ β) = jFraction (fun k ↦ γ k + ξ) β := by
  let I : R⟦X⟧ := invOfUnit (1 - C ξ * X : R⟦X⟧) 1
  let U : R⟦X⟧ := X * I
  have h1X : (1 - C ξ * X : R⟦X⟧) * I = 1 := mul_invOfUnit (1 - C ξ * X) 1 (by simp)
  have hU0 : constantCoeff U = 0 := by simp [U]
  have hsub : HasSubst U := HasSubst.of_constantCoeff_zero' hU0
  let J : ℕ → R⟦X⟧ := fun k ↦ jFraction (fun j ↦ γ (k + j)) (fun j ↦ β (k + j))
  let g : ℕ → R⟦X⟧ := fun k ↦ xiBinomTransform ξ (J k)
  have hg : ∀ k, g k * (1 - C (γ k + ξ) * X - C (β k) * X ^ 2 * g (k + 1)) = 1 := fun k ↦ by
    have hshift := jFraction_mul_one_sub (fun j ↦ γ (k + j)) (fun j ↦ β (k + j))
    have hJk : (fun j ↦ γ (k + (j + 1))) = fun j ↦ γ (k + 1 + j) :=
      funext fun j ↦ congrArg γ (by omega)
    have hBk : (fun j ↦ β (k + (j + 1))) = fun j ↦ β (k + 1 + j) :=
      funext fun j ↦ congrArg β (by omega)
    rw [hJk, hBk, Nat.add_zero, Nat.add_zero] at hshift
    change J k * (1 - C (γ k) * X - C (β k) * X ^ 2 * J (k + 1)) = 1 at hshift
    have hsubst := congrArg (PowerSeries.substAlgHom hsub) hshift
    have hC : ∀ r : R, substAlgHom hsub (C r) = C r := fun r ↦ by
      rw [coe_substAlgHom hsub, subst_C]
      rfl
    simp only [map_mul, map_one, map_sub, map_pow, coe_substAlgHom hsub, substAlgHom_X,
      hC] at hsubst
    have heuler : ∀ F : R⟦X⟧, (1 - C ξ * X) * xiBinomTransform ξ F = F.subst U :=
      one_sub_C_mul_X_mul_xiBinomTransform ξ
    have hUI : (1 - C ξ * X) * U = X := by
      dsimp only [U]
      rw [← mul_assoc, mul_comm (1 - C ξ * X) X, mul_assoc, h1X, mul_one]
    have hJk_eq : (J k).subst U = (1 - C ξ * X) * g k := (heuler (J k)).symm
    have hJk1_eq : I * (J (k + 1)).subst U = g (k + 1) := by
      rw [← heuler (J (k + 1)), ← mul_assoc, mul_comm I (1 - C ξ * X), h1X, one_mul]
    rw [hJk_eq] at hsubst
    have hfac :
        ((1 - C ξ * X) * g k) *
            (1 - C (γ k) * U - C (β k) * U ^ 2 * (J (k + 1)).subst U) =
          g k * (1 - C (γ k + ξ) * X - C (β k) * X ^ 2 * g (k + 1)) := by
      calc
        ((1 - C ξ * X) * g k) *
              (1 - C (γ k) * U - C (β k) * U ^ 2 * (J (k + 1)).subst U)
          = g k * ((1 - C ξ * X) - C (γ k) * ((1 - C ξ * X) * U) -
              C (β k) * ((1 - C ξ * X) * U) * U * (J (k + 1)).subst U) := by ring
        _ = g k * ((1 - C ξ * X) - C (γ k) * X -
              C (β k) * X ^ 2 * (I * (J (k + 1)).subst U)) := by
            rw [hUI]
            dsimp only [U]
            ring
        _ = g k * (1 - C (γ k + ξ) * X - C (β k) * X ^ 2 * g (k + 1)) := by
            rw [hJk1_eq, map_add]
            ring
    rw [← hfac]
    exact hsubst
  have h0 := eq_jFraction_of_shift hg
  simpa [g, J] using h0

end CommRingSeries

end XiBinomialTransform

section StandardSFrac

/-- Predicate asserting that an S-fraction coefficient sequence `α : ℕ → R` is **standard**:
whenever `α i = 0`, all subsequent coefficients `α j` (`j ≥ i`) also vanish. -/
def IsStandardSFrac {R : Type*} [Zero R] (α : ℕ → R) : Prop :=
  ∀ ⦃i j : ℕ⦄, i ≤ j → α i = 0 → α j = 0

/-- Definitional expansion of `PowerSeries.IsStandardSFrac`. -/
theorem isStandardSFrac_def {R : Type*} [Zero R] (α : ℕ → R) :
    IsStandardSFrac α = ∀ ⦃i j : ℕ⦄, i ≤ j → α i = 0 → α j = 0 := by
  rfl

/-- Characterization of `PowerSeries.IsStandardSFrac`. -/
@[grind =]
theorem isStandardSFrac_iff {R : Type*} [Zero R] {α : ℕ → R} :
    IsStandardSFrac α ↔ ∀ ⦃i j : ℕ⦄, i ≤ j → α i = 0 → α j = 0 := by
  exact Iff.rfl

/-- Successor characterization of `PowerSeries.IsStandardSFrac`. -/
theorem isStandardSFrac_iff_succ {R : Type*} [Zero R] {α : ℕ → R} :
    IsStandardSFrac α ↔ ∀ i : ℕ, α i = 0 → α (i + 1) = 0 := by
  refine ⟨fun h i hi ↦ h (Nat.le_succ i) hi, fun h i j hij hi ↦ ?_⟩
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hij
  induction k with
  | zero => simpa using hi
  | succ k ih => exact h (i + k) (ih (Nat.le_add_right i k))

/-- Canonical standardization of a sequence `α : ℕ → R`, truncating to `0` at and after the
first index where `α` vanishes. -/
noncomputable def toStandardSFrac {R : Type*} [Zero R] (α : ℕ → R) (i : ℕ) : R := by
  classical
  exact if ∃ j ≤ i, α j = 0 then 0 else α i

/-- Evaluation of `PowerSeries.toStandardSFrac` at index `i`. -/
theorem toStandardSFrac_apply {R : Type*} [Zero R] (α : ℕ → R) (i : ℕ)
    [Decidable (∃ j ≤ i, α j = 0)] :
    toStandardSFrac α i = if ∃ j ≤ i, α j = 0 then 0 else α i := by
  dsimp only [toStandardSFrac]
  split_ifs with h1
  · rfl
  · rfl

/-- Definitional expansion of `PowerSeries.toStandardSFrac`. -/
theorem toStandardSFrac_def {R : Type*} [Zero R] (α : ℕ → R)
    [∀ i, Decidable (∃ j ≤ i, α j = 0)] :
    toStandardSFrac α = fun i ↦ if ∃ j ≤ i, α j = 0 then 0 else α i :=
  funext fun i ↦ toStandardSFrac_apply α i

/-- If `α j = 0` for some `j ≤ i`, then `toStandardSFrac α i = 0`. -/
theorem toStandardSFrac_eq_zero_of_le {R : Type*} [Zero R] {α : ℕ → R} {i j : ℕ}
    (hji : j ≤ i) (hj : α j = 0) : toStandardSFrac α i = 0 := by
  dsimp only [toStandardSFrac]
  split_ifs with h
  · rfl
  · exact absurd ⟨j, hji, hj⟩ h

/-- If `α j ≠ 0` for all `j ≤ i`, then `toStandardSFrac α i = α i`. -/
theorem toStandardSFrac_eq_self_of_ne_zero {R : Type*} [Zero R] {α : ℕ → R} {i : ℕ}
    (hne : ∀ j ≤ i, α j ≠ 0) : toStandardSFrac α i = α i := by
  dsimp only [toStandardSFrac]
  split_ifs with h
  · rcases h with ⟨j, hji, hj⟩
    exact False.elim (hne j hji hj)
  · rfl

/-- Characterization of when `PowerSeries.toStandardSFrac α i = 0`. -/
@[grind =]
theorem toStandardSFrac_eq_zero_iff {R : Type*} [Zero R] {α : ℕ → R} {i : ℕ} :
    toStandardSFrac α i = 0 ↔ ∃ j ≤ i, α j = 0 := by
  by_cases h : ∃ j ≤ i, α j = 0
  · rcases h with ⟨j, hji, hj⟩
    exact iff_of_true (toStandardSFrac_eq_zero_of_le hji hj) ⟨j, hji, hj⟩
  · refine ⟨fun h0 ↦ ?_, fun h0 ↦ absurd h0 h⟩
    have hne : ∀ j ≤ i, α j ≠ 0 := fun j hji hj ↦ h ⟨j, hji, hj⟩
    rw [toStandardSFrac_eq_self_of_ne_zero hne] at h0
    exact ⟨i, le_rfl, h0⟩

/-- `PowerSeries.toStandardSFrac α` is always standard. -/
theorem isStandardSFrac_toStandardSFrac {R : Type*} [Zero R] (α : ℕ → R) :
    IsStandardSFrac (toStandardSFrac α) := by
  intro i j hij hi
  rcases toStandardSFrac_eq_zero_iff.mp hi with ⟨k, hki, hk⟩
  exact toStandardSFrac_eq_zero_of_le (hki.trans hij) hk

/-- If `α` is already standard, `toStandardSFrac α = α`. -/
theorem toStandardSFrac_eq_self {R : Type*} [Zero R] {α : ℕ → R} (hα : IsStandardSFrac α) :
    toStandardSFrac α = α := by
  funext i
  by_cases h : ∀ j ≤ i, α j ≠ 0
  · exact toStandardSFrac_eq_self_of_ne_zero h
  · push Not at h
    rcases h with ⟨j, hji, hj⟩
    rw [toStandardSFrac_eq_zero_of_le hji hj, hα hji hj]

/-- `PowerSeries.toStandardSFrac` preserves nonnegativity in an ordered type. -/
theorem toStandardSFrac_nonneg {R : Type*} [Zero R] [Preorder R] {α : ℕ → R}
    (hα : ∀ i, 0 ≤ α i) (i : ℕ) : 0 ≤ toStandardSFrac α i := by
  by_cases h : ∃ j ≤ i, α j = 0
  · rcases h with ⟨j, hji, hj⟩
    rw [toStandardSFrac_eq_zero_of_le hji hj]
  · rw [toStandardSFrac_eq_self_of_ne_zero fun j hji hj ↦ h ⟨j, hji, hj⟩]
    exact hα i

/-- Truncating an S-fraction at a zero coefficient leaves the formal power series unchanged:
`sFraction (toStandardSFrac α) = sFraction α`. -/
theorem sFraction_toStandardSFrac {R : Type*} [CommRing R] (α : ℕ → R) :
    sFraction (toStandardSFrac α) = sFraction α := by
  classical
  have hshift : ∀ k : ℕ,
      (if ∃ j < k, α j = 0 then (1 : R⟦X⟧) else sFraction (fun i ↦ α (k + i))) *
        (1 - C (toStandardSFrac α k) * X *
          (if ∃ j < k + 1, α j = 0 then (1 : R⟦X⟧) else sFraction (fun i ↦ α (k + 1 + i)))) =
      1 := fun k ↦ by
    by_cases hlt : ∃ j < k, α j = 0
    · have hk1 : ∃ j < k + 1, α j = 0 := by rcases hlt with ⟨j, hj, h0⟩; exact ⟨j, by omega, h0⟩
      have hk0 : toStandardSFrac α k = 0 := by
        rcases hlt with ⟨j, hj, h0⟩
        exact toStandardSFrac_eq_zero_of_le hj.le h0
      rw [ite_eq_left_iff.mpr (fun hn ↦ absurd hlt hn),
        ite_eq_left_iff.mpr (fun hn ↦ absurd hk1 hn), hk0]
      simp
    · by_cases hk : α k = 0
      · have hk1 : ∃ j < k + 1, α j = 0 := ⟨k, Nat.lt_succ_self k, hk⟩
        have htk : toStandardSFrac α k = 0 := toStandardSFrac_eq_zero_of_le le_rfl hk
        have hs1 : sFraction (fun i ↦ α (k + i)) = 1 := by
          have hm := sFraction_mul_one_sub (fun i ↦ α (k + i))
          simpa [hk] using hm
        rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hlt),
          ite_eq_left_iff.mpr (fun hn ↦ absurd hk1 hn), htk, hs1]
        simp
      · have hnot1 : ¬ ∃ j < k + 1, α j = 0 := by
          rintro ⟨j, hj, h0⟩
          rcases Nat.lt_succ_iff_lt_or_eq.mp hj with h | rfl
          · exact hlt ⟨j, h, h0⟩
          · exact hk h0
        have htk : toStandardSFrac α k = α k := by
          refine toStandardSFrac_eq_self_of_ne_zero fun j hj h0 ↦ ?_
          rcases Nat.lt_or_eq_of_le hj with h | rfl
          · exact hlt ⟨j, h, h0⟩
          · exact hk h0
        rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hlt),
          ite_eq_right_iff.mpr (fun h ↦ absurd h hnot1), htk]
        have hm := sFraction_mul_one_sub (fun i ↦ α (k + i))
        have htail : (fun i ↦ α (k + (i + 1))) = fun i ↦ α (k + 1 + i) :=
          funext fun i ↦ congrArg α (by omega)
        simpa [htail] using hm
  have h0 := eq_sFraction_of_shift hshift
  have hnot0 : ¬ ∃ j < 0, α j = 0 := by rintro ⟨j, hj, _⟩; omega
  simpa [hnot0] using h0.symm

/-- **Uniqueness of standard S-fraction coefficients over a field**: if `F` is a field,
`α₁, α₂ : ℕ → F` are standard, and `sFraction α₁ = sFraction α₂`, then `α₁ = α₂`. -/
theorem eq_of_sFraction_eq_of_standard {F : Type*} [Field F] {α₁ α₂ : ℕ → F}
    (h1 : IsStandardSFrac α₁) (h2 : IsStandardSFrac α₂)
    (heq : sFraction α₁ = sFraction α₂) : α₁ = α₂ := by
  have htail : ∀ k : ℕ,
      sFraction (fun j ↦ α₁ (k + j)) = sFraction (fun j ↦ α₂ (k + j)) → α₁ k = α₂ k := by
    intro k hs
    have hc := congrArg (coeff 1) hs
    rw [← stieltjesUnit_eq_sFraction, ← stieltjesUnit_eq_sFraction,
      coeff_one_stieltjesUnit, coeff_one_stieltjesUnit] at hc
    exact hc
  have hrec : ∀ k : ℕ, sFraction (fun j ↦ α₁ (k + j)) = sFraction (fun j ↦ α₂ (k + j)) := by
    intro k
    induction k with
    | zero => simpa using heq
    | succ k ih =>
      have hk := htail k ih
      by_cases hzk : α₁ k = 0
      · have hk1 : α₁ (k + 1) = 0 := h1 (Nat.le_succ k) hzk
        have hk2 : α₂ (k + 1) = 0 := h2 (Nat.le_succ k) (hk ▸ hzk)
        have hz1 : ∀ i, α₁ (k + 1 + i) = 0 := fun i ↦ h1 (by omega) hk1
        have hz2 : ∀ i, α₂ (k + 1 + i) = 0 := fun i ↦ h2 (by omega) hk2
        simp [hz1, hz2]
      · have hs1 := sFraction_mul_one_sub (fun j ↦ α₁ (k + j))
        have hs2 := sFraction_mul_one_sub (fun j ↦ α₂ (k + j))
        have hu : IsUnit (sFraction (fun j ↦ α₂ (k + j))) := isUnit_sFraction _
        have hmul : sFraction (fun j ↦ α₂ (k + j)) *
              (1 - C (α₁ k) * X * sFraction (fun j ↦ α₁ (k + 1 + j))) =
            sFraction (fun j ↦ α₂ (k + j)) *
              (1 - C (α₂ k) * X * sFraction (fun j ↦ α₂ (k + 1 + j))) := by
          have ht1 : (fun j ↦ α₁ (k + (j + 1))) = fun j ↦ α₁ (k + 1 + j) :=
            funext fun j ↦ congrArg α₁ (by omega)
          have ht2 : (fun j ↦ α₂ (k + (j + 1))) = fun j ↦ α₂ (k + 1 + j) :=
            funext fun j ↦ congrArg α₂ (by omega)
          rw [← ih, ← ht1]
          calc
            sFraction (fun j ↦ α₁ (k + j)) *
                  (1 - C (α₁ k) * X * sFraction (fun j ↦ α₁ (k + (j + 1))))
              = 1 := by simpa using hs1
            _ = sFraction (fun j ↦ α₂ (k + j)) *
                  (1 - C (α₂ k) * X * sFraction (fun j ↦ α₂ (k + 1 + j))) := by
                rw [← ht2]; simpa using hs2.symm
            _ = sFraction (fun j ↦ α₁ (k + j)) *
                  (1 - C (α₂ k) * X * sFraction (fun j ↦ α₂ (k + 1 + j))) := by rw [ih]
        have heq_fac : 1 - C (α₁ k) * X * sFraction (fun j ↦ α₁ (k + 1 + j)) =
            1 - C (α₂ k) * X * sFraction (fun j ↦ α₂ (k + 1 + j)) :=
          hu.mul_right_inj.mp hmul
        rw [hk] at heq_fac
        have hne : C (α₂ k) * (X : F⟦X⟧) ≠ 0 := by
          refine mul_ne_zero (fun hC ↦ hzk ?_) X_ne_zero
          have hc0 := congrArg (coeff 0) hC
          simpa [hk] using hc0
        have hsub : C (α₂ k) * X * sFraction (fun j ↦ α₁ (k + 1 + j)) =
            C (α₂ k) * X * sFraction (fun j ↦ α₂ (k + 1 + j)) := by
          linear_combination -heq_fac
        exact mul_left_cancel₀ hne hsub
  funext k
  exact htail k (hrec k)

end StandardSFrac

section MonotonicityAndWallDiff

private lemma motzkinWeight_nonneg {R : Type*} [CommRing R] [PartialOrder R] [IsOrderedRing R]
    {b lam : ℕ → R} (hb : ∀ y, 0 ≤ b y) (hlam : ∀ y, 0 ≤ lam y)
    {p j l : ℕ} (ω : Combinatorics.MotzkinPath p j l) : 0 ≤ ω.weight b lam := by
  induction ω with
  | nil _ => simp
  | @cons _ j _ _ s _ tail ih =>
    rw [Combinatorics.MotzkinPath.weight_cons]
    refine mul_nonneg ?_ ih
    cases s <;> simp [hb, hlam]

private lemma motzkinWeight_mono {R : Type*} [CommRing R] [PartialOrder R] [IsOrderedRing R]
    {b₁ b₂ lam₁ lam₂ : ℕ → R} (hb₁ : ∀ y, 0 ≤ b₁ y) (hlam₁ : ∀ y, 0 ≤ lam₁ y)
    (hb : ∀ y, b₁ y ≤ b₂ y) (hlam : ∀ y, lam₁ y ≤ lam₂ y)
    {p j l : ℕ} (ω : Combinatorics.MotzkinPath p j l) :
    ω.weight b₁ lam₁ ≤ ω.weight b₂ lam₂ := by
  induction ω with
  | nil _ => simp
  | @cons _ j _ _ s _ tail ih =>
    have hw1 : 0 ≤ tail.weight b₁ lam₁ := motzkinWeight_nonneg hb₁ hlam₁ tail
    have hs1 : 0 ≤ s.weight b₁ lam₁ j := by cases s <;> simp [hb₁, hlam₁]
    have hsle : s.weight b₁ lam₁ j ≤ s.weight b₂ lam₂ j := by
      cases s <;> simp [hb, hlam]
    rw [Combinatorics.MotzkinPath.weight_cons, Combinatorics.MotzkinPath.weight_cons]
    exact mul_le_mul hsle ih hw1 (hs1.trans hsle)

/-- Coefficientwise monotonicity of `PowerSeries.sFraction` for nonnegative coefficients in an
ordered commutative ring. -/
theorem coeff_sFraction_mono {R : Type*} [CommRing R] [PartialOrder R] [IsOrderedRing R]
    {α₁ α₂ : ℕ → R} (h0 : ∀ k, 0 ≤ α₁ k) (hle : ∀ k, α₁ k ≤ α₂ k) (n : ℕ) :
    coeff n (sFraction α₁) ≤ coeff n (sFraction α₂) := by
  rw [← PaperLib.Combinatorics.dyckGeneratingSeries_eq_sFraction,
    ← PaperLib.Combinatorics.dyckGeneratingSeries_eq_sFraction,
    PaperLib.Combinatorics.coeff_dyckGeneratingSeries,
    PaperLib.Combinatorics.coeff_dyckGeneratingSeries,
    Combinatorics.motzkinWeightSum_def, Combinatorics.motzkinWeightSum_def]
  refine Finset.sum_le_sum fun ω _ ↦ motzkinWeight_mono (fun _ ↦ le_rfl) ?_ (fun _ ↦ le_rfl) ?_ ω
  · intro y; cases y with | zero => exact le_rfl | succ y' => exact h0 y'
  · intro y; cases y with | zero => exact le_rfl | succ y' => exact hle y'

/-- Nonnegativity of all coefficients of `PowerSeries.sFraction α` when `0 ≤ α k` for all `k`. -/
theorem coeff_sFraction_nonneg {R : Type*} [CommRing R] [PartialOrder R] [IsOrderedRing R]
    {α : ℕ → R} (h0 : ∀ k, 0 ≤ α k) (n : ℕ) : 0 ≤ coeff n (sFraction α) := by
  have h := coeff_sFraction_mono (fun _ ↦ le_rfl) h0 n
  have hzero : sFraction (fun _ : ℕ ↦ (0 : R)) = 1 := by
    have hm := sFraction_mul_one_sub (fun _ : ℕ ↦ (0 : R))
    simpa using hm
  rw [hzero] at h
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · simpa [coeff_one, ite_eq_right hn.ne'] using h

private lemma wall_P_shift_alg {R : Type*} [CommRing R]
    (gk gk1 gk2 X Hk Hk1 Hk2 invA invB : R)
    (hR1 : Hk * (1 - (1 - gk) * gk1 * X * Hk1) = 1)
    (hR2 : Hk1 * (1 - (1 - gk1) * gk2 * X * Hk2) = 1)
    (hA : (1 - gk * X * Hk) * invA = 1)
    (hB : (1 - gk1 * X * Hk1) * invB = 1) :
    (Hk * (1 - gk1 * X * Hk1) * invA) *
      (1 - gk * (1 - gk1) * X * (Hk1 * (1 - gk2 * X * Hk2) * invB)) = 1 := by
  have hH1_diff : (1 - gk1) * gk2 * X * Hk1 * Hk2 = Hk1 - 1 := by
    linear_combination -hR2
  have hmid : (1 - gk1 * X * Hk1) - gk * (1 - gk1) * X * Hk1 * (1 - gk2 * X * Hk2) =
      1 - (1 - gk) * gk1 * X * Hk1 - gk * X := by
    linear_combination gk * X * hH1_diff
  calc
    (Hk * (1 - gk1 * X * Hk1) * invA) *
          (1 - gk * (1 - gk1) * X * (Hk1 * (1 - gk2 * X * Hk2) * invB))
      = Hk * invA *
          ((1 - gk1 * X * Hk1) * 1 - (1 - gk1 * X * Hk1) * invB *
            (gk * (1 - gk1) * X * Hk1 * (1 - gk2 * X * Hk2))) := by ring
    _ = Hk * invA *
          ((1 - gk1 * X * Hk1) - gk * (1 - gk1) * X * Hk1 * (1 - gk2 * X * Hk2)) := by
        rw [hB]; ring
    _ = invA * (Hk * (1 - (1 - gk) * gk1 * X * Hk1) - gk * X * Hk) := by
        rw [hmid]; ring
    _ = invA * (1 - gk * X * Hk) := by rw [hR1]
    _ = 1 := by rw [mul_comm, hA]

private lemma wall_P1_alg {R : Type*} [CommRing R]
    (g1 g2 X H0 H1 H2 invA1 : R)
    (hR2 : H1 * (1 - (1 - g1) * g2 * X * H2) = 1)
    (hA1 : H0 = invA1) :
    (1 - g1) * (H1 * (1 - g2 * X * H2) * invA1) = H0 * (1 - g1 * H1) := by
  have h1g : (1 - g1 * H1) * (1 - (1 - g1) * g2 * X * H2) =
      (1 - g1) * (1 - g2 * X * H2) := by
    linear_combination -g1 * hR2
  rw [← hA1]
  calc
    (1 - g1) * (H1 * (1 - g2 * X * H2) * H0)
      = H0 * (H1 * ((1 - g1) * (1 - g2 * X * H2))) := by ring
    _ = H0 * (H1 * ((1 - g1 * H1) * (1 - (1 - g1) * g2 * X * H2))) := by rw [h1g]
    _ = H0 * ((1 - g1 * H1) * (H1 * (1 - (1 - g1) * g2 * X * H2))) := by ring
    _ = H0 * (1 - g1 * H1) := by rw [hR2, mul_one]

private lemma wall_P_diff_aux {R : Type*} [CommRing R] {g : ℕ → R} (hg0 : g 0 = 0)
    (F : R⟦X⟧) (H P : ℕ → R⟦X⟧)
    (hF_eq : F = H 0)
    (hH_def : ∀ k, H k = sFraction (fun j ↦ (1 - g (k + j)) * g (k + j + 1)))
    (hP_def : ∀ k, P k = H k * (1 - C (g (k + 1)) * X * H (k + 1)) *
      Ring.inverse (1 - C (g k) * X * H k)) :
    mk (fun n ↦ coeff n F - coeff (n + 1) F) =
      C (1 - g 1) * sFraction (fun k ↦ g (k + 1) * (1 - g (k + 2))) := by
  have hH_shift : ∀ k, H k * (1 - C ((1 - g k) * g (k + 1)) * X * H (k + 1)) = 1 := fun k ↦ by
    have hm := sFraction_mul_one_sub (fun j ↦ (1 - g (k + j)) * g (k + j + 1))
    have htail : (fun j ↦ (1 - g (k + (j + 1))) * g (k + (j + 1) + 1)) =
        fun j ↦ (1 - g (k + 1 + j)) * g (k + 1 + j + 1) :=
      funext fun j ↦ by simp only [show k + (j + 1) = k + 1 + j by omega]
    rw [hH_def k, hH_def (k + 1)]
    simpa [htail] using hm
  have hunit : ∀ k, IsUnit (1 - C (g k) * X * H k) := fun k ↦ by
    rw [isUnit_iff_constantCoeff]
    simp only [map_sub, map_one, map_mul, constantCoeff_C, constantCoeff_X, mul_zero, zero_mul,
      sub_zero]
    exact isUnit_one
  have hP_shift : ∀ k, P k * (1 - C (g k * (1 - g (k + 1))) * X * P (k + 1)) = 1 := fun k ↦ by
    have hR1 : H k * (1 - (1 - C (g k)) * C (g (k + 1)) * X * H (k + 1)) = 1 := by
      simpa only [map_mul, map_sub, map_one] using hH_shift k
    have hR2 : H (k + 1) * (1 - (1 - C (g (k + 1))) * C (g (k + 2)) * X * H (k + 2)) = 1 := by
      simpa only [map_mul, map_sub, map_one] using hH_shift (k + 1)
    have hA : (1 - C (g k) * X * H k) * Ring.inverse (1 - C (g k) * X * H k) = 1 :=
      Ring.mul_inverse_cancel _ (hunit k)
    have hB : (1 - C (g (k + 1)) * X * H (k + 1)) *
        Ring.inverse (1 - C (g (k + 1)) * X * H (k + 1)) = 1 :=
      Ring.mul_inverse_cancel _ (hunit (k + 1))
    rw [hP_def k, hP_def (k + 1)]
    simpa only [map_mul, map_sub, map_one] using
      wall_P_shift_alg (C (g k)) (C (g (k + 1))) (C (g (k + 2))) X
        (H k) (H (k + 1)) (H (k + 2))
        (Ring.inverse (1 - C (g k) * X * H k))
        (Ring.inverse (1 - C (g (k + 1)) * X * H (k + 1)))
        hR1 hR2 hA hB
  have hP1_eq : P 1 = sFraction (fun k ↦ g (k + 1) * (1 - g (k + 2))) := by
    refine eq_sFraction_of_shift (g := fun j ↦ P (j + 1)) fun j ↦ ?_
    have hj := hP_shift (j + 1)
    rwa [show g (j + 1 + 1) = g (j + 2) from congrArg g (by omega)] at hj
  have hH0_rel : H 0 * (1 - C (g 1) * X * H 1) = 1 := by
    simpa [hg0] using hH_shift 0
  have hF0 : coeff 0 F = 1 := by
    rw [hF_eq, hH_def 0, coeff_zero_eq_constantCoeff_apply, constantCoeff_sFraction]
  have hX_mul : X * mk (fun n ↦ coeff n F - coeff (n + 1) F) =
      X * (H 0 * (1 - C (g 1) * H 1)) := by
    have hmk : X * mk (fun n ↦ coeff n F - coeff (n + 1) F) = (X - 1) * F + 1 := by
      ext n
      cases n with
      | zero =>
        have hF0' : constantCoeff F = 1 := by
          rw [← coeff_zero_eq_constantCoeff_apply]
          exact hF0
        simp [hF0']
      | succ n =>
        rw [coeff_succ_X_mul, coeff_mk, map_add, coeff_one, ite_eq_right (Nat.succ_ne_zero n),
          add_zero, sub_mul, one_mul, map_sub, coeff_succ_X_mul]
    rw [hmk, hF_eq]
    linear_combination -hH0_rel
  have hcancel : mk (fun n ↦ coeff n F - coeff (n + 1) F) = H 0 * (1 - C (g 1) * H 1) :=
    X_mul_cancel hX_mul
  have hP1_def : C (1 - g 1) * P 1 = H 0 * (1 - C (g 1) * H 1) := by
    have hA1 : H 0 = Ring.inverse (1 - C (g 1) * X * H 1) := by
      have hu : IsUnit (1 - C (g 1) * X * H 1) := IsUnit.of_mul_eq_one_right _ hH0_rel
      calc H 0 = H 0 * ((1 - C (g 1) * X * H 1) * Ring.inverse (1 - C (g 1) * X * H 1)) := by
              rw [Ring.mul_inverse_cancel _ hu, mul_one]
        _ = (H 0 * (1 - C (g 1) * X * H 1)) * Ring.inverse (1 - C (g 1) * X * H 1) := by ring
        _ = Ring.inverse (1 - C (g 1) * X * H 1) := by rw [hH0_rel, one_mul]
    have hR2 : H 1 * (1 - (1 - C (g 1)) * C (g 2) * X * H 2) = 1 := by
      simpa only [map_mul, map_sub, map_one] using hH_shift 1
    rw [hP_def 1]
    simpa only [map_sub, map_one] using
      wall_P1_alg (C (g 1)) (C (g 2)) X (H 0) (H 1) (H 2)
        (Ring.inverse (1 - C (g 1) * X * H 1)) hR2 hA1
  rw [hcancel, ← hP1_def, hP1_eq]

/-- **Wall `(1 - x)` S-fraction difference identity**: over any commutative ring `R`, for any
sequence `g : ℕ → R` with `g 0 = 0`, setting `F := sFraction (fun k ↦ (1 - g k) * g (k + 1))`
gives `mk (fun n ↦ coeff n F - coeff (n + 1) F) = C (1 - g 1) * sFraction (fun k ↦ g (k + 1) *
(1 - g (k + 2)))`. -/
theorem sFraction_wall_diff_eq {R : Type*} [CommRing R] {g : ℕ → R} (hg0 : g 0 = 0) :
    let F : R⟦X⟧ := sFraction (fun k ↦ (1 - g k) * g (k + 1))
    mk (fun n ↦ coeff n F - coeff (n + 1) F) =
      C (1 - g 1) * sFraction (fun k ↦ g (k + 1) * (1 - g (k + 2))) := by
  intro F
  let H : ℕ → R⟦X⟧ := fun k ↦ sFraction (fun j ↦ (1 - g (k + j)) * g (k + j + 1))
  let P : ℕ → R⟦X⟧ := fun k ↦
    H k * (1 - C (g (k + 1)) * X * H (k + 1)) * Ring.inverse (1 - C (g k) * X * H k)
  exact wall_P_diff_aux hg0 F H P (congrArg sFraction (funext fun j ↦ by simp))
    (fun _ ↦ rfl) (fun _ ↦ rfl)

end MonotonicityAndWallDiff

end PowerSeries
