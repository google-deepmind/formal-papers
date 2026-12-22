module

public import PaperLib.RingTheory.WittVector.LambdaRing.Basic
public import PaperLib.RingTheory.WittVector.LambdaRing.BigWittRing

import Mathlib.RingTheory.MvPolynomial.Symmetric.FundamentalTheorem

/-!
# Special $\Lambda$-Rings, Knutson's $\Lambda$-Structure, and Wilkerson's Criterion

This module develops the opposite $\lambda$-series $\sigma_t : R \to W(R)$, Knutson's canonical
$\Lambda$-ring structure on the big Witt ring $W(A)$, and Grothendieck–Knutson special
$\lambda$-rings in standard Lean axioms:

1. **Opposite $\lambda$-series and operations**: for any `PreLambdaRing R`,
   `PaperLib.PreLambdaRing.oppositeSeries x : PaperLib.BigWittVector R` inverts the signed
   $\lambda$-series $\tilde{\lambda}_t(x) = \sum_{n \ge 0} (-1)^n \lambda^n(x) t^n$, defining
   `PaperLib.PreLambdaRing.oppositeOp n x` ($\sigma^n(x)$), the additive homomorphism
   `PaperLib.PreLambdaRing.oppositeSeriesAddHom : R →+ PaperLib.BigWittVector R`, ghost identity
   $b_n(\sigma_t(x)) = \psi^n(x)$ (`PaperLib.PreLambdaRing.ghostComponent_oppositeSeries`),
   naturality, and the line-element Teichmüller formula $\sigma_t(x) = [x]$
   (`PaperLib.PreLambdaRing.oppositeSeries_eq_teichmuller_of_lambda_eq_zero`).
2. **Knutson's canonical $\Lambda$-ring structure on $W(A)$**: universal elementary symmetric
   $\lambda$-polynomials $\prod_{i=1}^N ([1] + [X_i] u)$ equip `PaperLib.BigWittVector A` with
   `PaperLib.BigWittVector.instPreLambdaRing` satisfying
   $b_r(\boldsymbol{\lambda}^n(P)) = (-1)^n [t^n](-_W F_r(P))(t)$
   (`PaperLib.BigWittVector.ghostComponent_lambda`), identifying the Adams operations with big
   Witt Frobenius (`PaperLib.BigWittVector.adamsOp_eq_frobenius` and
   `PaperLib.BigWittVector.instIsAdamsLambdaRing`), and yielding the double Teichmüller identity
   $\boldsymbol{\sigma}_u([a]) = [[a]]$ (`PaperLib.BigWittVector.oppositeSeries_teichmuller`).
3. **Special $\Lambda$-rings and Wilkerson's torsion-free criterion**:
   `PaperLib.IsSpecialLambdaRing R` axiomatizes that $\sigma_t : R \to+* W(R)$
   (`PaperLib.PreLambdaRing.oppositeRingHom`) is a $\lambda$-ring homomorphism, implying
   `IsAdamsLambdaRing R` (`PaperLib.IsSpecialLambdaRing.toIsAdamsLambdaRing`).
   Wilkerson's criterion (`PaperLib.IsAdamsLambdaRing.toIsSpecialLambdaRing_of_noZeroSMulDivisors`)
   proves that every $\mathbb{N}$-torsion-free Adams $\lambda$-ring is special, providing canonical
   instances on $\mathbb{Z}$, toric $\mathbb{Z}[X]$, and $W(A)$ for every commutative ring $A$
   (`PaperLib.BigWittVector.instIsSpecialLambdaRing`).

## Main declarations

- `PaperLib.PreLambdaRing.oppositeSeries`, `PaperLib.PreLambdaRing.oppositeOp`,
  `PaperLib.PreLambdaRing.oppositeSeriesAddHom`,
  `PaperLib.PreLambdaRing.ghostComponent_oppositeSeries`,
  `PaperLib.PreLambdaRing.map_oppositeSeries`,
  `PaperLib.PreLambdaRing.oppositeSeries_eq_teichmuller_of_lambda_eq_zero`
- `PaperLib.BigWittVector.instPreLambdaRing`, `PaperLib.BigWittVector.ghostComponent_lambda`,
  `PaperLib.BigWittVector.map_lambda`, `PaperLib.BigWittVector.adamsOp_eq_frobenius`,
  `PaperLib.BigWittVector.instIsAdamsLambdaRing`,
  `PaperLib.BigWittVector.oppositeSeries_teichmuller`
- `PaperLib.IsSpecialLambdaRing`, `PaperLib.PreLambdaRing.oppositeRingHom`,
  `PaperLib.IsSpecialLambdaRing.oppositeSeries_adamsOp`,
  `PaperLib.IsSpecialLambdaRing.oppositeSeries_oppositeOp`,
  `PaperLib.IsSpecialLambdaRing.toIsAdamsLambdaRing`,
  `PaperLib.IsAdamsLambdaRing.toIsSpecialLambdaRing_of_noZeroSMulDivisors`,
  `PaperLib.LambdaRing.instIsSpecialLambdaRingInt`,
  `PaperLib.LambdaRing.instIsSpecialLambdaRingToricPolynomial`,
  `PaperLib.BigWittVector.instIsSpecialLambdaRing`

## References

- D. Knutson, *$\lambda$-Rings and the Representation Theory of the Symmetric Group*, Lecture Notes
  in Mathematics 308, Springer-Verlag, 1973. DOI: `10.1007/bfb0069217`.
- C. Wilkerson, *Lambda-rings, binomial domains, and vector bundles over $\mathbb{C}P(\infty)$*,
  Communications in Algebra 10 (1982), no. 3, 311–328. DOI: `10.1080/00927878208822717`.
- A. W. M. Dress and C. Siebeneicher, *The Burnside ring of the infinite cyclic group and its
  relations to the necklace algebra, $\lambda$-rings, and the universal ring of Witt vectors*,
  Advances in Mathematics 78 (1989), no. 1, 1–41. DOI: `10.1016/0001-8708(89)90027-3`.
* Jonathan A. Huang, *A MacDonald formula for zeta functions of varieties over finite fields*,
  arXiv:1707.03479 (2017) (source licensed under CC0 1.0).
-/

public section

namespace PaperLib

/-! ### 1. Opposite $\lambda$-Series and Operations -/

namespace PreLambdaRing

open _root_.PreLambdaRing

section OppositeLambda

variable {R S : Type*} [CommRing R] [CommRing S] [PreLambdaRing R] [PreLambdaRing S]

/-- The opposite $\lambda$-series $\sigma_t(x) = \tilde{\lambda}_t(x)^{-1} \in W(R)$ of $x \in R$,
modeled as a Big Witt vector with constant term $1$. -/
noncomputable def oppositeSeries (x : R) : BigWittVector R where
  series := PowerSeries.invOfUnit (signedLambdaSeries x) 1
  constantCoeff_series := by
    have hmul := PowerSeries.mul_invOfUnit (signedLambdaSeries x) 1
      (constantCoeff_signedLambdaSeries x)
    have h0 := congrArg PowerSeries.constantCoeff hmul
    rw [map_mul, constantCoeff_signedLambdaSeries, one_mul, map_one] at h0
    exact h0

/-- Underlying formal power series of `oppositeSeries x` is
`PowerSeries.invOfUnit (signedLambdaSeries x) 1`. -/
theorem series_oppositeSeries_def (x : R) :
    (oppositeSeries x).series = PowerSeries.invOfUnit (signedLambdaSeries x) 1 := (rfl)

/-- Fundamental inverse identity $\tilde{\lambda}_t(x) \cdot \sigma_t(x) = 1$ in $R[[t]]$. -/
@[simp, grind =]
theorem signedLambdaSeries_mul_series_oppositeSeries (x : R) :
    signedLambdaSeries x * (oppositeSeries x).series = 1 :=
  PowerSeries.mul_invOfUnit (signedLambdaSeries x) 1 (constantCoeff_signedLambdaSeries x)

/-- Commuted inverse identity $\sigma_t(x) \cdot \tilde{\lambda}_t(x) = 1$ in $R[[t]]$. -/
@[simp, grind =]
theorem series_oppositeSeries_mul_signedLambdaSeries (x : R) :
    (oppositeSeries x).series * signedLambdaSeries x = 1 :=
  PowerSeries.invOfUnit_mul (signedLambdaSeries x) 1 (constantCoeff_signedLambdaSeries x)

/-- The additive inverse of $\sigma_t(x)$ in $W(R)$ has underlying series $\tilde{\lambda}_t(x)$.
-/
@[simp, grind =]
theorem series_neg_oppositeSeries (x : R) :
    (-oppositeSeries x).series = signedLambdaSeries x :=
  BigWittVector.series_neg_eq_of_mul_eq_one (series_oppositeSeries_mul_signedLambdaSeries x)

/-- The $n$-th opposite $\lambda$-operation $\sigma^n(x) = [t^n]\sigma_t(x)$ on a pre-$\lambda$-ring
$R$. -/
noncomputable def oppositeOp (n : ℕ) (x : R) : R :=
  BigWittVector.coeff n (oppositeSeries x)

/-- Definitional unfolding of `PreLambdaRing.oppositeOp`. -/
theorem oppositeOp_def (n : ℕ) (x : R) :
    oppositeOp n x = BigWittVector.coeff n (oppositeSeries x) := (rfl)

/-- Degree-zero normalization $\sigma^0(x) = 1$. -/
@[simp, grind =]
theorem oppositeOp_zero (x : R) : oppositeOp 0 x = 1 :=
  BigWittVector.coeff_zero (oppositeSeries x)

/-- Degree-one normalization $\sigma^1(x) = x$. -/
@[simp, grind =]
theorem oppositeOp_one (x : R) : oppositeOp 1 x = x := by
  have h1 := congrArg (PowerSeries.coeff 1) (signedLambdaSeries_mul_series_oppositeSeries x)
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun i j ↦ PowerSeries.coeff i (signedLambdaSeries x) *
        PowerSeries.coeff j (oppositeSeries x).series) 1,
    Finset.sum_range_succ, Finset.sum_range_one] at h1
  simp only [coeff_signedLambdaSeries, pow_zero, lambda_zero, one_mul, pow_one, lambda_one,
    neg_one_mul, PowerSeries.coeff_one, Nat.sub_zero, Nat.sub_self, one_ne_zero,
    ↓reduceIte] at h1
  rw [← BigWittVector.coeff_def, ← BigWittVector.coeff_def, BigWittVector.coeff_zero,
    ← oppositeOp_def] at h1
  linear_combination h1

/-- Exponential Cauchy addition law $\sigma_t(x + y) = \sigma_t(x) +_W \sigma_t(y)$ in $W(R)$. -/
@[simp, grind =]
theorem oppositeSeries_add (x y : R) :
    oppositeSeries (x + y) = oppositeSeries x + oppositeSeries y := by
  have h1 : (-oppositeSeries (x + y)).series = signedLambdaSeries x * signedLambdaSeries y := by
    rw [series_neg_oppositeSeries, signedLambdaSeries_add]
  have h2 : (-(oppositeSeries x + oppositeSeries y)).series =
      signedLambdaSeries x * signedLambdaSeries y := by
    refine BigWittVector.series_neg_eq_of_mul_eq_one ?_
    rw [BigWittVector.series_add]
    calc (oppositeSeries x).series * (oppositeSeries y).series *
          (signedLambdaSeries x * signedLambdaSeries y)
      _ = ((oppositeSeries x).series * signedLambdaSeries x) *
            ((oppositeSeries y).series * signedLambdaSeries y) := by ring
      _ = 1 := by
            rw [series_oppositeSeries_mul_signedLambdaSeries,
              series_oppositeSeries_mul_signedLambdaSeries, mul_one]
  exact neg_injective (BigWittVector.ext (h1.trans h2.symm))

/-- Normalization $\sigma_t(0) = 0 \in W(R)$. -/
@[simp, grind =]
theorem oppositeSeries_zero : oppositeSeries (0 : R) = 0 := by
  have h := oppositeSeries_add (0 : R) 0
  rw [zero_add] at h
  exact left_eq_add.mp h

/-- Negation law $\sigma_t(-x) = -\sigma_t(x) \in W(R)$. -/
@[simp, grind =]
theorem oppositeSeries_neg (x : R) : oppositeSeries (-x) = -oppositeSeries x :=
  eq_neg_of_add_eq_zero_left <| by rw [← oppositeSeries_add, neg_add_cancel, oppositeSeries_zero]

/-- Cauchy addition formula for $\sigma^n(x + y)$. -/
theorem oppositeOp_add (n : ℕ) (x y : R) :
    oppositeOp n (x + y) = ∑ p ∈ Finset.antidiagonal n, oppositeOp p.1 x * oppositeOp p.2 y := by
  rw [oppositeOp_def, oppositeSeries_add, BigWittVector.coeff_add]
  rfl

variable (R) in
/-- Additive group homomorphism $\sigma_t : (R, +) \to+ (W(R), +_W)$. -/
noncomputable def oppositeSeriesAddHom : R →+ BigWittVector R where
  toFun := oppositeSeries
  map_zero' := oppositeSeries_zero
  map_add' := oppositeSeries_add

/-- Ghost-component identity $b_n(\sigma_t(x)) = \psi^n(x)$ for every $n \ge 0$ and $x \in R$. -/
@[simp, grind =]
theorem ghostComponent_oppositeSeries (n : ℕ) (x : R) :
    BigWittVector.ghostComponent n (oppositeSeries x) = adamsOp n x := by
  have hneg := BigWittVector.ghostComponent_neg n (oppositeSeries x)
  rw [BigWittVector.ghostComponent_def, BigWittVector.ghostSeries_def,
    series_neg_oppositeSeries, neg_neg] at hneg
  have hinv : (oppositeSeries x).series = signedLambdaSeries (-x) := by
    calc (oppositeSeries x).series
      _ = (signedLambdaSeries (-x) * signedLambdaSeries x) * (oppositeSeries x).series := by
            rw [← signedLambdaSeries_add, neg_add_cancel, signedLambdaSeries_zero, one_mul]
      _ = signedLambdaSeries (-x) * (signedLambdaSeries x * (oppositeSeries x).series) :=
            mul_assoc _ _ _
      _ = signedLambdaSeries (-x) := by
            rw [signedLambdaSeries_mul_series_oppositeSeries, mul_one]
  rw [hinv] at hneg
  rw [adamsOp_def, adamsSeries_def, ← signedLambdaSeries_neg x]
  apply neg_injective
  rw [← hneg, ← map_neg]
  congr 2
  ring

/-- Naturality of $\sigma_t$ under a $\lambda$-preserving ring homomorphism. -/
theorem map_oppositeSeries (f : R →+* S) (hf : ∀ (n : ℕ) (x : R), f (lambda n x) = lambda n (f x))
    (x : R) :
    BigWittVector.map f (oppositeSeries x) = oppositeSeries (f x) := by
  refine neg_injective (BigWittVector.ext ?_)
  rw [series_neg_oppositeSeries, ← map_neg, BigWittVector.series_map, series_neg_oppositeSeries]
  ext n
  simp [hf n x]

/-- Naturality of $\sigma^n$ under a $\lambda$-preserving ring homomorphism. -/
theorem map_oppositeOp (f : R →+* S) (hf : ∀ (n : ℕ) (x : R), f (lambda n x) = lambda n (f x))
    (n : ℕ) (x : R) :
    f (oppositeOp n x) = oppositeOp n (f x) := by
  rw [oppositeOp_def, ← BigWittVector.coeff_map, map_oppositeSeries f hf x, oppositeOp_def]

/-- Line-element formula: if $\lambda^k(x) = 0$ for all $k \ge 2$, then $\sigma_t(x) = [x]$ in
$W(R)$. -/
theorem oppositeSeries_eq_teichmuller_of_lambda_eq_zero {x : R}
    (hx : ∀ k : ℕ, 2 ≤ k → lambda k x = 0) :
    oppositeSeries x = BigWittVector.teichmuller x := by
  refine neg_injective (BigWittVector.ext ?_)
  rw [series_neg_oppositeSeries, BigWittVector.series_neg_teichmuller]
  ext n
  rcases n with _ | _ | m
  · simp
  · simp
  · rw [coeff_signedLambdaSeries, hx (m + 2) (by omega), mul_zero, map_sub,
      PowerSeries.coeff_one, ite_eq_right (by omega),
      show PowerSeries.C x * PowerSeries.X = PowerSeries.X * PowerSeries.C x by ring,
      PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_C, ite_eq_right (by omega), sub_zero]

/-- Line-element power formula: if $\lambda^k(x) = 0$ for all $k \ge 2$, then $\sigma^n(x) = x^n$
for all $n \ge 0$. -/
theorem oppositeOp_eq_pow_of_lambda_eq_zero {x : R}
    (hx : ∀ k : ℕ, 2 ≤ k → lambda k x = 0) (n : ℕ) :
    oppositeOp n x = x ^ n := by
  rw [oppositeOp_def, oppositeSeries_eq_teichmuller_of_lambda_eq_zero hx,
    BigWittVector.coeff_teichmuller]

end OppositeLambda

end PreLambdaRing

/-! ### 2. Knutson's Canonical $\Lambda$-Ring Structure on Big Witt Vectors -/

namespace BigWittVector

section BigWittLambda

private lemma noZeroSMulDivisors_nat_mvPolynomial' (σ : Type*) :
    NoZeroSMulDivisors ℕ (MvPolynomial σ ℤ) where
  eq_zero_or_eq_zero_of_smul_eq_zero {c P} h := by
    by_cases hc : c = 0
    · exact Or.inl hc
    · refine Or.inr ?_
      rw [nsmul_eq_mul, ← MvPolynomial.C_eq_natCast, mul_eq_zero] at h
      exact h.resolve_left (MvPolynomial.C_eq_zero.not.mpr (Nat.cast_ne_zero.mpr hc))

attribute [local instance] noZeroSMulDivisors_nat_mvPolynomial'

private lemma coeff_prod_one_sub_C_mul_X' {ι R : Type*} [CommRing R] (s : Finset ι)
    (f : ι → R) (k : ℕ) :
    PowerSeries.coeff k (∏ i ∈ s, (1 - PowerSeries.C (f i) * PowerSeries.X)) =
      (-1 : R) ^ k * ∑ t ∈ s.powersetCard k, ∏ i ∈ t, f i := by
  classical
  induction s using Finset.induction_on generalizing k with
  | empty =>
    rcases k with _ | m
    · simp
    · rw [Finset.prod_empty, PowerSeries.coeff_one, ite_eq_right (Nat.succ_ne_zero m),
        Finset.powersetCard_eq_empty.mpr (by simp), Finset.sum_empty, mul_zero]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    rcases k with _ | m
    · rw [PowerSeries.coeff_zero_eq_constantCoeff, map_mul, map_sub, map_one, map_mul,
        PowerSeries.constantCoeff_X, mul_zero, sub_zero, one_mul,
        ← PowerSeries.coeff_zero_eq_constantCoeff_apply, ih 0]
      simp
    · set Q := ∏ i ∈ s, (1 - PowerSeries.C (f i) * PowerSeries.X)
      have hmul : (1 - PowerSeries.C (f a) * PowerSeries.X) * Q =
          Q - PowerSeries.X * (PowerSeries.C (f a) * Q) := by ring
      rw [hmul, map_sub, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_C_mul, ih (m + 1), ih m,
        Finset.powersetCard_succ_insert ha,
        Finset.sum_union (Finset.disjoint_left.mpr fun t ht1 ht2 ↦ by
          rcases Finset.mem_image.mp ht2 with ⟨u, _, rfl⟩
          exact ha ((Finset.mem_powersetCard.mp ht1).1 (Finset.mem_insert_self a u))),
        Finset.sum_image (fun u₁ hu₁ u₂ hu₂ heq ↦ by
          have ha1 : a ∉ u₁ := fun h ↦ ha ((Finset.mem_powersetCard.mp hu₁).1 h)
          have ha2 : a ∉ u₂ := fun h ↦ ha ((Finset.mem_powersetCard.mp hu₂).1 h)
          simpa [Finset.erase_insert ha1, Finset.erase_insert ha2] using
            congrArg (Finset.erase · a) heq)]
      have hprod :
          ∑ u ∈ s.powersetCard m, ∏ i ∈ insert a u, f i =
          f a * ∑ u ∈ s.powersetCard m, ∏ i ∈ u, f i := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun u hu ↦
          Finset.prod_insert fun h ↦ ha ((Finset.mem_powersetCard.mp hu).1 h)
      rw [hprod, pow_succ]; ring

private lemma poly_coeff_prod_one_add_C_mul_X {ι R : Type*} [CommRing R] (s : Finset ι)
    (f : ι → R) (k : ℕ) :
    (∏ i ∈ s, (Polynomial.C 1 + Polynomial.C (f i) * Polynomial.X)).coeff k =
      ∑ t ∈ s.powersetCard k, ∏ i ∈ t, f i := by
  classical
  induction s using Finset.induction_on generalizing k with
  | empty =>
    rcases k with _ | m
    · simp
    · rw [Finset.prod_empty, Polynomial.coeff_one, ite_eq_right (Nat.succ_ne_zero m),
        Finset.powersetCard_eq_empty.mpr (by simp), Finset.sum_empty]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    rcases k with _ | m
    · rw [Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_mul, Polynomial.eval_prod]
      simp
    · set Q := ∏ i ∈ s, (Polynomial.C 1 + Polynomial.C (f i) * Polynomial.X)
      have hmul : (Polynomial.C 1 + Polynomial.C (f a) * Polynomial.X) * Q =
          Q + Polynomial.C (f a) * (Polynomial.X * Q) := by
        rw [map_one]; ring
      rw [hmul, Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_mul,
        ih (m + 1), ih m, Finset.powersetCard_succ_insert ha,
        Finset.sum_union (Finset.disjoint_left.mpr fun t ht1 ht2 ↦ by
          rcases Finset.mem_image.mp ht2 with ⟨u, _, rfl⟩
          exact ha ((Finset.mem_powersetCard.mp ht1).1 (Finset.mem_insert_self a u))),
        Finset.sum_image (fun u₁ hu₁ u₂ hu₂ heq ↦ by
          have ha1 : a ∉ u₁ := fun h ↦ ha ((Finset.mem_powersetCard.mp hu₁).1 h)
          have ha2 : a ∉ u₂ := fun h ↦ ha ((Finset.mem_powersetCard.mp hu₂).1 h)
          simpa [Finset.erase_insert ha1, Finset.erase_insert ha2] using
            congrArg (Finset.erase · a) heq),
        Finset.mul_sum]
      congr 1
      exact Finset.sum_congr rfl fun u hu ↦
        (Finset.prod_insert fun h ↦ ha ((Finset.mem_powersetCard.mp hu).1 h)).symm

private abbrev SymSubringL (N : ℕ) (R : Type*) [CommRing R] :=
  MvPolynomial.symmetricSubalgebra (Fin N) R

private noncomputable def evalSymL {A R : Type*} [CommRing A] [CommRing R] (N : ℕ)
    (g : R →+* A) (P : BigWittVector A) : SymSubringL N R →+* A :=
  (MvPolynomial.eval₂Hom g (fun i : Fin N ↦ (-1 : A) ^ (i.val + 1) * coeff (i.val + 1) (-P))).comp
    (MvPolynomial.esymmAlgEquiv (Fin N) R (Fintype.card_fin N)).symm.toAlgHom.toRingHom

private lemma evalSymL_esymm {A R : Type*} [CommRing A] [CommRing R] (N : ℕ) (g : R →+* A)
    (P : BigWittVector A) {k : ℕ} (hk1 : 1 ≤ k) (hkN : k ≤ N) :
    evalSymL N g P ⟨MvPolynomial.esymm (Fin N) R k, MvPolynomial.esymm_isSymmetric (Fin N) R k⟩ =
      (-1 : A) ^ k * coeff k (-P) := by
  let i : Fin N := ⟨k - 1, by omega⟩
  have hi : i.val + 1 = k := by dsimp [i]; omega
  have heq : (⟨MvPolynomial.esymm (Fin N) R k, MvPolynomial.esymm_isSymmetric (Fin N) R k⟩ :
      SymSubringL N R) =
      ⟨MvPolynomial.esymm (Fin N) R (i.val + 1),
        MvPolynomial.esymm_isSymmetric (Fin N) R (i.val + 1)⟩ := by ext; rw [hi]
  rw [heq, evalSymL, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
    AlgEquiv.coe_toAlgHom, MvPolynomial.esymmAlgEquiv_symm_apply, MvPolynomial.eval₂Hom_X', hi]

private lemma comp_evalSymL {A B R : Type*} [CommRing A] [CommRing B] [CommRing R]
    (f : A →+* B) (N : ℕ) (g : R →+* A) (P : BigWittVector A) :
    f.comp (evalSymL N g P) = evalSymL N (f.comp g) (map f P) := by
  refine RingHom.ext fun x ↦ ?_
  dsimp only [evalSymL, RingHom.comp_apply]
  set q := (MvPolynomial.esymmAlgEquiv (Fin N) R (Fintype.card_fin N)).symm x
  have hhom : f.comp (MvPolynomial.eval₂Hom g
      (fun i : Fin N ↦ (-1 : A) ^ (i.val + 1) * coeff (i.val + 1) (-P))) =
    MvPolynomial.eval₂Hom (f.comp g)
      (fun i : Fin N ↦ (-1 : B) ^ (i.val + 1) * coeff (i.val + 1) (-map f P)) := by
    refine MvPolynomial.ringHom_ext (fun r ↦ by simp) (fun i ↦ ?_)
    dsimp only [RingHom.comp_apply]
    rw [MvPolynomial.eval₂Hom_X', MvPolynomial.eval₂Hom_X', map_mul, map_pow, map_neg, map_one,
      ← coeff_map f, ← map_neg]
  exact RingHom.congr_fun hhom q

private noncomputable def univWittL : BigWittVector (MvPolynomial ℕ ℤ) where
  series := PowerSeries.mk fun n ↦ if n = 0 then 1 else MvPolynomial.X (n - 1)
  constantCoeff_series := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_mk, ite_eq_left rfl]

private lemma coeff_univWittL_pos {n : ℕ} (hn : 1 ≤ n) :
    coeff n univWittL = MvPolynomial.X (n - 1) := by
  rw [coeff_def, univWittL, PowerSeries.coeff_mk, ite_eq_right (by omega)]

private noncomputable def evalUnivWittL {A : Type*} [CommRing A] (P : BigWittVector A) :
    MvPolynomial ℕ ℤ →+* A :=
  (MvPolynomial.aeval fun m : ℕ ↦ coeff (m + 1) P).toRingHom

private lemma map_evalUnivWittL {A : Type*} [CommRing A] (P : BigWittVector A) :
    map (evalUnivWittL P) univWittL = P :=
  ext_coeff_pos fun n hn ↦ by
    rw [coeff_map, coeff_univWittL_pos hn, evalUnivWittL, AlgHom.toRingHom_eq_coe,
      RingHom.coe_coe, MvPolynomial.aeval_X, Nat.sub_add_cancel hn]

private noncomputable def univWittPairL (i : Fin 2) :
    BigWittVector (MvPolynomial (Fin 2 × ℕ) ℤ) :=
  map (MvPolynomial.rename fun m ↦ (i, m)).toRingHom univWittL

private noncomputable def evalUnivWittPairL {A : Type*} [CommRing A] (P Q : BigWittVector A) :
    MvPolynomial (Fin 2 × ℕ) ℤ →+* A :=
  (MvPolynomial.aeval fun x : Fin 2 × ℕ ↦
    (![coeff (x.2 + 1) P, coeff (x.2 + 1) Q] : Fin 2 → A) x.1).toRingHom

private lemma map_evalUnivWittPairL {A : Type*} [CommRing A] (P Q : BigWittVector A) :
    map (evalUnivWittPairL P Q) (univWittPairL 0) = P ∧
    map (evalUnivWittPairL P Q) (univWittPairL 1) = Q := by
  refine ⟨?_, ?_⟩ <;>
  · refine ext_coeff_pos fun n hn ↦ ?_
    rw [univWittPairL, coeff_map, coeff_map, coeff_univWittL_pos hn]
    simp [evalUnivWittPairL, Nat.sub_add_cancel hn]

private noncomputable def liftSymL {N : ℕ} {R : Type*} [CommRing R]
    (Q : BigWittVector (MvPolynomial (Fin N) R))
    (hQ : ∀ σ : Equiv.Perm (Fin N), map (MvPolynomial.rename σ).toRingHom Q = Q) :
    BigWittVector (SymSubringL N R) where
  series := PowerSeries.mk fun n ↦ ⟨coeff n Q, fun σ ↦ by
    have hc := congrArg (coeff n) (hQ σ); rwa [coeff_map] at hc⟩
  constantCoeff_series := by
    apply Subtype.ext
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_mk]
    exact coeff_zero Q

private lemma map_val_liftSymL {N : ℕ} {R : Type*} [CommRing R]
    (Q : BigWittVector (MvPolynomial (Fin N) R))
    (hQ : ∀ σ : Equiv.Perm (Fin N), map (MvPolynomial.rename σ).toRingHom Q = Q) :
    map (SymSubringL N R).val.toRingHom (liftSymL Q hQ) = Q :=
  ext_coeff fun n ↦ by
    rw [coeff_map, coeff_def, liftSymL, PowerSeries.coeff_mk]
    rfl

private noncomputable def univRootSumL (N : ℕ) (R : Type*) [CommRing R] :
    BigWittVector (MvPolynomial (Fin N) R) :=
  ∑ i : Fin N, teichmuller (MvPolynomial.X i)

private lemma coeff_neg_univRootSumL (N : ℕ) (R : Type*) [CommRing R] (k : ℕ) :
    coeff k (-univRootSumL N R) = (-1 : MvPolynomial (Fin N) R) ^ k *
      MvPolynomial.esymm (Fin N) R k := by
  have hneg : (-univRootSumL N R).series =
      ∏ i : Fin N, (1 - PowerSeries.C (MvPolynomial.X i) * PowerSeries.X) := by
    rw [univRootSumL, ← Finset.sum_neg_distrib, series_sum]
    exact Finset.prod_congr rfl fun i _ ↦ series_neg_teichmuller (MvPolynomial.X i)
  rw [coeff_def, hneg, coeff_prod_one_sub_C_mul_X']; rfl

private lemma perm_fixed_univRootSumL (N : ℕ) (R : Type*) [CommRing R]
    (σ : Equiv.Perm (Fin N)) :
    map (MvPolynomial.rename σ).toRingHom (univRootSumL N R) = univRootSumL N R := by
  rw [univRootSumL, map_sum]
  simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_teichmuller, MvPolynomial.rename_X]
  exact Equiv.sum_comp σ fun i ↦ teichmuller (MvPolynomial.X i)

private noncomputable def symRootSumL (N : ℕ) (R : Type*) [CommRing R] :
    BigWittVector (SymSubringL N R) :=
  liftSymL (univRootSumL N R) (perm_fixed_univRootSumL N R)

private lemma coeff_map_evalSymL_symRootSumL {A R : Type*} [CommRing A] [CommRing R]
    (N : ℕ) (g : R →+* A) (P : BigWittVector A) :
    ∀ k ≤ N, coeff k (map (evalSymL N g P) (symRootSumL N R)) = coeff k P := by
  suffices hneg : ∀ k ≤ N,
      coeff k (-(map (evalSymL N g P) (symRootSumL N R))) = coeff k (-P) by
    intro k hk; simpa only [neg_neg] using coeff_neg_eq_of_coeff_eq_le hneg k hk
  intro k hk
  rcases k with _ | m
  · simp
  · rw [← map_neg, coeff_map]
    have hval : (coeff (m + 1) (-symRootSumL N R)).val =
        (-1 : MvPolynomial (Fin N) R) ^ (m + 1) * MvPolynomial.esymm (Fin N) R (m + 1) := by
      have hm := congrArg (coeff (m + 1) ∘ Neg.neg)
        (map_val_liftSymL (univRootSumL N R) (perm_fixed_univRootSumL N R))
      dsimp only [Function.comp_apply] at hm
      rw [← map_neg, coeff_map] at hm
      exact hm.trans (coeff_neg_univRootSumL N R (m + 1))
    have hsub : coeff (m + 1) (-symRootSumL N R) =
        (-1 : SymSubringL N R) ^ (m + 1) *
          ⟨MvPolynomial.esymm (Fin N) R (m + 1),
            MvPolynomial.esymm_isSymmetric (Fin N) R (m + 1)⟩ := Subtype.ext hval
    rw [hsub, map_mul, map_pow, map_neg, map_one, evalSymL_esymm N g P (Nat.succ_pos m) hk,
      ← mul_assoc, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_mul]

private noncomputable def univLambdaPolyRaw (N : ℕ) :
    Polynomial (BigWittVector (MvPolynomial (Fin N) ℤ)) :=
  ∏ i : Fin N, (Polynomial.C 1 + Polynomial.C (teichmuller (MvPolynomial.X i)) * Polynomial.X)

private lemma perm_fixed_univLambdaCoeffRaw (N n : ℕ) (σ : Equiv.Perm (Fin N)) :
    map (MvPolynomial.rename σ).toRingHom ((univLambdaPolyRaw N).coeff n) =
      (univLambdaPolyRaw N).coeff n := by
  have hpoly : (univLambdaPolyRaw N).map (map (MvPolynomial.rename σ).toRingHom) =
      univLambdaPolyRaw N := by
    rw [univLambdaPolyRaw, Polynomial.map_prod]
    have hterm :
        ∏ i : Fin N,
          Polynomial.map (map (MvPolynomial.rename (R := ℤ) σ).toRingHom)
            (Polynomial.C 1 + Polynomial.C (teichmuller (MvPolynomial.X i)) * Polynomial.X) =
        ∏ i : Fin N,
          (Polynomial.C 1 +
            Polynomial.C (teichmuller (MvPolynomial.X (σ i))) * Polynomial.X) := by
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_one, Polynomial.map_C,
        Polynomial.map_X, map_one, map_teichmuller, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
        MvPolynomial.rename_X (R := ℤ)]
    rw [hterm]
    exact Equiv.prod_comp σ fun i : Fin N ↦
      Polynomial.C 1 + Polynomial.C (teichmuller (MvPolynomial.X i)) * Polynomial.X
  rw [← Polynomial.coeff_map, hpoly]

private noncomputable def symUnivLambda (N n : ℕ) : BigWittVector (SymSubringL N ℤ) :=
  liftSymL ((univLambdaPolyRaw N).coeff n) (perm_fixed_univLambdaCoeffRaw N n)

private lemma ghostComponent_symUnivLambda {N n r : ℕ} (hr : 1 ≤ r) :
    ghostComponent r (symUnivLambda N n) =
      (-1 : SymSubringL N ℤ) ^ n * coeff n (-frobenius r hr (symRootSumL N ℤ)) := by
  have hval := congrArg (ghostComponent r)
    (map_val_liftSymL ((univLambdaPolyRaw N).coeff n) (perm_fixed_univLambdaCoeffRaw N n))
  rw [ghostComponent_map] at hval
  have hfr : (SymSubringL N ℤ).val.toRingHom (coeff n (-frobenius r hr (symRootSumL N ℤ))) =
      coeff n (-frobenius r hr (univRootSumL N ℤ)) := by
    rw [← coeff_map, map_neg, map_frobenius, symRootSumL, map_val_liftSymL]
  apply Subtype.ext
  change (SymSubringL N ℤ).val.toRingHom (ghostComponent r (symUnivLambda N n)) =
    (SymSubringL N ℤ).val.toRingHom
      ((-1 : SymSubringL N ℤ) ^ n * coeff n (-frobenius r hr (symRootSumL N ℤ)))
  rw [symUnivLambda, hval, map_mul, map_pow, map_neg, map_one, hfr]
  have hgh : ghostComponent r ((univLambdaPolyRaw N).coeff n) =
      ((univLambdaPolyRaw N).map (ghostRingHom r hr)).coeff n := by
    rw [Polynomial.coeff_map, ghostRingHom_apply]
  have hmap : (univLambdaPolyRaw N).map (ghostRingHom r hr) =
      ∏ i : Fin N, (Polynomial.C 1 +
        Polynomial.C ((MvPolynomial.X i : MvPolynomial (Fin N) ℤ) ^ r) * Polynomial.X) := by
    rw [univLambdaPolyRaw, Polynomial.map_prod]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    simp [ghostComponent_teichmuller _ hr]
  rw [hgh, hmap, poly_coeff_prod_one_add_C_mul_X]
  have hfrob : frobenius r hr (univRootSumL N ℤ) =
      ∑ i : Fin N, teichmuller ((MvPolynomial.X i : MvPolynomial (Fin N) ℤ) ^ r) := by
    rw [univRootSumL, map_sum]
    exact Finset.sum_congr rfl fun i _ ↦ frobenius_teichmuller r hr _
  have hneg : (-frobenius r hr (univRootSumL N ℤ)).series =
      ∏ i : Fin N, (1 - PowerSeries.C ((MvPolynomial.X i : MvPolynomial (Fin N) ℤ) ^ r) *
        PowerSeries.X) := by
    rw [hfrob, ← Finset.sum_neg_distrib, series_sum]
    exact Finset.prod_congr rfl fun i _ ↦ series_neg_teichmuller _
  rw [coeff_def, hneg, coeff_prod_one_sub_C_mul_X', ← mul_assoc, ← mul_pow, neg_one_mul,
    neg_neg, one_pow, one_mul]

private lemma ghostComponent_evalSymL_symUnivLambda {A : Type*} [CommRing A] {N n r : ℕ}
    (hr1 : 1 ≤ r) (hrn : r * n ≤ N) (P : BigWittVector A) :
    ghostComponent r (map (evalSymL N (Int.castRingHom A) P) (symUnivLambda N n)) =
      (-1 : A) ^ n * coeff n (-frobenius r hr1 P) := by
  have huniv :
      ghostComponent r (map (evalSymL N (Int.castRingHom (MvPolynomial ℕ ℤ)) univWittL)
        (symUnivLambda N n)) =
      (-1 : MvPolynomial ℕ ℤ) ^ n * coeff n (-frobenius r hr1 univWittL) := by
    rw [ghostComponent_map, ghostComponent_symUnivLambda (N := N) (n := n) hr1,
      map_mul, map_pow, map_neg, map_one, ← coeff_map, map_neg, map_frobenius]
    congr 1
    refine coeff_eq_of_ghostComponent_eq_le (A := MvPolynomial ℕ ℤ) (N := n)
      (fun m _ hmn ↦ ?_) n le_rfl
    rw [ghostComponent_neg, ghostComponent_neg, ghostComponent_frobenius,
      ghostComponent_frobenius, ghostComponent_map]
    have hmnr : m * r ≤ N := by
      calc m * r ≤ n * r := Nat.mul_le_mul_right r hmn
        _ = r * n := mul_comm n r
        _ ≤ N := hrn
    have htr : ∀ k ≤ m * r,
        coeff k (map (evalSymL N (Int.castRingHom (MvPolynomial ℕ ℤ)) univWittL)
          (symRootSumL N ℤ)) = coeff k univWittL := fun k hk ↦
      coeff_map_evalSymL_symRootSumL N (Int.castRingHom (MvPolynomial ℕ ℤ)) univWittL
        k (hk.trans hmnr)
    rw [← ghostComponent_map, ghostComponent_eq_of_coeff_eq_le htr (m * r) le_rfl]
  have h := congrArg (evalUnivWittL P) huniv
  have hcomp :
      (evalUnivWittL P).comp (evalSymL N (Int.castRingHom (MvPolynomial ℕ ℤ)) univWittL) =
        evalSymL N (Int.castRingHom A) P := by
    rw [comp_evalSymL, map_evalUnivWittL]
    congr 1; ext m; simp
  rwa [← ghostComponent_map, map_map, hcomp, map_mul, map_pow, map_neg, map_one,
    ← coeff_map, map_neg, map_frobenius, map_evalUnivWittL] at h

private lemma coeff_evalSymL_symUnivLambda_eq {A : Type*} [CommRing A] {k n N : ℕ}
    (hN : max 1 (k * n) ≤ N) (P : BigWittVector A) :
    coeff k (map (evalSymL N (Int.castRingHom A) P) (symUnivLambda N n)) =
      coeff k (map (evalSymL (max 1 (k * n)) (Int.castRingHom A) P)
        (symUnivLambda (max 1 (k * n)) n)) := by
  have huniv :
      coeff k (map (evalSymL N (Int.castRingHom (MvPolynomial ℕ ℤ)) univWittL)
        (symUnivLambda N n)) =
      coeff k (map (evalSymL (max 1 (k * n)) (Int.castRingHom (MvPolynomial ℕ ℤ)) univWittL)
        (symUnivLambda (max 1 (k * n)) n)) := by
    refine coeff_eq_of_ghostComponent_eq_le (N := k) (fun r hr1 hrk ↦ ?_) k le_rfl
    have hrn0 : r * n ≤ max 1 (k * n) :=
      (Nat.mul_le_mul_right n hrk).trans (le_max_right 1 (k * n))
    rw [ghostComponent_evalSymL_symUnivLambda hr1 (hrn0.trans hN) univWittL,
      ghostComponent_evalSymL_symUnivLambda hr1 hrn0 univWittL]
  have h := congrArg (evalUnivWittL P) huniv
  have hcomp : ∀ M : ℕ,
      (evalUnivWittL P).comp (evalSymL M (Int.castRingHom (MvPolynomial ℕ ℤ)) univWittL) =
        evalSymL M (Int.castRingHom A) P := fun M ↦ by
    rw [comp_evalSymL, map_evalUnivWittL]
    congr 1; ext m; simp
  rwa [← coeff_map, ← coeff_map, map_map, map_map, hcomp N, hcomp (max 1 (k * n))] at h

/-- Knutson's $n$-th universal exterior-power operation $\boldsymbol{\lambda}^n : W(A) \to W(A)$
($n \ge 0$) on Big Witt vectors. -/
noncomputable def lambdaOp {A : Type*} [CommRing A] (n : ℕ) (P : BigWittVector A) :
    BigWittVector A where
  series := PowerSeries.mk fun k ↦
    coeff k (map (evalSymL (max 1 (k * n)) (Int.castRingHom A) P)
      (symUnivLambda (max 1 (k * n)) n))
  constantCoeff_series := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_mk, coeff_zero]

private lemma coeff_lambdaOp {A : Type*} [CommRing A] (n k : ℕ) (P : BigWittVector A) :
    coeff k (lambdaOp n P) =
      coeff k (map (evalSymL (max 1 (k * n)) (Int.castRingHom A) P)
        (symUnivLambda (max 1 (k * n)) n)) := by
  rw [coeff_def, lambdaOp, PowerSeries.coeff_mk]

/-- Ghost-component formula for Knutson's $\boldsymbol{\lambda}^n$ on $W(A)$:
$b_r(\boldsymbol{\lambda}^n(P)) = (-1)^n [t^n](-_W F_r(P))(t)$ for all $r \ge 1$. -/
theorem ghostComponent_lambdaOp {A : Type*} [CommRing A] {r : ℕ} (hr : 1 ≤ r) (n : ℕ)
    (P : BigWittVector A) :
    ghostComponent r (lambdaOp n P) = (-1 : A) ^ n * coeff n (-frobenius r hr P) := by
  have htrunc : ∀ k ≤ r,
      coeff k (lambdaOp n P) =
        coeff k (map (evalSymL (max 1 (r * n)) (Int.castRingHom A) P)
          (symUnivLambda (max 1 (r * n)) n)) := fun k hk ↦ by
    rw [coeff_lambdaOp,
      coeff_evalSymL_symUnivLambda_eq
        (max_le_max le_rfl (Nat.mul_le_mul_right n hk)) P]
  rw [ghostComponent_eq_of_coeff_eq_le htrunc r le_rfl]
  exact ghostComponent_evalSymL_symUnivLambda hr (le_max_right 1 (r * n)) P

/-- Naturality of Knutson's $\boldsymbol{\lambda}^n$ under ring homomorphisms:
`map f (lambdaOp n P) = lambdaOp n (map f P)`. -/
theorem map_lambdaOp {A B : Type*} [CommRing A] [CommRing B] (f : A →+* B) (n : ℕ)
    (P : BigWittVector A) :
    map f (lambdaOp n P) = lambdaOp n (map f P) := by
  refine ext_coeff fun k ↦ ?_
  rw [coeff_map, coeff_lambdaOp, coeff_lambdaOp, ← coeff_map, map_map, comp_evalSymL]
  have hcast : f.comp (Int.castRingHom A) = Int.castRingHom B := by ext m; simp
  rw [hcast]

/-- Knutson's canonical `PreLambdaRing` structure on `BigWittVector A` for any commutative ring
$A$. -/
noncomputable instance instPreLambdaRing {A : Type*} [CommRing A] :
    PreLambdaRing (BigWittVector A) where
  lambda := lambdaOp
  lambda_zero P := by
    have hu : lambdaOp 0 univWittL = 1 :=
      ext_of_ghostComponent fun r hr ↦ by
        rw [ghostComponent_lambdaOp hr, pow_zero, one_mul, coeff_zero, ghostComponent_one_right hr]
    have h := congrArg (map (evalUnivWittL P)) hu
    rwa [map_lambdaOp, map_evalUnivWittL, map_one] at h
  lambda_one P := by
    have hu : lambdaOp 1 univWittL = univWittL :=
      ext_of_ghostComponent fun r hr ↦ by
        rw [ghostComponent_lambdaOp hr, pow_one, coeff_one_neg, neg_mul, one_mul, neg_neg,
          ← ghostComponent_one, ghostComponent_frobenius, one_mul]
    have h := congrArg (map (evalUnivWittL P)) hu
    rwa [map_lambdaOp, map_evalUnivWittL] at h
  lambda_add n P Q := by
    have hu : lambdaOp n (univWittPairL 0 + univWittPairL 1) =
        ∑ p ∈ Finset.antidiagonal n,
          lambdaOp p.1 (univWittPairL 0) * lambdaOp p.2 (univWittPairL 1) := by
      refine ext_of_ghostComponent fun r hr ↦ ?_
      rw [ghostComponent_lambdaOp hr, coeff_def, map_add, neg_add, series_add,
        PowerSeries.coeff_mul, Finset.mul_sum, ghostComponent_sum]
      refine Finset.sum_congr rfl fun p hp ↦ ?_
      rw [ghostComponent_mul, ghostComponent_lambdaOp hr, ghostComponent_lambdaOp hr,
        coeff_def, coeff_def, ← Finset.mem_antidiagonal.mp hp, pow_add]
      ring
    obtain ⟨h0, h1⟩ := map_evalUnivWittPairL P Q
    have h := congrArg (map (evalUnivWittPairL P Q)) hu
    rw [map_lambdaOp, map_add, h0, h1, map_sum] at h
    refine h.trans (Finset.sum_congr rfl fun p _ ↦ ?_)
    rw [map_mul, map_lambdaOp, map_lambdaOp, h0, h1]

/-- Ghost-component formula for `PreLambdaRing.lambda` on `BigWittVector A`. -/
@[simp, grind =]
theorem ghostComponent_lambda {A : Type*} [CommRing A] {r : ℕ} (hr : 1 ≤ r) (n : ℕ)
    (P : BigWittVector A) :
    ghostComponent r (PreLambdaRing.lambda n P) = (-1 : A) ^ n * coeff n (-frobenius r hr P) :=
  ghostComponent_lambdaOp hr n P

/-- Naturality of `PreLambdaRing.lambda` on `BigWittVector A`. -/
@[simp, grind =]
theorem map_lambda {A B : Type*} [CommRing A] [CommRing B] (f : A →+* B) (n : ℕ)
    (P : BigWittVector A) :
    map f (PreLambdaRing.lambda n P) = PreLambdaRing.lambda n (map f P) :=
  map_lambdaOp f n P

/-- On `BigWittVector A`, Knutson's $m$-th Adams operation coincides with the $m$-th big Witt
Frobenius endomorphism $F_m$ for every $m \ge 1$. -/
@[simp, grind =]
theorem adamsOp_eq_frobenius {A : Type*} [CommRing A] {m : ℕ} (hm : 1 ≤ m)
    (P : BigWittVector A) :
    PreLambdaRing.adamsOp m P = frobenius m hm P := by
  have hu : PreLambdaRing.adamsOp m univWittL = frobenius m hm univWittL := by
    refine ext_of_ghostComponent fun r hr ↦ ?_
    have hgh_neg_one_pow : ∀ k : ℕ,
        ghostComponent r ((-1 : BigWittVector (MvPolynomial ℕ ℤ)) ^ k) =
          (-1 : MvPolynomial ℕ ℤ) ^ k := by
      intro k
      induction k with
      | zero => rw [pow_zero, pow_zero, ghostComponent_one_right hr]
      | succ k ih =>
        rw [pow_succ, pow_succ, ghostComponent_mul, ih, ghostComponent_neg,
          ghostComponent_one_right hr]
    have hsig :
        PowerSeries.map (ghostRingHom r hr) (PreLambdaRing.signedLambdaSeries univWittL) =
          (-frobenius r hr univWittL).series := by
      ext n
      rw [PowerSeries.coeff_map, PreLambdaRing.coeff_signedLambdaSeries, ghostRingHom_apply,
        ghostComponent_mul, hgh_neg_one_pow,
        ghostComponent_lambda hr, ← mul_assoc, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_mul,
        coeff_def]
    have hinv :
        PowerSeries.map (ghostRingHom r hr) (PreLambdaRing.oppositeSeries univWittL).series =
          (frobenius r hr univWittL).series := by
      have hmul1 :
          (-frobenius r hr univWittL).series *
            PowerSeries.map (ghostRingHom r hr) (PreLambdaRing.oppositeSeries univWittL).series =
          1 := by
        rw [← hsig, ← map_mul, PreLambdaRing.signedLambdaSeries_mul_series_oppositeSeries, map_one]
      have hnegf := series_neg_eq_of_mul_eq_one (P := -frobenius r hr univWittL) hmul1
      rw [neg_neg] at hnegf
      exact hnegf.symm
    have hderiv :
        PowerSeries.map (ghostRingHom r hr)
            (PowerSeries.derivative (PreLambdaRing.signedLambdaSeries univWittL)) =
          PowerSeries.derivative (-frobenius r hr univWittL).series := by
      rw [← hsig]
      ext n
      rw [PowerSeries.coeff_map, PowerSeries.coeff_derivative, PowerSeries.coeff_derivative,
        PowerSeries.coeff_map, map_mul, map_add, map_natCast, map_one]
    have huniv_inv :
        Units.val (PreLambdaRing.signedLambdaUnits univWittL)⁻¹ =
          (PreLambdaRing.oppositeSeries univWittL).series := by
      have h1 :
          Units.val (PreLambdaRing.signedLambdaUnits univWittL)⁻¹ *
            PreLambdaRing.signedLambdaSeries univWittL = 1 := by
        rw [← PreLambdaRing.val_signedLambdaUnits univWittL, ← Units.val_mul,
          inv_mul_cancel, Units.val_one]
      rw [← one_mul (Units.val (PreLambdaRing.signedLambdaUnits univWittL)⁻¹),
        ← PreLambdaRing.signedLambdaSeries_mul_series_oppositeSeries univWittL]
      calc (PreLambdaRing.signedLambdaSeries univWittL *
              (PreLambdaRing.oppositeSeries univWittL).series) *
            Units.val (PreLambdaRing.signedLambdaUnits univWittL)⁻¹
        _ = (Units.val (PreLambdaRing.signedLambdaUnits univWittL)⁻¹ *
              PreLambdaRing.signedLambdaSeries univWittL) *
              (PreLambdaRing.oppositeSeries univWittL).series := by ring
        _ = (PreLambdaRing.oppositeSeries univWittL).series := by rw [h1, one_mul]
    have had :
        ghostComponent r (PreLambdaRing.adamsOp m univWittL) =
          ghostComponent m (frobenius r hr univWittL) := by
      rw [PreLambdaRing.adamsOp_def, PreLambdaRing.adamsSeries_def, huniv_inv]
      have hneg_assoc :
          -PowerSeries.X * PowerSeries.derivative (PreLambdaRing.signedLambdaSeries univWittL) *
            (PreLambdaRing.oppositeSeries univWittL).series =
          -(PowerSeries.X * PowerSeries.derivative (PreLambdaRing.signedLambdaSeries univWittL) *
            (PreLambdaRing.oppositeSeries univWittL).series) := by ring
      have hmap :
          ghostComponent r
              (PowerSeries.coeff m
                (-(PowerSeries.X *
                    PowerSeries.derivative (PreLambdaRing.signedLambdaSeries univWittL) *
                  (PreLambdaRing.oppositeSeries univWittL).series))) =
            PowerSeries.coeff m
              (PowerSeries.map (ghostRingHom r hr)
                (-(PowerSeries.X *
                    PowerSeries.derivative (PreLambdaRing.signedLambdaSeries univWittL) *
                  (PreLambdaRing.oppositeSeries univWittL).series))) := by
        rw [PowerSeries.coeff_map, ghostRingHom_apply]
      rw [hneg_assoc, hmap, map_neg, map_mul, map_mul, PowerSeries.map_X, hderiv, hinv]
      apply neg_injective
      rw [map_neg, neg_neg, ← ghostComponent_neg m (frobenius r hr univWittL),
        ghostComponent_def, ghostSeries_def, neg_neg]
    rw [had, ghostComponent_frobenius, ghostComponent_frobenius, mul_comm]
  have h := congrArg (map (evalUnivWittL P)) hu
  have hmap_ad := PreLambdaRing.map_adamsOp_of_map_lambda (map (evalUnivWittL P))
    (fun n Q ↦ map_lambda (evalUnivWittL P) n Q) m univWittL
  rwa [hmap_ad, map_frobenius, map_evalUnivWittL] at h

/-- Knutson's $\Lambda$-structure equips `BigWittVector A` with an `IsAdamsLambdaRing` structure
for every commutative ring $A$. -/
instance instIsAdamsLambdaRing {A : Type*} [CommRing A] :
    IsAdamsLambdaRing (BigWittVector A) where
  adamsOp_one_right hm := by simp only [adamsOp_eq_frobenius hm, map_one]
  adamsOp_mul hm P Q := by simp only [adamsOp_eq_frobenius hm, map_mul]
  adamsOp_comp hm hn P := by
    simp only [adamsOp_eq_frobenius hm, adamsOp_eq_frobenius hn,
      adamsOp_eq_frobenius (Nat.mul_pos hm hn), frobenius_frobenius]

/-- On Teichmüller elements $[a] \in W(A)$, Knutson's $\boldsymbol{\lambda}^n([a])$ vanishes
for all $n \ge 2$. -/
@[simp, grind =]
theorem lambda_teichmuller_of_two_le {A : Type*} [CommRing A] (a : A) {n : ℕ} (hn : 2 ≤ n) :
    PreLambdaRing.lambda n (teichmuller a) = 0 := by
  let R := MvPolynomial Unit ℤ
  have hu : PreLambdaRing.lambda n (teichmuller (MvPolynomial.X () : R)) = 0 := by
    refine ext_of_ghostComponent fun r hr ↦ ?_
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
    have hcoeff : coeff (m + 2) (-teichmuller ((MvPolynomial.X () : R) ^ r)) = 0 := by
      rw [coeff_def, series_neg_teichmuller, map_sub, PowerSeries.coeff_one,
        ite_eq_right (by omega),
        show PowerSeries.C ((MvPolynomial.X () : R) ^ r) * PowerSeries.X =
          PowerSeries.X * PowerSeries.C ((MvPolynomial.X () : R) ^ r) by ring,
        PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_C, ite_eq_right (by omega), sub_zero]
    rw [ghostComponent_lambda hr, frobenius_teichmuller, hcoeff, mul_zero,
      ghostComponent_zero_right r]
  let ev : R →+* A := MvPolynomial.eval₂Hom (Int.castRingHom A) fun _ : Unit ↦ a
  have h := congrArg (map ev) hu
  have hev : ev (MvPolynomial.X ()) = a := by
    change MvPolynomial.eval₂Hom (Int.castRingHom A) (fun _ : Unit ↦ a) (MvPolynomial.X ()) = a
    rw [MvPolynomial.eval₂Hom_X']
  rwa [map_lambda, map_teichmuller, map_zero, hev] at h

/-- For $n \ge 0$ and $a \in A$, Knutson's $n$-th opposite $\lambda$-operation on $[a]$ is
$\boldsymbol{\sigma}^n([a]) = [a^n]$. -/
@[simp, grind =]
theorem oppositeOp_teichmuller {A : Type*} [CommRing A] (n : ℕ) (a : A) :
    PreLambdaRing.oppositeOp n (teichmuller a) = teichmuller (a ^ n) := by
  rw [PreLambdaRing.oppositeOp_eq_pow_of_lambda_eq_zero
      (fun _k hk ↦ lambda_teichmuller_of_two_le a hk),
    teichmuller_pow]

/-- Double Teichmüller formula: in $W(W(A))$, Knutson's opposite $\lambda$-series on $[a]$ is
$\boldsymbol{\sigma}_u([a]) = [[a]]$. -/
@[simp, grind =]
theorem oppositeSeries_teichmuller {A : Type*} [CommRing A] (a : A) :
    PreLambdaRing.oppositeSeries (teichmuller a) = teichmuller (teichmuller a) :=
  PreLambdaRing.oppositeSeries_eq_teichmuller_of_lambda_eq_zero
    fun _k hk ↦ lambda_teichmuller_of_two_le a hk

end BigWittLambda

end BigWittVector

/-! ### 3. Special $\Lambda$-Rings and Wilkerson's Torsion-Free Criterion -/

/-- A pre-$\lambda$-ring $R$ is a **special $\lambda$-ring** (Grothendieck–Knutson) if its
opposite $\lambda$-series map $\sigma_t : R \to W(R)$ is a unital ring homomorphism commuting
with all $\lambda$-operations. -/
class IsSpecialLambdaRing (R : Type*) [CommRing R] [PreLambdaRing R] : Prop where
  /-- Unitality $\sigma_t(1) = 1_{W(R)} = [1]$. -/
  oppositeSeries_one : PreLambdaRing.oppositeSeries (1 : R) = 1
  /-- Multiplicativity $\sigma_t(x y) = \sigma_t(x) *_W \sigma_t(y)$. -/
  oppositeSeries_mul : ∀ x y : R,
    PreLambdaRing.oppositeSeries (x * y) =
      PreLambdaRing.oppositeSeries x * PreLambdaRing.oppositeSeries y
  /-- $\Lambda$-compatibility $\sigma_t(\lambda^n(x)) = \boldsymbol{\lambda}^n(\sigma_t(x))$. -/
  oppositeSeries_lambda : ∀ (n : ℕ) (x : R),
    PreLambdaRing.oppositeSeries (PreLambdaRing.lambda n x) =
      PreLambdaRing.lambda n (PreLambdaRing.oppositeSeries x)

namespace PreLambdaRing

open _root_.PreLambdaRing

section SpecialAPI

variable {R : Type*} [CommRing R] [PreLambdaRing R] [IsSpecialLambdaRing R]

@[simp, grind =]
theorem oppositeSeries_one : oppositeSeries (1 : R) = 1 :=
  IsSpecialLambdaRing.oppositeSeries_one

@[simp, grind =]
theorem oppositeSeries_mul (x y : R) :
    oppositeSeries (x * y) = oppositeSeries x * oppositeSeries y :=
  IsSpecialLambdaRing.oppositeSeries_mul x y

@[simp, grind =]
theorem oppositeSeries_lambda (n : ℕ) (x : R) :
    oppositeSeries (lambda n x) = lambda n (oppositeSeries x) :=
  IsSpecialLambdaRing.oppositeSeries_lambda n x

variable (R) in
/-- In a special $\lambda$-ring $R$, the opposite $\lambda$-series defines a unital ring
homomorphism $\sigma_t : R \to+* W(R)$. -/
noncomputable def oppositeRingHom : R →+* BigWittVector R where
  toFun := oppositeSeries
  map_one' := oppositeSeries_one
  map_mul' := oppositeSeries_mul
  map_zero' := oppositeSeries_zero
  map_add' := oppositeSeries_add

@[simp, grind =]
theorem oppositeRingHom_apply (x : R) : oppositeRingHom R x = oppositeSeries x := (rfl)

end SpecialAPI

end PreLambdaRing

namespace IsSpecialLambdaRing

variable {R : Type*} [CommRing R] [PreLambdaRing R] [IsSpecialLambdaRing R]

/-- In a special $\lambda$-ring, $\sigma_t$ commutes with all Adams operations:
$\sigma_t(\psi^n(x)) = \boldsymbol{\psi}^n(\sigma_t(x))$. -/
theorem oppositeSeries_adamsOp (n : ℕ) (x : R) :
    PreLambdaRing.oppositeSeries (PreLambdaRing.adamsOp n x) =
      PreLambdaRing.adamsOp n (PreLambdaRing.oppositeSeries x) :=
  PreLambdaRing.map_adamsOp_of_map_lambda (PreLambdaRing.oppositeRingHom R)
    (fun k y ↦ PreLambdaRing.oppositeSeries_lambda k y) n x

/-- In a special $\lambda$-ring, $\sigma_t$ commutes with all opposite $\lambda$-operations:
$\sigma_t(\sigma^n(x)) = \boldsymbol{\sigma}^n(\sigma_t(x))$. -/
theorem oppositeSeries_oppositeOp (n : ℕ) (x : R) :
    PreLambdaRing.oppositeSeries (PreLambdaRing.oppositeOp n x) =
      PreLambdaRing.oppositeOp n (PreLambdaRing.oppositeSeries x) :=
  PreLambdaRing.map_oppositeOp (PreLambdaRing.oppositeRingHom R)
    (fun k y ↦ PreLambdaRing.oppositeSeries_lambda k y) n x

/-- Every special $\lambda$-ring is an Adams $\lambda$-ring. -/
instance (priority := 100) toIsAdamsLambdaRing : IsAdamsLambdaRing R where
  adamsOp_one_right {m} hm := by
    rw [← PreLambdaRing.ghostComponent_oppositeSeries m,
      PreLambdaRing.oppositeSeries_one, BigWittVector.ghostComponent_one_right hm]
  adamsOp_mul {m} _ x y := by
    rw [← PreLambdaRing.ghostComponent_oppositeSeries m,
      PreLambdaRing.oppositeSeries_mul, BigWittVector.ghostComponent_mul,
      PreLambdaRing.ghostComponent_oppositeSeries m,
      PreLambdaRing.ghostComponent_oppositeSeries m]
  adamsOp_comp {m n} _ hn x := by
    rw [← PreLambdaRing.ghostComponent_oppositeSeries m, oppositeSeries_adamsOp,
      BigWittVector.adamsOp_eq_frobenius hn, BigWittVector.ghostComponent_frobenius,
      PreLambdaRing.ghostComponent_oppositeSeries (m * n)]

end IsSpecialLambdaRing

namespace IsAdamsLambdaRing

/-- **Wilkerson's torsion-free criterion**: every $\mathbb{N}$-torsion-free Adams $\lambda$-ring
is a special $\lambda$-ring. -/
theorem toIsSpecialLambdaRing_of_noZeroSMulDivisors (R : Type*) [CommRing R] [PreLambdaRing R]
    [IsAdamsLambdaRing R] [NoZeroSMulDivisors ℕ R] :
    IsSpecialLambdaRing R where
  oppositeSeries_one :=
    BigWittVector.ext_of_ghostComponent fun r hr ↦ by
      rw [PreLambdaRing.ghostComponent_oppositeSeries r,
        PreLambdaRing.adamsOp_one_right hr, BigWittVector.ghostComponent_one_right hr]
  oppositeSeries_mul x y :=
    BigWittVector.ext_of_ghostComponent fun r hr ↦ by
      rw [PreLambdaRing.ghostComponent_oppositeSeries r,
        PreLambdaRing.adamsOp_mul hr x y, BigWittVector.ghostComponent_mul,
        PreLambdaRing.ghostComponent_oppositeSeries r,
        PreLambdaRing.ghostComponent_oppositeSeries r]
  oppositeSeries_lambda n x := by
    have had_lam : ∀ (r : ℕ), 1 ≤ r → ∀ (m : ℕ) (y : R),
        PreLambdaRing.adamsOp r (PreLambdaRing.lambda m y) =
          PreLambdaRing.lambda m (PreLambdaRing.adamsOp r y) := by
      intro r hr m y
      induction m using Nat.strong_induction_on with
      | _ m ih =>
        rcases m with _ | k
        · simp [PreLambdaRing.adamsOp_one_right hr]
        · have h1 := congrArg (PreLambdaRing.adamsRingHom hr) (PreLambdaRing.adamsOp_succ_eq k y)
          have h2 := PreLambdaRing.adamsOp_succ_eq k (PreLambdaRing.adamsOp r y)
          rw [map_sub, map_mul, map_mul, map_pow, map_neg, map_one, map_natCast, map_sum,
            PreLambdaRing.adamsRingHom_apply, PreLambdaRing.adamsRingHom_apply,
            PreLambdaRing.adamsOp_comp hr (Nat.succ_pos k), mul_comm r (k + 1),
            ← PreLambdaRing.adamsOp_comp (Nat.succ_pos k) hr] at h1
          have hsum :
              ∑ j ∈ Finset.range k,
                PreLambdaRing.adamsRingHom hr
                  ((-1 : R) ^ (k - j) * PreLambdaRing.lambda (k - j) y *
                    PreLambdaRing.adamsOp (j + 1) y) =
              ∑ j ∈ Finset.range k,
                (-1 : R) ^ (k - j) * PreLambdaRing.lambda (k - j) (PreLambdaRing.adamsOp r y) *
                  PreLambdaRing.adamsOp (j + 1) (PreLambdaRing.adamsOp r y) := by
            refine Finset.sum_congr rfl fun j hj ↦ ?_
            have hjlt : j < k := Finset.mem_range.mp hj
            rw [map_mul, map_mul, map_pow, map_neg, map_one,
              PreLambdaRing.adamsRingHom_apply, PreLambdaRing.adamsRingHom_apply,
              ih (k - j) (by omega),
              PreLambdaRing.adamsOp_comp hr (Nat.succ_pos j), mul_comm r (j + 1),
              ← PreLambdaRing.adamsOp_comp (Nat.succ_pos j) hr]
          rw [hsum] at h1
          have heq :
              (-1 : R) ^ k * ((k + 1 : ℕ) : R) *
                (PreLambdaRing.adamsOp r (PreLambdaRing.lambda (k + 1) y) -
                  PreLambdaRing.lambda (k + 1) (PreLambdaRing.adamsOp r y)) = 0 := by
            rw [Nat.succ_eq_add_one] at h1
            linear_combination h2 - h1
          have hsign :
              ((k + 1 : ℕ) : R) *
                (PreLambdaRing.adamsOp r (PreLambdaRing.lambda (k + 1) y) -
                  PreLambdaRing.lambda (k + 1) (PreLambdaRing.adamsOp r y)) = 0 := by
            have hmul := congrArg (fun z : R ↦ (-1 : R) ^ k * z) heq
            rw [mul_zero, ← mul_assoc, ← mul_assoc, ← pow_add, ← two_mul, pow_mul,
              neg_one_sq, one_pow, one_mul] at hmul
            exact hmul
          rw [← nsmul_eq_mul] at hsign
          exact sub_eq_zero.mp ((smul_eq_zero.mp hsign).resolve_left (Nat.succ_ne_zero k))
    refine BigWittVector.ext_of_ghostComponent fun r hr ↦ ?_
    rw [PreLambdaRing.ghostComponent_oppositeSeries r, BigWittVector.ghostComponent_lambda hr,
      ← BigWittVector.adamsOp_eq_frobenius hr]
    have hopp :
        PreLambdaRing.adamsOp r (PreLambdaRing.oppositeSeries x) =
          PreLambdaRing.oppositeSeries (PreLambdaRing.adamsOp r x) :=
      BigWittVector.ext_of_ghostComponent fun m hm ↦ by
        rw [BigWittVector.adamsOp_eq_frobenius hr, BigWittVector.ghostComponent_frobenius,
          PreLambdaRing.ghostComponent_oppositeSeries (m * r),
          PreLambdaRing.ghostComponent_oppositeSeries m,
          PreLambdaRing.adamsOp_comp hm hr]
    rw [hopp, BigWittVector.coeff_def, PreLambdaRing.series_neg_oppositeSeries,
      PreLambdaRing.coeff_signedLambdaSeries, ← mul_assoc, ← mul_pow, neg_one_mul, neg_neg,
      one_pow, one_mul, had_lam r hr n x]

end IsAdamsLambdaRing

namespace LambdaRing

/-- The canonical binomial $\Lambda$-ring $\mathbb{Z}$ is a special $\lambda$-ring. -/
theorem instIsSpecialLambdaRingInt : @IsSpecialLambdaRing ℤ _ intPreLambdaRing :=
  let _ : PreLambdaRing ℤ := intPreLambdaRing
  let _ : IsAdamsLambdaRing ℤ := intIsAdamsLambdaRing
  IsAdamsLambdaRing.toIsSpecialLambdaRing_of_noZeroSMulDivisors ℤ

/-- On $\mathbb{Z}$, $\sigma_t(a) = a \cdot [1]$ in $W(\mathbb{Z})$ for every $a \in \mathbb{Z}$. -/
theorem int_oppositeSeries (a : ℤ) :
    @PreLambdaRing.oppositeSeries ℤ _ intPreLambdaRing a = a • (1 : BigWittVector ℤ) := by
  let _ : PreLambdaRing ℤ := intPreLambdaRing
  let _ : IsSpecialLambdaRing ℤ := instIsSpecialLambdaRingInt
  have h := map_intCast (PreLambdaRing.oppositeRingHom ℤ) a
  simpa only [PreLambdaRing.oppositeRingHom_apply, Int.cast_id, zsmul_eq_mul, mul_one] using h

/-- The toric polynomial $\Lambda$-ring $\mathbb{Z}[X]$ is a special $\lambda$-ring. -/
theorem instIsSpecialLambdaRingToricPolynomial :
    @IsSpecialLambdaRing (Polynomial ℤ) _ toricPolynomialPreLambdaRing :=
  let _ : PreLambdaRing (Polynomial ℤ) := toricPolynomialPreLambdaRing
  let _ : IsAdamsLambdaRing (Polynomial ℤ) := toricPolynomialIsAdamsLambdaRing
  IsAdamsLambdaRing.toIsSpecialLambdaRing_of_noZeroSMulDivisors (Polynomial ℤ)

/-- On toric $\mathbb{Z}[X]$, $\sigma_t(X) = [X]$ in $W(\mathbb{Z}[X])$. -/
theorem toricPolynomial_oppositeSeries_X :
    @PreLambdaRing.oppositeSeries (Polynomial ℤ) _ toricPolynomialPreLambdaRing Polynomial.X =
      BigWittVector.teichmuller Polynomial.X := by
  let _ : PreLambdaRing (Polynomial ℤ) := toricPolynomialPreLambdaRing
  let _ : IsSpecialLambdaRing (Polynomial ℤ) := instIsSpecialLambdaRingToricPolynomial
  apply BigWittVector.ext_of_ghostComponent
  intro r hr
  rw [PreLambdaRing.ghostComponent_oppositeSeries r, toricPolynomial_adamsOp_X r hr,
    BigWittVector.ghostComponent_teichmuller _ hr]

end LambdaRing

namespace BigWittVector

/-- For every commutative ring $A$, Knutson's $\Lambda$-ring structure makes `BigWittVector A`
a special $\lambda$-ring. -/
instance instIsSpecialLambdaRing {A : Type*} [CommRing A] :
    IsSpecialLambdaRing (BigWittVector A) where
  oppositeSeries_one := by
    rw [one_def, oppositeSeries_teichmuller, teichmuller_one, ← one_def]
  oppositeSeries_mul P Q := by
    have hsp := IsAdamsLambdaRing.toIsSpecialLambdaRing_of_noZeroSMulDivisors
      (BigWittVector (MvPolynomial (Fin 2 × ℕ) ℤ))
    have hu : PreLambdaRing.oppositeSeries (univWittPairL 0 * univWittPairL 1) =
        PreLambdaRing.oppositeSeries (univWittPairL 0) *
          PreLambdaRing.oppositeSeries (univWittPairL 1) :=
      @IsSpecialLambdaRing.oppositeSeries_mul _ _ _ hsp (univWittPairL 0) (univWittPairL 1)
    obtain ⟨h0, h1⟩ := map_evalUnivWittPairL P Q
    have h := congrArg (map (map (evalUnivWittPairL P Q))) hu
    have hnat : ∀ X : BigWittVector (MvPolynomial (Fin 2 × ℕ) ℤ),
        map (map (evalUnivWittPairL P Q)) (PreLambdaRing.oppositeSeries X) =
          PreLambdaRing.oppositeSeries (map (evalUnivWittPairL P Q) X) := fun X ↦
      PreLambdaRing.map_oppositeSeries (map (evalUnivWittPairL P Q))
        (fun n Y ↦ map_lambda (evalUnivWittPairL P Q) n Y) X
    rwa [hnat, map_mul, h0, h1, map_mul, hnat, hnat, h0, h1] at h
  oppositeSeries_lambda n P := by
    have hsp := IsAdamsLambdaRing.toIsSpecialLambdaRing_of_noZeroSMulDivisors
      (BigWittVector (MvPolynomial ℕ ℤ))
    have hu : PreLambdaRing.oppositeSeries (PreLambdaRing.lambda n univWittL) =
        PreLambdaRing.lambda n (PreLambdaRing.oppositeSeries univWittL) :=
      @IsSpecialLambdaRing.oppositeSeries_lambda _ _ _ hsp n univWittL
    have h := congrArg (map (map (evalUnivWittL P))) hu
    have hnat : ∀ X : BigWittVector (MvPolynomial ℕ ℤ),
        map (map (evalUnivWittL P)) (PreLambdaRing.oppositeSeries X) =
          PreLambdaRing.oppositeSeries (map (evalUnivWittL P) X) := fun X ↦
      PreLambdaRing.map_oppositeSeries (map (evalUnivWittL P))
        (fun k Y ↦ map_lambda (evalUnivWittL P) k Y) X
    rwa [hnat, map_lambda, map_evalUnivWittL, map_lambda, hnat, map_evalUnivWittL] at h

end BigWittVector

end PaperLib

