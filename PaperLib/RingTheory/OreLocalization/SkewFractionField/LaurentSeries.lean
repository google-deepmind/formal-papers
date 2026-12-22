module

public import PaperLib.RingTheory.OreLocalization.SkewFractionField.Basic
public import PaperLib.RingTheory.PowerSeries.SkewPowerSeries.DivisionRing
public import Mathlib.Data.ENat.Lattice

import Mathlib.Algebra.Order.Ring.Int

/-!
# Skew Laurent Series Embeddings, Causality, and Hamming Weight

Given a division ring $D$ and a ring automorphism $\theta : D \simeq+* D$, the skew Laurent series
ring $\mathcal{L} = D((X; \theta)) = \mathrm{PaperLib.SkewLaurentSeries}\, D\, \theta$ is a
division ring via `PaperLib.SkewLaurentSeries.instDivisionRing` (from
`PaperLib.RingTheory.PowerSeries.SkewPowerSeries.DivisionRing`).

The skew polynomial ring $D[X; \theta]$ and the skew field of fractions $D(X; \theta)$ embed
injectively into `PaperLib.SkewLaurentSeries D θ`. Series and fractions supported on nonnegative
powers $X^n$ ($n \ge 0$) form the causal subring, closed under inversion whenever the constant
coefficient is nonzero, and the extended-natural Hamming weight
$\mathrm{hammingWeight}(f) = \mathrm{ENat.card}(\mathrm{supp}(f)) \in \mathbb{N}\cup\{\infty\}$
distinguishes finite-weight polynomial codewords from infinite-weight rational expansions such as
$(1 - a D)^{-1}$ ($a \ne 0$).

## Main declarations

* `PaperLib.SkewPolynomialRing.toLaurentSeries`, `PaperLib.SkewFractionField.toLaurentSeries`:
  canonical injective ring embeddings of $D[X; \theta]$ and $D(X; \theta)$ into
  `PaperLib.SkewLaurentSeries D θ`.
* `PaperLib.SkewLaurentSeries.IsCausal`, `PaperLib.SkewFractionField.IsCausal`,
  `PaperLib.SkewLaurentSeries.seqCoeff`, `PaperLib.SkewFractionField.seqCoeff`: causal
  series/fractions ($f_n = 0$ for $n < 0$), their $\mathbb{N}$-indexed coefficient sequences, the
  causal twisted Cauchy product formula `PaperLib.SkewLaurentSeries.seqCoeff_mul_of_isCausal`, and
  closure of causal units under inversion
  (`PaperLib.SkewLaurentSeries.isCausal_inv_of_coeff_one_ne_zero`,
  `PaperLib.SkewFractionField.isCausal_inv_of_coeff_zero_ne_zero`).
* `PaperLib.SkewLaurentSeries.hammingWeight`, `PaperLib.SkewFractionField.hammingWeight`:
  extended-natural Hamming weight in $\mathbb{N}_\infty$, subadditivity, finite weight of
  polynomials, and infinite weight of $(1 - \mathrm{ofCoeff}(a) D)^{-1}$ for $a \ne 0$.
* `PaperLib.RightSkewLaurentSeries`: opposite-ring realization
  $(D^{\mathrm{op}}((X; \theta^{\mathrm{op}})))^{\mathrm{op}}$ of right skew Laurent series as a
  `DivisionRing`.

## References

* P. M. Cohn, *Skew Fields: Theory of General Division Rings*, Encyclopedia of Mathematics and Its
  Applications, Cambridge University Press, 1995.
* J. C. McConnell and J. C. Robson, *Noncommutative Noetherian Rings*, Graduate Studies in
  Mathematics **30**, American Mathematical Society, 2001. DOI `10.1090/gsm/030`.
* Ø. Ore, *Theory of Non-Commutative Polynomials*, Annals of Mathematics **34** (1933), 480–508.
  DOI `10.2307/1968173`.
* P. Schneider and O. Venjakob, *Localizations and completions of skew power series rings*,
  American Journal of Mathematics **132** (2010), 1–36. DOI `10.1353/ajm.0.0089`.
* Vladimir Sidorenko, Wenhui Li, Onur Günlü, Gerhard Kramer, *On Skew Convolutional and Trellis
  Codes*, arXiv:2102.01510 (2021) (source licensed under CC BY 4.0).
-/

public section

namespace PaperLib

open Multiplicative MulOpposite
open scoped nonZeroDivisors

/-! ### Embeddings of $D[X; \theta]$ and $D(X; \theta)$ into skew Laurent series -/

namespace SkewPolynomialRing

section LaurentEmbedding

variable {D : Type*} [Ring D] {θ : D ≃+* D}

/-- Canonical ring homomorphism
$D[X; \theta] \to+* \mathrm{PaperLib.SkewLaurentSeries}\, D\, \theta$. -/
noncomputable def toLaurentSeries :
    SkewPolynomialRing D θ →+* SkewLaurentSeries D θ :=
  TauCeti.OreExtension.lift SkewPowerSeries.C SkewLaurentSeries.X fun a ↦ by
    simp only [TauCeti.SigmaDerivation.coe_zero, Pi.zero_apply, map_zero, add_zero,
      RingEquiv.toIntAlgHom_apply]
    exact SkewLaurentSeries.X_mul_C a

@[simp, grind =]
theorem toLaurentSeries_C (a : D) :
    (C a : SkewPolynomialRing D θ).toLaurentSeries = SkewPowerSeries.C a := by
  rw [C_def, toLaurentSeries, TauCeti.OreExtension.CRingHom_eq_C, TauCeti.OreExtension.lift_C]

@[simp, grind =]
theorem toLaurentSeries_X :
    (X : SkewPolynomialRing D θ).toLaurentSeries = SkewLaurentSeries.X := by
  rw [X_def, toLaurentSeries, TauCeti.OreExtension.lift_X]

@[simp, grind =]
theorem toLaurentSeries_monomial (n : ℕ) (a : D) :
    (monomial n a : SkewPolynomialRing D θ).toLaurentSeries =
      SkewPowerSeries.single (Multiplicative.ofAdd (n : ℤ)) a := by
  rw [← C_mul_X_pow, map_mul, map_pow, toLaurentSeries_C, toLaurentSeries_X]
  have hpow : (SkewLaurentSeries.X : SkewLaurentSeries D θ) ^ n =
      SkewPowerSeries.monomialOne (Multiplicative.ofAdd (n : ℤ)) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ, ih, SkewLaurentSeries.X_def, ← map_mul, ← ofAdd_add]
      rfl
  rw [hpow, SkewPowerSeries.C_mul_monomialOne]

/-- At nonnegative integer index $n \in \mathbb{N}$, the Laurent series coefficient of
`p.toLaurentSeries` equals `p.coeff n`. -/
@[simp, grind =]
theorem coeff_toLaurentSeries_ofNat (p : SkewPolynomialRing D θ) (n : ℕ) :
    p.toLaurentSeries.coeff (Multiplicative.ofAdd (n : ℤ)) = p.coeff n := by
  induction p using TauCeti.OreExtension.induction_on with
  | zero => simp
  | add m a p _ _ ih =>
    rw [← monomial_def m a, map_add, SkewPowerSeries.coeff_add, coeff_add, ih,
      toLaurentSeries_monomial, coeff_monomial]
    classical
    by_cases hmn : m = n
    · subst hmn; simp
    · have hmul : Multiplicative.ofAdd (n : ℤ) ≠ Multiplicative.ofAdd (m : ℤ) :=
        fun h ↦ hmn (Int.ofNat.inj (Multiplicative.ofAdd.injective h)).symm
      rw [SkewPowerSeries.coeff_single_of_ne hmul, ite_eq_right_iff.mpr fun h ↦ (hmn h).elim]

/-- At negative integer index $-(n + 1)$, the Laurent series coefficient of `p.toLaurentSeries`
vanishes. -/
@[simp, grind =]
theorem coeff_toLaurentSeries_negSucc (p : SkewPolynomialRing D θ) (n : ℕ) :
    p.toLaurentSeries.coeff (Multiplicative.ofAdd (Int.negSucc n)) = 0 := by
  induction p using TauCeti.OreExtension.induction_on with
  | zero => simp
  | add m a p _ _ ih =>
    rw [← monomial_def m a, map_add, SkewPowerSeries.coeff_add, ih, add_zero,
      toLaurentSeries_monomial]
    have hmul : Multiplicative.ofAdd (Int.negSucc n) ≠ Multiplicative.ofAdd (m : ℤ) := by
      intro h
      have heq := Multiplicative.ofAdd.injective h
      omega
    exact SkewPowerSeries.coeff_single_of_ne hmul a

/-- The embedding `PaperLib.SkewPolynomialRing.toLaurentSeries` is injective. -/
theorem toLaurentSeries_injective :
    Function.Injective
      (toLaurentSeries : SkewPolynomialRing D θ →+* SkewLaurentSeries D θ) := by
  intro p q hpq
  ext n
  rw [← coeff_toLaurentSeries_ofNat p n, hpq, coeff_toLaurentSeries_ofNat q n]

end LaurentEmbedding

end SkewPolynomialRing

namespace SkewFractionField

section LaurentEmbedding

variable {D : Type*} [DivisionRing D] {θ : D ≃+* D}

private noncomputable def polyUnitHom :
    (SkewPolynomialRing D θ)⁰ →* (SkewLaurentSeries D θ)ˣ where
  toFun s :=
    Units.mk0 s.val.toLaurentSeries (fun h0 ↦
      nonZeroDivisors.coe_ne_zero s
        (SkewPolynomialRing.toLaurentSeries_injective (h0.trans (map_zero _).symm)))
  map_one' := Units.ext (map_one _)
  map_mul' _ _ := Units.ext (map_mul _ _ _)

/-- Canonical ring embedding $D(X; \theta) \to+* \mathrm{PaperLib.SkewLaurentSeries}\, D\, \theta$
extending `PaperLib.SkewPolynomialRing.toLaurentSeries`. -/
noncomputable def toLaurentSeries :
    SkewFractionField D θ →+* SkewLaurentSeries D θ :=
  OreLocalization.universalHom SkewPolynomialRing.toLaurentSeries polyUnitHom
    fun _ ↦ rfl

/-- On polynomials $p \in D[X; \theta]$, `PaperLib.SkewFractionField.toLaurentSeries (ofPoly p)`
agrees with `p.toLaurentSeries`. -/
@[simp, grind =]
theorem toLaurentSeries_ofPoly (p : SkewPolynomialRing D θ) :
    (ofPoly p : SkewFractionField D θ).toLaurentSeries = p.toLaurentSeries := by
  rw [ofPoly_def, toLaurentSeries]
  exact OreLocalization.universalHom_commutes _ _ _

/-- On constants $a \in D$, `PaperLib.SkewFractionField.toLaurentSeries (ofCoeff a)` is
`PaperLib.SkewPowerSeries.C a`. -/
@[simp, grind =]
theorem toLaurentSeries_ofCoeff (a : D) :
    (ofCoeff a : SkewFractionField D θ).toLaurentSeries = SkewPowerSeries.C a := by
  rw [ofCoeff_def, RingHom.comp_apply, toLaurentSeries_ofPoly,
    SkewPolynomialRing.toLaurentSeries_C]

/-- On the indeterminate $D \in D(X; \theta)$, `PaperLib.SkewFractionField.toLaurentSeries D` is
`PaperLib.SkewLaurentSeries.X`. -/
@[simp, grind =]
theorem toLaurentSeries_D :
    (SkewFractionField.D : SkewFractionField D θ).toLaurentSeries =
      SkewLaurentSeries.X := by
  rw [D_def, toLaurentSeries_ofPoly, SkewPolynomialRing.toLaurentSeries_X]

/-- The canonical embedding `PaperLib.SkewFractionField.toLaurentSeries` is injective. -/
theorem toLaurentSeries_injective :
    Function.Injective
      (toLaurentSeries : SkewFractionField D θ →+* SkewLaurentSeries D θ) :=
  RingHom.injective toLaurentSeries

end LaurentEmbedding

end SkewFractionField

/-! ### Causality, sequence coefficients, and extended-natural Hamming weight -/

namespace SkewLaurentSeries

section CausalityAndWeight

variable {D : Type*} [Semiring D] {θ : D ≃+* D}

/-- A skew Laurent series $f \in D((X; \theta))$ is *causal* if all negative-degree coefficients
vanish: $f_n = 0$ for all $n < 0$. -/
@[expose] def IsCausal (f : SkewLaurentSeries D θ) : Prop :=
  ∀ n : ℤ, n < 0 → f.coeff (Multiplicative.ofAdd n) = 0

/-- Definitional unfolding of `PaperLib.SkewLaurentSeries.IsCausal`. -/
theorem isCausal_def (f : SkewLaurentSeries D θ) :
    SkewLaurentSeries.IsCausal f =
      ∀ n : ℤ, n < 0 → f.coeff (Multiplicative.ofAdd n) = 0 :=
  rfl

/-- Characterization of `PaperLib.SkewLaurentSeries.IsCausal`. -/
@[grind =]
theorem isCausal_iff {f : SkewLaurentSeries D θ} :
    SkewLaurentSeries.IsCausal f ↔
      ∀ n : ℤ, n < 0 → f.coeff (Multiplicative.ofAdd n) = 0 :=
  Iff.rfl

/-- Nonnegative-time sequence coefficient $f_t = f(\mathrm{ofAdd}(t)) \in D$ ($t \in \mathbb{N}$)
of a skew Laurent series $f$. -/
@[expose] noncomputable def seqCoeff (f : SkewLaurentSeries D θ) (t : ℕ) : D :=
  f.coeff (Multiplicative.ofAdd (t : ℤ))

/-- Definitional unfolding of `PaperLib.SkewLaurentSeries.seqCoeff`. -/
theorem seqCoeff_def (f : SkewLaurentSeries D θ) (t : ℕ) :
    SkewLaurentSeries.seqCoeff f t = f.coeff (Multiplicative.ofAdd (t : ℤ)) :=
  rfl

@[simp, grind =]
theorem seqCoeff_zero (t : ℕ) :
    SkewLaurentSeries.seqCoeff (0 : SkewLaurentSeries D θ) t = 0 := rfl

@[simp, grind =]
theorem seqCoeff_add (f g : SkewLaurentSeries D θ) (t : ℕ) :
    SkewLaurentSeries.seqCoeff (f + g) t =
      SkewLaurentSeries.seqCoeff f t + SkewLaurentSeries.seqCoeff g t := rfl

/-- Two causal skew Laurent series with identical nonnegative-time sequences are equal. -/
theorem eq_of_isCausal_of_seqCoeff_eq {f g : SkewLaurentSeries D θ}
    (hf : SkewLaurentSeries.IsCausal f) (hg : SkewLaurentSeries.IsCausal g)
    (hseq : ∀ t : ℕ, SkewLaurentSeries.seqCoeff f t = SkewLaurentSeries.seqCoeff g t) :
    f = g := by
  ext n
  cases n with
  | ofNat t => exact hseq t
  | negSucc k =>
    rw [intCoeff_def, intCoeff_def, hf (Int.negSucc k) (Int.negSucc_lt_zero k),
      hg (Int.negSucc k) (Int.negSucc_lt_zero k)]

/-- The zero series is causal. -/
@[simp]
theorem isCausal_zero : SkewLaurentSeries.IsCausal (0 : SkewLaurentSeries D θ) :=
  fun _ _ ↦ rfl

/-- The identity series $1$ is causal. -/
@[simp]
theorem isCausal_one : SkewLaurentSeries.IsCausal (1 : SkewLaurentSeries D θ) := by
  intro n hn
  have hs1 : Multiplicative.ofAdd n ≠ (1 : Multiplicative ℤ) :=
    fun h ↦ hn.ne (ofAdd_eq_one.mp h)
  exact SkewPowerSeries.coeff_one_of_ne hs1

/-- Constant series $C(a)$ are causal. -/
@[simp]
theorem isCausal_C (a : D) :
    SkewLaurentSeries.IsCausal (SkewPowerSeries.C a : SkewLaurentSeries D θ) := by
  intro n hn
  have hs1 : Multiplicative.ofAdd n ≠ (1 : Multiplicative ℤ) :=
    fun h ↦ hn.ne (ofAdd_eq_one.mp h)
  exact SkewPowerSeries.coeff_C_of_ne a hs1

/-- The indeterminate $X$ is causal. -/
@[simp]
theorem isCausal_X :
    SkewLaurentSeries.IsCausal (SkewLaurentSeries.X : SkewLaurentSeries D θ) := by
  intro n hn
  have hs1 : Multiplicative.ofAdd n ≠ Multiplicative.ofAdd (1 : ℤ) :=
    fun h ↦ by have := Multiplicative.ofAdd.injective h; omega
  exact SkewPowerSeries.coeff_monomialOne_of_ne hs1

/-- Causality is closed under addition. -/
theorem IsCausal.add {f g : SkewLaurentSeries D θ}
    (hf : SkewLaurentSeries.IsCausal f) (hg : SkewLaurentSeries.IsCausal g) :
    SkewLaurentSeries.IsCausal (f + g) := fun n hn ↦ by
  rw [SkewPowerSeries.coeff_add, hf n hn, hg n hn, add_zero]

/-- Causality is closed under negation when coefficients form a ring. -/
theorem IsCausal.neg {R : Type*} [Ring R] {α : R ≃+* R}
    {f : SkewLaurentSeries R α} (hf : SkewLaurentSeries.IsCausal f) :
    SkewLaurentSeries.IsCausal (-f) := fun n hn ↦ by
  rw [SkewPowerSeries.coeff_neg, hf n hn, neg_zero]

/-- Causality is closed under multiplication, and on causal series multiplication reduces to the
causal twisted Cauchy product:
$(f g)_t = \sum_{i = 0}^t f_i \, \theta^i(g_{t - i})$. -/
theorem seqCoeff_mul_of_isCausal {f g : SkewLaurentSeries D θ}
    (hf : SkewLaurentSeries.IsCausal f) (hg : SkewLaurentSeries.IsCausal g) (t : ℕ) :
    SkewLaurentSeries.seqCoeff (f * g) t =
      ∑ i ∈ _root_.Finset.range (t + 1),
        SkewLaurentSeries.seqCoeff f i * (θ ^ i) (SkewLaurentSeries.seqCoeff g (t - i)) := by
  let U : _root_.Set (Multiplicative ℤ) :=
    (fun n : ℕ ↦ Multiplicative.ofAdd (n : ℤ)) '' _root_.Set.univ
  have hU : U.IsPWO :=
    (Set.isArtinian_iff_isWF.mp Set.isArtinian_univ_nat).isPWO.image_of_monotone
      fun m n (h : m ≤ n) ↦ Multiplicative.ofAdd_le.mpr (Int.ofNat_le.mpr h)
  have hfU : f.support ⊆ U := by
    intro s hs
    obtain ⟨n, rfl⟩ := Multiplicative.ofAdd.surjective s
    cases n with
    | ofNat k => exact ⟨k, _root_.Set.mem_univ _, rfl⟩
    | negSucc k => exact (hs (hf (Int.negSucc k) (Int.negSucc_lt_zero k))).elim
  have hgU : g.support ⊆ U := by
    intro s hs
    obtain ⟨n, rfl⟩ := Multiplicative.ofAdd.surjective s
    cases n with
    | ofNat k => exact ⟨k, _root_.Set.mem_univ _, rfl⟩
    | negSucc k => exact (hs (hg (Int.negSucc k) (Int.negSucc_lt_zero k))).elim
  rw [seqCoeff_def, SkewPowerSeries.coeff_mul_of_subset hU hU hfU hgU
    (Multiplicative.ofAdd (t : ℤ))]
  refine _root_.Finset.sum_nbij'
    (fun uv ↦ Int.toNat (Multiplicative.toAdd uv.1))
    (fun i ↦ (Multiplicative.ofAdd (i : ℤ), Multiplicative.ofAdd ((t - i : ℕ) : ℤ)))
    ?_ ?_ ?_ ?_ ?_
  · rintro ⟨u, v⟩ huv
    rw [Finset.mem_mulAntidiagonalStrict] at huv
    rcases huv with ⟨⟨i, _, rfl⟩, ⟨j, _, rfl⟩, huv_eq⟩
    rw [← ofAdd_add] at huv_eq
    have hij : (i : ℤ) + (j : ℤ) = (t : ℤ) := Multiplicative.ofAdd.injective huv_eq
    rw [_root_.Finset.mem_range, toAdd_ofAdd, Int.toNat_natCast]
    omega
  · intro i hi
    rw [_root_.Finset.mem_range] at hi
    rw [Finset.mem_mulAntidiagonalStrict]
    refine ⟨⟨i, _root_.Set.mem_univ _, rfl⟩, ⟨t - i, _root_.Set.mem_univ _, rfl⟩, ?_⟩
    rw [← ofAdd_add]
    congr 1
    omega
  · rintro ⟨u, v⟩ huv
    rw [Finset.mem_mulAntidiagonalStrict] at huv
    rcases huv with ⟨⟨i, _, rfl⟩, ⟨j, _, rfl⟩, huv_eq⟩
    rw [← ofAdd_add] at huv_eq
    have hij : (i : ℤ) + (j : ℤ) = (t : ℤ) := Multiplicative.ofAdd.injective huv_eq
    have hj : t - i = j := by omega
    simp only [toAdd_ofAdd, Int.toNat_natCast, hj]
  · intro i _
    simp
  · rintro ⟨u, v⟩ huv
    rw [Finset.mem_mulAntidiagonalStrict] at huv
    rcases huv with ⟨⟨i, _, rfl⟩, ⟨j, _, rfl⟩, huv_eq⟩
    rw [← ofAdd_add] at huv_eq
    have hij : (i : ℤ) + (j : ℤ) = (t : ℤ) := Multiplicative.ofAdd.injective huv_eq
    simp only [toAdd_ofAdd, Int.toNat_natCast, seqCoeff_def]
    have hj : t - i = j := by omega
    rw [hj]
    rfl

/-- Causality is closed under multiplication. -/
theorem IsCausal.mul {f g : SkewLaurentSeries D θ}
    (hf : SkewLaurentSeries.IsCausal f) (hg : SkewLaurentSeries.IsCausal g) :
    SkewLaurentSeries.IsCausal (f * g) := by
  intro n hn
  by_contra hne
  have hmem : Multiplicative.ofAdd n ∈ (f * g).support := hne
  rcases _root_.Set.mem_mul.mp (SkewPowerSeries.support_mul_subset f g hmem) with
    ⟨u, hu, v, hv, huv⟩
  obtain ⟨a, rfl⟩ := Multiplicative.ofAdd.surjective u
  obtain ⟨b, rfl⟩ := Multiplicative.ofAdd.surjective v
  rw [← ofAdd_add] at huv
  have hab : a + b = n := Multiplicative.ofAdd.injective huv
  have ha : 0 ≤ a := not_lt.mp fun ha' ↦ hu (hf a ha')
  have hb : 0 ≤ b := not_lt.mp fun hb' ↦ hv (hg b hb')
  omega

/-- Every polynomial image `p.toLaurentSeries` is causal. -/
@[simp]
theorem isCausal_toLaurentSeries {R : Type*} [Ring R] {α : R ≃+* R}
    (p : SkewPolynomialRing R α) :
    SkewLaurentSeries.IsCausal p.toLaurentSeries := by
  intro n hn
  obtain ⟨k, rfl⟩ := Int.eq_negSucc_of_lt_zero hn
  exact SkewPolynomialRing.coeff_toLaurentSeries_negSucc p k

/-- If a causal series $f \in D((X; \theta))$ over a division ring $D$ has nonzero constant term
$f_0 \ne 0$, then its multiplicative inverse $f^{-1}$ is also causal. -/
theorem isCausal_inv_of_coeff_one_ne_zero {D : Type*} [DivisionRing D] {θ : D ≃+* D}
    {f : SkewLaurentSeries D θ} (hf : SkewLaurentSeries.IsCausal f)
    (hf1 : f.coeff 1 ≠ 0) :
    SkewLaurentSeries.IsCausal f⁻¹ := by
  have hf0 : f ≠ 0 := fun h0 ↦ hf1 (by rw [h0, SkewPowerSeries.coeff_zero])
  have hmin : minOrder f = 0 :=
    (minOrder_eq_iff hf0 0).mpr ⟨hf1, fun k hk ↦ hf k hk⟩
  intro n hn
  classical
  change intCoeff f⁻¹ n = 0
  rw [inv_def f, ite_eq_right_iff.mpr fun h ↦ (hf0 h).elim, hmin, neg_zero, zpow_zero,
    Units.val_one, one_mul, intCoeff_mul_C, intCoeff_geomInv,
    ite_eq_left_iff.mpr fun h ↦ (h hn).elim, zero_mul]

/-- Extended-natural Hamming weight of a skew Laurent series $f \in D((X; \theta))$, defined as
`ENat.card f.support` in $\mathbb{N}_\infty$. -/
@[expose] noncomputable def hammingWeight (f : SkewLaurentSeries D θ) : ℕ∞ :=
  ENat.card f.support

/-- Definitional unfolding of `PaperLib.SkewLaurentSeries.hammingWeight`. -/
theorem hammingWeight_def (f : SkewLaurentSeries D θ) :
    SkewLaurentSeries.hammingWeight f = ENat.card f.support :=
  rfl

@[simp, grind =]
theorem hammingWeight_zero :
    SkewLaurentSeries.hammingWeight (0 : SkewLaurentSeries D θ) = 0 := by
  simp [hammingWeight_def]

@[simp, grind =]
theorem hammingWeight_eq_zero_iff {f : SkewLaurentSeries D θ} :
    SkewLaurentSeries.hammingWeight f = 0 ↔ f = 0 := by
  rw [hammingWeight_def, ENat.card_eq_zero_iff_empty, _root_.Set.isEmpty_coe_sort,
    SkewPowerSeries.support_eq_empty_iff]

theorem hammingWeight_pos_iff {f : SkewLaurentSeries D θ} :
    0 < SkewLaurentSeries.hammingWeight f ↔ f ≠ 0 := by
  rw [pos_iff_ne_zero, Ne, hammingWeight_eq_zero_iff]

@[simp, grind =]
theorem hammingWeight_neg {R : Type*} [Ring R] {α : R ≃+* R}
    (f : SkewLaurentSeries R α) :
    SkewLaurentSeries.hammingWeight (-f) = SkewLaurentSeries.hammingWeight f := by
  rw [hammingWeight_def, hammingWeight_def, SkewPowerSeries.support_neg]

/-- Subadditivity (triangle inequality) of Hamming weight on `PaperLib.SkewLaurentSeries D θ`. -/
theorem hammingWeight_add_le (f g : SkewLaurentSeries D θ) :
    SkewLaurentSeries.hammingWeight (f + g) ≤
      SkewLaurentSeries.hammingWeight f + SkewLaurentSeries.hammingWeight g := by
  classical
  have hsub := SkewPowerSeries.support_add_subset f g
  let φ : ↥(f + g).support → ↥f.support ⊕ ↥g.support := fun x ↦
    if hx : x.val ∈ f.support then Sum.inl ⟨x.val, hx⟩
    else Sum.inr ⟨x.val, (hsub x.property).resolve_left hx⟩
  let proj : ↥f.support ⊕ ↥g.support → Multiplicative ℤ := Sum.elim Subtype.val Subtype.val
  have hproj : ∀ z, proj (φ z) = z.val := fun z ↦ by dsimp [φ, proj]; split_ifs <;> rfl
  have hφ : Function.Injective φ := fun x y hxy ↦
    Subtype.ext ((hproj x).symm.trans ((congrArg proj hxy).trans (hproj y)))
  rw [hammingWeight_def, hammingWeight_def, hammingWeight_def, ← ENat.card_sum]
  exact ENat.card_le_card_of_injective hφ

/-- For $a \in D$, the inverse $(1 - C(a) X)^{-1}$ is causal and satisfies the recurrence
$c_0 = 1$, $c_{n+1} = a \, \theta(c_n)$. -/
theorem seqCoeff_inv_one_sub_C_mul_X {D : Type*} [DivisionRing D] {θ : D ≃+* D} (a : D) :
    let q : SkewLaurentSeries D θ :=
      (1 - SkewPowerSeries.C a * SkewLaurentSeries.X)⁻¹
    SkewLaurentSeries.seqCoeff q 0 = 1 ∧
      ∀ n : ℕ, SkewLaurentSeries.seqCoeff q (n + 1) = a * θ (SkewLaurentSeries.seqCoeff q n) := by
  intro q
  let binom : SkewLaurentSeries D θ :=
    1 - SkewPowerSeries.C a * SkewLaurentSeries.X
  have hca : SkewLaurentSeries.IsCausal binom := by
    dsimp [binom]
    rw [sub_eq_add_neg]
    exact isCausal_one.add (IsCausal.neg ((isCausal_C a).mul isCausal_X))
  have hc1 : binom.coeff 1 = 1 := by
    rw [SkewPowerSeries.coeff_sub, SkewPowerSeries.coeff_one_one, SkewPowerSeries.coeff_C_mul,
      SkewLaurentSeries.X_def, SkewPowerSeries.coeff_monomialOne_of_ne (by decide),
      mul_zero, sub_zero]
  have hcq : SkewLaurentSeries.IsCausal q :=
    isCausal_inv_of_coeff_one_ne_zero hca (by rw [hc1]; exact one_ne_zero)
  have hmul : binom * q = 1 :=
    mul_inv_cancel₀ fun h0 ↦ by
      have := congrArg (fun f : SkewLaurentSeries D θ ↦ f.coeff 1) h0
      rw [hc1, SkewPowerSeries.coeff_zero] at this
      exact one_ne_zero this
  have h0 : SkewLaurentSeries.seqCoeff binom 0 = 1 := hc1
  have h1 : SkewLaurentSeries.seqCoeff binom 1 = -a := by
    dsimp [binom]
    rw [seqCoeff_def, SkewPowerSeries.coeff_sub,
      SkewPowerSeries.coeff_one_of_ne (by decide), SkewPowerSeries.coeff_C_mul,
      SkewLaurentSeries.X_def]
    simp
  have hge2 : ∀ k : ℕ, 2 ≤ k → SkewLaurentSeries.seqCoeff binom k = 0 := by
    intro k hk
    rw [seqCoeff_def, SkewPowerSeries.coeff_sub,
      SkewPowerSeries.coeff_one_of_ne (fun h ↦ by
        have := Multiplicative.ofAdd.injective (h.trans ofAdd_zero.symm)
        omega),
      SkewPowerSeries.coeff_C_mul, SkewLaurentSeries.X_def,
      SkewPowerSeries.coeff_monomialOne_of_ne (fun h ↦ by
        have := Multiplicative.ofAdd.injective h
        omega),
      mul_zero, sub_zero]
  refine ⟨?_, fun n ↦ ?_⟩
  · have hm0 := congrArg (fun f : SkewLaurentSeries D θ ↦
        SkewLaurentSeries.seqCoeff f 0) hmul
    rw [seqCoeff_mul_of_isCausal hca hcq 0, _root_.Finset.sum_range_one, h0, one_mul,
      pow_zero] at hm0
    simpa [seqCoeff_def] using hm0
  · have hmn := congrArg (fun f : SkewLaurentSeries D θ ↦
        SkewLaurentSeries.seqCoeff f (n + 1)) hmul
    rw [seqCoeff_mul_of_isCausal hca hcq (n + 1), _root_.Finset.sum_range_succ',
      _root_.Finset.sum_range_succ'] at hmn
    have hrest :
        (∑ x ∈ _root_.Finset.range n,
            SkewLaurentSeries.seqCoeff binom (x + 2) *
              (θ ^ (x + 2)) (SkewLaurentSeries.seqCoeff q (n + 1 - (x + 2)))) = 0 :=
      _root_.Finset.sum_eq_zero fun x _ ↦ by rw [hge2 (x + 2) (by omega), zero_mul]
    rw [hrest, zero_add, h0, h1] at hmn
    have hone : SkewLaurentSeries.seqCoeff (1 : SkewLaurentSeries D θ) (n + 1) = 0 :=
      SkewPowerSeries.coeff_one_of_ne fun h ↦ by
        have := Multiplicative.ofAdd.injective (h.trans ofAdd_zero.symm)
        omega
    rw [hone, Nat.sub_zero, pow_zero, one_mul, Nat.succ_sub_succ, Nat.sub_zero, pow_one] at hmn
    change -a * θ (SkewLaurentSeries.seqCoeff q n) +
      SkewLaurentSeries.seqCoeff q (n + 1) = 0 at hmn
    rw [add_comm, neg_mul, ← sub_eq_add_neg, sub_eq_zero] at hmn
    exact hmn

/-- For any nonzero $a \in D$, the inverse $(1 - C(a) X)^{-1}$ has infinite Hamming weight
($\mathrm{hammingWeight}((1 - C(a) X)^{-1}) = \top$). -/
theorem hammingWeight_inv_one_sub_C_mul_X {D : Type*} [DivisionRing D] {θ : D ≃+* D}
    {a : D} (ha : a ≠ 0) :
    hammingWeight
      ((1 - (SkewPowerSeries.C a : SkewLaurentSeries D θ) *
        SkewLaurentSeries.X)⁻¹) = ⊤ := by
  let q : SkewLaurentSeries D θ :=
    (1 - SkewPowerSeries.C a * SkewLaurentSeries.X)⁻¹
  obtain ⟨hq0, hqsucc⟩ := seqCoeff_inv_one_sub_C_mul_X (θ := θ) a
  have hne : ∀ n : ℕ, SkewLaurentSeries.seqCoeff q n ≠ 0 := by
    intro n
    induction n with
    | zero => rw [hq0]; exact one_ne_zero
    | succ n ih => rw [hqsucc n]; exact mul_ne_zero ha ((map_ne_zero θ).mpr ih)
  have hinj :
      Function.Injective (fun n : ℕ ↦ (⟨Multiplicative.ofAdd (n : ℤ), hne n⟩ : q.support)) :=
    fun m n hmn ↦ Int.ofNat.inj (Multiplicative.ofAdd.injective (congrArg Subtype.val hmn))
  have hinf : Infinite q.support := Infinite.of_injective _ hinj
  rw [hammingWeight_def]
  exact ENat.card_eq_top_of_infinite

end CausalityAndWeight

end SkewLaurentSeries

namespace SkewFractionField

section CausalityAndWeight

variable {D : Type*} [DivisionRing D] {θ : D ≃+* D}

/-- A skew fraction $q \in D(X; \theta)$ is *causal* if its skew Laurent series expansion has
no negative-power terms. -/
@[expose] def IsCausal (q : SkewFractionField D θ) : Prop :=
  SkewLaurentSeries.IsCausal q.toLaurentSeries

/-- Definitional unfolding of `PaperLib.SkewFractionField.IsCausal`. -/
theorem isCausal_def (q : SkewFractionField D θ) :
    q.IsCausal = SkewLaurentSeries.IsCausal q.toLaurentSeries :=
  rfl

/-- Characterization of `PaperLib.SkewFractionField.IsCausal`. -/
@[grind =]
theorem isCausal_iff {q : SkewFractionField D θ} :
    q.IsCausal ↔ SkewLaurentSeries.IsCausal q.toLaurentSeries :=
  Iff.rfl

/-- The $t$-th nonnegative-time coefficient ($t \in \mathbb{N}$) of $q \in D(X; \theta)$ in its
skew Laurent series expansion. -/
@[expose] noncomputable def seqCoeff (q : SkewFractionField D θ) (t : ℕ) : D :=
  SkewLaurentSeries.seqCoeff q.toLaurentSeries t

/-- Definitional unfolding of `PaperLib.SkewFractionField.seqCoeff`. -/
theorem seqCoeff_def (q : SkewFractionField D θ) (t : ℕ) :
    q.seqCoeff t = SkewLaurentSeries.seqCoeff q.toLaurentSeries t :=
  rfl

@[simp, grind =]
theorem seqCoeff_zero (t : ℕ) : (0 : SkewFractionField D θ).seqCoeff t = 0 := by
  rw [seqCoeff_def, map_zero, SkewLaurentSeries.seqCoeff_zero]

@[simp, grind =]
theorem seqCoeff_add (p q : SkewFractionField D θ) (t : ℕ) :
    (p + q).seqCoeff t = p.seqCoeff t + q.seqCoeff t := by
  rw [seqCoeff_def, map_add, SkewLaurentSeries.seqCoeff_add, seqCoeff_def, seqCoeff_def]

@[simp, grind =]
theorem seqCoeff_neg (p : SkewFractionField D θ) (t : ℕ) :
    (-p).seqCoeff t = -p.seqCoeff t := by
  rw [seqCoeff_def, map_neg, SkewLaurentSeries.seqCoeff_def, SkewPowerSeries.coeff_neg,
    ← SkewLaurentSeries.seqCoeff_def, ← seqCoeff_def]

@[simp, grind =]
theorem seqCoeff_sub (p q : SkewFractionField D θ) (t : ℕ) :
    (p - q).seqCoeff t = p.seqCoeff t - q.seqCoeff t := by
  rw [sub_eq_add_neg, seqCoeff_add, seqCoeff_neg, sub_eq_add_neg]

@[simp, grind =]
theorem seqCoeff_ofPoly (p : SkewPolynomialRing D θ) (t : ℕ) :
    (ofPoly p : SkewFractionField D θ).seqCoeff t = p.coeff t := by
  rw [seqCoeff_def, toLaurentSeries_ofPoly, SkewLaurentSeries.seqCoeff_def,
    SkewPolynomialRing.coeff_toLaurentSeries_ofNat]

@[simp, grind =]
theorem seqCoeff_ofCoeff (a : D) (t : ℕ) :
    (ofCoeff a : SkewFractionField D θ).seqCoeff t = if t = 0 then a else 0 := by
  rw [ofCoeff_def, RingHom.comp_apply, seqCoeff_ofPoly, SkewPolynomialRing.coeff_C]

/-- The zero fraction in $D(X; \theta)$ is causal. -/
@[simp]
theorem isCausal_zero : (0 : SkewFractionField D θ).IsCausal := by
  rw [isCausal_def, map_zero]
  exact SkewLaurentSeries.isCausal_zero

/-- The identity $1 \in D(X; \theta)$ is causal. -/
@[simp]
theorem isCausal_one : (1 : SkewFractionField D θ).IsCausal := by
  rw [isCausal_def, map_one]
  exact SkewLaurentSeries.isCausal_one

/-- Every polynomial $p \in D[X; \theta]$ gives a causal fraction `ofPoly p`. -/
@[simp]
theorem isCausal_ofPoly (p : SkewPolynomialRing D θ) :
    (ofPoly p : SkewFractionField D θ).IsCausal := by
  rw [isCausal_def, toLaurentSeries_ofPoly]
  exact SkewLaurentSeries.isCausal_toLaurentSeries p

/-- Every constant `ofCoeff a` is causal in $D(X; \theta)$. -/
@[simp]
theorem isCausal_ofCoeff (a : D) : (ofCoeff a : SkewFractionField D θ).IsCausal := by
  rw [ofCoeff_def, RingHom.comp_apply]
  exact isCausal_ofPoly _

/-- The indeterminate `PaperLib.SkewFractionField.D` is causal. -/
@[simp]
theorem isCausal_D : (SkewFractionField.D : SkewFractionField D θ).IsCausal := by
  rw [D_def]
  exact isCausal_ofPoly _

/-- Causality is closed under addition in $D(X; \theta)$. -/
theorem IsCausal.add {p q : SkewFractionField D θ} (hp : p.IsCausal) (hq : q.IsCausal) :
    (p + q).IsCausal := by
  rw [isCausal_def, map_add]
  exact SkewLaurentSeries.IsCausal.add hp hq

/-- Causality is closed under negation in $D(X; \theta)$. -/
theorem IsCausal.neg {p : SkewFractionField D θ} (hp : p.IsCausal) : (-p).IsCausal := by
  rw [isCausal_def, map_neg]
  exact SkewLaurentSeries.IsCausal.neg hp

/-- Causality is closed under subtraction in $D(X; \theta)$. -/
theorem IsCausal.sub {p q : SkewFractionField D θ} (hp : p.IsCausal) (hq : q.IsCausal) :
    (p - q).IsCausal := by
  rw [sub_eq_add_neg]
  exact hp.add hq.neg

/-- Causality is closed under multiplication in $D(X; \theta)$. -/
theorem IsCausal.mul {p q : SkewFractionField D θ} (hp : p.IsCausal) (hq : q.IsCausal) :
    (p * q).IsCausal := by
  rw [isCausal_def, map_mul]
  exact SkewLaurentSeries.IsCausal.mul hp hq

/-- Two causal fractions in $D(X; \theta)$ with identical nonnegative-time sequences are equal. -/
theorem eq_of_isCausal_of_seqCoeff_eq {p q : SkewFractionField D θ}
    (hp : p.IsCausal) (hq : q.IsCausal) (hseq : ∀ t : ℕ, p.seqCoeff t = q.seqCoeff t) :
    p = q :=
  toLaurentSeries_injective (SkewLaurentSeries.eq_of_isCausal_of_seqCoeff_eq hp hq hseq)

/-- Causal twisted Cauchy product formula in $D(X; \theta)$:
$(p q)_t = \sum_{i = 0}^t p_i \, \theta^i(q_{t - i})$. -/
theorem seqCoeff_mul_of_isCausal {p q : SkewFractionField D θ}
    (hp : p.IsCausal) (hq : q.IsCausal) (t : ℕ) :
    (p * q).seqCoeff t =
      ∑ i ∈ _root_.Finset.range (t + 1), p.seqCoeff i * (θ ^ i) (q.seqCoeff (t - i)) := by
  rw [seqCoeff_def, map_mul, SkewLaurentSeries.seqCoeff_mul_of_isCausal hp hq t]
  rfl

/-- Sequence coefficient of a right product $p \cdot g(D)$ for causal $p \in D(X; \theta)$ and
polynomial $g \in D[X; \theta]$. -/
theorem seqCoeff_mul_ofPoly {p : SkewFractionField D θ} (hp : p.IsCausal)
    (g : SkewPolynomialRing D θ) (t : ℕ) :
    (p * ofPoly g).seqCoeff t =
      ∑ i ∈ _root_.Finset.range (t + 1), p.seqCoeff i * (θ ^ i) (g.coeff (t - i)) := by
  rw [seqCoeff_mul_of_isCausal hp (isCausal_ofPoly g) t]
  refine _root_.Finset.sum_congr rfl fun i _ ↦ ?_
  rw [seqCoeff_ofPoly]

/-- Sequence coefficient of a left product $g(D) \cdot q$ for polynomial $g \in D[X; \theta]$ and
causal $q \in D(X; \theta)$. -/
theorem seqCoeff_ofPoly_mul (g : SkewPolynomialRing D θ) {q : SkewFractionField D θ}
    (hq : q.IsCausal) (t : ℕ) :
    (ofPoly g * q).seqCoeff t =
      ∑ i ∈ _root_.Finset.range (t + 1), g.coeff i * (θ ^ i) (q.seqCoeff (t - i)) := by
  rw [seqCoeff_mul_of_isCausal (isCausal_ofPoly g) hq t]
  refine _root_.Finset.sum_congr rfl fun i _ ↦ ?_
  rw [seqCoeff_ofPoly]

/-- If $p \in D[X; \theta]$ has nonzero constant term $p_0 \ne 0$, then `(ofPoly p)⁻¹` is
causal in $D(X; \theta)$. -/
theorem isCausal_inv_of_coeff_zero_ne_zero {p : SkewPolynomialRing D θ} (hp0 : p.coeff 0 ≠ 0) :
    ((ofPoly p : SkewFractionField D θ)⁻¹).IsCausal := by
  rw [isCausal_def, map_inv₀, toLaurentSeries_ofPoly]
  refine SkewLaurentSeries.isCausal_inv_of_coeff_one_ne_zero
    (SkewLaurentSeries.isCausal_toLaurentSeries p) ?_
  change p.toLaurentSeries.coeff (Multiplicative.ofAdd ((0 : ℕ) : ℤ)) ≠ 0
  rw [SkewPolynomialRing.coeff_toLaurentSeries_ofNat p 0]
  exact hp0

/-- Extended-natural Hamming weight of a skew fraction $q \in D(X; \theta)$, defined as the
Hamming weight of its skew Laurent series expansion. -/
@[expose] noncomputable def hammingWeight (q : SkewFractionField D θ) : ℕ∞ :=
  SkewLaurentSeries.hammingWeight q.toLaurentSeries

/-- Definitional unfolding of `PaperLib.SkewFractionField.hammingWeight`. -/
theorem hammingWeight_def (q : SkewFractionField D θ) :
    q.hammingWeight = SkewLaurentSeries.hammingWeight q.toLaurentSeries :=
  rfl

@[simp, grind =]
theorem hammingWeight_zero : (0 : SkewFractionField D θ).hammingWeight = 0 := by
  simp [hammingWeight_def]

@[simp, grind =]
theorem hammingWeight_eq_zero_iff {q : SkewFractionField D θ} :
    q.hammingWeight = 0 ↔ q = 0 := by
  rw [hammingWeight_def, SkewLaurentSeries.hammingWeight_eq_zero_iff,
    map_eq_zero_iff toLaurentSeries toLaurentSeries_injective]

theorem hammingWeight_pos_iff {q : SkewFractionField D θ} :
    0 < q.hammingWeight ↔ q ≠ 0 := by
  rw [pos_iff_ne_zero, Ne, hammingWeight_eq_zero_iff]

@[simp, grind =]
theorem hammingWeight_neg (q : SkewFractionField D θ) :
    (-q).hammingWeight = q.hammingWeight := by
  rw [hammingWeight_def, hammingWeight_def, map_neg, SkewLaurentSeries.hammingWeight_neg]

/-- Subadditivity of Hamming weight on `PaperLib.SkewFractionField D θ`. -/
theorem hammingWeight_add_le (p q : SkewFractionField D θ) :
    (p + q).hammingWeight ≤ p.hammingWeight + q.hammingWeight := by
  rw [hammingWeight_def, hammingWeight_def, hammingWeight_def, map_add]
  exact SkewLaurentSeries.hammingWeight_add_le _ _

/-- Every polynomial fraction `ofPoly p` has finite Hamming weight
($\mathrm{hammingWeight}(p) < \top$). -/
theorem hammingWeight_ofPoly_lt_top (p : SkewPolynomialRing D θ) :
    (ofPoly p : SkewFractionField D θ).hammingWeight < ⊤ := by
  rw [hammingWeight_def, SkewLaurentSeries.hammingWeight_def, toLaurentSeries_ofPoly,
    ENat.card_lt_top]
  let N := p.natDegree + 1
  have hsub : p.toLaurentSeries.support ⊆
      (_root_.Finset.range N).image (fun n : ℕ ↦ Multiplicative.ofAdd (n : ℤ)) := by
    intro s hs
    obtain ⟨n, rfl⟩ := Multiplicative.ofAdd.surjective s
    cases n with
    | ofNat k =>
      rw [_root_.Finset.coe_image, _root_.Finset.coe_range, _root_.Set.mem_image]
      refine ⟨k, ?_, rfl⟩
      by_contra hk
      have hk' : N ≤ k := not_lt.mp hk
      have hdeg : p.natDegree < k := by dsimp [N] at hk'; omega
      have h0 : p.coeff k = 0 := by
        rw [SkewPolynomialRing.coeff_def]
        exact TauCeti.OreExtension.coeff_eq_zero_of_natDegree_lt
          (by rwa [← SkewPolynomialRing.natDegree_def])
      apply hs
      change p.toLaurentSeries.coeff (Multiplicative.ofAdd (k : ℤ)) = 0
      rw [SkewPolynomialRing.coeff_toLaurentSeries_ofNat, h0]
    | negSucc k =>
      exact (hs (SkewPolynomialRing.coeff_toLaurentSeries_negSucc p k)).elim
  exact (_root_.Finset.finite_toSet _).subset hsub

/-- For any nonzero $a \in D$, the inverse $(1 - \mathrm{ofCoeff}(a) D)^{-1} \in D(X; \theta)$ has
infinite Hamming weight ($\mathrm{hammingWeight}((1 - \mathrm{ofCoeff}(a) D)^{-1}) = \top$). -/
theorem hammingWeight_one_sub_C_mul_D_inv {a : D} (ha : a ≠ 0) :
    ((1 - ofCoeff a * (SkewFractionField.D : SkewFractionField D θ))⁻¹).hammingWeight = ⊤ := by
  rw [hammingWeight_def, map_inv₀, map_sub, map_one, map_mul, toLaurentSeries_ofCoeff,
    toLaurentSeries_D]
  exact SkewLaurentSeries.hammingWeight_inv_one_sub_C_mul_X ha

end CausalityAndWeight

end SkewFractionField

/-- The skew field of right skew Laurent series over a division ring $D$ and automorphism
$\theta : D \simeq+* D$, realized as the opposite division ring
$(D^{\mathrm{op}}((X; \theta^{\mathrm{op}})))^{\mathrm{op}}$. -/
abbrev RightSkewLaurentSeries (D : Type*) [DivisionRing D] (θ : D ≃+* D) : Type _ :=
  (SkewLaurentSeries Dᵐᵒᵖ (RingEquiv.opSymm θ))ᵐᵒᵖ

end PaperLib
