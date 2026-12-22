module

public import PaperLib.Analysis.Fourier.CyclicDecimation
public import PaperLib.Analysis.Fourier.CyclicPlancherel
public import PaperLib.Combinatorics.DifferenceSet.Defs

import TauCeti.Data.ZMod.FinEquiv

/-!
# Periodic Autocorrelation, Spectral Duality, Compression, and Supplementary Difference Families

Algebraic, Fourier-analytic, and combinatorial theory of periodic cross-correlation and periodic
autocorrelation on finite additive abelian groups and cyclic groups `ZMod ℓ`:

1. **Periodic cross-correlation and periodic autocorrelation** (`Function.periodicCrossCorr`,
   `Function.periodicAutocorr`): zero-shift evaluation and unitary identity, `⋆`-ring homomorphism
   transport, Hermitian shift symmetry, double-sum factorization, translation, unitary scaling,
   conjugation, conjugate-reversal, and `AddEquiv` invariances, plus even-function reflection
   symmetry under trivial involution.
2. **Positive-frequency cyclic DFT, power spectral density, midpoint evaluation, and divisor
   compression** (`ZMod.posDFT`, `ZMod.powerSpectralDensity`, `ZMod.evenIndexSum`,
   `ZMod.oddIndexSum`, `ZMod.halfCompress`, `ZMod.halfIntCompress`): bridge to `ZMod.dft`,
   Wiener–Khinchin duality, Parseval energy identity, midpoint alternating-sum formula on
   `ZMod (2 * m)`, coset-folding commutation of `Function.periodicAutocorr` with
   `ZMod.cyclicPeriodize`, and half-scaled rational and integer binary compressions.
3. **Supplementary difference families and signed binary indicator sequences**
   (`Finset.IsSupplementaryDifferenceFamily`, `Finset.signedIndicatorSeq`,
   `Finset.negSupportFinset`): double-counting parameter law, independent block translation and
   `AddEquiv` invariance, bijection between `Finset G` and `{1, -1}`-valued integer sequences,
   negation-closure characterization, exact periodic autocorrelation formula via
   `Finset.addDiffCount`, and concrete positive and negative witnesses on `ZMod 5`.

## Main declarations

* `Function.periodicCrossCorr`, `Function.periodicAutocorr`,
  `Function.periodicAutocorr_zero_of_mem_unitary`, `Function.periodicCrossCorr_neg`,
  `Function.sum_periodicCrossCorr`, `Function.periodicAutocorr_translate`,
  `Function.periodicAutocorr_mul_left_of_mem_unitary`, `Function.periodicAutocorr_star_neg`,
  `Function.periodicCrossCorr_comp_addEquiv`, `Function.Even.periodicCrossCorr_comm`
* `ZMod.posDFT`, `ZMod.powerSpectralDensity`, `ZMod.dft_periodicAutocorr`,
  `ZMod.invDFT_powerSpectralDensity`, `ZMod.sum_powerSpectralDensity`
* `ZMod.evenIndexSum`, `ZMod.oddIndexSum`, `ZMod.evenIndexSum_add_oddIndexSum`,
  `ZMod.posDFT_midpoint`
* `ZMod.even_cyclicPeriodize`,
  `ZMod.periodicCrossCorr_cyclicPeriodize`, `ZMod.periodicAutocorr_cyclicPeriodize`,
  `ZMod.halfCompress`, `ZMod.halfIntCompress`, `ZMod.four_mul_periodicAutocorr_halfCompress`,
  `ZMod.cast_halfIntCompress_eq_halfCompress`, `ZMod.abs_halfIntCompress_le`,
  `ZMod.periodicAutocorr_halfIntCompress_cast`
* `Finset.IsSupplementaryDifferenceFamily`,
  `Finset.IsSupplementaryDifferenceFamily.sum_mul_sub_one_eq`,
  `Finset.signedIndicatorSeq`, `Finset.negSupportFinset`,
  `Finset.periodicAutocorr_signedIndicatorSeq`,
  `Finset.isSupplementaryDifferenceFamily_zmod_five`,
  `Finset.not_isSupplementaryDifferenceFamily_repeated_zmod_five`

## References

* Nikita Lebedev, *Quaternary Legendre Pairs of Lengths 42, 46, 52, 58, 66, 72, and 80*,
  arXiv:2609.04589 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped BigOperators ZMod

/-! ### Periodic Cross-Correlation and Periodic Autocorrelation -/

namespace Function

section Semiring

variable {G : Type*} [AddCommGroup G] [Fintype G] {R : Type*} [Semiring R] [StarRing R]

/-- Periodic cross-correlation $C_{X, Y}(k) = \sum_{g \in G} X(g)\, Y(g + k)^*$ of two functions
`X Y : G → R` on a finite additive abelian group `G` into a `⋆`-semiring `R`. -/
def periodicCrossCorr (X Y : G → R) (k : G) : R :=
  ∑ g : G, X g * star (Y (g + k))

/-- Function-level definitional formula for `Function.periodicCrossCorr`. -/
theorem periodicCrossCorr_def (X Y : G → R) :
    periodicCrossCorr X Y = fun k ↦ ∑ g : G, X g * star (Y (g + k)) := rfl

@[simp, grind =]
theorem periodicCrossCorr_apply (X Y : G → R) (k : G) :
    periodicCrossCorr X Y k = ∑ g : G, X g * star (Y (g + k)) := rfl

/-- Periodic autocorrelation $\mathrm{PAF}(X, k) = C_{X, X}(k) = \sum_{g \in G} X(g)\, X(g + k)^*$
of a function `X : G → R` on a finite additive abelian group `G`. -/
def periodicAutocorr (X : G → R) (k : G) : R :=
  periodicCrossCorr X X k

/-- Function-level definitional formula for `Function.periodicAutocorr`. -/
theorem periodicAutocorr_def (X : G → R) :
    periodicAutocorr X = periodicCrossCorr X X := rfl

@[simp, grind =]
theorem periodicAutocorr_apply (X : G → R) (k : G) :
    periodicAutocorr X k = ∑ g : G, X g * star (X (g + k)) := rfl

/-- Zero-shift evaluation of `Function.periodicCrossCorr`. -/
theorem periodicCrossCorr_zero (X Y : G → R) :
    periodicCrossCorr X Y 0 = ∑ g : G, X g * star (Y g) := by
  simp only [periodicCrossCorr_apply, add_zero]

/-- Zero-shift evaluation of `Function.periodicAutocorr`. -/
theorem periodicAutocorr_zero (X : G → R) :
    periodicAutocorr X 0 = ∑ g : G, X g * star (X g) := by
  simp only [periodicAutocorr_apply, add_zero]

/-- For a sequence `X : G → R` taking values in `unitary R`, the zero-shift periodic
autocorrelation equals `Fintype.card G`. -/
theorem periodicAutocorr_zero_of_mem_unitary {X : G → R} (hX : ∀ g, X g ∈ unitary R) :
    periodicAutocorr X 0 = Fintype.card G := by
  have h1 : ∀ g : G, X g * star (X g) = 1 := fun g ↦ Unitary.mul_star_self_of_mem (hX g)
  simp only [periodicAutocorr_zero, h1, Finset.sum_const, Finset.card_univ, nsmul_one]

/-- Transport of `Function.periodicCrossCorr` along a `⋆`-preserving ring homomorphism. -/
theorem map_periodicCrossCorr {S : Type*} [Semiring S] [StarRing S] (f : R →+* S)
    (hf : ∀ r, f (star r) = star (f r)) (X Y : G → R) (k : G) :
    f (periodicCrossCorr X Y k) = periodicCrossCorr (f ∘ X) (f ∘ Y) k := by
  rw [periodicCrossCorr_apply, periodicCrossCorr_apply, map_sum]
  exact Finset.sum_congr rfl fun g _ ↦ by rw [map_mul, hf, comp_apply, comp_apply]

/-- Transport of `Function.periodicAutocorr` along a `⋆`-preserving ring homomorphism. -/
theorem map_periodicAutocorr {S : Type*} [Semiring S] [StarRing S] (f : R →+* S)
    (hf : ∀ r, f (star r) = star (f r)) (X : G → R) (k : G) :
    f (periodicAutocorr X k) = periodicAutocorr (f ∘ X) k :=
  map_periodicCrossCorr f hf X X k

/-- Hermitian shift symmetry of periodic cross-correlation: $C_{X, Y}(-k) = C_{Y, X}(k)^*$. -/
theorem periodicCrossCorr_neg (X Y : G → R) (k : G) :
    periodicCrossCorr X Y (-k) = star (periodicCrossCorr Y X k) := by
  rw [periodicCrossCorr_apply, periodicCrossCorr_apply, star_sum,
    ← Equiv.sum_comp (Equiv.addRight k)]
  refine Finset.sum_congr rfl fun g _ ↦ ?_
  simp only [Equiv.coe_addRight, add_neg_cancel_right, star_mul, star_star]

/-- Hermitian shift symmetry of periodic autocorrelation:
$\mathrm{PAF}(X, -k) = \mathrm{PAF}(X, k)^*$. -/
theorem periodicAutocorr_neg (X : G → R) (k : G) :
    periodicAutocorr X (-k) = star (periodicAutocorr X k) :=
  periodicCrossCorr_neg X X k

/-- Total-sum factorization of periodic cross-correlation:
$\sum_{k \in G} C_{X, Y}(k) = (\sum_{g \in G} X(g))(\sum_{h \in G} Y(h))^*$. -/
theorem sum_periodicCrossCorr (X Y : G → R) :
    ∑ k : G, periodicCrossCorr X Y k = (∑ g : G, X g) * star (∑ h : G, Y h) := by
  simp_rw [periodicCrossCorr_apply]
  rw [Finset.sum_comm, star_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun g _ ↦ ?_
  rw [← Finset.mul_sum]
  exact congrArg (X g * ·) (Equiv.sum_comp (Equiv.addLeft g) fun h ↦ star (Y h))

/-- Total-sum factorization of periodic autocorrelation:
$\sum_{k \in G} \mathrm{PAF}(X, k) = (\sum_{g \in G} X(g))(\sum_{g \in G} X(g))^*$. -/
theorem sum_periodicAutocorr (X : G → R) :
    ∑ k : G, periodicAutocorr X k = (∑ g : G, X g) * star (∑ g : G, X g) :=
  sum_periodicCrossCorr X X

/-- Simultaneous translation invariance of `Function.periodicCrossCorr`. -/
theorem periodicCrossCorr_translate (X Y : G → R) (a k : G) :
    periodicCrossCorr (fun g ↦ X (g + a)) (fun g ↦ Y (g + a)) k = periodicCrossCorr X Y k := by
  rw [periodicCrossCorr_apply, periodicCrossCorr_apply]
  refine Fintype.sum_equiv (Equiv.addRight a) _ _ fun g ↦ ?_
  change X (g + a) * star (Y (g + k + a)) = X (g + a) * star (Y (g + a + k))
  rw [add_right_comm]

/-- Translation invariance of `Function.periodicAutocorr`:
$\mathrm{PAF}(\tau_a X, k) = \mathrm{PAF}(X, k)$. -/
theorem periodicAutocorr_translate (X : G → R) (a k : G) :
    periodicAutocorr (fun g ↦ X (g + a)) k = periodicAutocorr X k :=
  periodicCrossCorr_translate X X a k

/-- Additive group isomorphism transport for `Function.periodicCrossCorr`:
$C_{X \circ e, Y \circ e}(h) = C_{X, Y}(e(h))$. -/
theorem periodicCrossCorr_comp_addEquiv {H : Type*} [AddCommGroup H] [Fintype H]
    (e : H ≃+ G) (X Y : G → R) (h : H) :
    periodicCrossCorr (X ∘ e) (Y ∘ e) h = periodicCrossCorr X Y (e h) := by
  rw [periodicCrossCorr_apply, periodicCrossCorr_apply]
  refine Fintype.sum_equiv e.toEquiv _ _ fun x ↦ ?_
  change X (e x) * star (Y (e (x + h))) = X (e x) * star (Y (e x + e h))
  rw [map_add]

/-- Additive group isomorphism transport for `Function.periodicAutocorr`:
$\mathrm{PAF}(X \circ e, h) = \mathrm{PAF}(X, e(h))$. -/
theorem periodicAutocorr_comp_addEquiv {H : Type*} [AddCommGroup H] [Fintype H]
    (e : H ≃+ G) (X : G → R) (h : H) :
    periodicAutocorr (X ∘ e) h = periodicAutocorr X (e h) :=
  periodicCrossCorr_comp_addEquiv e X X h

end Semiring

section CommSemiring

variable {G : Type*} [AddCommGroup G] [Fintype G] {R : Type*} [CommSemiring R] [StarRing R]

/-- Unitary left-scaling invariance of `Function.periodicAutocorr`: if `u ∈ unitary R`, then
$\mathrm{PAF}(u X, k) = \mathrm{PAF}(X, k)$. -/
theorem periodicAutocorr_mul_left_of_mem_unitary {u : R} (hu : u ∈ unitary R)
    (X : G → R) (k : G) :
    periodicAutocorr (fun g ↦ u * X g) k = periodicAutocorr X k := by
  rw [periodicAutocorr_apply, periodicAutocorr_apply]
  have hu1 : u * star u = 1 := Unitary.mul_star_self_of_mem hu
  refine Finset.sum_congr rfl fun g _ ↦ ?_
  calc (u * X g) * star (u * X (g + k))
      = (u * star u) * (X g * star (X (g + k))) := by rw [star_mul]; ring
    _ = X g * star (X (g + k)) := by rw [hu1, one_mul]

/-- Pointwise conjugation conjugates `Function.periodicAutocorr`:
$\mathrm{PAF}(X^*, k) = \mathrm{PAF}(X, k)^*$. -/
theorem periodicAutocorr_star (X : G → R) (k : G) :
    periodicAutocorr (fun g ↦ star (X g)) k = star (periodicAutocorr X k) := by
  rw [periodicAutocorr_apply, periodicAutocorr_apply, star_sum]
  exact Finset.sum_congr rfl fun g _ ↦ by rw [star_star, star_mul, star_star, mul_comm]

/-- Conjugate-reversal invariance of `Function.periodicAutocorr`:
$\mathrm{PAF}(g \mapsto X(-g)^*, k) = \mathrm{PAF}(X, k)$. -/
theorem periodicAutocorr_star_neg (X : G → R) (k : G) :
    periodicAutocorr (fun g ↦ star (X (-g))) k = periodicAutocorr X k := by
  rw [periodicAutocorr_apply, periodicAutocorr_apply]
  let e : G ≃ G := (Equiv.addRight k).trans (Equiv.neg G)
  rw [← Equiv.sum_comp e]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  have hm1 : -(e m) = m + k := by
    simp only [e, Equiv.trans_apply, Equiv.coe_addRight, Equiv.neg_apply, neg_neg]
  have hm2 : -(e m + k) = m := by rw [neg_add, hm1, add_neg_cancel_right]
  rw [hm1, hm2, star_star, mul_comm]

end CommSemiring

section TrivialStar

variable {G : Type*} [AddCommGroup G] [Fintype G]
  {R : Type*} [CommSemiring R] [StarRing R] [TrivialStar R]

/-- Under a trivial `⋆`-involution on `R`, the periodic cross-correlation of two even functions is
symmetric: $C_{X, Y}(k) = C_{Y, X}(k)$. -/
theorem Even.periodicCrossCorr_comm {X Y : G → R} (hX : Function.Even X) (hY : Function.Even Y)
    (k : G) :
    periodicCrossCorr X Y k = periodicCrossCorr Y X k := by
  rw [periodicCrossCorr_apply, periodicCrossCorr_apply]
  let e : G ≃ G := (Equiv.addRight k).trans (Equiv.neg G)
  rw [← Equiv.sum_comp e]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  change X (-(m + k)) * star (Y (-(m + k) + k)) = Y m * star (X (m + k))
  have hsub : -(m + k) + k = -m := by abel
  rw [hsub, hX (m + k), hY m, star_trivial, star_trivial, mul_comm]

/-- Under a trivial `⋆`-involution on `R`, periodic autocorrelation is an even function of the
shift: $\mathrm{PAF}(X, -k) = \mathrm{PAF}(X, k)$. -/
theorem periodicAutocorr_neg_of_trivialStar (X : G → R) (k : G) :
    periodicAutocorr X (-k) = periodicAutocorr X k := by
  rw [periodicAutocorr_neg, star_trivial]

end TrivialStar

end Function

/-! ### Positive-Frequency DFT, Power Spectral Density, Midpoint Sum, and Divisor Compression -/

namespace ZMod

section SpectralDuality

variable {ℓ : ℕ} [NeZero ℓ]

private lemma star_stdAddChar_eq (a : ZMod ℓ) :
    star (stdAddChar a : ℂ) = stdAddChar (-a) := by
  rw [stdAddChar_apply, stdAddChar_apply, AddChar.map_neg_eq_inv, Circle.coe_inv_eq_conj,
    Complex.star_def]

/-- Positive-frequency cyclic discrete Fourier transform on `ZMod ℓ`:
$\mathrm{DFT}(X, s) = \sum_{j \in \mathbb{Z}/\ell\mathbb{Z}} \zeta_\ell^{j s} X(j)$. -/
noncomputable def posDFT (X : ZMod ℓ → ℂ) (s : ZMod ℓ) : ℂ :=
  ∑ j : ZMod ℓ, (stdAddChar (j * s) : ℂ) * X j

/-- Function-level definitional formula for `ZMod.posDFT`. -/
theorem posDFT_def (X : ZMod ℓ → ℂ) :
    posDFT X = fun s ↦ ∑ j : ZMod ℓ, (stdAddChar (j * s) : ℂ) * X j := rfl

@[simp, grind =]
theorem posDFT_apply (X : ZMod ℓ → ℂ) (s : ZMod ℓ) :
    posDFT X s = ∑ j : ZMod ℓ, (stdAddChar (j * s) : ℂ) * X j := rfl

/-- Identification of `ZMod.posDFT` with Mathlib's `ZMod.dft` (`𝓕`) at negated frequency:
$\mathrm{DFT}(X, s) = (\mathcal{F} X)(-s)$. -/
theorem posDFT_eq_dft_neg (X : ZMod ℓ → ℂ) (s : ZMod ℓ) :
    posDFT X s = 𝓕 X (-s) := by
  rw [posDFT_apply, dft_apply]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [mul_neg, neg_neg, smul_eq_mul]

/-- At frequency `0`, `ZMod.posDFT X 0` equals the sum of all entries of `X`. -/
theorem posDFT_zero (X : ZMod ℓ → ℂ) :
    posDFT X 0 = ∑ j : ZMod ℓ, X j := by
  simp only [posDFT_apply, mul_zero, AddChar.map_zero_eq_one, one_mul]

/-- Power spectral density $\mathrm{PSD}(X, s) = |\mathrm{DFT}(X, s)|^2 \in \mathbb{R}$ of a
complex sequence `X : ZMod ℓ → ℂ` at frequency `s : ZMod ℓ`. -/
noncomputable def powerSpectralDensity (X : ZMod ℓ → ℂ) (s : ZMod ℓ) : ℝ :=
  Complex.normSq (posDFT X s)

/-- Function-level definitional formula for `ZMod.powerSpectralDensity`. -/
theorem powerSpectralDensity_def (X : ZMod ℓ → ℂ) :
    powerSpectralDensity X = fun s ↦ Complex.normSq (posDFT X s) := rfl

@[simp, grind =]
theorem powerSpectralDensity_apply (X : ZMod ℓ → ℂ) (s : ZMod ℓ) :
    powerSpectralDensity X s = Complex.normSq (posDFT X s) := rfl

/-- Nonnegativity of `ZMod.powerSpectralDensity`. -/
theorem powerSpectralDensity_nonneg (X : ZMod ℓ → ℂ) (s : ZMod ℓ) :
    0 ≤ powerSpectralDensity X s :=
  Complex.normSq_nonneg (posDFT X s)

/-- At frequency `0`, `ZMod.powerSpectralDensity X 0` is the squared modulus of `∑ j, X j`. -/
theorem powerSpectralDensity_zero (X : ZMod ℓ → ℂ) :
    powerSpectralDensity X 0 = Complex.normSq (∑ j : ZMod ℓ, X j) := by
  rw [powerSpectralDensity_apply, posDFT_zero]

/-- Wiener–Khinchin theorem on `ZMod ℓ`: the discrete Fourier transform `𝓕` of the periodic
autocorrelation of `X` equals its power spectral density. -/
theorem dft_periodicAutocorr (X : ZMod ℓ → ℂ) (s : ZMod ℓ) :
    𝓕 (Function.periodicAutocorr X) s = (powerSpectralDensity X s : ℂ) := by
  rw [powerSpectralDensity_apply, ← Complex.mul_conj, ← Complex.star_def, posDFT_apply, star_sum,
    Finset.sum_mul, dft_apply]
  simp_rw [Function.periodicAutocorr_apply, smul_eq_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  refine Fintype.sum_equiv (Equiv.addLeft j) _ _ fun k ↦ ?_
  change (stdAddChar (-(k * s)) : ℂ) * (X j * star (X (j + k))) =
    (stdAddChar (j * s) : ℂ) * X j * star ((stdAddChar ((j + k) * s) : ℂ) * X (j + k))
  rw [star_mul', star_stdAddChar_eq]
  have hchar : (stdAddChar (j * s) : ℂ) * stdAddChar (-((j + k) * s)) = stdAddChar (-(k * s)) := by
    rw [← AddChar.map_add_eq_mul]; congr 1; ring
  calc (stdAddChar (-(k * s)) : ℂ) * (X j * star (X (j + k)))
      = ((stdAddChar (j * s) : ℂ) * stdAddChar (-((j + k) * s))) *
          (X j * star (X (j + k))) := by rw [hchar]
    _ = (stdAddChar (j * s) : ℂ) * X j *
          (stdAddChar (-((j + k) * s)) * star (X (j + k))) := by ring

/-- Inverse Wiener–Khinchin theorem on `ZMod ℓ`: applying the inverse discrete Fourier transform
`𝓕⁻` to `ZMod.powerSpectralDensity X` recovers `Function.periodicAutocorr X`. -/
theorem invDFT_powerSpectralDensity (X : ZMod ℓ → ℂ) :
    𝓕⁻ (fun s ↦ (powerSpectralDensity X s : ℂ)) = Function.periodicAutocorr X :=
  dft.injective <| funext fun s ↦ by rw [dft.apply_symm_apply, dft_periodicAutocorr]

/-- Parseval energy identity for `ZMod.powerSpectralDensity`:
$\sum_{s \in \mathbb{Z}/\ell\mathbb{Z}} \mathrm{PSD}(X, s) =
\ell \sum_{j \in \mathbb{Z}/\ell\mathbb{Z}} |X(j)|^2$. -/
theorem sum_powerSpectralDensity (X : ZMod ℓ → ℂ) :
    ∑ s : ZMod ℓ, powerSpectralDensity X s = (ℓ : ℝ) * ∑ j : ZMod ℓ, Complex.normSq (X j) := by
  simp_rw [powerSpectralDensity_apply, posDFT_eq_dft_neg, Complex.normSq_eq_norm_sq]
  rw [Fintype.sum_equiv (Equiv.neg (ZMod ℓ)) (fun s ↦ ‖𝓕 X (-s)‖ ^ 2) (fun k ↦ ‖𝓕 X k‖ ^ 2)
    (fun _ ↦ rfl), sum_norm_dft_sq_eq]

end SpectralDuality

section MidpointSum

/-- Sum of `X` over the even residue indices $\{2t \bmod 2m : 0 \le t < m\}$ in `ZMod (2 * m)`. -/
def evenIndexSum {M : Type*} [AddCommMonoid M] (m : ℕ) (X : ZMod (2 * m) → M) : M :=
  ∑ t : Fin m, X ((2 * t.val : ℕ) : ZMod (2 * m))

/-- Sum of `X` over the odd residue indices $\{2t + 1 \bmod 2m : 0 \le t < m\}$ in
`ZMod (2 * m)`. -/
def oddIndexSum {M : Type*} [AddCommMonoid M] (m : ℕ) (X : ZMod (2 * m) → M) : M :=
  ∑ t : Fin m, X ((2 * t.val + 1 : ℕ) : ZMod (2 * m))

/-- Definitional formula for `ZMod.evenIndexSum`. -/
theorem evenIndexSum_def {M : Type*} [AddCommMonoid M] (m : ℕ) (X : ZMod (2 * m) → M) :
    evenIndexSum m X = ∑ t : Fin m, X ((2 * t.val : ℕ) : ZMod (2 * m)) := rfl

/-- Definitional formula for `ZMod.oddIndexSum`. -/
theorem oddIndexSum_def {M : Type*} [AddCommMonoid M] (m : ℕ) (X : ZMod (2 * m) → M) :
    oddIndexSum m X = ∑ t : Fin m, X ((2 * t.val + 1 : ℕ) : ZMod (2 * m)) := rfl

/-- `ZMod.evenIndexSum` commutes with additive monoid homomorphisms. -/
theorem evenIndexSum_map {M N : Type*} [AddCommMonoid M] [AddCommMonoid N] (f : M →+ N)
    (m : ℕ) (X : ZMod (2 * m) → M) :
    evenIndexSum m (fun j ↦ f (X j)) = f (evenIndexSum m X) := by
  simp only [evenIndexSum_def, map_sum]

/-- `ZMod.oddIndexSum` commutes with additive monoid homomorphisms. -/
theorem oddIndexSum_map {M N : Type*} [AddCommMonoid M] [AddCommMonoid N] (f : M →+ N)
    (m : ℕ) (X : ZMod (2 * m) → M) :
    oddIndexSum m (fun j ↦ f (X j)) = f (oddIndexSum m X) := by
  simp only [oddIndexSum_def, map_sum]

private lemma sum_range_pair_eq_sum_range_two_mul {M : Type*} [AddCommMonoid M]
    (k : ℕ) (g : ℕ → M) :
    ∑ i ∈ Finset.range k, (g (2 * i) + g (2 * i + 1)) = ∑ j ∈ Finset.range (2 * k), g j := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h2 : 2 * (k + 1) = 2 * k + 1 + 1 := by omega
    rw [Finset.sum_range_succ, ih, h2, Finset.sum_range_succ, Finset.sum_range_succ, add_assoc]

/-- Partition of the total sum over `ZMod (2 * m)` into even-index and odd-index sums. -/
theorem evenIndexSum_add_oddIndexSum {M : Type*} [AddCommMonoid M] (m : ℕ) [NeZero m]
    (X : ZMod (2 * m) → M) :
    evenIndexSum m X + oddIndexSum m X = ∑ j : ZMod (2 * m), X j := by
  rw [evenIndexSum_def, oddIndexSum_def, ← Finset.sum_add_distrib,
    Fin.sum_univ_eq_sum_range
      (fun i ↦ X ((2 * i : ℕ) : ZMod (2 * m)) + X ((2 * i + 1 : ℕ) : ZMod (2 * m))),
    sum_range_pair_eq_sum_range_two_mul m (fun j ↦ X (j : ZMod (2 * m))),
    ← sum_val_eq_sum_range (fun j ↦ X (j : ZMod (2 * m)))]
  simp only [natCast_zmod_val]

/-- Midpoint alternating-sum identity on `ZMod (2 * m)`: evaluating `ZMod.posDFT X` at the
half-period frequency `m : ZMod (2 * m)` yields `2 * evenIndexSum m X - ∑ j, X j`. -/
theorem posDFT_midpoint (m : ℕ) [NeZero m] (X : ZMod (2 * m) → ℂ) :
    posDFT X (m : ZMod (2 * m)) = 2 * evenIndexSum m X - ∑ j : ZMod (2 * m), X j := by
  rw [posDFT_apply,
    ← evenIndexSum_add_oddIndexSum m (fun j ↦ (stdAddChar (j * (m : ZMod (2 * m))) : ℂ) * X j)]
  have heven :
      evenIndexSum m (fun j ↦ (stdAddChar (j * (m : ZMod (2 * m))) : ℂ) * X j) =
        evenIndexSum m X := by
    rw [evenIndexSum_def, evenIndexSum_def]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    have h0 : ((2 * t.val : ℕ) : ZMod (2 * m)) * (m : ZMod (2 * m)) = 0 := by
      calc ((2 * t.val : ℕ) : ZMod (2 * m)) * (m : ZMod (2 * m))
          = (t.val : ZMod (2 * m)) * ((2 * m : ℕ) : ZMod (2 * m)) := by push_cast; ring
        _ = 0 := by rw [natCast_self, mul_zero]
    rw [h0, AddChar.map_zero_eq_one, one_mul]
  have hodd :
      oddIndexSum m (fun j ↦ (stdAddChar (j * (m : ZMod (2 * m))) : ℂ) * X j) =
        -oddIndexSum m X := by
    rw [oddIndexSum_def, oddIndexSum_def, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    have hm : ((2 * t.val + 1 : ℕ) : ZMod (2 * m)) * (m : ZMod (2 * m)) = (m : ZMod (2 * m)) := by
      calc ((2 * t.val + 1 : ℕ) : ZMod (2 * m)) * (m : ZMod (2 * m))
          = (t.val : ZMod (2 * m)) * ((2 * m : ℕ) : ZMod (2 * m)) + (m : ZMod (2 * m)) := by
              push_cast; ring
        _ = (m : ZMod (2 * m)) := by rw [natCast_self, mul_zero, zero_add]
    rw [hm, stdAddChar_half_period (L := 2 * m) rfl, neg_one_mul]
  rw [heven, hodd, ← evenIndexSum_add_oddIndexSum m X]
  ring

end MidpointSum

section DivisorCompression

variable {ℓ d : ℕ} [NeZero ℓ]

private lemma sum_cyclicPeriodize [NeZero (ℓ / d)] {M : Type*} [AddCommMonoid M] (hd : d ∣ ℓ)
    (X : ZMod ℓ → M) :
    ∑ m : ZMod (ℓ / d), cyclicPeriodize hd X m = ∑ j : ZMod ℓ, X j := by
  simp_rw [congrFun (cyclicPeriodize_def hd X)]
  exact Finset.sum_fiberwise_of_maps_to
    (g := fun j : ZMod ℓ ↦ castHom (Nat.div_dvd_of_dvd hd) (ZMod (ℓ / d)) j)
    (fun _ _ ↦ Finset.mem_univ _) X

/-- Cyclic periodization preserves evenness (`Function.Even`). -/
theorem even_cyclicPeriodize {M : Type*} [AddCommMonoid M] (hd : d ∣ ℓ) {X : ZMod ℓ → M}
    (hX : Function.Even X) :
    Function.Even (cyclicPeriodize hd X) := by
  intro m
  rw [congrFun (cyclicPeriodize_def hd X) (-m), congrFun (cyclicPeriodize_def hd X) m]
  set π : ZMod ℓ →+* ZMod (ℓ / d) := castHom (Nat.div_dvd_of_dvd hd) (ZMod (ℓ / d))
  refine Finset.sum_bij (fun j _ ↦ -j) ?_ ?_ ?_ fun j _ ↦ (hX j).symm
  · intro j hj
    rw [Finset.mem_filter] at hj ⊢
    exact ⟨Finset.mem_univ _, by rw [map_neg, hj.2, neg_neg]⟩
  · exact fun _ _ _ _ h ↦ neg_injective h
  · intro j hj
    rw [Finset.mem_filter] at hj
    exact ⟨-j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [map_neg, hj.2]⟩, neg_neg j⟩

/-- Coset-folding commutation for `Function.periodicCrossCorr`: periodic cross-correlation of
`d`-fold periodized sequences equals the `d`-fold periodization of their periodic
cross-correlation. -/
theorem periodicCrossCorr_cyclicPeriodize [NeZero (ℓ / d)] {R : Type*} [Semiring R] [StarRing R]
    (hd : d ∣ ℓ) (X Y : ZMod ℓ → R) :
    Function.periodicCrossCorr (cyclicPeriodize hd X) (cyclicPeriodize hd Y) =
      cyclicPeriodize hd (Function.periodicCrossCorr X Y) := by
  set π : ZMod ℓ →+* ZMod (ℓ / d) := castHom (Nat.div_dvd_of_dvd hd) (ZMod (ℓ / d))
  ext k
  rw [Function.periodicCrossCorr_apply, congrFun (cyclicPeriodize_def hd _) k]
  simp_rw [Function.periodicCrossCorr_apply]
  have hlhs :
      (∑ m : ZMod (ℓ / d), cyclicPeriodize hd X m * star (cyclicPeriodize hd Y (m + k))) =
        ∑ u : ZMod ℓ, X u * ∑ v ∈ Finset.univ.filter (fun v ↦ π v = π u + k), star (Y v) := by
    have hstep :
        (∑ m : ZMod (ℓ / d), cyclicPeriodize hd X m * star (cyclicPeriodize hd Y (m + k))) =
          ∑ m : ZMod (ℓ / d), ∑ u ∈ Finset.univ.filter (fun u ↦ π u = m),
            (X u * ∑ v ∈ Finset.univ.filter (fun v ↦ π v = π u + k), star (Y v)) := by
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [congrFun (cyclicPeriodize_def hd X) m, congrFun (cyclicPeriodize_def hd Y) (m + k),
        star_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun u hu ↦ by rw [(Finset.mem_filter.mp hu).2]
    rw [hstep]
    exact Finset.sum_fiberwise_of_maps_to (g := π) (fun _ _ ↦ Finset.mem_univ _) _
  rw [hlhs, Finset.sum_comm]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [← Finset.mul_sum]
  refine congrArg (X u * ·) (Eq.symm ?_)
  refine Finset.sum_bij (fun w _ ↦ u + w) ?_ ?_ ?_ fun _ _ ↦ rfl
  · intro w hw
    rw [Finset.mem_filter] at hw ⊢
    exact ⟨Finset.mem_univ _, by rw [map_add, hw.2]⟩
  · exact fun _ _ _ _ h ↦ add_left_cancel h
  · intro v hv
    rw [Finset.mem_filter] at hv
    refine ⟨v - u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, add_sub_cancel u v⟩
    rw [map_sub, hv.2, add_sub_cancel_left]

/-- Coset-folding commutation for `Function.periodicAutocorr`:
$\mathrm{PAF}(S_d(X), k) = S_d(\mathrm{PAF}(X, \cdot))(k)$. -/
theorem periodicAutocorr_cyclicPeriodize [NeZero (ℓ / d)] {R : Type*} [Semiring R] [StarRing R]
    (hd : d ∣ ℓ) (X : ZMod ℓ → R) :
    Function.periodicAutocorr (cyclicPeriodize hd X) =
      cyclicPeriodize hd (Function.periodicAutocorr X) :=
  periodicCrossCorr_cyclicPeriodize hd X X

/-- Half-scaled rational compressed sequence $Z_d(x)(m) = \frac{1}{2} S_d(x)(m) \in \mathbb{Q}$
of an integer sequence `x : ZMod ℓ → ℤ` for `d ∣ ℓ`. -/
def halfCompress (hd : d ∣ ℓ) (x : ZMod ℓ → ℤ) (m : ZMod (ℓ / d)) : ℚ :=
  ((cyclicPeriodize hd x m : ℤ) : ℚ) / 2

/-- Function-level definitional formula for `ZMod.halfCompress`. -/
theorem halfCompress_def (hd : d ∣ ℓ) (x : ZMod ℓ → ℤ) :
    halfCompress hd x = fun m ↦ ((cyclicPeriodize hd x m : ℤ) : ℚ) / 2 := rfl

@[simp, grind =]
theorem halfCompress_apply (hd : d ∣ ℓ) (x : ZMod ℓ → ℤ) (m : ZMod (ℓ / d)) :
    halfCompress hd x m = ((cyclicPeriodize hd x m : ℤ) : ℚ) / 2 := rfl

/-- Half-scaled integer floor-compressed sequence
$Z_d^{\mathbb{Z}}(x)(m) = \lfloor S_d(x)(m) / 2 \rfloor \in \mathbb{Z}$ of `x : ZMod ℓ → ℤ` for
`d ∣ ℓ`. -/
def halfIntCompress (hd : d ∣ ℓ) (x : ZMod ℓ → ℤ) (m : ZMod (ℓ / d)) : ℤ :=
  cyclicPeriodize hd x m / 2

/-- Function-level definitional formula for `ZMod.halfIntCompress`. -/
theorem halfIntCompress_def (hd : d ∣ ℓ) (x : ZMod ℓ → ℤ) :
    halfIntCompress hd x = fun m ↦ cyclicPeriodize hd x m / 2 := rfl

@[simp, grind =]
theorem halfIntCompress_apply (hd : d ∣ ℓ) (x : ZMod ℓ → ℤ) (m : ZMod (ℓ / d)) :
    halfIntCompress hd x m = cyclicPeriodize hd x m / 2 := rfl

/-- `ZMod.halfCompress` preserves `Function.Even`. -/
theorem even_halfCompress (hd : d ∣ ℓ) {x : ZMod ℓ → ℤ} (hx : Function.Even x) :
    Function.Even (halfCompress hd x) := fun m ↦ by
  rw [halfCompress_apply, halfCompress_apply, even_cyclicPeriodize hd hx m]

/-- `ZMod.halfIntCompress` preserves `Function.Even`. -/
theorem even_halfIntCompress (hd : d ∣ ℓ) {x : ZMod ℓ → ℤ} (hx : Function.Even x) :
    Function.Even (halfIntCompress hd x) := fun m ↦ by
  rw [halfIntCompress_apply, halfIntCompress_apply, even_cyclicPeriodize hd hx m]

/-- Total sum of `ZMod.halfCompress hd x`:
$\sum_{m \in \mathbb{Z}/(\ell/d)\mathbb{Z}} Z_d(x)(m) =
\frac{1}{2} \sum_{j \in \mathbb{Z}/\ell\mathbb{Z}} x(j)$. -/
theorem sum_halfCompress [NeZero (ℓ / d)] (hd : d ∣ ℓ) (x : ZMod ℓ → ℤ) :
    ∑ m : ZMod (ℓ / d), halfCompress hd x m = ((∑ j : ZMod ℓ, x j : ℤ) : ℚ) / 2 := by
  simp_rw [halfCompress_apply, ← Finset.sum_div, ← Int.cast_sum, sum_cyclicPeriodize hd x]

/-- Periodic autocorrelation scaling law for `ZMod.halfCompress`:
$4\, \mathrm{PAF}(Z_d(x), k) = S_d(\mathrm{PAF}(x, \cdot))(k)$ in $\mathbb{Q}$. -/
theorem four_mul_periodicAutocorr_halfCompress [NeZero (ℓ / d)] (hd : d ∣ ℓ) (x : ZMod ℓ → ℤ)
    (k : ZMod (ℓ / d)) :
    4 * Function.periodicAutocorr (halfCompress hd x) k =
      ((cyclicPeriodize hd (Function.periodicAutocorr x) k : ℤ) : ℚ) := by
  have h4 : 4 * Function.periodicAutocorr (halfCompress hd x) k =
      Function.periodicAutocorr (fun m ↦ ((cyclicPeriodize hd x m : ℤ) : ℚ)) k := by
    rw [Function.periodicAutocorr_apply, Function.periodicAutocorr_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    simp only [halfCompress_apply, star_trivial]; ring
  have hcast_per : (fun m ↦ ((cyclicPeriodize hd x m : ℤ) : ℚ)) =
      cyclicPeriodize hd (Int.castRingHom ℚ ∘ x) :=
    funext fun m ↦ (cyclicPeriodize_map hd (Int.castAddHom ℚ) x m).symm
  rw [h4, hcast_per, congrFun (periodicAutocorr_cyclicPeriodize hd (Int.castRingHom ℚ ∘ x)) k]
  change cyclicPeriodize hd (Function.periodicAutocorr (Int.castRingHom ℚ ∘ x)) k =
    Int.castAddHom ℚ (cyclicPeriodize hd (Function.periodicAutocorr x) k)
  rw [← cyclicPeriodize_map hd (Int.castAddHom ℚ) (Function.periodicAutocorr x) k]
  refine congrArg (fun f ↦ cyclicPeriodize hd f k) (funext fun j ↦ ?_)
  exact (Function.map_periodicAutocorr (Int.castRingHom ℚ) (fun _ ↦ rfl) x j).symm

/-- For an even divisor `d ∣ ℓ` and any `{1, -1}`-valued sequence `x : ZMod ℓ → ℤ`, every entry of
`ZMod.cyclicPeriodize hd x` is an even integer. -/
theorem even_cyclicPeriodize_apply_of_sign (hd : d ∣ ℓ) (hd_even : Even d) {x : ZMod ℓ → ℤ}
    (hx : ∀ j, x j = 1 ∨ x j = -1) (m : ZMod (ℓ / d)) :
    Even (cyclicPeriodize hd x m) := by
  rw [cyclicPeriodize_apply]
  set f : Fin d → ZMod ℓ := fun t ↦ (m.val : ZMod ℓ) + (t.val : ZMod ℓ) * ((ℓ / d : ℕ) : ZMod ℓ)
  have hrew : (∑ t : Fin d, x (f t)) =
      2 * (∑ t : Fin d, if x (f t) = 1 then (1 : ℤ) else 0) - (d : ℤ) := by
    have h1 : ∀ t : Fin d, x (f t) = 2 * (if x (f t) = 1 then (1 : ℤ) else 0) - 1 := fun t ↦ by
      rcases hx (f t) with hp | hn <;> [rw [hp]; rw [hn]] <;> norm_num
    rw [Finset.sum_congr rfl fun t _ ↦ h1 t, Finset.sum_sub_distrib, ← Finset.mul_sum,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_one]
  obtain ⟨s, rfl⟩ := hd_even
  refine ⟨(∑ t : Fin (s + s), if x (f t) = 1 then (1 : ℤ) else 0) - s, ?_⟩
  rw [hrew]; push_cast; ring

/-- When `d` is even and `x` takes values in `{1, -1}`, `ZMod.halfIntCompress hd x m` casts to
`ZMod.halfCompress hd x m` in `ℚ`. -/
theorem cast_halfIntCompress_eq_halfCompress (hd : d ∣ ℓ) (hd_even : Even d) {x : ZMod ℓ → ℤ}
    (hx : ∀ j, x j = 1 ∨ x j = -1) (m : ZMod (ℓ / d)) :
    (halfIntCompress hd x m : ℚ) = halfCompress hd x m := by
  obtain ⟨r, hr⟩ := even_cyclicPeriodize_apply_of_sign hd hd_even hx m
  rw [halfIntCompress_apply, halfCompress_apply, hr]
  have hdiv : (r + r) / 2 = r := by omega
  rw [hdiv]; push_cast; ring

/-- When `d` is even and `x` takes values in `{1, -1}`, every entry of `ZMod.halfIntCompress hd x`
has absolute value at most `d / 2`. -/
theorem abs_halfIntCompress_le (hd : d ∣ ℓ) (hd_even : Even d) {x : ZMod ℓ → ℤ}
    (hx : ∀ j, x j = 1 ∨ x j = -1) (m : ZMod (ℓ / d)) :
    |halfIntCompress hd x m| ≤ (d : ℤ) / 2 := by
  have habs_per : |cyclicPeriodize hd x m| ≤ (d : ℤ) := by
    rw [cyclicPeriodize_apply]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have h1 : ∀ t : Fin d,
        |x ((m.val : ZMod ℓ) + (t.val : ZMod ℓ) * ((ℓ / d : ℕ) : ZMod ℓ))| ≤ (1 : ℤ) := fun t ↦ by
      rcases hx ((m.val : ZMod ℓ) + (t.val : ZMod ℓ) * ((ℓ / d : ℕ) : ZMod ℓ)) with hp | hn <;>
        [rw [hp]; rw [hn]] <;> norm_num
    exact (Finset.sum_le_sum fun t _ ↦ h1 t).trans (by simp)
  obtain ⟨r, hr⟩ := even_cyclicPeriodize_apply_of_sign hd hd_even hx m
  obtain ⟨s, rfl⟩ := hd_even
  rw [halfIntCompress_apply, hr]
  rw [hr] at habs_per
  have hr2 : (r + r) / 2 = r := by omega
  have hs2 : (((s + s : ℕ) : ℤ)) / 2 = s := by push_cast; omega
  rw [hr2, hs2]
  rw [abs_le] at habs_per ⊢
  push_cast at habs_per; omega

/-- When `d` is even and `x` takes values in `{1, -1}`, casting the integer periodic
autocorrelation of `ZMod.halfIntCompress hd x` to `ℚ` agrees with that of
`ZMod.halfCompress hd x`. -/
theorem periodicAutocorr_halfIntCompress_cast [NeZero (ℓ / d)] (hd : d ∣ ℓ) (hd_even : Even d)
    {x : ZMod ℓ → ℤ} (hx : ∀ j, x j = 1 ∨ x j = -1) (k : ZMod (ℓ / d)) :
    ((Function.periodicAutocorr (halfIntCompress hd x) k : ℤ) : ℚ) =
      Function.periodicAutocorr (halfCompress hd x) k := by
  have hfun : Int.castRingHom ℚ ∘ halfIntCompress hd x = halfCompress hd x :=
    funext fun m ↦ cast_halfIntCompress_eq_halfCompress hd hd_even hx m
  change Int.castRingHom ℚ (Function.periodicAutocorr (halfIntCompress hd x) k) =
    Function.periodicAutocorr (halfCompress hd x) k
  rw [Function.map_periodicAutocorr (Int.castRingHom ℚ) (fun _ ↦ rfl), hfun]

/-- Integer autocorrelation compression identity when `d` is even and `x` takes values in
`{1, -1}`: $4\, \mathrm{PAF}(Z_d^{\mathbb{Z}}(x), k) = S_d(\mathrm{PAF}(x, \cdot))(k)$ in `ℤ`. -/
theorem four_mul_periodicAutocorr_halfIntCompress [NeZero (ℓ / d)] (hd : d ∣ ℓ) (hd_even : Even d)
    {x : ZMod ℓ → ℤ} (hx : ∀ j, x j = 1 ∨ x j = -1) (k : ZMod (ℓ / d)) :
    4 * Function.periodicAutocorr (halfIntCompress hd x) k =
      cyclicPeriodize hd (Function.periodicAutocorr x) k := by
  refine Int.cast_injective (α := ℚ) ?_
  rw [Int.cast_mul, Int.cast_ofNat, periodicAutocorr_halfIntCompress_cast hd hd_even hx k,
    four_mul_periodicAutocorr_halfCompress hd x k]

end DivisorCompression

end ZMod

/-! ### Supplementary Difference Families and Signed Binary Indicator Sequences -/

namespace Finset

section SupplementaryDifferenceFamily

section Basic

variable {G : Type*} [AddCommGroup G] [DecidableEq G] {ι : Type*} [Fintype ι]

/-- A finite family of subsets `B : ι → Finset G` in an additive abelian group `G` is a
supplementary difference family with block-size profile `κ : ι → ℕ` and difference multiplicity
`lam : ℕ` if `#(B i) = κ i` for all `i : ι` and every nonzero `g : G` satisfies
`∑ i : ι, addDiffCount (B i) (B i) g = lam`. -/
def IsSupplementaryDifferenceFamily (B : ι → Finset G) (κ : ι → ℕ) (lam : ℕ) : Prop :=
  (∀ i, #(B i) = κ i) ∧ ∀ g : G, g ≠ 0 → ∑ i : ι, addDiffCount (B i) (B i) g = lam

/-- Definitional formula for `Finset.IsSupplementaryDifferenceFamily`. -/
theorem isSupplementaryDifferenceFamily_def (B : ι → Finset G) (κ : ι → ℕ) (lam : ℕ) :
    IsSupplementaryDifferenceFamily B κ lam =
      ((∀ i, #(B i) = κ i) ∧ ∀ g : G, g ≠ 0 → ∑ i : ι, addDiffCount (B i) (B i) g = lam) := rfl

@[simp, grind =]
theorem isSupplementaryDifferenceFamily_iff {B : ι → Finset G} {κ : ι → ℕ} {lam : ℕ} :
    IsSupplementaryDifferenceFamily B κ lam ↔
      (∀ i, #(B i) = κ i) ∧ ∀ g : G, g ≠ 0 → ∑ i : ι, addDiffCount (B i) (B i) g = lam := Iff.rfl

/-- Block-size projection for `Finset.IsSupplementaryDifferenceFamily`. -/
theorem IsSupplementaryDifferenceFamily.card_eq {B : ι → Finset G} {κ : ι → ℕ} {lam : ℕ}
    (hB : IsSupplementaryDifferenceFamily B κ lam) (i : ι) : #(B i) = κ i := hB.1 i

/-- Nonzero difference-sum projection for `Finset.IsSupplementaryDifferenceFamily`. -/
theorem IsSupplementaryDifferenceFamily.sum_addDiffCount_eq {B : ι → Finset G} {κ : ι → ℕ}
    {lam : ℕ} (hB : IsSupplementaryDifferenceFamily B κ lam) {g : G} (hg : g ≠ 0) :
    ∑ i : ι, addDiffCount (B i) (B i) g = lam := hB.2 g hg

/-- Independent block translations `B i ↦ (B i).image (· + a i)` preserve
`Finset.IsSupplementaryDifferenceFamily`. -/
theorem IsSupplementaryDifferenceFamily.image_add_right {B : ι → Finset G} {κ : ι → ℕ} {lam : ℕ}
    (hB : IsSupplementaryDifferenceFamily B κ lam) (a : ι → G) :
    IsSupplementaryDifferenceFamily (fun i ↦ (B i).image (· + a i)) κ lam := by
  refine ⟨fun i ↦ ?_, fun g hg ↦ ?_⟩
  · rw [card_image_of_injective (B i) (add_left_injective (a i)), hB.card_eq i]
  · simp_rw [addDiffCount_image_add_right]; exact hB.sum_addDiffCount_eq hg

/-- Simultaneous transport along an additive group isomorphism `e : G ≃+ H` preserves and reflects
`Finset.IsSupplementaryDifferenceFamily`. -/
theorem _root_.AddEquiv.isSupplementaryDifferenceFamily_map_iff {H : Type*} [AddCommGroup H]
    [DecidableEq H] (e : G ≃+ H) {B : ι → Finset G} {κ : ι → ℕ} {lam : ℕ} :
    IsSupplementaryDifferenceFamily (fun i ↦ (B i).map e.toEmbedding) κ lam ↔
      IsSupplementaryDifferenceFamily B κ lam := by
  simp only [isSupplementaryDifferenceFamily_iff, card_map]
  refine and_congr_right fun _ ↦ ⟨fun h g hg ↦ ?_, fun h g' hg' ↦ ?_⟩
  · have heg : e g ≠ 0 := fun h0 ↦ hg (e.injective (h0.trans (map_zero e).symm))
    simpa only [addDiffCount_map_addEquiv] using h (e g) heg
  · have hsymm : e.symm g' ≠ 0 := fun h0 ↦ hg' (e.symm.injective (h0.trans (map_zero e.symm).symm))
    rw [← e.apply_symm_apply g']
    simpa only [addDiffCount_map_addEquiv] using h (e.symm g') hsymm

/-- Forward transport of `Finset.IsSupplementaryDifferenceFamily` along `e : G ≃+ H`. -/
theorem IsSupplementaryDifferenceFamily.map_addEquiv {H : Type*} [AddCommGroup H] [DecidableEq H]
    {B : ι → Finset G} {κ : ι → ℕ} {lam : ℕ}
    (hB : IsSupplementaryDifferenceFamily B κ lam) (e : G ≃+ H) :
    IsSupplementaryDifferenceFamily (fun i ↦ (B i).map e.toEmbedding) κ lam :=
  e.isSupplementaryDifferenceFamily_map_iff.mpr hB

end Basic

/-- Parameter double-counting identity for a supplementary difference family in a finite group:
$\sum_{i \in \iota} \kappa(i)(\kappa(i) - 1) = \lambda (|G| - 1)$. -/
theorem IsSupplementaryDifferenceFamily.sum_mul_sub_one_eq {G : Type*} [AddCommGroup G] [Fintype G]
    [DecidableEq G] {ι : Type*} [Fintype ι] {B : ι → Finset G} {κ : ι → ℕ} {lam : ℕ}
    (hB : IsSupplementaryDifferenceFamily B κ lam) :
    ∑ i : ι, κ i * (κ i - 1) = lam * (Fintype.card G - 1) := by
  have hblock : ∀ i : ι,
      κ i * (κ i - 1) = ∑ g ∈ (univ : Finset G).erase 0, addDiffCount (B i) (B i) g := fun i ↦ by
    rw [← hB.card_eq i, sum_addDiffCount_erase_zero]
  simp_rw [hblock]
  rw [Finset.sum_comm]
  calc ∑ g ∈ (univ : Finset G).erase 0, ∑ i : ι, addDiffCount (B i) (B i) g
      = ∑ _g ∈ (univ : Finset G).erase 0, lam :=
          Finset.sum_congr rfl fun g hg ↦ hB.sum_addDiffCount_eq (mem_erase.mp hg).1
    _ = (Fintype.card G - 1) * lam := by
          rw [sum_const, card_erase_of_mem (mem_univ (0 : G)), card_univ, smul_eq_mul]
    _ = lam * (Fintype.card G - 1) := Nat.mul_comm _ _

end SupplementaryDifferenceFamily

section SignedIndicatorBridge

/-- Signed binary indicator sequence $u_D(g) = -1$ for $g \in D$ and $u_D(g) = 1$ for $g \notin D$
(equivalently $u_D = 1 - 2 \mathbf{1}_D$). -/
def signedIndicatorSeq {G : Type*} [DecidableEq G] (D : Finset G) (g : G) : ℤ :=
  if g ∈ D then -1 else 1

/-- Function-level definitional formula for `Finset.signedIndicatorSeq`. -/
theorem signedIndicatorSeq_def {G : Type*} [DecidableEq G] (D : Finset G) :
    signedIndicatorSeq D = fun g ↦ if g ∈ D then (-1 : ℤ) else 1 := rfl

@[simp, grind =]
theorem signedIndicatorSeq_apply {G : Type*} [DecidableEq G] (D : Finset G) (g : G) :
    signedIndicatorSeq D g = if g ∈ D then -1 else 1 := rfl

/-- Negative-support subset $D_x = \{g \in G : x(g) = -1\}$ of an integer sequence `x : G → ℤ`. -/
def negSupportFinset {G : Type*} [Fintype G] (x : G → ℤ) : Finset G :=
  univ.filter fun g ↦ x g = -1

/-- Definitional formula for `Finset.negSupportFinset`. -/
theorem negSupportFinset_def {G : Type*} [Fintype G] (x : G → ℤ) :
    negSupportFinset x = univ.filter fun g ↦ x g = -1 := rfl

@[simp, grind =]
theorem mem_negSupportFinset {G : Type*} [Fintype G] {x : G → ℤ} {g : G} :
    g ∈ negSupportFinset x ↔ x g = -1 := by
  simp only [negSupportFinset_def, mem_filter, mem_univ, true_and]

/-- Every entry of `Finset.signedIndicatorSeq D` equals `1` or `-1`. -/
theorem signedIndicatorSeq_eq_one_or_neg_one {G : Type*} [DecidableEq G] (D : Finset G) (g : G) :
    signedIndicatorSeq D g = 1 ∨ signedIndicatorSeq D g = -1 := by
  rw [signedIndicatorSeq_apply]
  split_ifs
  · exact Or.inr rfl
  · exact Or.inl rfl

/-- Left-inverse law: the negative-support subset of `Finset.signedIndicatorSeq D` is `D`. -/
@[simp]
theorem negSupportFinset_signedIndicatorSeq {G : Type*} [Fintype G] [DecidableEq G]
    (D : Finset G) :
    negSupportFinset (signedIndicatorSeq D) = D := by
  ext g
  rw [mem_negSupportFinset, signedIndicatorSeq_apply]
  split_ifs with hg <;> simp [hg]

/-- Right-inverse law: for any `{1, -1}`-valued sequence `x : G → ℤ`, the signed binary indicator
of `Finset.negSupportFinset x` recovers `x`. -/
theorem signedIndicatorSeq_negSupportFinset {G : Type*} [Fintype G] [DecidableEq G] {x : G → ℤ}
    (hx : ∀ g, x g = 1 ∨ x g = -1) :
    signedIndicatorSeq (negSupportFinset x) = x := by
  ext g
  simp only [signedIndicatorSeq_apply, mem_negSupportFinset]
  rcases hx g with h1 | hm1
  · rw [h1]; norm_num
  · rw [hm1]; norm_num

private lemma sum_ite_mem_eq_card {G : Type*} [Fintype G] [DecidableEq G] (D : Finset G) :
    (∑ g : G, if g ∈ D then (1 : ℤ) else 0) = (#D : ℤ) := by
  have hfilt : (univ : Finset G).filter (· ∈ D) = D := by ext g; simp
  rw [← sum_filter, hfilt, sum_const, nsmul_one]

/-- Total sum of `Finset.signedIndicatorSeq D`:
$\sum_{g \in G} u_D(g) = |G| - 2 |D|$. -/
theorem sum_signedIndicatorSeq {G : Type*} [Fintype G] [DecidableEq G] (D : Finset G) :
    ∑ g : G, signedIndicatorSeq D g = (Fintype.card G : ℤ) - 2 * (#D : ℤ) := by
  have hlin : ∀ g : G, signedIndicatorSeq D g = 1 - 2 * (if g ∈ D then (1 : ℤ) else 0) := fun g ↦ by
    rw [signedIndicatorSeq_apply]; split_ifs <;> norm_num
  simp_rw [hlin, sum_sub_distrib, ← mul_sum, sum_ite_mem_eq_card, sum_const, card_univ, nsmul_one]

/-- `Finset.signedIndicatorSeq D` is even (`Function.Even`) if and only if `D` is negation-closed
(`Finset.IsNegClosed`). -/
theorem even_signedIndicatorSeq_iff {G : Type*} [AddGroup G] [DecidableEq G] (D : Finset G) :
    Function.Even (signedIndicatorSeq D) ↔ D.IsNegClosed := by
  rw [isNegClosed_iff]
  constructor
  · intro heven g hg
    have h := heven g
    by_contra hnot
    simp only [signedIndicatorSeq_apply, hg, hnot, ↓reduceIte] at h
    omega
  · intro hneg g
    rw [signedIndicatorSeq_apply, signedIndicatorSeq_apply]
    have hiff : -g ∈ D ↔ g ∈ D := ⟨fun h ↦ neg_neg g ▸ hneg h, fun h ↦ hneg h⟩
    by_cases hg : g ∈ D <;> simp [hiff, hg]

/-- For a `{1, -1}`-valued sequence `x : G → ℤ`, `Finset.negSupportFinset x` is negation-closed
if and only if `x` is even (`Function.Even`). -/
theorem isNegClosed_negSupportFinset_iff {G : Type*} [AddGroup G] [Fintype G] {x : G → ℤ}
    (hx : ∀ g, x g = 1 ∨ x g = -1) :
    (negSupportFinset x).IsNegClosed ↔ Function.Even x := by
  classical
  conv_rhs => rw [← signedIndicatorSeq_negSupportFinset hx]
  exact (even_signedIndicatorSeq_iff (negSupportFinset x)).symm

private lemma card_filter_mem_and_add_mem_eq_addDiffCount {G : Type*} [AddCommGroup G] [Fintype G]
    [DecidableEq G] (D : Finset G) (k : G) :
    #(univ.filter fun g : G ↦ g ∈ D ∧ g + k ∈ D) = addDiffCount D D k := by
  rw [addDiffCount_def]
  refine card_bij (fun g _ ↦ (g + k, g)) ?_ (fun _ _ _ _ h ↦ congrArg Prod.snd h) ?_
  · intro g hg
    rw [mem_filter] at hg ⊢
    exact ⟨mem_product.mpr ⟨hg.2.2, hg.2.1⟩, add_neg_cancel_comm g k⟩
  · rintro ⟨a, b⟩ hp
    rw [mem_filter, mem_product] at hp
    have hab : b + k = a := by rw [← hp.2]; abel
    exact ⟨b, mem_filter.mpr ⟨mem_univ b, hp.1.2, hab ▸ hp.1.1⟩, Prod.ext hab rfl⟩

/-- Exact periodic autocorrelation formula for `Finset.signedIndicatorSeq D` at every shift
`k : G`: $\mathrm{PAF}(u_D, k) = |G| - 4 |D| + 4\, \mathrm{dc}_G(D, D; k)$. -/
theorem periodicAutocorr_signedIndicatorSeq {G : Type*} [AddCommGroup G] [Fintype G]
    [DecidableEq G] (D : Finset G) (k : G) :
    Function.periodicAutocorr (signedIndicatorSeq D) k =
      (Fintype.card G : ℤ) - 4 * (#D : ℤ) + 4 * (addDiffCount D D k : ℤ) := by
  set ind : G → ℤ := fun g ↦ if g ∈ D then 1 else 0
  have hlin : ∀ g : G, signedIndicatorSeq D g = 1 - 2 * ind g := fun g ↦ by
    simp only [signedIndicatorSeq_apply, ind]; split_ifs <;> norm_num
  have hshift : (∑ g : G, ind (g + k)) = (#D : ℤ) := by
    rw [Fintype.sum_equiv (Equiv.addRight k) (fun g ↦ ind (g + k)) ind (fun _ ↦ rfl)]
    exact sum_ite_mem_eq_card D
  have hprod : (∑ g : G, ind g * ind (g + k)) = (addDiffCount D D k : ℤ) := by
    have hite : ∀ g : G, ind g * ind (g + k) = if g ∈ D ∧ g + k ∈ D then 1 else 0 := fun g ↦ by
      simp only [ind]; by_cases hg : g ∈ D <;> by_cases hgk : g + k ∈ D <;> simp [hg, hgk]
    simp_rw [hite]
    rw [← sum_filter, sum_const, nsmul_one, card_filter_mem_and_add_mem_eq_addDiffCount]
  rw [Function.periodicAutocorr_apply]
  have hexpand :
      (∑ g : G, signedIndicatorSeq D g * star (signedIndicatorSeq D (g + k))) =
        (∑ _g : G, (1 : ℤ)) - 2 * (∑ g : G, ind g) - 2 * (∑ g : G, ind (g + k)) +
          4 * (∑ g : G, ind g * ind (g + k)) := by
    simp_rw [star_trivial, hlin]
    have hterm : ∀ g : G, (1 - 2 * ind g) * (1 - 2 * ind (g + k)) =
        1 - 2 * ind g - 2 * ind (g + k) + 4 * (ind g * ind (g + k)) := fun _ ↦ by ring
    simp_rw [hterm, sum_add_distrib, sum_sub_distrib, ← mul_sum]
  rw [hexpand, sum_const, card_univ, nsmul_one, sum_ite_mem_eq_card D, hshift, hprod]
  ring

/-- Periodic autocorrelation formula for an arbitrary `{1, -1}`-valued sequence `x : G → ℤ` in
terms of its negative-support subset `Finset.negSupportFinset x`. -/
theorem periodicAutocorr_eq_of_sign {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    {x : G → ℤ} (hx : ∀ g, x g = 1 ∨ x g = -1) (k : G) :
    Function.periodicAutocorr x k =
      (Fintype.card G : ℤ) - 4 * (#(negSupportFinset x) : ℤ) +
        4 * (addDiffCount (negSupportFinset x) (negSupportFinset x) k : ℤ) := by
  conv_lhs => rw [← signedIndicatorSeq_negSupportFinset hx]
  exact periodicAutocorr_signedIndicatorSeq (negSupportFinset x) k

/-- Equivalence between `Finset.IsSupplementaryDifferenceFamily B κ lam` and constant off-origin
total periodic autocorrelation of the associated signed binary indicator sequences. -/
theorem isSupplementaryDifferenceFamily_iff_sum_periodicAutocorr_signedIndicatorSeq
    {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G] {ι : Type*} [Fintype ι]
    (B : ι → Finset G) (κ : ι → ℕ) (lam : ℕ) :
    IsSupplementaryDifferenceFamily B κ lam ↔
      (∀ i, #(B i) = κ i) ∧
        ∀ k : G, k ≠ 0 →
          ∑ i : ι, Function.periodicAutocorr (signedIndicatorSeq (B i)) k =
            (Fintype.card ι : ℤ) * (Fintype.card G : ℤ) - 4 * (∑ i : ι, (κ i : ℤ)) +
              4 * (lam : ℤ) := by
  rw [isSupplementaryDifferenceFamily_iff]
  refine and_congr_right fun hκ ↦ forall_congr' fun k ↦ imp_congr_right fun _ ↦ ?_
  simp_rw [periodicAutocorr_signedIndicatorSeq, hκ]
  have hcast : (∑ i : ι, (addDiffCount (B i) (B i) k : ℤ)) =
      ((∑ i : ι, addDiffCount (B i) (B i) k : ℕ) : ℤ) := (Nat.cast_sum _ _).symm
  rw [sum_add_distrib, sum_sub_distrib, ← mul_sum, ← mul_sum, sum_const, card_univ, nsmul_eq_mul,
    hcast]
  omega

end SignedIndicatorBridge

section Witnesses

/-- Reversibility (`Finset.IsNegClosed`) of both blocks `B₀ = {1, 4}` and `B₁ = {2, 3}` in
`ZMod 5`. -/
theorem isNegClosed_zmod_five_sdf_blocks :
    ∀ i : Fin 2, (![({1, 4} : Finset (ZMod 5)), ({2, 3} : Finset (ZMod 5))] i).IsNegClosed := by
  intro i
  fin_cases i <;> (rw [isNegClosed_iff]; decide)

/-- Positive witness on `ZMod 5`: `B₀ = {1, 4}` and `B₁ = {2, 3}` form a
`(5; (2, 2); 1)`-supplementary difference family. -/
theorem isSupplementaryDifferenceFamily_zmod_five :
    IsSupplementaryDifferenceFamily
      (![({1, 4} : Finset (ZMod 5)), ({2, 3} : Finset (ZMod 5))]) ![2, 2] 1 := by
  rw [isSupplementaryDifferenceFamily_iff]
  refine ⟨fun i ↦ by fin_cases i <;> decide, fun g hg ↦ ?_⟩
  fin_cases g
  · exact False.elim (hg rfl)
  all_goals
    simp only [Fin.sum_univ_two, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one]
    decide

/-- Negative witness on `ZMod 5`: the repeated two-block family `({1, 4}, {1, 4})` is not a
supplementary difference family for any `lam : ℕ`. -/
theorem not_isSupplementaryDifferenceFamily_repeated_zmod_five (lam : ℕ) :
    ¬ IsSupplementaryDifferenceFamily
      (![({1, 4} : Finset (ZMod 5)), ({1, 4} : Finset (ZMod 5))]) ![2, 2] lam := by
  intro h
  let F : Fin 2 → Finset (ZMod 5) := ![({1, 4} : Finset (ZMod 5)), ({1, 4} : Finset (ZMod 5))]
  have h1 := h.sum_addDiffCount_eq (g := (1 : ZMod 5)) (by decide)
  have h2 := h.sum_addDiffCount_eq (g := (2 : ZMod 5)) (by decide)
  have hc1 : (∑ i : Fin 2, addDiffCount (F i) (F i) 1) = 0 := by
    simp only [F, Fin.sum_univ_two, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one]; decide
  have hc2 : (∑ i : Fin 2, addDiffCount (F i) (F i) 2) = 2 := by
    simp only [F, Fin.sum_univ_two, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one]; decide
  rw [hc1] at h1; rw [hc2] at h2; omega

end Witnesses

end Finset
