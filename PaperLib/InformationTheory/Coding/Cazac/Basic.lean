module

public import Mathlib.Analysis.Fourier.ZMod

/-!
# Periodic Correlation, CAZAC Sequences, and Spectral Duality on `ZMod N`

On the finite cyclic group $\mathbb{Z}/N\mathbb{Z}$ (`ZMod N`), a complex sequence
$x \colon \mathbb{Z}/N\mathbb{Z} \to \mathbb{C}$ is a constant-amplitude zero-autocorrelation
(CAZAC) sequence if every entry has unit modulus $\|x(k)\| = 1$ and its periodic autocorrelation
$\theta_x(d) = \sum_{k \in \mathbb{Z}/N\mathbb{Z}} x(k)\,\overline{x(k + d)}$ vanishes at every
non-zero cyclic lag $d \neq 0$. Building on `Mathlib.Analysis.Fourier.ZMod` (`ZMod.dft`, denoted
`𝓕`, and `ZMod.stdAddChar`), this module develops:

1. **Periodic correlation and CAZAC predicates**:
   periodic cross-correlation `PaperLib.ZMod.periodicCrossCorr`, periodic autocorrelation
   `PaperLib.ZMod.periodicAutoCorr`, unit-modulus amplitude `PaperLib.ZMod.IsConstantAmplitude`,
   zero off-origin periodic autocorrelation `PaperLib.ZMod.IsZeroAutoCorr`, and
   `PaperLib.ZMod.IsCazac`, together with sesquilinear algebra, conjugate reflection symmetry,
   zero-lag $\ell^2$ energy, and the constant-amplitude cross-correlation bound
   $\|\theta_{x,y}(d)\| \le N$.
2. **Discrete Wiener–Khinchin identity and Benedetto's spectral duality**:
   $(\mathcal{F}\theta_{x,y})(k) = (\mathcal{F}x)(-k)\,\overline{(\mathcal{F}y)(-k)}$
   (`PaperLib.ZMod.dft_periodicCrossCorr`), the ZAC spectral flatness criterion
   $\theta_x(d) = 0\;(\forall d \neq 0) \iff \|(\mathcal{F}x)(k)\|^2 = \sum_j \|x(j)\|^2$
   (`PaperLib.ZMod.isZeroAutoCorr_iff_norm_dft_sq_eq_sum`), spectral characterizations of CAZAC
   sequences (`PaperLib.ZMod.isCazac_iff_isConstantAmplitude_and_dft_mul_star`,
   `PaperLib.ZMod.isCazac_iff_isConstantAmplitude_and_norm_dft`), and closure of
   `PaperLib.ZMod.IsCazac` under the normalized unitary discrete Fourier transform
   $k \mapsto N^{-1/2}(\mathcal{F}x)(k)$ (`PaperLib.ZMod.IsCazac.inv_sqrt_mul_dft`).
3. **Classical CAZAC symmetry group and length-$4$ benchmark witnesses**:
   invariance and two-sided equivalences of `PaperLib.ZMod.IsCazac` under unit-modulus scalar
   rotation, cyclic translation, unit and coprime integer decimation, linear frequency modulation
   by `ZMod.stdAddChar`, and complex conjugation, together with the positive biphase witness
   `PaperLib.ZMod.biphaseFour` ($(1, 1, 1, -1)$ on `ZMod 4`) and the negative constant-one witness
   on `ZMod 4`.

## Main declarations

* `PaperLib.ZMod.periodicCrossCorr`, `PaperLib.ZMod.periodicAutoCorr`: periodic cross-correlation
  and autocorrelation on `ZMod N → ℂ`.
* `PaperLib.ZMod.IsConstantAmplitude`, `PaperLib.ZMod.IsZeroAutoCorr`, `PaperLib.ZMod.IsCazac`:
  constant-amplitude, ZAC, and CAZAC sequence predicates on `ZMod N → ℂ`.
* `PaperLib.ZMod.dft_periodicCrossCorr`, `PaperLib.ZMod.dft_periodicAutoCorr`,
  `PaperLib.ZMod.dft_periodicAutoCorr_neg`: discrete Wiener–Khinchin identities.
* `PaperLib.ZMod.isZeroAutoCorr_iff_norm_dft_sq_eq_sum`,
  `PaperLib.ZMod.IsConstantAmplitude.isZeroAutoCorr_iff_dft_mul_star`,
  `PaperLib.ZMod.isCazac_iff_isConstantAmplitude_and_dft_mul_star`,
  `PaperLib.ZMod.isCazac_iff_isConstantAmplitude_and_norm_dft`,
  `PaperLib.ZMod.IsCazac.inv_sqrt_mul_dft`: spectral flatness characterizations and Fourier
  self-duality of CAZAC sequences.
* `PaperLib.ZMod.IsCazac.const_mul`, `PaperLib.ZMod.IsCazac.comp_add_right`,
  `PaperLib.ZMod.IsCazac.comp_unit_mul`, `PaperLib.ZMod.IsCazac.comp_intCast_mul`,
  `PaperLib.ZMod.IsCazac.mul_stdAddChar`, `PaperLib.ZMod.IsCazac.star`:
  CAZAC-preserving symmetries.
* `PaperLib.ZMod.biphaseFour`, `PaperLib.ZMod.isCazac_biphaseFour`,
  `PaperLib.ZMod.isConstantAmplitude_const_one`, `PaperLib.ZMod.not_isCazac_const_one`: concrete
  positive and negative witnesses on `ZMod 4`.

## References

* Fredrik Berggren, Branislav M. Popovic, *Permutation Polynomial Interleaved Zadoff-Chu
  Sequences*, arXiv:2306.15945 (2023) (source licensed under CC BY 4.0).
-/

public section

open scoped BigOperators ZMod

namespace PaperLib.ZMod

open _root_.ZMod

/-! ### Private Complex Norm and Character Helpers -/

section PrivateHelpers

private lemma mul_star_eq_ofReal_norm_sq (z : ℂ) :
    z * star z = ((‖z‖ : ℝ) : ℂ) ^ 2 := by
  change z * starRingEnd ℂ z = ((‖z‖ : ℝ) : ℂ) ^ 2
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  push_cast
  rfl

private lemma mul_star_eq_one_iff_norm_eq_one {z : ℂ} :
    z * star z = 1 ↔ ‖z‖ = 1 := by
  rw [mul_star_eq_ofReal_norm_sq]
  constructor
  · intro h
    have hreal : ‖z‖ ^ 2 = 1 := by exact_mod_cast h
    have hsq : ‖z‖ ^ 2 = 1 ^ 2 := by simpa using hreal
    exact (sq_eq_sq₀ (norm_nonneg z) zero_le_one).mp hsq
  · intro h
    rw [h]
    simp

private lemma star_stdAddChar {N : ℕ} [NeZero N] (a : ZMod N) :
    star (stdAddChar a) = stdAddChar (-a) := by
  have hnorm : ‖stdAddChar a‖ = 1 := (stdAddChar (N := N)).norm_apply a
  have hne : stdAddChar a ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at hnorm
    exact zero_ne_one hnorm
  apply mul_left_cancel₀ hne
  rw [mul_star_eq_one_iff_norm_eq_one.mpr hnorm, ← AddChar.map_add_eq_mul, add_neg_cancel,
    AddChar.map_zero_eq_one]

private lemma isUnit_intCast_of_gcd_one {N : ℕ} {f₁ : ℤ} (hf₁ : Int.gcd f₁ N = 1) :
    IsUnit (f₁ : ZMod N) := by
  have hbez := Int.gcd_eq_gcd_ab f₁ N
  rw [hf₁, Nat.cast_one] at hbez
  have hcast : ((1 : ℤ) : ZMod N) = ((f₁ * Int.gcdA f₁ N + ↑N * Int.gcdB f₁ N : ℤ) : ZMod N) :=
    congrArg Int.cast hbez
  push_cast at hcast
  rw [ZMod.natCast_self, zero_mul, add_zero] at hcast
  exact IsUnit.of_mul_eq_one (Int.gcdA f₁ N : ZMod N) hcast.symm

end PrivateHelpers

/-! ### Constant-Amplitude Sequences -/

section ConstantAmplitude

variable {N : ℕ}

/-- A complex sequence `x : ZMod N → ℂ` has constant unit amplitude if `‖x k‖ = 1` at every index
`k : ZMod N`. -/
def IsConstantAmplitude (x : ZMod N → ℂ) : Prop :=
  ∀ k : ZMod N, ‖x k‖ = 1

/-- Definitional unfolding equation for `ZMod.IsConstantAmplitude`. -/
theorem isConstantAmplitude_def (x : ZMod N → ℂ) :
    IsConstantAmplitude x = ∀ k : ZMod N, ‖x k‖ = 1 := by rfl

/-- Pointwise norm equivalence characterizing `ZMod.IsConstantAmplitude`. -/
@[grind =]
theorem isConstantAmplitude_iff {x : ZMod N → ℂ} :
    IsConstantAmplitude x ↔ ∀ k : ZMod N, ‖x k‖ = 1 := by rfl

/-- Pointwise unit norm of a constant-amplitude sequence. -/
theorem IsConstantAmplitude.norm_eq_one {x : ZMod N → ℂ} (hx : IsConstantAmplitude x)
    (k : ZMod N) : ‖x k‖ = 1 :=
  hx k

/-- Pointwise right conjugate-inverse identity `x k * star (x k) = 1` for a constant-amplitude
sequence. -/
theorem IsConstantAmplitude.mul_star {x : ZMod N → ℂ} (hx : IsConstantAmplitude x)
    (k : ZMod N) : x k * star (x k) = 1 :=
  mul_star_eq_one_iff_norm_eq_one.mpr (hx k)

/-- Pointwise left conjugate-inverse identity `star (x k) * x k = 1` for a constant-amplitude
sequence. -/
theorem IsConstantAmplitude.star_mul {x : ZMod N → ℂ} (hx : IsConstantAmplitude x)
    (k : ZMod N) : star (x k) * x k = 1 := by
  rw [mul_comm, hx.mul_star k]

/-- A sequence has constant unit amplitude if and only if `x k * star (x k) = 1` at every index
`k : ZMod N`. -/
theorem isConstantAmplitude_iff_mul_star {x : ZMod N → ℂ} :
    IsConstantAmplitude x ↔ ∀ k : ZMod N, x k * star (x k) = 1 := by
  rw [isConstantAmplitude_iff]
  exact forall_congr' fun _ ↦ mul_star_eq_one_iff_norm_eq_one.symm

/-- Reindexing a constant-amplitude sequence along any map `g : ZMod N → ZMod N` preserves
`ZMod.IsConstantAmplitude`. -/
theorem IsConstantAmplitude.comp {x : ZMod N → ℂ} (hx : IsConstantAmplitude x)
    (g : ZMod N → ZMod N) : IsConstantAmplitude (fun k ↦ x (g k)) :=
  fun k ↦ hx (g k)

/-- Multiplying a constant-amplitude sequence by a unit-modulus scalar `c : ℂ` preserves
`ZMod.IsConstantAmplitude`. -/
theorem IsConstantAmplitude.const_mul {c : ℂ} {x : ZMod N → ℂ} (hc : ‖c‖ = 1)
    (hx : IsConstantAmplitude x) : IsConstantAmplitude (fun k ↦ c * x k) := by
  intro k
  rw [norm_mul, hc, hx k, one_mul]

/-- The constant sequence `fun _ : ZMod N ↦ (1 : ℂ)` has constant unit amplitude for every
`N : ℕ`. -/
theorem isConstantAmplitude_const_one : IsConstantAmplitude (fun _ : ZMod N ↦ (1 : ℂ)) :=
  fun _ ↦ norm_one

end ConstantAmplitude

/-! ### Periodic Correlation, ZAC, and CAZAC Predicates -/

section CorrelationAndDefs

variable {N : ℕ} [NeZero N]

/-- Periodic cross-correlation
$\theta_{x, y}(d) = \sum_{k \in \mathbb{Z}/N\mathbb{Z}} x(k)\,\overline{y(k + d)}$ of two complex
sequences on `ZMod N`. -/
def periodicCrossCorr (x y : ZMod N → ℂ) (d : ZMod N) : ℂ :=
  ∑ k : ZMod N, x k * star (y (k + d))

/-- Function-level definitional formula for `ZMod.periodicCrossCorr`. -/
theorem periodicCrossCorr_def (x y : ZMod N → ℂ) :
    periodicCrossCorr x y = fun d : ZMod N ↦ ∑ k : ZMod N, x k * star (y (k + d)) := by rfl

/-- Pointwise evaluation formula for `ZMod.periodicCrossCorr`. -/
@[simp, grind =]
theorem periodicCrossCorr_apply (x y : ZMod N → ℂ) (d : ZMod N) :
    periodicCrossCorr x y d = ∑ k : ZMod N, x k * star (y (k + d)) := by rfl

/-- Periodic autocorrelation $\theta_x(d) = \theta_{x, x}(d)$ of a complex sequence on `ZMod N`. -/
def periodicAutoCorr (x : ZMod N → ℂ) (d : ZMod N) : ℂ :=
  periodicCrossCorr x x d

/-- Function-level definitional formula for `ZMod.periodicAutoCorr`. -/
theorem periodicAutoCorr_def (x : ZMod N → ℂ) :
    periodicAutoCorr x = periodicCrossCorr x x := by rfl

/-- Pointwise evaluation of `ZMod.periodicAutoCorr` in terms of `ZMod.periodicCrossCorr`. -/
theorem periodicAutoCorr_apply (x : ZMod N → ℂ) (d : ZMod N) :
    periodicAutoCorr x d = periodicCrossCorr x x d := by rfl

/-- Pointwise sum expansion of `ZMod.periodicAutoCorr`. -/
@[grind =]
theorem periodicAutoCorr_eq_sum (x : ZMod N → ℂ) (d : ZMod N) :
    periodicAutoCorr x d = ∑ k : ZMod N, x k * star (x (k + d)) := by rfl

/-- A sequence `x : ZMod N → ℂ` has zero periodic autocorrelation (ZAC) if `periodicAutoCorr x d`
vanishes at every non-zero lag `d ≠ 0`. -/
def IsZeroAutoCorr (x : ZMod N → ℂ) : Prop :=
  ∀ d : ZMod N, d ≠ 0 → periodicAutoCorr x d = 0

/-- Definitional unfolding equation for `ZMod.IsZeroAutoCorr`. -/
theorem isZeroAutoCorr_def (x : ZMod N → ℂ) :
    IsZeroAutoCorr x = ∀ d : ZMod N, d ≠ 0 → periodicAutoCorr x d = 0 := by rfl

/-- Logical equivalence characterizing `ZMod.IsZeroAutoCorr`. -/
@[grind =]
theorem isZeroAutoCorr_iff {x : ZMod N → ℂ} :
    IsZeroAutoCorr x ↔ ∀ d : ZMod N, d ≠ 0 → periodicAutoCorr x d = 0 := by rfl

/-- A sequence `x : ZMod N → ℂ` is a constant-amplitude zero-autocorrelation (CAZAC) sequence if it
has constant unit amplitude and zero periodic autocorrelation at all non-zero lags. -/
def IsCazac (x : ZMod N → ℂ) : Prop :=
  IsConstantAmplitude x ∧ IsZeroAutoCorr x

/-- Definitional unfolding equation for `ZMod.IsCazac`. -/
theorem isCazac_def (x : ZMod N → ℂ) :
    IsCazac x = (IsConstantAmplitude x ∧ IsZeroAutoCorr x) := by rfl

/-- Logical equivalence characterizing `ZMod.IsCazac` as `IsConstantAmplitude` and
`IsZeroAutoCorr`. -/
@[grind =]
theorem isCazac_iff {x : ZMod N → ℂ} :
    IsCazac x ↔ IsConstantAmplitude x ∧ IsZeroAutoCorr x := by rfl

/-- Projection from `ZMod.IsCazac` to `ZMod.IsConstantAmplitude`. -/
theorem IsCazac.isConstantAmplitude {x : ZMod N → ℂ} (hx : IsCazac x) :
    IsConstantAmplitude x :=
  hx.1

/-- Projection from `ZMod.IsCazac` to `ZMod.IsZeroAutoCorr`. -/
theorem IsCazac.isZeroAutoCorr {x : ZMod N → ℂ} (hx : IsCazac x) :
    IsZeroAutoCorr x :=
  hx.2

/-! ### Sesquilinearity, Conjugate Symmetry, Zero-Lag Energy, and Norm Bounds -/

/-- Periodic cross-correlation with `0` on the right vanishes identically. -/
@[simp]
theorem periodicCrossCorr_zero_right (x : ZMod N → ℂ) :
    periodicCrossCorr x 0 = 0 := by
  ext d
  simp

/-- Periodic cross-correlation with `0` on the left vanishes identically. -/
@[simp]
theorem periodicCrossCorr_zero_left (y : ZMod N → ℂ) :
    periodicCrossCorr 0 y = 0 := by
  ext d
  simp

/-- Additivity of `ZMod.periodicCrossCorr` in its first sequence argument. -/
theorem periodicCrossCorr_add_left (x₁ x₂ y : ZMod N → ℂ) (d : ZMod N) :
    periodicCrossCorr (x₁ + x₂) y d =
      periodicCrossCorr x₁ y d + periodicCrossCorr x₂ y d := by
  simp only [periodicCrossCorr_apply, Pi.add_apply, add_mul, Finset.sum_add_distrib]

/-- Additivity of `ZMod.periodicCrossCorr` in its second sequence argument. -/
theorem periodicCrossCorr_add_right (x y₁ y₂ : ZMod N → ℂ) (d : ZMod N) :
    periodicCrossCorr x (y₁ + y₂) d =
      periodicCrossCorr x y₁ d + periodicCrossCorr x y₂ d := by
  simp only [periodicCrossCorr_apply, Pi.add_apply, star_add, mul_add, Finset.sum_add_distrib]

/-- Complex linearity of `ZMod.periodicCrossCorr` in its first sequence argument. -/
theorem periodicCrossCorr_smul_left (c : ℂ) (x y : ZMod N → ℂ) (d : ZMod N) :
    periodicCrossCorr (c • x) y d = c * periodicCrossCorr x y d := by
  simp only [periodicCrossCorr_apply, Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum]

/-- Conjugate-linear homogeneity of `ZMod.periodicCrossCorr` in its second sequence argument. -/
theorem periodicCrossCorr_smul_right (c : ℂ) (x y : ZMod N → ℂ) (d : ZMod N) :
    periodicCrossCorr x (c • y) d = star c * periodicCrossCorr x y d := by
  rw [periodicCrossCorr_apply, periodicCrossCorr_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Pi.smul_apply, smul_eq_mul, star_mul']
  ring

/-- Conjugate reflection symmetry of periodic cross-correlation:
$\theta_{x, y}(-d) = \overline{\theta_{y, x}(d)}$. -/
theorem periodicCrossCorr_neg (x y : ZMod N → ℂ) (d : ZMod N) :
    periodicCrossCorr x y (-d) = star (periodicCrossCorr y x d) := by
  rw [periodicCrossCorr_apply, periodicCrossCorr_apply, star_sum]
  refine Fintype.sum_equiv (Equiv.subRight d) _ _ fun k ↦ ?_
  rw [Equiv.subRight_apply, star_mul', star_star, sub_add_cancel, ← sub_eq_add_neg, mul_comm]

/-- Conjugate reflection symmetry of periodic autocorrelation:
$\theta_x(-d) = \overline{\theta_x(d)}$. -/
theorem periodicAutoCorr_neg (x : ZMod N → ℂ) (d : ZMod N) :
    periodicAutoCorr x (-d) = star (periodicAutoCorr x d) :=
  periodicCrossCorr_neg x x d

/-- Zero-lag periodic autocorrelation equals the $\ell^2$ energy
$\sum_{k \in \mathbb{Z}/N\mathbb{Z}} \|x(k)\|^2$. -/
theorem periodicAutoCorr_zero (x : ZMod N → ℂ) :
    periodicAutoCorr x 0 = ∑ k : ZMod N, ((‖x k‖ : ℝ) : ℂ) ^ 2 := by
  rw [periodicAutoCorr_eq_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [add_zero, mul_star_eq_ofReal_norm_sq]

/-- Every constant-amplitude sequence on `ZMod N` has zero-lag periodic autocorrelation equal to
`N`. -/
theorem IsConstantAmplitude.periodicAutoCorr_zero {x : ZMod N → ℂ}
    (hx : IsConstantAmplitude x) : periodicAutoCorr x 0 = (N : ℂ) := by
  rw [ZMod.periodicAutoCorr_zero]
  have h1 : ∀ k : ZMod N, ((‖x k‖ : ℝ) : ℂ) ^ 2 = 1 := fun k ↦ by
    rw [hx k]
    simp
  simp [h1]

/-- Closed-form Kronecker delta formula for the periodic autocorrelation of a CAZAC sequence:
$\theta_x(d) = N$ at $d = 0$ and $\theta_x(d) = 0$ for $d \neq 0$. -/
theorem IsCazac.periodicAutoCorr_eq {x : ZMod N → ℂ} (hx : IsCazac x) (d : ZMod N) :
    periodicAutoCorr x d = if d = 0 then (N : ℂ) else 0 := by
  split_ifs with hd
  · subst hd
    exact hx.isConstantAmplitude.periodicAutoCorr_zero
  · exact hx.isZeroAutoCorr d hd

/-- Characterization of CAZAC sequences via constant unit amplitude and exact impulse periodic
autocorrelation. -/
theorem isCazac_iff_isConstantAmplitude_and_periodicAutoCorr {x : ZMod N → ℂ} :
    IsCazac x ↔
      IsConstantAmplitude x ∧
        ∀ d : ZMod N, periodicAutoCorr x d = if d = 0 then (N : ℂ) else 0 := by
  constructor
  · intro hx
    exact ⟨hx.isConstantAmplitude, hx.periodicAutoCorr_eq⟩
  · rintro ⟨hca, hcorr⟩
    refine ⟨hca, fun d hd ↦ ?_⟩
    simpa [hd] using hcorr d

/-- Triangle-inequality bound $\|\theta_{x, y}(d)\| \le N$ for any two constant-amplitude sequences
on `ZMod N`. -/
theorem IsConstantAmplitude.norm_periodicCrossCorr_le {x y : ZMod N → ℂ}
    (hx : IsConstantAmplitude x) (hy : IsConstantAmplitude y) (d : ZMod N) :
    ‖periodicCrossCorr x y d‖ ≤ N := by
  rw [periodicCrossCorr_apply]
  refine (norm_sum_le Finset.univ _).trans ?_
  simp [hx.norm_eq_one, hy.norm_eq_one]

/-! ### Discrete Wiener–Khinchin Identity and Spectral Characterizations -/

/-- Discrete Wiener–Khinchin identity for periodic cross-correlation on `ZMod N`:
$(\mathcal{F}\theta_{x, y})(k) = (\mathcal{F}x)(-k)\,\overline{(\mathcal{F}y)(-k)}$. -/
theorem dft_periodicCrossCorr (x y : ZMod N → ℂ) (k : ZMod N) :
    𝓕 (periodicCrossCorr x y) k = 𝓕 x (-k) * star (𝓕 y (-k)) := by
  rw [dft_apply, dft_apply, dft_apply]
  simp only [periodicCrossCorr_apply, smul_eq_mul, Finset.mul_sum]
  rw [Finset.sum_comm, star_sum, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  refine Fintype.sum_equiv (Equiv.addLeft j) _ _ fun d ↦ ?_
  change stdAddChar (-(d * k)) * (x j * star (y (j + d))) =
    stdAddChar (-(j * -k)) * x j * star (stdAddChar (-((j + d) * -k)) * y (j + d))
  rw [star_mul', mul_neg, neg_neg, mul_neg, neg_neg, star_stdAddChar]
  have hchar : stdAddChar (-(d * k)) = stdAddChar (j * k) * stdAddChar (-((j + d) * k)) := by
    rw [← AddChar.map_add_eq_mul]
    congr 1
    ring
  rw [hchar]
  ring

/-- Discrete Wiener–Khinchin identity for periodic autocorrelation on `ZMod N`:
$(\mathcal{F}\theta_x)(k) = \|(\mathcal{F}x)(-k)\|^2$. -/
theorem dft_periodicAutoCorr (x : ZMod N → ℂ) (k : ZMod N) :
    𝓕 (periodicAutoCorr x) k = ((‖𝓕 x (-k)‖ : ℝ) : ℂ) ^ 2 := by
  rw [periodicAutoCorr_def, dft_periodicCrossCorr, mul_star_eq_ofReal_norm_sq]

/-- Negated-frequency discrete Wiener–Khinchin identity for periodic autocorrelation on `ZMod N`:
$(\mathcal{F}\theta_x)(-k) = (\mathcal{F}x)(k)\,\overline{(\mathcal{F}x)(k)}$. -/
theorem dft_periodicAutoCorr_neg (x : ZMod N → ℂ) (k : ZMod N) :
    𝓕 (periodicAutoCorr x) (-k) = 𝓕 x k * star (𝓕 x k) := by
  rw [periodicAutoCorr_def, dft_periodicCrossCorr, neg_neg]

private lemma dft_single_zero (k : ZMod N) :
    𝓕 (Pi.single (0 : ZMod N) (1 : ℂ)) k = 1 := by
  rw [dft_apply, Finset.sum_eq_single 0]
  · simp
  · intro j _ hj
    rw [Pi.single_eq_of_ne hj, smul_zero]
  · intro h0
    exact absurd (Finset.mem_univ 0) h0

/-- Spectral flatness criterion for zero-autocorrelation (ZAC) sequences on `ZMod N`:
$\theta_x(d) = 0$ for all $d \neq 0$ if and only if $\|(\mathcal{F}x)(k)\|^2 = \sum_j \|x(j)\|^2$
at every frequency $k \in \mathbb{Z}/N\mathbb{Z}$. -/
theorem isZeroAutoCorr_iff_norm_dft_sq_eq_sum {x : ZMod N → ℂ} :
    IsZeroAutoCorr x ↔ ∀ k : ZMod N, ‖𝓕 x k‖ ^ 2 = ∑ j : ZMod N, ‖x j‖ ^ 2 := by
  constructor
  · intro hx k
    have hdft : 𝓕 (periodicAutoCorr x) (-k) = periodicAutoCorr x 0 := by
      rw [dft_apply, Finset.sum_eq_single 0]
      · simp
      · intro d _ hd
        rw [hx d hd, smul_zero]
      · intro h0
        exact absurd (Finset.mem_univ 0) h0
    have hwk := dft_periodicAutoCorr x (-k)
    rw [neg_neg, hdft, periodicAutoCorr_zero] at hwk
    exact_mod_cast hwk.symm
  · intro hspec d hd
    let c : ℂ := ∑ j : ZMod N, ((‖x j‖ : ℝ) : ℂ) ^ 2
    have hImpulse : 𝓕 (periodicAutoCorr x) = 𝓕 (c • Pi.single (0 : ZMod N) (1 : ℂ)) := by
      ext k
      rw [dft_periodicAutoCorr, dft.map_smul, Pi.smul_apply, dft_single_zero, smul_eq_mul, mul_one]
      dsimp only [c]
      exact_mod_cast hspec (-k)
    have heq := congr_fun (dft.injective hImpulse) d
    simpa [Pi.single_eq_of_ne hd] using heq

/-- For a constant-amplitude sequence `x : ZMod N → ℂ`, `x` has zero autocorrelation if and only if
`𝓕 x k * star (𝓕 x k) = (N : ℂ)` at every frequency `k : ZMod N`. -/
theorem IsConstantAmplitude.isZeroAutoCorr_iff_dft_mul_star {x : ZMod N → ℂ}
    (hx : IsConstantAmplitude x) :
    IsZeroAutoCorr x ↔ ∀ k : ZMod N, 𝓕 x k * star (𝓕 x k) = (N : ℂ) := by
  rw [isZeroAutoCorr_iff_norm_dft_sq_eq_sum]
  have hsum : ∑ j : ZMod N, ‖x j‖ ^ 2 = (N : ℝ) := by
    have h1 : ∀ j : ZMod N, ‖x j‖ ^ 2 = (1 : ℝ) := fun j ↦ by rw [hx j, one_pow]
    simp [h1]
  refine forall_congr' fun k ↦ ?_
  rw [hsum, mul_star_eq_ofReal_norm_sq]
  constructor
  · intro hk
    exact_mod_cast hk
  · intro hk
    exact_mod_cast hk

/-- Benedetto's spectral characterization of CAZAC sequences via conjugate-square DFT flatness:
`IsCazac x` holds if and only if `x` has constant unit amplitude and
`𝓕 x k * star (𝓕 x k) = (N : ℂ)` for all `k : ZMod N`. -/
theorem isCazac_iff_isConstantAmplitude_and_dft_mul_star {x : ZMod N → ℂ} :
    IsCazac x ↔ IsConstantAmplitude x ∧ ∀ k : ZMod N, 𝓕 x k * star (𝓕 x k) = (N : ℂ) := by
  rw [isCazac_iff]
  exact ⟨fun ⟨hca, hzac⟩ ↦ ⟨hca, hca.isZeroAutoCorr_iff_dft_mul_star.mp hzac⟩,
    fun ⟨hca, hdft⟩ ↦ ⟨hca, hca.isZeroAutoCorr_iff_dft_mul_star.mpr hdft⟩⟩

/-- Benedetto's time–frequency constant-amplitude characterization: `x : ZMod N → ℂ` is CAZAC if and
only if both `x` and its normalized unitary DFT `k ↦ (Real.sqrt N : ℂ)⁻¹ * 𝓕 x k` have constant
unit amplitude. -/
theorem isCazac_iff_isConstantAmplitude_and_norm_dft {x : ZMod N → ℂ} :
    IsCazac x ↔
      IsConstantAmplitude x ∧
        IsConstantAmplitude (fun k : ZMod N ↦ (Real.sqrt N : ℂ)⁻¹ * 𝓕 x k) := by
  rw [isCazac_iff_isConstantAmplitude_and_dft_mul_star, isConstantAmplitude_iff]
  refine and_congr_right' (forall_congr' fun k ↦ ?_)
  have hsqrt_pos : 0 < Real.sqrt (N : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr (NeZero.pos N))
  rw [mul_star_eq_ofReal_norm_sq, norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg hsqrt_pos.le, inv_mul_eq_one₀ hsqrt_pos.ne']
  constructor
  · intro hk
    have hreal : ‖𝓕 x k‖ ^ 2 = (N : ℝ) := by exact_mod_cast hk
    have hsq : ‖𝓕 x k‖ ^ 2 = (Real.sqrt (N : ℝ)) ^ 2 := by
      rw [hreal, Real.sq_sqrt (Nat.cast_nonneg N)]
    exact ((sq_eq_sq₀ (norm_nonneg _) hsqrt_pos.le).mp hsq).symm
  · intro hk
    have hreal : ‖𝓕 x k‖ ^ 2 = (N : ℝ) := by
      rw [← hk, Real.sq_sqrt (Nat.cast_nonneg N)]
    exact_mod_cast hreal

/-- Spectral self-duality of CAZAC sequences (Benedetto): if `x : ZMod N → ℂ` is CAZAC, then its
normalized unitary DFT `k ↦ (Real.sqrt N : ℂ)⁻¹ * 𝓕 x k` is also CAZAC. -/
theorem IsCazac.inv_sqrt_mul_dft {x : ZMod N → ℂ} (hx : IsCazac x) :
    IsCazac (fun k : ZMod N ↦ (Real.sqrt N : ℂ)⁻¹ * 𝓕 x k) := by
  rcases isCazac_iff_isConstantAmplitude_and_norm_dft.mp hx with ⟨hca, hdft_ca⟩
  refine isCazac_iff_isConstantAmplitude_and_norm_dft.mpr ⟨hdft_ca, ?_⟩
  rw [isConstantAmplitude_iff]
  intro k
  have hsmul : (fun j : ZMod N ↦ (Real.sqrt N : ℂ)⁻¹ * 𝓕 x j) = (Real.sqrt N : ℂ)⁻¹ • 𝓕 x := rfl
  have hN_nonneg : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have hsqrt_pos : 0 < Real.sqrt (N : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr (NeZero.pos N))
  rw [hsmul, dft.map_smul, Pi.smul_apply, congr_fun (dft_dft x) k, smul_eq_mul, smul_eq_mul,
    ← mul_assoc, norm_mul, norm_mul, norm_mul, norm_inv, Complex.norm_real, Complex.norm_natCast,
    Real.norm_eq_abs, abs_of_nonneg hsqrt_pos.le, hca (-k), mul_one]
  field_simp [hsqrt_pos.ne']
  exact (Real.sq_sqrt hN_nonneg).symm

/-! ### Classical CAZAC-Preserving Symmetries -/

/-- Multiplying a sequence by a unit-modulus scalar `c` leaves its periodic autocorrelation
unchanged. -/
theorem periodicAutoCorr_const_mul {c : ℂ} (hc : ‖c‖ = 1) (x : ZMod N → ℂ) (d : ZMod N) :
    periodicAutoCorr (fun k ↦ c * x k) d = periodicAutoCorr x d := by
  have hc1 : c * star c = 1 := mul_star_eq_one_iff_norm_eq_one.mpr hc
  rw [periodicAutoCorr_eq_sum, periodicAutoCorr_eq_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  calc (c * x k) * star (c * x (k + d))
      = (c * star c) * (x k * star (x (k + d))) := by rw [star_mul']; ring
    _ = x k * star (x (k + d)) := by rw [hc1, one_mul]

/-- Unit-modulus scalar rotation preserves `ZMod.IsCazac`. -/
theorem IsCazac.const_mul {c : ℂ} {x : ZMod N → ℂ} (hc : ‖c‖ = 1) (hx : IsCazac x) :
    IsCazac (fun k ↦ c * x k) :=
  ⟨hx.isConstantAmplitude.const_mul hc, fun d hd ↦ by
    rw [periodicAutoCorr_const_mul hc, hx.isZeroAutoCorr d hd]⟩

/-- Two-sided equivalence of `ZMod.IsCazac` under unit-modulus scalar rotation. -/
theorem isCazac_const_mul_iff {c : ℂ} {x : ZMod N → ℂ} (hc : ‖c‖ = 1) :
    IsCazac (fun k ↦ c * x k) ↔ IsCazac x := by
  constructor
  · intro hcx
    have hcinv : ‖c⁻¹‖ = 1 := by rw [norm_inv, hc, inv_one]
    have hne : c ≠ 0 := by
      intro h0
      rw [h0, norm_zero] at hc
      exact zero_ne_one hc
    have h := hcx.const_mul hcinv
    simpa [inv_mul_cancel_left₀ hne] using h
  · exact IsCazac.const_mul hc

/-- Right cyclic translation leaves `ZMod.periodicAutoCorr` invariant. -/
theorem periodicAutoCorr_comp_add_right (x : ZMod N → ℂ) (a d : ZMod N) :
    periodicAutoCorr (fun k ↦ x (k + a)) d = periodicAutoCorr x d := by
  rw [periodicAutoCorr_eq_sum, periodicAutoCorr_eq_sum]
  refine Fintype.sum_equiv (Equiv.addRight a) _ _ fun k ↦ ?_
  change x (k + a) * star (x (k + d + a)) = x (k + a) * star (x (k + a + d))
  congr 3
  abel

/-- Right cyclic translation `k ↦ x (k + a)` preserves `ZMod.IsCazac`. -/
theorem IsCazac.comp_add_right {x : ZMod N → ℂ} (hx : IsCazac x) (a : ZMod N) :
    IsCazac (fun k ↦ x (k + a)) :=
  ⟨hx.isConstantAmplitude.comp (fun k ↦ k + a), fun d hd ↦ by
    rw [periodicAutoCorr_comp_add_right, hx.isZeroAutoCorr d hd]⟩

/-- Left cyclic translation `k ↦ x (a + k)` preserves `ZMod.IsCazac`. -/
theorem IsCazac.comp_add_left {x : ZMod N → ℂ} (hx : IsCazac x) (a : ZMod N) :
    IsCazac (fun k ↦ x (a + k)) := by
  have heq : (fun k : ZMod N ↦ x (a + k)) = fun k ↦ x (k + a) := by
    ext k
    rw [add_comm]
  rw [heq]
  exact hx.comp_add_right a

/-- Two-sided equivalence of `ZMod.IsCazac` under right cyclic translation. -/
theorem isCazac_comp_add_right_iff {x : ZMod N → ℂ} (a : ZMod N) :
    IsCazac (fun k ↦ x (k + a)) ↔ IsCazac x := by
  constructor
  · intro hxa
    simpa using hxa.comp_add_right (-a)
  · exact fun hx ↦ hx.comp_add_right a

/-- Two-sided equivalence of `ZMod.IsCazac` under left cyclic translation. -/
theorem isCazac_comp_add_left_iff {x : ZMod N → ℂ} (a : ZMod N) :
    IsCazac (fun k ↦ x (a + k)) ↔ IsCazac x := by
  have heq : (fun k : ZMod N ↦ x (a + k)) = fun k ↦ x (k + a) := by
    ext k
    rw [add_comm]
  rw [heq]
  exact isCazac_comp_add_right_iff a

/-- Decimation by a multiplicative unit `u : (ZMod N)ˣ` decimates `ZMod.periodicAutoCorr` by `u`. -/
theorem periodicAutoCorr_comp_unit_mul (x : ZMod N → ℂ) (u : (ZMod N)ˣ) (d : ZMod N) :
    periodicAutoCorr (fun k ↦ x ((u : ZMod N) * k)) d = periodicAutoCorr x ((u : ZMod N) * d) := by
  rw [periodicAutoCorr_eq_sum, periodicAutoCorr_eq_sum]
  refine Fintype.sum_equiv u.mulLeft _ _ fun k ↦ ?_
  rw [Units.mulLeft_apply, mul_add]

/-- Decimation `k ↦ x (u * k)` by a multiplicative unit `u : (ZMod N)ˣ` preserves `ZMod.IsCazac`. -/
theorem IsCazac.comp_unit_mul {x : ZMod N → ℂ} (hx : IsCazac x) (u : (ZMod N)ˣ) :
    IsCazac (fun k ↦ x ((u : ZMod N) * k)) := by
  refine ⟨hx.isConstantAmplitude.comp (fun k ↦ (u : ZMod N) * k), fun d hd ↦ ?_⟩
  rw [periodicAutoCorr_comp_unit_mul]
  exact hx.isZeroAutoCorr ((u : ZMod N) * d) ((Units.mul_right_eq_zero u).not.mpr hd)

/-- Two-sided equivalence of `ZMod.IsCazac` under unit decimation. -/
theorem isCazac_comp_unit_mul_iff {x : ZMod N → ℂ} (u : (ZMod N)ˣ) :
    IsCazac (fun k ↦ x ((u : ZMod N) * k)) ↔ IsCazac x := by
  constructor
  · intro hxu
    have h := hxu.comp_unit_mul u⁻¹
    simpa [← mul_assoc] using h
  · exact fun hx ↦ hx.comp_unit_mul u

/-- Coprime integer decimation `k ↦ x ((f₁ : ZMod N) * k)` (`Int.gcd f₁ N = 1`) preserves
`ZMod.IsCazac`. -/
theorem IsCazac.comp_intCast_mul {f₁ : ℤ} {x : ZMod N → ℂ} (hf₁ : Int.gcd f₁ N = 1)
    (hx : IsCazac x) : IsCazac (fun k ↦ x ((f₁ : ZMod N) * k)) :=
  hx.comp_unit_mul (isUnit_intCast_of_gcd_one hf₁).unit

/-- Two-sided equivalence of `ZMod.IsCazac` under coprime integer decimation
(`Int.gcd f₁ N = 1`). -/
theorem isCazac_comp_intCast_mul_iff {x : ZMod N → ℂ} {f₁ : ℤ} (hf₁ : Int.gcd f₁ N = 1) :
    IsCazac (fun k ↦ x ((f₁ : ZMod N) * k)) ↔ IsCazac x :=
  isCazac_comp_unit_mul_iff (isUnit_intCast_of_gcd_one hf₁).unit

/-- Linear frequency modulation `k ↦ stdAddChar (k * n) * x k` multiplies `ZMod.periodicAutoCorr`
at lag `d` by `stdAddChar (-(d * n))`. -/
theorem periodicAutoCorr_mul_stdAddChar (x : ZMod N → ℂ) (n d : ZMod N) :
    periodicAutoCorr (fun k ↦ stdAddChar (k * n) * x k) d =
      stdAddChar (-(d * n)) * periodicAutoCorr x d := by
  rw [periodicAutoCorr_eq_sum, periodicAutoCorr_eq_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [star_mul', star_stdAddChar]
  have hchar : stdAddChar (k * n) * stdAddChar (-((k + d) * n)) = stdAddChar (-(d * n)) := by
    rw [← AddChar.map_add_eq_mul]
    congr 1
    ring
  calc (stdAddChar (k * n) * x k) * (stdAddChar (-((k + d) * n)) * star (x (k + d)))
      = (stdAddChar (k * n) * stdAddChar (-((k + d) * n))) * (x k * star (x (k + d))) := by ring
    _ = stdAddChar (-(d * n)) * (x k * star (x (k + d))) := by rw [hchar]

/-- Linear frequency modulation `k ↦ stdAddChar (k * n) * x k` preserves `ZMod.IsCazac`. -/
theorem IsCazac.mul_stdAddChar {x : ZMod N → ℂ} (hx : IsCazac x) (n : ZMod N) :
    IsCazac (fun k ↦ stdAddChar (k * n) * x k) := by
  refine ⟨fun k ↦ ?_, fun d hd ↦ ?_⟩
  · rw [norm_mul, (stdAddChar (N := N)).norm_apply (k * n), hx.isConstantAmplitude k, one_mul]
  · rw [periodicAutoCorr_mul_stdAddChar, hx.isZeroAutoCorr d hd, mul_zero]

/-- Negated linear frequency modulation `k ↦ stdAddChar (-(k * n)) * x k` preserves
`ZMod.IsCazac`. -/
theorem IsCazac.stdAddChar_neg_mul {x : ZMod N → ℂ} (hx : IsCazac x) (n : ZMod N) :
    IsCazac (fun k ↦ stdAddChar (-(k * n)) * x k) := by
  have heq : (fun k : ZMod N ↦ stdAddChar (-(k * n)) * x k) =
      fun k ↦ stdAddChar (k * (-n)) * x k := by
    ext k
    rw [mul_neg]
  rw [heq]
  exact hx.mul_stdAddChar (-n)

/-- Two-sided equivalence of `ZMod.IsCazac` under linear frequency modulation
`k ↦ stdAddChar (k * n) * x k`. -/
theorem isCazac_mul_stdAddChar_iff {x : ZMod N → ℂ} (n : ZMod N) :
    IsCazac (fun k ↦ stdAddChar (k * n) * x k) ↔ IsCazac x := by
  constructor
  · intro hxn
    have h := hxn.stdAddChar_neg_mul n
    have heq : (fun k : ZMod N ↦ stdAddChar (-(k * n)) * (stdAddChar (k * n) * x k)) = x := by
      ext k
      rw [← mul_assoc, ← AddChar.map_add_eq_mul, neg_add_cancel, AddChar.map_zero_eq_one, one_mul]
    rwa [heq] at h
  · exact fun hx ↦ hx.mul_stdAddChar n

/-- Two-sided equivalence of `ZMod.IsCazac` under negated linear frequency modulation
`k ↦ stdAddChar (-(k * n)) * x k`. -/
theorem isCazac_stdAddChar_neg_mul_iff {x : ZMod N → ℂ} (n : ZMod N) :
    IsCazac (fun k ↦ stdAddChar (-(k * n)) * x k) ↔ IsCazac x := by
  have heq : (fun k : ZMod N ↦ stdAddChar (-(k * n)) * x k) =
      fun k ↦ stdAddChar (k * (-n)) * x k := by
    ext k
    rw [mul_neg]
  rw [heq]
  exact isCazac_mul_stdAddChar_iff (-n)

/-- Pointwise complex conjugation conjugates `ZMod.periodicAutoCorr`. -/
theorem periodicAutoCorr_star (x : ZMod N → ℂ) (d : ZMod N) :
    periodicAutoCorr (fun k ↦ star (x k)) d = star (periodicAutoCorr x d) := by
  rw [periodicAutoCorr_eq_sum, periodicAutoCorr_eq_sum, star_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [star_mul', star_star, mul_comm]

/-- Pointwise complex conjugation `k ↦ star (x k)` preserves `ZMod.IsCazac`. -/
theorem IsCazac.star {x : ZMod N → ℂ} (hx : IsCazac x) :
    IsCazac (fun k ↦ star (x k)) := by
  refine ⟨fun k ↦ ?_, fun d hd ↦ ?_⟩
  · rw [norm_star, hx.isConstantAmplitude k]
  · rw [periodicAutoCorr_star, hx.isZeroAutoCorr d hd, star_zero]

/-- Two-sided equivalence of `ZMod.IsCazac` under pointwise complex conjugation. -/
theorem isCazac_star_iff {x : ZMod N → ℂ} :
    IsCazac (fun k ↦ star (x k)) ↔ IsCazac x := by
  constructor
  · intro hxs
    simpa using hxs.star
  · exact IsCazac.star

end CorrelationAndDefs

section ConstantAmplitudeStar

/-- Pointwise complex conjugation preserves `ZMod.IsConstantAmplitude`. -/
theorem IsConstantAmplitude.star {N : ℕ} {x : ZMod N → ℂ} (hx : IsConstantAmplitude x) :
    IsConstantAmplitude (fun k ↦ Star.star (x k)) := by
  intro k
  rw [norm_star, hx k]

end ConstantAmplitudeStar

/-! ### Concrete Length-`4` Benchmark Witnesses -/

section Witnesses

/-- The length-`4` biphase sequence $(1, 1, 1, -1)$ on `ZMod 4`, equal to `-1` at `3` and `1` at
`0, 1, 2`. -/
def biphaseFour (k : ZMod 4) : ℂ :=
  if k = 3 then -1 else 1

/-- Function-level definitional formula for `ZMod.biphaseFour`. -/
theorem biphaseFour_def :
    biphaseFour = fun k : ZMod 4 ↦ if k = 3 then (-1 : ℂ) else 1 := by rfl

/-- Pointwise evaluation formula for `ZMod.biphaseFour`. -/
@[simp, grind =]
theorem biphaseFour_apply (k : ZMod 4) :
    biphaseFour k = if k = 3 then -1 else 1 := by rfl

/-- `ZMod.biphaseFour` has constant unit amplitude. -/
theorem isConstantAmplitude_biphaseFour : IsConstantAmplitude biphaseFour := by
  intro k
  rw [biphaseFour_apply]
  split_ifs <;> simp

private lemma sum_zmod_four (f : ZMod 4 → ℂ) :
    ∑ k : ZMod 4, f k = f 0 + f 1 + f 2 + f 3 := by
  have huniv : (Finset.univ : Finset (ZMod 4)) = {0, 1, 2, 3} := by decide
  have h01 : (0 : ZMod 4) ≠ 1 := by decide
  have h02 : (0 : ZMod 4) ≠ 2 := by decide
  have h03 : (0 : ZMod 4) ≠ 3 := by decide
  have h12 : (1 : ZMod 4) ≠ 2 := by decide
  have h13 : (1 : ZMod 4) ≠ 3 := by decide
  have h23 : (2 : ZMod 4) ≠ 3 := by decide
  rw [huniv, Finset.sum_insert (by simp [h01, h02, h03]),
    Finset.sum_insert (by simp [h12, h13]), Finset.sum_insert (by simp [h23]),
    Finset.sum_singleton]
  ring

/-- `ZMod.biphaseFour` has zero periodic autocorrelation at all non-zero lags on `ZMod 4`. -/
theorem isZeroAutoCorr_biphaseFour : IsZeroAutoCorr biphaseFour := by
  have h03 : (0 : ZMod 4) ≠ 3 := by decide
  have h13 : (1 : ZMod 4) ≠ 3 := by decide
  have h23 : (2 : ZMod 4) ≠ 3 := by decide
  intro d hd
  rw [periodicAutoCorr_eq_sum, sum_zmod_four]
  fin_cases d
  · exact absurd rfl hd
  · change biphaseFour 0 * star (biphaseFour (0 + 1)) +
        biphaseFour 1 * star (biphaseFour (1 + 1)) +
        biphaseFour 2 * star (biphaseFour (2 + 1)) +
        biphaseFour 3 * star (biphaseFour (3 + 1)) = 0
    have e0 : (0 : ZMod 4) + 1 = 1 := by decide
    have e1 : (1 : ZMod 4) + 1 = 2 := by decide
    have e2 : (2 : ZMod 4) + 1 = 3 := by decide
    have e3 : (3 : ZMod 4) + 1 = 0 := by decide
    rw [e0, e1, e2, e3]
    simp [h03, h13, h23]
  · change biphaseFour 0 * star (biphaseFour (0 + 2)) +
        biphaseFour 1 * star (biphaseFour (1 + 2)) +
        biphaseFour 2 * star (biphaseFour (2 + 2)) +
        biphaseFour 3 * star (biphaseFour (3 + 2)) = 0
    have e0 : (0 : ZMod 4) + 2 = 2 := by decide
    have e1 : (1 : ZMod 4) + 2 = 3 := by decide
    have e2 : (2 : ZMod 4) + 2 = 0 := by decide
    have e3 : (3 : ZMod 4) + 2 = 1 := by decide
    rw [e0, e1, e2, e3]
    simp [h03, h13, h23]
  · change biphaseFour 0 * star (biphaseFour (0 + 3)) +
        biphaseFour 1 * star (biphaseFour (1 + 3)) +
        biphaseFour 2 * star (biphaseFour (2 + 3)) +
        biphaseFour 3 * star (biphaseFour (3 + 3)) = 0
    have e0 : (0 : ZMod 4) + 3 = 3 := by decide
    have e1 : (1 : ZMod 4) + 3 = 0 := by decide
    have e2 : (2 : ZMod 4) + 3 = 1 := by decide
    have e3 : (3 : ZMod 4) + 3 = 2 := by decide
    rw [e0, e1, e2, e3]
    simp [h03, h13, h23]

/-- The biphase sequence `ZMod.biphaseFour` ($(1, 1, 1, -1)$ on `ZMod 4`) is a CAZAC sequence. -/
theorem isCazac_biphaseFour : IsCazac biphaseFour :=
  ⟨isConstantAmplitude_biphaseFour, isZeroAutoCorr_biphaseFour⟩

/-- The constant-one sequence `fun _ : ZMod 4 ↦ (1 : ℂ)` has constant unit amplitude but is not
CAZAC on `ZMod 4`. -/
theorem not_isCazac_const_one : ¬ IsCazac (fun _ : ZMod 4 ↦ (1 : ℂ)) := by
  intro h
  have h10 : (1 : ZMod 4) ≠ 0 := by decide
  have hcorr := h.isZeroAutoCorr 1 h10
  rw [periodicAutoCorr_eq_sum, sum_zmod_four] at hcorr
  norm_num at hcorr

end Witnesses

end PaperLib.ZMod
