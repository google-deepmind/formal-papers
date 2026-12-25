module

public import PaperLib.Analysis.Fourier.SpectralMeasure.Fuglede
public import PaperLib.Combinatorics.IntegerTiling.ArrayCoord
public import PaperLib.Combinatorics.IntegerTiling.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
public import Mathlib.Data.Matrix.Basic

import PaperLib.Combinatorics.IntegerTiling.StandardSet
import PaperLib.Combinatorics.IntegerTiling.Tijdeman
import Mathlib.Data.Matrix.Mul
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# Spectral Pairs in `ZMod M`, Łaba's `(T1)+(T2)` Dual Spectrum, and Integer-Union Spectral Tiles

Develops finite spectral pairs in $\mathbb{Z}/M\mathbb{Z}$, proves Łaba's theorem that the
Coven–Meyerowitz conditions `(T1)` and `(T2)` yield an explicit dual spectrum in
$\mathbb{Z}/M\mathbb{Z}$, and lifts cyclic tilings and finite spectrality to finite unions of
integer-translated unit intervals in $\mathbb{R}$, under standard Lean axioms.

## Main declarations

* `ZMod.IsSpectralPair`, `ZMod.fourierMatrix`, `ZMod.fourierVec`, `ZMod.IsSpectral`:
  finite spectral pairs, unitary Fourier matrices, orthonormal bases, symmetry, and translation.
* `ZMod.t2DualSpectrum`, `ZMod.card_t2DualSpectrum_of_satisfiesT1`,
  `ZMod.isSpectralPair_t2DualSpectrum`, `ZMod.isSpectral_of_satisfiesT1_satisfiesT2`,
  `ZMod.IsTiling.isSpectral_of_satisfiesT2`: Łaba's dual spectrum and `(T1)+(T2)` spectrality.
* `MeasureTheory.intTileUnion`, `MeasureTheory.intTileUnionIco`, `MeasureTheory.dualTileSpectrum`,
  `MeasureTheory.isTranslationalTile_intTileUnion_of_isTiling`,
  `MeasureTheory.isSpectralSet_intTileUnion_of_isSpectral`,
  `MeasureTheory.isSpectralSet_intTileUnion_of_isTiling_of_satisfiesT2`: lifts to $\mathbb{R}$.
* `ZMod.isTiling_and_isSpectral_zmod_six`, `ZMod.not_isSpectral_zmod_four_triple`,
  `MeasureTheory.isSpectralSet_and_isTranslationalTile_intTileUnion_pair_six`: witnesses.

## References

* Izabella Laba, Itay Londner, *The Coven–Meyerowitz tiling conditions for 3 odd prime factors*,
  arXiv:2106.14044 (2021) (source licensed under CC BY 4.0).
-/

public section

open scoped ComplexConjugate ENNReal InnerProductSpace Matrix Pointwise RealInnerProductSpace

/-! ### Part A: Finite Spectral Pairs and Łaba's Dual Spectrum in `ZMod M` -/

namespace ZMod

section FiniteSpectralPair

variable {M : ℕ} [NeZero M]

private lemma star_mul_stdAddChar (x y : ZMod M) :
    star (stdAddChar x) * stdAddChar y = stdAddChar (y - x) := by
  rw [stdAddChar_apply, Complex.star_def, ← Circle.coe_inv_eq_conj, ← AddChar.map_neg_eq_inv,
    ← stdAddChar_apply, ← AddChar.map_add_eq_mul, neg_add_eq_sub]

private lemma inv_sqrt_card_mul_self (n : ℕ) :
    ((Real.sqrt n : ℂ)⁻¹) * ((Real.sqrt n : ℂ)⁻¹) = (n : ℂ)⁻¹ := by
  rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg _),
    Complex.ofReal_natCast]

/-- Two finite subsets $A, L \subseteq \mathbb{Z}/M\mathbb{Z}$ form a **spectral pair** if
$|A| = |L|$ and $\sum_{a \in A} e^{2\pi i a(l_1 - l_2)/M} = 0$ for all distinct $l_1, l_2 \in L$. -/
def IsSpectralPair (A L : Finset (ZMod M)) : Prop :=
  A.card = L.card ∧
    ∀ l₁ ∈ L, ∀ l₂ ∈ L, l₁ ≠ l₂ → ∑ a ∈ A, ZMod.stdAddChar (a * (l₁ - l₂)) = 0

theorem isSpectralPair_def (A L : Finset (ZMod M)) :
    IsSpectralPair A L = (A.card = L.card ∧
      ∀ l₁ ∈ L, ∀ l₂ ∈ L, l₁ ≠ l₂ → ∑ a ∈ A, ZMod.stdAddChar (a * (l₁ - l₂)) = 0) := by rfl

@[grind =]
theorem isSpectralPair_iff {A L : Finset (ZMod M)} :
    IsSpectralPair A L ↔ A.card = L.card ∧
      ∀ l₁ ∈ L, ∀ l₂ ∈ L, l₁ ≠ l₂ → ∑ a ∈ A, ZMod.stdAddChar (a * (l₁ - l₂)) = 0 := Iff.rfl

theorem IsSpectralPair.card_eq {A L : Finset (ZMod M)} (h : IsSpectralPair A L) :
    A.card = L.card := h.1

theorem IsSpectralPair.sum_stdAddChar_sub_eq_zero {A L : Finset (ZMod M)}
    (h : IsSpectralPair A L) {l₁ l₂ : ZMod M} (hl₁ : l₁ ∈ L) (hl₂ : l₂ ∈ L) (hne : l₁ ≠ l₂) :
    ∑ a ∈ A, ZMod.stdAddChar (a * (l₁ - l₂)) = 0 := h.2 l₁ hl₁ l₂ hl₂ hne

/-- The normalized discrete Fourier matrix $F_{a, l} = |A|^{-1/2} e^{2\pi i a l / M}$. -/
noncomputable def fourierMatrix (A L : Finset (ZMod M)) : Matrix A L ℂ :=
  fun a l ↦ (Real.sqrt A.card : ℂ)⁻¹ * ZMod.stdAddChar (a.val * l.val)

theorem fourierMatrix_def (A L : Finset (ZMod M)) :
    fourierMatrix A L = fun a l ↦ (Real.sqrt A.card : ℂ)⁻¹ * ZMod.stdAddChar (a.val * l.val) :=
        by rfl

@[simp, grind =]
theorem fourierMatrix_apply (A L : Finset (ZMod M)) (a : A) (l : L) :
    fourierMatrix A L a l = (Real.sqrt A.card : ℂ)⁻¹ * ZMod.stdAddChar (a.val * l.val) := by rfl

/-- Transposing `fourierMatrix` swaps $A$ and $L$ when $|A| = |L|$. -/
theorem fourierMatrix_transpose {A L : Finset (ZMod M)} (hcard : A.card = L.card) :
    fourierMatrix L A = (fourierMatrix A L)ᵀ := by
  ext l a; simp only [fourierMatrix_apply, Matrix.transpose_apply, hcard, mul_comm]

/-- Gram matrix entry $((F_{A,L})^{\mathsf{H}} F_{A,L})_{l_1, l_2}$ of `fourierMatrix`. -/
theorem conjTranspose_mul_fourierMatrix_apply (A L : Finset (ZMod M)) (l₁ l₂ : L) :
    ((fourierMatrix A L)ᴴ * fourierMatrix A L) l₁ l₂ =
      (A.card : ℂ)⁻¹ * ∑ a ∈ A, ZMod.stdAddChar (a * (l₂.val - l₁.val)) := by
  rw [Matrix.mul_apply]
  simp_rw [Matrix.conjTranspose_apply, fourierMatrix_apply, star_mul', mul_mul_mul_comm,
    star_inv₀, Complex.star_def, Complex.conj_ofReal, ← Complex.star_def,
    inv_sqrt_card_mul_self, star_mul_stdAddChar, ← mul_sub]
  rw [← Finset.mul_sum, Finset.sum_coe_sort A (fun a ↦ ZMod.stdAddChar (a * (l₂.val - l₁.val)))]

/-- Dual Gram matrix entry $(F_{A,L} (F_{A,L})^{\mathsf{H}})_{a_1, a_2}$ when $|A| = |L|$. -/
theorem mul_conjTranspose_fourierMatrix_apply {A L : Finset (ZMod M)} (hcard : A.card = L.card)
    (a₁ a₂ : A) :
    (fourierMatrix A L * (fourierMatrix A L)ᴴ) a₁ a₂ =
      (L.card : ℂ)⁻¹ * ∑ l ∈ L, ZMod.stdAddChar (l * (a₁.val - a₂.val)) := by
  rw [show (fourierMatrix A L * (fourierMatrix A L)ᴴ) a₁ a₂ =
      ((fourierMatrix L A)ᴴ * fourierMatrix L A) a₂ a₁ by
    rw [fourierMatrix_transpose hcard, Matrix.mul_apply, Matrix.mul_apply]
    exact Finset.sum_congr rfl fun _ _ ↦ by simp [Matrix.conjTranspose_apply, mul_comm],
    conjTranspose_mul_fourierMatrix_apply]

/-- Spectral-pair characterization via one-sided unitarity of `fourierMatrix`. -/
theorem isSpectralPair_iff_conjTranspose_mul_fourierMatrix_eq_one {A L : Finset (ZMod M)} :
    IsSpectralPair A L ↔ A.card = L.card ∧ (fourierMatrix A L)ᴴ * fourierMatrix A L = 1 := by
  rw [isSpectralPair_iff]
  refine and_congr_right fun hcard ↦ ⟨fun horth ↦ ?_, fun hU l₁ hl₁ l₂ hl₂ hne ↦ ?_⟩
  · ext l₁ l₂; rw [conjTranspose_mul_fourierMatrix_apply]
    by_cases heq : l₁ = l₂
    · subst heq; simp [Nat.cast_ne_zero.mpr (hcard ▸ Finset.card_pos.mpr ⟨l₁.val, l₁.property⟩).ne']
    · rw [Matrix.one_apply_ne heq, horth l₂.val l₂.property l₁.val l₁.property (fun h ↦ heq
        (Subtype.ext h.symm)),
        mul_zero]
  · have h12 := congrFun (congrFun hU ⟨l₂, hl₂⟩) ⟨l₁, hl₁⟩
    rw [conjTranspose_mul_fourierMatrix_apply,
      Matrix.one_apply_ne (fun h ↦ hne (congrArg Subtype.val h).symm)] at h12
    exact (mul_eq_zero.mp h12).resolve_left
      (inv_ne_zero (Nat.cast_ne_zero.mpr (hcard ▸ Finset.card_pos.mpr ⟨l₁, hl₁⟩).ne'))

/-- Spectral-pair characterization via two-sided unitarity of `fourierMatrix`. -/
theorem isSpectralPair_iff_fourierMatrix_unitary {A L : Finset (ZMod M)} :
    IsSpectralPair A L ↔ A.card = L.card ∧
      (fourierMatrix A L)ᴴ * fourierMatrix A L = 1 ∧
      fourierMatrix A L * (fourierMatrix A L)ᴴ = 1 := by
  rw [isSpectralPair_iff_conjTranspose_mul_fourierMatrix_eq_one]
  refine and_congr_right fun hcard ↦ ⟨fun hU ↦ ⟨hU, ?_⟩, fun h ↦ h.1⟩
  exact (Matrix.mul_eq_one_comm_of_card_eq _ _ _ (by simpa using hcard.symm)).mp hU

/-- Symmetry of finite spectral pairs: `IsSpectralPair A L` implies `IsSpectralPair L A`. -/
theorem IsSpectralPair.symm {A L : Finset (ZMod M)} (h : IsSpectralPair A L) :
    IsSpectralPair L A := by
  obtain ⟨hcard, _, hright⟩ := isSpectralPair_iff_fourierMatrix_unitary.mp h
  refine isSpectralPair_iff_conjTranspose_mul_fourierMatrix_eq_one.mpr ⟨hcard.symm, ?_⟩
  ext a₁ a₂
  have h12 := congrFun (congrFun hright a₂) a₁
  rw [mul_conjTranspose_fourierMatrix_apply hcard] at h12
  rw [conjTranspose_mul_fourierMatrix_apply, h12, Matrix.one_apply, Matrix.one_apply]
  simp [eq_comm]

/-- Symmetry equivalence `IsSpectralPair A L ↔ IsSpectralPair L A`. -/
theorem isSpectralPair_comm {A L : Finset (ZMod M)} :
    IsSpectralPair A L ↔ IsSpectralPair L A := ⟨IsSpectralPair.symm, IsSpectralPair.symm⟩

/-- Dual orthogonality relation on $L$ for any spectral pair $(A, L)$:
$\sum_{l \in L} e^{2\pi i (a_1 - a_2) l / M} = |A| \cdot \delta_{a_1, a_2}$ for $a_1, a_2 \in A$. -/
theorem IsSpectralPair.sum_stdAddChar_sub_dual_eq_ite {A L : Finset (ZMod M)}
    (h : IsSpectralPair A L) {a₁ a₂ : ZMod M} (ha₁ : a₁ ∈ A) (ha₂ : a₂ ∈ A) :
    ∑ l ∈ L, ZMod.stdAddChar ((a₁ - a₂) * l) = if a₁ = a₂ then (A.card : ℂ) else 0 := by
  split_ifs with heq
  · subst heq; simp [h.card_eq]
  · simpa [mul_comm] using h.symm.sum_stdAddChar_sub_eq_zero ha₁ ha₂ heq

/-- Translating $A$ preserves `IsSpectralPair A L`. -/
theorem IsSpectralPair.vadd_left {A L : Finset (ZMod M)} (h : IsSpectralPair A L) (t : ZMod M) :
    IsSpectralPair (t +ᵥ A) L := by
  rw [isSpectralPair_iff] at h ⊢
  refine ⟨by rw [Finset.card_vadd_finset, h.1], fun l₁ hl₁ l₂ hl₂ hne ↦ ?_⟩
  rw [Finset.vadd_finset_def,
    Finset.sum_image (g := (t +ᵥ ·)) (fun _ _ _ _ heq ↦ add_right_injective t heq)]
  have hfac : (∑ a ∈ A, ZMod.stdAddChar ((t + a) * (l₁ - l₂))) =
      ZMod.stdAddChar (t * (l₁ - l₂)) * ∑ a ∈ A, ZMod.stdAddChar (a * (l₁ - l₂)) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by rw [add_mul, AddChar.map_add_eq_mul]
  simpa only [vadd_eq_add] using hfac.trans (by rw [h.2 l₁ hl₁ l₂ hl₂ hne, mul_zero])

/-- Translating $L$ preserves `IsSpectralPair A L`. -/
theorem IsSpectralPair.vadd_right {A L : Finset (ZMod M)} (h : IsSpectralPair A L) (t : ZMod M) :
    IsSpectralPair A (t +ᵥ L) := (h.symm.vadd_left t).symm

@[simp, grind =]
theorem isSpectralPair_vadd_left_iff {A L : Finset (ZMod M)} (t : ZMod M) :
    IsSpectralPair (t +ᵥ A) L ↔ IsSpectralPair A L :=
  ⟨fun h ↦ by simpa [neg_vadd_vadd] using h.vadd_left (-t), fun h ↦ h.vadd_left t⟩

@[simp, grind =]
theorem isSpectralPair_vadd_right_iff {A L : Finset (ZMod M)} (t : ZMod M) :
    IsSpectralPair A (t +ᵥ L) ↔ IsSpectralPair A L :=
  ⟨fun h ↦ by simpa [neg_vadd_vadd] using h.vadd_right (-t), fun h ↦ h.vadd_right t⟩

/-- The normalized discrete exponential vector $a \mapsto |A|^{-1/2} e^{2\pi i a l / M}$ in
`EuclideanSpace ℂ A`. -/
noncomputable def fourierVec (A : Finset (ZMod M)) (l : ZMod M) : EuclideanSpace ℂ A :=
  WithLp.toLp 2 fun a : A ↦ (Real.sqrt A.card : ℂ)⁻¹ * ZMod.stdAddChar (a.val * l)

theorem fourierVec_def (A : Finset (ZMod M)) (l : ZMod M) :
    fourierVec A l =
      WithLp.toLp 2 fun a : A ↦ (Real.sqrt A.card : ℂ)⁻¹ * ZMod.stdAddChar (a.val * l) := by rfl

@[simp, grind =]
theorem fourierVec_apply (A : Finset (ZMod M)) (l : ZMod M) (a : A) :
    fourierVec A l a = (Real.sqrt A.card : ℂ)⁻¹ * ZMod.stdAddChar (a.val * l) := by rfl

/-- Inner product of two normalized discrete exponential vectors in `EuclideanSpace ℂ A`. -/
theorem inner_fourierVec (A : Finset (ZMod M)) (l₁ l₂ : ZMod M) :
    ⟪fourierVec A l₁, fourierVec A l₂⟫_ℂ =
      (A.card : ℂ)⁻¹ * ∑ a ∈ A, ZMod.stdAddChar (a * (l₂ - l₁)) := by
  rw [PiLp.inner_apply]
  simp_rw [fourierVec_apply, RCLike.inner_apply, map_mul, map_inv₀, Complex.conj_ofReal,
    mul_mul_mul_comm, inv_sqrt_card_mul_self, ← Complex.star_def, mul_comm (ZMod.stdAddChar _),
    star_mul_stdAddChar, ← mul_sub]
  rw [← Finset.mul_sum, Finset.sum_coe_sort A (fun a ↦ ZMod.stdAddChar (a * (l₂ - l₁)))]

/-- Spectral-pair characterization via orthonormality of `{fourierVec A l : l ∈ L}`. -/
theorem isSpectralPair_iff_orthonormal_fourierVec {A L : Finset (ZMod M)} :
    IsSpectralPair A L ↔ A.card = L.card ∧ Orthonormal ℂ (fun l : L ↦ fourierVec A l.val) := by
  classical
  rw [isSpectralPair_iff_conjTranspose_mul_fourierMatrix_eq_one, orthonormal_iff_ite]
  refine and_congr_right fun _ ↦ ⟨fun hU l₁ l₂ ↦ ?_, fun horth ↦ ?_⟩
  · have h12 := congrFun (congrFun hU l₁) l₂
    rw [conjTranspose_mul_fourierMatrix_apply] at h12
    rw [inner_fourierVec, h12, Matrix.one_apply]
  · ext l₁ l₂
    rw [conjTranspose_mul_fourierMatrix_apply, ← inner_fourierVec, horth l₁ l₂, Matrix.one_apply]

/-- Spectral-pair characterization via orthonormal bases of `EuclideanSpace ℂ A`. -/
theorem isSpectralPair_iff_exists_orthonormalBasis {A L : Finset (ZMod M)} :
    IsSpectralPair A L ↔
      ∃ b : OrthonormalBasis L ℂ (EuclideanSpace ℂ A), ∀ l : L, b l = fourierVec A l.val := by
  rw [isSpectralPair_iff_orthonormal_fourierVec]
  refine ⟨fun ⟨hcard, hon⟩ ↦ ?_, fun ⟨b, hb⟩ ↦ ?_⟩
  · have hfin : Fintype.card L = Module.finrank ℂ (EuclideanSpace ℂ A) := by
      rw [finrank_euclideanSpace, Fintype.card_coe, Fintype.card_coe, hcard]
    let bas := basisOfLinearIndependentOfCardEqFinrank' (fun l : L ↦ fourierVec A l.val)
      hon.linearIndependent hfin
    have hbas : (bas : L → EuclideanSpace ℂ A) = fun l : L ↦ fourierVec A l.val :=
      coe_basisOfLinearIndependentOfCardEqFinrank' _ _ _
    exact ⟨bas.toOrthonormalBasis (hbas.symm ▸ hon), fun l ↦ by
      rw [Module.Basis.coe_toOrthonormalBasis, hbas]⟩
  · have hfin := Module.finrank_eq_card_basis b.toBasis
    rw [finrank_euclideanSpace, Fintype.card_coe, Fintype.card_coe] at hfin
    exact ⟨hfin, (funext fun l ↦ (hb l).symm) ▸ b.orthonormal⟩

/-- A finite subset $A \subseteq \mathbb{Z}/M\mathbb{Z}$ is **spectral** if it admits a spectrum
$L \subseteq \mathbb{Z}/M\mathbb{Z}$ making `(A, L)` a spectral pair. -/
def IsSpectral (A : Finset (ZMod M)) : Prop :=
  ∃ L : Finset (ZMod M), IsSpectralPair A L

theorem isSpectral_def (A : Finset (ZMod M)) :
    IsSpectral A = ∃ L : Finset (ZMod M), IsSpectralPair A L := by rfl

@[grind =]
theorem isSpectral_iff {A : Finset (ZMod M)} :
    IsSpectral A ↔ ∃ L : Finset (ZMod M), IsSpectralPair A L := Iff.rfl

@[simp, grind =]
theorem isSpectral_vadd_iff (t : ZMod M) (A : Finset (ZMod M)) :
    IsSpectral (t +ᵥ A) ↔ IsSpectral A := by
  simp only [isSpectral_iff, isSpectralPair_vadd_left_iff]

@[simp]
theorem isSpectral_empty : IsSpectral (∅ : Finset (ZMod M)) :=
  ⟨∅, isSpectralPair_iff.mpr ⟨rfl, fun _ hl ↦ (Finset.notMem_empty _ hl).elim⟩⟩

@[simp]
theorem isSpectral_singleton (a : ZMod M) : IsSpectral ({a} : Finset (ZMod M)) :=
  ⟨{0}, isSpectralPair_iff.mpr ⟨by simp, fun l₁ hl₁ l₂ hl₂ hne ↦ by
    simp only [Finset.mem_singleton] at hl₁ hl₂; exact absurd (hl₁.trans hl₂.symm) hne⟩⟩

@[simp]
theorem isSpectral_univ : IsSpectral (Finset.univ : Finset (ZMod M)) := by
  refine ⟨Finset.univ, isSpectralPair_iff.mpr ⟨rfl, fun l₁ _ l₂ _ hne ↦ ?_⟩⟩
  have h1 : ZMod.stdAddChar (l₁ - l₂) ≠ 1 := fun h ↦
    sub_ne_zero.mpr hne (injective_stdAddChar (h.trans (AddChar.map_zero_eq_one _).symm))
  have hshift : ZMod.stdAddChar (l₁ - l₂) * ∑ a : ZMod M, ZMod.stdAddChar (a * (l₁ - l₂)) =
      ∑ a : ZMod M, ZMod.stdAddChar (a * (l₁ - l₂)) := by
    rw [Finset.mul_sum]
    exact Finset.sum_equiv (Equiv.addLeft (1 : ZMod M)) (by simp) fun a _ ↦ by
      simp [add_mul, AddChar.map_add_eq_mul]
  exact (mul_eq_zero.mp (show (ZMod.stdAddChar (l₁ - l₂) - 1) *
    ∑ a : ZMod M, ZMod.stdAddChar (a * (l₁ - l₂)) = 0 by linear_combination hshift)).resolve_left
    (sub_ne_zero.mpr h1)

end FiniteSpectralPair

/-! ### Łaba's Explicit Dual Spectrum and `(T1) + (T2) ⇒ Spectrality` in `ZMod M` -/

section LabaDualSpectrum

/-- Łaba's explicit dual spectrum built from the prime-power cyclotomic divisors $S_A$ of
`setMaskPoly A`: the Minkowski sumset over $s = p^\alpha \in S_A$ of
$\{c (M / s) \bmod M : 0 \le c < p\}$. -/
noncomputable def t2DualSpectrum {M : ℕ} (A : Finset (ZMod M)) : Finset (ZMod M) :=
  ∑ s ∈ primePowCyclotomicDivisors A,
    (Finset.range s.minFac).image fun c ↦ ((c * (M / s) : ℕ) : ZMod M)

theorem t2DualSpectrum_def {M : ℕ} (A : Finset (ZMod M)) :
    t2DualSpectrum A =
      ∑ s ∈ primePowCyclotomicDivisors A,
        (Finset.range s.minFac).image fun c ↦ ((c * (M / s) : ℕ) : ZMod M) := by rfl

private def dualPrimePow (M s : ℕ) : ℕ :=
  s.minFac ^ (M.factorization s.minFac + 1 - s.factorization s.minFac)

private lemma dualPrimePow_prime_pow {M p α : ℕ} (hp : p.Prime) (hα : 1 ≤ α) :
    dualPrimePow M (p ^ α) = p ^ (M.factorization p + 1 - α) := by
  rw [dualPrimePow, hp.pow_minFac (by lia), hp.factorization_pow, Finsupp.single_eq_same]

private lemma div_prime_pow_eq_pow_mul_primeCofactor {M p α : ℕ} (hp : p.Prime)
    (hα : α ≤ M.factorization p) : M / p ^ α = p ^ (M.factorization p - α) * primeCofactor M p := by
  conv_lhs =>
    rw [← pow_factorization_mul_primeCofactor (M := M) (p := p), ← Nat.add_sub_of_le hα,
      pow_add, mul_assoc]
  exact Nat.mul_div_cancel_left _ (pow_pos hp.pos α)

private lemma mem_sum_fiber_iff {M : ℕ} (S : Finset ℕ) (x : ZMod M) :
    x ∈ (∑ s ∈ S, (Finset.range s.minFac).image fun c ↦ ((c * (M / s) : ℕ) : ZMod M)) ↔
      ∃ c : ℕ → ℕ, (∀ s ∈ S, c s < s.minFac) ∧
        ∑ s ∈ S, ((c s * (M / s) : ℕ) : ZMod M) = x := by
  classical
  induction S using Finset.induction generalizing x with
  | empty =>
    simp only [Finset.sum_empty, Finset.notMem_empty, IsEmpty.forall_iff, implies_true, true_and]
    change x ∈ ({0} : Finset (ZMod M)) ↔ ∃ _ : ℕ → ℕ, (0 : ZMod M) = x; simp [eq_comm]
  | insert a S ha ih =>
    rw [Finset.sum_insert ha, Finset.mem_add]
    refine ⟨?_, fun ⟨c, hc, hsum⟩ ↦ ⟨((c a * (M / a) : ℕ) : ZMod M),
      Finset.mem_image.mpr ⟨c a, Finset.mem_range.mpr (hc a (Finset.mem_insert_self a S)), rfl⟩,
      ∑ s ∈ S, ((c s * (M / s) : ℕ) : ZMod M),
      (ih _).mpr ⟨c, fun s hs ↦ hc s (Finset.mem_insert_of_mem hs), rfl⟩,
      by rw [← hsum, Finset.sum_insert ha]⟩⟩
    rintro ⟨u, hu, v, hv, rfl⟩
    rcases Finset.mem_image.mp hu with ⟨ca, hca, rfl⟩; rcases (ih v).mp hv with ⟨c, hc, rfl⟩
    refine ⟨Function.update c a ca, fun s hs ↦ ?_, ?_⟩
    · rcases Finset.mem_insert.mp hs with rfl | hsS
      · simpa using Finset.mem_range.mp hca
      · have hne : s ≠ a := fun h ↦ ha (h ▸ hsS); simpa [hne] using hc s hsS
    · rw [Finset.sum_insert ha, Function.update_self]
      exact congrArg _ (Finset.sum_congr rfl fun s hs ↦ by
        have hne : s ≠ a := fun h ↦ ha (h ▸ hs); simp [hne])

/-- Membership in `t2DualSpectrum A` as a bounded-digit sum over $S_A$. -/
theorem mem_t2DualSpectrum_iff_exists {M : ℕ} {A : Finset (ZMod M)} {l : ZMod M} :
    l ∈ t2DualSpectrum A ↔
      ∃ c : ℕ → ℕ, (∀ s ∈ primePowCyclotomicDivisors A, c s < s.minFac) ∧
        ∑ s ∈ primePowCyclotomicDivisors A, ((c s * (M / s) : ℕ) : ZMod M) = l :=
  mem_sum_fiber_iff (primePowCyclotomicDivisors A) l

variable {M : ℕ} [NeZero M]

private lemma dualPrimePow_props {s : ℕ} (hsM : s ∣ M) (hsP : IsPrimePow s) :
    dualPrimePow M (dualPrimePow M s) = s ∧ dualPrimePow M s ∈ M.divisors.filter IsPrimePow ∧
      (dualPrimePow M s).minFac = s.minFac := by
  obtain ⟨p, α, hp, hα, rfl⟩ := (isPrimePow_nat_iff s).mp hsP
  have hle : α ≤ M.factorization p := (hp.pow_dvd_iff_le_factorization (NeZero.ne M)).mp hsM
  rw [dualPrimePow_prime_pow hp hα, dualPrimePow_prime_pow hp (by lia),
    hp.pow_minFac (by lia), hp.pow_minFac hα.ne', Finset.mem_filter, Nat.mem_divisors]
  exact ⟨congrArg (p ^ ·) (by lia),
    ⟨⟨(pow_dvd_pow p (by lia : M.factorization p + 1 - α ≤ M.factorization p)).trans
      (Nat.ordProj_dvd M p), NeZero.ne M⟩, hp.isPrimePow.pow (by lia)⟩, rfl⟩

private lemma mem_image_dualPrimePow_iff (A : Finset (ZMod M)) {p : ℕ} (hp : p ∈ M.primeFactors)
    {j : ℕ} (hj : j < M.factorization p) :
    p ^ (j + 1) ∈ (primePowCyclotomicDivisors A).image (dualPrimePow M) ↔
      p ^ (M.factorization p - j) ∈ primePowCyclotomicDivisors A := by
  classical
  have hpr := Nat.prime_of_mem_primeFactors hp
  refine ⟨fun hmem ↦ ?_, fun hmem ↦ Finset.mem_image.mpr ⟨p ^ (M.factorization p - j), hmem,
    by rw [dualPrimePow_prime_pow hpr (by lia)]; congr 1; lia⟩⟩
  rcases Finset.mem_image.mp hmem with ⟨s, hs, hseq⟩
  rcases mem_primePowCyclotomicDivisors_iff.mp hs with ⟨hsM, hsP, _⟩
  have hinv := (dualPrimePow_props hsM hsP).1
  rw [hseq, dualPrimePow_prime_pow hpr (by lia),
    show M.factorization p + 1 - (j + 1) = M.factorization p - j by lia] at hinv
  rwa [hinv]

private lemma sum_primePowCyclotomicDivisors_eq_biUnion (A : Finset (ZMod M)) (f : ℕ → ZMod M) :
    ∑ s ∈ primePowCyclotomicDivisors A, f s =
      ∑ p ∈ M.primeFactors, ∑ α ∈ primeExponents A p, f (p ^ α) := by
  classical
  have hset : primePowCyclotomicDivisors A =
      M.primeFactors.biUnion fun p ↦ (primeExponents A p).image (p ^ ·) := by
    ext s; simp only [mem_primePowCyclotomicDivisors_iff, Finset.mem_biUnion, Finset.mem_image,
      mem_primeExponents_iff]
    constructor
    · rintro ⟨hsM, hsP, hdvd⟩; obtain ⟨p, α, hp, hα, rfl⟩ := (isPrimePow_nat_iff s).mp hsP
      exact ⟨p, Nat.mem_primeFactors.mpr ⟨hp, (dvd_pow_self p hα.ne').trans hsM, NeZero.ne M⟩,
        α, ⟨hα, (hp.pow_dvd_iff_le_factorization (NeZero.ne M)).mp hsM, hdvd⟩, rfl⟩
    · rintro ⟨p, hp, α, ⟨hα, hle, hdvd⟩, rfl⟩
      exact ⟨(pow_dvd_pow p hle).trans (Nat.ordProj_dvd M p),
        (Nat.prime_of_mem_primeFactors hp).isPrimePow.pow (by lia), hdvd⟩
  rw [hset, Finset.sum_biUnion]
  · exact Finset.sum_congr rfl fun p hp ↦ Finset.sum_image fun _ _ _ _ heq ↦
      Nat.pow_right_injective (Nat.prime_of_mem_primeFactors hp).one_lt heq
  · intro p₁ hp₁ p₂ hp₂ hne; rw [Function.onFun, Finset.disjoint_left]; intro s hs₁ hs₂
    rcases Finset.mem_image.mp hs₁ with ⟨α₁, hα₁, rfl⟩
    rcases Finset.mem_image.mp hs₂ with ⟨α₂, hα₂, heq⟩
    have h1 := (Nat.prime_of_mem_primeFactors hp₁).pow_minFac
      (by have := (mem_primeExponents_iff.mp hα₁).1; lia : α₁ ≠ 0)
    have h2 := (Nat.prime_of_mem_primeFactors hp₂).pow_minFac
      (by have := (mem_primeExponents_iff.mp hα₂).1; lia : α₂ ≠ 0)
    exact hne (by rw [← h1, ← heq, h2])

private lemma mkOfDigits_eq_sum_primePow (A : Finset (ZMod M)) (d : ℕ → ℕ → ℕ)
    (hd0 : ∀ p ∈ M.primeFactors, ∀ j < M.factorization p,
      p ^ (M.factorization p - j) ∉ primePowCyclotomicDivisors A → d p j = 0) :
    mkOfDigits M d = ∑ s ∈ primePowCyclotomicDivisors A,
      ((d s.minFac (M.factorization s.minFac - s.factorization s.minFac) * (M / s) : ℕ) :
        ZMod M) := by
  classical
  rw [mkOfDigits_def, sum_primePowCyclotomicDivisors_eq_biUnion]
  refine Finset.sum_congr rfl fun p hp ↦ ?_
  have hpr := Nat.prime_of_mem_primeFactors hp
  let filt := (Finset.range (M.factorization p)).filter
    fun j ↦ p ^ (M.factorization p - j) ∈ primePowCyclotomicDivisors A
  rw [(Finset.sum_subset (Finset.filter_subset _ _) (s₁ := filt) fun j hj hnot ↦ by
    simp [hd0 p hp j (Finset.mem_range.mp hj) fun hm ↦
      hnot (Finset.mem_filter.mpr ⟨hj, hm⟩)]).symm]
  refine Finset.sum_bij (fun j _ ↦ M.factorization p - j)
    (fun j hj ↦ by
      rcases Finset.mem_filter.mp hj with ⟨hj_lt, hmem⟩; rw [Finset.mem_range] at hj_lt
      exact mem_primeExponents_iff_mem_primePowCyclotomicDivisors.mpr ⟨by lia, by lia, hmem⟩)
    (fun j₁ hj₁ j₂ hj₂ heq ↦ by
      have := Finset.mem_range.mp (Finset.mem_filter.mp hj₁).1
      have := Finset.mem_range.mp (Finset.mem_filter.mp hj₂).1; lia)
    (fun α hα ↦ by
      rcases mem_primeExponents_iff_mem_primePowCyclotomicDivisors.mp hα with ⟨h1, hle, hmem⟩
      exact ⟨M.factorization p - α, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by lia), by
        rwa [show M.factorization p - (M.factorization p - α) = α by lia]⟩, by lia⟩)
    (fun j hj ↦ by
      have := Finset.mem_range.mp (Finset.mem_filter.mp hj).1
      rw [hpr.pow_minFac (by lia : M.factorization p - j ≠ 0), hpr.factorization_pow,
        Finsupp.single_eq_same, div_prime_pow_eq_pow_mul_primeCofactor hpr (by lia),
        show M.factorization p - (M.factorization p - j) = j by lia]; push_cast; ring)

/-- Base-$p$ array-digit membership characterization of `t2DualSpectrum A`. -/
theorem mem_t2DualSpectrum_iff {A : Finset (ZMod M)} {l : ZMod M} :
    l ∈ t2DualSpectrum A ↔
      ∀ p ∈ M.primeFactors, ∀ j < M.factorization p,
        p ^ (M.factorization p - j) ∉ primePowCyclotomicDivisors A → arrayDigit l p j = 0 := by
  classical
  rw [mem_t2DualSpectrum_iff_exists]
  refine ⟨?_, fun hl ↦ ⟨fun s ↦
      arrayDigit l s.minFac (M.factorization s.minFac - s.factorization s.minFac),
    fun s hs ↦ arrayDigit_lt l (Nat.minFac_prime
      (mem_primePowCyclotomicDivisors_iff.mp hs).2.1.ne_one) _, by
      conv_rhs => rw [← mkOfDigits_arrayDigit l]
      exact (mkOfDigits_eq_sum_primePow A (arrayDigit l) hl).symm⟩⟩
  rintro ⟨c, hc, rfl⟩
  let d : ℕ → ℕ → ℕ := fun p j ↦
    if p ^ (M.factorization p - j) ∈ primePowCyclotomicDivisors A
    then c (p ^ (M.factorization p - j)) else 0
  have hd : ∀ p ∈ M.primeFactors, ∀ j < M.factorization p, d p j < p := fun p hp j hj ↦ by
    have hpr := Nat.prime_of_mem_primeFactors hp; dsimp only [d]; split_ifs with hmem
    · simpa [hpr.pow_minFac (by lia : M.factorization p - j ≠ 0)] using hc _ hmem
    · exact hpr.pos
  have hmk : mkOfDigits M d =
      ∑ s ∈ primePowCyclotomicDivisors A, ((c s * (M / s) : ℕ) : ZMod M) := by
    rw [mkOfDigits_eq_sum_primePow A d (fun p _ j _ hnot ↦ by
      dsimp only [d]; exact ite_eq_right_iff.mpr fun h ↦ absurd h hnot)]
    refine Finset.sum_congr rfl fun s hs ↦ ?_
    rcases mem_primePowCyclotomicDivisors_iff.mp hs with ⟨hsM, hsP, _⟩
    obtain ⟨p, α, hp, hα, rfl⟩ := (isPrimePow_nat_iff s).mp hsP
    have hle : α ≤ M.factorization p := (hp.pow_dvd_iff_le_factorization (NeZero.ne M)).mp hsM
    dsimp only [d]
    rw [hp.pow_minFac hα.ne', hp.factorization_pow, Finsupp.single_eq_same,
      show M.factorization p - (M.factorization p - α) = α by lia,
      ite_eq_left_iff.mpr fun h ↦ absurd hs h]
  rw [← hmk]; intro p hp j hj hnot
  rw [arrayDigit_mkOfDigits hd hp hj]; dsimp only [d]
  exact ite_eq_right_iff.mpr fun h ↦ absurd h hnot

private lemma t2DualSpectrum_eq_spectrumStandardSet (A : Finset (ZMod M)) :
    t2DualSpectrum A =
      spectrumStandardSet M ((primePowCyclotomicDivisors A).image (dualPrimePow M)) := by
  classical
  ext l; rw [mem_t2DualSpectrum_iff, mem_spectrumStandardSet_iff]
  refine ⟨fun h p hp β hβ hnot ↦ ?_, fun h p hp j hj hnot ↦ by
    simpa using h p hp (j + 1) (Finset.mem_Icc.mpr ⟨by lia, by lia⟩)
      (by rwa [mem_image_dualPrimePow_iff A hp hj])⟩
  rcases Finset.mem_Icc.mp hβ with ⟨hβ1, hβn⟩
  exact h p hp (β - 1) (by lia) (by
    rwa [← mem_image_dualPrimePow_iff A hp (by lia : β - 1 < M.factorization p),
      show β - 1 + 1 = β by lia])

@[simp]
theorem zero_mem_t2DualSpectrum (A : Finset (ZMod M)) : (0 : ZMod M) ∈ t2DualSpectrum A := by
  rw [t2DualSpectrum_eq_spectrumStandardSet]; exact zero_mem_spectrumStandardSet M _

theorem t2DualSpectrum_nonempty (A : Finset (ZMod M)) : (t2DualSpectrum A).Nonempty :=
  ⟨0, zero_mem_t2DualSpectrum A⟩

@[simp, grind =]
theorem t2DualSpectrum_vadd (t : ZMod M) (A : Finset (ZMod M)) :
    t2DualSpectrum (t +ᵥ A) = t2DualSpectrum A := by
  rw [t2DualSpectrum_def, t2DualSpectrum_def, primePowCyclotomicDivisors_vadd]

/-- Unconditional cardinality formula for `t2DualSpectrum A`:
$|L_A| = \prod_{s \in S_A} \mathrm{minFac}(s)$. -/
theorem card_t2DualSpectrum (A : Finset (ZMod M)) :
    (t2DualSpectrum A).card = ∏ s ∈ primePowCyclotomicDivisors A, s.minFac := by
  classical
  have hpr := fun (s : ℕ) (hs : s ∈ primePowCyclotomicDivisors A) ↦
    dualPrimePow_props (M := M) (mem_primePowCyclotomicDivisors_iff.mp hs).1
      (mem_primePowCyclotomicDivisors_iff.mp hs).2.1
  rw [t2DualSpectrum_eq_spectrumStandardSet, card_spectrumStandardSet]
  · rw [Finset.prod_image]
    · exact Finset.prod_congr rfl fun s hs ↦ (hpr s hs).2.2
    · intro s₁ hs₁ s₂ hs₂ heq; rw [← (hpr s₁ hs₁).1, ← (hpr s₂ hs₂).1, heq]
  · intro t ht; rcases Finset.mem_image.mp ht with ⟨s, hs, rfl⟩; exact (hpr s hs).2.1

/-- Under `(T1)`, Łaba's dual spectrum `t2DualSpectrum A` has the same cardinality as $A$. -/
theorem card_t2DualSpectrum_of_satisfiesT1 {A : Finset (ZMod M)} (hT1 : SatisfiesT1 A) :
    (t2DualSpectrum A).card = A.card := by
  rw [card_t2DualSpectrum, ← satisfiesT1_iff_nat.mp hT1]

private lemma isPrimitiveRoot_stdAddChar (x : ZMod M) :
    IsPrimitiveRoot (ZMod.stdAddChar x) (M / Nat.gcd x.val M) := by
  set g := Nat.gcd x.val M
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_right _ (NeZero.pos M)
  have hd_pos : 0 < M / g :=
    Nat.div_pos (Nat.le_of_dvd (NeZero.pos M) (Nat.gcd_dvd_right _ _)) hg_pos
  rw [show ZMod.stdAddChar x =
      Complex.exp (2 * Real.pi * Complex.I * (((x.val / g : ℕ) : ℂ) / ((M / g : ℕ) : ℂ))) by
    rw [show ZMod.stdAddChar x = Complex.exp (2 * Real.pi * Complex.I * (x.val : ℂ) / (M : ℂ)) by
      simpa using ZMod.stdAddChar_coe (N := M) (x.val : ℤ)]; congr 1
    rw [show (x.val : ℂ) = ((x.val / g : ℕ) : ℂ) * (g : ℂ) by
      exact_mod_cast (Nat.div_mul_cancel (Nat.gcd_dvd_left x.val M)).symm,
      show (M : ℂ) = ((M / g : ℕ) : ℂ) * (g : ℂ) by
        exact_mod_cast (Nat.div_mul_cancel (Nat.gcd_dvd_right x.val M)).symm]
    field_simp [Nat.cast_ne_zero.mpr hg_pos.ne', Nat.cast_ne_zero.mpr hd_pos.ne']]
  exact Complex.isPrimitiveRoot_exp_of_coprime _ _ hd_pos.ne' (Nat.coprime_div_gcd_div_gcd hg_pos)

private lemma aeval_stdAddChar_setMaskPoly (A : Finset (ZMod M)) (x : ZMod M) :
    Polynomial.aeval (ZMod.stdAddChar x) (setMaskPoly A) = ∑ a ∈ A, ZMod.stdAddChar (a * x) := by
  rw [setMaskPoly_def, map_sum]
  exact Finset.sum_congr rfl fun a _ ↦ by
    rw [map_pow, Polynomial.aeval_X, ← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, natCast_zmod_val]

/-- **Łaba's Theorem in `ZMod M`**: if $A \subseteq \mathbb{Z}/M\mathbb{Z}$ satisfies `(T1)` and
`(T2)`, then $(A, L_A)$ is a spectral pair with $L_A = \mathrm{t2DualSpectrum}(A)$. -/
theorem isSpectralPair_t2DualSpectrum {A : Finset (ZMod M)}
    (hT1 : SatisfiesT1 A) (hT2 : SatisfiesT2 A) :
    IsSpectralPair A (t2DualSpectrum A) := by
  classical
  rw [isSpectralPair_iff]
  refine ⟨(card_t2DualSpectrum_of_satisfiesT1 hT1).symm, fun l₁ hl₁ l₂ hl₂ hne ↦ ?_⟩
  set x : ZMod M := l₁ - l₂; set g : ℕ := Nat.gcd x.val M; set d : ℕ := M / g
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_right _ (NeZero.pos M)
  have hg_lt_M : g < M := lt_of_le_of_ne (Nat.le_of_dvd (NeZero.pos M) (Nat.gcd_dvd_right _ _))
    fun hge ↦ sub_ne_zero.mpr hne <| (ZMod.val_eq_zero x).mp <| by
      have hdvd : g ∣ x.val := Nat.gcd_dvd_left x.val M
      rw [hge] at hdvd; exact Nat.eq_zero_of_dvd_of_lt hdvd (ZMod.val_lt x)
  have hd_mul : d * g = M := Nat.div_mul_cancel (Nat.gcd_dvd_right x.val M)
  have hd_gt_one : 1 < d := by nlinarith
  have hd_pos : 0 < d := zero_lt_one.trans hd_gt_one
  set S : Finset ℕ := d.primeFactors.image fun p ↦ p ^ d.factorization p
  have hS_ne : S.Nonempty := Finset.Nonempty.image ⟨d.minFac,
    Nat.mem_primeFactors.mpr ⟨Nat.minFac_prime hd_gt_one.ne', Nat.minFac_dvd d, hd_pos.ne'⟩⟩ _
  have hS_cop : (S : Set ℕ).Pairwise Nat.Coprime := by
    intro s₁ hs₁ s₂ hs₂ hsne
    rcases Finset.mem_image.mp (Finset.mem_coe.mp hs₁) with ⟨p₁, hp₁, rfl⟩
    rcases Finset.mem_image.mp (Finset.mem_coe.mp hs₂) with ⟨p₂, hp₂, rfl⟩
    exact ((Nat.coprime_primes (Nat.prime_of_mem_primeFactors hp₁)
      (Nat.prime_of_mem_primeFactors hp₂)).mpr (fun heq ↦ hsne (by subst heq; rfl))).pow _ _
  have hS_prod : ∏ s ∈ S, s = d := by
    rw [Finset.prod_image]
    · simpa [Finsupp.prod, Nat.support_factorization] using
        Nat.prod_factorization_pow_eq_self hd_pos.ne'
    · intro p₁ hp₁ p₂ hp₂ heq; dsimp only at heq
      have h1 : d.factorization p₁ ≠ 0 :=
        Finsupp.mem_support_iff.mp (by rwa [Nat.support_factorization])
      have h2 : d.factorization p₂ ≠ 0 :=
        Finsupp.mem_support_iff.mp (by rwa [Nat.support_factorization])
      rw [← (Nat.prime_of_mem_primeFactors hp₁).pow_minFac h1, heq,
        (Nat.prime_of_mem_primeFactors hp₂).pow_minFac h2]
  have hg_mem_div : g ∈ divSet (spectrumStandardSet M
      ((primePowCyclotomicDivisors A).image (dualPrimePow M))) := by
    rw [mem_divSet_iff]; rw [t2DualSpectrum_eq_spectrumStandardSet] at hl₁ hl₂
    exact ⟨l₁, hl₁, l₂, hl₂, rfl⟩
  have hS_sub : S ⊆ primePowCyclotomicDivisors A := by
    intro s hs; rcases Finset.mem_image.mp hs with ⟨p, hp, rfl⟩
    have hpM : p ∈ M.primeFactors := Nat.primeFactors_mono ⟨g, by rw [hd_mul]⟩ (NeZero.ne M) hp
    have hfac_add : d.factorization p + g.factorization p = M.factorization p := by
      simpa [hd_mul] using
        (congrArg (fun f : ℕ →₀ ℕ ↦ f p) (Nat.factorization_mul hd_pos.ne' hg_pos.ne')).symm
    have hdfac_pos : 1 ≤ d.factorization p :=
      Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp (by rwa [Nat.support_factorization]))
    rcases (mem_divSet_spectrumStandardSet_iff.mp hg_mem_div).2 p hpM with hge | hmemD
    · lia
    · rw [mem_image_dualPrimePow_iff A hpM (by lia)] at hmemD
      rwa [show M.factorization p - g.factorization p = d.factorization p by lia] at hmemD
  obtain ⟨Q, hQ⟩ : Polynomial.cyclotomic d ℤ ∣ setMaskPoly A := hS_prod ▸ hT2 S hS_sub hS_cop hS_ne
  rw [← aeval_stdAddChar_setMaskPoly, hQ, map_mul, Polynomial.aeval_def,
    Polynomial.eval₂_eq_eval_map, Polynomial.map_cyclotomic,
    (isPrimitiveRoot_stdAddChar x).isRoot_cyclotomic hd_pos, zero_mul]

/-- Every subset $A \subseteq \mathbb{Z}/M\mathbb{Z}$ satisfying `(T1)` and `(T2)` is spectral. -/
theorem isSpectral_of_satisfiesT1_satisfiesT2 {A : Finset (ZMod M)}
    (hT1 : SatisfiesT1 A) (hT2 : SatisfiesT2 A) : IsSpectral A :=
  ⟨t2DualSpectrum A, isSpectralPair_t2DualSpectrum hT1 hT2⟩

/-- Every cyclic tile $A \oplus B = \mathbb{Z}/M\mathbb{Z}$ satisfying `(T2)` is spectral. -/
theorem IsTiling.isSpectral_of_satisfiesT2 {A B : Finset (ZMod M)}
    (h : IsTiling A B) (hT2 : SatisfiesT2 A) : IsSpectral A :=
  isSpectral_of_satisfiesT1_satisfiesT2 h.satisfiesT1_left hT2

end LabaDualSpectrum

end ZMod

/-! ### Part B: Lifting Cyclic Tilings and Spectra to Integer Unions in `ℝ` -/

namespace MeasureTheory

section IntTileUnion

/-- The closed union $\bigcup_{a \in A} [a, a + 1]$ in `EuclideanSpace ℝ (Fin 1)`. -/
def intTileUnion (A : Finset ℤ) : Set (EuclideanSpace ℝ (Fin 1)) :=
  ⋃ a ∈ A, {x : EuclideanSpace ℝ (Fin 1) | x 0 ∈ Set.Icc (a : ℝ) ((a : ℝ) + 1)}

theorem intTileUnion_def (A : Finset ℤ) : intTileUnion A =
    ⋃ a ∈ A, {x : EuclideanSpace ℝ (Fin 1) | x 0 ∈ Set.Icc (a : ℝ) ((a : ℝ) + 1)} := by rfl

@[simp, grind =]
theorem mem_intTileUnion_iff {A : Finset ℤ} {x : EuclideanSpace ℝ (Fin 1)} :
    x ∈ intTileUnion A ↔ ∃ a ∈ A, x 0 ∈ Set.Icc (a : ℝ) ((a : ℝ) + 1) := by
  simp only [intTileUnion_def, Set.mem_iUnion, Set.mem_ofPred_eq, exists_prop]

@[simp]
theorem intTileUnion_empty : intTileUnion (∅ : Finset ℤ) = ∅ := by ext x; simp

/-- The half-open union $\bigcup_{a \in A} [a, a + 1)$ in `EuclideanSpace ℝ (Fin 1)`. -/
def intTileUnionIco (A : Finset ℤ) : Set (EuclideanSpace ℝ (Fin 1)) :=
  ⋃ a ∈ A, {x : EuclideanSpace ℝ (Fin 1) | x 0 ∈ Set.Ico (a : ℝ) ((a : ℝ) + 1)}

theorem intTileUnionIco_def (A : Finset ℤ) : intTileUnionIco A =
    ⋃ a ∈ A, {x : EuclideanSpace ℝ (Fin 1) | x 0 ∈ Set.Ico (a : ℝ) ((a : ℝ) + 1)} := by rfl

@[simp, grind =]
theorem mem_intTileUnionIco_iff {A : Finset ℤ} {x : EuclideanSpace ℝ (Fin 1)} :
    x ∈ intTileUnionIco A ↔ ∃ a ∈ A, x 0 ∈ Set.Ico (a : ℝ) ((a : ℝ) + 1) := by
  simp only [intTileUnionIco_def, Set.mem_iUnion, Set.mem_ofPred_eq, exists_prop]

@[simp]
theorem intTileUnionIco_empty : intTileUnionIco (∅ : Finset ℤ) = ∅ := by ext x; simp

private lemma intIntervalIco_eq_vadd (a : ℤ) :
    {x : EuclideanSpace ℝ (Fin 1) | x 0 ∈ Set.Ico (a : ℝ) ((a : ℝ) + 1)} =
      EuclideanSpace.single (0 : Fin 1) (a : ℝ) +ᵥ unitCubeIco 1 := by
  ext x; simp only [Set.mem_ofPred_eq, Set.mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add,
    mem_unitCubeIco_iff, Fin.forall_fin_one, PiLp.add_apply, PiLp.neg_apply,
    PiLp.single_eq_same, Set.mem_Ico]
  exact ⟨fun ⟨_, _⟩ ↦ ⟨by linarith, by linarith⟩, fun ⟨_, _⟩ ↦ ⟨by linarith, by linarith⟩⟩

private lemma intIntervalIcc_eq_vadd (a : ℤ) :
    {x : EuclideanSpace ℝ (Fin 1) | x 0 ∈ Set.Icc (a : ℝ) ((a : ℝ) + 1)} =
      EuclideanSpace.single (0 : Fin 1) (a : ℝ) +ᵥ unitCube 1 := by
  ext x; simp only [Set.mem_ofPred_eq, Set.mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add,
    mem_unitCube_iff, Fin.forall_fin_one, PiLp.add_apply, PiLp.neg_apply,
    PiLp.single_eq_same, Set.mem_Icc]
  exact ⟨fun ⟨_, _⟩ ↦ ⟨by linarith, by linarith⟩, fun ⟨_, _⟩ ↦ ⟨by linarith, by linarith⟩⟩

private lemma pairwiseDisjoint_intIntervalIco (A : Finset ℤ) :
    Set.PairwiseDisjoint (A : Set ℤ)
      fun a ↦ {x : EuclideanSpace ℝ (Fin 1) | x 0 ∈ Set.Ico (a : ℝ) ((a : ℝ) + 1)} := by
  intro a _ b _ hab; rw [Function.onFun, Set.disjoint_left]; intro x ha hb
  simp only [Set.mem_ofPred_eq, Set.mem_Ico] at ha hb
  have : a < b + 1 := by exact_mod_cast (by linarith : (a : ℝ) < (b : ℝ) + 1)
  have : b < a + 1 := by exact_mod_cast (by linarith : (b : ℝ) < (a : ℝ) + 1)
  omega

private lemma vadd_ae_eq_vadd_one {Ω Ω' : Set (EuclideanSpace ℝ (Fin 1))}
    (hae : Ω =ᵐ[volume] Ω') (t : EuclideanSpace ℝ (Fin 1)) :
    (t +ᵥ Ω : Set (EuclideanSpace ℝ (Fin 1))) =ᵐ[volume] (t +ᵥ Ω') := by
  have hs : ∀ s₁ s₂ : Set (EuclideanSpace ℝ (Fin 1)), (t +ᵥ s₁) \ (t +ᵥ s₂) = t +ᵥ (s₁ \ s₂) :=
    fun _ _ ↦ by ext x; simp [Set.mem_vadd_set_iff_neg_vadd_mem]
  rw [ae_eq_set, hs, hs, measure_vadd, measure_vadd]; exact ae_eq_set.mp hae

/-- The half-open union `intTileUnionIco A` is Borel measurable. -/
theorem measurableSet_intTileUnionIco (A : Finset ℤ) : MeasurableSet (intTileUnionIco A) :=
  intTileUnionIco_def A ▸ Finset.measurableSet_biUnion A fun a _ ↦
    intIntervalIco_eq_vadd a ▸ (measurableSet_unitCubeIco 1).const_vadd _

/-- The closed union `intTileUnion A` is Borel measurable. -/
theorem measurableSet_intTileUnion (A : Finset ℤ) : MeasurableSet (intTileUnion A) :=
  intTileUnion_def A ▸ Finset.measurableSet_biUnion A fun a _ ↦
    intIntervalIcc_eq_vadd a ▸ (measurableSet_unitCube 1).const_vadd _

/-- The half-open and closed integer interval unions coincide Lebesgue almost everywhere. -/
theorem intTileUnionIco_ae_eq_intTileUnion (A : Finset ℤ) :
    intTileUnionIco A =ᵐ[volume] intTileUnion A := by
  rw [intTileUnionIco_def, intTileUnion_def]
  induction A using Finset.induction with
  | empty => simp
  | insert a A _ ih =>
    simp_rw [Finset.mem_insert, Set.iUnion_iUnion_eq_or_left]
    exact (intIntervalIco_eq_vadd a ▸ intIntervalIcc_eq_vadd a ▸
      vadd_ae_eq_vadd_one (unitCubeIco_ae_eq_unitCube 1) _).union ih

/-- Lebesgue measure of `intTileUnionIco A` equals $|A|$. -/
@[simp]
theorem volume_intTileUnionIco (A : Finset ℤ) : volume (intTileUnionIco A) = (A.card : ℝ≥0∞) := by
  rw [intTileUnionIco_def, measure_biUnion_finset (pairwiseDisjoint_intIntervalIco A)
    (fun a _ ↦ intIntervalIco_eq_vadd a ▸ (measurableSet_unitCubeIco 1).const_vadd _)]
  simp_rw [intIntervalIco_eq_vadd, measure_vadd, volume_unitCubeIco]; simp

/-- Lebesgue measure of `intTileUnion A` equals $|A|$. -/
@[simp]
theorem volume_intTileUnion (A : Finset ℤ) : volume (intTileUnion A) = (A.card : ℝ≥0∞) := by
  rw [← measure_congr (intTileUnionIco_ae_eq_intTileUnion A), volume_intTileUnionIco]

/-- If $A \subset \mathbb{Z}$ injects into $\mathbb{Z}/M\mathbb{Z}$ and $(A \bmod M) \oplus B =
\mathbb{Z}/M\mathbb{Z}$, then `intTileUnion A` is a translational tile of $\mathbb{R}$. -/
theorem isTranslationalTile_intTileUnion_of_isTiling {M : ℕ} [NeZero M] {A : Finset ℤ}
    {B : Finset (ZMod M)} (hInj : Set.InjOn (fun a : ℤ ↦ (a : ZMod M)) A)
    (hTil : ZMod.IsTiling (A.image fun a : ℤ ↦ (a : ZMod M)) B) :
    IsTranslationalTile (intTileUnion A) := by
  have hAne : A.Nonempty := Finset.image_nonempty.mp hTil.nonempty_left
  have hcomp : AddSubgroup.IsComplement (A : Set ℤ) (ZMod.periodicComplement M B) := by
    rw [AddSubgroup.isComplement_iff_existsUnique]; intro n
    obtain ⟨⟨aBar, b⟩, ⟨hab, hsum⟩, huniq⟩ := (ZMod.isTiling_iff_existsUnique.mp hTil) (n : ZMod M)
    rcases Finset.mem_product.mp hab with ⟨haBar, hb⟩
    rcases Finset.mem_image.mp haBar with ⟨a, ha, rfl⟩
    have ht : n - a ∈ ZMod.periodicComplement M B := by
      rw [ZMod.mem_periodicComplement_iff, Int.cast_sub, ← show _ = (n : ZMod M) from hsum,
        add_sub_cancel_left]; exact hb
    refine ⟨(⟨a, ha⟩, ⟨n - a, ht⟩), add_sub_cancel a n, fun ⟨⟨a', ha'⟩, ⟨t', ht'⟩⟩ hsum' ↦ ?_⟩
    have heq := huniq ((a' : ZMod M), (t' : ZMod M)) ⟨Finset.mem_product.mpr
      ⟨Finset.mem_image_of_mem _ ha', ZMod.mem_periodicComplement_iff.mp ht'⟩,
      by simpa using congrArg (Int.cast : ℤ → ZMod M) hsum'⟩
    have ha_eq : a' = a := hInj ha' ha (Prod.ext_iff.mp heq).1
    subst ha_eq; exact Prod.ext rfl (Subtype.ext (by linarith [hsum']))
  have htileIco : IsTranslationalTile (intTileUnionIco A) := by
    rw [isTranslationalTile_iff_exists_ae_unique]
    refine ⟨measurableSet_intTileUnionIco A,
      by rw [volume_intTileUnionIco]; exact Nat.cast_pos.mpr hAne.card_pos,
      by rw [volume_intTileUnionIco]; exact ENNReal.natCast_lt_top A.card,
      (fun t : ℤ ↦ EuclideanSpace.single (0 : Fin 1) (t : ℝ)) '' ZMod.periodicComplement M B,
      Filter.Eventually.of_forall fun x ↦ ?_⟩
    obtain ⟨⟨⟨a, ha⟩, ⟨t, ht⟩⟩, hsum, huniq⟩ :=
      (AddSubgroup.isComplement_iff_existsUnique.mp hcomp) ⌊x 0⌋
    have hmem : ∀ s : ℤ, x ∈ EuclideanSpace.single (0 : Fin 1) (s : ℝ) +ᵥ intTileUnionIco A ↔
        ∃ a₀ ∈ A, a₀ + s = ⌊x 0⌋ := fun s ↦ by
      simp only [Set.mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add, mem_intTileUnionIco_iff,
        PiLp.add_apply, PiLp.neg_apply, PiLp.single_eq_same, Set.mem_Ico]
      refine exists_congr fun a₀ ↦ and_congr_right fun _ ↦ ?_
      rw [eq_comm, Int.floor_eq_iff]
      exact ⟨fun ⟨_, _⟩ ↦ ⟨by push_cast; linarith, by push_cast; linarith⟩,
        fun ⟨h1, h2⟩ ↦ ⟨by push_cast at h1; linarith, by push_cast at h2; linarith⟩⟩
    refine ⟨EuclideanSpace.single (0 : Fin 1) (t : ℝ), ⟨⟨t, ht, rfl⟩, (hmem t).mpr ⟨a, ha, hsum⟩⟩,
      fun v ⟨⟨t', ht', hv⟩, hxv⟩ ↦ ?_⟩
    subst hv; rcases (hmem t').mp hxv with ⟨a', ha', hsum'⟩
    have ht_eq : t' = t :=
      congrArg Subtype.val (Prod.ext_iff.mp (huniq (⟨a', ha'⟩, ⟨t', ht'⟩) hsum')).2
    rw [ht_eq]
  exact htileIco.congr_ae (measurableSet_intTileUnion A) (intTileUnionIco_ae_eq_intTileUnion A)

/-- The lifted $1$-dimensional dual spectrum
$\Lambda_L = \{e_0 \cdot (\mathrm{val}(l) / M + k) : l \in L,\; k \in \mathbb{Z}\}$. -/
noncomputable def dualTileSpectrum {M : ℕ} (L : Finset (ZMod M)) :
    Set (EuclideanSpace ℝ (Fin 1)) :=
  {ξ | ∃ l ∈ L, ∃ k : ℤ, ξ = EuclideanSpace.single (0 : Fin 1) ((l.val : ℝ) / (M : ℝ) + (k : ℝ))}

theorem dualTileSpectrum_def {M : ℕ} (L : Finset (ZMod M)) : dualTileSpectrum L =
    {ξ | ∃ l ∈ L, ∃ k : ℤ,
      ξ = EuclideanSpace.single (0 : Fin 1) ((l.val : ℝ) / (M : ℝ) + (k : ℝ))} := by rfl

@[simp, grind =]
theorem mem_dualTileSpectrum_iff {M : ℕ} {L : Finset (ZMod M)} {ξ : EuclideanSpace ℝ (Fin 1)} :
    ξ ∈ dualTileSpectrum L ↔ ∃ l ∈ L, ∃ k : ℤ,
      ξ = EuclideanSpace.single (0 : Fin 1) ((l.val : ℝ) / (M : ℝ) + (k : ℝ)) := Iff.rfl

private lemma fourierMeasure_restrict_intTileUnionIco (A : Finset ℤ)
    (η : EuclideanSpace ℝ (Fin 1)) :
    fourierMeasure (volume.restrict (intTileUnionIco A)) η =
      (∑ a ∈ A, expChar η (EuclideanSpace.single (0 : Fin 1) (a : ℝ))) *
        fourierMeasure (volume.restrict (unitCubeIco 1)) η := by
  rw [fourierMeasure_def, intTileUnionIco_def,
    integral_biUnion_finset A
      (fun a _ ↦ intIntervalIco_eq_vadd a ▸ (measurableSet_unitCubeIco 1).const_vadd _)
      (pairwiseDisjoint_intIntervalIco A) (fun a _ ↦ by
        have : IsFiniteMeasure (volume.restrict
            {x : EuclideanSpace ℝ (Fin 1) | x 0 ∈ Set.Ico (a : ℝ) ((a : ℝ) + 1)}) :=
          ⟨by rw [Measure.restrict_apply_univ, intIntervalIco_eq_vadd, measure_vadd,
            volume_unitCubeIco]; exact ENNReal.one_lt_top⟩
        exact (memLp_expChar (μ := volume.restrict _) 1 η).integrable le_rfl),
    Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  let t := EuclideanSpace.single (0 : Fin 1) (a : ℝ)
  have hrest : (volume.restrict (unitCubeIco 1)).map (· + t) =
      volume.restrict (t +ᵥ unitCubeIco 1) := by
    rw [show t +ᵥ unitCubeIco 1 = (· + t) '' unitCubeIco 1 by
      ext x; simp [Set.mem_vadd_set_iff_neg_vadd_mem, add_comm]]
    exact ((measurePreserving_add_right volume t).restrict_image_emb
      (measurableEmbedding_addRight t) (unitCubeIco 1)).map_eq
  rw [← fourierMeasure_def, intIntervalIco_eq_vadd, ← hrest, fourierMeasure_map_add_const]

private lemma expChar_single_div_mul_int {M : ℕ} [NeZero M] (l : ZMod M) (a : ℤ) :
    expChar (EuclideanSpace.single (0 : Fin 1) ((l.val : ℝ) / (M : ℝ)))
      (EuclideanSpace.single (0 : Fin 1) (a : ℝ)) = star (ZMod.stdAddChar ((a : ZMod M) * l)) := by
  rw [expChar_def, show ⟪EuclideanSpace.single (0 : Fin 1) ((l.val : ℝ) / (M : ℝ)),
      EuclideanSpace.single (0 : Fin 1) (a : ℝ)⟫_ℝ = (l.val : ℝ) / (M : ℝ) * (a : ℝ) by
      rw [EuclideanSpace.inner_single_left]; simp [mul_comm],
    show (a : ZMod M) * l = ((a * (l.val : ℤ) : ℤ) : ZMod M) by simp,
    ZMod.stdAddChar_coe, Complex.star_def, ← Complex.exp_conj]; congr 1
  simp only [map_div₀, map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I,
    Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_natCast, Complex.ofReal_intCast,
    Int.cast_mul, Int.cast_natCast, map_intCast, map_natCast]; ring

private lemma single_div_add_int_inj {M : ℕ} [NeZero M] {l₁ l₂ : ZMod M} {k₁ k₂ : ℤ}
    (heq : EuclideanSpace.single (0 : Fin 1) ((l₁.val : ℝ) / (M : ℝ) + (k₁ : ℝ)) =
      EuclideanSpace.single (0 : Fin 1) ((l₂.val : ℝ) / (M : ℝ) + (k₂ : ℝ))) :
    l₁ = l₂ ∧ k₁ = k₂ := by
  have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) heq
  simp only [PiLp.single_eq_same] at h0
  have hM : (0 : ℝ) < M := Nat.cast_pos.mpr (NeZero.pos M)
  have h1 : (0 : ℝ) ≤ (l₁.val : ℝ) / M ∧ (l₁.val : ℝ) / M < 1 :=
    ⟨div_nonneg (Nat.cast_nonneg _) hM.le, (div_lt_one hM).mpr (Nat.cast_lt.mpr (ZMod.val_lt l₁))⟩
  have h2 : (0 : ℝ) ≤ (l₂.val : ℝ) / M ∧ (l₂.val : ℝ) / M < 1 :=
    ⟨div_nonneg (Nat.cast_nonneg _) hM.le, (div_lt_one hM).mpr (Nat.cast_lt.mpr (ZMod.val_lt l₂))⟩
  have : k₂ - k₁ < 1 := by exact_mod_cast (by push_cast; linarith : ((k₂ - k₁ : ℤ) : ℝ) < 1)
  have : -1 < k₂ - k₁ := by exact_mod_cast (by push_cast; linarith : (-1 : ℝ) < ((k₂ - k₁ : ℤ) : ℝ))
  have hk : k₁ = k₂ := by omega
  subst hk
  exact ⟨ZMod.val_injective M (Nat.cast_injective ((div_left_inj₀ hM.ne').mp (by linarith))), rfl⟩

private lemma sum_norm_sq_discrete_coeff_eq_one {M : ℕ} [NeZero M]
    {A : Finset ℤ} {L : Finset (ZMod M)} (hA : A.Nonempty)
    (hInj : Set.InjOn (fun a : ℤ ↦ (a : ZMod M)) A)
    (hSpec : ZMod.IsSpectralPair (A.image fun a : ℤ ↦ (a : ZMod M)) L)
    (ξ : EuclideanSpace ℝ (Fin 1)) :
    ∑ l ∈ L, ‖(A.card : ℂ)⁻¹ * ∑ a ∈ A,
      expChar ξ (EuclideanSpace.single (0 : Fin 1) (a : ℝ)) *
        star (ZMod.stdAddChar ((a : ZMod M) * l))‖ ^ 2 = 1 := by
  classical
  let e : ℤ → ℂ := fun a ↦ expChar ξ (EuclideanSpace.single (0 : Fin 1) (a : ℝ))
  suffices hcast : ((∑ l ∈ L, ‖(A.card : ℂ)⁻¹ * ∑ a ∈ A,
      e a * star (ZMod.stdAddChar ((a : ZMod M) * l))‖ ^ 2 : ℝ) : ℂ) = 1 from
    Complex.ofReal_injective (by simpa [e] using hcast)
  push_cast
  simp_rw [show ∀ z : ℂ, (‖z‖ : ℂ) ^ 2 = z * star z from fun z ↦ by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]]
  have hcard_img : (A.image fun a : ℤ ↦ (a : ZMod M)).card = A.card :=
    Finset.card_image_of_injOn hInj
  have hexpand : ∀ l : ZMod M,
      ((A.card : ℂ)⁻¹ * ∑ a ∈ A, e a * star (ZMod.stdAddChar ((a : ZMod M) * l))) *
        star ((A.card : ℂ)⁻¹ * ∑ a ∈ A, e a * star (ZMod.stdAddChar ((a : ZMod M) * l))) =
      ((A.card : ℂ) ^ 2)⁻¹ * ∑ a₁ ∈ A, ∑ a₂ ∈ A,
        (e a₁ * star (e a₂)) * ZMod.stdAddChar (((a₂ : ZMod M) - (a₁ : ZMod M)) * l) := fun l ↦ by
    rw [star_mul', star_inv₀, star_natCast, star_sum, mul_mul_mul_comm, ← mul_inv, ← sq,
      Finset.sum_mul_sum]
    refine congrArg _ (Finset.sum_congr rfl fun a₁ _ ↦ Finset.sum_congr rfl fun a₂ _ ↦ ?_)
    rw [star_mul', star_star]
    have hch : star (ZMod.stdAddChar ((a₁ : ZMod M) * l)) * ZMod.stdAddChar ((a₂ : ZMod M) * l) =
        ZMod.stdAddChar (((a₂ : ZMod M) - (a₁ : ZMod M)) * l) := by
      rw [ZMod.star_mul_stdAddChar, sub_mul]
    linear_combination (e a₁ * star (e a₂)) * hch
  simp_rw [hexpand]; rw [← Finset.mul_sum, Finset.sum_comm]
  have hdiag : ∀ a₁ ∈ A, (∑ l ∈ L, ∑ a₂ ∈ A, (e a₁ * star (e a₂)) *
      ZMod.stdAddChar (((a₂ : ZMod M) - (a₁ : ZMod M)) * l)) = (A.card : ℂ) := fun a₁ ha₁ ↦ by
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum]
    rw [Finset.sum_eq_single a₁
      (fun a₂ ha₂ hne ↦ by
        rw [hSpec.sum_stdAddChar_sub_dual_eq_ite (Finset.mem_image_of_mem _ ha₂)
          (Finset.mem_image_of_mem _ ha₁),
          ite_eq_right_iff.mpr fun h ↦ absurd (hInj ha₂ ha₁ h) hne, mul_zero])
      (fun hnot ↦ absurd ha₁ hnot),
      hSpec.sum_stdAddChar_sub_dual_eq_ite (Finset.mem_image_of_mem _ ha₁)
        (Finset.mem_image_of_mem _ ha₁), ite_eq_left_iff.mpr fun h ↦ absurd rfl h, hcard_img,
      show e a₁ * star (e a₁) = 1 by
        rw [mul_comm, star_mul_expChar, sub_self, expChar_zero_left], one_mul]
  rw [Finset.sum_congr rfl hdiag, Finset.sum_const, nsmul_eq_mul]
  field_simp [Nat.cast_ne_zero.mpr hA.card_pos.ne']

private lemma summable_and_tsum_unitCubeIco_one (η : EuclideanSpace ℝ (Fin 1)) :
    let ν := (volume : Measure (EuclideanSpace ℝ (Fin 1))).restrict (unitCubeIco 1)
    Summable (fun k : ℤ ↦ ‖fourierMeasure ν (η + zLatticeVec (fun _ : Fin 1 ↦ k))‖ ^ 2) ∧
      (∑' k : ℤ, ‖fourierMeasure ν (η + zLatticeVec (fun _ : Fin 1 ↦ k))‖ ^ 2) = 1 := by
  intro ν
  have : IsProbabilityMeasure ν := ⟨by rw [Measure.restrict_apply_univ, volume_unitCubeIco]⟩
  have hQ : spectralSum ν (Set.range (zLatticeVec (d := 1))) η = 1 :=
    (isSpectralPair_iff_spectralSum_eq_one ν _).mp (isSpectralPair_restrict_unitCubeIco 1) η
  let f : ℤ → Set.range (zLatticeVec (d := 1)) :=
    fun k ↦ ⟨zLatticeVec (fun _ : Fin 1 ↦ k), ⟨fun _ ↦ k, rfl⟩⟩
  let eZ : ℤ ≃ Set.range (zLatticeVec (d := 1)) := Equiv.ofBijective f
    ⟨fun _ _ h ↦ congrFun (zLatticeVec_injective 1 (congrArg Subtype.val h)) 0,
     fun ⟨_, ⟨v, hv⟩⟩ ↦ ⟨v 0, Subtype.ext (by
       simpa only [f, show (fun _ : Fin 1 ↦ v 0) = v from funext fun i ↦ by fin_cases i; rfl]
         using hv)⟩⟩
  have heZ : ∀ k : ℤ, (eZ k).val = zLatticeVec (fun _ : Fin 1 ↦ k) := fun _ ↦ rfl
  refine ⟨((summable_of_spectralSum_eq_one hQ).comp_injective eZ.injective).congr fun k ↦ ?_, ?_⟩
  · dsimp only [Function.comp_apply]; rw [heZ]
  · rw [← hQ, spectralSum_def, ← eZ.tsum_eq]
    exact tsum_congr fun k ↦ by rw [heZ]

private lemma fourierMeasure_intTileUnionIco_add_dual {M : ℕ} [NeZero M] (A : Finset ℤ)
    (ξ : EuclideanSpace ℝ (Fin 1)) (l : ZMod M) (k : ℤ) :
    fourierMeasure ((volume (intTileUnionIco A))⁻¹ • volume.restrict (intTileUnionIco A))
        (ξ + EuclideanSpace.single (0 : Fin 1) ((l.val : ℝ) / (M : ℝ) + (k : ℝ))) =
      ((A.card : ℂ)⁻¹ * ∑ a ∈ A,
        expChar ξ (EuclideanSpace.single (0 : Fin 1) (a : ℝ)) *
          star (ZMod.stdAddChar ((a : ZMod M) * l))) *
        fourierMeasure (volume.restrict (unitCubeIco 1))
          ((ξ + EuclideanSpace.single (0 : Fin 1) ((l.val : ℝ) / (M : ℝ))) +
            zLatticeVec (fun _ : Fin 1 ↦ k)) := by
  have hsplit : EuclideanSpace.single (0 : Fin 1) ((l.val : ℝ) / (M : ℝ) + (k : ℝ)) =
      EuclideanSpace.single (0 : Fin 1) ((l.val : ℝ) / (M : ℝ)) +
        zLatticeVec (fun _ : Fin 1 ↦ k) := by
    ext i; fin_cases i; simp [zLatticeVec_apply, PiLp.add_apply]
  rw [fourierMeasure_smul, volume_intTileUnionIco, fourierMeasure_restrict_intTileUnionIco,
    ENNReal.toReal_inv, ENNReal.toReal_natCast, Complex.ofReal_inv, Complex.ofReal_natCast,
    ← mul_assoc, hsplit, ← add_assoc]
  refine congrArg (· * _) (congrArg _ (Finset.sum_congr rfl fun a _ ↦ ?_))
  rw [expChar_add_left, show expChar (zLatticeVec (fun _ : Fin 1 ↦ k))
      (EuclideanSpace.single (0 : Fin 1) (a : ℝ)) = 1 by
    rw [expChar_def, show ⟪zLatticeVec (fun _ : Fin 1 ↦ k),
        EuclideanSpace.single (0 : Fin 1) (a : ℝ)⟫_ℝ = ((k * a : ℤ) : ℝ) by
      rw [EuclideanSpace.inner_single_right]; simp [zLatticeVec_apply, mul_comm],
      show -(2 * (Real.pi : ℂ) * Complex.I) * (((k * a : ℤ) : ℝ) : ℂ) =
        ((-(k * a) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) by push_cast; ring]
    exact Complex.exp_int_mul_two_pi_mul_I _,
    mul_one, expChar_add_left, expChar_single_div_mul_int]

private lemma tsum_dualTileSpectrum_eq_sum {M : ℕ} [NeZero M] (L : Finset (ZMod M))
    (F : EuclideanSpace ℝ (Fin 1) → ℝ) (g : ZMod M → ℝ) (h : ZMod M → ℤ → ℝ)
    (hfac : ∀ l ∈ L, ∀ k : ℤ,
      F (EuclideanSpace.single (0 : Fin 1) ((l.val : ℝ) / (M : ℝ) + (k : ℝ))) = g l * h l k)
    (hinner : ∀ l ∈ L, Summable (h l) ∧ (∑' k : ℤ, h l k) = 1) :
    (∑' z : dualTileSpectrum L, F z.val) = ∑ l ∈ L, g l := by
  let fiber : ZMod M → Set (EuclideanSpace ℝ (Fin 1)) := fun l ↦
    Set.range fun k : ℤ ↦ EuclideanSpace.single (0 : Fin 1) ((l.val : ℝ) / (M : ℝ) + (k : ℝ))
  have hspec_eq : dualTileSpectrum L = ⋃ l ∈ L, fiber l := by
    ext η; simp only [mem_dualTileSpectrum_iff, Set.mem_iUnion, Set.mem_range, exists_prop, fiber]
    exact ⟨fun ⟨l, hl, k, hη⟩ ↦ ⟨l, hl, k, hη.symm⟩, fun ⟨l, hl, k, hη⟩ ↦ ⟨l, hl, k, hη.symm⟩⟩
  have hdisj : (L : Set (ZMod M)).Pairwise (Function.onFun Disjoint fiber) := by
    intro l₁ _ l₂ _ hne; rw [Function.onFun, Set.disjoint_left]
    rintro _ ⟨k₁, rfl⟩ ⟨k₂, h2⟩; exact hne (single_div_add_int_inj h2.symm).1
  have hfiber : ∀ l ∈ L, Summable (F ∘ (↑) : fiber l → ℝ) ∧ (∑' z : fiber l, F z.val) = g l := by
    intro l hl
    let el : ℤ ≃ fiber l := Equiv.ofInjective _ fun _ _ hk ↦ (single_div_add_int_inj hk).2
    have hcomp : (F ∘ (↑) : fiber l → ℝ) ∘ el = fun k : ℤ ↦ g l * h l k := funext (hfac l hl)
    refine ⟨el.summable_iff.mp (by rw [hcomp]; exact (hinner l hl).1.mul_left _), ?_⟩
    rw [← el.tsum_eq (fun z : fiber l ↦ F z.val)]
    change (∑' k : ℤ, ((F ∘ (↑) : fiber l → ℝ) ∘ el) k) = g l
    rw [hcomp, tsum_mul_left, (hinner l hl).2, mul_one]
  let eU : dualTileSpectrum L ≃ ↥(⋃ l ∈ L, fiber l) :=
    Equiv.subtypeEquivRight fun _ ↦ by rw [hspec_eq]
  rw [← eU.symm.tsum_eq (fun z : dualTileSpectrum L ↦ F z.val)]
  change (∑' z : ↥(⋃ l ∈ L, fiber l), F z.val) = ∑ l ∈ L, g l
  rw [Summable.tsum_finset_bUnion_disjoint hdisj (fun l hl ↦ (hfiber l hl).1)]
  exact Finset.sum_congr rfl fun l hl ↦ (hfiber l hl).2

/-- Spectral-pair lift for `intTileUnionIco A`. -/
theorem isSpectralPair_intTileUnionIco_of_isSpectralPair {M : ℕ} [NeZero M]
    {A : Finset ℤ} {L : Finset (ZMod M)} (hA : A.Nonempty)
    (hInj : Set.InjOn (fun a : ℤ ↦ (a : ZMod M)) A)
    (hSpec : ZMod.IsSpectralPair (A.image fun a : ℤ ↦ (a : ZMod M)) L) :
    IsSpectralPair ((volume (intTileUnionIco A))⁻¹ • volume.restrict (intTileUnionIco A))
      (dualTileSpectrum L) := by
  have : IsProbabilityMeasure
      ((volume (intTileUnionIco A))⁻¹ • volume.restrict (intTileUnionIco A)) :=
    isProbabilityMeasure_normalized_restrict
      (by rw [volume_intTileUnionIco]; exact Nat.cast_pos.mpr hA.card_pos)
      (by rw [volume_intTileUnionIco]; exact ENNReal.natCast_lt_top A.card)
  rw [isSpectralPair_iff_spectralSum_eq_one]; intro ξ
  rw [spectralSum_def, tsum_dualTileSpectrum_eq_sum L
    (F := fun z ↦ ‖fourierMeasure
      ((volume (intTileUnionIco A))⁻¹ • volume.restrict (intTileUnionIco A)) (ξ + z)‖ ^ 2)
    (g := fun l ↦ ‖(A.card : ℂ)⁻¹ * ∑ a ∈ A,
      expChar ξ (EuclideanSpace.single (0 : Fin 1) (a : ℝ)) *
        star (ZMod.stdAddChar ((a : ZMod M) * l))‖ ^ 2)
    (h := fun l k ↦ ‖fourierMeasure (volume.restrict (unitCubeIco 1))
      ((ξ + EuclideanSpace.single (0 : Fin 1) ((l.val : ℝ) / (M : ℝ))) +
        zLatticeVec (fun _ : Fin 1 ↦ k))‖ ^ 2)
    (fun l _ k ↦ by rw [fourierMeasure_intTileUnionIco_add_dual A ξ l k, norm_mul, mul_pow])
    (fun _ _ ↦ summable_and_tsum_unitCubeIco_one _)]
  exact sum_norm_sq_discrete_coeff_eq_one hA hInj hSpec ξ

/-- Spectral-pair lift for the closed union `intTileUnion A`. -/
theorem isSpectralPair_intTileUnion_of_isSpectralPair {M : ℕ} [NeZero M]
    {A : Finset ℤ} {L : Finset (ZMod M)} (hA : A.Nonempty)
    (hInj : Set.InjOn (fun a : ℤ ↦ (a : ZMod M)) A)
    (hSpec : ZMod.IsSpectralPair (A.image fun a : ℤ ↦ (a : ZMod M)) L) :
    IsSpectralPair ((volume (intTileUnion A))⁻¹ • volume.restrict (intTileUnion A))
      (dualTileSpectrum L) := by
  rw [← measure_congr (intTileUnionIco_ae_eq_intTileUnion A),
    ← Measure.restrict_congr_set (intTileUnionIco_ae_eq_intTileUnion A)]
  exact isSpectralPair_intTileUnionIco_of_isSpectralPair hA hInj hSpec

/-- If $A \subset \mathbb{Z}$ is nonempty and injects into $\mathbb{Z}/M\mathbb{Z}$ as a spectral
subset, then `intTileUnion A` is a spectral set in $\mathbb{R}$. -/
theorem isSpectralSet_intTileUnion_of_isSpectral {M : ℕ} [NeZero M]
    {A : Finset ℤ} (hA : A.Nonempty) (hInj : Set.InjOn (fun a : ℤ ↦ (a : ZMod M)) A)
    (hSpec : ZMod.IsSpectral (A.image fun a : ℤ ↦ (a : ZMod M))) :
    IsSpectralSet (intTileUnion A) := by
  obtain ⟨L, hL⟩ := hSpec
  exact isSpectralSet_iff.mpr ⟨measurableSet_intTileUnion A,
    by rw [volume_intTileUnion]; exact Nat.cast_pos.mpr hA.card_pos,
    by rw [volume_intTileUnion]; exact ENNReal.natCast_lt_top A.card,
    dualTileSpectrum L, isSpectralPair_intTileUnion_of_isSpectralPair hA hInj hL⟩

/-- **Łaba's Theorem in `ℝ`**: if $A \subset \mathbb{Z}$ injects into $\mathbb{Z}/M\mathbb{Z}$ and
$(A \bmod M) \oplus B = \mathbb{Z}/M\mathbb{Z}$ satisfies `(T2)`, then `intTileUnion A` is both a
spectral set and a translational tile of $\mathbb{R}$. -/
theorem isSpectralSet_intTileUnion_of_isTiling_of_satisfiesT2 {M : ℕ} [NeZero M]
    {A : Finset ℤ} {B : Finset (ZMod M)} (hInj : Set.InjOn (fun a : ℤ ↦ (a : ZMod M)) A)
    (hTil : ZMod.IsTiling (A.image fun a : ℤ ↦ (a : ZMod M)) B)
    (hT2 : ZMod.SatisfiesT2 (A.image fun a : ℤ ↦ (a : ZMod M))) :
    IsSpectralSet (intTileUnion A) ∧ IsTranslationalTile (intTileUnion A) :=
  ⟨isSpectralSet_intTileUnion_of_isSpectral (Finset.image_nonempty.mp hTil.nonempty_left) hInj
      (hTil.isSpectral_of_satisfiesT2 hT2),
    isTranslationalTile_intTileUnion_of_isTiling hInj hTil⟩

end IntTileUnion

end MeasureTheory

/-! ### Part C: Concrete Positive and Sharpness Witnesses -/

namespace ZMod

/-- Positive witness on `ZMod 6`: $A = \{0, 3\}$ tiles `ZMod 6` with $B = \{0, 1, 2\}$, satisfies
`(T1)` and `(T2)`, and is spectral in `ZMod 6`. -/
theorem isTiling_and_isSpectral_zmod_six :
    let A : Finset (ZMod 6) := {0, 3}; let B : Finset (ZMod 6) := {0, 1, 2}
    IsTiling A B ∧ SatisfiesT2 A ∧ IsSpectral A := by
  intro A B
  have htil : IsTiling A B := by rw [isTiling_iff_weightConv_setWeight, funext_iff]; decide
  have hT2 : SatisfiesT2 A := htil.satisfiesT2_of_isPrimePow_card
    (by rw [show A.card = 2 by decide]; exact Nat.prime_two.isPrimePow)
  exact ⟨htil, hT2, htil.isSpectral_of_satisfiesT2 hT2⟩

/-- Sharpness witness on `ZMod 4`: $\{0, 1, 2\} \subseteq \mathbb{Z}/4\mathbb{Z}$ is not
spectral. -/
theorem not_isSpectral_zmod_four_triple : ¬ IsSpectral ({0, 1, 2} : Finset (ZMod 4)) := by
  rintro ⟨L, hL⟩
  have hLcard : L.card = 3 := hL.card_eq.symm.trans (by decide)
  obtain ⟨l₁, hl₁, l₂, hl₂, hne⟩ := Finset.one_lt_card.mp (by lia : 1 < L.card)
  have hsum := hL.sum_stdAddChar_sub_eq_zero hl₁ hl₂ hne
  set d : ZMod 4 := l₁ - l₂; set z : ℂ := ZMod.stdAddChar d
  rw [show (∑ a ∈ ({0, 1, 2} : Finset (ZMod 4)), ZMod.stdAddChar (a * d)) = 1 + z + z ^ 2 by
    rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton,
      zero_mul, AddChar.map_zero_eq_one, one_mul, show (2 : ZMod 4) * d = d + d by ring,
      AddChar.map_add_eq_mul, sq, add_assoc]] at hsum
  have hz3 : z ^ 3 = 1 := by linear_combination (z - 1) * hsum
  have hz4 : z ^ 4 = 1 := by
    rw [← AddChar.map_nsmul_eq_pow,
      show (4 : ℕ) • d = 0 by rw [nsmul_eq_mul, show ((4 : ℕ) : ZMod 4) = 0 by decide, zero_mul],
      AddChar.map_zero_eq_one]
  exact sub_ne_zero.mpr hne
    (injective_stdAddChar ((by linear_combination hz4 - z * hz3 : z = 1).trans
      (AddChar.map_zero_eq_one _).symm))

/-- Non-vacuity witness: there exists a finite subset of `ZMod 4` that is not spectral. -/
theorem exists_not_isSpectral_zmod_four : ∃ A : Finset (ZMod 4), ¬ IsSpectral A :=
  ⟨{0, 1, 2}, not_isSpectral_zmod_four_triple⟩

end ZMod

namespace MeasureTheory

/-- Concrete real-line witness: $[0, 1] \cup [3, 4] = \mathrm{intTileUnion}(\{0, 3\})$ is both a
spectral set and a translational tile in $\mathbb{R}$. -/
theorem isSpectralSet_and_isTranslationalTile_intTileUnion_pair_six :
    IsSpectralSet (intTileUnion ({0, 3} : Finset ℤ)) ∧
      IsTranslationalTile (intTileUnion ({0, 3} : Finset ℤ)) := by
  let A : Finset ℤ := {0, 3}
  have hInj : Set.InjOn (fun a : ℤ ↦ (a : ZMod 6)) A := by
    intro a ha b hb hab
    simp only [A, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at ha hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
      first | rfl | exact absurd hab (by decide)
  have himg : (A.image fun a : ℤ ↦ (a : ZMod 6)) = ({0, 3} : Finset (ZMod 6)) := by decide
  obtain ⟨htil, hT2, _⟩ := ZMod.isTiling_and_isSpectral_zmod_six
  exact isSpectralSet_intTileUnion_of_isTiling_of_satisfiesT2 hInj (himg ▸ htil) (himg ▸ hT2)

end MeasureTheory
