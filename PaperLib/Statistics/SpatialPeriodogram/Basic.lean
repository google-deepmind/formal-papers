module

public import PaperLib.Statistics.Nonparametric.MultidimensionalFejerKernel.SpectralEstimation

import TauCeti.Analysis.Fourier.Monomial
import TauCeti.Analysis.Fourier.Torus.FourierCoeff
import TauCeti.Analysis.Fourier.ZMod

/-!
# Tapered Spatial Periodograms, Irregular Lattice Domains, and Fourier Grid Duality

This module develops multiplicatively tapered discrete Fourier transforms, tapered spatial
periodograms, and tapered empirical autocovariances over arbitrary finite subsets
`D : Finset (d → ℤ)` of the `d`-dimensional integer lattice, together with discrete Fourier-grid
orthogonality and Parseval–Plancherel duality:

1. **Spatial lattice domains and taper energy**: rectangular boxes `spatialBox N`, lag difference
   sets `spatialLagSet D`, and `ℓ²` taper energy `taperEnergy D h`.
2. **Tapered DFT, periodogram, and empirical autocovariance**: `spatialTaperedDFT`,
   `spatialTaperedPeriodogram`, `spatialTaperedAutocov`, `taperAutocorr`, and `taperSpectralKernel`,
   with exact rectangular bridges to `mPeriodogram`, `mSampleAutocov`, `mBartlettWeight`, and
   `mFejerKernel`, plus irregular-domain overlap `#(D ∩ (D + k)) / #D`.
3. **Bochner–Parseval theory**: periodogram–correlogram expansion over `spatialLagSet D`, torus
   Fourier coefficients, `TauCeti.IsPositiveDefiniteSub`, `‖taperAutocorr D h k‖ ≤ 1`, and unit
   Haar integral of `taperSpectralKernel`.
4. **Expected tapered periodograms and Fourier grid duality**: second-order expectation and torus
   spectral convolution formulas, character orthogonality over `∀ i, ZMod (N i)`, discrete
   Parseval–Plancherel identities, and mean-centering invariance.

## Main declarations

* `UnitAddTorus.mFourier_neg_apply_neg`, `UnitAddTorus.mFourier_neg_sub`,
  `UnitAddTorus.mFourier_neg_mul_conj_neg`, `UnitAddTorus.sum_spatialBox`: Fourier-monomial
  conjugation/subtraction identities and rectangular lattice box reindexing helpers.
* `UnitAddTorus.spatialBox`, `UnitAddTorus.spatialLagSet`, `UnitAddTorus.taperEnergy`,
  `UnitAddTorus.spatialTaperedDFT`, `UnitAddTorus.spatialTaperedPeriodogram`,
  `UnitAddTorus.spatialTaperedAutocov`, `UnitAddTorus.taperAutocorr`,
  `UnitAddTorus.taperSpectralKernel`: spatial spectral estimators and kernels on `UnitAddTorus d`.
* `UnitAddTorus.ofReal_spatialTaperedPeriodogram_eq_sum`,
  `UnitAddTorus.isPositiveDefiniteSub_spatialTaperedAutocov`,
  `UnitAddTorus.integral_spatialTaperedDFT_mul_conj_self`,
  `UnitAddTorus.integral_ofReal_spatialTaperedPeriodogram_eq_conv`,
  `UnitAddTorus.sum_mFourier_fourierGridFreq_sub`,
  `UnitAddTorus.sum_spatialTaperedPeriodogram_fourierGridFreq`,
  `UnitAddTorus.mPeriodogram_sub_const_fourierGridFreq`, `UnitAddTorus.spatialSampleMean`,
  `UnitAddTorus.lShapeDomain`: Bochner–Parseval, convolution, and Fourier-grid identities.
-/

public section

noncomputable section

open Filter MeasureTheory
open scoped ComplexConjugate ComplexOrder ENNReal Finset Topology

namespace UnitAddTorus

open PaperLib.UnitAddTorus

/-! ### Fourier-monomial and positivity helpers -/

/-- Conjugation of `mFourier (-s)` at negated torus frequencies:
`mFourier (-s) (-y) = conj (mFourier (-s) y)`. -/
theorem mFourier_neg_apply_neg {d : Type*} [Fintype d] (s : d → ℤ)
    (y : UnitAddTorus d) :
    mFourier (-s) (-y) = conj (mFourier (-s) y) := by
  rw [← mFourier_neg, neg_neg]
  simp only [mFourier, ContinuousMap.coe_mk, Pi.neg_apply, AddCircle.fourier_apply, smul_neg,
      neg_smul,
    neg_neg]

/-- Character subtraction factorization `mFourier (-s) (x - y) = mFourier (-s) x *
conj (mFourier (-s) y)` on `UnitAddTorus d`. -/
theorem mFourier_neg_sub {d : Type*} [Fintype d] (s : d → ℤ)
    (x y : UnitAddTorus d) :
    mFourier (-s) (x - y) = mFourier (-s) x * conj (mFourier (-s) y) := by
  rw [sub_eq_add_neg, mFourier_apply_add, mFourier_neg_apply_neg]

/-- Lag-difference factorization `mFourier (-a) x * conj (mFourier (-b) x) = mFourier (-(a - b)) x`
on `UnitAddTorus d`. -/
theorem mFourier_neg_mul_conj_neg {d : Type*} [Fintype d] (a b : d → ℤ)
    (x : UnitAddTorus d) :
    mFourier (-a) x * conj (mFourier (-b) x) = mFourier (-(a - b)) x := by
  rw [mFourier_neg (n := b), Complex.conj_conj, ← mFourier_add, neg_sub, sub_eq_neg_add]

private lemma isPositiveDefiniteSub_of_torus_integral {d : Type*} [Fintype d]
    {g : UnitAddTorus d → ℝ} (hg_cont : Continuous g) (hg_nonneg : ∀ x, 0 ≤ g x)
    {F : (d → ℤ) → ℂ} (hF : ∀ k, F k = ∫ x : UnitAddTorus d, mFourier k x * (g x : ℂ)) :
    TauCeti.IsPositiveDefiniteSub F := by
  rw [TauCeti.isPositiveDefiniteSub_iff_forall_sum_nonneg]
  intro n c v
  have hgi : Integrable (fun x : UnitAddTorus d ↦ (g x : ℂ)) :=
    Complex.ofRealCLM.integrable_comp (hg_cont.integrable_of_hasCompactSupport (.of_compactSpace _))
  have hint_term (r q : Fin n) :
      Integrable (fun x : UnitAddTorus d ↦
        c r * conj (c q) * (mFourier (v r - v q) x * (g x : ℂ))) :=
    (hgi.bdd_mul (mFourier (v r - v q)).continuous.aestronglyMeasurable
      (Eventually.of_forall fun x ↦ (norm_mFourier_apply (v r - v q) x).le)).const_mul _
  have hsum_eq : (∑ r : Fin n, ∑ q : Fin n, c r * conj (c q) * F (v r - v q)) =
      ∫ x : UnitAddTorus d, (∑ r : Fin n, ∑ q : Fin n,
        c r * conj (c q) * (mFourier (v r - v q) x * (g x : ℂ))) := by
    simp_rw [hF, ← integral_const_mul]
    simp_rw [show ∀ r : Fin n,
        (∑ q : Fin n, ∫ x : UnitAddTorus d,
            c r * conj (c q) * (mFourier (v r - v q) x * (g x : ℂ))) =
          ∫ x : UnitAddTorus d, (∑ q : Fin n,
            c r * conj (c q) * (mFourier (v r - v q) x * (g x : ℂ))) from
      fun r ↦ (integral_finsetSum Finset.univ fun q _ ↦ hint_term r q).symm]
    exact (integral_finsetSum Finset.univ fun r _ ↦
      integrable_finsetSum Finset.univ fun q _ ↦ hint_term r q).symm
  have hpt (x : UnitAddTorus d) :
      (∑ r : Fin n, ∑ q : Fin n, c r * conj (c q) * (mFourier (v r - v q) x * (g x : ℂ))) =
        ((g x * ‖∑ r : Fin n, c r * mFourier (v r) x‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.ofReal_mul, Complex.ofReal_pow, ← Complex.mul_conj', map_sum, Finset.sum_mul_sum,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun q _ ↦ by
      rw [map_mul, sub_eq_add_neg, mFourier_add, mFourier_neg]; ring
  rw [hsum_eq]; simp_rw [hpt]
  have hint_real :
      Integrable (fun x : UnitAddTorus d ↦ g x * ‖∑ r : Fin n, c r * mFourier (v r) x‖ ^ 2) :=
    (Complex.reCLM.integrable_comp (integrable_finsetSum Finset.univ fun r _ ↦
      integrable_finsetSum Finset.univ fun q _ ↦ hint_term r q)).congr
        (Eventually.of_forall fun x ↦ by simp only [Complex.reCLM_apply, hpt x, Complex.ofReal_re])
  rw [show (∫ x : UnitAddTorus d, ((g x * ‖∑ r : Fin n, c r * mFourier (v r) x‖ ^ 2 : ℝ) : ℂ)) =
      ((∫ x : UnitAddTorus d, g x * ‖∑ r : Fin n, c r * mFourier (v r) x‖ ^ 2 : ℝ) : ℂ) from
    Complex.ofRealCLM.integral_comp_comm hint_real, Complex.nonneg_iff]
  exact ⟨integral_nonneg fun x ↦ mul_nonneg (hg_nonneg x) (sq_nonneg _), rfl⟩

/-! ### 1. Taper energy and coordinate Fourier grid frequencies -/

section ArbitraryIndex

variable {d : Type*}

/-- **Taper `ℓ²` energy** `H_2(D, h) = ∑ s ∈ D, ‖h s‖ ^ 2` of `h : (d → ℤ) → ℂ` on `D`. -/
def taperEnergy (D : Finset (d → ℤ)) (h : (d → ℤ) → ℂ) : ℝ := ∑ s ∈ D, ‖h s‖ ^ 2

/-- Definitional unfolding of `taperEnergy`. -/
theorem taperEnergy_def (D : Finset (d → ℤ)) (h : (d → ℤ) → ℂ) :
    taperEnergy D h = ∑ s ∈ D, ‖h s‖ ^ 2 := by rfl

/-- `taperEnergy D h` is everywhere nonnegative. -/
theorem taperEnergy_nonneg (D : Finset (d → ℤ)) (h : (d → ℤ) → ℂ) : 0 ≤ taperEnergy D h :=
  Finset.sum_nonneg fun s _ ↦ sq_nonneg ‖h s‖

/-- `taperEnergy D h` vanishes if and only if `h` vanishes on all of `D`. -/
@[simp, grind =]
theorem taperEnergy_eq_zero_iff {D : Finset (d → ℤ)} {h : (d → ℤ) → ℂ} :
    taperEnergy D h = 0 ↔ ∀ s ∈ D, h s = 0 := by
  rw [taperEnergy_def, Finset.sum_eq_zero_iff_of_nonneg (fun s _ ↦ sq_nonneg ‖h s‖)]; simp

/-- `taperEnergy D h` is strictly positive if and only if `h` is nonzero at some site in `D`. -/
theorem taperEnergy_pos_iff {D : Finset (d → ℤ)} {h : (d → ℤ) → ℂ} :
    0 < taperEnergy D h ↔ ∃ s ∈ D, h s ≠ 0 := by
  rw [lt_iff_le_and_ne, and_iff_right (taperEnergy_nonneg D h), ne_comm, Ne,
    taperEnergy_eq_zero_iff]
  push Not; rfl

/-- The zero taper has zero `ℓ²` energy on every domain `D`. -/
@[simp, grind =]
theorem taperEnergy_zero_right (D : Finset (d → ℤ)) : taperEnergy D 0 = 0 := by
  simp [taperEnergy_def]

/-- The unit constant taper has `ℓ²` energy equal to `#D`. -/
@[simp, grind =]
theorem taperEnergy_const_one (D : Finset (d → ℤ)) :
    taperEnergy D (fun _ ↦ 1) = (#D : ℝ) := by simp [taperEnergy_def]

/-- **Spatial Fourier grid frequency** `ω_m ∈ UnitAddTorus d` for `m : ∀ i, ZMod (N i)`. -/
def fourierGridFreq (N : d → ℕ) (m : ∀ i, ZMod (N i)) : UnitAddTorus d :=
  fun i ↦ (((m i).val : ℝ) / (N i : ℝ) : UnitAddCircle)

/-- Definitional unfolding of `fourierGridFreq`. -/
theorem fourierGridFreq_def (N : d → ℕ) (m : ∀ i, ZMod (N i)) :
    fourierGridFreq N m = fun i ↦ (((m i).val : ℝ) / (N i : ℝ) : UnitAddCircle) := by rfl

/-- Coordinatewise evaluation of `fourierGridFreq`. -/
@[simp, grind =]
theorem fourierGridFreq_apply (N : d → ℕ) (m : ∀ i, ZMod (N i)) (i : d) :
    fourierGridFreq N m i = (((m i).val : ℝ) / (N i : ℝ) : UnitAddCircle) := by rfl

/-- The zero residue tuple maps to the zero torus frequency `0`. -/
@[simp, grind =]
theorem fourierGridFreq_zero (N : d → ℕ) : fourierGridFreq N 0 = 0 := by
  ext i; simp [fourierGridFreq_apply]

end ArbitraryIndex

/-! ### 2. Spatial boxes, lag sets, tapered DFT, periodogram, and empirical autocovariance -/

section SpatialDefinitions

variable {d : Type*} [Fintype d]

/-- **Rectangular spatial lattice box** `Λ_N = {s ∈ ℤ^d : ∀ i, 0 ≤ s i < N i}`. -/
def spatialBox (N : d → ℕ) : Finset (d → ℤ) := by
  classical exact Fintype.piFinset fun i ↦ Finset.Ico (0 : ℤ) (N i)

/-- Definitional unfolding of `spatialBox` for any `[DecidableEq d]`. -/
theorem spatialBox_def [DecidableEq d] (N : d → ℕ) :
    spatialBox N = Fintype.piFinset fun i ↦ Finset.Ico (0 : ℤ) (N i) := by
  dsimp only [spatialBox]; ext s; simp

/-- Membership characterization for `spatialBox N`. -/
@[simp, grind =]
theorem mem_spatialBox {N : d → ℕ} {s : d → ℤ} :
    s ∈ spatialBox N ↔ ∀ i, 0 ≤ s i ∧ s i < N i := by
  classical rw [spatialBox_def]; simp

/-- The cardinality of `spatialBox N` equals `∏ i, N i`. -/
@[simp, grind =]
theorem card_spatialBox (N : d → ℕ) : #(spatialBox N) = ∏ i : d, N i := by
  classical rw [spatialBox_def, Fintype.card_piFinset]; simp

/-- `spatialBox N` is nonempty if and only if every coordinate bandwidth `N i` is positive. -/
theorem spatialBox_nonempty_iff {N : d → ℕ} :
    (spatialBox N).Nonempty ↔ ∀ i, 0 < N i := by
  classical rw [spatialBox_def, Fintype.piFinset_nonempty]; exact forall_congr' fun _ ↦ by simp

/-- Reindex a sum over the rectangular lattice box `spatialBox N` to a sum over
`Fintype.piFinset (fun i ↦ Finset.range (N i))`. -/
theorem sum_spatialBox [DecidableEq d] {M : Type*} [AddCommMonoid M] (N : d → ℕ)
    (f : (d → ℤ) → M) :
    ∑ s ∈ spatialBox N, f s =
      ∑ m ∈ Fintype.piFinset (fun i ↦ Finset.range (N i)), f (fun i ↦ (m i : ℤ)) :=
  Finset.sum_nbij' (fun (s : d → ℤ) (i : d) ↦ (s i).toNat)
    (fun (m : d → ℕ) (i : d) ↦ (m i : ℤ))
    (fun s hs ↦ Fintype.mem_piFinset.mpr fun i ↦
      Finset.mem_range.mpr (by have := mem_spatialBox.mp hs i; omega))
    (fun m hm ↦ mem_spatialBox.mpr fun i ↦
      ⟨Nat.cast_nonneg _, Nat.cast_lt.mpr (Finset.mem_range.mp (Fintype.mem_piFinset.mp hm i))⟩)
    (fun s hs ↦ funext fun i ↦ Int.toNat_of_nonneg (mem_spatialBox.mp hs i).1)
    (fun m _ ↦ funext fun i ↦ Int.toNat_natCast (m i))
    fun s hs ↦ congrArg f (funext fun i ↦ (Int.toNat_of_nonneg (mem_spatialBox.mp hs i).1).symm)

/-- For the untapered unit weight `h ≡ 1` on `spatialBox N`, the taper energy equals `∏ i, N i`. -/
theorem taperEnergy_spatialBox_const_one (N : d → ℕ) :
    taperEnergy (spatialBox N) (fun _ ↦ 1) = ∏ i : d, (N i : ℝ) := by
  rw [taperEnergy_const_one, card_spatialBox, Nat.cast_prod]

/-- **Spatial lag difference set** `D - D = {s - t : s ∈ D, t ∈ D}` of `D : Finset (d → ℤ)`. -/
def spatialLagSet (D : Finset (d → ℤ)) : Finset (d → ℤ) := (D ×ˢ D).image fun p ↦ p.1 - p.2

/-- Definitional unfolding of `spatialLagSet`. -/
theorem spatialLagSet_def (D : Finset (d → ℤ)) :
    spatialLagSet D = (D ×ˢ D).image fun p ↦ p.1 - p.2 := by rfl

/-- Membership characterization for `spatialLagSet D`. -/
@[simp, grind =]
theorem mem_spatialLagSet {D : Finset (d → ℤ)} {k : d → ℤ} :
    k ∈ spatialLagSet D ↔ ∃ s ∈ D, ∃ t ∈ D, s - t = k := by
  simp only [spatialLagSet_def, Finset.mem_image, Finset.mem_product, Prod.exists]
  exact ⟨fun ⟨s, t, ⟨hs, ht⟩, hst⟩ ↦ ⟨s, hs, t, ht, hst⟩,
    fun ⟨s, hs, t, ht, hst⟩ ↦ ⟨s, t, ⟨hs, ht⟩, hst⟩⟩

/-- Every difference `s - t` of sites `s, t ∈ D` belongs to `spatialLagSet D`. -/
theorem sub_mem_spatialLagSet {D : Finset (d → ℤ)} {s t : d → ℤ} (hs : s ∈ D) (ht : t ∈ D) :
    s - t ∈ spatialLagSet D := mem_spatialLagSet.mpr ⟨s, hs, t, ht, rfl⟩

/-- The spatial lag difference set `D - D` is symmetric under negation. -/
theorem neg_mem_spatialLagSet_iff {D : Finset (d → ℤ)} {k : d → ℤ} :
    -k ∈ spatialLagSet D ↔ k ∈ spatialLagSet D := by
  simp only [mem_spatialLagSet]
  exact ⟨fun ⟨s, hs, t, ht, hst⟩ ↦ ⟨t, ht, s, hs, by rw [← neg_sub, hst, neg_neg]⟩,
    fun ⟨s, hs, t, ht, hst⟩ ↦ ⟨t, ht, s, hs, by rw [← neg_sub, hst]⟩⟩

/-- **Tapered spatial discrete Fourier transform** `J_{D, h}(X; x)` on `UnitAddTorus d`. -/
def spatialTaperedDFT (D : Finset (d → ℤ)) (h X : (d → ℤ) → ℂ) (x : UnitAddTorus d) : ℂ :=
  ((Real.sqrt (taperEnergy D h))⁻¹ : ℂ) * ∑ s ∈ D, h s * X s * mFourier (-s) x

/-- Definitional unfolding of `spatialTaperedDFT`. -/
theorem spatialTaperedDFT_def (D : Finset (d → ℤ)) (h X : (d → ℤ) → ℂ) (x : UnitAddTorus d) :
    spatialTaperedDFT D h X x =
      ((Real.sqrt (taperEnergy D h))⁻¹ : ℂ) * ∑ s ∈ D, h s * X s * mFourier (-s) x := by rfl

/-- `spatialTaperedDFT D h X x` vanishes whenever `taperEnergy D h = 0`. -/
theorem spatialTaperedDFT_of_taperEnergy_eq_zero {D : Finset (d → ℤ)} {h : (d → ℤ) → ℂ}
    (hh : taperEnergy D h = 0) (X : (d → ℤ) → ℂ) (x : UnitAddTorus d) :
    spatialTaperedDFT D h X x = 0 := by
  rw [spatialTaperedDFT_def, hh, Real.sqrt_zero, Complex.ofReal_zero, inv_zero, zero_mul]

/-- `spatialTaperedDFT` vanishes identically for the zero field `X = 0`. -/
@[simp, grind =]
theorem spatialTaperedDFT_zero_right (D : Finset (d → ℤ)) (h : (d → ℤ) → ℂ)
    (x : UnitAddTorus d) : spatialTaperedDFT D h 0 x = 0 := by simp [spatialTaperedDFT_def]

/-- `spatialTaperedDFT D h X` is continuous on `UnitAddTorus d`. -/
@[fun_prop]
theorem continuous_spatialTaperedDFT (D : Finset (d → ℤ)) (h X : (d → ℤ) → ℂ) :
    Continuous (spatialTaperedDFT D h X) := by
  rw [show spatialTaperedDFT D h X = _ from funext (spatialTaperedDFT_def D h X)]; fun_prop

/-- For real-valued `h` and `X`, `spatialTaperedDFT` at `-x` conjugates its value at `x`. -/
theorem spatialTaperedDFT_neg_of_real (D : Finset (d → ℤ)) (h X : (d → ℤ) → ℝ)
    (x : UnitAddTorus d) :
    spatialTaperedDFT D (fun s ↦ (h s : ℂ)) (fun s ↦ (X s : ℂ)) (-x) =
      conj (spatialTaperedDFT D (fun s ↦ (h s : ℂ)) (fun s ↦ (X s : ℂ)) x) := by
  rw [spatialTaperedDFT_def, spatialTaperedDFT_def, map_mul, map_inv₀, Complex.conj_ofReal,
    map_sum]
  congr 1
  exact Finset.sum_congr rfl fun s _ ↦ by simp [mFourier_neg_apply_neg]

/-- **Tapered spatial periodogram** `I_{D, h}(X; x)` on `UnitAddTorus d`. -/
def spatialTaperedPeriodogram (D : Finset (d → ℤ)) (h X : (d → ℤ) → ℂ) (x : UnitAddTorus d) : ℝ :=
  (taperEnergy D h)⁻¹ * ‖∑ s ∈ D, h s * X s * mFourier (-s) x‖ ^ 2

/-- Definitional unfolding of `spatialTaperedPeriodogram`. -/
theorem spatialTaperedPeriodogram_def (D : Finset (d → ℤ)) (h X : (d → ℤ) → ℂ)
    (x : UnitAddTorus d) :
    spatialTaperedPeriodogram D h X x =
      (taperEnergy D h)⁻¹ * ‖∑ s ∈ D, h s * X s * mFourier (-s) x‖ ^ 2 := by rfl

/-- `spatialTaperedPeriodogram D h X x = ‖spatialTaperedDFT D h X x‖ ^ 2` unconditionally. -/
theorem spatialTaperedPeriodogram_eq_norm_spatialTaperedDFT_sq (D : Finset (d → ℤ))
    (h X : (d → ℤ) → ℂ) (x : UnitAddTorus d) :
    spatialTaperedPeriodogram D h X x = ‖spatialTaperedDFT D h X x‖ ^ 2 := by
  rw [spatialTaperedPeriodogram_def, spatialTaperedDFT_def, norm_mul, mul_pow, norm_inv,
    Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), inv_pow,
    Real.sq_sqrt (taperEnergy_nonneg D h)]

/-- The tapered spatial periodogram is everywhere nonnegative. -/
theorem spatialTaperedPeriodogram_nonneg (D : Finset (d → ℤ)) (h X : (d → ℤ) → ℂ)
    (x : UnitAddTorus d) : 0 ≤ spatialTaperedPeriodogram D h X x := by
  rw [spatialTaperedPeriodogram_eq_norm_spatialTaperedDFT_sq]; exact sq_nonneg _

/-- `spatialTaperedPeriodogram` vanishes identically for the zero field `X = 0`. -/
@[simp, grind =]
theorem spatialTaperedPeriodogram_zero_right (D : Finset (d → ℤ)) (h : (d → ℤ) → ℂ)
    (x : UnitAddTorus d) : spatialTaperedPeriodogram D h 0 x = 0 := by
  simp [spatialTaperedPeriodogram_def]

/-- `spatialTaperedPeriodogram D h X x` vanishes whenever `taperEnergy D h = 0`. -/
theorem spatialTaperedPeriodogram_of_taperEnergy_eq_zero {D : Finset (d → ℤ)} {h : (d → ℤ) → ℂ}
    (hh : taperEnergy D h = 0) (X : (d → ℤ) → ℂ) (x : UnitAddTorus d) :
    spatialTaperedPeriodogram D h X x = 0 := by
  rw [spatialTaperedPeriodogram_def, hh, inv_zero, zero_mul]

/-- `spatialTaperedPeriodogram D h X` is continuous on `UnitAddTorus d`. -/
@[fun_prop]
theorem continuous_spatialTaperedPeriodogram (D : Finset (d → ℤ)) (h X : (d → ℤ) → ℂ) :
    Continuous (spatialTaperedPeriodogram D h X) := by
  rw [show spatialTaperedPeriodogram D h X = _ from
    funext (spatialTaperedPeriodogram_def D h X)]
  fun_prop

/-- On `spatialBox N` with `h ≡ 1`, `spatialTaperedPeriodogram` equals `mPeriodogram N`. -/
@[simp, grind =]
theorem spatialTaperedPeriodogram_spatialBox_const_one (N : d → ℕ) (X : (d → ℤ) → ℂ)
    (x : UnitAddTorus d) :
    spatialTaperedPeriodogram (spatialBox N) (fun _ ↦ 1) X x = mPeriodogram N X x := by
  classical
  rw [spatialTaperedPeriodogram_def, taperEnergy_spatialBox_const_one, mPeriodogram_def]
  simp_rw [one_mul]
  rw [sum_spatialBox N (fun s ↦ X s * mFourier (-s) x)]

/-- **Tapered empirical autocovariance** `γ̂_{D, h}(X; k)` at spatial lag `k : d → ℤ`. -/
def spatialTaperedAutocov (D : Finset (d → ℤ)) (h X : (d → ℤ) → ℂ) (k : d → ℤ) : ℂ :=
  ((taperEnergy D h)⁻¹ : ℂ) *
    ∑ p ∈ D ×ˢ D with p.1 - p.2 = k, h p.1 * conj (h p.2) * (X p.1 * conj (X p.2))

/-- Definitional unfolding of `spatialTaperedAutocov`. -/
theorem spatialTaperedAutocov_def (D : Finset (d → ℤ)) (h X : (d → ℤ) → ℂ) (k : d → ℤ) :
    spatialTaperedAutocov D h X k =
      ((taperEnergy D h)⁻¹ : ℂ) *
        ∑ p ∈ D ×ˢ D with p.1 - p.2 = k, h p.1 * conj (h p.2) * (X p.1 * conj (X p.2)) := by
  rfl

/-- Hermitian symmetry `spatialTaperedAutocov D h X (-k) = conj (spatialTaperedAutocov D h X k)`. -/
@[simp, grind =]
theorem spatialTaperedAutocov_neg (D : Finset (d → ℤ)) (h X : (d → ℤ) → ℂ) (k : d → ℤ) :
    spatialTaperedAutocov D h X (-k) = conj (spatialTaperedAutocov D h X k) := by
  rw [spatialTaperedAutocov_def, spatialTaperedAutocov_def, map_mul, map_inv₀,
    Complex.conj_ofReal, map_sum]
  congr 1
  refine Finset.sum_nbij Prod.swap ?_ (fun _ _ _ _ hswap ↦ Prod.swap_injective hswap) ?_
    fun p _ ↦ ?_
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_product, Prod.fst_swap, Prod.snd_swap] at hp ⊢
    exact ⟨⟨hp.1.2, hp.1.1⟩, by rw [← neg_sub, hp.2, neg_neg]⟩
  · intro p hp
    refine ⟨p.swap, ?_, Prod.swap_swap p⟩
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product, Prod.fst_swap,
      Prod.snd_swap] at hp ⊢
    exact ⟨⟨hp.1.2, hp.1.1⟩, by rw [← neg_sub, hp.2]⟩
  · simp only [Prod.fst_swap, Prod.snd_swap, map_mul, Complex.conj_conj]; ring

/-- `spatialTaperedAutocov D h X k` vanishes outside `spatialLagSet D`. -/
theorem spatialTaperedAutocov_eq_zero_of_notMem_spatialLagSet {D : Finset (d → ℤ)} {k : d → ℤ}
    (hk : k ∉ spatialLagSet D) (h X : (d → ℤ) → ℂ) :
    spatialTaperedAutocov D h X k = 0 := by
  rw [spatialTaperedAutocov_def]
  have hemp : {p ∈ D ×ˢ D | p.1 - p.2 = k} = ∅ := by
    rw [Finset.filter_eq_empty_iff]; intro p hp heq; rw [Finset.mem_product] at hp
    exact hk (heq ▸ sub_mem_spatialLagSet hp.1 hp.2)
  rw [hemp, Finset.sum_empty, mul_zero]

/-- At lag `0`, `spatialTaperedAutocov D h X 0 = (taperEnergy D h)⁻¹ * ∑ s ∈ D, ‖h s * X s‖ ^ 2`. -/
theorem spatialTaperedAutocov_zero_lag (D : Finset (d → ℤ)) (h X : (d → ℤ) → ℂ) :
    spatialTaperedAutocov D h X 0 =
      (((taperEnergy D h)⁻¹ * ∑ s ∈ D, ‖h s * X s‖ ^ 2 : ℝ) : ℂ) := by
  rw [spatialTaperedAutocov_def, Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_sum]
  congr 1
  refine Finset.sum_nbij' Prod.fst (fun s ↦ (s, s))
    (fun p hp ↦ (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1)
    (fun s hs ↦ Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hs, hs⟩, sub_self s⟩)
    (fun p hp ↦ Prod.ext rfl (sub_eq_zero.mp (Finset.mem_filter.mp hp).2))
    (fun _ _ ↦ rfl) fun p hp ↦ ?_
  rw [(sub_eq_zero.mp (Finset.mem_filter.mp hp).2).symm, Complex.ofReal_pow,
    ← Complex.mul_conj', map_mul]
  ring

/-- `spatialTaperedAutocov` vanishes identically for the zero field `X = 0`. -/
@[simp, grind =]
theorem spatialTaperedAutocov_zero_right (D : Finset (d → ℤ)) (h : (d → ℤ) → ℂ) (k : d → ℤ) :
    spatialTaperedAutocov D h 0 k = 0 := by simp [spatialTaperedAutocov_def]

/-- On `spatialBox N` with `h ≡ 1`, `spatialTaperedAutocov` equals `mSampleAutocov N`. -/
@[simp, grind =]
theorem spatialTaperedAutocov_spatialBox_const_one (N : d → ℕ) (X : (d → ℤ) → ℂ) (k : d → ℤ) :
    spatialTaperedAutocov (spatialBox N) (fun _ ↦ 1) X k = mSampleAutocov N X k := by
  classical
  rw [spatialTaperedAutocov_def, taperEnergy_spatialBox_const_one, mSampleAutocov_def]
  congr 1
  · push_cast; rfl
  · refine Finset.sum_nbij'
      (fun (p : (d → ℤ) × (d → ℤ)) ↦ (fun i ↦ (p.1 i).toNat, fun i ↦ (p.2 i).toNat))
      (fun (q : (d → ℕ) × (d → ℕ)) ↦ (fun i ↦ (q.1 i : ℤ), fun i ↦ (q.2 i : ℤ))) ?_ ?_ ?_
      (fun _ _ ↦ Prod.ext (funext fun _ ↦ Int.toNat_natCast _)
        (funext fun _ ↦ Int.toNat_natCast _)) ?_
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_product, mem_spatialBox] at hp
      simp only [Finset.mem_filter, Finset.mem_product, Fintype.mem_piFinset, Finset.mem_range]
      refine ⟨⟨fun i ↦ by have := hp.1.1 i; omega, fun i ↦ by have := hp.1.2 i; omega⟩,
        funext fun i ↦ ?_⟩
      have h₁ := (hp.1.1 i).1; have h₂ := (hp.1.2 i).1; have hk := congr_fun hp.2 i
      simp only [Pi.sub_apply] at hk; omega
    · intro q hq
      simp only [Finset.mem_filter, Finset.mem_product, Fintype.mem_piFinset,
        Finset.mem_range] at hq
      simp only [Finset.mem_filter, Finset.mem_product, mem_spatialBox]
      exact ⟨⟨fun i ↦ ⟨Nat.cast_nonneg _, Nat.cast_lt.mpr (hq.1.1 i)⟩,
        fun i ↦ ⟨Nat.cast_nonneg _, Nat.cast_lt.mpr (hq.1.2 i)⟩⟩, hq.2⟩
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_product, mem_spatialBox] at hp
      exact Prod.ext (funext fun i ↦ Int.toNat_of_nonneg (hp.1.1 i).1)
        (funext fun i ↦ Int.toNat_of_nonneg (hp.1.2 i).1)
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_product, mem_spatialBox] at hp
      rw [show (fun i ↦ (((p.1 i).toNat : ℕ) : ℤ)) = p.1 from
          funext fun i ↦ Int.toNat_of_nonneg (hp.1.1 i).1,
        show (fun i ↦ (((p.2 i).toNat : ℕ) : ℤ)) = p.2 from
          funext fun i ↦ Int.toNat_of_nonneg (hp.1.2 i).1]
      simp

/-- **Normalized taper autocorrelation** `c_{D, h}(k) = γ̂_{D, h}(1; k)` at spatial lag `k`. -/
def taperAutocorr (D : Finset (d → ℤ)) (h : (d → ℤ) → ℂ) (k : d → ℤ) : ℂ :=
  spatialTaperedAutocov D h (fun _ ↦ 1) k

/-- Definitional unfolding of `taperAutocorr`. -/
theorem taperAutocorr_def (D : Finset (d → ℤ)) (h : (d → ℤ) → ℂ) (k : d → ℤ) :
    taperAutocorr D h k = spatialTaperedAutocov D h (fun _ ↦ 1) k := by rfl

/-- **Taper spectral kernel** `K_{D, h}(x) = I_{D, h}(1; x)` on `UnitAddTorus d`. -/
def taperSpectralKernel (D : Finset (d → ℤ)) (h : (d → ℤ) → ℂ) (x : UnitAddTorus d) : ℝ :=
  spatialTaperedPeriodogram D h (fun _ ↦ 1) x

/-- Definitional unfolding of `taperSpectralKernel`. -/
theorem taperSpectralKernel_def (D : Finset (d → ℤ)) (h : (d → ℤ) → ℂ) (x : UnitAddTorus d) :
    taperSpectralKernel D h x = spatialTaperedPeriodogram D h (fun _ ↦ 1) x := by rfl

/-- On `spatialBox N` with `h ≡ 1`, `taperAutocorr` equals `mBartlettWeight N`. -/
@[simp, grind =]
theorem taperAutocorr_spatialBox_const_one (N : d → ℕ) (k : d → ℤ) :
    taperAutocorr (spatialBox N) (fun _ ↦ 1) k = (mBartlettWeight N k : ℂ) := by
  rw [taperAutocorr_def, spatialTaperedAutocov_spatialBox_const_one, mSampleAutocov_const_one]

/-- On `spatialBox N` with `h ≡ 1`, `taperSpectralKernel` equals `mFejerKernel N`. -/
@[simp, grind =]
theorem taperSpectralKernel_spatialBox_const_one (N : d → ℕ) (x : UnitAddTorus d) :
    taperSpectralKernel (spatialBox N) (fun _ ↦ 1) x = mFejerKernel N x := by
  rw [taperSpectralKernel_def, spatialTaperedPeriodogram_spatialBox_const_one,
    mPeriodogram_const_one]

/-- Whenever `0 < taperEnergy D h`, the normalized taper autocorrelation equals `1` at lag `0`. -/
theorem taperAutocorr_zero_of_pos {D : Finset (d → ℤ)} {h : (d → ℤ) → ℂ}
    (hpos : 0 < taperEnergy D h) : taperAutocorr D h 0 = 1 := by
  rw [taperAutocorr_def, spatialTaperedAutocov_zero_lag]
  simp only [mul_one, ← taperEnergy_def]; rw [inv_mul_cancel₀ hpos.ne', Complex.ofReal_one]

/-- **Cauchy–Schwarz bound**: `‖taperAutocorr D h k‖ ≤ 1` for all `D`, `h`, and `k`. -/
theorem norm_taperAutocorr_le_one (D : Finset (d → ℤ)) (h : (d → ℤ) → ℂ) (k : d → ℤ) :
    ‖taperAutocorr D h k‖ ≤ 1 := by
  rw [taperAutocorr_def, spatialTaperedAutocov_def]
  rcases eq_or_lt_of_le (taperEnergy_nonneg D h) with hzero | hpos
  · rw [← hzero]; simp
  · set S := {p ∈ D ×ˢ D | p.1 - p.2 = k}
    rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hpos.le,
      inv_mul_le_iff₀ hpos, mul_one]
    have hproj₁ : ∑ p ∈ S, ‖h p.1‖ ^ 2 ≤ taperEnergy D h := by
      rw [taperEnergy_def, ← Finset.sum_image (f := fun s ↦ ‖h s‖ ^ 2) (g := Prod.fst) ?_]
      · refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ ↦ sq_nonneg _)
        intro s hs; rcases Finset.mem_image.mp hs with ⟨p, hp, rfl⟩
        exact (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1
      · intro p₁ hp₁ p₂ hp₂ hf; refine Prod.ext hf ?_
        calc p₁.2 = p₁.1 - k := by rw [← (Finset.mem_filter.mp hp₁).2, sub_sub_cancel]
          _ = p₂.1 - k := by rw [hf]
          _ = p₂.2 := by rw [← (Finset.mem_filter.mp hp₂).2, sub_sub_cancel]
    have hproj₂ : ∑ p ∈ S, ‖h p.2‖ ^ 2 ≤ taperEnergy D h := by
      rw [taperEnergy_def, ← Finset.sum_image (f := fun s ↦ ‖h s‖ ^ 2) (g := Prod.snd) ?_]
      · refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ ↦ sq_nonneg _)
        intro s hs; rcases Finset.mem_image.mp hs with ⟨p, hp, rfl⟩
        exact (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).2
      · intro p₁ hp₁ p₂ hp₂ hf; refine Prod.ext ?_ hf
        calc p₁.1 = p₁.2 + k := by rw [← (Finset.mem_filter.mp hp₁).2, add_sub_cancel]
          _ = p₂.2 + k := by rw [hf]
          _ = p₂.1 := by rw [← (Finset.mem_filter.mp hp₂).2, add_sub_cancel]
    have hsq : (∑ p ∈ S, ‖h p.1‖ * ‖h p.2‖) ^ 2 ≤ (taperEnergy D h) ^ 2 := by
      rw [sq (taperEnergy D h)]
      exact (Finset.sum_mul_sq_le_sq_mul_sq S (fun p ↦ ‖h p.1‖) (fun p ↦ ‖h p.2‖)).trans
        (mul_le_mul hproj₁ hproj₂ (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) hpos.le)
    exact ((norm_sum_le S _).trans (Finset.sum_le_sum fun p _ ↦ by simp)).trans
      (le_of_pow_le_pow_left₀ (by decide) hpos.le hsq)

/-- **Irregular domain overlap**: `taperAutocorr D 1 k = #(D ∩ (D + k)) / #D`. -/
theorem taperAutocorr_const_one_eq_card_inter (D : Finset (d → ℤ)) (k : d → ℤ) :
    taperAutocorr D (fun _ ↦ 1) k =
      ((#(D ∩ D.image (fun t ↦ t + k)) : ℝ) / (#D : ℝ) : ℂ) := by
  rw [taperAutocorr_def, spatialTaperedAutocov_def, taperEnergy_const_one]
  have hcard : #(D ∩ D.image (fun t ↦ t + k)) = #{p ∈ D ×ˢ D | p.1 - p.2 = k} := by
    refine Finset.card_bij (fun s _ ↦ (s, s - k)) ?_ (fun _ _ _ _ h ↦ (Prod.mk.inj h).1) ?_
    · intro s hs; simp only [Finset.mem_inter, Finset.mem_image] at hs
      obtain ⟨hsD, t, htD, rfl⟩ := hs; simp [hsD, htD]
    · intro p hp; simp only [Finset.mem_filter, Finset.mem_product] at hp
      exact ⟨p.1, Finset.mem_inter.mpr ⟨hp.1.1, Finset.mem_image.mpr
        ⟨p.2, hp.1.2, by rw [← hp.2, add_sub_cancel]⟩⟩, Prod.ext rfl (by simp [← hp.2])⟩
  rw [hcard]; push_cast; rw [div_eq_inv_mul]; simp

/-! ### 3. Periodogram–correlogram expansion, Bochner positivity, and torus Parseval identity -/

/-- **Periodogram–correlogram expansion** of `spatialTaperedPeriodogram` over `spatialLagSet D`. -/
theorem ofReal_spatialTaperedPeriodogram_eq_sum (D : Finset (d → ℤ)) (h X : (d → ℤ) → ℂ)
    (x : UnitAddTorus d) :
    (spatialTaperedPeriodogram D h X x : ℂ) =
      ∑ l ∈ spatialLagSet D, spatialTaperedAutocov D h X l * mFourier (-l) x := by
  have hmaps : ∀ p ∈ D ×ˢ D, p.1 - p.2 ∈ spatialLagSet D :=
    fun p hp ↦ sub_mem_spatialLagSet (Finset.mem_product.mp hp).1 (Finset.mem_product.mp hp).2
  have hnorm : ((‖∑ s ∈ D, h s * X s * mFourier (-s) x‖ ^ 2 : ℝ) : ℂ) =
      ∑ p ∈ D ×ˢ D,
        h p.1 * conj (h p.2) * (X p.1 * conj (X p.2)) * mFourier (-(p.1 - p.2)) x := by
    rw [Complex.ofReal_pow, ← Complex.mul_conj']
    simp only [map_sum, map_mul, Finset.sum_mul_sum, ← Finset.sum_product']
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    calc
      h p.1 * X p.1 * mFourier (-p.1) x * (conj (h p.2) * conj (X p.2) * conj (mFourier (-p.2) x))
          = h p.1 * conj (h p.2) * (X p.1 * conj (X p.2)) *
              (mFourier (-p.1) x * conj (mFourier (-p.2) x)) := by ring
      _ = h p.1 * conj (h p.2) * (X p.1 * conj (X p.2)) * mFourier (-(p.1 - p.2)) x := by
            rw [mFourier_neg_mul_conj_neg]
  rw [spatialTaperedPeriodogram_def, Complex.ofReal_mul, Complex.ofReal_inv, hnorm,
    ← Finset.sum_fiberwise_of_maps_to hmaps, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [spatialTaperedAutocov_def, mul_assoc, Finset.sum_mul]
  congr 1; exact Finset.sum_congr rfl fun p hp ↦ by rw [(Finset.mem_filter.mp hp).2]

/-- **Fourier polynomial expansion of the taper spectral kernel** over `spatialLagSet D`. -/
theorem ofReal_taperSpectralKernel_eq_sum (D : Finset (d → ℤ)) (h : (d → ℤ) → ℂ)
    (x : UnitAddTorus d) :
    (taperSpectralKernel D h x : ℂ) =
      ∑ l ∈ spatialLagSet D, taperAutocorr D h l * mFourier (-l) x :=
  ofReal_spatialTaperedPeriodogram_eq_sum D h (fun _ ↦ 1) x

/-- Fourier coefficient of `spatialTaperedPeriodogram` equals `spatialTaperedAutocov` at `-k`. -/
theorem mFourierCoeff_ofReal_spatialTaperedPeriodogram (D : Finset (d → ℤ)) (h X : (d → ℤ) → ℂ)
    (k : d → ℤ) :
    mFourierCoeff (fun x : UnitAddTorus d ↦ (spatialTaperedPeriodogram D h X x : ℂ)) k =
      spatialTaperedAutocov D h X (-k) := by
  rw [TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume]
  simp_rw [ofReal_spatialTaperedPeriodogram_eq_sum D h X, smul_eq_mul, Finset.mul_sum]
  rw [integral_finsetSum (spatialLagSet D)
    (f := fun l z ↦ mFourier (-k) z * (spatialTaperedAutocov D h X l * mFourier (-l) z))
    fun l _ ↦ (Continuous.integrable_of_hasCompactSupport (by fun_prop) (.of_compactSpace _))]
  have hterm (l : d → ℤ) :
      ∫ x : UnitAddTorus d,
          mFourier (-k) x * (spatialTaperedAutocov D h X l * mFourier (-l) x) =
        spatialTaperedAutocov D h X l * if k = -l then 1 else 0 := by
    rw [show (fun x : UnitAddTorus d ↦
          mFourier (-k) x * (spatialTaperedAutocov D h X l * mFourier (-l) x)) =
        fun x ↦ spatialTaperedAutocov D h X l * (mFourier (-k) x • mFourier (-l) x) from
      funext fun x ↦ by rw [smul_eq_mul]; ring,
      integral_const_mul, ← TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume,
      TauCeti.UnitAddTorus.mFourierCoeff_mFourier, Pi.single_apply]
  simp_rw [hterm]
  by_cases hk : -k ∈ spatialLagSet D
  · rw [Finset.sum_eq_single (-k)]
    · simp
    · intro l _ hlk; simp [show k ≠ -l from fun hkl ↦ hlk (by rw [hkl, neg_neg])]
    · exact fun hk' ↦ absurd hk hk'
  · rw [Finset.sum_eq_zero]
    · exact (spatialTaperedAutocov_eq_zero_of_notMem_spatialLagSet hk h X).symm
    · intro l hl; simp [show k ≠ -l from fun hkl ↦ hk (by simpa [hkl] using hl)]

/-- `spatialTaperedAutocov D h X` is subtraction-positive-definite on `d → ℤ`. -/
theorem isPositiveDefiniteSub_spatialTaperedAutocov (D : Finset (d → ℤ)) (h X : (d → ℤ) → ℂ) :
    TauCeti.IsPositiveDefiniteSub (spatialTaperedAutocov D h X) := by
  refine isPositiveDefiniteSub_of_torus_integral (continuous_spatialTaperedPeriodogram D h X)
    (spatialTaperedPeriodogram_nonneg D h X) fun k ↦ ?_
  have hc := (mFourierCoeff_ofReal_spatialTaperedPeriodogram D h X (-k)).symm
  rw [neg_neg, TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume, neg_neg] at hc
  simpa only [smul_eq_mul] using hc

/-- `taperAutocorr D h` is subtraction-positive-definite on `d → ℤ`. -/
theorem isPositiveDefiniteSub_taperAutocorr (D : Finset (d → ℤ)) (h : (d → ℤ) → ℂ) :
    TauCeti.IsPositiveDefiniteSub (taperAutocorr D h) :=
  isPositiveDefiniteSub_spatialTaperedAutocov D h (fun _ ↦ 1)

/-- **Torus Parseval identity** for `spatialTaperedPeriodogram`. -/
theorem integral_spatialTaperedPeriodogram (D : Finset (d → ℤ)) (h X : (d → ℤ) → ℂ) :
    ∫ x : UnitAddTorus d, spatialTaperedPeriodogram D h X x =
      (taperEnergy D h)⁻¹ * ∑ s ∈ D, ‖h s * X s‖ ^ 2 := by
  have hint : Integrable (spatialTaperedPeriodogram D h X) :=
    (continuous_spatialTaperedPeriodogram D h X).integrable_of_hasCompactSupport
      (.of_compactSpace _)
  have hc := mFourierCoeff_ofReal_spatialTaperedPeriodogram D h X 0
  rw [TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume, neg_zero, mFourier_zero,
    spatialTaperedAutocov_zero_lag] at hc
  simp only [one_apply, one_smul] at hc
  exact Complex.ofReal_injective ((Complex.ofRealCLM.integral_comp_comm hint).symm.trans hc)

/-- When `0 < taperEnergy D h`, `taperSpectralKernel D h` integrates to `1` on `UnitAddTorus d`. -/
theorem integral_taperSpectralKernel {D : Finset (d → ℤ)} {h : (d → ℤ) → ℂ}
    (hpos : 0 < taperEnergy D h) : ∫ x : UnitAddTorus d, taperSpectralKernel D h x = 1 := by
  simp_rw [taperSpectralKernel_def]; rw [integral_spatialTaperedPeriodogram]
  simp only [mul_one, ← taperEnergy_def]; exact inv_mul_cancel₀ hpos.ne'

/-- When `taperEnergy D h = 0`, `taperSpectralKernel D h` integrates to `0` on `UnitAddTorus d`. -/
theorem integral_taperSpectralKernel_of_eq_zero {D : Finset (d → ℤ)} {h : (d → ℤ) → ℂ}
    (hzero : taperEnergy D h = 0) : ∫ x : UnitAddTorus d, taperSpectralKernel D h x = 0 := by
  simp_rw [taperSpectralKernel_def]
  rw [integral_spatialTaperedPeriodogram, hzero, inv_zero, zero_mul]

end SpatialDefinitions

/-! ### 4. Expected tapered spatial periodogram and spectral kernel convolution -/

section ExpectedTaperedPeriodogram

variable {d : Type*} [Fintype d]

/-- Pairwise second-order integrability on `D` implies integrability of `spatialTaperedAutocov`. -/
theorem integrable_spatialTaperedAutocov {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (D : Finset (d → ℤ)) (h : (d → ℤ) → ℂ) {X : (d → ℤ) → Ω → ℂ}
    (hint : ∀ s ∈ D, ∀ t ∈ D, Integrable (fun ω ↦ X s ω * conj (X t ω)) P) (k : d → ℤ) :
    Integrable (fun ω ↦ spatialTaperedAutocov D h (fun s ↦ X s ω) k) P := by
  simp_rw [spatialTaperedAutocov_def]
  refine (integrable_finsetSum _ fun p hp ↦ ?_).const_mul _
  have hpD := Finset.mem_product.mp (Finset.mem_filter.mp hp).1
  exact (hint p.1 hpD.1 p.2 hpD.2).const_mul (h p.1 * conj (h p.2))

/-- **Expected tapered autocovariance** equals `taperAutocorr D h k * γ k`. -/
theorem integral_spatialTaperedAutocov {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (D : Finset (d → ℤ)) (h : (d → ℤ) → ℂ) {X : (d → ℤ) → Ω → ℂ} {γ : (d → ℤ) → ℂ}
    (hint : ∀ s ∈ D, ∀ t ∈ D, Integrable (fun ω ↦ X s ω * conj (X t ω)) P)
    (hcov : ∀ s ∈ D, ∀ t ∈ D, ∫ ω, X s ω * conj (X t ω) ∂P = γ (s - t)) (k : d → ℤ) :
    ∫ ω, spatialTaperedAutocov D h (fun s ↦ X s ω) k ∂P = taperAutocorr D h k * γ k := by
  simp_rw [spatialTaperedAutocov_def]
  rw [integral_const_mul, integral_finsetSum _ fun p hp ↦ by
    have hpD := Finset.mem_product.mp (Finset.mem_filter.mp hp).1
    exact (hint p.1 hpD.1 p.2 hpD.2).const_mul _, taperAutocorr_def, spatialTaperedAutocov_def,
    mul_assoc]
  congr 1; rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun p hp ↦ ?_
  have hp_mem := Finset.mem_filter.mp hp; have hpD := Finset.mem_product.mp hp_mem.1
  rw [integral_const_mul, hcov p.1 hpD.1 p.2 hpD.2, hp_mem.2]; simp

/-- Pairwise integrability on `D` implies integrability of `spatialTaperedPeriodogram`. -/
theorem integrable_spatialTaperedPeriodogram {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (D : Finset (d → ℤ)) (h : (d → ℤ) → ℂ) {X : (d → ℤ) → Ω → ℂ}
    (hint : ∀ s ∈ D, ∀ t ∈ D, Integrable (fun ω ↦ X s ω * conj (X t ω)) P)
    (x : UnitAddTorus d) :
    Integrable (fun ω ↦ spatialTaperedPeriodogram D h (fun s ↦ X s ω) x) P := by
  have hcplx : Integrable (fun ω ↦ (spatialTaperedPeriodogram D h (fun s ↦ X s ω) x : ℂ)) P := by
    simp_rw [ofReal_spatialTaperedPeriodogram_eq_sum]
    exact integrable_finsetSum _ fun l _ ↦
      (integrable_spatialTaperedAutocov P D h hint l).mul_const _
  simpa only [Function.comp_def, Complex.reCLM_apply, Complex.ofReal_re] using
    Complex.reCLM.integrable_comp hcplx

/-- The expectation of `J_{D, h}(X; x) * conj (J_{D, h}(X; x))` equals the coerced real expectation
of `spatialTaperedPeriodogram D h X x`. -/
theorem integral_spatialTaperedDFT_mul_conj_self {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (D : Finset (d → ℤ)) (h : (d → ℤ) → ℂ) {X : (d → ℤ) → Ω → ℂ} {x : UnitAddTorus d}
    (hint : Integrable (fun ω ↦ spatialTaperedPeriodogram D h (fun s ↦ X s ω) x) P) :
    ∫ ω, spatialTaperedDFT D h (fun s ↦ X s ω) x *
        conj (spatialTaperedDFT D h (fun s ↦ X s ω) x) ∂P =
      ((∫ ω, spatialTaperedPeriodogram D h (fun s ↦ X s ω) x ∂P : ℝ) : ℂ) := by
  simp_rw [show ∀ ω, spatialTaperedDFT D h (fun s ↦ X s ω) x *
      conj (spatialTaperedDFT D h (fun s ↦ X s ω) x) =
      Complex.ofRealCLM (spatialTaperedPeriodogram D h (fun s ↦ X s ω) x) from fun ω ↦ by
    simp only [Complex.ofRealCLM_apply, spatialTaperedPeriodogram_eq_norm_spatialTaperedDFT_sq,
      Complex.ofReal_pow, ← Complex.mul_conj']]
  exact Complex.ofRealCLM.integral_comp_comm hint

/-- **Finite spectral-sum expectation** of `spatialTaperedPeriodogram` over `spatialLagSet D`. -/
theorem integral_ofReal_spatialTaperedPeriodogram_eq_sum {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (D : Finset (d → ℤ)) (h : (d → ℤ) → ℂ) {X : (d → ℤ) → Ω → ℂ}
    {γ : (d → ℤ) → ℂ}
    (hint : ∀ s ∈ D, ∀ t ∈ D, Integrable (fun ω ↦ X s ω * conj (X t ω)) P)
    (hcov : ∀ s ∈ D, ∀ t ∈ D, ∫ ω, X s ω * conj (X t ω) ∂P = γ (s - t)) (x : UnitAddTorus d) :
    ∫ ω, (spatialTaperedPeriodogram D h (fun s ↦ X s ω) x : ℂ) ∂P =
      ∑ l ∈ spatialLagSet D, taperAutocorr D h l * γ l * mFourier (-l) x := by
  simp_rw [ofReal_spatialTaperedPeriodogram_eq_sum]
  rw [integral_finsetSum _ fun l _ ↦ (integrable_spatialTaperedAutocov P D h hint l).mul_const _]
  exact Finset.sum_congr rfl fun l _ ↦ by
    rw [integral_mul_const, integral_spatialTaperedAutocov P D h hint hcov l]

/-- **Expected tapered periodogram convolution** (`K_{D, h}(x - y) f(y)` form). -/
theorem integral_ofReal_spatialTaperedPeriodogram_eq_conv_sub {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (D : Finset (d → ℤ)) (h : (d → ℤ) → ℂ) {X : (d → ℤ) → Ω → ℂ}
    {γ : (d → ℤ) → ℂ} {f : UnitAddTorus d → ℂ}
    (hint : ∀ s ∈ D, ∀ t ∈ D, Integrable (fun ω ↦ X s ω * conj (X t ω)) P)
    (hcov : ∀ s ∈ D, ∀ t ∈ D, ∫ ω, X s ω * conj (X t ω) ∂P = γ (s - t)) (hf : Integrable f)
    (hspec : ∀ l ∈ spatialLagSet D, γ l = ∫ y : UnitAddTorus d, mFourier l y * f y)
    (x : UnitAddTorus d) :
    ∫ ω, (spatialTaperedPeriodogram D h (fun s ↦ X s ω) x : ℂ) ∂P =
      ∫ y : UnitAddTorus d, (taperSpectralKernel D h (x - y) : ℂ) * f y := by
  rw [integral_ofReal_spatialTaperedPeriodogram_eq_sum P D h hint hcov x]
  simp_rw [show ∀ y : UnitAddTorus d, (taperSpectralKernel D h (x - y) : ℂ) * f y =
      ∑ l ∈ spatialLagSet D, (taperAutocorr D h l * mFourier (-l) x) * (mFourier l y * f y) from
    fun y ↦ by
      rw [ofReal_taperSpectralKernel_eq_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun l _ ↦ by
        rw [mFourier_neg_sub, mFourier_neg (n := l) (x := y), Complex.conj_conj]; ring]
  rw [integral_finsetSum _ fun l _ ↦
    (hf.bdd_mul (mFourier l).continuous.aestronglyMeasurable
      (Eventually.of_forall fun y ↦ (norm_mFourier_apply l y).le)).const_mul _]
  exact Finset.sum_congr rfl fun l hl ↦ by rw [integral_const_mul, ← hspec l hl]; ring

/-- **Expected tapered periodogram convolution** (`K_{D, h}(y) f(x - y)` form). -/
theorem integral_ofReal_spatialTaperedPeriodogram_eq_conv {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (D : Finset (d → ℤ)) (h : (d → ℤ) → ℂ) {X : (d → ℤ) → Ω → ℂ}
    {γ : (d → ℤ) → ℂ} {f : UnitAddTorus d → ℂ}
    (hint : ∀ s ∈ D, ∀ t ∈ D, Integrable (fun ω ↦ X s ω * conj (X t ω)) P)
    (hcov : ∀ s ∈ D, ∀ t ∈ D, ∫ ω, X s ω * conj (X t ω) ∂P = γ (s - t)) (hf : Integrable f)
    (hspec : ∀ l ∈ spatialLagSet D, γ l = ∫ y : UnitAddTorus d, mFourier l y * f y)
    (x : UnitAddTorus d) :
    ∫ ω, (spatialTaperedPeriodogram D h (fun s ↦ X s ω) x : ℂ) ∂P =
      ∫ y : UnitAddTorus d, (taperSpectralKernel D h y : ℂ) * f (x - y) := by
  rw [integral_ofReal_spatialTaperedPeriodogram_eq_conv_sub P D h hint hcov hf hspec x]
  simpa only [sub_sub_cancel] using
    (integral_sub_left_eq_self
      (fun y : UnitAddTorus d ↦ (taperSpectralKernel D h y : ℂ) * f (x - y)) volume x)

end ExpectedTaperedPeriodogram

/-! ### 5. Spatial Fourier grid orthogonality, discrete Parseval, and mean-centering invariance -/

section FourierGrid

variable {d : Type*} [Fintype d]

/-- **Discrete character orthogonality on `spatialBox N`** over `∀ i, ZMod (N i)`. -/
theorem sum_mFourier_fourierGridFreq_sub [DecidableEq d] {N : d → ℕ} [∀ i, NeZero (N i)]
    {s t : d → ℤ} (hs : s ∈ spatialBox N) (ht : t ∈ spatialBox N) :
    ∑ m : (∀ i, ZMod (N i)), mFourier (-(s - t)) (fourierGridFreq N m) =
      if s = t then ∏ i : d, (N i : ℂ) else 0 := by
  have hfac (m : ∀ i, ZMod (N i)) :
      mFourier (-(s - t)) (fourierGridFreq N m) =
        ∏ i : d, ZMod.stdAddChar ((m i) * ((-(s i - t i) : ℤ) : ZMod (N i))) := by
    simp only [mFourier, ContinuousMap.coe_mk, fourierGridFreq_apply, Pi.neg_apply, Pi.sub_apply]
    exact Finset.prod_congr rfl fun i _ ↦ ZMod.fourier_val_div_eq_stdAddChar (m i) (-(s i - t i))
  simp_rw [hfac]
  rw [← Fintype.prod_sum (fun i (r : ZMod (N i)) ↦
    ZMod.stdAddChar (r * ((-(s i - t i) : ℤ) : ZMod (N i))))]
  have hcoord (i : d) :
      (∑ r : ZMod (N i), ZMod.stdAddChar (r * ((-(s i - t i) : ℤ) : ZMod (N i)))) =
        if s i = t i then (N i : ℂ) else 0 := by
    split_ifs with hsi
    · simp [hsi]
    · have hne : ((-(s i - t i) : ℤ) : ZMod (N i)) ≠ 0 := by
        rw [Ne, ZMod.intCast_zmod_eq_zero_iff_dvd]; intro hdvd
        have hs_i := mem_spatialBox.mp hs i; have ht_i := mem_spatialBox.mp ht i
        have habs : (-(s i - t i)).natAbs < N i := by omega
        have hzero : -(s i - t i) = 0 := by
          by_contra hnz
          have hle := Nat.le_of_dvd (Int.natAbs_pos.mpr hnz) (Int.natCast_dvd.mp hdvd); omega
        exact hsi (by omega)
      simpa [mul_comm] using AddChar.sum_eq_zero_of_ne_one (ZMod.isPrimitive_stdAddChar (N i) hne)
  simp_rw [hcoord]
  split_ifs with hst
  · simp [hst]
  · obtain ⟨i₀, hi₀⟩ : ∃ i, s i ≠ t i := by
      by_contra hall; push Not at hall; exact hst (funext hall)
    exact Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp [hi₀])

/-- **Discrete Parseval–Plancherel identity** for `spatialTaperedPeriodogram` on `spatialBox N`. -/
theorem sum_spatialTaperedPeriodogram_fourierGridFreq [DecidableEq d] (N : d → ℕ)
    [∀ i, NeZero (N i)] (h X : (d → ℤ) → ℂ) :
    (∏ i : d, (N i : ℝ))⁻¹ *
        ∑ m : (∀ i, ZMod (N i)),
          spatialTaperedPeriodogram (spatialBox N) h X (fourierGridFreq N m) =
      (taperEnergy (spatialBox N) h)⁻¹ * ∑ s ∈ spatialBox N, ‖h s * X s‖ ^ 2 := by
  have hprod_ne : (∏ i : d, (N i : ℂ)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ ↦ Nat.cast_ne_zero.mpr (NeZero.ne (N i))
  apply Complex.ofReal_injective; push_cast
  have hexp (m : ∀ i, ZMod (N i)) :
      (spatialTaperedPeriodogram (spatialBox N) h X (fourierGridFreq N m) : ℂ) =
        ((taperEnergy (spatialBox N) h)⁻¹ : ℂ) *
          ∑ s ∈ spatialBox N, ∑ t ∈ spatialBox N,
            h s * X s * conj (h t * X t) * mFourier (-(s - t)) (fourierGridFreq N m) := by
    rw [spatialTaperedPeriodogram_def, Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_pow,
      ← Complex.mul_conj']
    congr 1; rw [map_sum, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun t _ ↦ ?_
    simp only [map_mul]
    calc
      h s * X s * mFourier (-s) (fourierGridFreq N m) *
          (conj (h t) * conj (X t) * conj (mFourier (-t) (fourierGridFreq N m)))
          = h s * X s * (conj (h t) * conj (X t)) *
              (mFourier (-s) (fourierGridFreq N m) *
                conj (mFourier (-t) (fourierGridFreq N m))) := by ring
      _ = h s * X s * (conj (h t) * conj (X t)) *
            mFourier (-(s - t)) (fourierGridFreq N m) := by rw [mFourier_neg_mul_conj_neg]
  simp_rw [hexp, ← Finset.mul_sum]
  have hinter :
      (∑ m : (∀ i, ZMod (N i)), ∑ s ∈ spatialBox N, ∑ t ∈ spatialBox N,
          h s * X s * conj (h t * X t) * mFourier (-(s - t)) (fourierGridFreq N m)) =
        (∏ i : d, (N i : ℂ)) * ∑ s ∈ spatialBox N, ((‖h s * X s‖ ^ 2 : ℝ) : ℂ) := by
    rw [Finset.sum_comm]
    have hinner (s : d → ℤ) (hs : s ∈ spatialBox N) :
        (∑ m : (∀ i, ZMod (N i)), ∑ t ∈ spatialBox N,
            h s * X s * conj (h t * X t) * mFourier (-(s - t)) (fourierGridFreq N m)) =
          (∏ i : d, (N i : ℂ)) * ((‖h s * X s‖ ^ 2 : ℝ) : ℂ) := by
      rw [Finset.sum_comm]
      have ht_sum (t : d → ℤ) (ht : t ∈ spatialBox N) :
          (∑ m : (∀ i, ZMod (N i)),
              h s * X s * conj (h t * X t) * mFourier (-(s - t)) (fourierGridFreq N m)) =
            h s * X s * conj (h t * X t) * if s = t then ∏ i : d, (N i : ℂ) else 0 := by
        rw [← Finset.mul_sum, sum_mFourier_fourierGridFreq_sub hs ht]
      rw [Finset.sum_congr rfl ht_sum, Finset.sum_eq_single s]
      · simp only [↓reduceIte]; rw [Complex.ofReal_pow, ← Complex.mul_conj']; ring
      · exact fun t _ hts ↦ by simp [hts.symm]
      · exact fun hs' ↦ absurd hs hs'
    rw [Finset.sum_congr rfl hinner, ← Finset.mul_sum]
  simp only [Complex.ofReal_pow] at hinter; rw [hinter]
  calc
    (∏ i : d, (N i : ℂ))⁻¹ * (((taperEnergy (spatialBox N) h)⁻¹ : ℂ) *
        ((∏ i : d, (N i : ℂ)) * ∑ s ∈ spatialBox N, (‖h s * X s‖ : ℂ) ^ 2))
        = ((taperEnergy (spatialBox N) h)⁻¹ : ℂ) * ((∏ i : d, (N i : ℂ))⁻¹ * (∏ i : d, (N i : ℂ)) *
            ∑ s ∈ spatialBox N, (‖h s * X s‖ : ℂ) ^ 2) := by ring
    _ = ((taperEnergy (spatialBox N) h)⁻¹ : ℂ) * ∑ s ∈ spatialBox N, (‖h s * X s‖ : ℂ) ^ 2 := by
          rw [inv_mul_cancel₀ hprod_ne, one_mul]

/-- **Discrete Parseval–Plancherel identity** for `mPeriodogram` on `spatialBox N`. -/
theorem sum_mPeriodogram_fourierGridFreq [DecidableEq d] (N : d → ℕ) [∀ i, NeZero (N i)]
    (X : (d → ℤ) → ℂ) :
    ∑ m : (∀ i, ZMod (N i)), mPeriodogram N X (fourierGridFreq N m) =
      ∑ s ∈ spatialBox N, ‖X s‖ ^ 2 := by
  have hprod_ne : (∏ i : d, (N i : ℝ)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ ↦ Nat.cast_ne_zero.mpr (NeZero.ne (N i))
  simp_rw [← spatialTaperedPeriodogram_spatialBox_const_one]
  have hp := sum_spatialTaperedPeriodogram_fourierGridFreq N (fun _ ↦ 1) X
  rw [taperEnergy_spatialBox_const_one] at hp
  simp only [one_mul] at hp
  exact inv_mul_eq_iff_eq_mul₀ hprod_ne |>.mp hp |>.trans (mul_inv_cancel_left₀ hprod_ne _)

/-- Spatial exponential sums over `spatialBox N` vanish at nonzero `m : ∀ i, ZMod (N i)`. -/
theorem sum_mFourier_spatialBox_fourierGridFreq_eq_zero {N : d → ℕ} (hN : ∀ i, 0 < N i)
    {m : ∀ i, ZMod (N i)} (hm : m ≠ 0) :
    ∑ s ∈ spatialBox N, mFourier (-s) (fourierGridFreq N m) = 0 := by
  classical
  let _ : ∀ i, NeZero (N i) := fun i ↦ ⟨(hN i).ne'⟩
  obtain ⟨i₀, hi₀⟩ : ∃ i, m i ≠ 0 := by
    by_contra hall; push Not at hall; exact hm (funext hall)
  rw [spatialBox_def]
  simp_rw [show ∀ s : d → ℤ, mFourier (-s) (fourierGridFreq N m) =
      ∏ i : d, ZMod.stdAddChar ((m i) * ((-s i : ℤ) : ZMod (N i))) from fun s ↦ by
    simp only [mFourier, ContinuousMap.coe_mk, fourierGridFreq_apply, Pi.neg_apply]
    exact Finset.prod_congr rfl fun i _ ↦ ZMod.fourier_val_div_eq_stdAddChar (m i) (-s i)]
  rw [← Finset.prod_univ_sum (t := fun i ↦ Finset.Ico (0 : ℤ) (N i))
    (f := fun i (a : ℤ) ↦ ZMod.stdAddChar ((m i) * ((-a : ℤ) : ZMod (N i))))]
  refine Finset.prod_eq_zero (Finset.mem_univ i₀) ?_
  rw [show (∑ a ∈ Finset.Ico (0 : ℤ) (N i₀),
        ZMod.stdAddChar ((m i₀) * ((-a : ℤ) : ZMod (N i₀)))) =
      ∑ r : ZMod (N i₀), ZMod.stdAddChar (-(m i₀) * r) from
    Finset.sum_nbij' (fun (a : ℤ) ↦ (a : ZMod (N i₀))) (fun (r : ZMod (N i₀)) ↦ (r.val : ℤ))
      (fun _ _ ↦ Finset.mem_univ _)
      (fun r _ ↦ Finset.mem_Ico.mpr ⟨Nat.cast_nonneg _, Nat.cast_lt.mpr (ZMod.val_lt r)⟩)
      (fun a ha ↦ by
        simp only [Finset.mem_Ico] at ha
        rw [← Int.toNat_of_nonneg ha.1, Int.cast_natCast, ZMod.val_natCast_of_lt (by omega)])
      (fun r _ ↦ by rw [Int.cast_natCast, ZMod.natCast_zmod_val])
      fun _ _ ↦ congrArg ZMod.stdAddChar (by push_cast; ring)]
  exact AddChar.sum_eq_zero_of_ne_one (ZMod.isPrimitive_stdAddChar (N i₀) (neg_ne_zero.mpr hi₀))

/-- Subtracting any constant shift `μ` leaves `mPeriodogram N` invariant at `m ≠ 0`. -/
theorem mPeriodogram_sub_const_fourierGridFreq {N : d → ℕ} (hN : ∀ i, 0 < N i)
    (X : (d → ℤ) → ℂ) (μ : ℂ) {m : ∀ i, ZMod (N i)} (hm : m ≠ 0) :
    mPeriodogram N (fun s ↦ X s - μ) (fourierGridFreq N m) =
      mPeriodogram N X (fourierGridFreq N m) := by
  simp_rw [← spatialTaperedPeriodogram_spatialBox_const_one, spatialTaperedPeriodogram_def]
  congr 2
  rw [show (∑ s ∈ spatialBox N, (1 : ℂ) * (X s - μ) * mFourier (-s) (fourierGridFreq N m)) =
        (∑ s ∈ spatialBox N, (1 : ℂ) * X s * mFourier (-s) (fourierGridFreq N m)) -
          μ * ∑ s ∈ spatialBox N, mFourier (-s) (fourierGridFreq N m) by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring,
    sum_mFourier_spatialBox_fourierGridFreq_eq_zero hN hm, mul_zero, sub_zero]

/-- **Spatial sample mean** `X̄_N = (∏ i, N i)⁻¹ * ∑ s ∈ spatialBox N, X s` over `spatialBox N`. -/
def spatialSampleMean (N : d → ℕ) (X : (d → ℤ) → ℂ) : ℂ :=
  ((∏ i : d, (N i : ℂ))⁻¹) * ∑ s ∈ spatialBox N, X s

/-- Definitional unfolding of `spatialSampleMean`. -/
theorem spatialSampleMean_def (N : d → ℕ) (X : (d → ℤ) → ℂ) :
    spatialSampleMean N X = ((∏ i : d, (N i : ℂ))⁻¹) * ∑ s ∈ spatialBox N, X s := by rfl

/-- The spatial sample mean of the zero field vanishes. -/
@[simp, grind =]
theorem spatialSampleMean_zero_right (N : d → ℕ) : spatialSampleMean N 0 = 0 := by
  simp [spatialSampleMean_def]

/-- Subtracting `spatialSampleMean N X` annihilates `mPeriodogram N` at frequency `0`. -/
theorem mPeriodogram_sub_spatialSampleMean_zero (N : d → ℕ) (X : (d → ℤ) → ℂ) :
    mPeriodogram N (fun s ↦ X s - spatialSampleMean N X) 0 = 0 := by
  by_cases hzero : ∃ i : d, N i = 0
  · exact mPeriodogram_eq_zero_of_exists_zero hzero _ 0
  · push Not at hzero
    have hprod_ne : (∏ i : d, (N i : ℂ)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun i _ ↦ Nat.cast_ne_zero.mpr (hzero i)
    rw [← spatialTaperedPeriodogram_spatialBox_const_one, spatialTaperedPeriodogram_def]
    have hsum_zero :
        (∑ s ∈ spatialBox N,
            (1 : ℂ) * (X s - spatialSampleMean N X) * mFourier (-s) 0) = 0 := by
      simp_rw [show ∀ s : d → ℤ, mFourier (-s) (0 : UnitAddTorus d) = 1 by intro s; simp [mFourier],
        mul_one, one_mul]
      rw [Finset.sum_sub_distrib, Finset.sum_const, card_spatialBox, nsmul_eq_mul, Nat.cast_prod,
        spatialSampleMean_def, mul_inv_cancel_left₀ hprod_ne, sub_self]
    rw [hsum_zero, norm_zero, sq, mul_zero, mul_zero]

end FourierGrid

/-! ### 6. Non-rectangular L-shaped planar domain witness -/

/-- Non-rectangular **L-shaped three-site domain** `{(0, 0), (1, 0), (0, 1)}` in `Fin 2 → ℤ`. -/
def lShapeDomain : Finset (Fin 2 → ℤ) := {![0, 0], ![1, 0], ![0, 1]}

/-- Definitional unfolding of `lShapeDomain`. -/
theorem lShapeDomain_def :
    lShapeDomain = ({![0, 0], ![1, 0], ![0, 1]} : Finset (Fin 2 → ℤ)) := by rfl

/-- The L-shaped planar domain `lShapeDomain` consists of `3` lattice sites. -/
@[simp, grind =]
theorem card_lShapeDomain : #lShapeDomain = 3 := by decide

/-- Positive taper energy witness on the non-rectangular planar domain `lShapeDomain`. -/
theorem taperEnergy_lShapeDomain_pos : 0 < taperEnergy lShapeDomain (fun _ ↦ 1) := by
  rw [taperEnergy_const_one, card_lShapeDomain]; norm_num

/-- Along the horizontal axis lag `![1, 0]`, `lShapeDomain` has overlap `1 / 3`. -/
theorem taperAutocorr_lShapeDomain_axis :
    taperAutocorr lShapeDomain (fun _ ↦ 1) ![1, 0] = (1 / 3 : ℂ) := by
  rw [taperAutocorr_const_one_eq_card_inter, card_lShapeDomain]
  have hinter : #(lShapeDomain ∩ lShapeDomain.image (fun t ↦ t + ![1, 0])) = 1 := by decide
  rw [hinter]; norm_num

/-- Along the diagonal lag `![1, 1]`, `lShapeDomain` has zero overlap (`0`). -/
theorem taperAutocorr_lShapeDomain_diag :
    taperAutocorr lShapeDomain (fun _ ↦ 1) ![1, 1] = 0 := by
  rw [taperAutocorr_const_one_eq_card_inter, card_lShapeDomain]
  have hinter : #(lShapeDomain ∩ lShapeDomain.image (fun t ↦ t + ![1, 1])) = 0 := by decide
  rw [hinter]; norm_num

end UnitAddTorus
