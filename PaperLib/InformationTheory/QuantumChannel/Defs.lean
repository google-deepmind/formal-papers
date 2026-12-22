module

public import PaperLib.InformationTheory.QuantumEntropy.QuantumChannels
public import PaperLib.LinearAlgebra.Matrix.PartialTranspose.Copositive
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.UnitaryGroup
public import TauCeti.LinearAlgebra.Matrix.Trace.Partial

import PaperLib.Analysis.OperatorSpace.Choi
import TauCeti.Analysis.CStarAlgebra.Matrix.Order
import TauCeti.Analysis.Matrix.Spectrum

/-!
# Finite-Dimensional Quantum Meters, Channels, and Instruments

Extensions to `PaperLib.InformationTheory.QuantumEntropy.QuantumChannels` and
`PaperLib.LinearAlgebra.Matrix.PartialTranspose.Copositive` for finite-dimensional quantum
information over `ℂ`: unnormalized outer products (`Matrix.ketBraProj`), POVM Loewner and
convexity API (`Matrix.IsPOVM`), sharp (PVM) POVMs (`Matrix.IsSharpPOVM`) and mutual unbiasedness
(`Matrix.AreMutuallyUnbiasedPOVMs`), conjugation and Hilbert–Schmidt adjoint identities
(`Matrix.unitaryChannel`, `Matrix.adjointMap`), Choi and Kraus characterizations of complete
positivity (`Matrix.IsCompletelyPositiveMap`), partial-trace linear maps, quantum instruments
(`Matrix.IsQuantumInstrument`), depolarizing channels (`Matrix.depolarizingMap`), uniformly noisy
meters (`Matrix.uniformNoisyMeter`), measure-and-prepare channels (`Matrix.measureAndPrepareMap`),
and explicit qubit witnesses.

## Main declarations

- Outer products & POVMs: `Matrix.ketBraProj`, `Matrix.isHermitian_ketBraProj`,
  `Matrix.posSemidef_ketBraProj`, `Matrix.trace_ketBraProj`, `Matrix.ketBraProj_mul_self`,
  `Matrix.ketBraProj_mul_ketBraProj`, `Matrix.trace_ketBraProj_mul_ketBraProj`,
  `Matrix.ketBraProj_mulVec`, `Matrix.conj_ketBraProj`, `Matrix.IsPOVM.le_one`,
  `Matrix.IsPOVM.convex`, `Matrix.IsSharpPOVM`, `Matrix.IsSharpPOVM.card_eq`,
  `Matrix.isSharpPOVM_iff_exists_orthonormalBasis`, `Matrix.AreMutuallyUnbiasedPOVMs`,
  `Matrix.AreMutuallyUnbiasedPOVMs.symm`.
- Adjoint & CP: `Matrix.unitaryChannel_comp`, `Matrix.unitaryChannel_one`,
  `Matrix.trace_adjointMap_mul`, `Matrix.adjointMap_unique`, `Matrix.adjointMap_adjointMap`,
  `Matrix.adjointMap_comp`, `Matrix.isTracePreservingMap_iff_adjointMap_one`,
  `Matrix.isTracePreservingMap_iff_forall_isDensityMatrix`,
  `Matrix.isCompletelyPositiveMap_iff_choiMatrix_posSemidef`,
  `Matrix.isCompletelyPositiveMap_iff_exists_kraus_sum`, `Matrix.IsCompletelyPositiveMap.of_kraus`,
  `Matrix.IsCompletelyPositiveMap.adjointMap`, `Matrix.partialTraceRightLinearMap`,
  `Matrix.partialTraceLeftLinearMap`.
- Channels, instruments & families: `Matrix.isQuantumChannel_iff_trace_eq_one_on_states`,
  `Matrix.IsQuantumChannel.convex`, `Matrix.IsQuantumInstrument`,
  `Matrix.IsQuantumInstrument.sum_isQuantumChannel`, `Matrix.IsQuantumInstrument.meter`,
  `Matrix.depolarizingMap`, `Matrix.isCompletelyPositiveMap_depolarizingMap_iff`,
  `Matrix.isQuantumChannel_depolarizingMap_iff`, `Matrix.uniformNoisyMeter`,
  `Matrix.isPOVM_uniformNoisyMeter`, `Matrix.isPOVM_uniformNoisyMeter_sharp_iff`,
  `Matrix.measureAndPrepareMap`, `Matrix.isQuantumChannel_measureAndPrepareMap`,
  `Matrix.exists_qubit_mutuallyUnbiased_sharpPOVMs`,
  `Matrix.exists_depolarizingMap_not_isQuantumChannel`.

## References

* C. Carmeli, T. Heinosaari, A. Toigo, *Postponing the choice: advantage of deferred
  measurements in quantum information processing*, arXiv:2502.19871 (2025) (source licensed
  under CC BY 4.0).
-/

public section

noncomputable section

open scoped BigOperators ComplexConjugate ComplexOrder InnerProductSpace Kronecker MatrixOrder

namespace Matrix

open PaperLib.Matrix

/-! ### 1. Outer Products, POVM Extensions, Sharp POVMs, and Mutual Unbiasedness -/

section KetBraProj

/-- Unnormalized rank-one outer product matrix `|v⟩⟨v| = vecMulVec v (star ⇑v)`. -/
def ketBraProj {n : Type*} (v : EuclideanSpace ℂ n) : Matrix n n ℂ :=
  Matrix.vecMulVec v (star ⇑v)

/-- Definitional expansion of `Matrix.ketBraProj`. -/
theorem ketBraProj_def {n : Type*} (v : EuclideanSpace ℂ n) :
    ketBraProj v = Matrix.vecMulVec v (star ⇑v) := by rfl

/-- Entrywise evaluation of `Matrix.ketBraProj v` at `(i, j)`. -/
@[simp, grind =] theorem ketBraProj_apply {n : Type*} (v : EuclideanSpace ℂ n) (i j : n) :
    ketBraProj v i j = v i * star (v j) := by rfl

/-- The outer product of the zero vector is `0`. -/
@[simp] theorem ketBraProj_zero {n : Type*} :
    ketBraProj (0 : EuclideanSpace ℂ n) = 0 := by ext i j; simp

/-- Scaling `v` by `c : ℂ` scales `ketBraProj v` by `(‖c‖ : ℂ) ^ 2`. -/
theorem ketBraProj_smul {n : Type*} (c : ℂ) (v : EuclideanSpace ℂ n) :
    ketBraProj (c • v) = ((‖c‖ : ℂ) ^ 2) • ketBraProj v := by
  ext i j; simp only [ketBraProj_apply, PiLp.smul_apply, smul_eq_mul, star_mul', Matrix.smul_apply]
  have hc : c * star c = ((‖c‖ : ℂ) ^ 2) := by
    rw [RCLike.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]; push_cast; rfl
  rw [← hc]; ring

/-- For every vector `v : EuclideanSpace ℂ n`, `ketBraProj v` is Hermitian. -/
theorem isHermitian_ketBraProj {n : Type*} (v : EuclideanSpace ℂ n) :
    (ketBraProj v).IsHermitian := by ext i j; simp [mul_comm]

/-- For every vector `v : EuclideanSpace ℂ n`, `ketBraProj v` is positive semidefinite. -/
theorem posSemidef_ketBraProj {n : Type*} (v : EuclideanSpace ℂ n) :
    (ketBraProj v).PosSemidef := by
  refine ⟨isHermitian_ketBraProj v, fun x ↦ ?_⟩
  set s : ℂ := ∑ i ∈ x.support, star (v i) * x i
  have hs : (x.sum fun i xi ↦ x.sum fun j xj ↦ star xi * ketBraProj v i j * xj) = star s * s := by
    simp only [s, Finsupp.sum, ketBraProj_apply, star_sum, star_mul', star_star]
    rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_; ring
  rw [hs]; exact star_mul_self_nonneg s

/-- The trace of `ketBraProj v` equals `(‖v‖ : ℂ) ^ 2`. -/
@[simp] theorem trace_ketBraProj {n : Type*} [Fintype n] (v : EuclideanSpace ℂ n) :
    (ketBraProj v).trace = (‖v‖ : ℂ) ^ 2 := by
  have hsq : ∑ i : n, v i * star (v i) = ((∑ i : n, ‖v i‖ ^ 2 : ℝ) : ℂ) := by
    push_cast; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [RCLike.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]; push_cast; rfl
  rw [← Complex.ofReal_pow, EuclideanSpace.norm_sq_eq]; simpa [Matrix.trace, Matrix.diag] using hsq

/-- For a unit vector `v` (`‖v‖ = 1`), `ketBraProj v` has trace `1`. -/
theorem trace_ketBraProj_of_norm_eq_one {n : Type*} [Fintype n] {v : EuclideanSpace ℂ n}
    (hv : ‖v‖ = 1) : (ketBraProj v).trace = 1 := by
  rw [trace_ketBraProj, hv, Complex.ofReal_one, one_pow]

/-- For a unit vector `v` (`‖v‖ = 1`), `ketBraProj v` is a density matrix. -/
theorem isDensityMatrix_ketBraProj {n : Type*} [Fintype n] {v : EuclideanSpace ℂ n}
    (hv : ‖v‖ = 1) : (ketBraProj v).IsDensityMatrix :=
  isDensityMatrix_iff.mpr ⟨posSemidef_ketBraProj v, trace_ketBraProj_of_norm_eq_one hv⟩

/-- Product of two rank-one operators `|v⟩⟨v| * |w⟩⟨w| = ⟪v, w⟫_ℂ • |v⟩⟨w|`. -/
theorem ketBraProj_mul_ketBraProj {n : Type*} [Fintype n] (v w : EuclideanSpace ℂ n) :
    ketBraProj v * ketBraProj w = ⟪v, w⟫_ℂ • Matrix.vecMulVec v (star ⇑w) := by
  ext i j
  simp only [Matrix.mul_apply, ketBraProj_apply, Matrix.smul_apply, Matrix.vecMulVec_apply,
    Pi.star_apply, smul_eq_mul, PiLp.inner_apply, RCLike.inner_apply, Finset.sum_mul,
    starRingEnd_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_; ring

/-- Squaring `ketBraProj v` yields `((‖v‖ : ℂ) ^ 2) • ketBraProj v`. -/
@[simp] theorem ketBraProj_mul_self {n : Type*} [Fintype n] (v : EuclideanSpace ℂ n) :
    ketBraProj v * ketBraProj v = ((‖v‖ : ℂ) ^ 2) • ketBraProj v := by
  rw [ketBraProj_mul_ketBraProj, inner_self_eq_norm_sq_to_K, ketBraProj_def]; norm_cast

/-- For a unit vector `v` (`‖v‖ = 1`), `ketBraProj v` is idempotent. -/
theorem ketBraProj_mul_self_of_norm_eq_one {n : Type*} [Fintype n] {v : EuclideanSpace ℂ n}
    (hv : ‖v‖ = 1) : ketBraProj v * ketBraProj v = ketBraProj v := by
  rw [ketBraProj_mul_self, hv, Complex.ofReal_one, one_pow, one_smul]

/-- The trace `(ketBraProj v * ketBraProj w).trace` equals `(‖⟪v, w⟫_ℂ‖ : ℂ) ^ 2`. -/
@[simp] theorem trace_ketBraProj_mul_ketBraProj {n : Type*} [Fintype n]
    (v w : EuclideanSpace ℂ n) : (ketBraProj v * ketBraProj w).trace = (‖⟪v, w⟫_ℂ‖ : ℂ) ^ 2 := by
  rw [ketBraProj_mul_ketBraProj, trace_smul, trace_vecMulVec, smul_eq_mul]
  have hdot : (⇑v ⬝ᵥ star ⇑w : ℂ) = star ⟪v, w⟫_ℂ := by
    simp only [dotProduct, PiLp.inner_apply, RCLike.inner_apply, Pi.star_apply, star_sum,
      star_mul', star_star, starRingEnd_apply]; exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
  rw [hdot, RCLike.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]; push_cast; rfl

/-- Matrix-vector action `ketBraProj v *ᵥ ⇑w = ⟪v, w⟫_ℂ • ⇑v`. -/
theorem ketBraProj_mulVec {n : Type*} [Fintype n] (v w : EuclideanSpace ℂ n) :
    ketBraProj v *ᵥ ⇑w = ⟪v, w⟫_ℂ • ⇑v := by
  ext i; simp only [Matrix.mulVec, dotProduct, ketBraProj_apply, Pi.smul_apply, smul_eq_mul,
    PiLp.inner_apply, RCLike.inner_apply, Finset.sum_mul, starRingEnd_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_; ring

/-- Action of `(ketBraProj v).toEuclideanLin` on `w : EuclideanSpace ℂ n`. -/
theorem toEuclideanLin_ketBraProj_apply {n : Type*} [Fintype n] [DecidableEq n]
    (v w : EuclideanSpace ℂ n) : (ketBraProj v).toEuclideanLin w = ⟪v, w⟫_ℂ • v := by
  ext i; exact congr_fun (ketBraProj_mulVec v w) i

/-- Conjugating `ketBraProj v` by `U` gives `ketBraProj (WithLp.toLp 2 (U *ᵥ ⇑v))`. -/
theorem conj_ketBraProj {m n : Type*} [Fintype n] (U : Matrix m n ℂ) (v : EuclideanSpace ℂ n) :
    U * ketBraProj v * Uᴴ = ketBraProj (WithLp.toLp 2 (U *ᵥ ⇑v)) := by
  ext i j; simp only [Matrix.mul_apply, ketBraProj_apply, conjTranspose_apply, Matrix.mulVec,
    dotProduct, star_sum, star_mul']; rw [Finset.sum_mul]
  calc ∑ x : n, (∑ k : n, U i k * (v k * star (v x))) * star (U j x)
      = ∑ x : n, ∑ k : n, U i k * v k * (star (U j x) * star (v x)) :=
        Finset.sum_congr rfl fun x _ ↦ by
          rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun k _ ↦ by ring
    _ = ∑ k : n, ∑ x : n, U i k * v k * (star (U j x) * star (v x)) := Finset.sum_comm
    _ = ∑ k : n, U i k * v k * ∑ x : n, star (U j x) * star (v x) :=
        Finset.sum_congr rfl fun k _ ↦ by rw [Finset.mul_sum]

/-- Conjugating `ketBraProj v` by `U` in terms of `U.toEuclideanLin`. -/
theorem conj_ketBraProj_toEuclideanLin {m n : Type*} [Fintype n] [DecidableEq n]
    (U : Matrix m n ℂ) (v : EuclideanSpace ℂ n) :
    U * ketBraProj v * Uᴴ = ketBraProj (U.toEuclideanLin v) := conj_ketBraProj U v

/-- Resolution of the identity for an orthonormal basis: `∑ x, ketBraProj (b x) = 1`. -/
theorem sum_ketBraProj_orthonormalBasis {X n : Type*} [Fintype X] [Fintype n] [DecidableEq n]
    (b : OrthonormalBasis X ℂ (EuclideanSpace ℂ n)) : ∑ x, ketBraProj (b x) = 1 := by
  classical
  refine toEuclideanLin.injective (b.toBasis.ext fun y ↦ ?_)
  have hb := orthonormal_iff_ite.mp b.orthonormal; rw [map_sum, LinearMap.sum_apply]
  simp only [toEuclideanLin_ketBraProj_apply, OrthonormalBasis.coe_toBasis, hb, ite_smul,
    one_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]; simp [toEuclideanLin]

end KetBraProj

section POVMExtensions

variable {X Y n : Type*} [Fintype X] [DecidableEq n]

/-- Every POVM element `M x` of a POVM is positive semidefinite. -/
theorem IsPOVM.posSemidef {M : X → Matrix n n ℂ} (hM : IsPOVM M) (x : X) :
    (M x).PosSemidef := hM.1 x

/-- The POVM elements of a POVM sum to the identity `1`. -/
theorem IsPOVM.sum_eq_one {M : X → Matrix n n ℂ} (hM : IsPOVM M) : ∑ x, M x = 1 := hM.2

/-- Every POVM element `M x` of a POVM satisfies `M x ≤ 1` in the Loewner order. -/
theorem IsPOVM.le_one {M : X → Matrix n n ℂ} (hM : IsPOVM M) (x : X) : M x ≤ 1 :=
  Matrix.le_iff.mpr (hM.isEffect x).one_sub.posSemidef

/-- The set of POVMs on `Matrix n n ℂ` with outcome set `X` is convex over `ℝ`. -/
theorem convex_setOf_isPOVM : Convex ℝ {M : X → Matrix n n ℂ | IsPOVM M} := by
  intro M₁ h₁ M₂ h₂ a b ha hb hab
  refine ⟨fun x ↦ ((h₁.posSemidef x).smul ha).add ((h₂.posSemidef x).smul hb), ?_⟩
  simp only [Pi.add_apply, Pi.smul_apply, Finset.sum_add_distrib, ← Finset.smul_sum,
    h₁.sum_eq_one, h₂.sum_eq_one, ← add_smul, hab, one_smul]

/-- Convex combinations of POVMs are POVMs. -/
theorem IsPOVM.convex {M₁ M₂ : X → Matrix n n ℂ} (h₁ : IsPOVM M₁)
    (h₂ : IsPOVM M₂) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    IsPOVM (a • M₁ + b • M₂) := convex_setOf_isPOVM h₁ h₂ ha hb hab

section SharpPOVM

variable [Fintype n]

/-- A **sharp POVM** (rank-one projective measurement) on `Matrix n n ℂ` is a POVM whose
effects satisfy `M x * M x = M x` and `(M x).trace = 1`. -/
def IsSharpPOVM (M : X → Matrix n n ℂ) : Prop :=
  IsPOVM M ∧ ∀ x, M x * M x = M x ∧ (M x).trace = 1

/-- Definitional expansion of `Matrix.IsSharpPOVM`. -/
theorem isSharpPOVM_def (M : X → Matrix n n ℂ) :
    IsSharpPOVM M = (IsPOVM M ∧ ∀ x, M x * M x = M x ∧ (M x).trace = 1) := by rfl

/-- Characterization of `Matrix.IsSharpPOVM`. -/
theorem isSharpPOVM_iff (M : X → Matrix n n ℂ) :
    IsSharpPOVM M ↔ IsPOVM M ∧ ∀ x, M x * M x = M x ∧ (M x).trace = 1 := by rfl

/-- Every sharp POVM is a POVM. -/
theorem IsSharpPOVM.isPOVM {M : X → Matrix n n ℂ} (hM : IsSharpPOVM M) : IsPOVM M := hM.1

/-- Every effect `M x` of a sharp POVM is idempotent. -/
theorem IsSharpPOVM.mul_self {M : X → Matrix n n ℂ} (hM : IsSharpPOVM M) (x : X) :
    M x * M x = M x := (hM.2 x).1

/-- Every effect `M x` of a sharp POVM has unit trace. -/
theorem IsSharpPOVM.trace_eq_one {M : X → Matrix n n ℂ} (hM : IsSharpPOVM M) (x : X) :
    (M x).trace = 1 := (hM.2 x).2

/-- The outcome alphabet of a sharp POVM on `Matrix n n ℂ` has the same cardinality as `n`. -/
theorem IsSharpPOVM.card_eq {M : X → Matrix n n ℂ} (hM : IsSharpPOVM M) :
    Fintype.card X = Fintype.card n := by
  have htr : (∑ x : X, M x).trace = (1 : Matrix n n ℂ).trace :=
    congrArg Matrix.trace hM.isPOVM.sum_eq_one
  rw [trace_sum, trace_one] at htr
  simp only [hM.trace_eq_one, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] at htr
  exact Nat.cast_injective (R := ℂ) htr

/-- **Structure theorem for sharp POVMs**: `M` is a sharp POVM on `Matrix n n ℂ` iff there
exists an orthonormal basis `b : OrthonormalBasis X ℂ (EuclideanSpace ℂ n)` with
`M x = ketBraProj (b x)` for all `x`. -/
theorem isSharpPOVM_iff_exists_orthonormalBasis (M : X → Matrix n n ℂ) : IsSharpPOVM M ↔
    ∃ b : OrthonormalBasis X ℂ (EuclideanSpace ℂ n), ∀ x, M x = ketBraProj (b x) := by
  classical
  constructor
  · intro hM
    have hex : ∀ x : X, ∃ v : EuclideanSpace ℂ n, ‖v‖ = 1 ∧ M x = ketBraProj v := by
      intro x; have hpsd := hM.isPOVM.posSemidef x; have hH := hpsd.isHermitian
      have heig_sq : ∀ i : n, hH.eigenvalues i = 0 ∨ hH.eigenvalues i = 1 := fun i ↦ by
        have hv := hH.toEuclideanLin_eigenvectorBasis i
        have h2 : (M x * M x).toEuclideanLin (hH.eigenvectorBasis i) =
            (M x).toEuclideanLin (hH.eigenvectorBasis i) := by rw [hM.mul_self x]
        rw [toLpLin_mul_same, LinearMap.comp_apply, hv, map_smul, hv, smul_smul] at h2
        have hc := smul_left_injective ℂ (hH.eigenvectorBasis.orthonormal.ne_zero i) h2
        have hr : hH.eigenvalues i * (hH.eigenvalues i - 1) = 0 := by
          have : hH.eigenvalues i * hH.eigenvalues i = hH.eigenvalues i := by exact_mod_cast hc
          linarith
        exact (mul_eq_zero.mp hr).imp id sub_eq_zero.mp
      have hsum : ∑ i : n, hH.eigenvalues i = 1 := Complex.ofReal_injective (by
        simpa [hM.trace_eq_one x] using hH.trace_eq_sum_eigenvalues.symm)
      obtain ⟨i₀, hi₀_ne⟩ : ∃ i₀ : n, hH.eigenvalues i₀ ≠ 0 := by
        by_contra hall; push Not at hall; simp [hall] at hsum
      have hi₀ : hH.eigenvalues i₀ = 1 := (heig_sq i₀).resolve_left hi₀_ne
      have hother : ∀ j : n, j ≠ i₀ → hH.eigenvalues j = 0 := fun j hj ↦ by
        have hadd := Finset.add_sum_erase Finset.univ hH.eigenvalues (Finset.mem_univ i₀)
        rw [hi₀, hsum] at hadd
        exact (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦ hpsd.eigenvalues_nonneg k).mp
          (by linarith) j (Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩)
      refine ⟨hH.eigenvectorBasis i₀, hH.eigenvectorBasis.orthonormal.norm_eq_one i₀, ?_⟩
      refine toEuclideanLin.injective (hH.eigenvectorBasis.toBasis.ext fun j ↦ ?_)
      have hbo := orthonormal_iff_ite.mp hH.eigenvectorBasis.orthonormal
      simp only [OrthonormalBasis.coe_toBasis, hH.toEuclideanLin_eigenvectorBasis,
        toEuclideanLin_ketBraProj_apply, hbo]
      by_cases hj : j = i₀
      · subst hj; simp [hi₀]
      · simp [hother j hj, Ne.symm hj]
    choose v hv_norm hv_eq using hex
    have hon : Orthonormal ℂ v := by
      rw [orthonormal_iff_ite]; intro x y; by_cases hxy : x = y
      · subst hxy; simp [inner_self_eq_norm_sq_to_K, hv_norm]
      · have hq : ⟪v x, (∑ z : X, M z).toEuclideanLin (v x)⟫_ℂ = 1 := by
          rw [hM.isPOVM.sum_eq_one]
          simp [toEuclideanLin, inner_self_eq_norm_sq_to_K, hv_norm x]
        simp only [map_sum, LinearMap.sum_apply, hv_eq, toEuclideanLin_ketBraProj_apply,
          inner_sum, inner_smul_right] at hq
        have hsum_one : ∑ z : X, ‖⟪v z, v x⟫_ℂ‖ ^ 2 = 1 := by
          apply Complex.ofReal_injective; push_cast; convert hq using 1
          refine Finset.sum_congr rfl fun z _ ↦ ?_; rw [norm_inner_symm (v z) (v x)]
          conv_rhs => rw [← inner_conj_symm (v z) (v x), ← Complex.normSq_eq_conj_mul_self,
            Complex.normSq_eq_norm_sq]
          push_cast; rfl
        have hadd := Finset.add_sum_erase Finset.univ (fun z ↦ ‖⟪v z, v x⟫_ℂ‖ ^ 2)
          (Finset.mem_univ x)
        have hself : ‖⟪v x, v x⟫_ℂ‖ ^ 2 = 1 := by
          rw [inner_self_eq_norm_sq_to_K]; simp [hv_norm x]
        rw [hsum_one, hself] at hadd
        have hy0 := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp
          (by linarith : ∑ z ∈ Finset.univ.erase x, ‖⟪v z, v x⟫_ℂ‖ ^ 2 = 0) y
          (Finset.mem_erase.mpr ⟨Ne.symm hxy, Finset.mem_univ y⟩)
        simpa [hxy] using inner_eq_zero_symm.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hy0))
    have hcard : Fintype.card X = Module.finrank ℂ (EuclideanSpace ℂ n) := by
      rw [hM.card_eq, finrank_euclideanSpace]
    let B := basisOfLinearIndependentOfCardEqFinrank' v hon.linearIndependent hcard
    have hB_coe : (B : X → EuclideanSpace ℂ n) = v := by
      ext x i; simp [B, coe_basisOfLinearIndependentOfCardEqFinrank']
    refine ⟨B.toOrthonormalBasis (by rwa [hB_coe]), fun x ↦ ?_⟩
    rw [hv_eq x, Module.Basis.coe_toOrthonormalBasis, hB_coe]
  · rintro ⟨b, hb⟩; refine ⟨⟨fun x ↦ hb x ▸ posSemidef_ketBraProj (b x),
      by simpa [hb] using sum_ketBraProj_orthonormalBasis b⟩, fun x ↦ ⟨?_, ?_⟩⟩
    · rw [hb x, ketBraProj_mul_self_of_norm_eq_one (b.orthonormal.norm_eq_one x)]
    · rw [hb x, trace_ketBraProj_of_norm_eq_one (b.orthonormal.norm_eq_one x)]

end SharpPOVM

omit [Fintype X] [DecidableEq n] in
/-- Two POVM families `Q` and `P` are **mutually unbiased** if
`(Q x * P y).trace = (Fintype.card n : ℂ)⁻¹` for all `x, y`. -/
def AreMutuallyUnbiasedPOVMs {Y : Type*} [Fintype n] (Q : X → Matrix n n ℂ)
    (P : Y → Matrix n n ℂ) : Prop := ∀ x y, (Q x * P y).trace = ((Fintype.card n : ℂ))⁻¹

omit [Fintype X] [DecidableEq n] in
/-- Definitional expansion of `Matrix.AreMutuallyUnbiasedPOVMs`. -/
theorem areMutuallyUnbiasedPOVMs_def {X Y n : Type*} [Fintype n] (Q : X → Matrix n n ℂ)
    (P : Y → Matrix n n ℂ) :
    AreMutuallyUnbiasedPOVMs Q P = ∀ x y, (Q x * P y).trace = ((Fintype.card n : ℂ))⁻¹ := by rfl

omit [Fintype X] [DecidableEq n] in
/-- Characterization of `Matrix.AreMutuallyUnbiasedPOVMs`. -/
theorem areMutuallyUnbiasedPOVMs_iff {X Y n : Type*} [Fintype n] (Q : X → Matrix n n ℂ)
    (P : Y → Matrix n n ℂ) :
    AreMutuallyUnbiasedPOVMs Q P ↔ ∀ x y, (Q x * P y).trace = ((Fintype.card n : ℂ))⁻¹ := by rfl

omit [Fintype X] [DecidableEq n] in
/-- Mutual unbiasedness of POVMs is symmetric. -/
theorem AreMutuallyUnbiasedPOVMs.symm {X Y n : Type*} [Fintype n] {Q : X → Matrix n n ℂ}
    {P : Y → Matrix n n ℂ} (h : AreMutuallyUnbiasedPOVMs Q P) :
    AreMutuallyUnbiasedPOVMs P Q :=
  fun y x ↦ by rw [trace_mul_comm, h x y]

end POVMExtensions

/-! ### 2. Conjugation Channels, Hilbert–Schmidt Adjoints, and Trace Preservation -/

section LinearMapsAndAdjoint

/-- Composition of `unitaryChannel` corresponds to matrix multiplication. -/
theorem unitaryChannel_comp {𝕜 k m n : Type*} [RCLike 𝕜] [Fintype m] [Fintype n]
    (U : Matrix k m 𝕜) (V : Matrix m n 𝕜) :
    (unitaryChannel U).comp (unitaryChannel V) = unitaryChannel (U * V) := by
  ext X i j
  simp only [LinearMap.comp_apply, unitaryChannel_apply, conjTranspose_mul, Matrix.mul_assoc]

/-- Conjugation by the identity matrix `1` is the identity linear map. -/
@[simp] theorem unitaryChannel_one {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n] :
    unitaryChannel (1 : Matrix n n 𝕜) = LinearMap.id := by ext X i j; simp

/-- Symmetric duality identity `(A * adjointMap Φ B).trace = (Φ A * B).trace`. -/
theorem trace_adjointMap_mul {𝕜 n m : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n] [Fintype m]
    (Φ : Matrix n n 𝕜 →ₗ[𝕜] Matrix m m 𝕜) (A : Matrix n n 𝕜) (B : Matrix m m 𝕜) :
    (A * adjointMap Φ B).trace = (Φ A * B).trace := by
  rw [trace_mul_comm, trace_mul_adjointMap_eq, trace_mul_comm]

/-- Uniqueness of the Hilbert–Schmidt adjoint `adjointMap`. -/
theorem adjointMap_unique {𝕜 n m : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n] [Fintype m]
    {Φ : Matrix n n 𝕜 →ₗ[𝕜] Matrix m m 𝕜} {Ψ : Matrix m m 𝕜 →ₗ[𝕜] Matrix n n 𝕜}
    (h : ∀ A B, (A * Ψ B).trace = (Φ A * B).trace) : Ψ = adjointMap Φ := by
  ext B i j
  have hsingle := h (Matrix.single j i (1 : 𝕜)) B
  rw [Matrix.trace_single_mul, one_smul, trace_mul_comm] at hsingle
  rw [hsingle, adjointMap_apply]

/-- Taking the Hilbert–Schmidt adjoint twice recovers the original linear map. -/
@[simp] theorem adjointMap_adjointMap {𝕜 n m : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]
    [Fintype m] [DecidableEq m] (Φ : Matrix n n 𝕜 →ₗ[𝕜] Matrix m m 𝕜) :
    adjointMap (adjointMap Φ) = Φ := by
  symm; refine adjointMap_unique fun B A ↦ ?_
  rw [trace_mul_comm B (Φ A), ← trace_adjointMap_mul Φ A B, trace_mul_comm]

/-- The Hilbert–Schmidt adjoint of the identity linear map is the identity linear map. -/
@[simp] theorem adjointMap_id {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n] :
    adjointMap (LinearMap.id : Matrix n n 𝕜 →ₗ[𝕜] Matrix n n 𝕜) = LinearMap.id :=
  (adjointMap_unique fun _ _ ↦ rfl).symm

/-- The Hilbert–Schmidt adjoint reverses composition. -/
theorem adjointMap_comp {𝕜 k m n : Type*} [RCLike 𝕜] [Fintype k] [Fintype m] [DecidableEq m]
    [DecidableEq n] (Ψ : Matrix m m 𝕜 →ₗ[𝕜] Matrix k k 𝕜)
    (Φ : Matrix n n 𝕜 →ₗ[𝕜] Matrix m m 𝕜) :
    adjointMap (Ψ ∘ₗ Φ) = adjointMap Φ ∘ₗ adjointMap Ψ := by
  ext B i j
  simp only [adjointMap_apply, LinearMap.comp_apply, ← trace_mul_adjointMap_eq Ψ B]

/-- The Hilbert–Schmidt adjoint of the zero map is `0`. -/
@[simp] theorem adjointMap_zero {𝕜 n m : Type*} [RCLike 𝕜] [DecidableEq n] [Fintype m] :
    adjointMap (0 : Matrix n n 𝕜 →ₗ[𝕜] Matrix m m 𝕜) = 0 := by
  ext B i j; simp [adjointMap_apply]

/-- The Hilbert–Schmidt adjoint is additive. -/
@[simp] theorem adjointMap_add {𝕜 n m : Type*} [RCLike 𝕜] [DecidableEq n] [Fintype m]
    (Φ₁ Φ₂ : Matrix n n 𝕜 →ₗ[𝕜] Matrix m m 𝕜) :
    adjointMap (Φ₁ + Φ₂) = adjointMap Φ₁ + adjointMap Φ₂ := by
  ext B i j; simp [adjointMap_apply, Matrix.mul_add]

/-- The Hilbert–Schmidt adjoint distributes over finite sums. -/
@[simp] theorem adjointMap_sum {ι 𝕜 n m : Type*} [RCLike 𝕜] [DecidableEq n] [Fintype m]
    (s : Finset ι) (Φ : ι → Matrix n n 𝕜 →ₗ[𝕜] Matrix m m 𝕜) :
    adjointMap (∑ i ∈ s, Φ i) = ∑ i ∈ s, adjointMap (Φ i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => simp [Finset.sum_insert hi, ih]

/-- The Hilbert–Schmidt adjoint commutes with scalar multiplication. -/
@[simp] theorem adjointMap_smul {S 𝕜 n m : Type*} [RCLike 𝕜] [DecidableEq n] [Fintype m]
    [Semiring S] [Module S 𝕜] [SMulCommClass 𝕜 S 𝕜] [IsScalarTower S 𝕜 𝕜] (c : S)
    (Φ : Matrix n n 𝕜 →ₗ[𝕜] Matrix m m 𝕜) : adjointMap (c • Φ) = c • adjointMap Φ := by
  ext B i j; simp [adjointMap_apply, Matrix.mul_smul]

/-- The Hilbert–Schmidt adjoint of `unitaryChannel U` is `unitaryChannel Uᴴ`. -/
@[simp] theorem adjointMap_unitaryChannel {𝕜 m n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]
    [Fintype m] (U : Matrix m n 𝕜) :
    adjointMap (unitaryChannel U) = unitaryChannel Uᴴ := by
  symm; refine adjointMap_unique fun A B ↦ ?_
  simp only [unitaryChannel_apply, conjTranspose_conjTranspose]
  rw [trace_mul_comm A (Uᴴ * B * U), Matrix.mul_assoc, Matrix.mul_assoc,
    trace_mul_comm Uᴴ (B * (U * A)), Matrix.mul_assoc B (U * A) Uᴴ,
    trace_mul_comm B ((U * A) * Uᴴ), Matrix.mul_assoc]

/-- Applying a trace-preserving map preserves the trace. -/
theorem IsTracePreservingMap.trace_eq {𝕜 n m : Type*} [RCLike 𝕜] [Fintype n] [Fintype m]
    {Φ : Matrix n n 𝕜 →ₗ[𝕜] Matrix m m 𝕜} (hΦ : IsTracePreservingMap Φ) (A : Matrix n n 𝕜) :
    (Φ A).trace = A.trace := hΦ A

/-- A linear map `Φ` is trace-preserving iff `adjointMap Φ 1 = 1`. -/
theorem isTracePreservingMap_iff_adjointMap_one {𝕜 n m : Type*} [RCLike 𝕜] [Fintype n]
    [Fintype m] [DecidableEq n] [DecidableEq m] (Φ : Matrix n n 𝕜 →ₗ[𝕜] Matrix m m 𝕜) :
    IsTracePreservingMap Φ ↔ adjointMap Φ 1 = 1 := by
  constructor
  · exact IsTracePreservingMap.adjointMap_one
  · intro h1 A; rw [← Matrix.one_mul (Φ A), ← trace_mul_adjointMap_eq Φ 1 A, h1, Matrix.one_mul]

/-- A linear map `Φ` is trace-preserving iff it maps every density matrix to trace `1`. -/
theorem isTracePreservingMap_iff_forall_isDensityMatrix {n m : Type*} [Fintype n] [Fintype m]
    (Φ : Matrix n n ℂ →ₗ[ℂ] Matrix m m ℂ) :
    IsTracePreservingMap Φ ↔ ∀ ρ : Matrix n n ℂ, ρ.IsDensityMatrix → (Φ ρ).trace = 1 := by
  classical
  constructor
  · intro hΦ ρ hρ; rw [hΦ ρ, hρ.trace]
  · intro hρ A
    have hsingle : ∀ i j : n, (Φ (Matrix.single i j (1 : ℂ))).trace =
        (Matrix.single i j (1 : ℂ)).trace := by
      intro i j; let e : n → ℂ → EuclideanSpace ℂ n := EuclideanSpace.single
      have hdiag : ∀ k : n, (Φ (Matrix.single k k (1 : ℂ))).trace = 1 := fun k ↦ by
        have hk : (ketBraProj (e k 1)).IsDensityMatrix := isDensityMatrix_ketBraProj (by simp [e])
        have heq : ketBraProj (e k 1) = Matrix.single k k (1 : ℂ) := by
          ext a b; simp only [e, ketBraProj_apply, PiLp.single_apply, Matrix.single_apply]
          by_cases ha : a = k
          · subst ha; by_cases hb : b = a
            · subst hb; simp
            · simp [hb, Ne.symm hb]
          · simp [ha, Ne.symm ha]
        rw [← heq]; exact hρ _ hk
      by_cases hij : i = j
      · subst hij; rw [hdiag i, Matrix.trace_single_eq_same]
      · let c : ℂ := ((Real.sqrt 2 : ℝ)⁻¹ : ℂ)
        have hc2 : ‖c‖ ^ 2 = (2⁻¹ : ℝ) := by
          dsimp only [c]; rw [norm_inv, Complex.norm_real, Real.norm_eq_abs,
            abs_of_nonneg (Real.sqrt_nonneg 2), inv_pow, Real.sq_sqrt (by norm_num)]
        have hc_sq : c * star c = (2⁻¹ : ℂ) := by
          rw [RCLike.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hc2]; norm_num
        let v := c • (e i 1 + e j 1); let w := c • (e i 1 + Complex.I • e j 1)
        have hortho : ⟪e i 1, e j 1⟫_ℂ = 0 := by simp [e, EuclideanSpace.inner_single_left, hij]
        have hortho_ji : ⟪e j 1, e i 1⟫_ℂ = 0 := by rw [← inner_conj_symm, hortho, map_zero]
        have hei : ⟪e i 1, e i 1⟫_ℂ = 1 := by simp [e]
        have hej : ⟪e j 1, e j 1⟫_ℂ = 1 := by simp [e]
        have hunit (u : EuclideanSpace ℂ n) (hu : ⟪u, u⟫_ℂ = 1) : ‖u‖ = 1 := by
          rw [inner_self_eq_norm_sq_to_K] at hu
          have h2 : ‖u‖ ^ 2 = 1 := Complex.ofReal_injective (by push_cast; exact hu)
          nlinarith [norm_nonneg u]
        have hv_norm : ‖v‖ = 1 := hunit v (by
          simp only [v, inner_smul_left, inner_smul_right, inner_add_left, inner_add_right,
            hortho, hortho_ji, hei, hej, add_zero, zero_add]
          calc c * ((starRingEnd ℂ) c * 1 + (starRingEnd ℂ) c * 1) = (c * star c) * 2 := by
                rw [RCLike.star_def]; ring
            _ = 1 := by rw [hc_sq]; norm_num)
        have hw_norm : ‖w‖ = 1 := hunit w (by
          simp only [w, inner_smul_left, inner_smul_right, inner_add_left, inner_add_right,
            hortho, hortho_ji, hei, hej, mul_zero, add_zero, zero_add, mul_one, Complex.conj_I]
          calc c * ((starRingEnd ℂ) c + Complex.I * ((starRingEnd ℂ) c * -Complex.I))
              = (c * star c) * (1 - Complex.I * Complex.I) := by rw [RCLike.star_def]; ring
            _ = 1 := by rw [hc_sq, Complex.I_mul_I]; norm_num)
        have hdecomp : Matrix.single i j (1 : ℂ) = ketBraProj v + Complex.I • ketBraProj w -
            ((1 + Complex.I) / 2 : ℂ) • (Matrix.single i i 1 + Matrix.single j j 1) := by
          ext a b; set d1 : ℂ := if a = i then 1 else 0; set d2 : ℂ := if a = j then 1 else 0
          set e1 : ℂ := if b = i then 1 else 0; set e2 : ℂ := if b = j then 1 else 0
          have hs (p q : n) : Matrix.single p q (1 : ℂ) a b =
              (if a = p then (1 : ℂ) else 0) * (if b = q then 1 else 0) := by
            by_cases hp : a = p <;> by_cases hq : b = q <;> simp [hp, hq, eq_comm]
          have hstar (p : Prop) [Decidable p] :
              star (if p then (1 : ℂ) else 0) = if p then 1 else 0 := by split_ifs <;> simp
          have hv_ab : ketBraProj v a b = (c * star c) * ((d1 + d2) * (e1 + e2)) := by
            simp only [v, e, ketBraProj_apply, PiLp.smul_apply, PiLp.add_apply, smul_eq_mul,
              PiLp.single_apply, star_mul', star_add, hstar, d1, d2, e1, e2]; ring
          have hw_ab : ketBraProj w a b =
              (c * star c) * ((d1 + Complex.I * d2) * (e1 - Complex.I * e2)) := by
            simp only [w, e, ketBraProj_apply, PiLp.smul_apply, PiLp.add_apply, smul_eq_mul,
              PiLp.single_apply, star_mul', star_add, hstar, RCLike.star_def, Complex.conj_I,
              d1, d2, e1, e2]; rw [← RCLike.star_def]; ring
          simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, hs i j,
            hs i i, hs j j, hv_ab, hw_ab, hc_sq, show d1 = if a = i then 1 else 0 from rfl,
            show d2 = if a = j then 1 else 0 from rfl, show e1 = if b = i then 1 else 0 from rfl,
            show e2 = if b = j then 1 else 0 from rfl]
          have hI3 : Complex.I ^ 3 = -Complex.I := by
            calc Complex.I ^ 3 = (Complex.I * Complex.I) * Complex.I := by ring
              _ = -Complex.I := by rw [Complex.I_mul_I]; ring
          ring_nf; rw [hI3]; ring_nf; rw [Complex.I_sq]; ring
        conv_lhs => rw [hdecomp]
        rw [map_sub, map_add, map_smul, map_smul, map_add, trace_sub, trace_add, trace_smul,
          trace_smul, trace_add, hρ _ (isDensityMatrix_ketBraProj hv_norm),
          hρ _ (isDensityMatrix_ketBraProj hw_norm), hdiag i, hdiag j,
          Matrix.trace_single_eq_of_ne i j 1 hij]; simp only [smul_eq_mul]; ring
    have hA : A = ∑ i : n, ∑ j : n, A i j • Matrix.single i j (1 : ℂ) := by
      ext a b; simp [Matrix.sum_apply, Matrix.single_apply, ite_and]
    conv_lhs => rw [hA]
    conv_rhs => rw [hA]
    simp only [map_sum, map_smul, trace_sum, trace_smul, hsingle]

/-- The identity map is trace-preserving. -/
theorem IsTracePreservingMap.id {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] :
    IsTracePreservingMap (LinearMap.id : Matrix n n 𝕜 →ₗ[𝕜] Matrix n n 𝕜) := fun _ ↦ rfl

/-- Composition of trace-preserving maps is trace-preserving. -/
theorem IsTracePreservingMap.comp {𝕜 k m n : Type*} [RCLike 𝕜] [Fintype k] [Fintype m]
    [Fintype n] {Ψ : Matrix m m 𝕜 →ₗ[𝕜] Matrix k k 𝕜} {Φ : Matrix n n 𝕜 →ₗ[𝕜] Matrix m m 𝕜}
    (hΨ : IsTracePreservingMap Ψ) (hΦ : IsTracePreservingMap Φ) :
    IsTracePreservingMap (Ψ ∘ₗ Φ) :=
  fun A ↦ by rw [LinearMap.comp_apply, hΨ, hΦ]

/-- Affine/convex combinations of trace-preserving maps are trace-preserving. -/
theorem IsTracePreservingMap.convex {n m : Type*} [Fintype n] [Fintype m]
    {Φ₁ Φ₂ : Matrix n n ℂ →ₗ[ℂ] Matrix m m ℂ} (h₁ : IsTracePreservingMap Φ₁)
    (h₂ : IsTracePreservingMap Φ₂) {a b : ℝ} (hab : a + b = 1) :
    IsTracePreservingMap (a • Φ₁ + b • Φ₂) := fun A ↦ by
  simp only [LinearMap.add_apply, LinearMap.smul_apply, trace_add, trace_smul, h₁ A, h₂ A,
    Complex.real_smul]; rw [← add_mul, ← Complex.ofReal_add, hab, Complex.ofReal_one, one_mul]

/-- Conjugation by an isometry (`Uᴴ * U = 1`) is trace-preserving. -/
theorem IsTracePreservingMap.unitaryChannel_of_conjTranspose_mul_self {m n : Type*} [Fintype m]
    [Fintype n] [DecidableEq n] {U : Matrix m n ℂ} (hU : Uᴴ * U = 1) :
    IsTracePreservingMap (unitaryChannel U) :=
  fun A ↦ by rw [unitaryChannel_apply, trace_conj_of_conjTranspose_mul_self hU A]

/-- Conjugation by a unitary matrix is trace-preserving. -/
theorem IsTracePreservingMap.unitaryChannel_of_mem_unitaryGroup {n : Type*} [Fintype n]
    [DecidableEq n] {U : Matrix n n ℂ} (hU : U ∈ Matrix.unitaryGroup n ℂ) :
    IsTracePreservingMap (unitaryChannel U) :=
  IsTracePreservingMap.unitaryChannel_of_conjTranspose_mul_self
    (by simpa [star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp hU)

end LinearMapsAndAdjoint

/-! ### 3. Tensor Amplification, Choi–Kraus Equivalence, and Partial-Trace Maps -/

section CompletelyPositive

/-- `Matrix.idTensorMap` distributes over addition of linear maps. -/
@[simp] theorem idTensorMap_add {𝕜 k n m : Type*} [RCLike 𝕜]
    (Φ₁ Φ₂ : Matrix n n 𝕜 →ₗ[𝕜] Matrix m m 𝕜) :
    idTensorMap k (Φ₁ + Φ₂) = idTensorMap k Φ₁ + idTensorMap k Φ₂ := by
  ext1 M; ext p q; rfl

/-- `Matrix.idTensorMap` commutes with scalar multiplication. -/
@[simp] theorem idTensorMap_smul {S 𝕜 k n m : Type*} [RCLike 𝕜] [Semiring S] [Module S 𝕜]
    [SMulCommClass 𝕜 S 𝕜] (c : S)
    (Φ : Matrix n n 𝕜 →ₗ[𝕜] Matrix m m 𝕜) :
    idTensorMap k (c • Φ) = c • idTensorMap k Φ := by
  ext1 M; ext p q; rfl

private def toCStarLinearMap {n m : Type*} (Φ : Matrix n n ℂ →ₗ[ℂ] Matrix m m ℂ) :
    CStarMatrix n n ℂ →ₗ[ℂ] CStarMatrix m m ℂ :=
  (CStarMatrix.ofMatrixₗ.toLinearMap ∘ₗ Φ) ∘ₗ CStarMatrix.ofMatrixₗ.symm.toLinearMap

private lemma cstar_choiMatrix_nonneg_iff {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m]
    (Φ : Matrix n n ℂ →ₗ[ℂ] Matrix m m ℂ) :
    0 ≤ CStarMatrix.choiMatrix (toCStarLinearMap Φ) ↔ (choiMatrix Φ).PosSemidef := by
  rw [← CStarMatrix.blockNonUnitalStarAlgEquiv_nonneg_iff, CStarMatrix.nonneg_iff_posSemidef]
  have heq : CStarMatrix.ofMatrix.symm
      (CStarMatrix.blockNonUnitalStarAlgEquiv (CStarMatrix.choiMatrix (toCStarLinearMap Φ))) =
      choiMatrix Φ := by
    ext ⟨i, u⟩ ⟨j, v⟩
    simp [toCStarLinearMap, CStarMatrix.blockNonUnitalStarAlgEquiv_apply,
      CStarMatrix.choiMatrix_apply, CStarMatrix.stdBasis_def, choiMatrix_apply]
  rw [heq]

private lemma isCompletelyPositiveMap_iff_isCompletelyPos {n m : Type*}
    (Φ : Matrix n n ℂ →ₗ[ℂ] Matrix m m ℂ) :
    IsCompletelyPositiveMap Φ ↔ IsCompletelyPos (⇑Φ) := by
  rw [isCompletelyPositiveMap_iff, isCompletelyPos_iff]
  refine forall_congr' fun k ↦ ?_
  rw [isKPositive_iff]
  refine ⟨fun h A hA ↦ ?_, fun h {A} hA ↦ ?_⟩
  · have heq : blockAmp (⇑Φ) (Fin k) A = idTensorMap (Fin k) Φ A := by
      ext ⟨a, i⟩ ⟨b, j⟩; simp [blockAmp_apply, idTensorMap_apply]; rfl
    rw [heq]; exact h hA
  · have heq : idTensorMap (Fin k) Φ A = blockAmp (⇑Φ) (Fin k) A := by
      ext ⟨a, i⟩ ⟨b, j⟩; simp [blockAmp_apply, idTensorMap_apply]; rfl
    rw [heq]; exact h A hA

/-- **Choi's Theorem**: `Φ : Matrix n n ℂ →ₗ[ℂ] Matrix m m ℂ` is completely positive iff
`choiMatrix Φ` is positive semidefinite. -/
theorem isCompletelyPositiveMap_iff_choiMatrix_posSemidef {n m : Type*} [Finite n] [DecidableEq n]
    [Finite m] (Φ : Matrix n n ℂ →ₗ[ℂ] Matrix m m ℂ) :
    IsCompletelyPositiveMap Φ ↔ (choiMatrix Φ).PosSemidef := by
  rw [isCompletelyPositiveMap_iff_isCompletelyPos,
    PaperLib.Matrix.isCompletelyPos_iff_choiMatrix_posSemidef]

/-- Every finite Kraus sum `X ↦ ∑ s, K s * X * (K s)ᴴ` is completely positive. -/
theorem IsCompletelyPositiveMap.of_kraus {ι n m : Type*} [Fintype ι] [Fintype n]
    {Φ : Matrix n n ℂ →ₗ[ℂ] Matrix m m ℂ} (K : ι → Matrix m n ℂ)
    (hΦ : ∀ X, Φ X = ∑ s, K s * X * (K s)ᴴ) : IsCompletelyPositiveMap Φ := by
  intro k M hM; let W : ι → Matrix (Fin k × m) (Fin k × n) ℂ :=
    fun s p q ↦ if p.1 = q.1 then K s p.2 q.2 else 0
  have heq : idTensorMap (Fin k) Φ M = ∑ s : ι, W s * M * (W s)ᴴ := by
    ext ⟨a, i⟩ ⟨b, j⟩; simp only [idTensorMap_apply, hΦ, Matrix.sum_apply]
    refine Finset.sum_congr rfl fun s _ ↦ ?_; symm; rw [Matrix.mul_apply, Fintype.sum_prod_type]
    have hR : ∀ r : Fin k, r ≠ b →
        ∑ x : n, (W s * M) (a, i) (r, x) * (W s)ᴴ (r, x) (b, j) = 0 := fun r hr ↦
      Finset.sum_eq_zero fun x _ ↦ by rw [conjTranspose_apply]; simp [W, Ne.symm hr]
    rw [Finset.sum_eq_single b (fun r _ hr ↦ hR r hr) (fun hb ↦ absurd (Finset.mem_univ b) hb)]
    simp only [Matrix.mul_apply, Fintype.sum_prod_type, conjTranspose_apply, submatrix_apply]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    have hL : ∀ r : Fin k, r ≠ a → ∑ c : n, W s (a, i) (r, c) * M (r, c) (b, x) = 0 :=
      fun r hr ↦ Finset.sum_eq_zero fun c _ ↦ by simp [W, Ne.symm hr]
    rw [Finset.sum_eq_single a (fun r _ hr ↦ hL r hr) (fun ha ↦ absurd (Finset.mem_univ a) ha)]
    simp [W]
  rw [heq]; exact posSemidef_sum _ fun s _ ↦ hM.mul_mul_conjTranspose_same (W s)

/-- **Kraus Representation Theorem**: `Φ : Matrix n n ℂ →ₗ[ℂ] Matrix m m ℂ` is completely positive
iff it admits a Kraus representation `Φ X = ∑ s, K s * X * (K s)ᴴ` indexed by `n × m`. -/
theorem isCompletelyPositiveMap_iff_exists_kraus_sum {n m : Type*} [Fintype n] [Fintype m]
    (Φ : Matrix n n ℂ →ₗ[ℂ] Matrix m m ℂ) : IsCompletelyPositiveMap Φ ↔
      ∃ K : (n × m) → Matrix m n ℂ, ∀ X, Φ X = ∑ s : n × m, K s * X * (K s)ᴴ := by
  classical
  rw [isCompletelyPositiveMap_iff_choiMatrix_posSemidef, ← cstar_choiMatrix_nonneg_iff,
    CStarMatrix.choiMatrix_nonneg_iff_exists_kraus]
  constructor
  · rintro ⟨K', hK'⟩; refine ⟨fun s ↦ (CStarMatrix.ofMatrix.symm (K' s))ᴴ, fun X ↦ ?_⟩
    simp_rw [conjTranspose_conjTranspose]; exact hK' (CStarMatrix.ofMatrix X)
  · rintro ⟨K, hK⟩; refine ⟨fun s ↦ CStarMatrix.ofMatrix (K s)ᴴ, fun X ↦ ?_⟩
    have hconj : ∀ s, (CStarMatrix.ofMatrix (K s)ᴴ).conjTranspose = CStarMatrix.ofMatrix (K s) :=
      fun s ↦ by ext i j; simp
    simp_rw [hconj]; exact hK (CStarMatrix.ofMatrix.symm X)

/-- The identity linear map is completely positive. -/
theorem IsCompletelyPositiveMap.id {𝕜 n : Type*} [RCLike 𝕜] :
    IsCompletelyPositiveMap (LinearMap.id : Matrix n n 𝕜 →ₗ[𝕜] Matrix n n 𝕜) :=
  fun _ _ hM ↦ by simpa only [idTensorMap_id, LinearMap.id_apply] using hM

/-- Composition of completely positive maps is completely positive. -/
theorem IsCompletelyPositiveMap.comp {𝕜 l m n : Type*} [RCLike 𝕜]
    {Ψ : Matrix m m 𝕜 →ₗ[𝕜] Matrix l l 𝕜} {Φ : Matrix n n 𝕜 →ₗ[𝕜] Matrix m m 𝕜}
    (hΨ : IsCompletelyPositiveMap Ψ) (hΦ : IsCompletelyPositiveMap Φ) :
    IsCompletelyPositiveMap (Ψ ∘ₗ Φ) :=
  fun k _ hM ↦ by rw [idTensorMap_comp, LinearMap.comp_apply]; exact hΨ k (hΦ k hM)

/-- Sum of two completely positive maps is completely positive. -/
theorem IsCompletelyPositiveMap.add {𝕜 n m : Type*} [RCLike 𝕜]
    {Φ₁ Φ₂ : Matrix n n 𝕜 →ₗ[𝕜] Matrix m m 𝕜} (h₁ : IsCompletelyPositiveMap Φ₁)
    (h₂ : IsCompletelyPositiveMap Φ₂) : IsCompletelyPositiveMap (Φ₁ + Φ₂) :=
  fun k _ hM ↦ by
    rw [idTensorMap_add, LinearMap.add_apply]; exact (h₁ k hM).add (h₂ k hM)

/-- Scaling a completely positive map by a nonnegative real preserves complete positivity. -/
theorem IsCompletelyPositiveMap.smul {𝕜 n m : Type*} [RCLike 𝕜] {c : ℝ} (hc : 0 ≤ c)
    {Φ : Matrix n n 𝕜 →ₗ[𝕜] Matrix m m 𝕜} (hΦ : IsCompletelyPositiveMap Φ) :
    IsCompletelyPositiveMap (c • Φ) :=
  fun k _ hM ↦ by
    rw [idTensorMap_smul, LinearMap.smul_apply]; exact (hΦ k hM).smul hc

/-- Finite sum of completely positive maps is completely positive. -/
theorem IsCompletelyPositiveMap.sum {ι 𝕜 n m : Type*} [RCLike 𝕜] {s : Finset ι}
    {Φ : ι → Matrix n n 𝕜 →ₗ[𝕜] Matrix m m 𝕜}
    (hΦ : ∀ i ∈ s, IsCompletelyPositiveMap (Φ i)) :
    IsCompletelyPositiveMap (∑ i ∈ s, Φ i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      intro k M _
      have hz : idTensorMap (Fin k) (0 : Matrix n n 𝕜 →ₗ[𝕜] Matrix m m 𝕜) M = 0 := by ext; simp
      simpa [hz] using Matrix.PosSemidef.zero
  | insert i s hi ih =>
      rw [Finset.sum_insert hi]
      exact (hΦ i (Finset.mem_insert_self i s)).add
        (ih fun j hj ↦ hΦ j (Finset.mem_insert_of_mem hj))

/-- Every conjugation map `unitaryChannel U` is completely positive. -/
theorem IsCompletelyPositiveMap.unitaryChannel {m n : Type*} [Fintype n]
    (U : Matrix m n ℂ) : IsCompletelyPositiveMap (unitaryChannel U) :=
  IsCompletelyPositiveMap.of_kraus (fun _ : Unit ↦ U) fun X ↦ by simp

/-- Complete positivity is preserved by taking the Hilbert–Schmidt adjoint `adjointMap`. -/
theorem IsCompletelyPositiveMap.adjointMap {n m : Type*} [Finite n] [DecidableEq n] [Fintype m]
    {Φ : Matrix n n ℂ →ₗ[ℂ] Matrix m m ℂ} (hΦ : IsCompletelyPositiveMap Φ) :
    IsCompletelyPositiveMap (adjointMap Φ) := by
  have := Fintype.ofFinite n
  obtain ⟨K, hK⟩ := (isCompletelyPositiveMap_iff_exists_kraus_sum Φ).mp hΦ
  refine IsCompletelyPositiveMap.of_kraus (fun s ↦ (K s)ᴴ) fun B ↦
    Matrix.ext_iff_trace_mul_left.mpr fun A ↦ ?_
  rw [trace_adjointMap_mul, hK A, Matrix.sum_mul, trace_sum]
  simp only [Matrix.mul_sum, trace_sum, conjTranspose_conjTranspose]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [trace_mul_comm (K s * A * (K s)ᴴ) B]; simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc B (K s), trace_mul_comm (B * K s)]; simp only [Matrix.mul_assoc]

/-- The partial trace over the second subsystem as a `ℂ`-linear map. -/
def partialTraceRightLinearMap (m n : Type*) [Fintype n] :
    Matrix (m × n) (m × n) ℂ →ₗ[ℂ] Matrix m m ℂ where
  toFun := Matrix.partialTraceRight; map_add' := Matrix.partialTraceRight_add
  map_smul' c Y := Matrix.partialTraceRight_smul c Y

/-- Definitional expansion of `Matrix.partialTraceRightLinearMap`. -/
theorem partialTraceRightLinearMap_def (m n : Type*) [Fintype n] :
    ⇑(partialTraceRightLinearMap m n) = Matrix.partialTraceRight := by rfl

/-- Evaluating `partialTraceRightLinearMap m n` on `Y`. -/
@[simp, grind =] theorem partialTraceRightLinearMap_apply {m n : Type*} [Fintype n]
    (Y : Matrix (m × n) (m × n) ℂ) :
    partialTraceRightLinearMap m n Y = Y.partialTraceRight := by rfl

/-- The partial trace over the first subsystem as a `ℂ`-linear map. -/
def partialTraceLeftLinearMap (m n : Type*) [Fintype m] :
    Matrix (m × n) (m × n) ℂ →ₗ[ℂ] Matrix n n ℂ where
  toFun := Matrix.partialTraceLeft; map_add' := Matrix.partialTraceLeft_add
  map_smul' c Y := Matrix.partialTraceLeft_smul c Y

/-- Definitional expansion of `Matrix.partialTraceLeftLinearMap`. -/
theorem partialTraceLeftLinearMap_def (m n : Type*) [Fintype m] :
    ⇑(partialTraceLeftLinearMap m n) = Matrix.partialTraceLeft := by rfl

/-- Evaluating `partialTraceLeftLinearMap m n` on `Y`. -/
@[simp, grind =] theorem partialTraceLeftLinearMap_apply {m n : Type*} [Fintype m]
    (Y : Matrix (m × n) (m × n) ℂ) : partialTraceLeftLinearMap m n Y = Y.partialTraceLeft := by rfl

/-- Partial trace over the second factor is completely positive. -/
theorem IsCompletelyPositiveMap.partialTraceRight (m n : Type*) [Fintype n] :
    IsCompletelyPositiveMap (partialTraceRightLinearMap m n) := by
  intro k M hM; let e : (Fin k × m) × n ≃ Fin k × (m × n) := Equiv.prodAssoc (Fin k) m n
  have heq : idTensorMap (Fin k) (partialTraceRightLinearMap m n) M =
      (M.submatrix e e).partialTraceRight := by
    ext ⟨a, i⟩ ⟨b, j⟩; simp [idTensorMap_apply, Matrix.partialTraceRight_apply, e]
  rw [heq]; exact (hM.submatrix e).partialTraceRight

/-- Partial trace over the first factor is completely positive. -/
theorem IsCompletelyPositiveMap.partialTraceLeft (m n : Type*) [Fintype m] :
    IsCompletelyPositiveMap (partialTraceLeftLinearMap m n) := by
  intro k M hM; let e : m × (Fin k × n) ≃ Fin k × (m × n) :=
    ((Equiv.prodAssoc m (Fin k) n).symm.trans
      (Equiv.prodCongrLeft fun _ ↦ Equiv.prodComm m (Fin k))).trans (Equiv.prodAssoc (Fin k) m n)
  have heq : idTensorMap (Fin k) (partialTraceLeftLinearMap m n) M =
      (M.submatrix e e).partialTraceLeft := by
    ext ⟨a, i⟩ ⟨b, j⟩; simp [idTensorMap_apply, Matrix.partialTraceLeft_apply, e]
  rw [heq]; exact (hM.submatrix e).partialTraceLeft

end CompletelyPositive

/-! ### 4. Quantum Channels, Quantum Instruments, Depolarizing Maps, and Noisy Meters -/

section ChannelsAndInstruments

/-- `Φ` is a quantum channel iff it is CP and maps density matrices to trace `1`. -/
theorem isQuantumChannel_iff_trace_eq_one_on_states {n m : Type*} [Fintype n] [Fintype m]
    (Φ : Matrix n n ℂ →ₗ[ℂ] Matrix m m ℂ) : IsQuantumChannel Φ ↔
      IsCompletelyPositiveMap Φ ∧ ∀ ρ : Matrix n n ℂ, ρ.IsDensityMatrix → (Φ ρ).trace = 1 := by
  rw [isQuantumChannel_iff, isTracePreservingMap_iff_forall_isDensityMatrix]

/-- `Φ` is a quantum channel iff it is CP and preserves density matrices. -/
theorem isQuantumChannel_iff_maps_isDensityMatrix {n m : Type*} [Fintype n] [Fintype m]
    (Φ : Matrix n n ℂ →ₗ[ℂ] Matrix m m ℂ) : IsQuantumChannel Φ ↔ IsCompletelyPositiveMap Φ ∧
      ∀ ρ : Matrix n n ℂ, ρ.IsDensityMatrix → (Φ ρ).IsDensityMatrix := by
  rw [isQuantumChannel_iff_trace_eq_one_on_states]
  exact ⟨fun ⟨hcp, htr⟩ ↦ ⟨hcp, fun ρ hρ ↦ isDensityMatrix_iff.mpr
    ⟨hcp.isPositiveMap hρ.posSemidef, htr ρ hρ⟩⟩,
    fun ⟨hcp, hst⟩ ↦ ⟨hcp, fun ρ hρ ↦ (hst ρ hρ).trace⟩⟩

/-- The set of quantum channels is convex over `ℝ`. -/
theorem convex_setOf_isQuantumChannel {n m : Type*} [Fintype n] [Fintype m] :
    Convex ℝ {Φ : Matrix n n ℂ →ₗ[ℂ] Matrix m m ℂ | IsQuantumChannel Φ} :=
  fun _ h₁ _ h₂ _ _ ha hb hab ↦ ⟨(h₁.isCompletelyPositiveMap.smul ha).add
    (h₂.isCompletelyPositiveMap.smul hb),
    h₁.isTracePreservingMap.convex h₂.isTracePreservingMap hab⟩

/-- Convex combinations of quantum channels are quantum channels. -/
theorem IsQuantumChannel.convex {n m : Type*} [Fintype n] [Fintype m]
    {Φ₁ Φ₂ : Matrix n n ℂ →ₗ[ℂ] Matrix m m ℂ} (h₁ : IsQuantumChannel Φ₁)
    (h₂ : IsQuantumChannel Φ₂) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    IsQuantumChannel (a • Φ₁ + b • Φ₂) := convex_setOf_isQuantumChannel h₁ h₂ ha hb hab

/-- Partial trace over the second factor is trace-preserving. -/
theorem isTracePreservingMap_partialTraceRightLinearMap (m n : Type*) [Fintype m] [Fintype n] :
    IsTracePreservingMap (partialTraceRightLinearMap m n) :=
  fun Y ↦ by simp [partialTraceRightLinearMap_apply]

/-- Partial trace over the second factor is a quantum channel. -/
theorem isQuantumChannel_partialTraceRightLinearMap (m n : Type*) [Fintype m] [Fintype n] :
    IsQuantumChannel (partialTraceRightLinearMap m n) :=
  ⟨IsCompletelyPositiveMap.partialTraceRight m n,
    isTracePreservingMap_partialTraceRightLinearMap m n⟩

/-- Partial trace over the first factor is trace-preserving. -/
theorem isTracePreservingMap_partialTraceLeftLinearMap (m n : Type*) [Fintype m] [Fintype n] :
    IsTracePreservingMap (partialTraceLeftLinearMap m n) :=
  fun Y ↦ by simp [partialTraceLeftLinearMap_apply]

/-- Partial trace over the first factor is a quantum channel. -/
theorem isQuantumChannel_partialTraceLeftLinearMap (m n : Type*) [Fintype m] [Fintype n] :
    IsQuantumChannel (partialTraceLeftLinearMap m n) :=
  ⟨IsCompletelyPositiveMap.partialTraceLeft m n,
    isTracePreservingMap_partialTraceLeftLinearMap m n⟩

/-- A finite-outcome **quantum instrument** is a family of completely positive maps
`J : X → (Matrix n n ℂ →ₗ[ℂ] Matrix m m ℂ)` whose sum is trace-preserving. -/
def IsQuantumInstrument {X n m : Type*} [Fintype X] [Fintype n] [Fintype m]
    (J : X → (Matrix n n ℂ →ₗ[ℂ] Matrix m m ℂ)) : Prop :=
  (∀ x, IsCompletelyPositiveMap (J x)) ∧ IsTracePreservingMap (∑ x, J x)

/-- Definitional expansion of `Matrix.IsQuantumInstrument`. -/
theorem isQuantumInstrument_def {X n m : Type*} [Fintype X] [Fintype n] [Fintype m]
    (J : X → (Matrix n n ℂ →ₗ[ℂ] Matrix m m ℂ)) : IsQuantumInstrument J =
      ((∀ x, IsCompletelyPositiveMap (J x)) ∧ IsTracePreservingMap (∑ x, J x)) := by rfl

/-- Characterization of `Matrix.IsQuantumInstrument`. -/
theorem isQuantumInstrument_iff {X n m : Type*} [Fintype X] [Fintype n] [Fintype m]
    (J : X → (Matrix n n ℂ →ₗ[ℂ] Matrix m m ℂ)) : IsQuantumInstrument J ↔
      (∀ x, IsCompletelyPositiveMap (J x)) ∧ IsTracePreservingMap (∑ x, J x) := by rfl

/-- Each branch `J x` of a quantum instrument is completely positive. -/
theorem IsQuantumInstrument.isCompletelyPositiveMap {X n m : Type*} [Fintype X] [Fintype n]
    [Fintype m] {J : X → (Matrix n n ℂ →ₗ[ℂ] Matrix m m ℂ)} (hJ : IsQuantumInstrument J)
    (x : X) : IsCompletelyPositiveMap (J x) := hJ.1 x

/-- The total map `∑ x, J x` of a quantum instrument is trace-preserving. -/
theorem IsQuantumInstrument.sum_isTracePreserving {X n m : Type*} [Fintype X] [Fintype n]
    [Fintype m] {J : X → (Matrix n n ℂ →ₗ[ℂ] Matrix m m ℂ)} (hJ : IsQuantumInstrument J) :
    IsTracePreservingMap (∑ x, J x) := hJ.2

/-- The total map `∑ x, J x` of a quantum instrument is a quantum channel. -/
theorem IsQuantumInstrument.sum_isQuantumChannel {X n m : Type*} [Fintype X] [Fintype n]
    [Fintype m] {J : X → (Matrix n n ℂ →ₗ[ℂ] Matrix m m ℂ)} (hJ : IsQuantumInstrument J) :
    IsQuantumChannel (∑ x, J x) :=
  ⟨IsCompletelyPositiveMap.sum fun x _ ↦ hJ.isCompletelyPositiveMap x, hJ.sum_isTracePreserving⟩

/-- The induced POVM `x ↦ adjointMap (J x) 1` of a quantum instrument `J`. -/
theorem IsQuantumInstrument.meter {X n m : Type*} [Fintype X] [Fintype n] [Fintype m]
    [DecidableEq n] [DecidableEq m] {J : X → (Matrix n n ℂ →ₗ[ℂ] Matrix m m ℂ)}
    (hJ : IsQuantumInstrument J) : IsPOVM (fun x ↦ adjointMap (J x) 1) := by
  refine ⟨fun x ↦ (hJ.isCompletelyPositiveMap x).adjointMap.isPositiveMap Matrix.PosSemidef.one, ?_⟩
  have h1 : adjointMap (∑ x : X, J x) 1 = 1 :=
    (isTracePreservingMap_iff_adjointMap_one (∑ x : X, J x)).mp hJ.sum_isTracePreserving
  simpa only [adjointMap_sum, LinearMap.sum_apply] using h1

/-- The set of quantum instruments with outcome set `X` is convex over `ℝ`. -/
theorem convex_setOf_isQuantumInstrument {X n m : Type*} [Fintype X] [Fintype n] [Fintype m] :
    Convex ℝ {J : X → (Matrix n n ℂ →ₗ[ℂ] Matrix m m ℂ) | IsQuantumInstrument J} := by
  intro J₁ h₁ J₂ h₂ a b ha hb hab
  refine ⟨fun x ↦ ((h₁.isCompletelyPositiveMap x).smul ha).add
    ((h₂.isCompletelyPositiveMap x).smul hb), ?_⟩
  have hsum : (∑ x : X, (a • J₁ + b • J₂) x) = a • (∑ x : X, J₁ x) + b • (∑ x : X, J₂ x) := by
    simp only [Pi.add_apply, Pi.smul_apply, Finset.sum_add_distrib, ← Finset.smul_sum]
  rw [hsum]; exact h₁.sum_isTracePreserving.convex h₂.sum_isTracePreserving hab

/-- Convex combinations of quantum instruments are quantum instruments. -/
theorem IsQuantumInstrument.convex {X n m : Type*} [Fintype X] [Fintype n] [Fintype m]
    {J₁ J₂ : X → (Matrix n n ℂ →ₗ[ℂ] Matrix m m ℂ)} (h₁ : IsQuantumInstrument J₁)
    (h₂ : IsQuantumInstrument J₂) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    IsQuantumInstrument (a • J₁ + b • J₂) := convex_setOf_isQuantumInstrument h₁ h₂ ha hb hab

end ChannelsAndInstruments

section DepolarizingAndNoisy

private lemma ofReal_smul_matrix {n m : Type*} (t : ℝ) (A : Matrix n m ℂ) :
    (t : ℂ) • A = t • A := by ext i j; simp [Complex.real_smul]

/-- The **depolarizing linear map** `A ↦ r • A + ((1 - r) / d) • (A.trace • 1)`. -/
def depolarizingMap (n : Type*) [Fintype n] [DecidableEq n] (r : ℝ) :
    Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ where
  toFun A := (r : ℂ) • A + (((1 - r) / (Fintype.card n : ℝ) : ℝ) : ℂ) • (A.trace • 1)
  map_add' A B := by simp only [trace_add, add_smul, smul_add]; abel
  map_smul' c A := by
    simp only [trace_smul, smul_eq_mul, RingHom.id_apply, smul_add]; congr 1
    · exact smul_comm (r : ℂ) c A
    · rw [smul_smul, smul_smul, smul_smul]; congr 1; ring

/-- Definitional expansion of `Matrix.depolarizingMap`. -/
theorem depolarizingMap_def (n : Type*) [Fintype n] [DecidableEq n] (r : ℝ) :
    ⇑(depolarizingMap n r) =
      fun A ↦ (r : ℂ) • A + (((1 - r) / (Fintype.card n : ℝ) : ℝ) : ℂ) • (A.trace • 1) := by rfl

/-- Evaluating `depolarizingMap n r` on `A`. -/
@[simp, grind =] theorem depolarizingMap_apply {n : Type*} [Fintype n] [DecidableEq n] (r : ℝ)
    (A : Matrix n n ℂ) : depolarizingMap n r A =
      (r : ℂ) • A + (((1 - r) / (Fintype.card n : ℝ) : ℝ) : ℂ) • (A.trace • 1) := by rfl

/-- `depolarizingMap n r` preserves trace. -/
theorem trace_depolarizingMap {n : Type*} [Fintype n] [DecidableEq n] (r : ℝ)
    (A : Matrix n n ℂ) : (depolarizingMap n r A).trace = A.trace := by
  rcases isEmpty_or_nonempty n with hn | hn
  · simp [Matrix.trace]
  · have hd : (Fintype.card n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    simp only [depolarizingMap_apply, trace_add, trace_smul, trace_one, smul_eq_mul]
    have hr : r + (1 - r) / (Fintype.card n : ℝ) * (Fintype.card n : ℝ) = 1 := by
      field_simp [hd]; ring
    have hcoeff : ((r : ℂ) + (((1 - r) / (Fintype.card n : ℝ) : ℝ) : ℂ) * (Fintype.card n : ℂ)) =
        1 := by exact_mod_cast hr
    calc (r : ℂ) * A.trace +
          (((1 - r) / (Fintype.card n : ℝ) : ℝ) : ℂ) * (A.trace * (Fintype.card n : ℂ))
        = ((r : ℂ) + (((1 - r) / (Fintype.card n : ℝ) : ℝ) : ℂ) * (Fintype.card n : ℂ)) *
            A.trace := by ring
      _ = A.trace := by rw [hcoeff, one_mul]

/-- Every depolarizing map is trace-preserving. -/
theorem isTracePreservingMap_depolarizingMap (n : Type*) [Fintype n] [DecidableEq n] (r : ℝ) :
    IsTracePreservingMap (depolarizingMap n r) := trace_depolarizingMap r

/-- Every depolarizing map is self-adjoint with respect to `adjointMap`. -/
@[simp] theorem adjointMap_depolarizingMap (n : Type*) [Fintype n] [DecidableEq n] (r : ℝ) :
    adjointMap (depolarizingMap n r) = depolarizingMap n r := by
  symm; refine adjointMap_unique fun A B ↦ ?_
  simp only [depolarizingMap_apply, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul,
    Matrix.smul_mul, Matrix.mul_one, Matrix.one_mul, trace_add, trace_smul, smul_eq_mul]; ring

/-- At visibility `r = 1`, `depolarizingMap n 1` is the identity map. -/
@[simp] theorem depolarizingMap_one (n : Type*) [Fintype n] [DecidableEq n] :
    depolarizingMap n 1 = LinearMap.id := by ext A i j; simp

private lemma real_div_nonneg_of_complex_nonneg {a b : ℝ} (hb : 0 < b)
    (h : (0 : ℂ) ≤ ((a / b : ℝ) : ℂ)) : 0 ≤ a := by
  have h1 : 0 ≤ a / b := by simpa [Complex.nonneg_iff] using h
  exact (div_nonneg_iff.mp h1).resolve_right (fun ⟨_, hle⟩ ↦ not_lt_of_ge hle hb) |>.1

private lemma dotProduct_star_self_of_norm_eq_one {ι : Type*} [Fintype ι]
    {v : EuclideanSpace ℂ ι} (hv : ‖v‖ = 1) : star ⇑v ⬝ᵥ ⇑v = 1 := by
  rw [← trace_vecMulVec]
  simpa [dotProduct_comm, ketBraProj_def] using trace_ketBraProj_of_norm_eq_one hv

private lemma linear_lower_bound_of_div_nonneg {d k r : ℝ} (hd : 0 < d) (hk : 0 < k)
    (h : (0 : ℂ) ≤ (((1 + k * r) / d : ℝ) : ℂ)) : -(1 / k) ≤ r := by
  have hnum : 0 ≤ 1 + k * r := real_div_nonneg_of_complex_nonneg hd h
  rw [one_div, neg_le_iff_add_nonneg]
  calc 0 ≤ (1 + k * r) / k := div_nonneg hnum hk.le
    _ = r + k⁻¹ := by field_simp [hk.ne']; ring

private lemma choiMatrix_depolarizingMap_eq {n : Type*} [Fintype n] [DecidableEq n]
    (hcard : 0 < Fintype.card n) (r : ℝ) :
    let d : ℝ := Fintype.card n
    let ω : EuclideanSpace ℂ (n × n) :=
      ((Real.sqrt d)⁻¹ : ℂ) • WithLp.toLp 2 (fun p : n × n ↦ if p.1 = p.2 then (1 : ℂ) else 0)
    let P : Matrix (n × n) (n × n) ℂ := ketBraProj ω
    choiMatrix (depolarizingMap n r) =
      ((1 + (d ^ 2 - 1) * r) / d : ℝ) • P + ((1 - r) / d : ℝ) • (1 - P) := by
  intro d ω P; have hd_pos : 0 < d := Nat.cast_pos.mpr hcard; have hd_ne : d ≠ 0 := hd_pos.ne'
  have hsqrt_sq : ((Real.sqrt d : ℝ) : ℂ)⁻¹ * ((Real.sqrt d : ℝ) : ℂ)⁻¹ = ((d⁻¹ : ℝ) : ℂ) :=
    mod_cast (by rw [← mul_inv, Real.mul_self_sqrt hd_pos.le] :
      (Real.sqrt d)⁻¹ * (Real.sqrt d)⁻¹ = d⁻¹)
  have hP_entry (p q : n × n) :
      P p q = if p.1 = p.2 ∧ q.1 = q.2 then ((d⁻¹ : ℝ) : ℂ) else 0 := by
    simp only [P, ω, ketBraProj_apply, PiLp.smul_apply, smul_eq_mul, star_mul', Complex.star_def]
    by_cases hp : p.1 = p.2 <;> by_cases hq : q.1 = q.2 <;> simp [hp, hq, hsqrt_sq]
  have hcinv : (Fintype.card n : ℂ) * (Fintype.card n : ℂ)⁻¹ = 1 :=
    mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hcard.ne')
  have hraw : choiMatrix (depolarizingMap n r) =
      (r : ℂ) • ((d : ℂ) • P) + (((1 - r) / d : ℝ) : ℂ) • (1 : Matrix (n × n) (n × n) ℂ) := by
    ext ⟨i, a⟩ ⟨j, b⟩; simp only [choiMatrix_apply, depolarizingMap_apply, Matrix.add_apply,
      Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, Matrix.single_apply, hP_entry]
    have htr : (Matrix.single i j (1 : ℂ)).trace = if i = j then 1 else 0 := by
      by_cases h : i = j <;> simp [h]
    rw [htr]; by_cases hia : i = a <;> by_cases hjb : j = b <;> by_cases hij : i = j <;>
      by_cases hab : a = b <;> simp_all [d]
  rw [hraw, smul_smul, ← Complex.ofReal_mul]
  have h1P : (1 : Matrix (n × n) (n × n) ℂ) = P + (1 - P) := by abel
  conv_lhs => rw [h1P]
  calc ((r * d : ℝ) : ℂ) • P + (((1 - r) / d : ℝ) : ℂ) • (P + (1 - P))
      = (((1 + (d ^ 2 - 1) * r) / d : ℝ) : ℂ) • P + (((1 - r) / d : ℝ) : ℂ) • (1 - P) := by
        rw [smul_add, ← add_assoc, ← add_smul]; congr 2
        exact_mod_cast (by field_simp [hd_ne]; ring : r * d + (1 - r) / d =
          (1 + (d ^ 2 - 1) * r) / d)
    _ = ((1 + (d ^ 2 - 1) * r) / d : ℝ) • P + ((1 - r) / d : ℝ) • (1 - P) := by
        rw [ofReal_smul_matrix, ofReal_smul_matrix]

/-- **Choi-matrix characterization of depolarizing maps**: for `2 ≤ Fintype.card n`,
`depolarizingMap n r` is CP iff `-(1 / ((Fintype.card n : ℝ) ^ 2 - 1)) ≤ r ≤ 1`. -/
theorem isCompletelyPositiveMap_depolarizingMap_iff {n : Type*} [Fintype n] [DecidableEq n]
    (hcard : 2 ≤ Fintype.card n) (r : ℝ) : IsCompletelyPositiveMap (depolarizingMap n r) ↔
      -(1 / ((Fintype.card n : ℝ) ^ 2 - 1)) ≤ r ∧ r ≤ 1 := by
  let d : ℝ := Fintype.card n; have hd2 : 2 ≤ d := by dsimp only [d]; exact_mod_cast hcard
  have hd_pos : 0 < d := by linarith
  have hd2_sub : 0 < d ^ 2 - 1 := by nlinarith
  have hcard_pos : 0 < Fintype.card n := by omega
  let ω : EuclideanSpace ℂ (n × n) :=
    ((Real.sqrt d)⁻¹ : ℂ) • WithLp.toLp 2 (fun p : n × n ↦ if p.1 = p.2 then (1 : ℂ) else 0)
  let P : Matrix (n × n) (n × n) ℂ := ketBraProj ω
  have hω_norm : ‖ω‖ = 1 := by
    have hrow : ∀ x : n, ∑ y : n, ‖if x = y then (1 : ℂ) else 0‖ ^ 2 = (1 : ℝ) := fun x ↦ by
      rw [Finset.sum_eq_single x]
      · simp
      · intro y _ hy; simp [hy.symm]
      · intro hx; exact absurd (Finset.mem_univ x) hx
    have hsum : ∑ p : n × n, ‖if p.1 = p.2 then (1 : ℂ) else 0‖ ^ 2 = d := by
      rw [Fintype.sum_prod_type]; simp [hrow, d]
    have h2 : ‖ω‖ ^ 2 = 1 := by
      simp only [ω, norm_smul, mul_pow, norm_inv, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (Real.sqrt_nonneg d), inv_pow, Real.sq_sqrt hd_pos.le,
        EuclideanSpace.norm_sq_eq]; rw [hsum, inv_mul_cancel₀ hd_pos.ne']
    nlinarith [norm_nonneg ω]
  have hP_psd : P.PosSemidef := posSemidef_ketBraProj ω
  have hP_idem : P * P = P := ketBraProj_mul_self_of_norm_eq_one hω_norm
  have h1P_psd : (1 - P).PosSemidef := by
    have hidem : (1 - P)ᴴ * (1 - P) = 1 - P := by
      rw [conjTranspose_sub, conjTranspose_one, hP_psd.isHermitian.eq]
      simp [sub_mul, mul_sub, hP_idem]
    rw [← hidem]; exact posSemidef_conjTranspose_mul_self _
  have hchoi : choiMatrix (depolarizingMap n r) =
      ((1 + (d ^ 2 - 1) * r) / d : ℝ) • P + ((1 - r) / d : ℝ) • (1 - P) :=
    choiMatrix_depolarizingMap_eq hcard_pos r
  rw [isCompletelyPositiveMap_iff_choiMatrix_posSemidef, hchoi]; constructor
  · intro hpsd; have hω_q := hpsd.dotProduct_mulVec_nonneg ⇑ω
    have hPω : P *ᵥ ⇑ω = ⇑ω := by
      rw [show P = ketBraProj ω from rfl, ketBraProj_mulVec, inner_self_eq_norm_sq_to_K, hω_norm]
      simp
    have h1Pω : (1 - P) *ᵥ ⇑ω = 0 := by rw [sub_mulVec, one_mulVec, hPω, sub_self]
    rw [add_mulVec, smul_mulVec, smul_mulVec, hPω, h1Pω, smul_zero, add_zero, dotProduct_smul,
      Complex.real_smul, dotProduct_star_self_of_norm_eq_one hω_norm, mul_one] at hω_q
    have hnt : Nontrivial n := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
    obtain ⟨i, j, hij⟩ := exists_pair_ne n; have hdiag := hpsd.diag_nonneg (i := (i, j))
    have hPij : P (i, j) (i, j) = 0 := by simp [P, ω, ketBraProj_apply, hij]
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply, Matrix.one_apply,
      Complex.real_smul, hPij] at hdiag
    have hdiag' : (0 : ℂ) ≤ (((1 - r) / d : ℝ) : ℂ) := by simpa using hdiag
    exact ⟨linear_lower_bound_of_div_nonneg hd_pos hd2_sub hω_q,
      by have := real_div_nonneg_of_complex_nonneg hd_pos hdiag'; linarith⟩
  · rintro ⟨hlow, hupp⟩
    have h1 : 0 ≤ (1 + (d ^ 2 - 1) * r) / d := div_nonneg (by
      have : -1 ≤ (d ^ 2 - 1) * r := by
        calc -1 = (d ^ 2 - 1) * -(1 / (d ^ 2 - 1)) := by field_simp [hd2_sub.ne']
          _ ≤ (d ^ 2 - 1) * r := mul_le_mul_of_nonneg_left hlow hd2_sub.le
      linarith) hd_pos.le
    exact (hP_psd.smul h1).add (h1P_psd.smul (div_nonneg (sub_nonneg.mpr hupp) hd_pos.le))

/-- **Channel characterization of depolarizing maps**: for `2 ≤ Fintype.card n`,
`depolarizingMap n r` is a quantum channel iff `-(1 / ((Fintype.card n : ℝ) ^ 2 - 1)) ≤ r ≤ 1`. -/
theorem isQuantumChannel_depolarizingMap_iff {n : Type*} [Fintype n] [DecidableEq n]
    (hcard : 2 ≤ Fintype.card n) (r : ℝ) : IsQuantumChannel (depolarizingMap n r) ↔
      -(1 / ((Fintype.card n : ℝ) ^ 2 - 1)) ≤ r ∧ r ≤ 1 := by
  rw [isQuantumChannel_iff, isCompletelyPositiveMap_depolarizingMap_iff hcard r]
  exact and_iff_left (isTracePreservingMap_depolarizingMap n r)

/-- Uniformly noisy version `r • M x + ((1 - r) / |X|) • 1` of a measurement family `M`. -/
def uniformNoisyMeter {X n : Type*} [Fintype X] [DecidableEq n] (M : X → Matrix n n ℂ) (r : ℝ) :
    X → Matrix n n ℂ :=
  fun x ↦ (r : ℂ) • M x + (((1 - r) / (Fintype.card X : ℝ) : ℝ) : ℂ) • (1 : Matrix n n ℂ)

/-- Definitional expansion of `Matrix.uniformNoisyMeter`. -/
theorem uniformNoisyMeter_def {X n : Type*} [Fintype X] [DecidableEq n] (M : X → Matrix n n ℂ)
    (r : ℝ) : uniformNoisyMeter M r =
      fun x ↦ (r : ℂ) • M x + (((1 - r) / (Fintype.card X : ℝ) : ℝ) : ℂ) • (1 : Matrix n n ℂ) := by
  rfl

/-- Pointwise evaluation of `Matrix.uniformNoisyMeter M r`. -/
@[simp, grind =] theorem uniformNoisyMeter_apply {X n : Type*} [Fintype X] [DecidableEq n]
    (M : X → Matrix n n ℂ) (r : ℝ) (x : X) : uniformNoisyMeter M r x =
      (r : ℂ) • M x + (((1 - r) / (Fintype.card X : ℝ) : ℝ) : ℂ) • (1 : Matrix n n ℂ) := by rfl

private lemma uniformNoisyMeter_sum_eq_one {X n : Type*} [Fintype X] [DecidableEq n]
    {M : X → Matrix n n ℂ} (hsum : ∑ x, M x = 1) (r : ℝ) : ∑ x, uniformNoisyMeter M r x = 1 := by
  rcases isEmpty_or_nonempty X with hX | hX
  · have h01 : (0 : Matrix n n ℂ) = 1 := by simpa [Finset.univ_eq_empty] using hsum
    simp [Finset.univ_eq_empty, h01]
  · have hX_ne : (Fintype.card X : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    simp only [uniformNoisyMeter_apply, Finset.sum_add_distrib, ← Finset.smul_sum, hsum,
      Finset.sum_const, Finset.card_univ]; rw [← Nat.cast_smul_eq_nsmul ℂ, smul_smul, ← add_smul]
    have hcoeff : r + ((1 - r) / (Fintype.card X : ℝ)) * (Fintype.card X : ℝ) = 1 := by
      field_simp [hX_ne]; ring
    rw [show (r : ℂ) + (((1 - r) / (Fintype.card X : ℝ) : ℝ) : ℂ) * (Fintype.card X : ℂ) = 1
      from by exact_mod_cast hcoeff, one_smul]

/-- For `r ∈ [0, 1]`, the uniformly noisy version of any POVM is a POVM. -/
theorem isPOVM_uniformNoisyMeter {X n : Type*} [Fintype X] [DecidableEq n]
    {M : X → Matrix n n ℂ} (hM : IsPOVM M) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    IsPOVM (uniformNoisyMeter M r) := by
  refine ⟨fun x ↦ ?_, uniformNoisyMeter_sum_eq_one hM.sum_eq_one r⟩
  have hc : 0 ≤ (1 - r) / (Fintype.card X : ℝ) :=
    div_nonneg (sub_nonneg.mpr hr1) (Nat.cast_nonneg _)
  rw [uniformNoisyMeter_apply, ofReal_smul_matrix, ofReal_smul_matrix]
  exact ((hM.posSemidef x).smul hr0).add (Matrix.PosSemidef.one.smul hc)

/-- Applying `depolarizingMap n r` to each effect of a sharp POVM gives `uniformNoisyMeter`. -/
theorem uniformNoisyMeter_eq_depolarizingMap_of_sharp {X n : Type*} [Fintype X] [Fintype n]
    [DecidableEq n] {M : X → Matrix n n ℂ} (hM : IsSharpPOVM M) (r : ℝ) (x : X) :
    uniformNoisyMeter M r x = depolarizingMap n r (M x) := by
  simp [uniformNoisyMeter_apply, depolarizingMap_apply, hM.card_eq, hM.trace_eq_one x]

/-- **Sharp-POVM visibility threshold**: for `2 ≤ Fintype.card n` and a sharp POVM `M`,
`uniformNoisyMeter M r` is a POVM iff `-(1 / ((Fintype.card n : ℝ) - 1)) ≤ r ≤ 1`. -/
theorem isPOVM_uniformNoisyMeter_sharp_iff {X n : Type*} [Fintype X] [Fintype n]
    [DecidableEq n] (hcard : 2 ≤ Fintype.card n) {M : X → Matrix n n ℂ} (hM : IsSharpPOVM M)
    (r : ℝ) : IsPOVM (uniformNoisyMeter M r) ↔
      -(1 / ((Fintype.card n : ℝ) - 1)) ≤ r ∧ r ≤ 1 := by
  classical
  obtain ⟨b, hb⟩ := (isSharpPOVM_iff_exists_orthonormalBasis M).mp hM
  let d : ℝ := Fintype.card n; have hd2 : 2 ≤ d := by dsimp only [d]; exact_mod_cast hcard
  have hd_pos : 0 < d := by linarith
  have hd1_pos : 0 < d - 1 := by linarith
  have hdecomp (x : X) : uniformNoisyMeter M r x =
      ((1 + (d - 1) * r) / d : ℝ) • M x + ((1 - r) / d : ℝ) • (1 - M x) := by
    rw [uniformNoisyMeter_apply, hM.card_eq, ofReal_smul_matrix, ofReal_smul_matrix]
    have hcoeff : r + (1 - r) / d = (1 + (d - 1) * r) / d := by field_simp [hd_pos.ne']; ring
    calc (r : ℂ) • M x + (((1 - r) / d : ℝ) : ℂ) • (1 : Matrix n n ℂ)
        = (r : ℂ) • M x + (((1 - r) / d : ℝ) : ℂ) • (M x + (1 - M x)) := by
          rw [add_comm (M x) (1 - M x), sub_add_cancel]
      _ = ((r : ℂ) + (((1 - r) / d : ℝ) : ℂ)) • M x +
            (((1 - r) / d : ℝ) : ℂ) • (1 - M x) := by rw [smul_add, add_smul]; abel
      _ = (((1 + (d - 1) * r) / d : ℝ) : ℂ) • M x + (((1 - r) / d : ℝ) : ℂ) • (1 - M x) := by
          congr 2; exact_mod_cast hcoeff
  constructor
  · intro hU; have hcardX := hM.card_eq
    have hntX : Nontrivial X := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
    obtain ⟨x₀⟩ := hntX.to_nonempty; obtain ⟨y₀, hy₀⟩ := exists_ne x₀
    have hpsd0 := hU.posSemidef x₀; have hbo := orthonormal_iff_ite.mp b.orthonormal
    have hMx_bx : M x₀ *ᵥ ⇑(b x₀) = ⇑(b x₀) := by rw [hb x₀, ketBraProj_mulVec, hbo]; simp
    have hMx_by : M x₀ *ᵥ ⇑(b y₀) = 0 := by rw [hb x₀, ketBraProj_mulVec, hbo]; simp [hy₀.symm]
    have hqx := hpsd0.dotProduct_mulVec_nonneg ⇑(b x₀)
    rw [hdecomp x₀, add_mulVec, smul_mulVec, smul_mulVec, sub_mulVec, one_mulVec, hMx_bx,
      sub_self, smul_zero, add_zero, dotProduct_smul, Complex.real_smul,
      dotProduct_star_self_of_norm_eq_one (b.orthonormal.norm_eq_one x₀), mul_one] at hqx
    have hqy := hpsd0.dotProduct_mulVec_nonneg ⇑(b y₀)
    rw [hdecomp x₀, add_mulVec, smul_mulVec, smul_mulVec, sub_mulVec, one_mulVec, hMx_by,
      smul_zero, zero_add, sub_zero, dotProduct_smul, Complex.real_smul,
      dotProduct_star_self_of_norm_eq_one (b.orthonormal.norm_eq_one y₀), mul_one] at hqy
    exact ⟨linear_lower_bound_of_div_nonneg hd_pos hd1_pos hqx,
      by have := real_div_nonneg_of_complex_nonneg hd_pos hqy; linarith⟩
  · rintro ⟨hlow, hupp⟩
    refine ⟨fun x ↦ ?_, uniformNoisyMeter_sum_eq_one hM.isPOVM.sum_eq_one r⟩
    rw [hdecomp x]
    have h1 : 0 ≤ (1 + (d - 1) * r) / d := div_nonneg (by
      have : -1 ≤ (d - 1) * r := by
        calc -1 = (d - 1) * -(1 / (d - 1)) := by field_simp [hd1_pos.ne']
          _ ≤ (d - 1) * r := mul_le_mul_of_nonneg_left hlow hd1_pos.le
      linarith) hd_pos.le
    have h1M : (1 - M x).PosSemidef := by rw [← Matrix.le_iff]; exact hM.isPOVM.le_one x
    exact ((hM.isPOVM.posSemidef x).smul h1).add
      (h1M.smul (div_nonneg (sub_nonneg.mpr hupp) hd_pos.le))

/-- The **measure-and-prepare** linear map `A ↦ ∑ x, (A * M x).trace • σ x`. -/
def measureAndPrepareMap {X n m : Type*} [Fintype X] [Fintype n] (M : X → Matrix n n ℂ)
    (σ : X → Matrix m m ℂ) : Matrix n n ℂ →ₗ[ℂ] Matrix m m ℂ where
  toFun A := ∑ x, (A * M x).trace • σ x
  map_add' A B := by simp only [Matrix.add_mul, trace_add, add_smul, Finset.sum_add_distrib]
  map_smul' c A := by
    simp only [Matrix.smul_mul, trace_smul, smul_eq_mul, RingHom.id_apply, ← smul_smul,
      Finset.smul_sum]

/-- Definitional expansion of `Matrix.measureAndPrepareMap`. -/
theorem measureAndPrepareMap_def {X n m : Type*} [Fintype X] [Fintype n] (M : X → Matrix n n ℂ)
    (σ : X → Matrix m m ℂ) :
    ⇑(measureAndPrepareMap M σ) = fun A ↦ ∑ x, (A * M x).trace • σ x := by rfl

/-- Evaluating `measureAndPrepareMap M σ` on `A`. -/
@[simp, grind =] theorem measureAndPrepareMap_apply {X n m : Type*} [Fintype X] [Fintype n]
    (M : X → Matrix n n ℂ) (σ : X → Matrix m m ℂ) (A : Matrix n n ℂ) :
    measureAndPrepareMap M σ A = ∑ x, (A * M x).trace • σ x := by rfl

/-- The Choi matrix of `measureAndPrepareMap M σ` is `∑ x, (M x)ᵀ ⊗ₖ σ x`. -/
theorem choiMatrix_measureAndPrepareMap {X n m : Type*} [Fintype X] [Fintype n] [DecidableEq n]
    (M : X → Matrix n n ℂ) (σ : X → Matrix m m ℂ) :
    choiMatrix (measureAndPrepareMap M σ) = ∑ x, (M x)ᵀ ⊗ₖ σ x := by
  ext ⟨i, a⟩ ⟨j, b⟩; simp [choiMatrix_apply, measureAndPrepareMap_apply, Matrix.trace_single_mul,
    Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.transpose_apply]

/-- If `M x` and `σ x` are PSD, `measureAndPrepareMap M σ` is completely positive. -/
theorem isCompletelyPositiveMap_measureAndPrepareMap {X n m : Type*} [Fintype X] [Fintype n]
    [Finite m] {M : X → Matrix n n ℂ} {σ : X → Matrix m m ℂ}
    (hM : ∀ x, (M x).PosSemidef) (hσ : ∀ x, (σ x).PosSemidef) :
    IsCompletelyPositiveMap (measureAndPrepareMap M σ) := by
  classical
  rw [isCompletelyPositiveMap_iff_choiMatrix_posSemidef, choiMatrix_measureAndPrepareMap]
  exact posSemidef_sum _ fun x _ ↦ (hM x).transpose.kronecker (hσ x)

/-- If `M` is a POVM and each `σ x` is a density matrix, `measureAndPrepareMap M σ` is
a quantum channel. -/
theorem isQuantumChannel_measureAndPrepareMap {X n m : Type*} [Fintype X] [Fintype n]
    [Fintype m] [DecidableEq n] {M : X → Matrix n n ℂ} {σ : X → Matrix m m ℂ}
    (hM : IsPOVM M) (hσ : ∀ x, (σ x).IsDensityMatrix) :
    IsQuantumChannel (measureAndPrepareMap M σ) := by
  refine ⟨isCompletelyPositiveMap_measureAndPrepareMap hM.posSemidef fun x ↦ (hσ x).posSemidef, ?_⟩
  intro A; simp only [measureAndPrepareMap_apply, trace_sum, trace_smul, smul_eq_mul]
  have htr : ∑ x : X, (A * M x).trace * (σ x).trace = ∑ x : X, (A * M x).trace :=
    Finset.sum_congr rfl fun x _ ↦ by rw [(hσ x).trace, mul_one]
  rw [htr, ← trace_sum, ← Matrix.mul_sum, hM.sum_eq_one, Matrix.mul_one]

end DepolarizingAndNoisy

/-! ### 5. Concrete Qubit Witnesses -/

section Witnesses

/-- **Qubit mutually unbiased sharp POVMs witness**: the Pauli-Z and Pauli-X sharp POVMs on
`Matrix (Fin 2) (Fin 2) ℂ` are sharp POVMs that are mutually unbiased (`Tr(Q x * P y) = 1 / 2`). -/
theorem exists_qubit_mutuallyUnbiased_sharpPOVMs : ∃ Q P : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ,
    IsSharpPOVM Q ∧ IsSharpPOVM P ∧ AreMutuallyUnbiasedPOVMs Q P := by
  let bZ := EuclideanSpace.basisFun (Fin 2) ℂ; let c : ℂ := ((Real.sqrt 2 : ℝ)⁻¹ : ℂ)
  have hc2 : ‖c‖ ^ 2 = (2⁻¹ : ℝ) := by
    dsimp only [c]; rw [norm_inv, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (Real.sqrt_nonneg 2), inv_pow, Real.sq_sqrt (by norm_num)]
  have hcc : star c * c = (2⁻¹ : ℂ) := by
    rw [RCLike.star_def, ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq, hc2]
    norm_num
  let vX : Fin 2 → EuclideanSpace ℂ (Fin 2) := ![c • (bZ 0 + bZ 1), c • (bZ 0 - bZ 1)]
  have hbZ := orthonormal_iff_ite.mp bZ.orthonormal
  have h01 : (0 : Fin 2) ≠ 1 := by decide
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  have horthX : Orthonormal ℂ vX := by
    rw [orthonormal_iff_ite, Fin.forall_fin_two]
    constructor <;> rw [Fin.forall_fin_two] <;> constructor
    · simp only [vX, Matrix.cons_val_zero, inner_smul_left, inner_smul_right, inner_add_left,
        inner_add_right, hbZ, h01, h10, ↓reduceIte, add_zero, zero_add]
      calc c * ((starRingEnd ℂ) c * 1 + (starRingEnd ℂ) c * 1) = (star c * c) * 2 := by
            rw [RCLike.star_def]; ring
        _ = 1 := by rw [hcc]; norm_num
    · simp only [vX, Matrix.cons_val_zero, Matrix.cons_val_one, inner_smul_left, inner_smul_right,
        inner_add_left, inner_sub_right, hbZ, h01, h10, ↓reduceIte]; ring
    · simp only [vX, Matrix.cons_val_zero, Matrix.cons_val_one, inner_smul_left, inner_smul_right,
        inner_sub_left, inner_add_right, hbZ, h01, h10, ↓reduceIte]; ring
    · simp only [vX, Matrix.cons_val_one, Matrix.cons_val_zero, inner_smul_left, inner_smul_right,
        inner_sub_left, inner_sub_right, hbZ, h01, h10, ↓reduceIte, sub_zero, zero_sub]
      calc c * ((starRingEnd ℂ) c * 1 - (starRingEnd ℂ) c * -1) = (star c * c) * 2 := by
            rw [RCLike.star_def]; ring
        _ = 1 := by rw [hcc]; norm_num
  have hcardX : Fintype.card (Fin 2) = Module.finrank ℂ (EuclideanSpace ℂ (Fin 2)) := by
    simp [finrank_euclideanSpace]
  let BX := basisOfLinearIndependentOfCardEqFinrank' vX horthX.linearIndependent hcardX
  have hBX : (BX : Fin 2 → EuclideanSpace ℂ (Fin 2)) = vX := by
    ext i k; simp [BX, coe_basisOfLinearIndependentOfCardEqFinrank']
  let bX := BX.toOrthonormalBasis (by rwa [hBX])
  let Q := fun x ↦ ketBraProj (bZ x); let P := fun y ↦ ketBraProj (bX y)
  refine ⟨Q, P, (isSharpPOVM_iff_exists_orthonormalBasis Q).mpr ⟨bZ, fun _ ↦ rfl⟩,
    (isSharpPOVM_iff_exists_orthonormalBasis P).mpr ⟨bX, fun _ ↦ rfl⟩, fun x y ↦ ?_⟩
  have hbX_eq : ∀ z, bX z = vX z := fun z ↦ by simpa [bX] using congr_fun hBX z
  rw [show Q x = ketBraProj (bZ x) from rfl, show P y = ketBraProj (bX y) from rfl, hbX_eq y,
    trace_ketBraProj_mul_ketBraProj, Fintype.card_fin]
  revert x y; rw [Fin.forall_fin_two]; constructor <;> rw [Fin.forall_fin_two] <;> constructor
  all_goals simp only [vX, Matrix.cons_val_zero, Matrix.cons_val_one, inner_smul_right,
    inner_add_right, inner_sub_right, hbZ, h01, h10, ↓reduceIte, add_zero, zero_add, sub_zero,
    zero_sub, mul_one, mul_neg, norm_neg]; rw [← Complex.ofReal_pow, hc2]; norm_num

/-- At `r = -1/3`, `depolarizingMap (Fin 2) (-1/3)` is a quantum channel (Werner–Holevo). -/
theorem depolarizingMap_fin_two_neg_one_third_isQuantumChannel :
    IsQuantumChannel (depolarizingMap (Fin 2) (-(1 / 3 : ℝ))) := by
  rw [isQuantumChannel_depolarizingMap_iff (by norm_num)]; norm_num

/-- At `r = -1/2`, `depolarizingMap (Fin 2) (-1/2)` is positive on `Matrix (Fin 2) (Fin 2) ℂ`. -/
theorem depolarizingMap_fin_two_neg_one_half_pos {A : Matrix (Fin 2) (Fin 2) ℂ}
    (hA : A.PosSemidef) : (depolarizingMap (Fin 2) (-(1 / 2 : ℝ)) A).PosSemidef := by
  let J : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; -1, 0]
  have hJ : A.trace • (1 : Matrix (Fin 2) (Fin 2) ℂ) - A = J * Aᵀ * Jᴴ := by
    ext i j; revert i j
    rw [Fin.forall_fin_two]; constructor <;> rw [Fin.forall_fin_two] <;> constructor
    all_goals simp only [J, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply,
      Matrix.trace_fin_two, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.transpose_apply,
      Fin.sum_univ_two, smul_eq_mul, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one]; norm_num
  have hpos_adj : (A.trace • (1 : Matrix (Fin 2) (Fin 2) ℂ) - A).PosSemidef := by
    rw [hJ]; exact hA.transpose.mul_mul_conjTranspose_same J
  have hdecomp : depolarizingMap (Fin 2) (-(1 / 2 : ℝ)) A =
      (1 / 4 : ℝ) • A + (3 / 4 : ℝ) • (A.trace • (1 : Matrix (Fin 2) (Fin 2) ℂ) - A) := by
    ext i j; simp only [depolarizingMap_apply, Fintype.card_fin, Matrix.add_apply,
      Matrix.smul_apply, Matrix.sub_apply, Complex.real_smul, smul_eq_mul]; norm_num; ring
  rw [hdecomp]; exact (hA.smul (by norm_num : (0 : ℝ) ≤ 1 / 4)).add
    (hpos_adj.smul (by norm_num : (0 : ℝ) ≤ 3 / 4))

/-- **Positive-but-not-CP witness**: `depolarizingMap (Fin 2) (-1/2)` is TP and positive, yet
fails complete positivity and is not a quantum channel. -/
theorem exists_depolarizingMap_not_isQuantumChannel : ∃ r : ℝ,
    IsTracePreservingMap (depolarizingMap (Fin 2) r) ∧
      (∀ A : Matrix (Fin 2) (Fin 2) ℂ, A.PosSemidef → (depolarizingMap (Fin 2) r A).PosSemidef) ∧
      ¬IsCompletelyPositiveMap (depolarizingMap (Fin 2) r) ∧
      ¬IsQuantumChannel (depolarizingMap (Fin 2) r) := by
  refine ⟨-(1 / 2 : ℝ), isTracePreservingMap_depolarizingMap (Fin 2) _,
    fun _ hA ↦ depolarizingMap_fin_two_neg_one_half_pos hA, ?_, ?_⟩
  · rw [isCompletelyPositiveMap_depolarizingMap_iff (by norm_num)]; norm_num
  · rw [isQuantumChannel_depolarizingMap_iff (by norm_num)]; norm_num

end Witnesses

end Matrix
