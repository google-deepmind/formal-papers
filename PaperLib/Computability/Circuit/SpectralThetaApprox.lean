/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
public import Mathlib.Data.Nat.Log

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Spectral Relaxation and Projected Subgradient Approximation of Lovász Theta

This module develops a bounded spectral relaxation `PaperLib.Circuit.phiTheta` of the complementary
Lovász theta function `ϑ(Hᶜ)` on finite simple graphs `H` over `Fin N`, together with a fully
integer-arithmetic projected subgradient descent method using exact integer matrix-power iteration
to approximate `phiTheta` to additive error `1 / (8 (N² + 1))` in polynomial time.

## Main definitions

* `PaperLib.Circuit.feasibleMatrixSet`: the compact box of symmetric `N × N` real matrices pinned
  to `1` on the diagonal and edges of `H`, with entries in `[-N, N]`.
* `PaperLib.Circuit.lambdaMax`: the largest eigenvalue of a symmetric `N × N` real matrix.
* `PaperLib.Circuit.phiTheta`: the infimum of `lambdaMax` over `feasibleMatrixSet H`.
* `PaperLib.Circuit.truncDiv`, `PaperLib.Circuit.clampInt`: exact integer truncation division and
  clamping primitives.
* `PaperLib.Circuit.subgradParamS`, `subgradParamQ`, `subgradSteps`, `powerSteps`: explicit
  polynomial parameter schedules in `N`.

## Main results

* `PaperLib.Circuit.phiTheta_mono`: monotonicity of `phiTheta` under adding edges.
* `PaperLib.Circuit.le_phiTheta_of_isNClique`: `k ≤ phiTheta hN H` whenever `H` has a `k`-clique.
* `PaperLib.Circuit.phiTheta_le_of_colorable`: `phiTheta hN H ≤ c` whenever `H` is `c`-colourable
  with `1 ≤ c ≤ N`.
* `PaperLib.Circuit.powerIter_rayleigh_ge`: exact shifted integer matrix power iteration produces a
  vector whose Rayleigh quotient is within `1 / subgradParamS N` of `lambdaMax`.
* `PaperLib.Circuit.subgradIter_approx_phiTheta`: `subgradSteps N` steps of integer-grid projected
  subgradient descent compute `phiTheta hN H` to within additive error `1 / (8 (N² + 1))`.

## References

* L. Lovász, *On the Shannon capacity of a graph*, IEEE Trans. Inform. Theory **25**(1) (1979),
  1–7, `doi:10.1109/TIT.1979.1055985`.
* É. Tardos, *The gap between monotone and non-monotone circuit complexity is exponential*,
  Combinatorica **8**(1) (1988), 141–142, `doi:10.1007/BF02122563`.
-/

public section

namespace PaperLib.Circuit

open scoped InnerProductSpace Matrix

/-! ### 1. Integer Arithmetic Primitives and Parameter Schedules -/

/-- Truncating integer division by a natural number `d` toward zero. -/
@[expose] def truncDiv (z : ℤ) (d : ℕ) : ℤ :=
  if z < 0 then -((z.natAbs / d : ℕ) : ℤ) else ((z.natAbs / d : ℕ) : ℤ)

/-- Clamp an integer `z` into the interval `[lo, hi]`. -/
@[expose] def clampInt (lo hi z : ℤ) : ℤ :=
  if z < lo then lo else if hi < z then hi else z

/-- `truncDiv` of a nonnegative integer equals natural division. -/
@[simp] theorem truncDiv_of_nonneg {z : ℤ} (hz : 0 ≤ z) (d : ℕ) :
    truncDiv z d = ((z.natAbs / d : ℕ) : ℤ) := by
  simp [truncDiv, not_lt.mpr hz]

/-- `clampInt` always lies in `[lo, hi]` whenever `lo ≤ hi`. -/
theorem clampInt_bounds {lo hi : ℤ} (hle : lo ≤ hi) (z : ℤ) :
    lo ≤ clampInt lo hi z ∧ clampInt lo hi z ≤ hi := by
  unfold clampInt
  split_ifs <;> omega

/-- `clampInt lo hi z = z` when `lo ≤ z ≤ hi`. -/
theorem clampInt_eq_self {lo hi z : ℤ} (hlo : lo ≤ z) (hhi : z ≤ hi) :
    clampInt lo hi z = z := by
  unfold clampInt
  split_ifs <;> omega

/-- Clamping onto `[lo, hi]` does not increase squared distance to any real `y ∈ [lo, hi]`. -/
theorem clampInt_sq_le {lo hi z : ℤ} {y : ℝ} (hlo : (lo : ℝ) ≤ y) (hhi : y ≤ (hi : ℝ)) :
    ((clampInt lo hi z : ℝ) - y) ^ 2 ≤ ((z : ℝ) - y) ^ 2 := by
  unfold clampInt
  split_ifs with h1 h2
  · have h1r : (z : ℝ) < (lo : ℝ) := by exact_mod_cast h1
    nlinarith
  · have h2r : (hi : ℝ) < (z : ℝ) := by exact_mod_cast h2
    nlinarith
  · exact le_rfl

/-- `truncDiv z d` differs from the real quotient `z / d` by at most `1` for `0 < d`. -/
theorem abs_truncDiv_sub_div_le_one (z : ℤ) {d : ℕ} (hd : 0 < d) :
    |(truncDiv z d : ℝ) - (z : ℝ) / (d : ℝ)| ≤ 1 := by
  have hdr : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have hrew : (truncDiv z d : ℝ) - (z : ℝ) / (d : ℝ) =
      ((truncDiv z d : ℝ) * (d : ℝ) - (z : ℝ)) / (d : ℝ) := by
    field_simp [hdr.ne']
  rw [hrew, abs_div, abs_of_pos hdr, div_le_one hdr]
  have hdiv : z.natAbs = d * (z.natAbs / d) + z.natAbs % d := (Nat.div_add_mod z.natAbs d).symm
  have hmod : z.natAbs % d < d := Nat.mod_lt z.natAbs hd
  unfold truncDiv
  split_ifs with hz
  · have hz_eq : (z : ℝ) = -((z.natAbs : ℕ) : ℝ) := by
      have h1 : z = -((z.natAbs : ℕ) : ℤ) := by omega
      have h2 := congrArg (Int.cast (R := ℝ)) h1
      simpa using h2
    have hdiff : -((z.natAbs / d : ℕ) : ℝ) * (d : ℝ) - (z : ℝ) = ((z.natAbs % d : ℕ) : ℝ) := by
      have hd_r : ((z.natAbs : ℕ) : ℝ) = (d : ℝ) * ((z.natAbs / d : ℕ) : ℝ) +
          ((z.natAbs % d : ℕ) : ℝ) := by exact_mod_cast hdiv
      rw [hz_eq]; linarith
    simp only [Int.cast_neg, Int.cast_natCast]
    rw [hdiff, abs_of_nonneg (Nat.cast_nonneg _)]
    exact_mod_cast hmod.le
  · have hz_eq : (z : ℝ) = ((z.natAbs : ℕ) : ℝ) := by
      have h1 : z = ((z.natAbs : ℕ) : ℤ) := by omega
      have h2 := congrArg (Int.cast (R := ℝ)) h1
      simpa using h2
    have hdiff : ((z.natAbs / d : ℕ) : ℝ) * (d : ℝ) - (z : ℝ) = -((z.natAbs % d : ℕ) : ℝ) := by
      have hd_r : ((z.natAbs : ℕ) : ℝ) = (d : ℝ) * ((z.natAbs / d : ℕ) : ℝ) +
          ((z.natAbs % d : ℕ) : ℝ) := by exact_mod_cast hdiv
      rw [hz_eq]; linarith
    simp only [Int.cast_natCast]
    rw [hdiff, abs_neg, abs_of_nonneg (Nat.cast_nonneg _)]
    exact_mod_cast hmod.le

/-- For nonnegative `z` and positive `d`, `truncDiv z d ≤ z / d` as reals. -/
theorem truncDiv_le_div_of_nonneg {z : ℤ} (hz : 0 ≤ z) {d : ℕ} (hd : 0 < d) :
    (truncDiv z d : ℝ) ≤ (z : ℝ) / (d : ℝ) := by
  rw [truncDiv_of_nonneg hz]
  have hdr : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  rw [le_div_iff₀ hdr]
  have hz_eq : (z : ℝ) = ((z.natAbs : ℕ) : ℝ) := by
    have h1 : z = ((z.natAbs : ℕ) : ℤ) := by omega
    have h2 := congrArg (Int.cast (R := ℝ)) h1
    simpa using h2
  rw [hz_eq]
  simp only [Int.cast_natCast]
  rw [← Nat.cast_mul]
  exact Nat.cast_le.mpr (Nat.div_mul_le_self z.natAbs d)

/-- Denominator `M(N) = N² + 1` for Tardos's edge-count bonus. -/
@[expose] def tardosMod (N : ℕ) : ℕ := N * N + 1

/-- Inverse step size `S(N) = 64 * (N² + 1)` for projected subgradient descent. -/
@[expose] def subgradParamS (N : ℕ) : ℕ := 64 * tardosMod N

/-- Integer grid resolution `Q(N) = 64 * N³ * S(N)²` for projected subgradient descent. -/
@[expose] def subgradParamQ (N : ℕ) : ℕ := 64 * N ^ 3 * (subgradParamS N) ^ 2

/-- Number of outer projected subgradient iterations `T(N) = 16 * N⁴ * S(N)²`. -/
@[expose] def subgradSteps (N : ℕ) : ℕ := 16 * N ^ 4 * (subgradParamS N) ^ 2

/-- Number of power-iteration multiplications `p(N) = 384 * N⁴ * (5 * ⌈log₂ N⌉ + 10)`. -/
@[expose] def powerSteps (N : ℕ) : ℕ := 384 * N ^ 4 * (5 * Nat.clog 2 N + 10)

/-- Spectral shift `μ(N) = N² + 1` ensuring all shifted eigenvalues are `≥ 1`. -/
@[expose] def spectralShift (N : ℕ) : ℕ := N * N + 1

/-- `tardosMod N` is strictly positive. -/
theorem tardosMod_pos (N : ℕ) : 0 < tardosMod N := Nat.succ_pos _

/-- `subgradParamS N` is strictly positive. -/
theorem subgradParamS_pos (N : ℕ) : 0 < subgradParamS N := by
  unfold subgradParamS tardosMod; positivity

/-- `subgradParamQ N` is strictly positive for `1 ≤ N`. -/
theorem subgradParamQ_pos {N : ℕ} (hN : 0 < N) : 0 < subgradParamQ N := by
  unfold subgradParamQ
  have hS := subgradParamS_pos N
  positivity

/-- `subgradSteps N` is strictly positive for `1 ≤ N`. -/
theorem subgradSteps_pos {N : ℕ} (hN : 0 < N) : 0 < subgradSteps N := by
  unfold subgradSteps
  have hS := subgradParamS_pos N
  positivity

/-! ### 2. Bounded Spectral Relaxation `phiTheta` and Sandwich Bounds -/

/-- The feasible set of symmetric `N × N` real matrices pinned to `1` on the diagonal and on every
edge of `H`, with all entries bounded in magnitude by `N`. -/
@[expose] def feasibleMatrixSet {N : ℕ} (H : SimpleGraph (Fin N)) :
    Set (Matrix (Fin N) (Fin N) ℝ) :=
  {A | A.IsHermitian ∧ (∀ i, A i i = 1) ∧ (∀ i j, H.Adj i j → A i j = 1) ∧
    (∀ i j, |A i j| ≤ (N : ℝ))}

/-- The largest eigenvalue of a Hermitian `N × N` real matrix (`0 < N`). -/
@[expose] noncomputable def lambdaMax {N : ℕ} (hN : 0 < N)
    (A : Matrix (Fin N) (Fin N) ℝ) (hA : A.IsHermitian) : ℝ :=
  Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hN⟩⟩) hA.eigenvalues

/-- The bounded spectral relaxation `phiTheta hN H = inf_{A ∈ feasibleMatrixSet H} λ_max(A)`. -/
@[expose] noncomputable def phiTheta {N : ℕ} (hN : 0 < N) (H : SimpleGraph (Fin N)) : ℝ :=
  sInf {t : ℝ | ∃ A, ∃ hA : A ∈ feasibleMatrixSet H, t = lambdaMax hN A hA.1}

/-- The all-ones matrix lies in `feasibleMatrixSet H` for every graph on `Fin N` (`0 < N`). -/
theorem allOnes_mem_feasibleMatrixSet {N : ℕ} (hN : 0 < N) (H : SimpleGraph (Fin N)) :
    Matrix.of (fun _ _ : Fin N ↦ (1 : ℝ)) ∈ feasibleMatrixSet H := by
  refine ⟨?_, fun _ ↦ rfl, fun _ _ _ ↦ rfl, fun _ _ ↦ ?_⟩
  · ext i j; simp
  · simp only [Matrix.of_apply, abs_one]
    exact_mod_cast hN

private lemma dotProduct_eq_inner {N : ℕ} (u v : EuclideanSpace ℝ (Fin N)) :
    dotProduct (⇑u) (⇑v) = ⟪u, v⟫_ℝ := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]

private lemma mulVec_power_eigenvectorBasis {N : ℕ} {A : Matrix (Fin N) (Fin N) ℝ}
    (hA : A.IsHermitian) (j : Fin N) (p : ℕ) :
    (A ^ p) *ᵥ ⇑(hA.eigenvectorBasis j) = (hA.eigenvalues j ^ p) • ⇑(hA.eigenvectorBasis j) := by
  induction p with
  | zero => simp
  | succ p ih =>
    rw [pow_succ', ← Matrix.mulVec_mulVec, ih, Matrix.mulVec_smul, hA.mulVec_eigenvectorBasis,
      smul_smul, pow_succ]

private lemma shifted_mulVec_power_eigenvectorBasis {N : ℕ} {A : Matrix (Fin N) (Fin N) ℝ}
    (hA : A.IsHermitian) (μ : ℝ) (j : Fin N) (p : ℕ) :
    ((A + μ • (1 : Matrix (Fin N) (Fin N) ℝ)) ^ p) *ᵥ ⇑(hA.eigenvectorBasis j) =
      ((hA.eigenvalues j + μ) ^ p) • ⇑(hA.eigenvectorBasis j) := by
  have h1 : (A + μ • (1 : Matrix (Fin N) (Fin N) ℝ)) *ᵥ ⇑(hA.eigenvectorBasis j) =
      (hA.eigenvalues j + μ) • ⇑(hA.eigenvectorBasis j) := by
    rw [Matrix.add_mulVec, hA.mulVec_eigenvectorBasis, Matrix.smul_mulVec, Matrix.one_mulVec,
      add_smul]
  induction p with
  | zero => simp
  | succ p ih =>
    rw [pow_succ', ← Matrix.mulVec_mulVec, ih, Matrix.mulVec_smul, h1, smul_smul, pow_succ]

private lemma spectral_quad_form {N : ℕ} {A : Matrix (Fin N) (Fin N) ℝ}
    (hA : A.IsHermitian) (x : Fin N → ℝ) :
    dotProduct x (A *ᵥ x) =
      ∑ j : Fin N, (⟪hA.eigenvectorBasis j, WithLp.toLp 2 x⟫_ℝ) ^ 2 * hA.eigenvalues j := by
  let b := hA.eigenvectorBasis
  let xE : EuclideanSpace ℝ (Fin N) := WithLp.toLp 2 x
  have hx : x = ∑ j : Fin N, ⟪b j, xE⟫_ℝ • ⇑(b j) := by
    have h := b.sum_repr' xE
    ext i
    have hi := congrArg (fun v : EuclideanSpace ℝ (Fin N) ↦ v i) h
    simpa [xE, Finset.sum_apply, Pi.smul_apply] using hi.symm
  have hAx : A *ᵥ x = ∑ j : Fin N, (⟪b j, xE⟫_ℝ * hA.eigenvalues j) • ⇑(b j) := by
    conv_lhs => rw [hx]
    rw [Matrix.mulVec_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Matrix.mulVec_smul, hA.mulVec_eigenvectorBasis, smul_smul]
  rw [hAx]
  conv_lhs => arg 1; rw [hx]
  rw [sum_dotProduct]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [smul_dotProduct, dotProduct_sum]
  have hterm : ∀ k : Fin N,
      dotProduct (⇑(b j)) ((⟪b k, xE⟫_ℝ * hA.eigenvalues k) • ⇑(b k)) =
        if j = k then ⟪b k, xE⟫_ℝ * hA.eigenvalues k else 0 := by
    intro k
    rw [dotProduct_smul, dotProduct_eq_inner,
      orthonormal_iff_ite.mp b.orthonormal j k]
    split_ifs <;> simp
  simp only [hterm, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, smul_eq_mul]
  ring

private lemma spectral_norm_sq {N : ℕ} {A : Matrix (Fin N) (Fin N) ℝ}
    (hA : A.IsHermitian) (x : Fin N → ℝ) :
    dotProduct x x = ∑ j : Fin N, (⟪hA.eigenvectorBasis j, WithLp.toLp 2 x⟫_ℝ) ^ 2 := by
  let b := hA.eigenvectorBasis
  let xE : EuclideanSpace ℝ (Fin N) := WithLp.toLp 2 x
  have h := b.sum_sq_norm_inner_right xE
  simp only [Real.norm_eq_abs, sq_abs] at h
  have hnorm : ‖xE‖ ^ 2 = dotProduct x x := by
    rw [← real_inner_self_eq_norm_sq, ← dotProduct_eq_inner]
  rw [← hnorm, ← h]

/-- Rayleigh quotient upper bound: `xᵀ A x ≤ λ_max(A) * (xᵀ x)` for every `x : Fin N → ℝ`. -/
theorem rayleigh_le_lambdaMax {N : ℕ} (hN : 0 < N) {A : Matrix (Fin N) (Fin N) ℝ}
    (hA : A.IsHermitian) (x : Fin N → ℝ) :
    dotProduct x (A *ᵥ x) ≤ lambdaMax hN A hA * dotProduct x x := by
  rw [spectral_quad_form hA x, spectral_norm_sq hA x, Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  have hle : hA.eigenvalues j ≤ lambdaMax hN A hA :=
    Finset.le_sup' (f := hA.eigenvalues) (Finset.mem_univ j)
  nlinarith [sq_nonneg ⟪hA.eigenvectorBasis j, WithLp.toLp 2 x⟫_ℝ]

/-- Every eigenvalue of a Hermitian matrix with entries in `[-N, N]` satisfies `|λ_j| ≤ N²`. -/
theorem abs_eigenvalues_le_sq {N : ℕ} {A : Matrix (Fin N) (Fin N) ℝ}
    (hA : A.IsHermitian) (hbound : ∀ i j, |A i j| ≤ (N : ℝ)) (j : Fin N) :
    |hA.eigenvalues j| ≤ (N : ℝ) ^ 2 := by
  let u : EuclideanSpace ℝ (Fin N) := hA.eigenvectorBasis j
  have hu_norm : ∑ i : Fin N, (u i) ^ 2 = 1 := by
    have h := hA.eigenvectorBasis.orthonormal.1 j
    have hsq : ‖u‖ ^ 2 = 1 := by rw [h, one_pow]
    rw [← real_inner_self_eq_norm_sq, ← dotProduct_eq_inner] at hsq
    simpa [dotProduct, sq] using hsq
  have heig : hA.eigenvalues j = ∑ i : Fin N, ∑ k : Fin N, u i * A i k * u k := by
    have h := hA.eigenvalues_eq j
    simp only [RCLike.re_to_real, star_trivial] at h
    rw [h]
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
    ring
  have hcs : (∑ i : Fin N, |u i|) ^ 2 ≤ (N : ℝ) := by
    have h := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin N))) (f := fun i ↦ |u i|)
    simp only [Finset.card_univ, Fintype.card_fin, sq_abs, hu_norm, mul_one] at h
    exact h
  rw [heig]
  calc |∑ i : Fin N, ∑ k : Fin N, u i * A i k * u k|
      ≤ ∑ i : Fin N, |∑ k : Fin N, u i * A i k * u k| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i : Fin N, ∑ k : Fin N, |u i * A i k * u k| :=
        Finset.sum_le_sum fun i _ ↦ Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i : Fin N, ∑ k : Fin N, (N : ℝ) * (|u i| * |u k|) := by
        refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun k _ ↦ ?_
        rw [abs_mul, abs_mul]
        have h1 := hbound i k
        have h2 : 0 ≤ |u i| * |u k| := mul_nonneg (abs_nonneg _) (abs_nonneg _)
        nlinarith
    _ = (N : ℝ) * (∑ i : Fin N, |u i|) ^ 2 := by
        rw [sq, Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.mul_sum, Finset.mul_sum]
    _ ≤ (N : ℝ) * (N : ℝ) := mul_le_mul_of_nonneg_left hcs (Nat.cast_nonneg N)
    _ = (N : ℝ) ^ 2 := (sq _).symm

/-- Every matrix in `feasibleMatrixSet H` has `1 ≤ lambdaMax hN A hA.1 ≤ N²`. -/
theorem lambdaMax_bounds_of_mem {N : ℕ} (hN : 0 < N) {H : SimpleGraph (Fin N)}
    {A : Matrix (Fin N) (Fin N) ℝ} (hA : A ∈ feasibleMatrixSet H) :
    1 ≤ lambdaMax hN A hA.1 ∧ lambdaMax hN A hA.1 ≤ (N : ℝ) ^ 2 := by
  constructor
  · have h := rayleigh_le_lambdaMax hN hA.1 (Pi.single ⟨0, hN⟩ (1 : ℝ))
    simp only [dotProduct, Matrix.mulVec, Pi.single_apply, mul_ite, mul_one, mul_zero, ite_mul,
      one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, hA.2.1 ⟨0, hN⟩] at h
    linarith
  · exact Finset.sup'_le _ _ fun j _ ↦
      le_trans (le_abs_self _) (abs_eigenvalues_le_sq hA.1 hA.2.2.2 j)

private lemma bddBelow_phiTheta_set {N : ℕ} (hN : 0 < N) (H : SimpleGraph (Fin N)) :
    BddBelow {t : ℝ | ∃ A, ∃ hA : A ∈ feasibleMatrixSet H, t = lambdaMax hN A hA.1} :=
  ⟨1, by rintro t ⟨A, hA, rfl⟩; exact (lambdaMax_bounds_of_mem hN hA).1⟩

private lemma nonempty_phiTheta_set {N : ℕ} (hN : 0 < N) (H : SimpleGraph (Fin N)) :
    {t : ℝ | ∃ A, ∃ hA : A ∈ feasibleMatrixSet H, t = lambdaMax hN A hA.1}.Nonempty :=
  ⟨_, _, allOnes_mem_feasibleMatrixSet hN H, rfl⟩

/-- `phiTheta hN H ≤ lambdaMax hN A hA.1` for every feasible matrix `A`. -/
theorem phiTheta_le_lambdaMax {N : ℕ} (hN : 0 < N) {H : SimpleGraph (Fin N)}
    {A : Matrix (Fin N) (Fin N) ℝ} (hA : A ∈ feasibleMatrixSet H) :
    phiTheta hN H ≤ lambdaMax hN A hA.1 :=
  csInf_le (bddBelow_phiTheta_set hN H) ⟨A, hA, rfl⟩

/-- Monotonicity of `phiTheta`: adding edges can only increase `phiTheta`. -/
theorem phiTheta_mono {N : ℕ} (hN : 0 < N) {H₁ H₂ : SimpleGraph (Fin N)} (hle : H₁ ≤ H₂) :
    phiTheta hN H₁ ≤ phiTheta hN H₂ := by
  refine csInf_le_csInf (bddBelow_phiTheta_set hN H₁) (nonempty_phiTheta_set hN H₂) ?_
  rintro t ⟨A, hA, rfl⟩
  exact ⟨A, ⟨hA.1, hA.2.1, fun i j hij ↦ hA.2.2.1 i j (hle hij), hA.2.2.2⟩, rfl⟩

/-- Clique lower bound: if `H` contains a `k`-clique (`1 ≤ k`), then `k ≤ phiTheta hN H`. -/
theorem le_phiTheta_of_isNClique {N k : ℕ} (hN : 0 < N) (hk : 1 ≤ k)
    {H : SimpleGraph (Fin N)} {S : Finset (Fin N)} (hS : H.IsNClique k S) :
    (k : ℝ) ≤ phiTheta hN H := by
  classical
  refine le_csInf (nonempty_phiTheta_set hN H) ?_
  rintro t ⟨A, hA, rfl⟩
  let x : Fin N → ℝ := fun i ↦ if i ∈ S then 1 else 0
  have hxx : dotProduct x x = (k : ℝ) := by
    have h1 : ∀ i : Fin N, x i * x i = if i ∈ S then (1 : ℝ) else 0 := by
      intro i; by_cases hi : i ∈ S <;> simp [x, hi]
    simp [dotProduct, h1, hS.card_eq]
  have hxAx : dotProduct x (A *ᵥ x) = (k : ℝ) ^ 2 := by
    simp only [dotProduct, Matrix.mulVec, x, Finset.mul_sum]
    have h1 : ∀ i : Fin N,
        ∑ j : Fin N, (if i ∈ S then (1 : ℝ) else 0) * (A i j * if j ∈ S then 1 else 0) =
          if i ∈ S then ∑ j ∈ S, A i j else 0 := by
      intro i
      by_cases hi : i ∈ S
      · simp only [hi, ↓reduceIte, one_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_mem,
          Finset.univ_inter]
      · simp [hi]
    simp_rw [h1, Finset.sum_ite_mem, Finset.univ_inter]
    have h2 : ∀ i ∈ S, ∑ j ∈ S, A i j = (k : ℝ) := by
      intro i hi
      have hterm : ∀ j ∈ S, A i j = 1 := by
        intro j hj
        by_cases hij : i = j
        · subst hij; exact hA.2.1 i
        · exact hA.2.2.1 i j (hS.isClique hi hj hij)
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul, mul_one, hS.card_eq]
    rw [Finset.sum_congr rfl h2, Finset.sum_const, nsmul_eq_mul, hS.card_eq, sq]
  have hray := rayleigh_le_lambdaMax hN hA.1 x
  rw [hxAx, hxx] at hray
  have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  nlinarith

/-- Colouring upper bound: if `H` is `c`-colourable with `1 ≤ c ≤ N`, then `phiTheta hN H ≤ c`. -/
theorem phiTheta_le_of_colorable {N c : ℕ} (hN : 0 < N) (hc1 : 1 ≤ c) (hcN : c ≤ N)
    {H : SimpleGraph (Fin N)} (hcol : H.Colorable c) :
    phiTheta hN H ≤ (c : ℝ) := by
  classical
  obtain ⟨χ⟩ := hcol
  let A : Matrix (Fin N) (Fin N) ℝ :=
    Matrix.of fun i j ↦ if i = j ∨ χ i ≠ χ j then 1 else 1 - (c : ℝ)
  have hA_mem : A ∈ feasibleMatrixSet H := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · ext i j
      simp only [Matrix.conjTranspose_apply, star_trivial, A, Matrix.of_apply]
      by_cases h : j = i ∨ χ j ≠ χ i
      · have h' : i = j ∨ χ i ≠ χ j := h.imp Eq.symm Ne.symm
        simp [h, h']
      · have h' : ¬ (i = j ∨ χ i ≠ χ j) := fun h1 ↦ h (h1.imp Eq.symm Ne.symm)
        simp [h, h']
    · intro i; simp [A]
    · intro i j hij; simp [A, χ.valid hij]
    · intro i j
      simp only [A, Matrix.of_apply]
      split_ifs
      · rw [abs_one]; exact_mod_cast hN
      · have hc1r : (1 : ℝ) ≤ (c : ℝ) := by exact_mod_cast hc1
        have hcNr : (c : ℝ) ≤ (N : ℝ) := by exact_mod_cast hcN
        rw [abs_of_nonpos (by linarith)]
        linarith
  refine (phiTheta_le_lambdaMax hN hA_mem).trans ?_
  refine Finset.sup'_le _ _ fun j _ ↦ ?_
  let u : Fin N → ℝ := ⇑(hA_mem.1.eigenvectorBasis j)
  have hu_norm : dotProduct u u = 1 := by
    have h := hA_mem.1.eigenvectorBasis.orthonormal.1 j
    have hsq : ‖hA_mem.1.eigenvectorBasis j‖ ^ 2 = 1 := by rw [h, one_pow]
    rw [← real_inner_self_eq_norm_sq, ← dotProduct_eq_inner] at hsq
    exact hsq
  have heig : hA_mem.1.eigenvalues j = dotProduct u (A *ᵥ u) := by
    have h := hA_mem.1.eigenvalues_eq j
    simpa only [RCLike.re_to_real, star_trivial] using h
  rw [heig]
  -- Algebraic identity: `c * (u ⬝ᵥ u) - u ⬝ᵥ (A *ᵥ u) = c * ∑ r, s_r^2 - (∑ r, s_r)^2 ≥ 0`.
  let s : Fin c → ℝ := fun r ↦ ∑ i ∈ Finset.univ.filter (fun i : Fin N ↦ χ i = r), u i
  have hsum_s : ∑ r : Fin c, s r = ∑ i : Fin N, u i := by
    simpa [s] using Finset.sum_fiberwise_of_maps_to
      (s := (Finset.univ : Finset (Fin N))) (t := (Finset.univ : Finset (Fin c)))
      (g := χ) (fun _ _ ↦ Finset.mem_univ _) u
  have hcs : (∑ i : Fin N, u i) ^ 2 ≤ (c : ℝ) * ∑ r : Fin c, (s r) ^ 2 := by
    rw [← hsum_s]
    simpa [Finset.card_univ, Fintype.card_fin] using
      sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin c))) (f := s)
  have hsum_sq : ∑ r : Fin c, (s r) ^ 2 =
      ∑ i : Fin N, ∑ k : Fin N, if χ i = χ k then u i * u k else 0 := by
    have h1 : ∀ r : Fin c,
        (s r) ^ 2 = ∑ i : Fin N, ∑ k : Fin N,
          if χ i = r ∧ χ k = r then u i * u k else 0 := by
      intro r
      dsimp only [s]
      rw [sq, Finset.sum_mul]
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      by_cases hi : χ i = r
      · simp only [hi, true_and, ↓reduceIte, Finset.mul_sum]
        rw [Finset.sum_filter]
      · simp [hi]
    simp_rw [h1]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    by_cases hik : χ i = χ k
    · rw [hik]
      simp only [and_self, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    · simp only [hik, ↓reduceIte]
      refine Finset.sum_eq_zero fun r _ ↦ ?_
      split_ifs with h
      · exact absurd (h.1.trans h.2.symm) hik
      · rfl
  have hquad : dotProduct u (A *ᵥ u) =
      (∑ i : Fin N, u i) ^ 2 + (c : ℝ) * (dotProduct u u - ∑ r : Fin c, (s r) ^ 2) := by
    rw [sq, Finset.sum_mul, hsum_sq]
    simp only [dotProduct, Matrix.mulVec, A, Matrix.of_apply, Finset.mul_sum]
    have hdiag : (∑ i : Fin N, u i * u i) =
        ∑ i : Fin N, ∑ k : Fin N, if i = k then u i * u k else 0 := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp
    rw [hdiag, ← Finset.sum_sub_distrib, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_sub_distrib, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    by_cases hik : i = k
    · subst hik; simp
    · by_cases hχ : χ i = χ k
      · simp [hik, hχ]; ring
      · simp [hik, hχ]
  rw [hquad, hu_norm]
  linarith

/-- On the empty graph `⊥` (`0 < N`), `phiTheta hN ⊥ = 1`. -/
@[simp] theorem phiTheta_bot {N : ℕ} (hN : 0 < N) : phiTheta hN (⊥ : SimpleGraph (Fin N)) = 1 := by
  refine le_antisymm ?_ ?_
  · simpa using phiTheta_le_of_colorable hN le_rfl hN
      ⟨SimpleGraph.Coloring.mk (G := (⊥ : SimpleGraph (Fin N)))
        (fun _ ↦ ⟨0, Nat.one_pos⟩) fun h ↦ False.elim h⟩
  · refine le_csInf (nonempty_phiTheta_set hN ⊥) ?_
    rintro t ⟨A, hA, rfl⟩
    exact (lambdaMax_bounds_of_mem hN hA).1

/-- On the complete graph `⊤` (`0 < N`), `phiTheta hN ⊤ = N`. -/
@[simp] theorem phiTheta_top {N : ℕ} (hN : 0 < N) :
    phiTheta hN (⊤ : SimpleGraph (Fin N)) = (N : ℝ) := by
  refine le_antisymm ?_ ?_
  · exact phiTheta_le_of_colorable hN hN le_rfl
      ⟨SimpleGraph.Coloring.mk id fun h ↦ h⟩
  · exact le_phiTheta_of_isNClique hN hN (S := Finset.univ)
      ⟨fun _ _ _ _ h ↦ h, Finset.card_fin N⟩

/-! ### 3. Exact Shifted Integer Power Iteration Guarantee -/

/-- Exact spectral power-iteration guarantee: given an integer matrix `Aint` with `A = Aint / Q`
in `feasibleMatrixSet H` (`1 ≤ N`, `0 < Q`) and shifted integer matrix
`Bint = Aint + (Q * spectralShift N) • 1`, for every seed `r : Fin N`, `w r = (Bint ^ p) *ᵥ e_r`
is nonzero (`0 < dotProduct (w r) (w r)`), and the best seed `r` achieves Rayleigh quotient within
`1 / subgradParamS N` of `lambdaMax hN A hA.1`. -/
theorem powerIter_rayleigh_ge {N : ℕ} (hN : 0 < N) {H : SimpleGraph (Fin N)}
    {Q : ℕ} (hQ : 0 < Q) {Aint : Matrix (Fin N) (Fin N) ℤ}
    (hA : (Matrix.of fun i j ↦ (Aint i j : ℝ) / (Q : ℝ)) ∈ feasibleMatrixSet H) :
    let A : Matrix (Fin N) (Fin N) ℝ := Matrix.of fun i j ↦ (Aint i j : ℝ) / (Q : ℝ)
    let Bint : Matrix (Fin N) (Fin N) ℤ :=
      Aint + ((Q * spectralShift N : ℕ) : ℤ) • (1 : Matrix (Fin N) (Fin N) ℤ)
    let p : ℕ := powerSteps N
    let w : Fin N → (Fin N → ℤ) := fun r ↦ (Bint ^ p) *ᵥ Pi.single r (1 : ℤ)
    (∀ r : Fin N, 0 < dotProduct (w r) (w r)) ∧
    (∀ r : Fin N,
      ((dotProduct (w r) (Bint *ᵥ w r) : ℤ) : ℝ) / ((Q : ℝ) * ((dotProduct (w r) (w r) : ℤ) : ℝ)) -
          (spectralShift N : ℝ) ≤
        lambdaMax hN A hA.1) ∧
    (∃ r : Fin N,
      lambdaMax hN A hA.1 - 1 / (subgradParamS N : ℝ) ≤
        ((dotProduct (w r) (Bint *ᵥ w r) : ℤ) : ℝ) /
            ((Q : ℝ) * ((dotProduct (w r) (w r) : ℤ) : ℝ)) -
          (spectralShift N : ℝ)) := by
  intro A Bint p w
  have hQr : (0 : ℝ) < (Q : ℝ) := Nat.cast_pos.mpr hQ
  let μ : ℝ := (spectralShift N : ℝ)
  let B : Matrix (Fin N) (Fin N) ℝ := A + μ • (1 : Matrix (Fin N) (Fin N) ℝ)
  let b := hA.1.eigenvectorBasis
  let ν : Fin N → ℝ := fun j ↦ hA.1.eigenvalues j + μ
  have hν_bounds : ∀ j : Fin N, 1 ≤ ν j ∧ ν j ≤ 2 * (N : ℝ) ^ 2 + 1 := by
    intro j
    have habs := abs_eigenvalues_le_sq hA.1 hA.2.2.2 j
    rw [abs_le] at habs
    have hμ_eq : μ = (N : ℝ) ^ 2 + 1 := by
      dsimp only [μ, spectralShift]; push_cast; ring
    dsimp only [ν]
    constructor <;> linarith
  have hBint_cast : ∀ i j : Fin N, (Bint i j : ℝ) = (Q : ℝ) * B i j := by
    intro i j
    simp only [Bint, B, A, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply,
      Matrix.of_apply, smul_eq_mul, Int.cast_add, Int.cast_mul, Int.cast_natCast, μ]
    split_ifs <;> field_simp [hQr.ne'] <;> push_cast <;> ring
  have hBint_pow_cast : ∀ (k : ℕ) (i j : Fin N),
      ((Bint ^ k) i j : ℝ) = (Q : ℝ) ^ k * (B ^ k) i j := by
    intro k
    induction k with
    | zero =>
      intro i j
      simp [Matrix.one_apply]
    | succ k ih =>
      intro i j
      rw [pow_succ, pow_succ, pow_succ, Matrix.mul_apply, Matrix.mul_apply]
      push_cast
      simp_rw [ih, hBint_cast]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun t _ ↦ by ring
  -- Spectral expansion of `w_r_real := (B ^ p) *ᵥ e_r`.
  let wR : Fin N → (Fin N → ℝ) := fun r ↦ (B ^ p) *ᵥ Pi.single r (1 : ℝ)
  have hw_cast : ∀ r i : Fin N, (w r i : ℝ) = (Q : ℝ) ^ p * wR r i := by
    intro r i
    simp only [w, wR, Matrix.mulVec_single, MulOpposite.op_one, one_smul, Matrix.col_apply]
    exact hBint_pow_cast p i r
  have hinner_single : ∀ (r j : Fin N),
      ⟪hA.1.eigenvectorBasis j, WithLp.toLp 2 (Pi.single r (1 : ℝ))⟫_ℝ = b j r := by
    intro r j
    rw [← dotProduct_eq_inner]
    change ∑ i : Fin N, b j i * (Pi.single r (1 : ℝ) : Fin N → ℝ) i = b j r
    simp only [Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
      ↓reduceIte]
  have hwr_expand : ∀ r : Fin N,
      dotProduct (wR r) (wR r) = ∑ j : Fin N, (b j r) ^ 2 * (ν j) ^ (2 * p) ∧
      dotProduct (wR r) (B *ᵥ wR r) = ∑ j : Fin N, (b j r) ^ 2 * (ν j) ^ (2 * p + 1) := by
    intro r
    let eR : EuclideanSpace ℝ (Fin N) := WithLp.toLp 2 (Pi.single r (1 : ℝ))
    have hc : ∀ j : Fin N, ⟪b j, eR⟫_ℝ = b j r := hinner_single r
    have he_sum : Pi.single r (1 : ℝ) = ∑ j : Fin N, b j r • ⇑(b j) := by
      have h := b.sum_repr' eR
      simp_rw [hc] at h
      ext i
      have hi := congrArg (fun v : EuclideanSpace ℝ (Fin N) ↦ v i) h
      simpa [eR, Finset.sum_apply, Pi.smul_apply] using hi.symm
    have hwR_sum : wR r = ∑ j : Fin N, (b j r * (ν j) ^ p) • ⇑(b j) := by
      dsimp only [wR]
      conv_lhs => rw [he_sum]
      rw [Matrix.mulVec_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Matrix.mulVec_smul, shifted_mulVec_power_eigenvectorBasis hA.1 μ j p, smul_smul]
    have hBwR_sum : B *ᵥ wR r = ∑ j : Fin N, (b j r * (ν j) ^ (p + 1)) • ⇑(b j) := by
      rw [hwR_sum, Matrix.mulVec_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Matrix.mulVec_smul]
      have h1 : B *ᵥ ⇑(b j) = ν j • ⇑(b j) := by
        simpa [B, ν] using shifted_mulVec_power_eigenvectorBasis hA.1 μ j 1
      rw [h1, smul_smul, pow_succ]
      ring_nf
    constructor
    · rw [hwR_sum, sum_dotProduct]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [smul_dotProduct, dotProduct_sum]
      have ht : ∀ k : Fin N,
          dotProduct (⇑(b j)) ((b k r * ν k ^ p) • ⇑(b k)) =
            if j = k then b k r * ν k ^ p else 0 := by
        intro k
        rw [dotProduct_smul, dotProduct_eq_inner,
          orthonormal_iff_ite.mp b.orthonormal j k]
        split_ifs <;> simp
      simp only [ht, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, smul_eq_mul]
      rw [two_mul, pow_add]; ring
    · rw [hBwR_sum, hwR_sum, sum_dotProduct]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [smul_dotProduct, dotProduct_sum]
      have ht : ∀ k : Fin N,
          dotProduct (⇑(b j)) ((b k r * ν k ^ (p + 1)) • ⇑(b k)) =
            if j = k then b k r * ν k ^ (p + 1) else 0 := by
        intro k
        rw [dotProduct_smul, dotProduct_eq_inner,
          orthonormal_iff_ite.mp b.orthonormal j k]
        split_ifs <;> simp
      simp only [ht, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, smul_eq_mul]
      rw [show 2 * p + 1 = p + (p + 1) by omega, pow_add]; ring
  have hwR_pos : ∀ r : Fin N, 1 ≤ dotProduct (wR r) (wR r) := by
    intro r
    rw [(hwr_expand r).1]
    have hsum1 : ∑ j : Fin N, (b j r) ^ 2 = 1 := by
      have h := spectral_norm_sq hA.1 (Pi.single r (1 : ℝ))
      simp_rw [hinner_single r] at h
      have h1 : dotProduct (Pi.single r (1 : ℝ)) (Pi.single r (1 : ℝ)) = 1 := by
        simp only [dotProduct, Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
          Finset.mem_univ, ↓reduceIte]
      linarith
    calc (1 : ℝ) = ∑ j : Fin N, (b j r) ^ 2 := hsum1.symm
      _ ≤ ∑ j : Fin N, (b j r) ^ 2 * (ν j) ^ (2 * p) := by
          refine Finset.sum_le_sum fun j _ ↦ ?_
          have h1 : (1 : ℝ) ≤ (ν j) ^ (2 * p) := one_le_pow₀ (hν_bounds j).1
          nlinarith [sq_nonneg (b j r)]
  have hden_cast : ∀ r : Fin N,
      ((dotProduct (w r) (w r) : ℤ) : ℝ) = (Q : ℝ) ^ (2 * p) * dotProduct (wR r) (wR r) := by
    intro r
    simp only [dotProduct, Int.cast_sum, Int.cast_mul, hw_cast, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [two_mul, pow_add]; ring
  have hnum_cast : ∀ r : Fin N,
      ((dotProduct (w r) (Bint *ᵥ w r) : ℤ) : ℝ) =
        (Q : ℝ) ^ (2 * p + 1) * dotProduct (wR r) (B *ᵥ wR r) := by
    intro r
    simp only [dotProduct, Matrix.mulVec, Int.cast_sum, Int.cast_mul, hw_cast, hBint_cast,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [pow_succ, two_mul, pow_add]; ring
  have hray_eq : ∀ r : Fin N,
      ((dotProduct (w r) (Bint *ᵥ w r) : ℤ) : ℝ) / ((Q : ℝ) * ((dotProduct (w r) (w r) : ℤ) : ℝ)) =
        dotProduct (wR r) (B *ᵥ wR r) / dotProduct (wR r) (wR r) := by
    intro r
    rw [hnum_cast r, hden_cast r]
    have hd_pos : 0 < dotProduct (wR r) (wR r) := lt_of_lt_of_le zero_lt_one (hwR_pos r)
    rw [pow_succ]
    field_simp [hQr.ne', hd_pos.ne']
  refine ⟨?_, ?_, ?_⟩
  · intro r
    have hpos_r : (0 : ℝ) < ((dotProduct (w r) (w r) : ℤ) : ℝ) := by
      rw [hden_cast r]
      have hd_pos : 0 < dotProduct (wR r) (wR r) := lt_of_lt_of_le zero_lt_one (hwR_pos r)
      positivity
    exact_mod_cast hpos_r
  · intro r
    rw [hray_eq r]
    have hd_pos : 0 < dotProduct (wR r) (wR r) := lt_of_lt_of_le zero_lt_one (hwR_pos r)
    rw [sub_le_iff_le_add, div_le_iff₀ hd_pos, (hwr_expand r).1, (hwr_expand r).2, Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    have hle : ν j ≤ lambdaMax hN A hA.1 + μ := by
      dsimp only [ν, lambdaMax]
      linarith [Finset.le_sup' (f := hA.1.eigenvalues) (Finset.mem_univ j)]
    rw [pow_succ (ν j)]
    have hnn : 0 ≤ (b j r) ^ 2 * (ν j) ^ (2 * p) :=
      mul_nonneg (sq_nonneg _) (pow_nonneg (le_trans zero_le_one (hν_bounds j).1) _)
    nlinarith
  · -- Pick `j₀` achieving `lambdaMax` and `r₀` with `(b j₀ r₀)^2 ≥ 1 / N`.
    obtain ⟨j₀, _, hj₀⟩ := Finset.exists_mem_eq_sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hN⟩⟩)
      hA.1.eigenvalues
    have hsum_r : ∑ r : Fin N, (b j₀ r) ^ 2 = 1 := by
      have h := b.orthonormal.1 j₀
      have hsq : ‖b j₀‖ ^ 2 = 1 := by rw [h, one_pow]
      rw [← real_inner_self_eq_norm_sq, ← dotProduct_eq_inner] at hsq
      simpa [dotProduct, sq] using hsq
    have hex_r : ∃ r : Fin N, 1 / (N : ℝ) ≤ (b j₀ r) ^ 2 := by
      by_contra hall
      push Not at hall
      have hlt : ∑ r : Fin N, (b j₀ r) ^ 2 < ∑ _r : Fin N, (1 / (N : ℝ)) :=
        Finset.sum_lt_sum_of_nonempty (Finset.univ_nonempty_iff.mpr ⟨⟨0, hN⟩⟩) fun r _ ↦ hall r
      have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        mul_one_div_cancel hNpos.ne'] at hlt
      linarith
    obtain ⟨r₀, hr₀⟩ := hex_r
    refine ⟨r₀, ?_⟩
    rw [hray_eq r₀]
    set νmax : ℝ := ν j₀
    have hνmax_eq : νmax = lambdaMax hN A hA.1 + μ := by
      dsimp only [νmax, ν, lambdaMax]; rw [← hj₀]
    have hνmax_ge1 : 1 ≤ νmax := (hν_bounds j₀).1
    have hνmax_le : νmax ≤ 3 * (N : ℝ) ^ 2 := by
      have h1 := (hν_bounds j₀).2
      have hN1 : (1 : ℝ) ≤ (N : ℝ) ^ 2 := by
        have : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
        nlinarith
      linarith
    set δ : ℝ := 1 / (subgradParamS N : ℝ)
    have hδ_pos : 0 < δ := by
      have : (0 : ℝ) < (subgradParamS N : ℝ) := Nat.cast_pos.mpr (subgradParamS_pos N)
      positivity
    have hden_ge : (1 / (N : ℝ)) * νmax ^ (2 * p) ≤ dotProduct (wR r₀) (wR r₀) := by
      rw [(hwr_expand r₀).1]
      have h1 : (b j₀ r₀) ^ 2 * νmax ^ (2 * p) ≤
          ∑ j : Fin N, (b j r₀) ^ 2 * (ν j) ^ (2 * p) :=
        Finset.single_le_sum (f := fun j : Fin N ↦ (b j r₀) ^ 2 * (ν j) ^ (2 * p))
          (fun j _ ↦
            mul_nonneg (sq_nonneg _) (pow_nonneg (le_trans zero_le_one (hν_bounds j).1) _))
          (Finset.mem_univ j₀)
      have h2 : (1 / (N : ℝ)) * νmax ^ (2 * p) ≤ (b j₀ r₀) ^ 2 * νmax ^ (2 * p) :=
        mul_le_mul_of_nonneg_right hr₀ (pow_nonneg (by linarith) _)
      exact h2.trans h1
    have hd_pos : 0 < dotProduct (wR r₀) (wR r₀) := lt_of_lt_of_le zero_lt_one (hwR_pos r₀)
    -- Bound the spectral gap `νmax - (wR r₀ ⬝ᵥ B wR r₀) / (wR r₀ ⬝ᵥ wR r₀) ≤ δ`.
    have hgap : νmax - dotProduct (wR r₀) (B *ᵥ wR r₀) / dotProduct (wR r₀) (wR r₀) ≤ δ := by
      rw [show νmax - dotProduct (wR r₀) (B *ᵥ wR r₀) / dotProduct (wR r₀) (wR r₀) =
          (νmax * dotProduct (wR r₀) (wR r₀) - dotProduct (wR r₀) (B *ᵥ wR r₀)) /
            dotProduct (wR r₀) (wR r₀) by field_simp [hd_pos.ne']]
      rw [div_le_iff₀ hd_pos]
      have hdiff_eq : νmax * dotProduct (wR r₀) (wR r₀) - dotProduct (wR r₀) (B *ᵥ wR r₀) =
          ∑ j : Fin N, (b j r₀) ^ 2 * (ν j) ^ (2 * p) * (νmax - ν j) := by
        rw [(hwr_expand r₀).1, (hwr_expand r₀).2, Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [pow_succ]; ring
      rw [hdiff_eq]
      let good := Finset.univ.filter fun j : Fin N ↦ νmax - ν j ≤ δ / 2
      let bad := Finset.univ.filter fun j : Fin N ↦ ¬ (νmax - ν j ≤ δ / 2)
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin N ↦ νmax - ν j ≤ δ / 2)]
      have hgood : ∑ j ∈ good, (b j r₀) ^ 2 * (ν j) ^ (2 * p) * (νmax - ν j) ≤
          (δ / 2) * dotProduct (wR r₀) (wR r₀) := by
        calc ∑ j ∈ good, (b j r₀) ^ 2 * (ν j) ^ (2 * p) * (νmax - ν j)
            ≤ ∑ j ∈ good, (b j r₀) ^ 2 * (ν j) ^ (2 * p) * (δ / 2) := by
              refine Finset.sum_le_sum fun j hj ↦ ?_
              have hle := (Finset.mem_filter.mp hj).2
              have hnn : 0 ≤ (b j r₀) ^ 2 * (ν j) ^ (2 * p) :=
                mul_nonneg (sq_nonneg _) (pow_nonneg (le_trans zero_le_one (hν_bounds j).1) _)
              exact mul_le_mul_of_nonneg_left hle hnn
          _ ≤ ∑ j : Fin N, (b j r₀) ^ 2 * (ν j) ^ (2 * p) * (δ / 2) :=
              Finset.sum_le_univ_sum_of_nonneg fun j ↦
                mul_nonneg (mul_nonneg (sq_nonneg _)
                  (pow_nonneg (le_trans zero_le_one (hν_bounds j).1) _)) (by linarith)
          _ = (δ / 2) * dotProduct (wR r₀) (wR r₀) := by
              rw [(hwr_expand r₀).1, Finset.mul_sum]
              refine Finset.sum_congr rfl fun j _ ↦ by ring
      have hbad : ∑ j ∈ bad, (b j r₀) ^ 2 * (ν j) ^ (2 * p) * (νmax - ν j) ≤
          (δ / 2) * dotProduct (wR r₀) (wR r₀) := by
        have hsum_c : ∑ j ∈ bad, (b j r₀) ^ 2 ≤ 1 := by
          calc ∑ j ∈ bad, (b j r₀) ^ 2
              ≤ ∑ j : Fin N, (b j r₀) ^ 2 := Finset.sum_le_univ_sum_of_nonneg fun _ ↦ sq_nonneg _
            _ = 1 := by
                have h := spectral_norm_sq hA.1 (Pi.single r₀ (1 : ℝ))
                simp_rw [hinner_single r₀] at h
                have h1 : dotProduct (Pi.single r₀ (1 : ℝ)) (Pi.single r₀ (1 : ℝ)) = 1 := by
                  simp only [dotProduct, Pi.single_apply, mul_ite, mul_one, mul_zero,
                    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
                linarith
        have hexp_bound : Real.exp (-(p : ℝ) * δ / νmax) ≤ δ / (2 * (N : ℝ) * νmax) := by
          have hS_le : (subgradParamS N : ℝ) ≤ 128 * (N : ℝ) ^ 2 := by
            have h1 : N * N + 1 ≤ 2 * (N * N) := by nlinarith
            have h2 : subgradParamS N ≤ 128 * (N * N) := by
              unfold subgradParamS tardosMod; nlinarith
            have h3 : (subgradParamS N : ℝ) ≤ 128 * ((N : ℝ) * (N : ℝ)) := by exact_mod_cast h2
            linarith [sq (N : ℝ)]
          have hL_ge : ((5 * Nat.clog 2 N + 10 : ℕ) : ℝ) ≤ (p : ℝ) * δ / νmax := by
            have hmul : νmax * (subgradParamS N : ℝ) ≤ 384 * (N : ℝ) ^ 4 := by
              calc νmax * (subgradParamS N : ℝ)
                  ≤ (3 * (N : ℝ) ^ 2) * (128 * (N : ℝ) ^ 2) :=
                    mul_le_mul hνmax_le hS_le (by positivity) (by positivity)
                _ = 384 * (N : ℝ) ^ 4 := by ring
            have hSpos : (0 : ℝ) < (subgradParamS N : ℝ) := Nat.cast_pos.mpr (subgradParamS_pos N)
            rw [le_div_iff₀ (by linarith : 0 < νmax)]
            dsimp only [p, powerSteps, δ]
            rw [mul_one_div, le_div_iff₀ hSpos]
            push_cast
            have hL_nn : (0 : ℝ) ≤ 5 * (Nat.clog 2 N : ℝ) + 10 := by positivity
            have hstep := mul_le_mul_of_nonneg_left hmul hL_nn
            linarith
          have h2_le_exp : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
          have hpow2 : (2 * (N : ℝ) * νmax) / δ ≤ (2 : ℝ) ^ (5 * Nat.clog 2 N + 10) := by
            have hclog : (N : ℝ) ≤ (2 : ℝ) ^ (Nat.clog 2 N) := by
              exact_mod_cast Nat.le_pow_clog (by decide : 1 < 2) N
            have hN5 : (N : ℝ) ^ 5 ≤ (2 : ℝ) ^ (5 * Nat.clog 2 N) := by
              calc (N : ℝ) ^ 5 ≤ ((2 : ℝ) ^ (Nat.clog 2 N)) ^ 5 :=
                    pow_le_pow_left₀ (Nat.cast_nonneg N) hclog 5
                _ = (2 : ℝ) ^ (5 * Nat.clog 2 N) := by rw [← pow_mul, mul_comm]
            calc (2 * (N : ℝ) * νmax) / δ
                = 2 * (N : ℝ) * νmax * (subgradParamS N : ℝ) := by
                    dsimp only [δ]
                    field_simp [(Nat.cast_pos.mpr (subgradParamS_pos N)).ne']
              _ ≤ 2 * (N : ℝ) * (3 * (N : ℝ) ^ 2) * (128 * (N : ℝ) ^ 2) := by
                  have h1 : 2 * (N : ℝ) * νmax ≤ 2 * (N : ℝ) * (3 * (N : ℝ) ^ 2) := by gcongr
                  exact mul_le_mul h1 hS_le (by positivity) (by positivity)
              _ = 768 * (N : ℝ) ^ 5 := by ring
              _ ≤ 1024 * (2 : ℝ) ^ (5 * Nat.clog 2 N) := by
                  nlinarith [hN5, pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) (5 * Nat.clog 2 N)]
              _ = (2 : ℝ) ^ (5 * Nat.clog 2 N + 10) := by rw [pow_add]; norm_num; ring
          have hexp_ge : (2 * (N : ℝ) * νmax) / δ ≤ Real.exp ((p : ℝ) * δ / νmax) := by
            calc (2 * (N : ℝ) * νmax) / δ
                ≤ (2 : ℝ) ^ (5 * Nat.clog 2 N + 10) := hpow2
              _ ≤ (Real.exp 1) ^ (5 * Nat.clog 2 N + 10) :=
                  pow_le_pow_left₀ (by norm_num) h2_le_exp _
              _ = Real.exp ((5 * Nat.clog 2 N + 10 : ℕ) : ℝ) := by
                  rw [← Real.exp_natCast_mul, mul_one]
              _ ≤ Real.exp ((p : ℝ) * δ / νmax) := Real.exp_le_exp.mpr hL_ge
          have hpos_lhs : 0 < 2 * (N : ℝ) * νmax := by
            have : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
            positivity
          rw [show -(p : ℝ) * δ / νmax = -((p : ℝ) * δ / νmax) by ring, Real.exp_neg,
            inv_le_comm₀ (Real.exp_pos _) (div_pos hδ_pos hpos_lhs), inv_div]
          exact hexp_ge
        have hterm_bad : ∀ j ∈ bad,
            (b j r₀) ^ 2 * (ν j) ^ (2 * p) * (νmax - ν j) ≤
              (b j r₀) ^ 2 * (νmax ^ (2 * p) * Real.exp (-(p : ℝ) * δ / νmax) * νmax) := by
          intro j hj
          have hgt : δ / 2 < νmax - ν j := not_le.mp (Finset.mem_filter.mp hj).2
          have hν_le_exp : ν j ≤ νmax * Real.exp (-(δ / (2 * νmax))) := by
            have h1 : ν j ≤ νmax * (1 - δ / (2 * νmax)) := by
              have hmul : νmax * (1 - δ / (2 * νmax)) = νmax - δ / 2 := by
                field_simp [(by linarith : νmax ≠ 0)]
              linarith
            have h2 : 1 - δ / (2 * νmax) ≤ Real.exp (-(δ / (2 * νmax))) := by
              linarith [Real.add_one_le_exp (-(δ / (2 * νmax)))]
            exact h1.trans (mul_le_mul_of_nonneg_left h2 (by linarith))
          have hpow_le : (ν j) ^ (2 * p) ≤ νmax ^ (2 * p) * Real.exp (-(p : ℝ) * δ / νmax) := by
            calc (ν j) ^ (2 * p)
                ≤ (νmax * Real.exp (-(δ / (2 * νmax)))) ^ (2 * p) :=
                  pow_le_pow_left₀ (le_trans zero_le_one (hν_bounds j).1) hν_le_exp _
              _ = νmax ^ (2 * p) * (Real.exp (-(δ / (2 * νmax)))) ^ (2 * p) := mul_pow _ _ _
              _ = νmax ^ (2 * p) * Real.exp (-(p : ℝ) * δ / νmax) := by
                  rw [← Real.exp_natCast_mul]; congr 2; push_cast; ring
          have hgap_le : νmax - ν j ≤ νmax := by linarith [(hν_bounds j).1]
          have h1 : (ν j) ^ (2 * p) * (νmax - ν j) ≤
              νmax ^ (2 * p) * Real.exp (-(p : ℝ) * δ / νmax) * νmax :=
            mul_le_mul hpow_le hgap_le (by linarith) (by positivity)
          have h2 := mul_le_mul_of_nonneg_left h1 (sq_nonneg (b j r₀))
          linarith
        calc ∑ j ∈ bad, (b j r₀) ^ 2 * (ν j) ^ (2 * p) * (νmax - ν j)
            ≤ ∑ j ∈ bad, (b j r₀) ^ 2 *
                (νmax ^ (2 * p) * Real.exp (-(p : ℝ) * δ / νmax) * νmax) :=
              Finset.sum_le_sum hterm_bad
          _ = (∑ j ∈ bad, (b j r₀) ^ 2) *
                (νmax ^ (2 * p) * Real.exp (-(p : ℝ) * δ / νmax) * νmax) :=
              (Finset.sum_mul _ _ _).symm
          _ ≤ 1 * (νmax ^ (2 * p) * Real.exp (-(p : ℝ) * δ / νmax) * νmax) :=
              mul_le_mul_of_nonneg_right hsum_c (by positivity)
          _ ≤ νmax ^ (2 * p) * (δ / (2 * (N : ℝ) * νmax)) * νmax := by
              rw [one_mul]
              have := mul_le_mul_of_nonneg_left hexp_bound
                (pow_nonneg (by linarith : 0 ≤ νmax) (2 * p))
              exact mul_le_mul_of_nonneg_right this (by linarith)
          _ = (δ / 2) * ((1 / (N : ℝ)) * νmax ^ (2 * p)) := by
              have hNne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
              have hνne : νmax ≠ 0 := by linarith
              field_simp [hNne, hνne]
          _ ≤ (δ / 2) * dotProduct (wR r₀) (wR r₀) :=
              mul_le_mul_of_nonneg_left hden_ge (by linarith)
      linarith
    rw [hνmax_eq] at hgap
    linarith

/-! ### 4. Integer-Grid Projected Subgradient Descent Convergence -/

/-- One abstract step of integer-grid projected subgradient descent on `Fin N`: given any nonzero
integer vector `w` whose Rayleigh quotient approximates `lambdaMax` within `1 / subgradParamS N`,
update the integer matrix `Aint` on the `1 / Q` grid and return the rounded Rayleigh estimate. -/
theorem subgrad_step_progress {N : ℕ} (hN : 0 < N) {H : SimpleGraph (Fin N)}
    [DecidableRel H.Adj] (Aint : Matrix (Fin N) (Fin N) ℤ) (w : Fin N → ℤ)
    (hA : (Matrix.of fun i j ↦ (Aint i j : ℝ) / (subgradParamQ N : ℝ)) ∈ feasibleMatrixSet H)
    (hw_pos : 0 < dotProduct w w)
    (hray_lo : lambdaMax hN _ hA.1 - 1 / (subgradParamS N : ℝ) ≤
      ((dotProduct w ((Aint + ((subgradParamQ N * spectralShift N : ℕ) : ℤ) •
          (1 : Matrix (Fin N) (Fin N) ℤ)) *ᵥ w) : ℤ) : ℝ) /
        ((subgradParamQ N : ℝ) * ((dotProduct w w : ℤ) : ℝ)) - (spectralShift N : ℝ))
    (hray_hi :
      ((dotProduct w ((Aint + ((subgradParamQ N * spectralShift N : ℕ) : ℤ) •
          (1 : Matrix (Fin N) (Fin N) ℤ)) *ᵥ w) : ℤ) : ℝ) /
        ((subgradParamQ N : ℝ) * ((dotProduct w w : ℤ) : ℝ)) - (spectralShift N : ℝ) ≤
      lambdaMax hN _ hA.1) :
    let Q := subgradParamQ N
    let S := subgradParamS N
    let Bint := Aint + ((Q * spectralShift N : ℕ) : ℤ) • (1 : Matrix (Fin N) (Fin N) ℤ)
    let den : ℕ := (dotProduct w w).toNat
    let rEst : ℤ := truncDiv (dotProduct w (Bint *ᵥ w)) den - ((Q * spectralShift N : ℕ) : ℤ)
    let Aint' : Matrix (Fin N) (Fin N) ℤ := Matrix.of fun i j ↦
      if i = j ∨ H.Adj i j then (Q : ℤ)
      else clampInt (-((Q * N : ℕ) : ℤ)) ((Q * N : ℕ) : ℤ)
        (Aint i j - truncDiv ((Q : ℤ) * w i * w j) (S * den))
    let A : Matrix (Fin N) (Fin N) ℝ := Matrix.of fun i j ↦ (Aint i j : ℝ) / (Q : ℝ)
    let A' : Matrix (Fin N) (Fin N) ℝ := Matrix.of fun i j ↦ (Aint' i j : ℝ) / (Q : ℝ)
    A' ∈ feasibleMatrixSet H ∧
    (0 ≤ rEst ∧ rEst ≤ ((Q * (N * N) : ℕ) : ℤ)) ∧
    (lambdaMax hN A hA.1 - 1 / (S : ℝ) - 1 / (Q : ℝ) ≤ (rEst : ℝ) / (Q : ℝ) ∧
      (rEst : ℝ) / (Q : ℝ) ≤ lambdaMax hN A hA.1) ∧
    (∀ Astar : Matrix (Fin N) (Fin N) ℝ, ∀ hStar : Astar ∈ feasibleMatrixSet H,
      ∑ i : Fin N, ∑ j : Fin N, (A' i j - Astar i j) ^ 2 ≤
        (∑ i : Fin N, ∑ j : Fin N, (A i j - Astar i j) ^ 2) -
          (2 / (S : ℝ)) * (lambdaMax hN A hA.1 - lambdaMax hN Astar hStar.1) +
          (2 / (S : ℝ)) * (1 / (S : ℝ) + 2 * (N : ℝ) ^ 3 * (S : ℝ) / (Q : ℝ) +
            1 / (S : ℝ) + (N : ℝ) ^ 2 * (S : ℝ) / (Q : ℝ) ^ 2)) := by
  intro Q S Bint den rEst Aint' A A'
  have hQpos : 0 < Q := subgradParamQ_pos hN
  have hSpos : 0 < S := subgradParamS_pos N
  have hQr : (0 : ℝ) < (Q : ℝ) := Nat.cast_pos.mpr hQpos
  have hSr : (0 : ℝ) < (S : ℝ) := Nat.cast_pos.mpr hSpos
  have hden_eq : (den : ℤ) = dotProduct w w := Int.toNat_of_nonneg hw_pos.le
  have hden_pos : 0 < den := by omega
  have hden_r : (den : ℝ) = ((dotProduct w w : ℤ) : ℝ) := by exact_mod_cast hden_eq
  have hden_rpos : (0 : ℝ) < (den : ℝ) := Nat.cast_pos.mpr hden_pos
  have hA_bounds := lambdaMax_bounds_of_mem hN hA
  -- 1. Feasibility of `A'`.
  have hA'_mem : A' ∈ feasibleMatrixSet H := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · ext i j
      simp only [Matrix.conjTranspose_apply, star_trivial, A', Aint', Matrix.of_apply]
      have hsymA : Aint j i = Aint i j := by
        have h := congrFun (congrFun hA.1 i) j
        simp only [Matrix.conjTranspose_apply, star_trivial, Matrix.of_apply] at h
        have h1 : (Aint j i : ℝ) = (Aint i j : ℝ) := (div_left_inj₀ hQr.ne').mp h
        exact_mod_cast h1
      have hmul : (Q : ℤ) * w j * w i = (Q : ℤ) * w i * w j := by ring
      by_cases h : j = i ∨ H.Adj j i
      · have h' : i = j ∨ H.Adj i j := h.imp Eq.symm SimpleGraph.Adj.symm
        simp [h, h']
      · have h' : ¬ (i = j ∨ H.Adj i j) := fun h1 ↦ h (h1.imp Eq.symm SimpleGraph.Adj.symm)
        simp [h, h', hsymA, hmul]
    · intro i; simp [A', Aint', hQr.ne']
    · intro i j hij; simp [A', Aint', hij, hQr.ne']
    · intro i j
      simp only [A', Aint', Matrix.of_apply, abs_div, abs_of_pos hQr, div_le_iff₀ hQr]
      split_ifs
      · simp only [Int.cast_natCast, abs_of_pos hQr]
        have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
        nlinarith
      · have hle : -((Q * N : ℕ) : ℤ) ≤ ((Q * N : ℕ) : ℤ) := by omega
        set cval : ℤ := clampInt (-((Q * N : ℕ) : ℤ)) ((Q * N : ℕ) : ℤ)
          (Aint i j - truncDiv ((Q : ℤ) * w i * w j) (S * den))
        have hb : -((Q * N : ℕ) : ℤ) ≤ cval ∧ cval ≤ ((Q * N : ℕ) : ℤ) :=
          clampInt_bounds hle _
        have h1 : (-((Q * N : ℕ) : ℤ) : ℝ) ≤ (cval : ℝ) := by exact_mod_cast hb.1
        have h2 : (cval : ℝ) ≤ (((Q * N : ℕ) : ℤ) : ℝ) := by exact_mod_cast hb.2
        push_cast at h1 h2
        rw [abs_le]
        exact ⟨by linarith, by linarith⟩
  -- 2. Bounds on `rEst`.
  have hnum_nonneg : 0 ≤ dotProduct w (Bint *ᵥ w) := by
    have h1 : 1 - 1 / (S : ℝ) ≤
        ((dotProduct w (Bint *ᵥ w) : ℤ) : ℝ) / ((Q : ℝ) * ((dotProduct w w : ℤ) : ℝ)) -
          (spectralShift N : ℝ) := by linarith [hA_bounds.1]
    have hS64 : (64 : ℝ) ≤ (S : ℝ) := by
      have : 64 ≤ S := by unfold S subgradParamS tardosMod; omega
      exact_mod_cast this
    have hpos : (0 : ℝ) <
        ((dotProduct w (Bint *ᵥ w) : ℤ) : ℝ) / ((Q : ℝ) * ((dotProduct w w : ℤ) : ℝ)) := by
      have hdiv : 1 / (S : ℝ) ≤ 1 / 64 := by
        rw [div_le_div_iff₀ hSr (by norm_num)]; linarith
      have hμ_nn : (0 : ℝ) ≤ (spectralShift N : ℝ) := Nat.cast_nonneg _
      linarith
    have hdenQ : (0 : ℝ) < (Q : ℝ) * ((dotProduct w w : ℤ) : ℝ) := by rw [← hden_r]; positivity
    have hnum_r : (0 : ℝ) < ((dotProduct w (Bint *ᵥ w) : ℤ) : ℝ) :=
      (div_pos_iff_of_pos_right hdenQ).mp hpos
    exact_mod_cast hnum_r.le
  have hrEst_div_hi : (rEst : ℝ) / (Q : ℝ) ≤ lambdaMax hN A hA.1 := by
    have h1 := truncDiv_le_div_of_nonneg hnum_nonneg hden_pos
    have h2 : (rEst : ℝ) / (Q : ℝ) ≤
        ((dotProduct w (Bint *ᵥ w) : ℤ) : ℝ) / ((Q : ℝ) * ((dotProduct w w : ℤ) : ℝ)) -
          (spectralShift N : ℝ) := by
      dsimp only [rEst]
      push_cast
      rw [sub_div, mul_div_cancel_left₀ _ hQr.ne', ← hden_r]
      have : (truncDiv (dotProduct w (Bint *ᵥ w)) den : ℝ) / (Q : ℝ) ≤
          ((dotProduct w (Bint *ᵥ w) : ℤ) : ℝ) / (den : ℝ) / (Q : ℝ) :=
        div_le_div_of_nonneg_right h1 hQr.le
      have heq : ((dotProduct w (Bint *ᵥ w) : ℤ) : ℝ) / (den : ℝ) / (Q : ℝ) =
          ((dotProduct w (Bint *ᵥ w) : ℤ) : ℝ) / ((Q : ℝ) * (den : ℝ)) := by
        rw [div_div, mul_comm]
      linarith
    exact h2.trans hray_hi
  have hrEst_div_lo : lambdaMax hN A hA.1 - 1 / (S : ℝ) - 1 / (Q : ℝ) ≤ (rEst : ℝ) / (Q : ℝ) := by
    have h1 := (abs_le.mp (abs_truncDiv_sub_div_le_one (dotProduct w (Bint *ᵥ w)) hden_pos)).1
    have h2 : ((dotProduct w (Bint *ᵥ w) : ℤ) : ℝ) / ((Q : ℝ) * ((dotProduct w w : ℤ) : ℝ)) -
          (spectralShift N : ℝ) - 1 / (Q : ℝ) ≤ (rEst : ℝ) / (Q : ℝ) := by
      dsimp only [rEst]
      push_cast
      rw [sub_div, mul_div_cancel_left₀ _ hQr.ne', ← hden_r]
      have h3 : (((dotProduct w (Bint *ᵥ w) : ℤ) : ℝ) / (den : ℝ) - 1) / (Q : ℝ) ≤
          (truncDiv (dotProduct w (Bint *ᵥ w)) den : ℝ) / (Q : ℝ) :=
        div_le_div_of_nonneg_right (by linarith) hQr.le
      have heq : (((dotProduct w (Bint *ᵥ w) : ℤ) : ℝ) / (den : ℝ) - 1) / (Q : ℝ) =
          ((dotProduct w (Bint *ᵥ w) : ℤ) : ℝ) / ((Q : ℝ) * (den : ℝ)) - 1 / (Q : ℝ) := by
        rw [sub_div, div_div, mul_comm (den : ℝ) (Q : ℝ)]
      linarith
    linarith
  have hrEst_bounds : 0 ≤ rEst ∧ rEst ≤ ((Q * (N * N) : ℕ) : ℤ) := by
    constructor
    · have hS64 : (64 : ℝ) ≤ (S : ℝ) := by
        have : 64 ≤ S := by unfold S subgradParamS tardosMod; omega
        exact_mod_cast this
      have hQ64 : (64 : ℝ) ≤ (Q : ℝ) := by
        have : 64 ≤ Q := by
          have h1 : 1 ≤ N ^ 3 := one_le_pow₀ hN
          have h2 : 1 ≤ S ^ 2 := one_le_pow₀ hSpos
          unfold Q subgradParamQ; nlinarith
        exact_mod_cast this
      have h1 : 1 / (S : ℝ) ≤ 1 / 64 := by rw [div_le_div_iff₀ hSr (by norm_num)]; linarith
      have h2 : 1 / (Q : ℝ) ≤ 1 / 64 := by rw [div_le_div_iff₀ hQr (by norm_num)]; linarith
      have hr0 : (0 : ℝ) ≤ (rEst : ℝ) / (Q : ℝ) := by linarith [hA_bounds.1]
      have hr0' : (0 : ℝ) ≤ (rEst : ℝ) := (div_nonneg_iff.mp hr0).elim (fun h ↦ h.1)
        (fun h ↦ by linarith)
      exact_mod_cast hr0'
    · have h1 : (rEst : ℝ) ≤ (Q : ℝ) * (N : ℝ) ^ 2 := by
        have := hrEst_div_hi.trans hA_bounds.2
        exact (div_le_iff₀ hQr).mp this |>.trans_eq (by ring)
      have h2 : (Q : ℝ) * (N : ℝ) ^ 2 = ((Q * (N * N) : ℕ) : ℝ) := by push_cast; ring
      rw [h2] at h1
      exact_mod_cast h1
  -- 3. Projected subgradient progress bound.
  refine ⟨hA'_mem, hrEst_bounds, ⟨hrEst_div_lo, hrEst_div_hi⟩, ?_⟩
  intro Astar hStar
  -- Define exact step `η g` and rounding error `e`.
  let g : Matrix (Fin N) (Fin N) ℝ := Matrix.of fun i j ↦
    ((w i : ℝ) * (w j : ℝ)) / (den : ℝ)
  let Δ : Matrix (Fin N) (Fin N) ℝ := Matrix.of fun i j ↦
    (truncDiv ((Q : ℤ) * w i * w j) (S * den) : ℝ) / (Q : ℝ)
  let err : Matrix (Fin N) (Fin N) ℝ := Matrix.of fun i j ↦ Δ i j - (1 / (S : ℝ)) * g i j
  -- Coordinatewise projection contraction.
  have hproj : ∑ i : Fin N, ∑ j : Fin N, (A' i j - Astar i j) ^ 2 ≤
      ∑ i : Fin N, ∑ j : Fin N, ((A i j - Δ i j) - Astar i j) ^ 2 := by
    refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
    simp only [A', Aint', A, Δ, Matrix.of_apply]
    by_cases hpin : i = j ∨ H.Adj i j
    · simp only [hpin, ↓reduceIte, Int.cast_natCast, div_self hQr.ne']
      have hstar1 : Astar i j = 1 := hpin.elim (fun h ↦ h ▸ hStar.2.1 i) (hStar.2.2.1 i j)
      rw [hstar1, sub_self, zero_pow two_ne_zero]
      exact sq_nonneg _
    · simp only [hpin, ↓reduceIte]
      have hstar_b : -((Q : ℝ) * (N : ℝ)) ≤ (Q : ℝ) * Astar i j ∧
          (Q : ℝ) * Astar i j ≤ (Q : ℝ) * (N : ℝ) := by
        have hab := abs_le.mp (hStar.2.2.2 i j)
        constructor <;> nlinarith
      have hcl := clampInt_sq_le (lo := -((Q * N : ℕ) : ℤ)) (hi := ((Q * N : ℕ) : ℤ))
        (z := Aint i j - truncDiv ((Q : ℤ) * w i * w j) (S * den))
        (y := (Q : ℝ) * Astar i j)
        (by push_cast; linarith [hstar_b.1]) (by push_cast; linarith [hstar_b.2])
      have hdiv := div_le_div_of_nonneg_right hcl (sq_nonneg (Q : ℝ))
      have hL : ((clampInt (-((Q * N : ℕ) : ℤ)) ((Q * N : ℕ) : ℤ)
            (Aint i j - truncDiv ((Q : ℤ) * w i * w j) (S * den)) : ℝ) -
            (Q : ℝ) * Astar i j) ^ 2 / (Q : ℝ) ^ 2 =
          ((clampInt (-((Q * N : ℕ) : ℤ)) ((Q * N : ℕ) : ℤ)
            (Aint i j - truncDiv ((Q : ℤ) * w i * w j) (S * den)) : ℝ) / (Q : ℝ) -
            Astar i j) ^ 2 := by field_simp [hQr.ne']
      have hR : (((Aint i j - truncDiv ((Q : ℤ) * w i * w j) (S * den) : ℤ) : ℝ) -
            (Q : ℝ) * Astar i j) ^ 2 / (Q : ℝ) ^ 2 =
          ((Aint i j : ℝ) / (Q : ℝ) -
            (truncDiv ((Q : ℤ) * w i * w j) (S * den) : ℝ) / (Q : ℝ) - Astar i j) ^ 2 := by
        push_cast; field_simp [hQr.ne']
      linarith
  -- Error entry bound `|err i j| ≤ 1 / Q`.
  have herr_abs : ∀ i j : Fin N, |err i j| ≤ 1 / (Q : ℝ) := by
    intro i j
    have h1 := abs_truncDiv_sub_div_le_one ((Q : ℤ) * w i * w j) (Nat.mul_pos hSpos hden_pos)
    have h2 : err i j =
        ((truncDiv ((Q : ℤ) * w i * w j) (S * den) : ℝ) -
          (((Q : ℤ) * w i * w j : ℤ) : ℝ) / ((S * den : ℕ) : ℝ)) / (Q : ℝ) := by
      dsimp only [err, Δ, g, Matrix.of_apply]
      push_cast
      field_simp [hQr.ne', hSr.ne', hden_rpos.ne']
    rw [h2, abs_div, abs_of_pos hQr]
    exact div_le_div_of_nonneg_right h1 hQr.le
  -- Subgradient inner product lower bound.
  have hg_inner : lambdaMax hN A hA.1 - lambdaMax hN Astar hStar.1 - 1 / (S : ℝ) ≤
      ∑ i : Fin N, ∑ j : Fin N, g i j * (A i j - Astar i j) := by
    let wr : Fin N → ℝ := fun i ↦ (w i : ℝ)
    have hww : dotProduct wr wr = (den : ℝ) := by
      rw [hden_r]; simp [dotProduct, wr]
    have hA_quad : ∑ i : Fin N, ∑ j : Fin N, g i j * A i j =
        dotProduct wr (A *ᵥ wr) / (den : ℝ) := by
      simp only [g, Matrix.of_apply, dotProduct, Matrix.mulVec, Finset.mul_sum, Finset.sum_div]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      dsimp only [wr]; ring
    have hStar_quad : ∑ i : Fin N, ∑ j : Fin N, g i j * Astar i j =
        dotProduct wr (Astar *ᵥ wr) / (den : ℝ) := by
      simp only [g, Matrix.of_apply, dotProduct, Matrix.mulVec, Finset.mul_sum, Finset.sum_div]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      dsimp only [wr]; ring
    have hStar_le : dotProduct wr (Astar *ᵥ wr) / (den : ℝ) ≤ lambdaMax hN Astar hStar.1 := by
      rw [div_le_iff₀ hden_rpos, ← hww]
      exact rayleigh_le_lambdaMax hN hStar.1 wr
    have hA_eq : dotProduct wr (A *ᵥ wr) / (den : ℝ) =
        ((dotProduct w (Bint *ᵥ w) : ℤ) : ℝ) / ((Q : ℝ) * ((dotProduct w w : ℤ) : ℝ)) -
          (spectralShift N : ℝ) := by
      have hB_quad : ((dotProduct w (Bint *ᵥ w) : ℤ) : ℝ) =
          (Q : ℝ) * dotProduct wr (A *ᵥ wr) + (Q : ℝ) * (spectralShift N : ℝ) * (den : ℝ) := by
        rw [← hww]
        simp only [dotProduct, Matrix.mulVec, Bint, A, wr, Matrix.add_apply, Matrix.smul_apply,
          Matrix.one_apply, Matrix.of_apply, smul_eq_mul, Int.cast_sum, Int.cast_mul, Int.cast_add,
          Int.cast_natCast, Finset.mul_sum]
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hdiag : (Q : ℝ) * (spectralShift N : ℝ) * ((w i : ℝ) * (w i : ℝ)) =
            ∑ j : Fin N, (w i : ℝ) * ((if i = j then (Q : ℝ) * (spectralShift N : ℝ) else 0) *
              (w j : ℝ)) := by
          simp only [ite_mul, zero_mul, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ,
            ↓reduceIte]
          ring
        rw [hdiag, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        split_ifs <;> field_simp [hQr.ne'] <;> push_cast <;> ring
      rw [hB_quad, ← hden_r]
      field_simp [hQr.ne', hden_rpos.ne']
      ring
    have hsplit : ∑ i : Fin N, ∑ j : Fin N, g i j * (A i j - Astar i j) =
        (∑ i : Fin N, ∑ j : Fin N, g i j * A i j) -
        (∑ i : Fin N, ∑ j : Fin N, g i j * Astar i j) := by
      simp_rw [mul_sub, Finset.sum_sub_distrib]
    rw [hsplit, hA_quad, hStar_quad, hA_eq]
    linarith
  -- Bound `|∑ i j, err i j * (A i j - Astar i j)| ≤ 2 N^3 / Q`.
  have herr_inner : |∑ i : Fin N, ∑ j : Fin N, err i j * (A i j - Astar i j)| ≤
      2 * (N : ℝ) ^ 3 / (Q : ℝ) := by
    calc |∑ i : Fin N, ∑ j : Fin N, err i j * (A i j - Astar i j)|
        ≤ ∑ i : Fin N, |∑ j : Fin N, err i j * (A i j - Astar i j)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i : Fin N, ∑ j : Fin N, |err i j * (A i j - Astar i j)| :=
          Finset.sum_le_sum fun i _ ↦ Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i : Fin N, ∑ _j : Fin N, (1 / (Q : ℝ)) * (2 * (N : ℝ)) := by
          refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
          rw [abs_mul]
          have hdiff : |A i j - Astar i j| ≤ 2 * (N : ℝ) := by
            have h1 := abs_le.mp (hA.2.2.2 i j)
            have h2 := abs_le.mp (hStar.2.2.2 i j)
            rw [abs_le]; constructor <;> linarith
          exact mul_le_mul (herr_abs i j) hdiff (abs_nonneg _) (by positivity)
      _ = 2 * (N : ℝ) ^ 3 / (Q : ℝ) := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          ring
  -- Bound `∑ i j, Δ i j ^ 2 ≤ 2 / S^2 + 2 N^2 / Q^2`.
  have hΔ_sq : ∑ i : Fin N, ∑ j : Fin N, (Δ i j) ^ 2 ≤
      2 / (S : ℝ) ^ 2 + 2 * (N : ℝ) ^ 2 / (Q : ℝ) ^ 2 := by
    have hg_sq : ∑ i : Fin N, ∑ j : Fin N, (g i j) ^ 2 = 1 := by
      have hww : ∑ i : Fin N, (w i : ℝ) ^ 2 = (den : ℝ) := by
        rw [hden_r]; simp [dotProduct, sq]
      have h1 : ∑ i : Fin N, ∑ j : Fin N, (g i j) ^ 2 =
          (∑ i : Fin N, (w i : ℝ) ^ 2) * (∑ j : Fin N, (w j : ℝ) ^ 2) / (den : ℝ) ^ 2 := by
        rw [Finset.sum_mul, Finset.sum_div]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.mul_sum, Finset.sum_div]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        dsimp only [g, Matrix.of_apply]; ring
      rw [h1, hww]
      field_simp [hden_rpos.ne']
    have herr_sq : ∑ i : Fin N, ∑ j : Fin N, (err i j) ^ 2 ≤ (N : ℝ) ^ 2 / (Q : ℝ) ^ 2 := by
      calc ∑ i : Fin N, ∑ j : Fin N, (err i j) ^ 2
          ≤ ∑ _i : Fin N, ∑ _j : Fin N, (1 / (Q : ℝ)) ^ 2 := by
            refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
            rw [← sq_abs (err i j)]
            exact pow_le_pow_left₀ (abs_nonneg _) (herr_abs i j) 2
        _ = (N : ℝ) ^ 2 / (Q : ℝ) ^ 2 := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            ring
    calc ∑ i : Fin N, ∑ j : Fin N, (Δ i j) ^ 2
        ≤ ∑ i : Fin N, ∑ j : Fin N,
            (2 * ((1 / (S : ℝ)) * g i j) ^ 2 + 2 * (err i j) ^ 2) := by
          refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
          have hEq : Δ i j = (1 / (S : ℝ)) * g i j + err i j := by
            dsimp only [err, Matrix.of_apply]; ring
          rw [hEq]
          nlinarith [sq_nonneg ((1 / (S : ℝ)) * g i j - err i j)]
      _ = (2 / (S : ℝ) ^ 2) * (∑ i : Fin N, ∑ j : Fin N, (g i j) ^ 2) +
            2 * (∑ i : Fin N, ∑ j : Fin N, (err i j) ^ 2) := by
          simp_rw [Finset.sum_add_distrib]
          congr 1
          · rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ ↦ by ring
          · rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [Finset.mul_sum]
      _ ≤ 2 / (S : ℝ) ^ 2 + 2 * (N : ℝ) ^ 2 / (Q : ℝ) ^ 2 := by
          rw [hg_sq, mul_one]
          linarith [show 2 * ((N : ℝ) ^ 2 / (Q : ℝ) ^ 2) = 2 * (N : ℝ) ^ 2 / (Q : ℝ) ^ 2 by ring]
  -- Expand `∑ i j, ((A i j - Δ i j) - Astar i j)^2` and combine.
  have hexpand : ∑ i : Fin N, ∑ j : Fin N, ((A i j - Δ i j) - Astar i j) ^ 2 =
      (∑ i : Fin N, ∑ j : Fin N, (A i j - Astar i j) ^ 2) -
      (2 / (S : ℝ)) * (∑ i : Fin N, ∑ j : Fin N, g i j * (A i j - Astar i j)) -
      2 * (∑ i : Fin N, ∑ j : Fin N, err i j * (A i j - Astar i j)) +
      (∑ i : Fin N, ∑ j : Fin N, (Δ i j) ^ 2) := by
    have hterm : ∀ i j : Fin N,
        ((A i j - Δ i j) - Astar i j) ^ 2 =
          (A i j - Astar i j) ^ 2 - (2 / (S : ℝ)) * (g i j * (A i j - Astar i j)) -
          2 * (err i j * (A i j - Astar i j)) + (Δ i j) ^ 2 := by
      intro i j
      have hEq : Δ i j = (1 / (S : ℝ)) * g i j + err i j := by
        dsimp only [err, Matrix.of_apply]; ring
      linear_combination -2 * (A i j - Astar i j) * hEq
    simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  have herr_lo : -(2 * (N : ℝ) ^ 3 / (Q : ℝ)) ≤
      ∑ i : Fin N, ∑ j : Fin N, err i j * (A i j - Astar i j) := (abs_le.mp herr_inner).1
  have halg : (2 / (S : ℝ)) * (1 / (S : ℝ) + 2 * (N : ℝ) ^ 3 * (S : ℝ) / (Q : ℝ) +
        1 / (S : ℝ) + (N : ℝ) ^ 2 * (S : ℝ) / (Q : ℝ) ^ 2) =
      (2 / (S : ℝ)) * (1 / (S : ℝ)) + 2 * (2 * (N : ℝ) ^ 3 / (Q : ℝ)) +
        (2 / (S : ℝ) ^ 2 + 2 * (N : ℝ) ^ 2 / (Q : ℝ) ^ 2) := by
    field_simp [hSr.ne', hQr.ne']
    ring
  have hmul_g := mul_le_mul_of_nonneg_left hg_inner (by positivity : (0 : ℝ) ≤ 2 / (S : ℝ))
  calc ∑ i : Fin N, ∑ j : Fin N, (A' i j - Astar i j) ^ 2
      ≤ ∑ i : Fin N, ∑ j : Fin N, ((A i j - Δ i j) - Astar i j) ^ 2 := hproj
    _ = (∑ i : Fin N, ∑ j : Fin N, (A i j - Astar i j) ^ 2) -
          (2 / (S : ℝ)) * (∑ i : Fin N, ∑ j : Fin N, g i j * (A i j - Astar i j)) -
          2 * (∑ i : Fin N, ∑ j : Fin N, err i j * (A i j - Astar i j)) +
          (∑ i : Fin N, ∑ j : Fin N, (Δ i j) ^ 2) := hexpand
    _ ≤ (∑ i : Fin N, ∑ j : Fin N, (A i j - Astar i j) ^ 2) -
          (2 / (S : ℝ)) * (lambdaMax hN A hA.1 - lambdaMax hN Astar hStar.1) +
          (2 / (S : ℝ)) * (1 / (S : ℝ) + 2 * (N : ℝ) ^ 3 * (S : ℝ) / (Q : ℝ) +
            1 / (S : ℝ) + (N : ℝ) ^ 2 * (S : ℝ) / (Q : ℝ) ^ 2) := by
        rw [halg]; linarith

/-- Complete convergence theorem for `T = subgradSteps N` steps of integer-grid projected
subgradient descent: if a trajectory `(Aint_t, bestEst_t)` obeys the recurrence of
`subgrad_step_progress` starting from `Aint_0 = Q • J` and `bestEst_0 = Q * N²`, then
`|(bestEst_T : ℝ) / Q - phiTheta hN H| ≤ 1 / (8 * tardosMod N)`. -/
theorem subgradIter_approx_phiTheta {N : ℕ} (hN : 0 < N) {H : SimpleGraph (Fin N)}
    [DecidableRel H.Adj]
    (Aint : ℕ → Matrix (Fin N) (Fin N) ℤ)
    (bestEst : ℕ → ℤ)
    (hA0 : Aint 0 = Matrix.of fun _ _ ↦ (subgradParamQ N : ℤ))
    (hB0 : bestEst 0 = ((subgradParamQ N * (N * N) : ℕ) : ℤ))
    (hstep : ∀ t < subgradSteps N,
      ∀ hA : (Matrix.of fun i j ↦ (Aint t i j : ℝ) / (subgradParamQ N : ℝ)) ∈ feasibleMatrixSet H,
      ∃ w : Fin N → ℤ,
        0 < dotProduct w w ∧
        (lambdaMax hN _ hA.1 - 1 / (subgradParamS N : ℝ) ≤
          ((dotProduct w
            ((Aint t + ((subgradParamQ N * spectralShift N : ℕ) : ℤ) •
              (1 : Matrix (Fin N) (Fin N) ℤ)) *ᵥ w) : ℤ) : ℝ) /
            ((subgradParamQ N : ℝ) * ((dotProduct w w : ℤ) : ℝ)) - (spectralShift N : ℝ)) ∧
        (((dotProduct w
            ((Aint t + ((subgradParamQ N * spectralShift N : ℕ) : ℤ) •
              (1 : Matrix (Fin N) (Fin N) ℤ)) *ᵥ w) : ℤ) : ℝ) /
            ((subgradParamQ N : ℝ) * ((dotProduct w w : ℤ) : ℝ)) - (spectralShift N : ℝ) ≤
          lambdaMax hN _ hA.1) ∧
        (Aint (t + 1) = Matrix.of fun i j ↦
          if i = j ∨ H.Adj i j then (subgradParamQ N : ℤ)
          else clampInt (-((subgradParamQ N * N : ℕ) : ℤ)) ((subgradParamQ N * N : ℕ) : ℤ)
            (Aint t i j - truncDiv ((subgradParamQ N : ℤ) * w i * w j)
              (subgradParamS N * (dotProduct w w).toNat))) ∧
        (let rEst := truncDiv
            (dotProduct w
              ((Aint t + ((subgradParamQ N * spectralShift N : ℕ) : ℤ) •
                (1 : Matrix (Fin N) (Fin N) ℤ)) *ᵥ w))
            (dotProduct w w).toNat - ((subgradParamQ N * spectralShift N : ℕ) : ℤ)
         bestEst (t + 1) = min (bestEst t) rEst)) :
    |(bestEst (subgradSteps N) : ℝ) / (subgradParamQ N : ℝ) - phiTheta hN H| ≤
      1 / (8 * (tardosMod N : ℝ)) := by
  set Q := subgradParamQ N
  set S := subgradParamS N
  set T := subgradSteps N
  let A : ℕ → Matrix (Fin N) (Fin N) ℝ := fun t ↦ Matrix.of fun i j ↦ (Aint t i j : ℝ) / (Q : ℝ)
  have hQpos : 0 < Q := subgradParamQ_pos hN
  have hSpos : 0 < S := subgradParamS_pos N
  have hTpos : 0 < T := subgradSteps_pos hN
  have hQr : (0 : ℝ) < (Q : ℝ) := Nat.cast_pos.mpr hQpos
  have hSr : (0 : ℝ) < (S : ℝ) := Nat.cast_pos.mpr hSpos
  have hTr : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hTpos
  -- Prove feasibility + lower bound on `bestEst t / Q` by induction on `t ≤ T`.
  have hfeas : ∀ t ≤ T, A t ∈ feasibleMatrixSet H ∧
      phiTheta hN H - 1 / (S : ℝ) - 1 / (Q : ℝ) ≤ (bestEst t : ℝ) / (Q : ℝ) := by
    intro t
    induction t with
    | zero =>
      intro _
      have hA0_eq : A 0 = Matrix.of fun _ _ ↦ (1 : ℝ) := by
        ext i j; simp [A, hA0, div_self hQr.ne']
      have hmem0 : A 0 ∈ feasibleMatrixSet H := hA0_eq ▸ allOnes_mem_feasibleMatrixSet hN H
      refine ⟨hmem0, ?_⟩
      have hphi_le : phiTheta hN H ≤ (N : ℝ) ^ 2 :=
        (phiTheta_le_lambdaMax hN hmem0).trans (lambdaMax_bounds_of_mem hN hmem0).2
      have hb0 : (bestEst 0 : ℝ) / (Q : ℝ) = (N : ℝ) ^ 2 := by
        rw [hB0]; push_cast; field_simp [hQr.ne']
      rw [hb0]
      have h1 : (0 : ℝ) ≤ 1 / (S : ℝ) := by positivity
      have h2 : (0 : ℝ) ≤ 1 / (Q : ℝ) := by positivity
      linarith
    | succ t ih =>
      intro ht
      have ⟨hAt, hBt⟩ := ih (Nat.le_of_succ_le ht)
      obtain ⟨w, hw_pos, hlo, hhi, hAnext, hBnext⟩ := hstep t ht hAt
      have hprog := subgrad_step_progress hN (Aint t) w hAt hw_pos hlo hhi
      have hAt1 : A (t + 1) ∈ feasibleMatrixSet H := by
        have hEq : A (t + 1) = Matrix.of fun i j ↦
            ((if i = j ∨ H.Adj i j then (Q : ℤ)
              else clampInt (-((Q * N : ℕ) : ℤ)) ((Q * N : ℕ) : ℤ)
                (Aint t i j - truncDiv ((Q : ℤ) * w i * w j)
                  (S * (dotProduct w w).toNat)) : ℤ) : ℝ) / (Q : ℝ) := by
          ext i j; simp [A, hAnext]
        rw [hEq]; exact hprog.1
      refine ⟨hAt1, ?_⟩
      have hphi_le : phiTheta hN H ≤ lambdaMax hN (A t) hAt.1 := phiTheta_le_lambdaMax hN hAt
      rw [hBnext]
      set rEst := truncDiv
        (dotProduct w
          ((Aint t + ((Q * spectralShift N : ℕ) : ℤ) • (1 : Matrix (Fin N) (Fin N) ℤ)) *ᵥ w))
        (dotProduct w w).toNat - ((Q * spectralShift N : ℕ) : ℤ)
      rcases le_total (bestEst t) rEst with hle | hle
      · rw [min_eq_left hle]; exact hBt
      · rw [min_eq_right hle]; linarith [hprog.2.2.1.1]
  -- Telescope against any `Astar ∈ feasibleMatrixSet H`.
  set errStep : ℝ :=
    1 / (S : ℝ) + 2 * (N : ℝ) ^ 3 * (S : ℝ) / (Q : ℝ) +
    1 / (S : ℝ) + (N : ℝ) ^ 2 * (S : ℝ) / (Q : ℝ) ^ 2
  have htele : ∀ Astar : Matrix (Fin N) (Fin N) ℝ, ∀ hStar : Astar ∈ feasibleMatrixSet H,
      ∀ t ≤ T,
        (2 / (S : ℝ)) * (t : ℝ) * ((bestEst t : ℝ) / (Q : ℝ) - lambdaMax hN Astar hStar.1) +
          (∑ i : Fin N, ∑ j : Fin N, (A t i j - Astar i j) ^ 2) ≤
        (∑ i : Fin N, ∑ j : Fin N, (A 0 i j - Astar i j) ^ 2) +
          (2 / (S : ℝ)) * (t : ℝ) * errStep := by
    intro Astar hStar t
    induction t with
    | zero => intro _; simp
    | succ t ih =>
      intro ht
      have hprev := ih (Nat.le_of_succ_le ht)
      have hAt := (hfeas t (Nat.le_of_succ_le ht)).1
      obtain ⟨w, hw_pos, hlo, hhi, hAnext, hBnext⟩ := hstep t ht hAt
      have hprog := subgrad_step_progress hN (Aint t) w hAt hw_pos hlo hhi
      have hdist : ∑ i : Fin N, ∑ j : Fin N, (A (t + 1) i j - Astar i j) ^ 2 ≤
          (∑ i : Fin N, ∑ j : Fin N, (A t i j - Astar i j) ^ 2) -
            (2 / (S : ℝ)) * (lambdaMax hN (A t) hAt.1 - lambdaMax hN Astar hStar.1) +
            (2 / (S : ℝ)) * errStep := by
        simpa only [A, hAnext, Matrix.of_apply, Q, S, errStep] using hprog.2.2.2 Astar hStar
      have hb_le_prev : (bestEst (t + 1) : ℝ) / (Q : ℝ) ≤ (bestEst t : ℝ) / (Q : ℝ) := by
        rw [hBnext]
        exact div_le_div_of_nonneg_right (by exact_mod_cast min_le_left _ _) hQr.le
      have hb_le_cur : (bestEst (t + 1) : ℝ) / (Q : ℝ) ≤ lambdaMax hN (A t) hAt.1 := by
        rw [hBnext]
        exact (div_le_div_of_nonneg_right (by exact_mod_cast min_le_right _ _) hQr.le).trans
          hprog.2.2.1.2
      have hmul_prev : (2 / (S : ℝ)) * (t : ℝ) *
            ((bestEst (t + 1) : ℝ) / (Q : ℝ) - lambdaMax hN Astar hStar.1) ≤
          (2 / (S : ℝ)) * (t : ℝ) *
            ((bestEst t : ℝ) / (Q : ℝ) - lambdaMax hN Astar hStar.1) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      have hmul_cur : (2 / (S : ℝ)) *
            ((bestEst (t + 1) : ℝ) / (Q : ℝ) - lambdaMax hN Astar hStar.1) ≤
          (2 / (S : ℝ)) * (lambdaMax hN (A t) hAt.1 - lambdaMax hN Astar hStar.1) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      push_cast
      linarith
  -- Bound the error terms cleanly against `1 / (8 * tardosMod N) = 8 / S`.
  have hS_eq : (S : ℝ) = 64 * (tardosMod N : ℝ) := by
    dsimp only [S, subgradParamS]; push_cast; ring
  have hQ_eq : (Q : ℝ) = 64 * (N : ℝ) ^ 3 * (S : ℝ) ^ 2 := by
    dsimp only [Q, subgradParamQ]; push_cast; ring
  have hT_eq : (T : ℝ) = 16 * (N : ℝ) ^ 4 * (S : ℝ) ^ 2 := by
    dsimp only [T, subgradSteps]; push_cast; ring
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hS1 : (1 : ℝ) ≤ (S : ℝ) := by exact_mod_cast hSpos
  have hQ_ge_S : (S : ℝ) ≤ (Q : ℝ) := by
    rw [hQ_eq]
    have h1 : (1 : ℝ) ≤ (N : ℝ) ^ 3 := one_le_pow₀ hN1
    nlinarith [sq_nonneg (S : ℝ)]
  have herr_le : 2 * (N : ℝ) ^ 4 * (S : ℝ) / (T : ℝ) + errStep ≤ 1 / (8 * (tardosMod N : ℝ)) := by
    have hterm1 : 2 * (N : ℝ) ^ 4 * (S : ℝ) / (T : ℝ) = 1 / (8 * (S : ℝ)) := by
      rw [hT_eq]
      have hNne : (N : ℝ) ≠ 0 := by linarith
      field_simp [hNne, hSr.ne']
      ring
    have hterm2 : 2 * (N : ℝ) ^ 3 * (S : ℝ) / (Q : ℝ) = 1 / (32 * (S : ℝ)) := by
      rw [hQ_eq]
      have hNne : (N : ℝ) ≠ 0 := by linarith
      field_simp [hNne, hSr.ne']
      ring
    have hterm3 : (N : ℝ) ^ 2 * (S : ℝ) / (Q : ℝ) ^ 2 ≤ 1 / (S : ℝ) := by
      rw [div_le_div_iff₀ (sq_pos_of_pos hQr) hSr, hQ_eq]
      have h1 : (N : ℝ) ^ 2 * (S : ℝ) ^ 2 ≤ (64 * (N : ℝ) ^ 3 * (S : ℝ) ^ 2) ^ 2 := by
        have hN2 : (1 : ℝ) ≤ (N : ℝ) ^ 4 := one_le_pow₀ hN1
        have hS2 : (1 : ℝ) ≤ (S : ℝ) ^ 2 := one_le_pow₀ hS1
        have hN2_le : (N : ℝ) ^ 2 ≤ (N : ℝ) ^ 6 := by
          have : (N : ℝ) ^ 2 * 1 ≤ (N : ℝ) ^ 2 * (N : ℝ) ^ 4 := by gcongr
          linarith [show (N : ℝ) ^ 2 * (N : ℝ) ^ 4 = (N : ℝ) ^ 6 by ring]
        have hS2_le : (S : ℝ) ^ 2 ≤ (S : ℝ) ^ 4 := by
          have : (S : ℝ) ^ 2 * 1 ≤ (S : ℝ) ^ 2 * (S : ℝ) ^ 2 := by gcongr
          linarith [show (S : ℝ) ^ 2 * (S : ℝ) ^ 2 = (S : ℝ) ^ 4 by ring]
        have hprod : (N : ℝ) ^ 2 * (S : ℝ) ^ 2 ≤ (N : ℝ) ^ 6 * (S : ℝ) ^ 4 :=
          mul_le_mul hN2_le hS2_le (sq_nonneg _) (pow_nonneg (by linarith) 6)
        nlinarith [show (64 * (N : ℝ) ^ 3 * (S : ℝ) ^ 2) ^ 2 =
          4096 * (N : ℝ) ^ 6 * (S : ℝ) ^ 4 by ring,
          mul_nonneg (pow_nonneg (by linarith : (0 : ℝ) ≤ N) 6)
            (pow_nonneg (by linarith : (0 : ℝ) ≤ S) 4)]
      linarith
    have h1_8M : 1 / (8 * (tardosMod N : ℝ)) = 8 / (S : ℝ) := by
      rw [hS_eq]; field_simp [(Nat.cast_pos.mpr (tardosMod_pos N)).ne']; ring
    dsimp only [errStep]
    rw [hterm1, hterm2, h1_8M]
    have hpos : (0 : ℝ) < 1 / (S : ℝ) := by positivity
    have ha : 1 / (8 * (S : ℝ)) = (1 / 8) * (1 / (S : ℝ)) := by ring
    have hb : 1 / (32 * (S : ℝ)) = (1 / 32) * (1 / (S : ℝ)) := by ring
    have hc : 8 / (S : ℝ) = 8 * (1 / (S : ℝ)) := by ring
    linarith
  rw [abs_le]
  constructor
  · -- Lower bound: `-(1 / (8 * M)) ≤ bestEst T / Q - phiTheta hN H`.
    have hlo := (hfeas T le_rfl).2
    have h1Q : 1 / (Q : ℝ) ≤ 1 / (S : ℝ) := div_le_div_of_nonneg_left zero_le_one hSr hQ_ge_S
    have h1_8M : 1 / (8 * (tardosMod N : ℝ)) = 8 / (S : ℝ) := by
      rw [hS_eq]; field_simp [(Nat.cast_pos.mpr (tardosMod_pos N)).ne']; ring
    rw [h1_8M]
    have hpos : (0 : ℝ) < 1 / (S : ℝ) := by positivity
    linarith [show 8 / (S : ℝ) = 8 * (1 / (S : ℝ)) by ring]
  · -- Upper bound: `bestEst T / Q - phiTheta hN H ≤ 1 / (8 * M)`.
    have hle_all : ∀ Astar, ∀ hStar : Astar ∈ feasibleMatrixSet H,
        (bestEst T : ℝ) / (Q : ℝ) - 1 / (8 * (tardosMod N : ℝ)) ≤
          lambdaMax hN Astar hStar.1 := by
      intro Astar hStar
      have ht := htele Astar hStar T le_rfl
      have hdist_nn : 0 ≤ ∑ i : Fin N, ∑ j : Fin N, (A T i j - Astar i j) ^ 2 :=
        Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
      have hinit_le : ∑ i : Fin N, ∑ j : Fin N, (A 0 i j - Astar i j) ^ 2 ≤ 4 * (N : ℝ) ^ 4 := by
        calc ∑ i : Fin N, ∑ j : Fin N, (A 0 i j - Astar i j) ^ 2
            ≤ ∑ _i : Fin N, ∑ _j : Fin N, (2 * (N : ℝ)) ^ 2 := by
              refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
              have hA0_mem := (hfeas 0 (Nat.zero_le T)).1
              have h1 := abs_le.mp (hA0_mem.2.2.2 i j)
              have h2 := abs_le.mp (hStar.2.2.2 i j)
              have hdiff : |A 0 i j - Astar i j| ≤ 2 * (N : ℝ) := by
                rw [abs_le]; constructor <;> linarith
              rw [← sq_abs (A 0 i j - Astar i j)]
              exact pow_le_pow_left₀ (abs_nonneg _) hdiff 2
          _ = 4 * (N : ℝ) ^ 4 := by
              simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
              ring
      have hcoeff_pos : (0 : ℝ) < (2 / (S : ℝ)) * (T : ℝ) := by positivity
      have hdiv : (bestEst T : ℝ) / (Q : ℝ) - lambdaMax hN Astar hStar.1 ≤
          (4 * (N : ℝ) ^ 4) / ((2 / (S : ℝ)) * (T : ℝ)) + errStep := by
        have h1 : (2 / (S : ℝ)) * (T : ℝ) *
              ((bestEst T : ℝ) / (Q : ℝ) - lambdaMax hN Astar hStar.1) ≤
            4 * (N : ℝ) ^ 4 + (2 / (S : ℝ)) * (T : ℝ) * errStep := by linarith
        have h2 : (bestEst T : ℝ) / (Q : ℝ) - lambdaMax hN Astar hStar.1 ≤
            (4 * (N : ℝ) ^ 4 + (2 / (S : ℝ)) * (T : ℝ) * errStep) / ((2 / (S : ℝ)) * (T : ℝ)) :=
          (le_div_iff₀' hcoeff_pos).mpr h1
        rw [add_div, mul_div_cancel_left₀ _ hcoeff_pos.ne'] at h2
        exact h2
      have h4_eq : (4 * (N : ℝ) ^ 4) / ((2 / (S : ℝ)) * (T : ℝ)) =
          2 * (N : ℝ) ^ 4 * (S : ℝ) / (T : ℝ) := by
        field_simp [hSr.ne', hTr.ne']
        ring
      rw [h4_eq] at hdiv
      linarith
    have hinf : (bestEst T : ℝ) / (Q : ℝ) - 1 / (8 * (tardosMod N : ℝ)) ≤ phiTheta hN H := by
      refine le_csInf (nonempty_phiTheta_set hN H) ?_
      rintro t ⟨Astar, hStar, rfl⟩
      exact hle_all Astar hStar
    linarith

end PaperLib.Circuit
