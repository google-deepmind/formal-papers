module

public import PaperLib.NumberTheory.Sieve.SemiprimeSieve.Defs

import Mathlib.Tactic.Positivity

/-!
# Multidimensional Maynard--Selberg Sieve Weights and Sono's Integral Functionals

Canonical definitions and basic structural API for the standard $k$-simplex $\mathcal{R}_k$,
zero-extension outside $\mathcal{R}_k$, Maynard--Selberg divisor coefficients
$\lambda_{d_1,\dots,d_k}$ and squared weights $w_n$, Sono's sifted cluster sum $S(N, \rho)$ and
asymptotic normalization factor, and Sono's integral functionals $I_k, A_m, J_k^{(m)}, F_{m,0},
B_{m,\xi}, L_{k,0}^{(m)}, M_{k,0}^{(m)}$, and $\mathcal{E}_{k,\eta}$.

## Main declarations

- Simplex and Maynard--Selberg sieve weights: `SemiprimeSieve.simplexRk`,
  `SemiprimeSieve.extendSimplex`, `SemiprimeSieve.maynardLambda`, `SemiprimeSieve.maynardWeight`,
  `SemiprimeSieve.sonoSieveSum`, `SemiprimeSieve.sonoNormFactor`,
  `SemiprimeSieve.sonoNormFactor_pos`.
- Sono's integral functionals: `SemiprimeSieve.insertCoord`, `SemiprimeSieve.unitCubeHat`,
  `SemiprimeSieve.sonoIntegralI`, `SemiprimeSieve.fiberA`, `SemiprimeSieve.sonoIntegralJ`,
  `SemiprimeSieve.affineTransform`, `SemiprimeSieve.fiberB`, `SemiprimeSieve.sonoIntegralL`,
  `SemiprimeSieve.sonoIntegralM`, `SemiprimeSieve.sonoFunctionalE`.

## References

* Genheng Zhao, *A note on large clusters of $E_2$-numbers*, arXiv:2609.35548 (2026) (source
  licensed under CC BY 4.0).
-/

public section

open Filter Finset MeasureTheory

namespace SemiprimeSieve

/-! ### Simplex, Maynard--Selberg weights, and Sono's sifted cluster sum -/

section Weights

/-- The standard $k$-simplex $\mathcal{R}_k = \{u \in [0,\infty)^k : \sum_{i=1}^k u_i \le 1\}$. -/
def simplexRk (k : ℕ) : Set (Fin k → ℝ) :=
  {u : Fin k → ℝ | (∀ i, 0 ≤ u i) ∧ ∑ i, u i ≤ 1}

/-- Definitional formula for `SemiprimeSieve.simplexRk`. -/
theorem simplexRk_def (k : ℕ) :
    simplexRk k = {u : Fin k → ℝ | (∀ i, 0 ≤ u i) ∧ ∑ i, u i ≤ 1} := by
  rfl

/-- Membership characterization for `SemiprimeSieve.simplexRk`. -/
@[simp, grind =]
theorem mem_simplexRk_iff {k : ℕ} {u : Fin k → ℝ} :
    u ∈ simplexRk k ↔ (∀ i, 0 ≤ u i) ∧ ∑ i, u i ≤ 1 := by
  rfl

/-- Extension of a profile $F : (\mathrm{Fin}\,k \to \mathbb{R}) \to \mathbb{R}$ by zero outside
$\mathcal{R}_k$. -/
noncomputable def extendSimplex {k : ℕ} (F : (Fin k → ℝ) → ℝ) : (Fin k → ℝ) → ℝ :=
  (simplexRk k).indicator F

/-- Definitional formula for `SemiprimeSieve.extendSimplex`. -/
theorem extendSimplex_def {k : ℕ} (F : (Fin k → ℝ) → ℝ) :
    extendSimplex F = (simplexRk k).indicator F := by
  rfl

/-- On $\mathcal{R}_k$, `SemiprimeSieve.extendSimplex F` agrees with `F`. -/
theorem extendSimplex_of_mem {k : ℕ} (F : (Fin k → ℝ) → ℝ) {u : Fin k → ℝ}
    (hu : u ∈ simplexRk k) : extendSimplex F u = F u := by
  rw [extendSimplex_def]
  exact Set.indicator_of_mem hu F

/-- Outside $\mathcal{R}_k$, `SemiprimeSieve.extendSimplex F` vanishes. -/
theorem extendSimplex_of_notMem {k : ℕ} (F : (Fin k → ℝ) → ℝ) {u : Fin k → ℝ}
    (hu : u ∉ simplexRk k) : extendSimplex F u = 0 := by
  rw [extendSimplex_def]
  exact Set.indicator_of_notMem hu F

/-- Zero-extension of the zero function vanishes identically. -/
@[simp]
theorem extendSimplex_zero {k : ℕ} : extendSimplex (0 : (Fin k → ℝ) → ℝ) = 0 := by
  ext u
  simp [extendSimplex_def]

/-- Maynard--Selberg sieve coefficients $\lambda_{d_1,\dots,d_k}$ at truncation scale $R$ and
$W$-trick modulus $W$. -/
noncomputable def maynardLambda {k : ℕ} (R : ℝ) (W : ℕ) (F : (Fin k → ℝ) → ℝ)
    (d : Fin k → ℕ) : ℝ :=
  if (∀ i, 1 ≤ d i) ∧ (∏ i, (d i : ℝ)) < R ∧ (ArithmeticFunction.moebius (∏ i, d i)) ^ 2 = 1 ∧
      (∏ i, d i).Coprime W then
    (∏ i : Fin k, (ArithmeticFunction.moebius (d i) : ℝ) * (d i : ℝ)) *
      ∑ r ∈ (Fintype.piFinset fun _ : Fin k ↦ Finset.Ico 1 ⌈R⌉₊).filter
        (fun r : Fin k → ℕ ↦ (∏ i, (r i : ℝ)) < R ∧ (∏ i, r i).Coprime W ∧ ∀ i, d i ∣ r i),
        ((ArithmeticFunction.moebius (∏ i, r i) : ℝ) ^ 2 / ∏ i, (Nat.totient (r i) : ℝ)) *
          F (fun i ↦ Real.log (r i : ℝ) / Real.log R)
  else 0

/-- Definitional formula for `SemiprimeSieve.maynardLambda`. -/
theorem maynardLambda_def {k : ℕ} (R : ℝ) (W : ℕ) (F : (Fin k → ℝ) → ℝ) (d : Fin k → ℕ) :
    maynardLambda R W F d =
      if (∀ i, 1 ≤ d i) ∧ (∏ i, (d i : ℝ)) < R ∧
          (ArithmeticFunction.moebius (∏ i, d i)) ^ 2 = 1 ∧ (∏ i, d i).Coprime W then
        (∏ i : Fin k, (ArithmeticFunction.moebius (d i) : ℝ) * (d i : ℝ)) *
          ∑ r ∈ (Fintype.piFinset fun _ : Fin k ↦ Finset.Ico 1 ⌈R⌉₊).filter
            (fun r : Fin k → ℕ ↦ (∏ i, (r i : ℝ)) < R ∧ (∏ i, r i).Coprime W ∧
              ∀ i, d i ∣ r i),
            ((ArithmeticFunction.moebius (∏ i, r i) : ℝ) ^ 2 / ∏ i, (Nat.totient (r i) : ℝ)) *
              F (fun i ↦ Real.log (r i : ℝ) / Real.log R)
      else 0 := by
  rfl

/-- The Maynard--Selberg coefficients vanish for $F = 0$. -/
@[simp]
theorem maynardLambda_zero {k : ℕ} (R : ℝ) (W : ℕ) (d : Fin k → ℕ) :
    maynardLambda R W 0 d = 0 := by
  rw [maynardLambda_def]
  split_ifs <;> simp

/-- Maynard--Selberg squared divisor weight $w_n = (\sum_{d_m \mid n + h_m} \lambda_d)^2$. -/
noncomputable def maynardWeight {k : ℕ} (h : Fin k → ℤ) (R : ℝ) (W : ℕ) (F : (Fin k → ℝ) → ℝ)
    (n : ℕ) : ℝ :=
  (∑ d ∈ (Fintype.piFinset fun _ : Fin k ↦ Finset.Ico 1 ⌈R⌉₊).filter
      (fun d : Fin k → ℕ ↦ ∀ m, (d m : ℤ) ∣ ((n : ℤ) + h m)),
    maynardLambda R W F d) ^ 2

/-- Definitional formula for `SemiprimeSieve.maynardWeight`. -/
theorem maynardWeight_def {k : ℕ} (h : Fin k → ℤ) (R : ℝ) (W : ℕ) (F : (Fin k → ℝ) → ℝ)
    (n : ℕ) :
    maynardWeight h R W F n =
      (∑ d ∈ (Fintype.piFinset fun _ : Fin k ↦ Finset.Ico 1 ⌈R⌉₊).filter
          (fun d : Fin k → ℕ ↦ ∀ m, (d m : ℤ) ∣ ((n : ℤ) + h m)),
        maynardLambda R W F d) ^ 2 := by
  rfl

/-- Nonnegativity of `SemiprimeSieve.maynardWeight`. -/
theorem maynardWeight_nonneg {k : ℕ} (h : Fin k → ℤ) (R : ℝ) (W : ℕ) (F : (Fin k → ℝ) → ℝ)
    (n : ℕ) : 0 ≤ maynardWeight h R W F n := by
  rw [maynardWeight_def]
  exact sq_nonneg _

/-- The Maynard--Selberg weight vanishes for $F = 0$. -/
@[simp]
theorem maynardWeight_zero {k : ℕ} (h : Fin k → ℤ) (R : ℝ) (W : ℕ) (n : ℕ) :
    maynardWeight h R W 0 n = 0 := by
  simp [maynardWeight_def]

/-- Sono's sifted cluster sum
$S(N, \rho) = \sum_{N \le n < 2N,\; n \equiv \nu_0 \pmod{W}}
(\sum_{m=1}^k \beta_{N,\eta}(n + h_m) - \rho) w_n$. -/
noncomputable def sonoSieveSum {k : ℕ} (h : Fin k → ℤ) (θ η δ : ℝ) (ν₀ : ℤ) (ρ N : ℕ)
    (F : (Fin k → ℝ) → ℝ) : ℝ :=
  ∑ n ∈ (Finset.Ico N (2 * N)).filter (fun n : ℕ ↦ (n : ℤ) ≡ ν₀ [ZMOD (wTrickModulus N : ℤ)]),
    ((∑ m : Fin k, sonoMinorantInt N η ((n : ℤ) + h m)) - (ρ : ℝ)) *
      maynardWeight h ((N : ℝ) ^ (θ / 2 - δ)) (wTrickModulus N) F n

/-- Definitional formula for `SemiprimeSieve.sonoSieveSum`. -/
theorem sonoSieveSum_def {k : ℕ} (h : Fin k → ℤ) (θ η δ : ℝ) (ν₀ : ℤ) (ρ N : ℕ)
    (F : (Fin k → ℝ) → ℝ) :
    sonoSieveSum h θ η δ ν₀ ρ N F =
      ∑ n ∈ (Finset.Ico N (2 * N)).filter
          (fun n : ℕ ↦ (n : ℤ) ≡ ν₀ [ZMOD (wTrickModulus N : ℤ)]),
        ((∑ m : Fin k, sonoMinorantInt N η ((n : ℤ) + h m)) - (ρ : ℝ)) *
          maynardWeight h ((N : ℝ) ^ (θ / 2 - δ)) (wTrickModulus N) F n := by
  rfl

/-- Sono's sifted sum vanishes for $F = 0$. -/
@[simp]
theorem sonoSieveSum_zero {k : ℕ} (h : Fin k → ℤ) (θ η δ : ℝ) (ν₀ : ℤ) (ρ N : ℕ) :
    sonoSieveSum h θ η δ ν₀ ρ N 0 = 0 := by
  simp [sonoSieveSum_def]

/-- Normalization factor in Sono's asymptotic evaluation:
$\frac{2}{\theta - 2\delta} \frac{\varphi(W)^k N (\log R)^k}{W^{k+1}}$ with
$R = N^{\theta/2 - \delta}$. -/
noncomputable def sonoNormFactor (k : ℕ) (θ δ : ℝ) (N : ℕ) : ℝ :=
  (2 / (θ - 2 * δ)) *
    ((Nat.totient (wTrickModulus N) : ℝ) ^ k * (N : ℝ) *
      (Real.log ((N : ℝ) ^ (θ / 2 - δ))) ^ k) /
    ((wTrickModulus N : ℝ) ^ (k + 1))

/-- Definitional formula for `SemiprimeSieve.sonoNormFactor`. -/
theorem sonoNormFactor_def (k : ℕ) (θ δ : ℝ) (N : ℕ) :
    sonoNormFactor k θ δ N =
      (2 / (θ - 2 * δ)) *
        ((Nat.totient (wTrickModulus N) : ℝ) ^ k * (N : ℝ) *
          (Real.log ((N : ℝ) ^ (θ / 2 - δ))) ^ k) /
        ((wTrickModulus N : ℝ) ^ (k + 1)) := by
  rfl

/-- Positivity of `SemiprimeSieve.sonoNormFactor` for $N \ge 2$ and $0 < 2\delta < \theta$. -/
theorem sonoNormFactor_pos (k : ℕ) {θ δ : ℝ} {N : ℕ} (hN : 2 ≤ N) (_hδ : 0 < δ)
    (hθ : 2 * δ < θ) : 0 < sonoNormFactor k θ δ N := by
  rw [sonoNormFactor_def]
  have hN1 : (1 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 1 < N)
  have hθδ : 0 < θ - 2 * δ := sub_pos.mpr hθ
  have hexp : 0 < θ / 2 - δ := by linarith
  have hR1 : 1 < (N : ℝ) ^ (θ / 2 - δ) := Real.one_lt_rpow hN1 hexp
  have hlogR : 0 < Real.log ((N : ℝ) ^ (θ / 2 - δ)) := Real.log_pos hR1
  have hW : (0 : ℝ) < (wTrickModulus N : ℝ) := Nat.cast_pos.mpr (wTrickModulus_pos N)
  have hφ : (0 : ℝ) < (Nat.totient (wTrickModulus N) : ℝ) :=
    Nat.cast_pos.mpr (totient_wTrickModulus_pos N)
  have hN0 : (0 : ℝ) < (N : ℝ) := by linarith
  have h2δ : 0 < 2 / (θ - 2 * δ) := div_pos two_pos hθδ
  have hnum : 0 < (Nat.totient (wTrickModulus N) : ℝ) ^ k * (N : ℝ) *
      (Real.log ((N : ℝ) ^ (θ / 2 - δ))) ^ k := by positivity
  have hden : 0 < (wTrickModulus N : ℝ) ^ (k + 1) := by positivity
  exact div_pos (mul_pos h2δ hnum) hden

end Weights

/-! ### Sono's integral functionals -/

section Functionals

/-- Insert value `t` at coordinate `m : Fin k` into a deleted-coordinate vector
`uHat : {i : Fin k // i ≠ m} → ℝ`. -/
def insertCoord {k : ℕ} (m : Fin k) (uHat : {i : Fin k // i ≠ m} → ℝ) (t : ℝ) : Fin k → ℝ :=
  fun i ↦ if hi : i = m then t else uHat ⟨i, hi⟩

/-- Definitional formula for `SemiprimeSieve.insertCoord`. -/
theorem insertCoord_def {k : ℕ} (m : Fin k) (uHat : {i : Fin k // i ≠ m} → ℝ) (t : ℝ) :
    insertCoord m uHat t = fun i ↦ if hi : i = m then t else uHat ⟨i, hi⟩ := by
  rfl

/-- Evaluating `SemiprimeSieve.insertCoord` at the inserted coordinate `m` returns `t`. -/
@[simp, grind =]
theorem insertCoord_same {k : ℕ} (m : Fin k) (uHat : {i : Fin k // i ≠ m} → ℝ) (t : ℝ) :
    insertCoord m uHat t m = t := by
  rw [insertCoord_def]
  exact dite_eq_left rfl

/-- Evaluating `SemiprimeSieve.insertCoord` at any coordinate `i ≠ m` returns `uHat ⟨i, hi⟩`. -/
@[simp, grind =]
theorem insertCoord_ne {k : ℕ} (m : Fin k) (uHat : {i : Fin k // i ≠ m} → ℝ) (t : ℝ)
    {i : Fin k} (hi : i ≠ m) :
    insertCoord m uHat t i = uHat ⟨i, hi⟩ := by
  rw [insertCoord_def]
  exact dite_eq_right hi

/-- Evaluating `SemiprimeSieve.insertCoord` at a subtype index `j : {i : Fin k // i ≠ m}` returns
`uHat j`. -/
@[simp, grind =]
theorem insertCoord_coe {k : ℕ} (m : Fin k) (uHat : {i : Fin k // i ≠ m} → ℝ) (t : ℝ)
    (j : {i : Fin k // i ≠ m}) :
    insertCoord m uHat t j.val = uHat j :=
  insertCoord_ne m uHat t j.property

/-- The $(k-1)$-dimensional unit cube $[0,1]^{\{i \ne m\}}$ in the deleted coordinates. -/
def unitCubeHat {k : ℕ} (m : Fin k) : Set ({i : Fin k // i ≠ m} → ℝ) :=
  Set.pi Set.univ (fun _ ↦ Set.Icc (0 : ℝ) 1)

/-- Definitional formula for `SemiprimeSieve.unitCubeHat`. -/
theorem unitCubeHat_def {k : ℕ} (m : Fin k) :
    unitCubeHat m = Set.pi Set.univ (fun _ ↦ Set.Icc (0 : ℝ) 1) := by
  rfl

/-- Sono's $I$-functional $I_k(F) = \int_{\mathcal{R}_k} F(u)^2\,du$. -/
noncomputable def sonoIntegralI (k : ℕ) (F : (Fin k → ℝ) → ℝ) : ℝ :=
  ∫ u in simplexRk k, (F u) ^ 2

/-- Definitional formula for `SemiprimeSieve.sonoIntegralI`. -/
theorem sonoIntegralI_def (k : ℕ) (F : (Fin k → ℝ) → ℝ) :
    sonoIntegralI k F = ∫ u in simplexRk k, (F u) ^ 2 := by
  rfl

/-- Evaluation of `SemiprimeSieve.sonoIntegralI` at $F = 0$. -/
@[simp]
theorem sonoIntegralI_zero (k : ℕ) : sonoIntegralI k 0 = 0 := by
  simp [sonoIntegralI_def]

/-- Nonnegativity of `SemiprimeSieve.sonoIntegralI`. -/
theorem sonoIntegralI_nonneg (k : ℕ) (F : (Fin k → ℝ) → ℝ) : 0 ≤ sonoIntegralI k F := by
  rw [sonoIntegralI_def]
  exact MeasureTheory.setIntegral_nonneg_of_ae (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _)

/-- Sono's fiber integral $A_m(u_{\widehat m}) = \int_0^1 \widetilde{F}(u)\,du_m$, where
$\widetilde{F}$ is the zero-extension of $F$ outside $\mathcal{R}_k$. -/
noncomputable def fiberA {k : ℕ} (m : Fin k) (F : (Fin k → ℝ) → ℝ)
    (uHat : {i : Fin k // i ≠ m} → ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..1, extendSimplex F (insertCoord m uHat t)

/-- Definitional formula for `SemiprimeSieve.fiberA`. -/
theorem fiberA_def {k : ℕ} (m : Fin k) (F : (Fin k → ℝ) → ℝ)
    (uHat : {i : Fin k // i ≠ m} → ℝ) :
    fiberA m F uHat = ∫ t in (0 : ℝ)..1, extendSimplex F (insertCoord m uHat t) := by
  rfl

/-- Evaluation of `SemiprimeSieve.fiberA` at $F = 0$. -/
@[simp]
theorem fiberA_zero {k : ℕ} (m : Fin k) : fiberA m 0 = 0 := by
  ext uHat
  simp [fiberA_def]

/-- Sono's $J$-functional $J_k^{(m)}(F) = \int_{[0,1]^{k-1}} A_m(u_{\widehat m})^2\,
du_{\widehat m}$. -/
noncomputable def sonoIntegralJ {k : ℕ} (m : Fin k) (F : (Fin k → ℝ) → ℝ) : ℝ :=
  ∫ uHat in unitCubeHat m, (fiberA m F uHat) ^ 2

/-- Definitional formula for `SemiprimeSieve.sonoIntegralJ`. -/
theorem sonoIntegralJ_def {k : ℕ} (m : Fin k) (F : (Fin k → ℝ) → ℝ) :
    sonoIntegralJ m F = ∫ uHat in unitCubeHat m, (fiberA m F uHat) ^ 2 := by
  rfl

/-- Evaluation of `SemiprimeSieve.sonoIntegralJ` at $F = 0$. -/
@[simp]
theorem sonoIntegralJ_zero {k : ℕ} (m : Fin k) : sonoIntegralJ m 0 = 0 := by
  simp [sonoIntegralJ_def]

/-- Nonnegativity of `SemiprimeSieve.sonoIntegralJ`. -/
theorem sonoIntegralJ_nonneg {k : ℕ} (m : Fin k) (F : (Fin k → ℝ) → ℝ) :
    0 ≤ sonoIntegralJ m F := by
  rw [sonoIntegralJ_def]
  exact MeasureTheory.setIntegral_nonneg_of_ae (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _)

/-- Sono's affine coordinate transform
$F_{m,0}(u; \xi) = \widetilde{F}(u_1, \dots, \frac{2\xi}{\theta} + \frac{\theta - 2\xi}{\theta} u_m,
\dots, u_k)$. -/
noncomputable def affineTransform {k : ℕ} (m : Fin k) (θ ξ : ℝ) (F : (Fin k → ℝ) → ℝ)
    (u : Fin k → ℝ) : ℝ :=
  extendSimplex F (Function.update u m (2 * ξ / θ + (θ - 2 * ξ) / θ * u m))

/-- Definitional formula for `SemiprimeSieve.affineTransform`. -/
theorem affineTransform_def {k : ℕ} (m : Fin k) (θ ξ : ℝ) (F : (Fin k → ℝ) → ℝ)
    (u : Fin k → ℝ) :
    affineTransform m θ ξ F u =
      extendSimplex F (Function.update u m (2 * ξ / θ + (θ - 2 * ξ) / θ * u m)) := by
  rfl

/-- Evaluation of `SemiprimeSieve.affineTransform` at $F = 0$. -/
@[simp]
theorem affineTransform_zero {k : ℕ} (m : Fin k) (θ ξ : ℝ) : affineTransform m θ ξ 0 = 0 := by
  ext u
  simp [affineTransform_def]

/-- Sono's transformed fiber integral
$B_{m,\xi}(u_{\widehat m}) = \int_0^1 F_{m,0}(u; \xi)\,du_m$. -/
noncomputable def fiberB {k : ℕ} (m : Fin k) (θ ξ : ℝ) (F : (Fin k → ℝ) → ℝ)
    (uHat : {i : Fin k // i ≠ m} → ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..1, affineTransform m θ ξ F (insertCoord m uHat t)

/-- Definitional formula for `SemiprimeSieve.fiberB`. -/
theorem fiberB_def {k : ℕ} (m : Fin k) (θ ξ : ℝ) (F : (Fin k → ℝ) → ℝ)
    (uHat : {i : Fin k // i ≠ m} → ℝ) :
    fiberB m θ ξ F uHat = ∫ t in (0 : ℝ)..1, affineTransform m θ ξ F (insertCoord m uHat t) := by
  rfl

/-- Explicit `insertCoord` simplification of `SemiprimeSieve.fiberB`. -/
theorem fiberB_eq_integral_insertCoord {k : ℕ} (m : Fin k) (θ ξ : ℝ) (F : (Fin k → ℝ) → ℝ)
    (uHat : {i : Fin k // i ≠ m} → ℝ) :
    fiberB m θ ξ F uHat =
      ∫ t in (0 : ℝ)..1,
        extendSimplex F (insertCoord m uHat (2 * ξ / θ + (θ - 2 * ξ) / θ * t)) := by
  rw [fiberB_def]
  refine intervalIntegral.integral_congr fun t _ ↦ ?_
  rw [affineTransform_def, insertCoord_same]
  congr 1
  ext i
  by_cases hi : i = m
  · subst hi; simp
  · simp [hi]

/-- Evaluation of `SemiprimeSieve.fiberB` at $F = 0$. -/
@[simp]
theorem fiberB_zero {k : ℕ} (m : Fin k) (θ ξ : ℝ) : fiberB m θ ξ 0 = 0 := by
  ext uHat
  simp [fiberB_def]

/-- Sono's mixed integral functional
$L_{k,0}^{(m)}(F) = \int_\eta^{\theta/2} \frac{\theta/2 - \xi}{1 - \xi}
\langle A_m, B_{m,\xi} \rangle\,\frac{d\xi}{\xi}$. -/
noncomputable def sonoIntegralL {k : ℕ} (m : Fin k) (θ η : ℝ) (F : (Fin k → ℝ) → ℝ) : ℝ :=
  ∫ ξ in η..(θ / 2),
    ((θ / 2 - ξ) / (1 - ξ)) *
      (∫ uHat in unitCubeHat m, fiberA m F uHat * fiberB m θ ξ F uHat) / ξ

/-- Definitional formula for `SemiprimeSieve.sonoIntegralL`. -/
theorem sonoIntegralL_def {k : ℕ} (m : Fin k) (θ η : ℝ) (F : (Fin k → ℝ) → ℝ) :
    sonoIntegralL m θ η F =
      ∫ ξ in η..(θ / 2),
        ((θ / 2 - ξ) / (1 - ξ)) *
          (∫ uHat in unitCubeHat m, fiberA m F uHat * fiberB m θ ξ F uHat) / ξ := by
  rfl

/-- Evaluation of `SemiprimeSieve.sonoIntegralL` at $F = 0$. -/
@[simp]
theorem sonoIntegralL_zero {k : ℕ} (m : Fin k) (θ η : ℝ) : sonoIntegralL m θ η 0 = 0 := by
  simp [sonoIntegralL_def]

/-- Sono's square-fiber integral functional
$M_{k,0}^{(m)}(F) = \int_\eta^{\theta/2} \frac{(\theta/2 - \xi)^2}{1 - \xi}
\|B_{m,\xi}\|_2^2\,\frac{d\xi}{\xi}$. -/
noncomputable def sonoIntegralM {k : ℕ} (m : Fin k) (θ η : ℝ) (F : (Fin k → ℝ) → ℝ) : ℝ :=
  ∫ ξ in η..(θ / 2),
    (((θ / 2 - ξ) ^ 2) / (1 - ξ)) *
      (∫ uHat in unitCubeHat m, (fiberB m θ ξ F uHat) ^ 2) / ξ

/-- Definitional formula for `SemiprimeSieve.sonoIntegralM`. -/
theorem sonoIntegralM_def {k : ℕ} (m : Fin k) (θ η : ℝ) (F : (Fin k → ℝ) → ℝ) :
    sonoIntegralM m θ η F =
      ∫ ξ in η..(θ / 2),
        (((θ / 2 - ξ) ^ 2) / (1 - ξ)) *
          (∫ uHat in unitCubeHat m, (fiberB m θ ξ F uHat) ^ 2) / ξ := by
  rfl

/-- Evaluation of `SemiprimeSieve.sonoIntegralM` at $F = 0$. -/
@[simp]
theorem sonoIntegralM_zero {k : ℕ} (m : Fin k) (θ η : ℝ) : sonoIntegralM m θ η 0 = 0 := by
  simp [sonoIntegralM_def]

/-- Sono's $E_2$-positivity functional
$\mathcal{E}_{k,\eta}(F) = -\theta \sum_m L_{k,0}^{(m)}(F) +
\frac{\theta^2}{4} \log\frac{1 - \eta}{\eta} \sum_m J_k^{(m)}(F) +
\sum_m M_{k,0}^{(m)}(F)$. -/
noncomputable def sonoFunctionalE (k : ℕ) (θ η : ℝ) (F : (Fin k → ℝ) → ℝ) : ℝ :=
  -θ * (∑ m : Fin k, sonoIntegralL m θ η F) +
    (θ ^ 2 / 4) * Real.log ((1 - η) / η) * (∑ m : Fin k, sonoIntegralJ m F) +
    ∑ m : Fin k, sonoIntegralM m θ η F

/-- Definitional formula for `SemiprimeSieve.sonoFunctionalE`. -/
theorem sonoFunctionalE_def (k : ℕ) (θ η : ℝ) (F : (Fin k → ℝ) → ℝ) :
    sonoFunctionalE k θ η F =
      -θ * (∑ m : Fin k, sonoIntegralL m θ η F) +
        (θ ^ 2 / 4) * Real.log ((1 - η) / η) * (∑ m : Fin k, sonoIntegralJ m F) +
        ∑ m : Fin k, sonoIntegralM m θ η F := by
  rfl

/-- Evaluation of `SemiprimeSieve.sonoFunctionalE` at $F = 0$. -/
@[simp]
theorem sonoFunctionalE_zero (k : ℕ) (θ η : ℝ) : sonoFunctionalE k θ η 0 = 0 := by
  simp [sonoFunctionalE_def]

end Functionals

end SemiprimeSieve
