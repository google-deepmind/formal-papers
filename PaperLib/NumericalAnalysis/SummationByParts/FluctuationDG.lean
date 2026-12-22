module

public import PaperLib.NumericalAnalysis.SummationByParts.FluctuationFlux
public import PaperLib.NumericalAnalysis.SummationByParts.SkewHybrid
public import Mathlib.LinearAlgebra.Matrix.Hadamard

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# Fluctuation-Form Flux-Differencing DG Operators and Discrete Entropy Balance

Reusable infrastructure for Hadamard-product flux-differencing discontinuous Galerkin (DG)
semi-discretizations in Castro–Renac fluctuation form on skew-hybridized summation-by-parts (SBP)
operators (Castro et al. 2013, Renac 2019, Chan 2019):

1. **Hadamard volume operator and gauge cancellation**: `fluctMatrix`, `fluctHadamardDirTerm`,
   left-slot gauge-freedom cancellation (`fluctHadamardDirTerm_leftOnly`), `fluctVolumeTerm`,
   general volume entropy contraction (`sum_beta_dot_fluctVolumeTerm_eq`), physical face normal
   weight `physFaceFluxWeight`, skew-hybridized block contraction
   (`sum_beta_dot_fluctVolumeTerm_skewHybrid_eq`), mass-matrix projection duality
   (`transpose_quadProj_mul_volumeMassMatrix`, `quadProj_dotProduct_volumeMassMatrix`),
   `fluctDGRHS`, and operator-level left-slot gauge invariance (`fluctDGRHS_sub_left_eq`).
2. **Single-element semi-discrete entropy balance**: `elementDiscreteEntropy`, exact single-element
   entropy time-derivative identity (`hasDerivAt_elementDiscreteEntropy`), and single-element
   normal-dissipative entropy inequality (`deriv_elementDiscreteEntropy_le`).
3. **Closed/periodic multi-element entropy conservation and stability**:
   `fluctNormalInterfaceEntropyProd`, `totalElementDiscreteEntropy`, closed-mesh interface
   pairing identity (`hasDerivAt_totalElementDiscreteEntropy_closed`), multi-element entropy
   conservation (`hasDerivAt_totalElementDiscreteEntropy_ec`), and multi-element entropy
   stability (`deriv_totalElementDiscreteEntropy_es_le`).
4. **Coupled 2-element periodic example**: `ncModel_midpointSkewHybrid_periodic_witness`
   instantiating both conservative (`HasDerivAt ... 0 t`) and Rusanov dissipative (`deriv = -5 < 0`)
   coupling on the non-collocated under-integrated `midpointSkewHybridOp`.

## Main declarations

- `NumericalAnalysis.SummationByParts`: `fluctMatrix`, `fluctHadamardDirTerm`,
  `fluctHadamardDirTerm_leftOnly`, `fluctVolumeTerm`, `sum_beta_dot_fluctVolumeTerm_eq`,
  `physFaceFluxWeight`, `sum_beta_dot_fluctVolumeTerm_skewHybrid_eq`,
  `transpose_quadProj_mul_volumeMassMatrix`, `quadProj_dotProduct_volumeMassMatrix`, `fluctDGRHS`,
  `fluctDGRHS_sub_left_eq`, `elementDiscreteEntropy`, `hasDerivAt_elementDiscreteEntropy`,
  `deriv_elementDiscreteEntropy_le`, `fluctNormalInterfaceEntropyProd`,
  `totalElementDiscreteEntropy`, `hasDerivAt_totalElementDiscreteEntropy_closed`,
  `hasDerivAt_totalElementDiscreteEntropy_ec`, `deriv_totalElementDiscreteEntropy_es_le`,
  `ncModel_midpointSkewHybrid_periodic_witness`.

## References

* Maciej Waruszewski, Jeremy E. Kozdon, Lucas C. Wilcox, Thomas H. Gibson, Francis X. Giraldo,
  *Entropy Stable Discontinuous Galerkin Methods for Balance Laws in Non-Conservative Form:
  Applications to the Euler Equations with Gravity*, arXiv:2110.15920 (2021) (source licensed
  under CC0 1.0).
-/

@[expose] public section

open scoped Matrix

namespace NumericalAnalysis.SummationByParts

/-! ### 1. Hadamard Volume Operator, Mass-Matrix Duality, and Gauge Cancellation -/

section HadamardVolumeOperator

/-- Two-point fluctuation matrix
$\mathcal{D}_{rs,\alpha} = \mathcal{D}(\tilde q_r, x_r, \tilde q_s, x_s)_\alpha$
at combined nodes `r, s : n` for component `α : Fin nc`. -/
def fluctMatrix {n : Type*} {nc : ℕ} {X : Type*}
    (𝒟 : (Fin nc → ℝ) → X → (Fin nc → ℝ) → X → (Fin nc → ℝ))
    (qTilde : n → Fin nc → ℝ) (x : n → X) (α : Fin nc) : Matrix n n ℝ :=
  Matrix.of fun r s ↦ 𝒟 (qTilde r) (x r) (qTilde s) (x s) α

theorem fluctMatrix_def {n : Type*} {nc : ℕ} {X : Type*}
    (𝒟 : (Fin nc → ℝ) → X → (Fin nc → ℝ) → X → (Fin nc → ℝ))
    (qTilde : n → Fin nc → ℝ) (x : n → X) (α : Fin nc) :
    fluctMatrix 𝒟 qTilde x α = Matrix.of fun r s ↦ 𝒟 (qTilde r) (x r) (qTilde s) (x s) α := rfl

@[simp, grind =] theorem fluctMatrix_apply {n : Type*} {nc : ℕ} {X : Type*}
    (𝒟 : (Fin nc → ℝ) → X → (Fin nc → ℝ) → X → (Fin nc → ℝ))
    (qTilde : n → Fin nc → ℝ) (x : n → X) (α : Fin nc) (r s : n) :
    fluctMatrix 𝒟 qTilde x α r s = 𝒟 (qTilde r) (x r) (qTilde s) (x s) α := rfl

/-- Directional Hadamard volume flux-differencing operator for physical coordinate `j`:
$\sum_k \bigl(\mathrm{diag}(G_{jk})(Q_k \odot \mathcal{D}) -
(\mathcal{D} \odot Q_k^T)\mathrm{diag}(G_{jk})\bigr)\vec{1}$. -/
def fluctHadamardDirTerm {n : Type*} [Fintype n] [DecidableEq n] {d nc : ℕ} {X : Type*}
    (Q : Fin d → Matrix n n ℝ) (G : Fin d → Fin d → n → ℝ)
    (𝒟 : (Fin nc → ℝ) → X → (Fin nc → ℝ) → X → (Fin nc → ℝ))
    (qTilde : n → Fin nc → ℝ) (x : n → X) (j : Fin d) (α : Fin nc) : n → ℝ :=
  ∑ k : Fin d,
    (Matrix.diagonal (G j k) * (Q k ⊙ fluctMatrix 𝒟 qTilde x α) -
      (fluctMatrix 𝒟 qTilde x α ⊙ (Q k)ᵀ) * Matrix.diagonal (G j k)) *ᵥ (fun _ ↦ 1)

theorem fluctHadamardDirTerm_def {n : Type*} [Fintype n] [DecidableEq n] {d nc : ℕ} {X : Type*}
    (Q : Fin d → Matrix n n ℝ) (G : Fin d → Fin d → n → ℝ)
    (𝒟 : (Fin nc → ℝ) → X → (Fin nc → ℝ) → X → (Fin nc → ℝ))
    (qTilde : n → Fin nc → ℝ) (x : n → X) (j : Fin d) (α : Fin nc) :
    fluctHadamardDirTerm Q G 𝒟 qTilde x j α = ∑ k : Fin d,
      (Matrix.diagonal (G j k) * (Q k ⊙ fluctMatrix 𝒟 qTilde x α) -
        (fluctMatrix 𝒟 qTilde x α ⊙ (Q k)ᵀ) * Matrix.diagonal (G j k)) *ᵥ (fun _ ↦ 1) := rfl

@[simp, grind =] theorem fluctHadamardDirTerm_apply {n : Type*} [Fintype n] [DecidableEq n]
    {d nc : ℕ} {X : Type*} (Q : Fin d → Matrix n n ℝ) (G : Fin d → Fin d → n → ℝ)
    (𝒟 : (Fin nc → ℝ) → X → (Fin nc → ℝ) → X → (Fin nc → ℝ))
    (qTilde : n → Fin nc → ℝ) (x : n → X) (j : Fin d) (α : Fin nc) (r : n) :
    fluctHadamardDirTerm Q G 𝒟 qTilde x j α r = ∑ k : Fin d, ∑ s : n,
      (G j k r * Q k r s - Q k s r * G j k s) * 𝒟 (qTilde r) (x r) (qTilde s) (x s) α := by
  simp only [fluctHadamardDirTerm_def, Finset.sum_apply, Matrix.sub_mulVec, Pi.sub_apply,
    Matrix.mulVec, dotProduct, mul_one, Matrix.diagonal_mul, Matrix.mul_diagonal,
    Matrix.hadamard_apply, Matrix.transpose_apply, fluctMatrix_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun s _ ↦ by ring

/-- Difference linearity of `fluctHadamardDirTerm` in the two-point fluctuation flux. -/
theorem fluctHadamardDirTerm_sub {n : Type*} [Fintype n] [DecidableEq n] {d nc : ℕ} {X : Type*}
    (Q : Fin d → Matrix n n ℝ) (G : Fin d → Fin d → n → ℝ)
    (𝒟₁ 𝒟₂ : (Fin nc → ℝ) → X → (Fin nc → ℝ) → X → (Fin nc → ℝ))
    (qTilde : n → Fin nc → ℝ) (x : n → X) (j : Fin d) (α : Fin nc) :
    fluctHadamardDirTerm Q G (fun p y q x' ↦ 𝒟₁ p y q x' - 𝒟₂ p y q x') qTilde x j α =
      fluctHadamardDirTerm Q G 𝒟₁ qTilde x j α - fluctHadamardDirTerm Q G 𝒟₂ qTilde x j α := by
  ext r
  simp only [fluctHadamardDirTerm_apply, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]

/-- Gauge-freedom cancellation at the directional volume level: a purely left-slot shift
$\mathcal{D}_0(p, y, q, x) = d_0(p, y)$ collapses under `IsExactForConstants`, `IsDiscreteGCL`,
and $Q_k + Q_k^T = B_k$ to $-d_0(\tilde q_r, x_r) \sum_k (B_k G_{jk})_r$. -/
theorem fluctHadamardDirTerm_leftOnly {n : Type*} [Fintype n] [DecidableEq n] {d nc : ℕ}
    {X : Type*} {Q : Fin d → Matrix n n ℝ} {G : Fin d → Fin d → n → ℝ}
    {Bop : Fin d → Matrix n n ℝ} (hQ : ∀ k : Fin d, IsExactForConstants (Q k))
    (hGCL : IsDiscreteGCL Q G) (hSBP : ∀ k : Fin d, Q k + (Q k)ᵀ = Bop k)
    (d₀ : (Fin nc → ℝ) → X → (Fin nc → ℝ)) (qTilde : n → Fin nc → ℝ) (x : n → X)
    (j : Fin d) (α : Fin nc) (r : n) :
    fluctHadamardDirTerm Q G (fun p y _ _ ↦ d₀ p y) qTilde x j α r =
      -d₀ (qTilde r) (x r) α * ∑ k : Fin d, (Bop k *ᵥ G j k) r := by
  have hQsum : ∀ k : Fin d, ∑ s : n, Q k r s = 0 := fun k ↦ by
    have h := congr_fun (hQ k).mulVec_one r
    simpa [Matrix.mulVec, dotProduct] using h
  have hGCLr : ∑ k : Fin d, ∑ s : n, Q k r s * G j k s = 0 := by
    have h := congr_fun (hGCL j) r
    simpa [Matrix.mulVec, dotProduct, Finset.sum_apply] using h
  have hQs : ∀ k s, Q k s r = Bop k r s - Q k r s := fun k s ↦ by
    have h := congr_fun (congr_fun (hSBP k) r) s
    simp only [Matrix.add_apply, Matrix.transpose_apply] at h; linarith
  simp only [fluctHadamardDirTerm_apply, sub_mul, Finset.sum_sub_distrib]
  have h1 : ∑ k : Fin d, ∑ s : n, G j k r * Q k r s * d₀ (qTilde r) (x r) α = 0 := by
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    simp_rw [mul_assoc, ← Finset.mul_sum, ← Finset.sum_mul, hQsum k, zero_mul, mul_zero]
  have h2 : ∑ k : Fin d, ∑ s : n, Q k s r * G j k s * d₀ (qTilde r) (x r) α =
      d₀ (qTilde r) (x r) α * ∑ k : Fin d, (Bop k *ᵥ G j k) r := by
    calc
      ∑ k : Fin d, ∑ s : n, Q k s r * G j k s * d₀ (qTilde r) (x r) α
        = (∑ k : Fin d, ∑ s : n, (Bop k r s - Q k r s) * G j k s) * d₀ (qTilde r) (x r) α := by
            simp_rw [hQs, ← Finset.sum_mul]
      _ = ((∑ k : Fin d, ∑ s : n, Bop k r s * G j k s) -
            ∑ k : Fin d, ∑ s : n, Q k r s * G j k s) * d₀ (qTilde r) (x r) α := by
            have hsub : ∀ k : Fin d, (∑ s : n, (Bop k r s - Q k r s) * G j k s) =
                (∑ s : n, Bop k r s * G j k s) - ∑ s : n, Q k r s * G j k s := fun k ↦ by
              simp_rw [sub_mul, Finset.sum_sub_distrib]
            simp_rw [hsub, Finset.sum_sub_distrib]
      _ = d₀ (qTilde r) (x r) α * ∑ k : Fin d, (Bop k *ᵥ G j k) r := by
            rw [hGCLr, sub_zero, mul_comm]
            rfl
  rw [h1, h2, zero_sub, neg_mul]

/-- Full Hadamard volume flux-differencing operator summed over all physical coordinates `j`. -/
def fluctVolumeTerm {n : Type*} [Fintype n] [DecidableEq n] {d nc : ℕ} {X : Type*}
    (Q : Fin d → Matrix n n ℝ) (G : Fin d → Fin d → n → ℝ)
    (𝒟s : Fin d → (Fin nc → ℝ) → X → (Fin nc → ℝ) → X → (Fin nc → ℝ))
    (qTilde : n → Fin nc → ℝ) (x : n → X) (α : Fin nc) : n → ℝ :=
  ∑ j : Fin d, fluctHadamardDirTerm Q G (𝒟s j) qTilde x j α

theorem fluctVolumeTerm_def {n : Type*} [Fintype n] [DecidableEq n] {d nc : ℕ} {X : Type*}
    (Q : Fin d → Matrix n n ℝ) (G : Fin d → Fin d → n → ℝ)
    (𝒟s : Fin d → (Fin nc → ℝ) → X → (Fin nc → ℝ) → X → (Fin nc → ℝ))
    (qTilde : n → Fin nc → ℝ) (x : n → X) (α : Fin nc) :
    fluctVolumeTerm Q G 𝒟s qTilde x α =
      ∑ j : Fin d, fluctHadamardDirTerm Q G (𝒟s j) qTilde x j α := rfl

@[simp, grind =] theorem fluctVolumeTerm_apply {n : Type*} [Fintype n] [DecidableEq n]
    {d nc : ℕ} {X : Type*} (Q : Fin d → Matrix n n ℝ) (G : Fin d → Fin d → n → ℝ)
    (𝒟s : Fin d → (Fin nc → ℝ) → X → (Fin nc → ℝ) → X → (Fin nc → ℝ))
    (qTilde : n → Fin nc → ℝ) (x : n → X) (α : Fin nc) (r : n) :
    fluctVolumeTerm Q G 𝒟s qTilde x α r =
      ∑ j : Fin d, fluctHadamardDirTerm Q G (𝒟s j) qTilde x j α r := by
  rw [fluctVolumeTerm_def, Finset.sum_apply]

/-- Difference linearity of `fluctVolumeTerm` in the directional fluctuation fluxes. -/
theorem fluctVolumeTerm_sub {n : Type*} [Fintype n] [DecidableEq n] {d nc : ℕ} {X : Type*}
    (Q : Fin d → Matrix n n ℝ) (G : Fin d → Fin d → n → ℝ)
    (𝒟₁ 𝒟₂ : Fin d → (Fin nc → ℝ) → X → (Fin nc → ℝ) → X → (Fin nc → ℝ))
    (qTilde : n → Fin nc → ℝ) (x : n → X) (α : Fin nc) :
    fluctVolumeTerm Q G (fun j p y q x' ↦ 𝒟₁ j p y q x' - 𝒟₂ j p y q x') qTilde x α =
      fluctVolumeTerm Q G 𝒟₁ qTilde x α - fluctVolumeTerm Q G 𝒟₂ qTilde x α := by
  ext r
  simp only [fluctVolumeTerm_apply, Pi.sub_apply, fluctHadamardDirTerm_sub,
    Finset.sum_sub_distrib]

private lemma sum_beta_dot_fluctHadamardDirTerm_eq {n : Type*} [Fintype n] [DecidableEq n]
    {d nc : ℕ} {X : Type*} {Ω : Set ((Fin nc → ℝ) × X)}
    {β : (Fin nc → ℝ) → X → (Fin nc → ℝ)} {ζj : (Fin nc → ℝ) → X → ℝ}
    {Q : Fin d → Matrix n n ℝ} {G : Fin d → Fin d → n → ℝ} {Bop : Fin d → Matrix n n ℝ}
    {𝒟j : (Fin nc → ℝ) → X → (Fin nc → ℝ) → X → (Fin nc → ℝ)}
    {qTilde : n → Fin nc → ℝ} {x : n → X}
    (hQ : ∀ k : Fin d, IsExactForConstants (Q k)) (hGCL : IsDiscreteGCL Q G)
    (hSBP : ∀ k : Fin d, Q k + (Q k)ᵀ = Bop k) (hCS : IsConservativeShuffle Ω β ζj 𝒟j)
    (hq : ∀ r : n, (qTilde r, x r) ∈ Ω) (j : Fin d) :
    ∑ α : Fin nc, (fun r : n ↦ β (qTilde r) (x r) α) ⬝ᵥ
        fluctHadamardDirTerm Q G 𝒟j qTilde x j α =
      ∑ k : Fin d, G j k ⬝ᵥ (Bop k *ᵥ fun r ↦ ζj (qTilde r) (x r)) := by
  have hQsum : ∀ k r, ∑ s : n, Q k r s = 0 := fun k r ↦ by
    have h := congr_fun (hQ k).mulVec_one r
    simpa [Matrix.mulVec, dotProduct] using h
  have hQs : ∀ k r s, Q k r s = Bop k r s - Q k s r := fun k r s ↦ by
    have h := congr_fun (congr_fun (hSBP k) r) s
    simp only [Matrix.add_apply, Matrix.transpose_apply] at h; linarith
  have hGCLs : ∀ s, ∑ k : Fin d, ∑ r : n, Q k s r * G j k r = 0 := fun s ↦ by
    have h := congr_fun (hGCL j) s
    simpa [Matrix.mulVec, dotProduct, Finset.sum_apply] using h
  calc
    ∑ α : Fin nc, (fun r : n ↦ β (qTilde r) (x r) α) ⬝ᵥ
        fluctHadamardDirTerm Q G 𝒟j qTilde x j α
      = ∑ k : Fin d, ∑ r : n, ∑ s : n,
          ((G j k r * Q k r s) * (β (qTilde r) (x r) ⬝ᵥ 𝒟j (qTilde r) (x r) (qTilde s) (x s)) -
            (G j k s * Q k s r) *
              (β (qTilde r) (x r) ⬝ᵥ 𝒟j (qTilde r) (x r) (qTilde s) (x s))) := by
          simp_rw [dotProduct, fluctHadamardDirTerm_apply, Finset.mul_sum]
          rw [Finset.sum_comm]
          have h1 : ∀ r : n,
              (∑ α : Fin nc, ∑ k : Fin d, ∑ s : n, β (qTilde r) (x r) α *
                ((G j k r * Q k r s - Q k s r * G j k s) *
                  𝒟j (qTilde r) (x r) (qTilde s) (x s) α)) =
                ∑ k : Fin d, ∑ s : n, ∑ α : Fin nc, β (qTilde r) (x r) α *
                  ((G j k r * Q k r s - Q k s r * G j k s) *
                    𝒟j (qTilde r) (x r) (qTilde s) (x s) α) := fun r ↦ by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            rw [Finset.sum_comm]
          simp_rw [h1]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun r _ ↦
            Finset.sum_congr rfl fun s _ ↦ ?_
          simp_rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun α _ ↦ ?_; ring
    _ = ∑ k : Fin d, ∑ r : n, ∑ s : n,
          (G j k r * Q k r s) * (ζj (qTilde s) (x s) - ζj (qTilde r) (x r)) := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          simp_rw [Finset.sum_sub_distrib]
          rw [Finset.sum_comm (f := fun r s ↦
            (G j k s * Q k s r) * (β (qTilde r) (x r) ⬝ᵥ 𝒟j (qTilde r) (x r) (qTilde s) (x s)))]
          simp_rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun s _ ↦ ?_
          rw [← hCS.apply (hq r) (hq s)]; ring
    _ = ∑ k : Fin d, ∑ r : n, ∑ s : n, G j k r * Q k r s * ζj (qTilde s) (x s) := by
          refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun r _ ↦ ?_
          simp_rw [mul_sub, Finset.sum_sub_distrib]
          have hz : ∑ s : n, G j k r * Q k r s * ζj (qTilde r) (x r) = 0 := by
            simp_rw [mul_assoc, ← Finset.mul_sum, ← Finset.sum_mul, hQsum k r, zero_mul, mul_zero]
          rw [hz, sub_zero]
    _ = ∑ k : Fin d, G j k ⬝ᵥ (Bop k *ᵥ fun r ↦ ζj (qTilde r) (x r)) := by
          have hrew : ∀ k r s, G j k r * Q k r s * ζj (qTilde s) (x s) =
              G j k r * Bop k r s * ζj (qTilde s) (x s) -
                G j k r * Q k s r * ζj (qTilde s) (x s) := fun k r s ↦ by
            rw [hQs k r s]; ring
          simp_rw [hrew, Finset.sum_sub_distrib]
          have hzero : ∑ k : Fin d, ∑ r : n, ∑ s : n,
              G j k r * Q k s r * ζj (qTilde s) (x s) = 0 := by
            have hswap : ∀ k : Fin d,
                (∑ r : n, ∑ s : n, G j k r * Q k s r * ζj (qTilde s) (x s)) =
                  ∑ s : n, ∑ r : n, G j k r * Q k s r * ζj (qTilde s) (x s) :=
              fun _ ↦ Finset.sum_comm
            simp_rw [hswap]
            rw [Finset.sum_comm]
            refine Finset.sum_eq_zero fun s _ ↦ ?_
            have hfac : (∑ k : Fin d, ∑ r : n, G j k r * Q k s r * ζj (qTilde s) (x s)) =
                (∑ k : Fin d, ∑ r : n, Q k s r * G j k r) * ζj (qTilde s) (x s) := by
              rw [Finset.sum_mul]
              refine Finset.sum_congr rfl fun k _ ↦ ?_
              rw [Finset.sum_mul]
              refine Finset.sum_congr rfl fun r _ ↦ by ring
            rw [hfac, hGCLs s, zero_mul]
          rw [hzero, sub_zero]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          simp [dotProduct, Matrix.mulVec, Finset.mul_sum, mul_assoc]

/-- General volume entropy contraction: under `IsExactForConstants`, `IsDiscreteGCL`,
$Q_k + Q_k^T = B_k$, and `IsConservativeShuffle`, contracting the Hadamard volume term against
entropy variables collapses to $\sum_{j,k} G_{jk}^T B_k \zeta_j$. -/
theorem sum_beta_dot_fluctVolumeTerm_eq {n : Type*} [Fintype n] [DecidableEq n]
    {d nc : ℕ} {X : Type*} {Ω : Set ((Fin nc → ℝ) × X)}
    {β : (Fin nc → ℝ) → X → (Fin nc → ℝ)} {ζ : Fin d → (Fin nc → ℝ) → X → ℝ}
    {Q : Fin d → Matrix n n ℝ} {G : Fin d → Fin d → n → ℝ} {Bop : Fin d → Matrix n n ℝ}
    {𝒟s : Fin d → (Fin nc → ℝ) → X → (Fin nc → ℝ) → X → (Fin nc → ℝ)}
    {qTilde : n → Fin nc → ℝ} {x : n → X}
    (hQ : ∀ k : Fin d, IsExactForConstants (Q k)) (hGCL : IsDiscreteGCL Q G)
    (hSBP : ∀ k : Fin d, Q k + (Q k)ᵀ = Bop k)
    (hCS : ∀ j : Fin d, IsConservativeShuffle Ω β (ζ j) (𝒟s j))
    (hq : ∀ r : n, (qTilde r, x r) ∈ Ω) :
    ∑ α : Fin nc, (fun r : n ↦ β (qTilde r) (x r) α) ⬝ᵥ
        fluctVolumeTerm Q G 𝒟s qTilde x α =
      ∑ j : Fin d, ∑ k : Fin d, G j k ⬝ᵥ (Bop k *ᵥ fun r ↦ ζ j (qTilde r) (x r)) := by
  simp_rw [fluctVolumeTerm_def, dotProduct_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ ↦
    sum_beta_dot_fluctHadamardDirTerm_eq hQ hGCL hSBP (hCS j) hq j

/-- Physical outward normal weight at face node `m` in direction `j`:
$\sum_k G^f_{jk, m} B^f_{k, m}$. -/
def physFaceFluxWeight {d nf : ℕ} (Gf : Fin d → Fin d → Fin nf → ℝ)
    (bfDiag : Fin d → Fin nf → ℝ) (m : Fin nf) (j : Fin d) : ℝ :=
  ∑ k : Fin d, Gf j k m * bfDiag k m

theorem physFaceFluxWeight_def {d nf : ℕ} (Gf : Fin d → Fin d → Fin nf → ℝ)
    (bfDiag : Fin d → Fin nf → ℝ) (m : Fin nf) (j : Fin d) :
    physFaceFluxWeight Gf bfDiag m j = ∑ k : Fin d, Gf j k m * bfDiag k m := rfl

@[simp, grind =] theorem physFaceFluxWeight_apply {d nf : ℕ} (Gf : Fin d → Fin d → Fin nf → ℝ)
    (bfDiag : Fin d → Fin nf → ℝ) (m : Fin nf) (j : Fin d) :
    physFaceFluxWeight Gf bfDiag m j = ∑ k : Fin d, Gf j k m * bfDiag k m := rfl

/-- Skew-hybridized block specialization of `sum_beta_dot_fluctVolumeTerm_eq`: when
$Q_k + Q_k^T = \mathrm{diag}(0, \mathrm{diag}(B^f_k))$, the volume entropy contraction reduces
purely to the physical surface sum over face nodes `m`. -/
theorem sum_beta_dot_fluctVolumeTerm_skewHybrid_eq {nv nf d nc : ℕ} {X : Type*}
    {Ω : Set ((Fin nc → ℝ) × X)} {β : (Fin nc → ℝ) → X → (Fin nc → ℝ)}
    {ζ : Fin d → (Fin nc → ℝ) → X → ℝ}
    {Q : Fin d → Matrix (Fin nv ⊕ Fin nf) (Fin nv ⊕ Fin nf) ℝ}
    {Gv : Fin d → Fin d → Fin nv → ℝ} {Gf : Fin d → Fin d → Fin nf → ℝ}
    {bfDiag : Fin d → Fin nf → ℝ}
    {𝒟s : Fin d → (Fin nc → ℝ) → X → (Fin nc → ℝ) → X → (Fin nc → ℝ)}
    {qTilde : Fin nv ⊕ Fin nf → Fin nc → ℝ} {xv : Fin nv → X} {xf : Fin nf → X}
    (hQ : ∀ k : Fin d, IsExactForConstants (Q k))
    (hGCL : IsDiscreteGCL Q (fun j k ↦ Sum.elim (Gv j k) (Gf j k)))
    (hSBP : ∀ k : Fin d, Q k + (Q k)ᵀ = Matrix.fromBlocks 0 0 0 (Matrix.diagonal (bfDiag k)))
    (hCS : ∀ j : Fin d, IsConservativeShuffle Ω β (ζ j) (𝒟s j))
    (hq : ∀ r : Fin nv ⊕ Fin nf, (qTilde r, Sum.elim xv xf r) ∈ Ω) :
    ∑ α : Fin nc, (fun r : Fin nv ⊕ Fin nf ↦ β (qTilde r) (Sum.elim xv xf r) α) ⬝ᵥ
        fluctVolumeTerm Q (fun j k ↦ Sum.elim (Gv j k) (Gf j k)) 𝒟s qTilde (Sum.elim xv xf) α =
      ∑ m : Fin nf, ∑ j : Fin d,
        physFaceFluxWeight Gf bfDiag m j * ζ j (qTilde (Sum.inr m)) (xf m) := by
  rw [sum_beta_dot_fluctVolumeTerm_eq hQ hGCL hSBP hCS hq]
  have hblk : ∀ j k, Sum.elim (Gv j k) (Gf j k) ⬝ᵥ
      (Matrix.fromBlocks 0 0 0 (Matrix.diagonal (bfDiag k)) *ᵥ
        fun r ↦ ζ j (qTilde r) (Sum.elim xv xf r)) =
      ∑ m : Fin nf, Gf j k m * bfDiag k m * ζ j (qTilde (Sum.inr m)) (xf m) := fun j k ↦ by
    rw [dotProduct, Fintype.sum_sum_type, Matrix.fromBlocks_mulVec]
    simp only [Sum.elim_inl, Sum.elim_inr, Matrix.zero_mulVec, zero_add, Pi.zero_apply,
      mul_zero, Finset.sum_const_zero, Matrix.mulVec_diagonal, Function.comp_apply]
    exact Finset.sum_congr rfl fun m _ ↦ by ring
  simp_rw [hblk, physFaceFluxWeight_apply, Finset.sum_mul]
  have hswap : ∀ j : Fin d,
      (∑ k : Fin d, ∑ m : Fin nf, Gf j k m * bfDiag k m * ζ j (qTilde (Sum.inr m)) (xf m)) =
        ∑ m : Fin nf, ∑ k : Fin d, Gf j k m * bfDiag k m * ζ j (qTilde (Sum.inr m)) (xf m) :=
    fun _ ↦ Finset.sum_comm
  simp_rw [hswap]
  rw [Finset.sum_comm]

/-- Mass-matrix projection duality: $(P^v)^T M^v = W^v J^v V^v$ whenever $M^v$ is invertible. -/
theorem transpose_quadProj_mul_volumeMassMatrix {nv np : ℕ} {Vv : Matrix (Fin nv) (Fin np) ℝ}
    {wv jv : Fin nv → ℝ} (hM : IsUnit (volumeMassMatrix Vv wv jv)) :
    (quadProj Vv wv jv)ᵀ * volumeMassMatrix Vv wv jv =
      Matrix.diagonal (fun r ↦ wv r * jv r) * Vv := by
  have hinv_symm : ((volumeMassMatrix Vv wv jv)⁻¹)ᵀ = (volumeMassMatrix Vv wv jv)⁻¹ := by
    rw [Matrix.transpose_nonsing_inv, (isSymm_volumeMassMatrix Vv wv jv).eq]
  have hdet : IsUnit (volumeMassMatrix Vv wv jv).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp hM
  calc
    (quadProj Vv wv jv)ᵀ * volumeMassMatrix Vv wv jv
      = (Matrix.diagonal wv * Matrix.diagonal jv * Vv *
          ((volumeMassMatrix Vv wv jv)⁻¹)ᵀ) * volumeMassMatrix Vv wv jv := by
          rw [quadProj_def]
          simp only [Matrix.transpose_mul, Matrix.diagonal_transpose, Matrix.transpose_transpose,
            Matrix.mul_assoc]
    _ = Matrix.diagonal (fun r ↦ wv r * jv r) * Vv *
          ((volumeMassMatrix Vv wv jv)⁻¹ * volumeMassMatrix Vv wv jv) := by
          rw [hinv_symm, Matrix.diagonal_mul_diagonal, Matrix.mul_assoc, Matrix.mul_assoc]
    _ = Matrix.diagonal (fun r ↦ wv r * jv r) * Vv := by
          rw [Matrix.nonsing_inv_mul _ hdet, Matrix.mul_one]

/-- Inner-product duality between `quadProj` and `volumeMassMatrix`:
$(P^v u)^T (M^v v) = \sum_r w^v_r J^v_r u_r (V^v v)_r$. -/
theorem quadProj_dotProduct_volumeMassMatrix {nv np : ℕ} {Vv : Matrix (Fin nv) (Fin np) ℝ}
    {wv jv : Fin nv → ℝ} (hM : IsUnit (volumeMassMatrix Vv wv jv))
    (u : Fin nv → ℝ) (v : Fin np → ℝ) :
    (quadProj Vv wv jv *ᵥ u) ⬝ᵥ (volumeMassMatrix Vv wv jv *ᵥ v) =
      ∑ r : Fin nv, wv r * jv r * u r * (Vv *ᵥ v) r := by
  calc
    (quadProj Vv wv jv *ᵥ u) ⬝ᵥ (volumeMassMatrix Vv wv jv *ᵥ v)
      = (u ᵥ* (quadProj Vv wv jv)ᵀ) ⬝ᵥ (volumeMassMatrix Vv wv jv *ᵥ v) := by
          rw [← Matrix.vecMul_transpose]
    _ = u ⬝ᵥ ((quadProj Vv wv jv)ᵀ *ᵥ (volumeMassMatrix Vv wv jv *ᵥ v)) := by
          rw [← Matrix.dotProduct_mulVec]
    _ = u ⬝ᵥ (((quadProj Vv wv jv)ᵀ * volumeMassMatrix Vv wv jv) *ᵥ v) := by
          rw [Matrix.mulVec_mulVec]
    _ = u ⬝ᵥ ((Matrix.diagonal (fun r ↦ wv r * jv r) * Vv) *ᵥ v) := by
          rw [transpose_quadProj_mul_volumeMassMatrix hM]
    _ = ∑ r : Fin nv, wv r * jv r * u r * (Vv *ᵥ v) r := by
          rw [← Matrix.mulVec_mulVec]
          simp only [dotProduct, Matrix.mulVec_diagonal]
          exact Finset.sum_congr rfl fun r _ ↦ by ring

/-- Semi-discrete DG modal time-derivative RHS in Castro–Renac fluctuation form on a
skew-hybridized SBP element. -/
noncomputable def fluctDGRHS {nv nf np d nc : ℕ} {X : Type*}
    (Vv : Matrix (Fin nv) (Fin np) ℝ) (Vf : Matrix (Fin nf) (Fin np) ℝ)
    (wv jv : Fin nv → ℝ) (Q : Fin d → Matrix (Fin nv ⊕ Fin nf) (Fin nv ⊕ Fin nf) ℝ)
    (Gv : Fin d → Fin d → Fin nv → ℝ) (Gf : Fin d → Fin d → Fin nf → ℝ)
    (Bf : Fin d → Matrix (Fin nf) (Fin nf) ℝ)
    (𝒟s : Fin d → (Fin nc → ℝ) → X → (Fin nc → ℝ) → X → (Fin nc → ℝ))
    (g : (Fin nc → ℝ) → X → (Fin nc → ℝ)) (𝒟surf : Fin d → Fin nf → Fin nc → ℝ)
    (qTilde : Fin nv ⊕ Fin nf → Fin nc → ℝ) (xv : Fin nv → X) (xf : Fin nf → X)
    (α : Fin nc) : Fin np → ℝ :=
  (volumeMassMatrix Vv wv jv)⁻¹ *ᵥ
    (Vvᵀ *ᵥ (fun r ↦ jv r * wv r * g (qTilde (Sum.inl r)) (xv r) α) -
      (combinedVandermonde Vv Vf)ᵀ *ᵥ
        fluctVolumeTerm Q (fun j k ↦ Sum.elim (Gv j k) (Gf j k)) 𝒟s qTilde
          (Sum.elim xv xf) α -
      ∑ j : Fin d, ∑ k : Fin d,
        Vfᵀ *ᵥ (Matrix.diagonal (Gf j k) *ᵥ (Bf k *ᵥ fun m ↦ 𝒟surf j m α)))

theorem fluctDGRHS_def {nv nf np d nc : ℕ} {X : Type*}
    (Vv : Matrix (Fin nv) (Fin np) ℝ) (Vf : Matrix (Fin nf) (Fin np) ℝ)
    (wv jv : Fin nv → ℝ) (Q : Fin d → Matrix (Fin nv ⊕ Fin nf) (Fin nv ⊕ Fin nf) ℝ)
    (Gv : Fin d → Fin d → Fin nv → ℝ) (Gf : Fin d → Fin d → Fin nf → ℝ)
    (Bf : Fin d → Matrix (Fin nf) (Fin nf) ℝ)
    (𝒟s : Fin d → (Fin nc → ℝ) → X → (Fin nc → ℝ) → X → (Fin nc → ℝ))
    (g : (Fin nc → ℝ) → X → (Fin nc → ℝ)) (𝒟surf : Fin d → Fin nf → Fin nc → ℝ)
    (qTilde : Fin nv ⊕ Fin nf → Fin nc → ℝ) (xv : Fin nv → X) (xf : Fin nf → X)
    (α : Fin nc) :
    fluctDGRHS Vv Vf wv jv Q Gv Gf Bf 𝒟s g 𝒟surf qTilde xv xf α =
      (volumeMassMatrix Vv wv jv)⁻¹ *ᵥ
        (Vvᵀ *ᵥ (fun r ↦ jv r * wv r * g (qTilde (Sum.inl r)) (xv r) α) -
          (combinedVandermonde Vv Vf)ᵀ *ᵥ
            fluctVolumeTerm Q (fun j k ↦ Sum.elim (Gv j k) (Gf j k)) 𝒟s qTilde
              (Sum.elim xv xf) α -
          ∑ j : Fin d, ∑ k : Fin d,
            Vfᵀ *ᵥ (Matrix.diagonal (Gf j k) *ᵥ (Bf k *ᵥ fun m ↦ 𝒟surf j m α))) := rfl

theorem fluctDGRHS_apply {nv nf np d nc : ℕ} {X : Type*}
    (Vv : Matrix (Fin nv) (Fin np) ℝ) (Vf : Matrix (Fin nf) (Fin np) ℝ)
    (wv jv : Fin nv → ℝ) (Q : Fin d → Matrix (Fin nv ⊕ Fin nf) (Fin nv ⊕ Fin nf) ℝ)
    (Gv : Fin d → Fin d → Fin nv → ℝ) (Gf : Fin d → Fin d → Fin nf → ℝ)
    (Bf : Fin d → Matrix (Fin nf) (Fin nf) ℝ)
    (𝒟s : Fin d → (Fin nc → ℝ) → X → (Fin nc → ℝ) → X → (Fin nc → ℝ))
    (g : (Fin nc → ℝ) → X → (Fin nc → ℝ)) (𝒟surf : Fin d → Fin nf → Fin nc → ℝ)
    (qTilde : Fin nv ⊕ Fin nf → Fin nc → ℝ) (xv : Fin nv → X) (xf : Fin nf → X)
    (α : Fin nc) (i : Fin np) :
    fluctDGRHS Vv Vf wv jv Q Gv Gf Bf 𝒟s g 𝒟surf qTilde xv xf α i =
      ((volumeMassMatrix Vv wv jv)⁻¹ *ᵥ
        (Vvᵀ *ᵥ (fun r ↦ jv r * wv r * g (qTilde (Sum.inl r)) (xv r) α) -
          (combinedVandermonde Vv Vf)ᵀ *ᵥ
            fluctVolumeTerm Q (fun j k ↦ Sum.elim (Gv j k) (Gf j k)) 𝒟s qTilde
              (Sum.elim xv xf) α -
          ∑ j : Fin d, ∑ k : Fin d,
            Vfᵀ *ᵥ (Matrix.diagonal (Gf j k) *ᵥ (Bf k *ᵥ fun m ↦ 𝒟surf j m α)))) i := rfl

/-- Gauge-freedom cancellation of the DG semi-discrete operator: subtracting any purely
left-slot function $d_0(p, y)$ simultaneously from both $\mathcal{D}_j(p, y, q, x)$ and
$\mathcal{D}^*_j$ leaves `fluctDGRHS` identically unchanged under `IsExactForConstants`,
`IsDiscreteGCL`, and $Q_k + Q_k^T = \mathrm{diag}(0, \mathrm{diag}(B^f_k))$. -/
theorem fluctDGRHS_sub_left_eq {nv nf np d nc : ℕ} {X : Type*}
    (Vv : Matrix (Fin nv) (Fin np) ℝ) (Vf : Matrix (Fin nf) (Fin np) ℝ) (wv jv : Fin nv → ℝ)
    {Q : Fin d → Matrix (Fin nv ⊕ Fin nf) (Fin nv ⊕ Fin nf) ℝ}
    {Gv : Fin d → Fin d → Fin nv → ℝ} {Gf : Fin d → Fin d → Fin nf → ℝ}
    {bfDiag : Fin d → Fin nf → ℝ} (hQ : ∀ k : Fin d, IsExactForConstants (Q k))
    (hGCL : IsDiscreteGCL Q (fun j k ↦ Sum.elim (Gv j k) (Gf j k)))
    (hSBP : ∀ k : Fin d, Q k + (Q k)ᵀ = Matrix.fromBlocks 0 0 0 (Matrix.diagonal (bfDiag k)))
    (𝒟s : Fin d → (Fin nc → ℝ) → X → (Fin nc → ℝ) → X → (Fin nc → ℝ))
    (d₀ : Fin d → (Fin nc → ℝ) → X → (Fin nc → ℝ))
    (g : (Fin nc → ℝ) → X → (Fin nc → ℝ)) (𝒟surf : Fin d → Fin nf → Fin nc → ℝ)
    (qTilde : Fin nv ⊕ Fin nf → Fin nc → ℝ) (xv : Fin nv → X) (xf : Fin nf → X) (α : Fin nc) :
    fluctDGRHS Vv Vf wv jv Q Gv Gf (fun k ↦ Matrix.diagonal (bfDiag k))
        (fun j p y q x ↦ 𝒟s j p y q x - d₀ j p y) g
        (fun j m ↦ 𝒟surf j m - d₀ j (qTilde (Sum.inr m)) (xf m)) qTilde xv xf α =
      fluctDGRHS Vv Vf wv jv Q Gv Gf (fun k ↦ Matrix.diagonal (bfDiag k))
        𝒟s g 𝒟surf qTilde xv xf α := by
  simp only [fluctDGRHS_def]
  congr 1
  have hvol : fluctVolumeTerm Q (fun j k ↦ Sum.elim (Gv j k) (Gf j k))
      (fun j p y _ _ ↦ d₀ j p y) qTilde (Sum.elim xv xf) α =
      Sum.elim (0 : Fin nv → ℝ) (fun m ↦ -∑ j : Fin d, ∑ k : Fin d,
        Gf j k m * bfDiag k m * d₀ j (qTilde (Sum.inr m)) (xf m) α) := by
    ext (r | m)
    · rw [fluctVolumeTerm_apply]
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      rw [fluctHadamardDirTerm_leftOnly hQ hGCL hSBP (d₀ j)]
      have hs : ∀ k, (Matrix.fromBlocks (0 : Matrix (Fin nv) (Fin nv) ℝ)
          (0 : Matrix (Fin nv) (Fin nf) ℝ) (0 : Matrix (Fin nf) (Fin nv) ℝ)
          (Matrix.diagonal (bfDiag k)) *ᵥ Sum.elim (Gv j k) (Gf j k)) (Sum.inl r) = 0 :=
        fun k ↦ by rw [Matrix.fromBlocks_mulVec]; simp
      simp [hs]
    · rw [fluctVolumeTerm_apply]
      simp only [Sum.elim_inr]
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [fluctHadamardDirTerm_leftOnly hQ hGCL hSBP (d₀ j)]
      have hs : ∀ k, (Matrix.fromBlocks (0 : Matrix (Fin nv) (Fin nv) ℝ)
          (0 : Matrix (Fin nv) (Fin nf) ℝ) (0 : Matrix (Fin nf) (Fin nv) ℝ)
          (Matrix.diagonal (bfDiag k)) *ᵥ Sum.elim (Gv j k) (Gf j k)) (Sum.inr m) =
          bfDiag k m * Gf j k m := fun k ↦ by
        rw [Matrix.fromBlocks_mulVec]; simp [Matrix.mulVec_diagonal]
      simp_rw [hs, Sum.elim_inr, Finset.mul_sum, neg_mul, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun k _ ↦ by ring
  have hV : (combinedVandermonde Vv Vf)ᵀ *ᵥ
      fluctVolumeTerm Q (fun j k ↦ Sum.elim (Gv j k) (Gf j k))
        (fun j p y _ _ ↦ d₀ j p y) qTilde (Sum.elim xv xf) α =
      -∑ j : Fin d, ∑ k : Fin d,
        Vfᵀ *ᵥ (Matrix.diagonal (Gf j k) *ᵥ (Matrix.diagonal (bfDiag k) *ᵥ
          fun m ↦ d₀ j (qTilde (Sum.inr m)) (xf m) α)) := by
    rw [hvol, combinedVandermonde_def, Matrix.transpose_fromRows, Matrix.fromCols_mulVec]
    simp only [Function.comp_def, Sum.elim_inl, Sum.elim_inr, Matrix.mulVec_zero, zero_add]
    have hdiag : ∀ j k, Vfᵀ *ᵥ (Matrix.diagonal (Gf j k) *ᵥ (Matrix.diagonal (bfDiag k) *ᵥ
        fun m ↦ d₀ j (qTilde (Sum.inr m)) (xf m) α)) =
        fun i ↦ ∑ m : Fin nf, Vf m i * (Gf j k m * bfDiag k m *
          d₀ j (qTilde (Sum.inr m)) (xf m) α) := fun j k ↦ by
      ext i
      rw [Matrix.mulVec, dotProduct]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [Matrix.transpose_apply, Matrix.mulVec_diagonal, Matrix.mulVec_diagonal]
      ring
    ext i
    simp only [Pi.neg_apply, Finset.sum_apply, hdiag]
    rw [Matrix.mulVec, dotProduct]
    simp_rw [Matrix.transpose_apply, mul_neg, Finset.sum_neg_distrib, Finset.mul_sum]
    congr 1
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.sum_comm]
  have hS : ∑ j : Fin d, ∑ k : Fin d, Vfᵀ *ᵥ (Matrix.diagonal (Gf j k) *ᵥ
      (Matrix.diagonal (bfDiag k) *ᵥ fun m ↦ (𝒟surf j m - d₀ j (qTilde (Sum.inr m)) (xf m)) α)) =
      (∑ j : Fin d, ∑ k : Fin d, Vfᵀ *ᵥ (Matrix.diagonal (Gf j k) *ᵥ
        (Matrix.diagonal (bfDiag k) *ᵥ fun m ↦ 𝒟surf j m α))) -
      ∑ j : Fin d, ∑ k : Fin d, Vfᵀ *ᵥ (Matrix.diagonal (Gf j k) *ᵥ
        (Matrix.diagonal (bfDiag k) *ᵥ fun m ↦ d₀ j (qTilde (Sum.inr m)) (xf m) α)) := by
    simp_rw [show ∀ j, (fun m ↦ (𝒟surf j m - d₀ j (qTilde (Sum.inr m)) (xf m)) α) =
        (fun m ↦ 𝒟surf j m α) - fun m ↦ d₀ j (qTilde (Sum.inr m)) (xf m) α from fun _ ↦ rfl,
      Matrix.mulVec_sub, Finset.sum_sub_distrib]
  rw [fluctVolumeTerm_sub, Matrix.mulVec_sub, hV, hS]
  abel

end HadamardVolumeOperator

/-! ### 2. Single-Element Semi-Discrete Entropy Balance and Inequality -/

section SingleElementEntropy

/-- Single-element discrete mathematical entropy $\sum_r w^v_r J^v_r \eta((V^v q^N)_r, x^v_r)$. -/
def elementDiscreteEntropy {nv np nc : ℕ} {X : Type*}
    (Vv : Matrix (Fin nv) (Fin np) ℝ) (wv jv : Fin nv → ℝ) (η : (Fin nc → ℝ) → X → ℝ)
    (xv : Fin nv → X) (qN : Fin nc → Fin np → ℝ) : ℝ :=
  ∑ r : Fin nv, wv r * jv r * η (fun α ↦ (Vv *ᵥ qN α) r) (xv r)

theorem elementDiscreteEntropy_def {nv np nc : ℕ} {X : Type*}
    (Vv : Matrix (Fin nv) (Fin np) ℝ) (wv jv : Fin nv → ℝ) (η : (Fin nc → ℝ) → X → ℝ)
    (xv : Fin nv → X) (qN : Fin nc → Fin np → ℝ) :
    elementDiscreteEntropy Vv wv jv η xv qN =
      ∑ r : Fin nv, wv r * jv r * η (fun α ↦ (Vv *ᵥ qN α) r) (xv r) := rfl

@[simp, grind =] theorem elementDiscreteEntropy_apply {nv np nc : ℕ} {X : Type*}
    (Vv : Matrix (Fin nv) (Fin np) ℝ) (wv jv : Fin nv → ℝ) (η : (Fin nc → ℝ) → X → ℝ)
    (xv : Fin nv → X) (qN : Fin nc → Fin np → ℝ) :
    elementDiscreteEntropy Vv wv jv η xv qN =
      ∑ r : Fin nv, wv r * jv r * η (fun α ↦ (Vv *ᵥ qN α) r) (xv r) := rfl

variable {nv nf np d nc : ℕ} {X : Type*} {Ω : Set ((Fin nc → ℝ) × X)}
  {Vv : Matrix (Fin nv) (Fin np) ℝ} {Vf : Matrix (Fin nf) (Fin np) ℝ} {wv jv : Fin nv → ℝ}
  {Q : Fin d → Matrix (Fin nv ⊕ Fin nf) (Fin nv ⊕ Fin nf) ℝ}
  {Gv : Fin d → Fin d → Fin nv → ℝ} {Gf : Fin d → Fin d → Fin nf → ℝ}
  {bfDiag : Fin d → Fin nf → ℝ} {η : (Fin nc → ℝ) → X → ℝ}
  {β : (Fin nc → ℝ) → X → (Fin nc → ℝ)} {ζ : Fin d → (Fin nc → ℝ) → X → ℝ}
  {𝒟s : Fin d → (Fin nc → ℝ) → X → (Fin nc → ℝ) → X → (Fin nc → ℝ)}
  {g : (Fin nc → ℝ) → X → (Fin nc → ℝ)} {𝒟surf : Fin d → Fin nf → Fin nc → ℝ}
  {qTilde : Fin nv ⊕ Fin nf → Fin nc → ℝ} {xv : Fin nv → X} {xf : Fin nf → X}
  {qN : ℝ → Fin nc → Fin np → ℝ} {t : ℝ}

/-- Exact single-element semi-discrete entropy balance on a skew-hybridized SBP element:
$\frac{d}{dt} \sum_r w^v_r J^v_r \eta(q^v_r, x^v_r) = \sum_r w^v_r J^v_r \beta_r \cdot g_r -
\sum_{m, j} n^f_{m, j} (\zeta_j(\tilde q^f_m, x^f_m) +
\beta(\tilde q^f_m, x^f_m) \cdot \mathcal{D}^*_{j, m})$. -/
theorem hasDerivAt_elementDiscreteEntropy
    (hM : IsUnit (volumeMassMatrix Vv wv jv)) (hQ : ∀ k : Fin d, IsExactForConstants (Q k))
    (hGCL : IsDiscreteGCL Q (fun j k ↦ Sum.elim (Gv j k) (Gf j k)))
    (hSBP : ∀ k : Fin d, Q k + (Q k)ᵀ = Matrix.fromBlocks 0 0 0 (Matrix.diagonal (bfDiag k)))
    (hCS : ∀ j : Fin d, IsConservativeShuffle Ω β (ζ j) (𝒟s j))
    (hq : ∀ r : Fin nv ⊕ Fin nf, (qTilde r, Sum.elim xv xf r) ∈ Ω)
    (hβproj : ∀ r : Fin nv ⊕ Fin nf, β (qTilde r) (Sum.elim xv xf r) =
      fun α ↦ (combinedVandermonde Vv Vf *ᵥ
        (quadProj Vv wv jv *ᵥ fun v ↦ β (fun c ↦ (Vv *ᵥ qN t c) v) (xv v) α)) r)
    (hode : ∀ α : Fin nc, HasDerivAt (fun τ ↦ qN τ α)
      (fluctDGRHS Vv Vf wv jv Q Gv Gf (fun k ↦ Matrix.diagonal (bfDiag k))
        𝒟s g 𝒟surf qTilde xv xf α) t)
    (hη : ∀ r : Fin nv, DifferentiableAt ℝ (fun q ↦ η q (xv r)) (fun c ↦ (Vv *ᵥ qN t c) r))
    (hβ : ∀ r : Fin nv, ∀ v, fderiv ℝ (fun q ↦ η q (xv r)) (fun c ↦ (Vv *ᵥ qN t c) r) v =
      β (fun c ↦ (Vv *ᵥ qN t c) r) (xv r) ⬝ᵥ v) :
    HasDerivAt (fun τ ↦ elementDiscreteEntropy Vv wv jv η xv (qN τ))
      (∑ r : Fin nv, wv r * jv r *
          (β (qTilde (Sum.inl r)) (xv r) ⬝ᵥ g (qTilde (Sum.inl r)) (xv r)) -
        ∑ m : Fin nf, ∑ j : Fin d, physFaceFluxWeight Gf bfDiag m j *
          (ζ j (qTilde (Sum.inr m)) (xf m) +
            β (qTilde (Sum.inr m)) (xf m) ⬝ᵥ 𝒟surf j m)) t := by
  let qN' : Fin nc → Fin np → ℝ :=
    fluctDGRHS Vv Vf wv jv Q Gv Gf (fun k ↦ Matrix.diagonal (bfDiag k)) 𝒟s g 𝒟surf qTilde xv xf
  let βN : Fin nc → Fin np → ℝ := fun α ↦
    quadProj Vv wv jv *ᵥ fun v ↦ β (fun c ↦ (Vv *ᵥ qN t c) v) (xv v) α
  have hq_node : ∀ r : Fin nv, HasDerivAt (fun τ α ↦ (Vv *ᵥ qN τ α) r)
      (fun α ↦ (Vv *ᵥ qN' α) r) t := fun r ↦ by
    rw [hasDerivAt_pi]; intro α
    have hsum := HasDerivAt.fun_sum (u := Finset.univ) fun i _ ↦
      ((hasDerivAt_pi.mp (hode α)) i).const_mul (Vv r i)
    simpa only [Matrix.mulVec, dotProduct] using hsum
  have hη_node : ∀ r : Fin nv,
      HasDerivAt (fun τ ↦ wv r * jv r * η (fun α ↦ (Vv *ᵥ qN τ α) r) (xv r))
        (wv r * jv r * (β (fun c ↦ (Vv *ᵥ qN t c) r) (xv r) ⬝ᵥ fun α ↦ (Vv *ᵥ qN' α) r)) t :=
    fun r ↦ (hasDerivAt_comp_of_gradient (w := fun q ↦ β q (xv r))
      (hq_node r) (hη r) (hβ r)).const_mul (wv r * jv r)
  have hderiv : HasDerivAt (fun τ ↦ elementDiscreteEntropy Vv wv jv η xv (qN τ))
      (∑ r : Fin nv, wv r * jv r *
        (β (fun c ↦ (Vv *ᵥ qN t c) r) (xv r) ⬝ᵥ fun α ↦ (Vv *ᵥ qN' α) r)) t := by
    simpa only [elementDiscreteEntropy_def] using HasDerivAt.fun_sum fun r _ ↦ hη_node r
  have hdet : IsUnit (volumeMassMatrix Vv wv jv).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp hM
  have hmass : ∀ α, volumeMassMatrix Vv wv jv *ᵥ qN' α =
      Vvᵀ *ᵥ (fun r ↦ jv r * wv r * g (qTilde (Sum.inl r)) (xv r) α) -
        (combinedVandermonde Vv Vf)ᵀ *ᵥ
          fluctVolumeTerm Q (fun j k ↦ Sum.elim (Gv j k) (Gf j k)) 𝒟s qTilde
            (Sum.elim xv xf) α -
        ∑ j : Fin d, ∑ k : Fin d, Vfᵀ *ᵥ (Matrix.diagonal (Gf j k) *ᵥ
          (Matrix.diagonal (bfDiag k) *ᵥ fun m ↦ 𝒟surf j m α)) := fun α ↦ by
    simp only [qN', fluctDGRHS_def, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet,
      Matrix.one_mulVec]
  have hβ_inl : ∀ r : Fin nv, ∀ α, (Vv *ᵥ βN α) r = β (qTilde (Sum.inl r)) (xv r) α :=
    fun r α ↦ by
      have h := congr_fun (hβproj (Sum.inl r)) α
      rw [combinedVandermonde_mulVec, Sum.elim_inl] at h
      exact h.symm
  have hβ_inr : ∀ m : Fin nf, ∀ α, (Vf *ᵥ βN α) m = β (qTilde (Sum.inr m)) (xf m) α :=
    fun m α ↦ by
      have h := congr_fun (hβproj (Sum.inr m)) α
      rw [combinedVandermonde_mulVec, Sum.elim_inr] at h
      exact h.symm
  have hβ_comb : ∀ α, combinedVandermonde Vv Vf *ᵥ βN α =
      fun r ↦ β (qTilde r) (Sum.elim xv xf r) α := fun α ↦ by
    ext r; exact (congr_fun (hβproj r) α).symm
  have hLHS : ∑ r : Fin nv, wv r * jv r *
      (β (fun c ↦ (Vv *ᵥ qN t c) r) (xv r) ⬝ᵥ fun α ↦ (Vv *ᵥ qN' α) r) =
      ∑ α : Fin nc, βN α ⬝ᵥ (volumeMassMatrix Vv wv jv *ᵥ qN' α) := by
    calc
      ∑ r : Fin nv, wv r * jv r *
          (β (fun c ↦ (Vv *ᵥ qN t c) r) (xv r) ⬝ᵥ fun α ↦ (Vv *ᵥ qN' α) r)
        = ∑ α : Fin nc, ∑ r : Fin nv, wv r * jv r *
            β (fun c ↦ (Vv *ᵥ qN t c) r) (xv r) α * (Vv *ᵥ qN' α) r := by
            simp_rw [dotProduct, Finset.mul_sum]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun α _ ↦ Finset.sum_congr rfl fun r _ ↦ by ring
      _ = ∑ α : Fin nc, βN α ⬝ᵥ (volumeMassMatrix Vv wv jv *ᵥ qN' α) := by
            refine Finset.sum_congr rfl fun α _ ↦ ?_
            exact (quadProj_dotProduct_volumeMassMatrix hM _ (qN' α)).symm
  have hsrc : ∑ α : Fin nc, βN α ⬝ᵥ
      (Vvᵀ *ᵥ fun r ↦ jv r * wv r * g (qTilde (Sum.inl r)) (xv r) α) =
      ∑ r : Fin nv, wv r * jv r *
        (β (qTilde (Sum.inl r)) (xv r) ⬝ᵥ g (qTilde (Sum.inl r)) (xv r)) := by
    simp_rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, dotProduct, hβ_inl, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun α _ ↦ by ring
  have hvol : ∑ α : Fin nc, βN α ⬝ᵥ ((combinedVandermonde Vv Vf)ᵀ *ᵥ
      fluctVolumeTerm Q (fun j k ↦ Sum.elim (Gv j k) (Gf j k)) 𝒟s qTilde
        (Sum.elim xv xf) α) =
      ∑ m : Fin nf, ∑ j : Fin d, physFaceFluxWeight Gf bfDiag m j *
        ζ j (qTilde (Sum.inr m)) (xf m) := by
    simp_rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, hβ_comb]
    exact sum_beta_dot_fluctVolumeTerm_skewHybrid_eq hQ hGCL hSBP hCS hq
  have hsurf : ∑ α : Fin nc, βN α ⬝ᵥ (∑ j : Fin d, ∑ k : Fin d, Vfᵀ *ᵥ
      (Matrix.diagonal (Gf j k) *ᵥ (Matrix.diagonal (bfDiag k) *ᵥ fun m ↦ 𝒟surf j m α))) =
      ∑ m : Fin nf, ∑ j : Fin d, physFaceFluxWeight Gf bfDiag m j *
        (β (qTilde (Sum.inr m)) (xf m) ⬝ᵥ 𝒟surf j m) := by
    have hterm : ∀ α j k, βN α ⬝ᵥ (Vfᵀ *ᵥ (Matrix.diagonal (Gf j k) *ᵥ
        (Matrix.diagonal (bfDiag k) *ᵥ fun m ↦ 𝒟surf j m α))) =
        ∑ m : Fin nf, Gf j k m * bfDiag k m * β (qTilde (Sum.inr m)) (xf m) α *
          𝒟surf j m α := fun α j k ↦ by
      rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, dotProduct]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [hβ_inr m α, Matrix.mulVec_diagonal, Matrix.mulVec_diagonal]
      ring
    simp_rw [dotProduct_sum, hterm]
    rw [Finset.sum_comm]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    conv_lhs =>
      arg 2; ext α
      rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [physFaceFluxWeight_apply, dotProduct, Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun α _ ↦ by ring
  have hbal : ∑ r : Fin nv, wv r * jv r *
      (β (fun c ↦ (Vv *ᵥ qN t c) r) (xv r) ⬝ᵥ fun α ↦ (Vv *ᵥ qN' α) r) =
      ∑ r : Fin nv, wv r * jv r * (β (qTilde (Sum.inl r)) (xv r) ⬝ᵥ g (qTilde (Sum.inl r)) (xv r)) -
        ∑ m : Fin nf, ∑ j : Fin d, physFaceFluxWeight Gf bfDiag m j *
          (ζ j (qTilde (Sum.inr m)) (xf m) + β (qTilde (Sum.inr m)) (xf m) ⬝ᵥ 𝒟surf j m) := by
    rw [hLHS]
    simp_rw [hmass, dotProduct_sub, Finset.sum_sub_distrib, hsrc, hvol, hsurf, mul_add,
      Finset.sum_add_distrib]
    ring
  rwa [hbal] at hderiv

/-- Single-element semi-discrete entropy bound under `IsNormalDissipativeShuffle`: the entropy
time derivative is bounded above by the volume source production plus the exterior trace term. -/
theorem deriv_elementDiscreteEntropy_le
    {𝒟n : (Fin d → ℝ) → (Fin nc → ℝ) → X → (Fin nc → ℝ) → X → (Fin nc → ℝ)}
    {wJ : Fin nf → ℝ} {nOut : Fin nf → Fin d → ℝ}
    {qExt : Fin nf → Fin nc → ℝ} {xExt : Fin nf → X}
    (hM : IsUnit (volumeMassMatrix Vv wv jv)) (hQ : ∀ k : Fin d, IsExactForConstants (Q k))
    (hGCL : IsDiscreteGCL Q (fun j k ↦ Sum.elim (Gv j k) (Gf j k)))
    (hSBP : ∀ k : Fin d, Q k + (Q k)ᵀ = Matrix.fromBlocks 0 0 0 (Matrix.diagonal (bfDiag k)))
    (hCS : ∀ j : Fin d, IsConservativeShuffle Ω β (ζ j) (𝒟s j))
    (hq : ∀ r : Fin nv ⊕ Fin nf, (qTilde r, Sum.elim xv xf r) ∈ Ω)
    (hqExt : ∀ m : Fin nf, (qExt m, xExt m) ∈ Ω)
    (hWeight : ∀ m j, physFaceFluxWeight Gf bfDiag m j = wJ m * nOut m j) (hwJ : ∀ m, 0 ≤ wJ m)
    (h𝒟 : ∀ m : Fin nf, ∑ j : Fin d, physFaceFluxWeight Gf bfDiag m j • 𝒟surf j m =
      wJ m • 𝒟n (nOut m) (qTilde (Sum.inr m)) (xf m) (qExt m) (xExt m))
    (hNDS : ∀ m : Fin nf, IsNormalDissipativeShuffle Ω β ζ 𝒟n (nOut m))
    (hβproj : ∀ r : Fin nv ⊕ Fin nf, β (qTilde r) (Sum.elim xv xf r) =
      fun α ↦ (combinedVandermonde Vv Vf *ᵥ
        (quadProj Vv wv jv *ᵥ fun v ↦ β (fun c ↦ (Vv *ᵥ qN t c) v) (xv v) α)) r)
    (hode : ∀ α : Fin nc, HasDerivAt (fun τ ↦ qN τ α)
      (fluctDGRHS Vv Vf wv jv Q Gv Gf (fun k ↦ Matrix.diagonal (bfDiag k))
        𝒟s g 𝒟surf qTilde xv xf α) t)
    (hη : ∀ r : Fin nv, DifferentiableAt ℝ (fun q ↦ η q (xv r)) (fun c ↦ (Vv *ᵥ qN t c) r))
    (hβ : ∀ r : Fin nv, ∀ v, fderiv ℝ (fun q ↦ η q (xv r)) (fun c ↦ (Vv *ᵥ qN t c) r) v =
      β (fun c ↦ (Vv *ᵥ qN t c) r) (xv r) ⬝ᵥ v) :
    deriv (fun τ ↦ elementDiscreteEntropy Vv wv jv η xv (qN τ)) t ≤
      ∑ r : Fin nv, wv r * jv r * (β (qTilde (Sum.inl r)) (xv r) ⬝ᵥ g (qTilde (Sum.inl r)) (xv r)) +
      ∑ m : Fin nf, wJ m *
        (β (qExt m) (xExt m) ⬝ᵥ 𝒟n (-nOut m) (qExt m) (xExt m) (qTilde (Sum.inr m)) (xf m) -
          ∑ j : Fin d, nOut m j * ζ j (qExt m) (xExt m)) := by
  rw [(hasDerivAt_elementDiscreteEntropy hM hQ hGCL hSBP hCS hq hβproj hode hη hβ).deriv]
  have hface : ∀ m : Fin nf,
      -(∑ j : Fin d, physFaceFluxWeight Gf bfDiag m j *
          (ζ j (qTilde (Sum.inr m)) (xf m) + β (qTilde (Sum.inr m)) (xf m) ⬝ᵥ 𝒟surf j m)) ≤
        wJ m *
          (β (qExt m) (xExt m) ⬝ᵥ 𝒟n (-nOut m) (qExt m) (xExt m) (qTilde (Sum.inr m)) (xf m) -
            ∑ j : Fin d, nOut m j * ζ j (qExt m) (xExt m)) := fun m ↦ by
    have hsum_d : ∑ j : Fin d, physFaceFluxWeight Gf bfDiag m j *
        (β (qTilde (Sum.inr m)) (xf m) ⬝ᵥ 𝒟surf j m) =
        wJ m * (β (qTilde (Sum.inr m)) (xf m) ⬝ᵥ
          𝒟n (nOut m) (qTilde (Sum.inr m)) (xf m) (qExt m) (xExt m)) := by
      have hdot := congr_arg (fun v ↦ β (qTilde (Sum.inr m)) (xf m) ⬝ᵥ v) (h𝒟 m)
      simpa [dotProduct_sum, dotProduct_smul, smul_eq_mul] using hdot
    have hsum_z : ∑ j : Fin d, physFaceFluxWeight Gf bfDiag m j * ζ j (qTilde (Sum.inr m)) (xf m) =
        wJ m * ∑ j : Fin d, nOut m j * ζ j (qTilde (Sum.inr m)) (xf m) := by
      simp_rw [hWeight, mul_assoc, ← Finset.mul_sum]
    have hshuf := (hNDS m).apply (hq (Sum.inr m)) (hqExt m)
    have hmul : wJ m *
        ∑ j : Fin d, nOut m j * (ζ j (qExt m) (xExt m) - ζ j (qTilde (Sum.inr m)) (xf m)) ≤
        wJ m * (β (qTilde (Sum.inr m)) (xf m) ⬝ᵥ
            𝒟n (nOut m) (qTilde (Sum.inr m)) (xf m) (qExt m) (xExt m) +
          β (qExt m) (xExt m) ⬝ᵥ
            𝒟n (-nOut m) (qExt m) (xExt m) (qTilde (Sum.inr m)) (xf m)) :=
      mul_le_mul_of_nonneg_left hshuf (hwJ m)
    simp_rw [mul_add, Finset.sum_add_distrib] at hsum_z ⊢
    have heq_z : ∑ j : Fin d, nOut m j *
          (ζ j (qExt m) (xExt m) - ζ j (qTilde (Sum.inr m)) (xf m)) =
        ∑ j : Fin d, nOut m j * ζ j (qExt m) (xExt m) -
          ∑ j : Fin d, nOut m j * ζ j (qTilde (Sum.inr m)) (xf m) := by
      simp_rw [mul_sub, Finset.sum_sub_distrib]
    rw [heq_z] at hmul
    linarith
  have hsum := Finset.sum_le_sum fun m (_ : m ∈ Finset.univ) ↦ hface m
  rw [Finset.sum_neg_distrib] at hsum
  linarith

end SingleElementEntropy

/-! ### 3. Closed/Periodic Multi-Element Entropy Conservation and Stability -/

section MultiElementEntropy

/-- Normal-parameterized interface entropy production between interior state `(p, y)` and
exterior state `(q, x)` across a face with outward normal `n`:
$\sum_i n_i (\zeta_i(q, x) - \zeta_i(p, y)) -
\bigl(\beta(p, y) \cdot \mathcal{D}^*_n(n, p, y, q, x) +
\beta(q, x) \cdot \mathcal{D}^*_n(-n, q, x, p, y)\bigr)$. -/
def fluctNormalInterfaceEntropyProd {d nc : ℕ} {X : Type*}
    (β : (Fin nc → ℝ) → X → (Fin nc → ℝ)) (ζ : Fin d → (Fin nc → ℝ) → X → ℝ)
    (𝒟n : (Fin d → ℝ) → (Fin nc → ℝ) → X → (Fin nc → ℝ) → X → (Fin nc → ℝ))
    (n : Fin d → ℝ) (p : Fin nc → ℝ) (y : X) (q : Fin nc → ℝ) (x : X) : ℝ :=
  ∑ i : Fin d, n i * (ζ i q x - ζ i p y) - (β p y ⬝ᵥ 𝒟n n p y q x + β q x ⬝ᵥ 𝒟n (-n) q x p y)

theorem fluctNormalInterfaceEntropyProd_def {d nc : ℕ} {X : Type*}
    (β : (Fin nc → ℝ) → X → (Fin nc → ℝ)) (ζ : Fin d → (Fin nc → ℝ) → X → ℝ)
    (𝒟n : (Fin d → ℝ) → (Fin nc → ℝ) → X → (Fin nc → ℝ) → X → (Fin nc → ℝ))
    (n : Fin d → ℝ) (p : Fin nc → ℝ) (y : X) (q : Fin nc → ℝ) (x : X) :
    fluctNormalInterfaceEntropyProd β ζ 𝒟n n p y q x =
      ∑ i : Fin d, n i * (ζ i q x - ζ i p y) - (β p y ⬝ᵥ 𝒟n n p y q x + β q x ⬝ᵥ 𝒟n (-n) q x p y) :=
  rfl

@[simp, grind =] theorem fluctNormalInterfaceEntropyProd_apply {d nc : ℕ} {X : Type*}
    (β : (Fin nc → ℝ) → X → (Fin nc → ℝ)) (ζ : Fin d → (Fin nc → ℝ) → X → ℝ)
    (𝒟n : (Fin d → ℝ) → (Fin nc → ℝ) → X → (Fin nc → ℝ) → X → (Fin nc → ℝ))
    (n : Fin d → ℝ) (p : Fin nc → ℝ) (y : X) (q : Fin nc → ℝ) (x : X) :
    fluctNormalInterfaceEntropyProd β ζ 𝒟n n p y q x =
      ∑ i : Fin d, n i * (ζ i q x - ζ i p y) - (β p y ⬝ᵥ 𝒟n n p y q x + β q x ⬝ᵥ 𝒟n (-n) q x p y) :=
  rfl

/-- Under `IsNormalDissipativeShuffle`, `fluctNormalInterfaceEntropyProd ≤ 0` on `Ω`. -/
theorem fluctNormalInterfaceEntropyProd_nonpos {d nc : ℕ} {X : Type*} {Ω : Set ((Fin nc → ℝ) × X)}
    {β : (Fin nc → ℝ) → X → (Fin nc → ℝ)} {ζ : Fin d → (Fin nc → ℝ) → X → ℝ}
    {𝒟n : (Fin d → ℝ) → (Fin nc → ℝ) → X → (Fin nc → ℝ) → X → (Fin nc → ℝ)}
    {n : Fin d → ℝ} (hNDS : IsNormalDissipativeShuffle Ω β ζ 𝒟n n)
    {p q : Fin nc → ℝ} {y x : X} (hpy : (p, y) ∈ Ω) (hqx : (q, x) ∈ Ω) :
    fluctNormalInterfaceEntropyProd β ζ 𝒟n n p y q x ≤ 0 :=
  sub_nonpos.mpr (hNDS.apply hpy hqx)

/-- Directional contraction identity linking `fluctNormalInterfaceEntropyProd` to
`fluctInterfaceEntropyProd`. -/
theorem fluctNormalInterfaceEntropyProd_dir_eq {d nc : ℕ} {X : Type*}
    (β : (Fin nc → ℝ) → X → (Fin nc → ℝ)) (ζ : Fin d → (Fin nc → ℝ) → X → ℝ)
    (𝒟star : Fin d → (Fin nc → ℝ) → X → (Fin nc → ℝ) → X → (Fin nc → ℝ))
    (n : Fin d → ℝ) (p : Fin nc → ℝ) (y : X) (q : Fin nc → ℝ) (x : X) :
    fluctNormalInterfaceEntropyProd β ζ (fun m p' y' q' x' ↦ ∑ j : Fin d, m j • 𝒟star j p' y' q' x')
        n p y q x =
      fluctInterfaceEntropyProd β ζ 𝒟star n p y q x := by
  simp only [fluctNormalInterfaceEntropyProd_apply, fluctInterfaceEntropyProd_apply,
    dotProduct_sum, Pi.neg_apply, neg_smul, dotProduct_neg, dotProduct_smul, smul_eq_mul,
    mul_sub, Finset.sum_sub_distrib, Finset.sum_neg_distrib]
  ring

/-- Total discrete entropy across a mesh of elements `κ`. -/
def totalElementDiscreteEntropy {κ : Type*} [Fintype κ] {nv np nc : ℕ} {X : Type*}
    (Vv : Matrix (Fin nv) (Fin np) ℝ) (wv : Fin nv → ℝ) (jv : κ → Fin nv → ℝ)
    (η : (Fin nc → ℝ) → X → ℝ) (xv : κ → Fin nv → X) (qN : κ → Fin nc → Fin np → ℝ) : ℝ :=
  ∑ k : κ, elementDiscreteEntropy Vv wv (jv k) η (xv k) (qN k)

theorem totalElementDiscreteEntropy_def {κ : Type*} [Fintype κ] {nv np nc : ℕ} {X : Type*}
    (Vv : Matrix (Fin nv) (Fin np) ℝ) (wv : Fin nv → ℝ) (jv : κ → Fin nv → ℝ)
    (η : (Fin nc → ℝ) → X → ℝ) (xv : κ → Fin nv → X) (qN : κ → Fin nc → Fin np → ℝ) :
    totalElementDiscreteEntropy Vv wv jv η xv qN =
      ∑ k : κ, elementDiscreteEntropy Vv wv (jv k) η (xv k) (qN k) := rfl

@[simp, grind =] theorem totalElementDiscreteEntropy_apply {κ : Type*} [Fintype κ] {nv np nc : ℕ}
    {X : Type*} (Vv : Matrix (Fin nv) (Fin np) ℝ) (wv : Fin nv → ℝ) (jv : κ → Fin nv → ℝ)
    (η : (Fin nc → ℝ) → X → ℝ) (xv : κ → Fin nv → X) (qN : κ → Fin nc → Fin np → ℝ) :
    totalElementDiscreteEntropy Vv wv jv η xv qN =
      ∑ k : κ, elementDiscreteEntropy Vv wv (jv k) η (xv k) (qN k) := rfl

variable {κ : Type*} [Fintype κ] {nv nf np d nc : ℕ} {X : Type*} {Ω : Set ((Fin nc → ℝ) × X)}
  {Vv : Matrix (Fin nv) (Fin np) ℝ} {Vf : Matrix (Fin nf) (Fin np) ℝ} {wv : Fin nv → ℝ}
  {jv : κ → Fin nv → ℝ} {Q : Fin d → Matrix (Fin nv ⊕ Fin nf) (Fin nv ⊕ Fin nf) ℝ}
  {Gv : κ → Fin d → Fin d → Fin nv → ℝ} {Gf : κ → Fin d → Fin d → Fin nf → ℝ}
  {bfDiag : Fin d → Fin nf → ℝ} {η : (Fin nc → ℝ) → X → ℝ}
  {β : (Fin nc → ℝ) → X → (Fin nc → ℝ)} {ζ : Fin d → (Fin nc → ℝ) → X → ℝ}
  {𝒟s : Fin d → (Fin nc → ℝ) → X → (Fin nc → ℝ) → X → (Fin nc → ℝ)}
  {g : (Fin nc → ℝ) → X → (Fin nc → ℝ)} {opp : κ × Fin nf → κ × Fin nf}
  {wJ : κ × Fin nf → ℝ} {nOut : κ × Fin nf → Fin d → ℝ}
  {qTilde : κ → Fin nv ⊕ Fin nf → Fin nc → ℝ} {xv : κ → Fin nv → X} {xf : κ → Fin nf → X}
  {qN : ℝ → κ → Fin nc → Fin np → ℝ} {t : ℝ}

/-- Closed/periodic multi-element semi-discrete entropy balance across a face involution `opp`:
the time derivative of total entropy equals total volume source production plus the symmetric
interface entropy production half-sum over all paired faces. -/
theorem hasDerivAt_totalElementDiscreteEntropy_closed
    {𝒟surf : κ → Fin d → Fin nf → Fin nc → ℝ}
    {𝒟n : (Fin d → ℝ) → (Fin nc → ℝ) → X → (Fin nc → ℝ) → X → (Fin nc → ℝ)}
    (hM : ∀ k : κ, IsUnit (volumeMassMatrix Vv wv (jv k)))
    (hQ : ∀ m : Fin d, IsExactForConstants (Q m))
    (hGCL : ∀ k : κ, IsDiscreteGCL Q (fun j m ↦ Sum.elim (Gv k j m) (Gf k j m)))
    (hSBP : ∀ m : Fin d, Q m + (Q m)ᵀ = Matrix.fromBlocks 0 0 0 (Matrix.diagonal (bfDiag m)))
    (hCS : ∀ j : Fin d, IsConservativeShuffle Ω β (ζ j) (𝒟s j))
    (hq : ∀ k : κ, ∀ r : Fin nv ⊕ Fin nf, (qTilde k r, Sum.elim (xv k) (xf k) r) ∈ Ω)
    (hopp : ∀ f, opp (opp f) = f) (hwJ_opp : ∀ f, wJ (opp f) = wJ f)
    (hn_opp : ∀ f, nOut (opp f) = -nOut f)
    (hWeight : ∀ f j, physFaceFluxWeight (Gf f.1) bfDiag f.2 j = wJ f * nOut f j)
    (h𝒟 : ∀ k m, ∑ j : Fin d, physFaceFluxWeight (Gf k) bfDiag m j • 𝒟surf k j m =
      wJ (k, m) • 𝒟n (nOut (k, m)) (qTilde k (Sum.inr m)) (xf k m)
        (qTilde (opp (k, m)).1 (Sum.inr (opp (k, m)).2))
        (xf (opp (k, m)).1 (opp (k, m)).2))
    (hβproj : ∀ k : κ, ∀ r : Fin nv ⊕ Fin nf, β (qTilde k r) (Sum.elim (xv k) (xf k) r) =
      fun α ↦ (combinedVandermonde Vv Vf *ᵥ
        (quadProj Vv wv (jv k) *ᵥ fun v ↦ β (fun c ↦ (Vv *ᵥ qN t k c) v) (xv k v) α)) r)
    (hode : ∀ k : κ, ∀ α : Fin nc, HasDerivAt (fun τ ↦ qN τ k α)
      (fluctDGRHS Vv Vf wv (jv k) Q (Gv k) (Gf k) (fun m ↦ Matrix.diagonal (bfDiag m))
        𝒟s g (𝒟surf k) (qTilde k) (xv k) (xf k) α) t)
    (hη : ∀ k : κ, ∀ r : Fin nv,
      DifferentiableAt ℝ (fun q ↦ η q (xv k r)) (fun c ↦ (Vv *ᵥ qN t k c) r))
    (hβ : ∀ k : κ, ∀ r : Fin nv, ∀ v,
      fderiv ℝ (fun q ↦ η q (xv k r)) (fun c ↦ (Vv *ᵥ qN t k c) r) v =
        β (fun c ↦ (Vv *ᵥ qN t k c) r) (xv k r) ⬝ᵥ v) :
    HasDerivAt (fun τ ↦ totalElementDiscreteEntropy Vv wv jv η xv (qN τ))
      (∑ k : κ, ∑ r : Fin nv, wv r * jv k r *
          (β (qTilde k (Sum.inl r)) (xv k r) ⬝ᵥ g (qTilde k (Sum.inl r)) (xv k r)) +
        (2⁻¹ : ℝ) * ∑ f : κ × Fin nf, wJ f *
          fluctNormalInterfaceEntropyProd β ζ 𝒟n (nOut f)
            (qTilde f.1 (Sum.inr f.2)) (xf f.1 f.2)
            (qTilde (opp f).1 (Sum.inr (opp f).2)) (xf (opp f).1 (opp f).2)) t := by
  have helem : ∀ k : κ, HasDerivAt (fun τ ↦ elementDiscreteEntropy Vv wv (jv k) η (xv k) (qN τ k))
      (∑ r : Fin nv, wv r * jv k r *
          (β (qTilde k (Sum.inl r)) (xv k r) ⬝ᵥ g (qTilde k (Sum.inl r)) (xv k r)) -
        ∑ m : Fin nf, ∑ j : Fin d, physFaceFluxWeight (Gf k) bfDiag m j *
          (ζ j (qTilde k (Sum.inr m)) (xf k m) +
            β (qTilde k (Sum.inr m)) (xf k m) ⬝ᵥ 𝒟surf k j m)) t :=
    fun k ↦ hasDerivAt_elementDiscreteEntropy (hM k) hQ (hGCL k) hSBP hCS (hq k) (hβproj k)
      (hode k) (hη k) (hβ k)
  have htot : HasDerivAt (fun τ ↦ totalElementDiscreteEntropy Vv wv jv η xv (qN τ))
      (∑ k : κ, (∑ r : Fin nv, wv r * jv k r *
          (β (qTilde k (Sum.inl r)) (xv k r) ⬝ᵥ g (qTilde k (Sum.inl r)) (xv k r)) -
        ∑ m : Fin nf, ∑ j : Fin d, physFaceFluxWeight (Gf k) bfDiag m j *
          (ζ j (qTilde k (Sum.inr m)) (xf k m) +
            β (qTilde k (Sum.inr m)) (xf k m) ⬝ᵥ 𝒟surf k j m))) t := by
    simpa only [totalElementDiscreteEntropy_def] using HasDerivAt.fun_sum fun k _ ↦ helem k
  let Φ : κ × Fin nf → ℝ := fun f ↦ wJ f *
    ((∑ j : Fin d, nOut f j * ζ j (qTilde f.1 (Sum.inr f.2)) (xf f.1 f.2)) +
      β (qTilde f.1 (Sum.inr f.2)) (xf f.1 f.2) ⬝ᵥ
        𝒟n (nOut f) (qTilde f.1 (Sum.inr f.2)) (xf f.1 f.2)
          (qTilde (opp f).1 (Sum.inr (opp f).2)) (xf (opp f).1 (opp f).2))
  have hface_eq : ∀ k m,
      (∑ j : Fin d, physFaceFluxWeight (Gf k) bfDiag m j *
        (ζ j (qTilde k (Sum.inr m)) (xf k m) +
          β (qTilde k (Sum.inr m)) (xf k m) ⬝ᵥ 𝒟surf k j m)) = Φ (k, m) := fun k m ↦ by
    have hdot := congr_arg (fun v ↦ β (qTilde k (Sum.inr m)) (xf k m) ⬝ᵥ v) (h𝒟 k m)
    have hdot' : ∑ j : Fin d, physFaceFluxWeight (Gf k) bfDiag m j *
        (β (qTilde k (Sum.inr m)) (xf k m) ⬝ᵥ 𝒟surf k j m) =
        wJ (k, m) * (β (qTilde k (Sum.inr m)) (xf k m) ⬝ᵥ
          𝒟n (nOut (k, m)) (qTilde k (Sum.inr m)) (xf k m)
            (qTilde (opp (k, m)).1 (Sum.inr (opp (k, m)).2))
            (xf (opp (k, m)).1 (opp (k, m)).2)) := by
      simpa [dotProduct_sum, dotProduct_smul, smul_eq_mul] using hdot
    simp_rw [mul_add, Finset.sum_add_distrib, hdot']
    have hz : ∑ j : Fin d, physFaceFluxWeight (Gf k) bfDiag m j *
        ζ j (qTilde k (Sum.inr m)) (xf k m) =
        wJ (k, m) * ∑ j : Fin d, nOut (k, m) j * ζ j (qTilde k (Sum.inr m)) (xf k m) := by
      simp_rw [hWeight (k, m), mul_assoc, ← Finset.mul_sum]
    rw [hz, ← mul_add]
  have hopp_sum : ∑ f : κ × Fin nf, Φ (opp f) = ∑ f : κ × Fin nf, Φ f :=
    Finset.sum_bij (fun f _ ↦ opp f) (fun _ _ ↦ Finset.mem_univ _)
      (fun a _ b _ h ↦ by simpa [hopp] using congr_arg opp h)
      (fun b _ ↦ ⟨opp b, Finset.mem_univ _, hopp b⟩) (fun _ _ ↦ rfl)
  have hhalf : -∑ k : κ, ∑ m : Fin nf, Φ (k, m) =
      (2⁻¹ : ℝ) * ∑ f : κ × Fin nf, -(Φ f + Φ (opp f)) := by
    have hprod : ∑ k : κ, ∑ m : Fin nf, Φ (k, m) = ∑ f : κ × Fin nf, Φ f :=
      (Fintype.sum_prod_type Φ).symm
    rw [hprod, Finset.sum_neg_distrib, Finset.sum_add_distrib, hopp_sum]
    ring
  have hterm : ∀ f : κ × Fin nf, -(Φ f + Φ (opp f)) = wJ f *
      fluctNormalInterfaceEntropyProd β ζ 𝒟n (nOut f) (qTilde f.1 (Sum.inr f.2)) (xf f.1 f.2)
        (qTilde (opp f).1 (Sum.inr (opp f).2)) (xf (opp f).1 (opp f).2) := fun f ↦ by
    simp only [Φ, fluctNormalInterfaceEntropyProd_apply, hwJ_opp f, hn_opp f, hopp f, Pi.neg_apply,
      neg_mul, Finset.sum_neg_distrib, mul_sub, Finset.sum_sub_distrib]
    ring
  simp_rw [Finset.sum_sub_distrib, hface_eq] at htot
  rw [sub_eq_add_neg, hhalf] at htot
  simpa only [hterm] using htot

/-- Closed/periodic multi-element entropy conservation: if the surface flux satisfies
`IsConservativeShuffle`, interior interface production vanishes and entropy evolves solely via the
volume source term. -/
theorem hasDerivAt_totalElementDiscreteEntropy_ec
    {𝒟star : Fin d → (Fin nc → ℝ) → X → (Fin nc → ℝ) → X → (Fin nc → ℝ)}
    (hM : ∀ k : κ, IsUnit (volumeMassMatrix Vv wv (jv k)))
    (hQ : ∀ m : Fin d, IsExactForConstants (Q m))
    (hGCL : ∀ k : κ, IsDiscreteGCL Q (fun j m ↦ Sum.elim (Gv k j m) (Gf k j m)))
    (hSBP : ∀ m : Fin d, Q m + (Q m)ᵀ = Matrix.fromBlocks 0 0 0 (Matrix.diagonal (bfDiag m)))
    (hCS : ∀ j : Fin d, IsConservativeShuffle Ω β (ζ j) (𝒟s j))
    (hSurfCS : ∀ j : Fin d, IsConservativeShuffle Ω β (ζ j) (𝒟star j))
    (hq : ∀ k : κ, ∀ r : Fin nv ⊕ Fin nf, (qTilde k r, Sum.elim (xv k) (xf k) r) ∈ Ω)
    (hopp : ∀ f, opp (opp f) = f) (hwJ_opp : ∀ f, wJ (opp f) = wJ f)
    (hn_opp : ∀ f, nOut (opp f) = -nOut f)
    (hWeight : ∀ f j, physFaceFluxWeight (Gf f.1) bfDiag f.2 j = wJ f * nOut f j)
    (hβproj : ∀ k : κ, ∀ r : Fin nv ⊕ Fin nf, β (qTilde k r) (Sum.elim (xv k) (xf k) r) =
      fun α ↦ (combinedVandermonde Vv Vf *ᵥ
        (quadProj Vv wv (jv k) *ᵥ fun v ↦ β (fun c ↦ (Vv *ᵥ qN t k c) v) (xv k v) α)) r)
    (hode : ∀ k : κ, ∀ α : Fin nc, HasDerivAt (fun τ ↦ qN τ k α)
      (fluctDGRHS Vv Vf wv (jv k) Q (Gv k) (Gf k) (fun m ↦ Matrix.diagonal (bfDiag m))
        𝒟s g (fun j m ↦ 𝒟star j (qTilde k (Sum.inr m)) (xf k m)
          (qTilde (opp (k, m)).1 (Sum.inr (opp (k, m)).2))
          (xf (opp (k, m)).1 (opp (k, m)).2)) (qTilde k) (xv k) (xf k) α) t)
    (hη : ∀ k : κ, ∀ r : Fin nv,
      DifferentiableAt ℝ (fun q ↦ η q (xv k r)) (fun c ↦ (Vv *ᵥ qN t k c) r))
    (hβ : ∀ k : κ, ∀ r : Fin nv, ∀ v,
      fderiv ℝ (fun q ↦ η q (xv k r)) (fun c ↦ (Vv *ᵥ qN t k c) r) v =
        β (fun c ↦ (Vv *ᵥ qN t k c) r) (xv k r) ⬝ᵥ v) :
    HasDerivAt (fun τ ↦ totalElementDiscreteEntropy Vv wv jv η xv (qN τ))
      (∑ k : κ, ∑ r : Fin nv, wv r * jv k r *
        (β (qTilde k (Sum.inl r)) (xv k r) ⬝ᵥ g (qTilde k (Sum.inl r)) (xv k r))) t := by
  let 𝒟n : (Fin d → ℝ) → (Fin nc → ℝ) → X → (Fin nc → ℝ) → X → (Fin nc → ℝ) :=
    fun m p y q x ↦ ∑ j : Fin d, m j • 𝒟star j p y q x
  have h𝒟 : ∀ k m, ∑ j : Fin d, physFaceFluxWeight (Gf k) bfDiag m j •
      𝒟star j (qTilde k (Sum.inr m)) (xf k m)
        (qTilde (opp (k, m)).1 (Sum.inr (opp (k, m)).2)) (xf (opp (k, m)).1 (opp (k, m)).2) =
      wJ (k, m) • 𝒟n (nOut (k, m)) (qTilde k (Sum.inr m)) (xf k m)
        (qTilde (opp (k, m)).1 (Sum.inr (opp (k, m)).2))
        (xf (opp (k, m)).1 (opp (k, m)).2) := fun k m ↦ by
    simp_rw [𝒟n, hWeight (k, m), mul_smul, ← Finset.smul_sum]
  have h := hasDerivAt_totalElementDiscreteEntropy_closed hM hQ hGCL hSBP hCS hq hopp
    hwJ_opp hn_opp hWeight h𝒟 hβproj hode hη hβ
  have hzero : ∑ f : κ × Fin nf, wJ f *
      fluctNormalInterfaceEntropyProd β ζ 𝒟n (nOut f) (qTilde f.1 (Sum.inr f.2)) (xf f.1 f.2)
        (qTilde (opp f).1 (Sum.inr (opp f).2)) (xf (opp f).1 (opp f).2) = 0 := by
    refine Finset.sum_eq_zero fun f _ ↦ ?_
    rw [fluctNormalInterfaceEntropyProd_dir_eq,
      fluctInterfaceEntropyProd_eq_zero_of_isConservativeShuffle hSurfCS (nOut f)
        (by simpa using hq f.1 (Sum.inr f.2)) (by simpa using hq (opp f).1 (Sum.inr (opp f).2)),
      mul_zero]
  rwa [hzero, mul_zero, add_zero] at h

/-- Closed/periodic multi-element entropy stability: under `IsNormalDissipativeShuffle`,
the time derivative of total entropy is bounded above by total volume source production. -/
theorem deriv_totalElementDiscreteEntropy_es_le
    {𝒟surf : κ → Fin d → Fin nf → Fin nc → ℝ}
    {𝒟n : (Fin d → ℝ) → (Fin nc → ℝ) → X → (Fin nc → ℝ) → X → (Fin nc → ℝ)}
    (hM : ∀ k : κ, IsUnit (volumeMassMatrix Vv wv (jv k)))
    (hQ : ∀ m : Fin d, IsExactForConstants (Q m))
    (hGCL : ∀ k : κ, IsDiscreteGCL Q (fun j m ↦ Sum.elim (Gv k j m) (Gf k j m)))
    (hSBP : ∀ m : Fin d, Q m + (Q m)ᵀ = Matrix.fromBlocks 0 0 0 (Matrix.diagonal (bfDiag m)))
    (hCS : ∀ j : Fin d, IsConservativeShuffle Ω β (ζ j) (𝒟s j))
    (hq : ∀ k : κ, ∀ r : Fin nv ⊕ Fin nf, (qTilde k r, Sum.elim (xv k) (xf k) r) ∈ Ω)
    (hopp : ∀ f, opp (opp f) = f) (hwJ_opp : ∀ f, wJ (opp f) = wJ f)
    (hn_opp : ∀ f, nOut (opp f) = -nOut f)
    (hWeight : ∀ f j, physFaceFluxWeight (Gf f.1) bfDiag f.2 j = wJ f * nOut f j)
    (hwJ : ∀ f, 0 ≤ wJ f)
    (h𝒟 : ∀ k m, ∑ j : Fin d, physFaceFluxWeight (Gf k) bfDiag m j • 𝒟surf k j m =
      wJ (k, m) • 𝒟n (nOut (k, m)) (qTilde k (Sum.inr m)) (xf k m)
        (qTilde (opp (k, m)).1 (Sum.inr (opp (k, m)).2))
        (xf (opp (k, m)).1 (opp (k, m)).2))
    (hNDS : ∀ f, IsNormalDissipativeShuffle Ω β ζ 𝒟n (nOut f))
    (hβproj : ∀ k : κ, ∀ r : Fin nv ⊕ Fin nf, β (qTilde k r) (Sum.elim (xv k) (xf k) r) =
      fun α ↦ (combinedVandermonde Vv Vf *ᵥ
        (quadProj Vv wv (jv k) *ᵥ fun v ↦ β (fun c ↦ (Vv *ᵥ qN t k c) v) (xv k v) α)) r)
    (hode : ∀ k : κ, ∀ α : Fin nc, HasDerivAt (fun τ ↦ qN τ k α)
      (fluctDGRHS Vv Vf wv (jv k) Q (Gv k) (Gf k) (fun m ↦ Matrix.diagonal (bfDiag m))
        𝒟s g (𝒟surf k) (qTilde k) (xv k) (xf k) α) t)
    (hη : ∀ k : κ, ∀ r : Fin nv,
      DifferentiableAt ℝ (fun q ↦ η q (xv k r)) (fun c ↦ (Vv *ᵥ qN t k c) r))
    (hβ : ∀ k : κ, ∀ r : Fin nv, ∀ v,
      fderiv ℝ (fun q ↦ η q (xv k r)) (fun c ↦ (Vv *ᵥ qN t k c) r) v =
        β (fun c ↦ (Vv *ᵥ qN t k c) r) (xv k r) ⬝ᵥ v) :
    deriv (fun τ ↦ totalElementDiscreteEntropy Vv wv jv η xv (qN τ)) t ≤
      ∑ k : κ, ∑ r : Fin nv, wv r * jv k r *
        (β (qTilde k (Sum.inl r)) (xv k r) ⬝ᵥ g (qTilde k (Sum.inl r)) (xv k r)) := by
  rw [(hasDerivAt_totalElementDiscreteEntropy_closed hM hQ hGCL hSBP hCS hq hopp hwJ_opp
    hn_opp hWeight h𝒟 hβproj hode hη hβ).deriv]
  have hnonpos : ∑ f : κ × Fin nf, wJ f *
      fluctNormalInterfaceEntropyProd β ζ 𝒟n (nOut f) (qTilde f.1 (Sum.inr f.2)) (xf f.1 f.2)
        (qTilde (opp f).1 (Sum.inr (opp f).2)) (xf (opp f).1 (opp f).2) ≤ 0 :=
    Finset.sum_nonpos fun f _ ↦ mul_nonpos_of_nonneg_of_nonpos (hwJ f)
      (fluctNormalInterfaceEntropyProd_nonpos (hNDS f)
        (by simpa using hq f.1 (Sum.inr f.2)) (by simpa using hq (opp f).1 (Sum.inr (opp f).2)))
  linarith

end MultiElementEntropy

/-! ### 4. Coupled Multi-Element Non-Vacuity Witness -/

section Witnesses

private lemma midpoint_volumeMassMatrix_inv_eq' :
    (volumeMassMatrix midpointVolVandermonde midpointVolWeights midpointVolJacobian)⁻¹ =
      Matrix.diagonal ![2⁻¹, 2] := by
  rw [midpoint_volumeMassMatrix_eq]
  refine Matrix.inv_eq_left_inv ?_
  rw [Matrix.diagonal_mul_diagonal]
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- Coupled 2-element periodic witness on the non-collocated under-integrated
`midpointSkewHybridOp`: explicit state trajectories satisfy the DG ODE at `t`, with conservative
coupling giving `HasDerivAt ... 0 t` and Rusanov coupling giving strict entropy dissipation
(`deriv = -5 < 0`) matching `deriv_totalElementDiscreteEntropy_es_le`. -/
theorem ncModel_midpointSkewHybrid_periodic_witness (t : ℝ) :
    let opp : Fin 2 × Fin 2 → Fin 2 × Fin 2 := fun f ↦ (1 - f.1, 1 - f.2)
    let xv : Fin 2 → Fin 2 → ℝ := fun _ ↦ midpointVolNodes
    let xf : Fin 2 → Fin 2 → ℝ := fun _ m ↦ if m = 0 then -1 else 1
    let qTilde : Fin 2 → Fin 2 ⊕ Fin 2 → Fin 2 → ℝ := fun k _ ↦ if k = 0 then ![0, 0] else ![1, 0]
    let qN0 : Fin 2 → Fin 2 → Fin 2 → ℝ := fun k α i ↦ if k = 1 ∧ α = 0 ∧ i = 0 then 1 else 0
    let nOut : Fin 2 × Fin 2 → Fin 1 → ℝ := fun f _ ↦ if f.2 = 0 then -1 else 1
    let 𝒟surfEC : Fin 2 → Fin 1 → Fin 2 → Fin 2 → ℝ := fun k _ m ↦
      ncModelFluctD (qTilde k (Sum.inr m)) (xf k m)
        (qTilde (opp (k, m)).1 (Sum.inr (opp (k, m)).2)) (xf (opp (k, m)).1 (opp (k, m)).2)
    let 𝒟surfES : Fin 2 → Fin 1 → Fin 2 → Fin 2 → ℝ := fun k _ m ↦
      nOut (k, m) 0 • ncModelRusanovD (nOut (k, m)) (qTilde k (Sum.inr m)) (xf k m)
        (qTilde (opp (k, m)).1 (Sum.inr (opp (k, m)).2)) (xf (opp (k, m)).1 (opp (k, m)).2)
    ∃ qN_ec qN_es : ℝ → Fin 2 → Fin 2 → Fin 2 → ℝ,
      qN_ec t = qN0 ∧ qN_es t = qN0 ∧
      (∀ k α, HasDerivAt (fun τ ↦ qN_ec τ k α)
        (fluctDGRHS midpointVolVandermonde refIntervalFaceVandermonde midpointVolWeights
          midpointVolJacobian (fun _ ↦ midpointSkewHybridOp) (fun _ _ _ ↦ 1) (fun _ _ _ ↦ 1)
          (fun _ ↦ Matrix.diagonal (fun m ↦
            refIntervalFaceWeights m * refIntervalFaceNormals m * refIntervalFaceJacobian m))
          (fun _ ↦ ncModelFluctD) (fun _ _ ↦ 0) (𝒟surfEC k) (qTilde k) (xv k) (xf k) α) t) ∧
      (∀ k α, HasDerivAt (fun τ ↦ qN_es τ k α)
        (fluctDGRHS midpointVolVandermonde refIntervalFaceVandermonde midpointVolWeights
          midpointVolJacobian (fun _ ↦ midpointSkewHybridOp) (fun _ _ _ ↦ 1) (fun _ _ _ ↦ 1)
          (fun _ ↦ Matrix.diagonal (fun m ↦
            refIntervalFaceWeights m * refIntervalFaceNormals m * refIntervalFaceJacobian m))
          (fun _ ↦ ncModelFluctD) (fun _ _ ↦ 0) (𝒟surfES k) (qTilde k) (xv k) (xf k) α) t) ∧
      HasDerivAt (fun τ ↦ totalElementDiscreteEntropy midpointVolVandermonde midpointVolWeights
        (fun _ ↦ midpointVolJacobian) ncModelEntropy xv (qN_ec τ)) 0 t ∧
      deriv (fun τ ↦ totalElementDiscreteEntropy midpointVolVandermonde midpointVolWeights
        (fun _ ↦ midpointVolJacobian) ncModelEntropy xv (qN_es τ)) t = -5 := by
  intro opp xv xf qTilde qN0 nOut 𝒟surfEC 𝒟surfES
  let wJ : Fin 2 × Fin 2 → ℝ := fun _ ↦ 1
  let bfDiag : Fin 1 → Fin 2 → ℝ := fun _ m ↦
    refIntervalFaceWeights m * refIntervalFaceNormals m * refIntervalFaceJacobian m
  let rhsEC : Fin 2 → Fin 2 → Fin 2 → ℝ := fun k α ↦
    fluctDGRHS midpointVolVandermonde refIntervalFaceVandermonde midpointVolWeights
      midpointVolJacobian (fun _ ↦ midpointSkewHybridOp) (fun _ _ _ ↦ 1) (fun _ _ _ ↦ 1)
      (fun m ↦ Matrix.diagonal (bfDiag m)) (fun _ ↦ ncModelFluctD) (fun _ _ ↦ 0)
      (𝒟surfEC k) (qTilde k) (xv k) (xf k) α
  let rhsES : Fin 2 → Fin 2 → Fin 2 → ℝ := fun k α ↦
    fluctDGRHS midpointVolVandermonde refIntervalFaceVandermonde midpointVolWeights
      midpointVolJacobian (fun _ ↦ midpointSkewHybridOp) (fun _ _ _ ↦ 1) (fun _ _ _ ↦ 1)
      (fun m ↦ Matrix.diagonal (bfDiag m)) (fun _ ↦ ncModelFluctD) (fun _ _ ↦ 0)
      (𝒟surfES k) (qTilde k) (xv k) (xf k) α
  let qN_ec : ℝ → Fin 2 → Fin 2 → Fin 2 → ℝ := fun τ k α ↦ qN0 k α + (τ - t) • rhsEC k α
  let qN_es : ℝ → Fin 2 → Fin 2 → Fin 2 → ℝ := fun τ k α ↦ qN0 k α + (τ - t) • rhsES k α
  have hqt_ec : qN_ec t = qN0 := by ext k α i; simp [qN_ec]
  have hqt_es : qN_es t = qN0 := by ext k α i; simp [qN_es]
  have hode_ec : ∀ k α, HasDerivAt (fun τ ↦ qN_ec τ k α) (rhsEC k α) t := fun k α ↦ by
    convert (hasDerivAt_const t (qN0 k α)).add
      (((hasDerivAt_id t).sub_const t).smul_const (rhsEC k α)) using 1
    · ext τ; simp [qN_ec]
    · simp
  have hode_es : ∀ k α, HasDerivAt (fun τ ↦ qN_es τ k α) (rhsES k α) t := fun k α ↦ by
    convert (hasDerivAt_const t (qN0 k α)).add
      (((hasDerivAt_id t).sub_const t).smul_const (rhsES k α)) using 1
    · ext τ; simp [qN_es]
    · simp
  have hM : ∀ k : Fin 2, IsUnit (volumeMassMatrix midpointVolVandermonde midpointVolWeights
      midpointVolJacobian) := fun _ ↦ posDef_midpoint_volumeMassMatrix.isUnit
  have hQ : ∀ m : Fin 1, IsExactForConstants midpointSkewHybridOp :=
    fun _ ↦ isExactForConstants_midpointSkewHybridOp
  have hGCL : ∀ k : Fin 2, IsDiscreteGCL (fun _ : Fin 1 ↦ midpointSkewHybridOp)
      (fun _ _ ↦ Sum.elim (fun _ ↦ 1) (fun _ ↦ 1)) := fun _ ↦ isDiscreteGCL_const hQ _
  have hSBP : ∀ m : Fin 1, midpointSkewHybridOp + midpointSkewHybridOpᵀ =
      Matrix.fromBlocks 0 0 0 (Matrix.diagonal (bfDiag m)) := fun _ ↦ by
    rw [midpoint_skewHybridSBPOp_add_transpose, surfaceNormalQuad_eq_diagonal]
  have hCS := (ncModel_witnesses ![1]).2.2.2.1
  have hopp : ∀ f, opp (opp f) = f := fun ⟨a, b⟩ ↦ by fin_cases a <;> fin_cases b <;> rfl
  have hn_opp : ∀ f, nOut (opp f) = -nOut f := fun ⟨a, b⟩ ↦ by
    ext i; fin_cases a <;> fin_cases b <;> fin_cases i <;> simp [nOut, opp]
  have hWeight : ∀ f j, physFaceFluxWeight (fun _ _ _ ↦ 1) bfDiag f.2 j = wJ f * nOut f j :=
    fun ⟨a, b⟩ j ↦ by
      fin_cases a <;> fin_cases b <;> fin_cases j <;>
        simp [bfDiag, wJ, nOut, refIntervalFaceWeights_apply, refIntervalFaceNormals_apply,
          refIntervalFaceJacobian_apply]
  have hβproj : ∀ qNt : Fin 2 → Fin 2 → Fin 2 → ℝ, qNt = qN0 → ∀ k : Fin 2, ∀ r : Fin 2 ⊕ Fin 2,
      ncModelBeta (qTilde k r) (Sum.elim (xv k) (xf k) r) = fun α ↦
        (combinedVandermonde midpointVolVandermonde refIntervalFaceVandermonde *ᵥ
          (quadProj midpointVolVandermonde midpointVolWeights midpointVolJacobian *ᵥ
            fun v ↦ ncModelBeta (fun c ↦ (midpointVolVandermonde *ᵥ qNt k c) v) (xv k v) α)) r := by
    intro qNt hqt k r; subst hqt; ext α
    fin_cases k <;> fin_cases α <;> (rcases r with r | r <;> fin_cases r) <;>
      simp [qTilde, qN0, xv, xf, ncModelBeta_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
        quadProj_apply, midpoint_volumeMassMatrix_inv_eq', midpointVolVandermonde_apply,
        refIntervalFaceVandermonde_apply, midpointVolNodes_apply, midpointVolWeights_apply,
        midpointVolJacobian_apply] <;> norm_num
  have hη : ∀ (qNt : Fin 2 → Fin 2 → Fin 2 → ℝ) (k : Fin 2) (r : Fin 2),
      DifferentiableAt ℝ (fun q ↦ ncModelEntropy q (xv k r))
        (fun c ↦ (midpointVolVandermonde *ᵥ qNt k c) r) :=
    fun _ _ _ ↦ (hasFDerivAt_ncModelEntropy _ _).differentiableAt
  have hβ : ∀ (qNt : Fin 2 → Fin 2 → Fin 2 → ℝ) (k : Fin 2) (r : Fin 2) v,
      fderiv ℝ (fun q ↦ ncModelEntropy q (xv k r))
        (fun c ↦ (midpointVolVandermonde *ᵥ qNt k c) r) v =
        ncModelBeta (fun c ↦ (midpointVolVandermonde *ᵥ qNt k c) r) (xv k r) ⬝ᵥ v :=
    fun _ _ _ v ↦ fderiv_ncModelEntropy _ _ v
  refine ⟨qN_ec, qN_es, hqt_ec, hqt_es, hode_ec, hode_es, ?_, ?_⟩
  · have hec := hasDerivAt_totalElementDiscreteEntropy_ec hM hQ hGCL hSBP (fun _ ↦ hCS)
      (fun _ ↦ hCS) (fun _ _ ↦ Set.mem_univ _) hopp (fun _ ↦ rfl) hn_opp hWeight
      (hβproj (qN_ec t) hqt_ec) hode_ec (hη (qN_ec t)) (hβ (qN_ec t))
    simpa only [dotProduct_zero, mul_zero, Finset.sum_const_zero] using hec
  · have h𝒟 : ∀ k m, ∑ j : Fin 1, physFaceFluxWeight (fun _ _ _ ↦ 1) bfDiag m j • 𝒟surfES k j m =
        wJ (k, m) • ncModelRusanovD (nOut (k, m)) (qTilde k (Sum.inr m)) (xf k m)
          (qTilde (opp (k, m)).1 (Sum.inr (opp (k, m)).2))
          (xf (opp (k, m)).1 (opp (k, m)).2) := fun k m ↦ by
      fin_cases m <;> simp [𝒟surfES, bfDiag, physFaceFluxWeight_apply, refIntervalFaceWeights_apply,
        refIntervalFaceNormals_apply, refIntervalFaceJacobian_apply, nOut, wJ]
    have hes := hasDerivAt_totalElementDiscreteEntropy_closed hM hQ hGCL hSBP (fun _ ↦ hCS)
      (fun _ _ ↦ Set.mem_univ _) hopp (fun _ ↦ rfl) hn_opp hWeight h𝒟
      (hβproj (qN_es t) hqt_es) hode_es (hη (qN_es t)) (hβ (qN_es t))
    rw [hes.deriv]
    simp [wJ, nOut, opp, qTilde, xf, ncModelRusanovD_apply, ncModelBeta_apply, ncModelZeta_apply,
      ncModelFluctD_apply, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two]
    norm_num

end Witnesses

end NumericalAnalysis.SummationByParts
