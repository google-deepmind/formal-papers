module

public import PaperLib.Analysis.Fourier.HalfRangeL4
public import PaperLib.Geometry.SymplecticFloer.GalerkinAction
public import Mathlib.Analysis.InnerProductSpace.Dual

import PaperLib.Analysis.CalculusOfVariations.RabinowitzSaddlePoint
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Galerkin Action Functional and Minimax Critical Points for Hamiltonian Chords

This module sets up the finite-dimensional Fourier--Galerkin discretization of the Hamiltonian
chord action functional on a real inner product space `E`—factored onto the canonical
$\ell^2$-split Galerkin carrier `PaperLib.SymplecticFloer.SplitGalerkinV` and integral-potential
differentiation API in `PaperLib.Geometry.SymplecticFloer.GalerkinAction`—and proves existence
of critical points at uniformly bounded minimax levels using the finite-dimensional Rabinowitz
saddle point theorem, under standard Lean axioms.

## Main declarations

* `RabinowitzFloer.GalY`, `RabinowitzFloer.GalZ`, `RabinowitzFloer.GalV`: finite-dimensional
  `L²`-normed Galerkin coefficient spaces (aliases of `PaperLib.SymplecticFloer.SplitGalerkinY`,
  `SplitGalerkinZ`, `SplitGalerkinV`) splitting the action functional into negative and positive
  quadratic directions.
* `RabinowitzFloer.gradP`, `RabinowitzFloer.gradQ`: fiber and base Riesz gradients of a
  Hamiltonian `G : E × E → ℝ`.
* `RabinowitzFloer.galQ`, `RabinowitzFloer.galP`, `RabinowitzFloer.galQDeriv`: half-range
  Fourier--Galerkin path, momentum, and velocity reconstructions.
* `RabinowitzFloer.galAction`, `RabinowitzFloer.contDiff_one_galAction`,
  `RabinowitzFloer.fderiv_galAction_apply`: the `C¹` Galerkin action functional and its Fréchet
  derivative.
* `RabinowitzFloer.galPureB`, `RabinowitzFloer.galPureA`,
  `RabinowitzFloer.fderiv_galAction_galPureB`, `RabinowitzFloer.fderiv_galAction_galPureA`:
  pure momentum and pure position test directions and directional derivatives.
* `RabinowitzFloer.gal_euler_test_le`, `RabinowitzFloer.gal_qDeriv_test_le`,
  `RabinowitzFloer.exists_gal_critPt`: Palais--Smale test estimates and existence of a Galerkin
  critical point at a level in `[m, M]` independent of the truncation order `N`.
-/

public section

namespace RabinowitzFloer

open MeasureTheory Filter Topology
open scoped InnerProductSpace

/-! ### Step A: Galerkin spaces, gradients, and action functional -/

section GalerkinAction

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Negative-direction Galerkin coefficient space `E × E^N` equipped with the `L²` norm,
encoding the constant momentum mode `b₀` and the shifted cosine modes `y_k = b_k - α k π a_k`. -/
abbrev GalY (E : Type*) (N : ℕ) := PaperLib.SymplecticFloer.SplitGalerkinY E N

/-- Positive-direction Galerkin coefficient space `E^N` equipped with the `L²` norm,
encoding the sine modes `a₁, …, a_N` of the position path. -/
abbrev GalZ (E : Type*) (N : ℕ) := PaperLib.SymplecticFloer.SplitGalerkinZ E N

/-- Total finite-dimensional Galerkin space `GalY E N × GalZ E N` equipped with the `L²` norm. -/
abbrev GalV (E : Type*) (N : ℕ) := PaperLib.SymplecticFloer.SplitGalerkinV E N

/-- Fiber (momentum) gradient `∇_p G(q, p)` of `G : E × E → ℝ` via the Riesz isomorphism. -/
noncomputable def gradP [CompleteSpace E] (G : E × E → ℝ) (z : E × E) : E :=
  (InnerProductSpace.toDual ℝ E).symm ((fderiv ℝ G z).comp (ContinuousLinearMap.inr ℝ E E))

/-- Base (position) gradient `∇_q G(q, p)` of `G : E × E → ℝ` via the Riesz isomorphism. -/
noncomputable def gradQ [CompleteSpace E] (G : E × E → ℝ) (z : E × E) : E :=
  (InnerProductSpace.toDual ℝ E).symm ((fderiv ℝ G z).comp (ContinuousLinearMap.inl ℝ E E))

/-- Explicit defining formula for `gradP`. -/
theorem gradP_apply [CompleteSpace E] (G : E × E → ℝ) (z : E × E) :
    gradP G z =
      (InnerProductSpace.toDual ℝ E).symm ((fderiv ℝ G z).comp (ContinuousLinearMap.inr ℝ E E))
        := by
  rfl

/-- Explicit defining formula for `gradQ`. -/
theorem gradQ_apply [CompleteSpace E] (G : E × E → ℝ) (z : E × E) :
    gradQ G z =
      (InnerProductSpace.toDual ℝ E).symm ((fderiv ℝ G z).comp (ContinuousLinearMap.inl ℝ E E))
        := by
  rfl

/-- Pairing `gradP G z` with `v` equals the fiber directional derivative `dG_z(0, v)`. -/
theorem inner_gradP [CompleteSpace E] (G : E × E → ℝ) (z : E × E) (v : E) :
    ⟪gradP G z, v⟫_ℝ = fderiv ℝ G z (0, v) := by
  simp [gradP, InnerProductSpace.toDual_symm_apply]

/-- Pairing `gradQ G z` with `v` equals the base directional derivative `dG_z(v, 0)`. -/
theorem inner_gradQ [CompleteSpace E] (G : E × E → ℝ) (z : E × E) (v : E) :
    ⟪gradQ G z, v⟫_ℝ = fderiv ℝ G z (v, 0) := by
  simp [gradQ, InnerProductSpace.toDual_symm_apply]

/-- Continuity of the fiber gradient `gradP G` for a `C¹` Hamiltonian `G`. -/
theorem continuous_gradP [CompleteSpace E] {G : E × E → ℝ} (hG_cd : ContDiff ℝ 1 G) :
    Continuous (gradP G) := by
  exact (InnerProductSpace.toDual ℝ E).symm.continuous.comp
    (((ContinuousLinearMap.compL ℝ E (E × E) ℝ).flip (ContinuousLinearMap.inr ℝ E E)).continuous
      |>.comp (hG_cd.continuous_fderiv one_ne_zero))

/-- Continuity of the base gradient `gradQ G` for a `C¹` Hamiltonian `G`. -/
theorem continuous_gradQ [CompleteSpace E] {G : E × E → ℝ} (hG_cd : ContDiff ℝ 1 G) :
    Continuous (gradQ G) := by
  exact (InnerProductSpace.toDual ℝ E).symm.continuous.comp
    (((ContinuousLinearMap.compL ℝ E (E × E) ℝ).flip (ContinuousLinearMap.inl ℝ E E)).continuous
      |>.comp (hG_cd.continuous_fderiv one_ne_zero))

private lemma sum_fin_succ_eq_sum_Icc {α : Type*} [AddCommMonoid α] (N : ℕ) (f : ℕ → α) :
    ∑ i : Fin N, f (i.val + 1) = ∑ k ∈ Finset.Icc 1 N, f k := by
  refine Finset.sum_bij (fun i _ ↦ i.val + 1)
    (fun i _ ↦ Finset.mem_Icc.mpr ⟨Nat.succ_pos i.val, i.isLt⟩)
    (fun _ _ _ _ h ↦ Fin.ext (Nat.succ.inj h))
    (fun k hk ↦ by
      rcases Finset.mem_Icc.mp hk with ⟨h1, hN⟩
      exact ⟨⟨k - 1, by omega⟩, Finset.mem_univ _, by dsimp; omega⟩)
    (fun _ _ ↦ rfl)

private lemma sum_Icc_eq_sum_range_succ {α : Type*} [AddCommMonoid α] (N : ℕ) (f : ℕ → α) :
    ∑ k ∈ Finset.Icc 1 N, f k = ∑ i ∈ Finset.range N, f (i + 1) := by
  refine Finset.sum_bij (fun k _ ↦ k - 1)
    (fun k hk ↦ Finset.mem_range.mpr (by rcases Finset.mem_Icc.mp hk with ⟨h1, hN⟩; omega))
    (fun k₁ hk₁ k₂ hk₂ h ↦ by
      rcases Finset.mem_Icc.mp hk₁ with ⟨h1, _⟩
      rcases Finset.mem_Icc.mp hk₂ with ⟨h2, _⟩
      omega)
    (fun i hi ↦ ⟨i + 1, Finset.mem_Icc.mpr ⟨Nat.succ_pos i, Finset.mem_range.mp hi⟩, by omega⟩)
    (fun k hk ↦ by rcases Finset.mem_Icc.mp hk with ⟨h1, _⟩; congr 1; omega)

private noncomputable def galAL (N k : ℕ) : GalV E N →L[ℝ] E :=
  PaperLib.SymplecticFloer.splitGalerkinPosL N k

private noncomputable def galBL (α : ℝ) (N k : ℕ) : GalV E N →L[ℝ] E :=
  if k = 0 then
    PaperLib.SymplecticFloer.splitGalerkinZeroL N
  else
    PaperLib.SymplecticFloer.splitGalerkinNegL N k +
      (α * (k : ℝ) * Real.pi) • PaperLib.SymplecticFloer.splitGalerkinPosL N k

/-- The `k`-th sine Fourier coefficient `a_k` extracted from a Galerkin vector `u : GalV E N`. -/
noncomputable def galA (N : ℕ) (u : GalV E N) (k : ℕ) : E := galAL N k u

/-- The `k`-th cosine Fourier coefficient `b_k` reconstructed from `u : GalV E N` with shift
parameter `α`, where `b_k = y_k + α k π a_k` for `1 ≤ k ≤ N`. -/
noncomputable def galB (α : ℝ) (N : ℕ) (u : GalV E N) (k : ℕ) : E := galBL α N k u

/-- Evaluation of `galA N u k` for `k ∈ [1, N]`. -/
theorem galA_of_mem {N k : ℕ} (hk : k ∈ Finset.Icc 1 N) (u : GalV E N) :
    galA N u k =
      (WithLp.snd u) ⟨k - 1, by rcases Finset.mem_Icc.mp hk with ⟨h1, hN⟩; omega⟩ :=
  PaperLib.SymplecticFloer.splitGalerkinPosL_of_mem hk u

/-- Evaluation of the constant momentum mode `galB α N u 0`. -/
theorem galB_zero (α : ℝ) (N : ℕ) (u : GalV E N) :
    galB α N u 0 = WithLp.fst (WithLp.fst u) := by
  simp [galB, galBL, PaperLib.SymplecticFloer.splitGalerkinZeroL_apply]

/-- Evaluation of `galB α N u k` for `k ∈ [1, N]`. -/
theorem galB_of_mem (α : ℝ) {N k : ℕ} (hk : k ∈ Finset.Icc 1 N) (u : GalV E N) :
    galB α N u k =
      (WithLp.snd (WithLp.fst u))
          ⟨k - 1, by rcases Finset.mem_Icc.mp hk with ⟨h1, hN⟩; omega⟩ +
        (α * (k : ℝ) * Real.pi) •
          (WithLp.snd u) ⟨k - 1, by rcases Finset.mem_Icc.mp hk with ⟨h1, hN⟩; omega⟩ := by
  rcases Finset.mem_Icc.mp hk with ⟨h1, hN⟩
  have hk0 : k ≠ 0 := by omega
  simp [galB, galBL, hk0, PaperLib.SymplecticFloer.splitGalerkinNegL_of_mem hk,
    PaperLib.SymplecticFloer.splitGalerkinPosL_of_mem hk]

private noncomputable def galSineL (N : ℕ) (t : ℝ) : GalV E N →L[ℝ] E :=
  ∑ k ∈ Finset.Icc 1 N, Real.sin (k * Real.pi * t) • galAL (E := E) N k

private noncomputable def galCosL (α : ℝ) (N : ℕ) (t : ℝ) : GalV E N →L[ℝ] E :=
  ∑ k ∈ Finset.range (N + 1), Real.cos (k * Real.pi * t) • galBL (E := E) α N k

private lemma galSineL_apply (N : ℕ) (t : ℝ) (u : GalV E N) :
    galSineL N t u = MeasureTheory.sinePoly N (galA N u) t := by
  simp [galSineL, MeasureTheory.sinePoly_apply, galA]

private lemma galCosL_apply (α : ℝ) (N : ℕ) (t : ℝ) (u : GalV E N) :
    galCosL α N t u = MeasureTheory.cosinePoly N (galB α N u) t := by
  simp [galCosL, MeasureTheory.cosinePoly_apply, galB]

private lemma continuous_galSineL (N : ℕ) : Continuous (galSineL (E := E) N) :=
  continuous_finsetSum _ fun _ _ ↦ by fun_prop

private lemma continuous_galCosL (α : ℝ) (N : ℕ) : Continuous (galCosL (E := E) α N) :=
  continuous_finsetSum _ fun _ _ ↦ by fun_prop

private noncomputable def galProdL (α : ℝ) (N : ℕ) (t : ℝ) : GalV E N →L[ℝ] E × E :=
  (galSineL (E := E) N t).prod (galCosL (E := E) α N t)

private lemma continuous_galProdL (α : ℝ) (N : ℕ) : Continuous (galProdL (E := E) α N) := by
  have heq : galProdL (E := E) α N =
      fun t ↦ (ContinuousLinearMap.inl ℝ E E).comp (galSineL N t) +
        (ContinuousLinearMap.inr ℝ E E).comp (galCosL α N t) := by
    ext t v <;> simp [galProdL]
  rw [heq]
  exact ((ContinuousLinearMap.compL ℝ (GalV E N) E (E × E)
    (ContinuousLinearMap.inl ℝ E E)).continuous.comp (continuous_galSineL N)).add
    ((ContinuousLinearMap.compL ℝ (GalV E N) E (E × E)
      (ContinuousLinearMap.inr ℝ E E)).continuous.comp (continuous_galCosL α N))

private noncomputable def galBasePath (q₀ q₁ : E) (t : ℝ) : E × E :=
  ((1 - t) • q₀ + t • q₁, 0)

/-- Reconstructed Galerkin position path `q_u(t) = (1 - t) q₀ + t q₁ + ∑ a_k sin(k π t)`. -/
noncomputable def galQ (q₀ q₁ : E) (N : ℕ) (u : GalV E N) (t : ℝ) : E :=
  (1 - t) • q₀ + t • q₁ + MeasureTheory.sinePoly N (galA N u) t

/-- Reconstructed Galerkin momentum path `p_u(t) = ∑ b_k cos(k π t)`. -/
noncomputable def galP (α : ℝ) (N : ℕ) (u : GalV E N) (t : ℝ) : E :=
  MeasureTheory.cosinePoly N (galB α N u) t

/-- Derivative of the reconstructed Galerkin position path `q_u`. -/
noncomputable def galQDeriv (q₀ q₁ : E) (N : ℕ) (u : GalV E N) (t : ℝ) : E :=
  (q₁ - q₀) +
    ∑ k ∈ Finset.Icc 1 N, ((k : ℝ) * Real.pi * Real.cos (k * Real.pi * t)) • galA N u k

/-- Explicit formula for `galQ`. -/
theorem galQ_apply (q₀ q₁ : E) (N : ℕ) (u : GalV E N) (t : ℝ) :
    galQ q₀ q₁ N u t = (1 - t) • q₀ + t • q₁ + MeasureTheory.sinePoly N (galA N u) t := by
  rfl

/-- Unapplied defining equality for `galP`. -/
theorem galP_def (α : ℝ) (N : ℕ) (u : GalV E N) :
    galP α N u = MeasureTheory.cosinePoly N (galB α N u) := by
  rfl

/-- Explicit formula for `galP`. -/
theorem galP_apply (α : ℝ) (N : ℕ) (u : GalV E N) (t : ℝ) :
    galP α N u t = MeasureTheory.cosinePoly N (galB α N u) t := by
  rfl

/-- Explicit formula for `galQDeriv`. -/
theorem galQDeriv_apply (q₀ q₁ : E) (N : ℕ) (u : GalV E N) (t : ℝ) :
    galQDeriv q₀ q₁ N u t =
      (q₁ - q₀) +
        ∑ k ∈ Finset.Icc 1 N, ((k : ℝ) * Real.pi * Real.cos (k * Real.pi * t)) • galA N u k := by
  rfl

/-- Left endpoint boundary condition `galQ q₀ q₁ N u 0 = q₀`. -/
@[simp] theorem galQ_zero (q₀ q₁ : E) (N : ℕ) (u : GalV E N) : galQ q₀ q₁ N u 0 = q₀ := by
  simp [galQ]

/-- Right endpoint boundary condition `galQ q₀ q₁ N u 1 = q₁`. -/
@[simp] theorem galQ_one (q₀ q₁ : E) (N : ℕ) (u : GalV E N) : galQ q₀ q₁ N u 1 = q₁ := by
  simp [galQ]

/-- Continuity of the reconstructed Galerkin momentum path `galP α N u`. -/
theorem continuous_galP (α : ℝ) (N : ℕ) (u : GalV E N) : Continuous (galP α N u) := by
  exact MeasureTheory.continuous_cosinePoly N (galB α N u)

/-- Continuity of the reconstructed Galerkin position path `galQ q₀ q₁ N u`. -/
theorem continuous_galQ (q₀ q₁ : E) (N : ℕ) (u : GalV E N) : Continuous (galQ q₀ q₁ N u) := by
  unfold galQ
  exact ((by fun_prop : Continuous fun t : ℝ ↦ (1 - t) • q₀ + t • q₁)).add
    (MeasureTheory.continuous_sinePoly N _)

/-- Differentiability of `galQ q₀ q₁ N u` with derivative `galQDeriv q₀ q₁ N u`. -/
theorem hasDerivAt_galQ (q₀ q₁ : E) (N : ℕ) (u : GalV E N) (t : ℝ) :
    HasDerivAt (galQ q₀ q₁ N u) (galQDeriv q₀ q₁ N u t) t := by
  unfold galQ galQDeriv
  have h1 : HasDerivAt (fun s : ℝ ↦ (1 - s) • q₀) ((-1 : ℝ) • q₀) t :=
    (((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)).smul_const q₀).congr_deriv (by simp)
  have h2 : HasDerivAt (fun s : ℝ ↦ s • q₁) ((1 : ℝ) • q₁) t :=
    (hasDerivAt_id t).smul_const q₁
  have hlin : HasDerivAt (fun s : ℝ ↦ (1 - s) • q₀ + s • q₁) (q₁ - q₀) t :=
    (h1.add h2).congr_deriv (by simp [sub_eq_add_neg, add_comm])
  exact hlin.add (MeasureTheory.hasDerivAt_sinePoly N (galA N u) t)

/-- Continuity of the derivative `galQDeriv q₀ q₁ N u`. -/
theorem continuous_galQDeriv (q₀ q₁ : E) (N : ℕ) (u : GalV E N) :
    Continuous (galQDeriv q₀ q₁ N u) := by
  exact continuous_const.add (continuous_finsetSum _ fun _ _ ↦ by fun_prop)

/-- Representation of `galQDeriv q₀ q₁ N u` as a cosine polynomial of degree `N`. -/
theorem galQDeriv_eq_cosinePoly (q₀ q₁ : E) (N : ℕ) (u : GalV E N) :
    galQDeriv q₀ q₁ N u = MeasureTheory.cosinePoly N
      (fun k ↦ if k = 0 then q₁ - q₀
        else if k ∈ Finset.Icc 1 N then ((k : ℝ) * Real.pi) • galA N u k else 0) := by
  ext t
  simp only [galQDeriv, MeasureTheory.cosinePoly_apply]
  rw [Finset.sum_range_succ', add_comm]
  simp only [CharP.cast_eq_zero, zero_mul, Real.cos_zero, one_smul, ↓reduceIte]
  congr 1
  rw [sum_Icc_eq_sum_range_succ]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hmem : i + 1 ∈ Finset.Icc 1 N :=
    Finset.mem_Icc.mpr ⟨Nat.succ_pos i, Finset.mem_range.mp hi⟩
  simp [hmem, smul_smul, mul_comm]

private lemma galQP_eq_add (q₀ q₁ : E) (α : ℝ) (N : ℕ) (u : GalV E N) (t : ℝ) :
    (galQ q₀ q₁ N u t, galP α N u t) = galBasePath q₀ q₁ t + galProdL α N t u := by
  apply Prod.ext <;> simp [galBasePath, galProdL, galQ, galP, galSineL_apply, galCosL_apply]

/-- The Fourier--Galerkin Hamiltonian chord action functional on `GalV E N`. -/
noncomputable def galAction
    (G : E × E → ℝ) (q₀ q₁ : E) (α : ℝ) (N : ℕ) (u : GalV E N) : ℝ :=
  ⟪galB α N u 0, q₁ - q₀⟫_ℝ +
    (1 / 2 : ℝ) * ∑ k ∈ Finset.Icc 1 N, (k : ℝ) * Real.pi * ⟪galB α N u k, galA N u k⟫_ℝ -
    ∫ t in (0 : ℝ)..1, G (galQ q₀ q₁ N u t, galP α N u t)

/-- Explicit formula for `galAction`. -/
theorem galAction_apply (G : E × E → ℝ) (q₀ q₁ : E) (α : ℝ) (N : ℕ) (u : GalV E N) :
    galAction G q₀ q₁ α N u =
      ⟪galB α N u 0, q₁ - q₀⟫_ℝ +
        (1 / 2 : ℝ) * ∑ k ∈ Finset.Icc 1 N, (k : ℝ) * Real.pi * ⟪galB α N u k, galA N u k⟫_ℝ -
        ∫ t in (0 : ℝ)..1, G (galQ q₀ q₁ N u t, galP α N u t) := by
  rfl

/-- The Galerkin action functional `galAction G q₀ q₁ α N` is `C¹` whenever `G` is `C¹`. -/
theorem contDiff_one_galAction
    {G : E × E → ℝ} (hG_cd : ContDiff ℝ 1 G) (q₀ q₁ : E) (α : ℝ) (N : ℕ) :
    ContDiff ℝ 1 (galAction G q₀ q₁ α N) := by
  have h1 : ContDiff ℝ 1 (fun u : GalV E N ↦ ⟪galB α N u 0, q₁ - q₀⟫_ℝ) := by
    simpa [galB] using (galBL (E := E) α N 0).contDiff.inner ℝ (contDiff_const (c := q₁ - q₀))
  have h2 : ContDiff ℝ 1 (fun u : GalV E N ↦
      (1 / 2 : ℝ) * ∑ k ∈ Finset.Icc 1 N, (k : ℝ) * Real.pi * ⟪galB α N u k, galA N u k⟫_ℝ) :=
    contDiff_const.mul (ContDiff.sum fun k _ ↦ contDiff_const.mul <| by
      simpa [galA, galB] using (galBL (E := E) α N k).contDiff.inner ℝ (galAL (E :=
        E) N k).contDiff)
  have h3 : ContDiff ℝ 1
      (fun u : GalV E N ↦ ∫ t in (0 : ℝ)..1, G (galQ q₀ q₁ N u t, galP α N u t)) := by
    simp_rw [galQP_eq_add]
    exact PaperLib.SymplecticFloer.contDiff_one_galerkinIntegral hG_cd
      (by unfold galBasePath; fun_prop) (continuous_galProdL α N)
  exact (h1.add h2).sub h3

/-- Explicit directional Fréchet derivative of `galAction G q₀ q₁ α N`. -/
theorem fderiv_galAction_apply
    {G : E × E → ℝ} (hG_cd : ContDiff ℝ 1 G) (q₀ q₁ : E) (α : ℝ) (N : ℕ)
    (u δ : GalV E N) :
    fderiv ℝ (galAction G q₀ q₁ α N) u δ =
      ⟪galB α N δ 0, q₁ - q₀⟫_ℝ +
        (1 / 2 : ℝ) * ∑ k ∈ Finset.Icc 1 N, (k : ℝ) * Real.pi *
          (⟪galB α N δ k, galA N u k⟫_ℝ + ⟪galB α N u k, galA N δ k⟫_ℝ) -
        ∫ t in (0 : ℝ)..1, fderiv ℝ G (galQ q₀ q₁ N u t, galP α N u t)
          (MeasureTheory.sinePoly N (galA N δ) t, MeasureTheory.cosinePoly N (galB α N δ) t) := by
  have h1 : HasFDerivAt (fun v : GalV E N ↦ ⟪galB α N v 0, q₁ - q₀⟫_ℝ)
      ((innerSL ℝ (q₁ - q₀)).comp (galBL α N 0)) u := by
    rw [show (fun v : GalV E N ↦ ⟪galB α N v 0, q₁ - q₀⟫_ℝ) =
        fun v ↦ (innerSL ℝ (q₁ - q₀)) (galBL α N 0 v) from by
      ext v; exact real_inner_comm (q₁ - q₀) (galBL α N 0 v)]
    exact ((innerSL ℝ (q₁ - q₀)).comp (galBL α N 0)).hasFDerivAt
  have hterm : ∀ k ∈ Finset.Icc 1 N,
      HasFDerivAt (fun v : GalV E N ↦ (k : ℝ) * Real.pi * ⟪galB α N v k, galA N v k⟫_ℝ)
        (((k : ℝ) * Real.pi) •
          ((innerSL ℝ (galA N u k)).comp (galBL α N k) +
            (innerSL ℝ (galB α N u k)).comp (galAL N k))) u := by
    intro k _
    have hi := (((galBL α N k).hasFDerivAt (x := u)).inner ℝ
      ((galAL N k).hasFDerivAt (x := u))).const_mul ((k : ℝ) * Real.pi)
    refine hi.congr_fderiv ?_
    ext v; simp [galA, galB, real_inner_comm]; ring
  have h2 : HasFDerivAt
      (fun v : GalV E N ↦
        (1 / 2 : ℝ) * ∑ k ∈ Finset.Icc 1 N, (k : ℝ) * Real.pi * ⟪galB α N v k, galA N v k⟫_ℝ)
      ((1 / 2 : ℝ) • ∑ k ∈ Finset.Icc 1 N,
        ((k : ℝ) * Real.pi) •
          ((innerSL ℝ (galA N u k)).comp (galBL α N k) +
            (innerSL ℝ (galB α N u k)).comp (galAL N k))) u := by
    simpa [smul_eq_mul] using (HasFDerivAt.fun_sum hterm).const_mul (1 / 2 : ℝ)
  have hbase : Continuous (galBasePath q₀ q₁) := by unfold galBasePath; fun_prop
  have hint := PaperLib.SymplecticFloer.hasFDerivAt_galerkinIntegral hG_cd hbase
    (continuous_galProdL α N) u
  have hint' : HasFDerivAt
      (fun v : GalV E N ↦ ∫ t in (0 : ℝ)..1, G (galQ q₀ q₁ N v t, galP α N v t))
      (∫ t in (0 : ℝ)..1,
        (fderiv ℝ G (galBasePath q₀ q₁ t + galProdL α N t u)).comp (galProdL α N t)) u := by
    simpa only [← galQP_eq_add] using hint
  have htot := (h1.add h2).sub hint'
  have hgal : galAction G q₀ q₁ α N =
      ((fun v ↦ ⟪galB α N v 0, q₁ - q₀⟫_ℝ) +
        fun v ↦ (1 / 2 : ℝ) *
          ∑ k ∈ Finset.Icc 1 N, (k : ℝ) * Real.pi * ⟪galB α N v k, galA N v k⟫_ℝ) -
      fun u ↦ ∫ t in (0 : ℝ)..1, G (galQ q₀ q₁ N u t, galP α N u t) := rfl
  rw [hgal, congrArg (fun L ↦ L δ) htot.fderiv]
  simp only [sub_apply, add_apply, smul_apply, sum_apply,
    ContinuousLinearMap.comp_apply, innerSL_apply_apply, smul_eq_mul]
  have hcomm :
      (∫ t in (0 : ℝ)..1,
        (fderiv ℝ G (galBasePath q₀ q₁ t + galProdL α N t u)).comp (galProdL α N t)) δ =
      ∫ t in (0 : ℝ)..1, fderiv ℝ G (galQ q₀ q₁ N u t, galP α N u t)
        (MeasureTheory.sinePoly N (galA N δ) t, MeasureTheory.cosinePoly N (galB α N δ) t) := by
    have hfd := PaperLib.SymplecticFloer.fderiv_galerkinIntegral_apply hG_cd hbase
      (continuous_galProdL α N) u δ
    rw [hint.fderiv] at hfd
    rw [hfd]
    exact intervalIntegral.integral_congr fun t _ ↦ by
      rw [← galQP_eq_add]
      simp [galProdL, galSineL_apply, galCosL_apply]
  rw [hcomm]; congr 1; congr 1
  · exact real_inner_comm _ _
  · congr 1; refine Finset.sum_congr rfl fun k _ ↦ ?_
    congr 1; exact congrArg₂ (· + ·) (real_inner_comm _ _) rfl

end GalerkinAction

/-! ### Step B: Test directions, saddle geometry, PS boundedness, and critical points -/

section GalerkinSaddle

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Pure momentum test vector in `GalV E N` with vanishing sine modes and prescribed cosine
modes `(b₀, b₁, …, b_N)`. -/
noncomputable def galPureB (N : ℕ) (b₀ : E) (b : ℕ → E) : GalV E N :=
  WithLp.toLp 2 (WithLp.toLp 2 (b₀, WithLp.toLp 2 fun i : Fin N ↦ b (i.val + 1)), 0)

omit [InnerProductSpace ℝ E] in
/-- Defining formula for `galPureB`. -/
theorem galPureB_def (N : ℕ) (b₀ : E) (b : ℕ → E) :
    galPureB N b₀ b =
      WithLp.toLp 2 (WithLp.toLp 2 (b₀, WithLp.toLp 2 fun i : Fin N ↦ b (i.val + 1)), 0) := by
  rfl

/-- All sine modes of `galPureB N b₀ b` vanish. -/
@[simp] theorem galA_galPureB (N : ℕ) (b₀ : E) (b : ℕ → E) (k : ℕ) :
    galA N (galPureB N b₀ b) k = 0 := by
  by_cases hk : k ∈ Finset.Icc 1 N
  · rw [galA_of_mem hk]; simp [galPureB]
  · exact PaperLib.SymplecticFloer.splitGalerkinPosL_of_not_mem hk _

/-- The constant cosine mode of `galPureB N b₀ b` equals `b₀`. -/
@[simp] theorem galB_galPureB_zero (α : ℝ) (N : ℕ) (b₀ : E) (b : ℕ → E) :
    galB α N (galPureB N b₀ b) 0 = b₀ := by
  simp [galB_zero, galPureB]

/-- For `k ∈ [1, N]`, the `k`-th cosine mode of `galPureB N b₀ b` equals `b k`. -/
theorem galB_galPureB_of_mem (α : ℝ) {N k : ℕ} (hk : k ∈ Finset.Icc 1 N)
    (b₀ : E) (b : ℕ → E) : galB α N (galPureB N b₀ b) k = b k := by
  rcases Finset.mem_Icc.mp hk with ⟨h1, hN⟩
  rw [galB_of_mem α hk]
  have hsub : k - 1 + 1 = k := by omega
  simp [galPureB, hsub]

omit [InnerProductSpace ℝ E] in
private lemma norm_sq_galPureB (N : ℕ) (b₀ : E) (b : ℕ → E) :
    ‖galPureB N b₀ b‖ ^ 2 = ‖b₀‖ ^ 2 + ∑ k ∈ Finset.Icc 1 N, ‖b k‖ ^ 2 := by
  rw [PaperLib.SymplecticFloer.norm_sq_splitGalerkinV]
  simp only [galPureB, WithLp.toLp_fst, WithLp.toLp_snd, PiLp.zero_apply, norm_zero, ne_eq,
    OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, Finset.sum_const_zero, add_zero]
  congr 1; exact sum_fin_succ_eq_sum_Icc N (fun k ↦ ‖b k‖ ^ 2)

/-- Pure position test vector in `GalV E N` with vanishing cosine modes and prescribed sine
modes `a₁, …, a_N`. -/
noncomputable def galPureA (α : ℝ) (N : ℕ) (a : ℕ → E) : GalV E N :=
  WithLp.toLp 2
    (WithLp.toLp 2
      (0, WithLp.toLp 2 fun i : Fin N ↦
        -((α * ((i.val + 1 : ℕ) : ℝ) * Real.pi) • a (i.val + 1))),
      WithLp.toLp 2 fun i : Fin N ↦ a (i.val + 1))

/-- Defining formula for `galPureA`. -/
theorem galPureA_def (α : ℝ) (N : ℕ) (a : ℕ → E) :
    galPureA α N a =
      WithLp.toLp 2
        (WithLp.toLp 2
          (0, WithLp.toLp 2 fun i : Fin N ↦
            -((α * ((i.val + 1 : ℕ) : ℝ) * Real.pi) • a (i.val + 1))),
          WithLp.toLp 2 fun i : Fin N ↦ a (i.val + 1)) := by
  rfl

/-- All cosine modes of `galPureA α N a` vanish. -/
@[simp] theorem galB_galPureA (α : ℝ) (N : ℕ) (a : ℕ → E) (k : ℕ) :
    galB α N (galPureA α N a) k = 0 := by
  by_cases hk0 : k = 0
  · subst hk0; simp [galB_zero, galPureA]
  · by_cases hk : k ∈ Finset.Icc 1 N
    · rw [galB_of_mem α hk]
      rcases Finset.mem_Icc.mp hk with ⟨h1, _⟩
      have hsub : k - 1 + 1 = k := by omega
      have hsubR : ((k - 1 : ℕ) : ℝ) + 1 = (k : ℝ) := by exact_mod_cast hsub
      simp [galPureA, hsub, hsubR]
    · simp [galB, galBL, hk0, PaperLib.SymplecticFloer.splitGalerkinNegL_of_not_mem hk,
        PaperLib.SymplecticFloer.splitGalerkinPosL_of_not_mem hk]

/-- For `k ∈ [1, N]`, the `k`-th sine mode of `galPureA α N a` equals `a k`. -/
theorem galA_galPureA_of_mem (α : ℝ) {N k : ℕ} (hk : k ∈ Finset.Icc 1 N) (a : ℕ → E) :
    galA N (galPureA α N a) k = a k := by
  rcases Finset.mem_Icc.mp hk with ⟨h1, hN⟩
  rw [galA_of_mem hk]
  have hsub : k - 1 + 1 = k := by omega
  simp [galPureA, hsub]

/-- Directional derivative of `galAction` along a pure momentum variation `galPureB N b₀ b`. -/
theorem fderiv_galAction_galPureB
    {G : E × E → ℝ} (hG_cd : ContDiff ℝ 1 G) (q₀ q₁ : E) (α : ℝ) (N : ℕ)
    (u : GalV E N) (b₀ : E) (b : ℕ → E) :
    fderiv ℝ (galAction G q₀ q₁ α N) u (galPureB N b₀ b) =
      ⟪b₀, q₁ - q₀⟫_ℝ +
        (1 / 2 : ℝ) * ∑ k ∈ Finset.Icc 1 N, (k : ℝ) * Real.pi * ⟪b k, galA N u k⟫_ℝ -
        ∫ t in (0 : ℝ)..1, fderiv ℝ G (galQ q₀ q₁ N u t, galP α N u t)
          (0, MeasureTheory.cosinePoly N (galB α N (galPureB N b₀ b)) t) := by
  rw [fderiv_galAction_apply hG_cd q₀ q₁ α N u (galPureB N b₀ b), galB_galPureB_zero]
  have hsum : ∑ k ∈ Finset.Icc 1 N, (k : ℝ) * Real.pi *
      (⟪galB α N (galPureB N b₀ b) k, galA N u k⟫_ℝ +
        ⟪galB α N u k, galA N (galPureB N b₀ b) k⟫_ℝ) =
      ∑ k ∈ Finset.Icc 1 N, (k : ℝ) * Real.pi * ⟪b k, galA N u k⟫_ℝ :=
    Finset.sum_congr rfl fun k hk ↦ by
      rw [galB_galPureB_of_mem α hk, galA_galPureB, inner_zero_right, add_zero]
  have hsin : ∀ t, MeasureTheory.sinePoly N (galA N (galPureB N b₀ b)) t = 0 := fun t ↦ by
    simp [MeasureTheory.sinePoly_apply, galA_galPureB]
  rw [hsum, intervalIntegral.integral_congr fun t _ ↦ by rw [hsin t]]

/-- Directional derivative of `galAction` along a pure position variation `galPureA α N a`. -/
theorem fderiv_galAction_galPureA
    {G : E × E → ℝ} (hG_cd : ContDiff ℝ 1 G) (q₀ q₁ : E) (α : ℝ) (N : ℕ)
    (u : GalV E N) (a : ℕ → E) :
    fderiv ℝ (galAction G q₀ q₁ α N) u (galPureA α N a) =
      (1 / 2 : ℝ) * ∑ k ∈ Finset.Icc 1 N, (k : ℝ) * Real.pi * ⟪galB α N u k, a k⟫_ℝ -
        ∫ t in (0 : ℝ)..1, fderiv ℝ G (galQ q₀ q₁ N u t, galP α N u t)
          (MeasureTheory.sinePoly N (galA N (galPureA α N a)) t, 0) := by
  rw [fderiv_galAction_apply hG_cd q₀ q₁ α N u (galPureA α N a), galB_galPureA,
    inner_zero_left, zero_add]
  have hsum : ∑ k ∈ Finset.Icc 1 N, (k : ℝ) * Real.pi *
      (⟪galB α N (galPureA α N a) k, galA N u k⟫_ℝ +
        ⟪galB α N u k, galA N (galPureA α N a) k⟫_ℝ) =
      ∑ k ∈ Finset.Icc 1 N, (k : ℝ) * Real.pi * ⟪galB α N u k, a k⟫_ℝ :=
    Finset.sum_congr rfl fun k hk ↦ by
      rw [galB_galPureA, inner_zero_left, zero_add, galA_galPureA_of_mem α hk]
  have hcos : ∀ t, MeasureTheory.cosinePoly N (galB α N (galPureA α N a)) t = 0 := fun t ↦ by
    simp [MeasureTheory.cosinePoly_apply, galB_galPureA]
  rw [hsum, intervalIntegral.integral_congr fun t _ ↦ by rw [hcos t]]

omit [InnerProductSpace ℝ E] in
private lemma integral_mul_norm_sq_sub (cLo C₀ : ℝ) {f : ℝ → E} (hf : Continuous f) :
    ∫ t in (0 : ℝ)..1, (cLo * ‖f t‖ ^ 2 - C₀) =
      cLo * (∫ t in (0 : ℝ)..1, ‖f t‖ ^ 2) - C₀ := by
  rw [intervalIntegral.integral_sub (f := fun t ↦ cLo * ‖f t‖ ^ 2) (g := fun _ ↦ C₀)
    ((continuous_const.mul (hf.norm.pow 2)).intervalIntegrable 0 1) intervalIntegrable_const,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const]
  simp

/-- Euler-coercivity test estimate bounding the `L²` norm of `galP α N u` in terms of
`galAction` and its directional derivative along the pure momentum test direction
`δ₁ = galPureB N (galB α N u 0) (galB α N u)`. -/
theorem gal_euler_test_le
    {G : E × E → ℝ} (hG_cd : ContDiff ℝ 1 G) {cLo C₀ : ℝ}
    (hG_euler : ∀ q p : E, cLo * ‖p‖ ^ 2 - C₀ ≤ fderiv ℝ G (q, p) (0, p) - G (q, p))
    (q₀ q₁ : E) (α : ℝ) (N : ℕ) (u : GalV E N) :
    let δ₁ : GalV E N := galPureB N (galB α N u 0) (galB α N u)
    cLo * (∫ t in (0 : ℝ)..1, ‖galP α N u t‖ ^ 2) - C₀ ≤
      galAction G q₀ q₁ α N u - fderiv ℝ (galAction G q₀ q₁ α N) u δ₁ ∧
      ‖δ₁‖ ^ 2 ≤ 2 * ∫ t in (0 : ℝ)..1, ‖galP α N u t‖ ^ 2 := by
  intro δ₁
  have hcos1 : ∀ t, MeasureTheory.cosinePoly N (galB α N δ₁) t = galP α N u t := fun t ↦ by
    simp only [galP, MeasureTheory.cosinePoly_apply]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rcases eq_or_ne k 0 with rfl | hk0
    · rw [galB_galPureB_zero]
    · rw [galB_galPureB_of_mem α (Finset.mem_Icc.mpr ⟨Nat.pos_of_ne_zero hk0,
        Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)⟩)]
  have hcontG : Continuous fun t : ℝ ↦ G (galQ q₀ q₁ N u t, galP α N u t) :=
    hG_cd.continuous.comp ((continuous_galQ q₀ q₁ N u).prodMk (continuous_galP α N u))
  have hcontDG : Continuous fun t : ℝ ↦
      fderiv ℝ G (galQ q₀ q₁ N u t, galP α N u t) (0, galP α N u t) :=
    ((hG_cd.continuous_fderiv one_ne_zero).comp
      ((continuous_galQ q₀ q₁ N u).prodMk (continuous_galP α N u))).clm_apply
      (continuous_const.prodMk (continuous_galP α N u))
  refine ⟨?_, ?_⟩
  · have hfd1 : fderiv ℝ (galAction G q₀ q₁ α N) u δ₁ =
        galAction G q₀ q₁ α N u -
          ∫ t in (0 : ℝ)..1,
            (fderiv ℝ G (galQ q₀ q₁ N u t, galP α N u t) (0, galP α N u t) -
              G (galQ q₀ q₁ N u t, galP α N u t)) := by
      rw [fderiv_galAction_galPureB hG_cd,
        intervalIntegral.integral_congr fun t _ ↦ by rw [hcos1 t],
        intervalIntegral.integral_sub (f := fun t ↦ fderiv ℝ G (galQ q₀ q₁ N u t, galP α N u t)
          (0, galP α N u t)) (g := fun t ↦ G (galQ q₀ q₁ N u t, galP α N u t))
          (hcontDG.intervalIntegrable 0 1) (hcontG.intervalIntegrable 0 1)]
      unfold galAction; ring
    have heuler := intervalIntegral.integral_mono_on (μ := volume) zero_le_one
      (f := fun t ↦ cLo * ‖galP α N u t‖ ^ 2 - C₀)
      (g := fun t ↦ fderiv ℝ G (galQ q₀ q₁ N u t, galP α N u t) (0, galP α N u t) -
        G (galQ q₀ q₁ N u t, galP α N u t))
      (((continuous_const.mul ((continuous_galP α N u).norm.pow 2)).sub
        continuous_const).intervalIntegrable 0 1)
      ((hcontDG.sub hcontG).intervalIntegrable 0 1)
      (fun t _ ↦ hG_euler (galQ q₀ q₁ N u t) (galP α N u t))
    rw [integral_mul_norm_sq_sub cLo C₀ (continuous_galP α N u)] at heuler
    linarith
  · rw [norm_sq_galPureB]
    have hL2 : ∫ t in (0 : ℝ)..1, ‖galP α N u t‖ ^ 2 =
        ‖galB α N u 0‖ ^ 2 + (1 / 2 : ℝ) * ∑ k ∈ Finset.Icc 1 N, ‖galB α N u k‖ ^ 2 := by
      dsimp only [galP]; exact MeasureTheory.integral_norm_sq_cosinePoly N (galB α N u)
    nlinarith [sq_nonneg ‖galB α N u 0‖]

/-- Velocity test estimate bounding the weighted sine-mode energy
`D = ∑ (k π)² ‖galA N u k‖²` in terms of the directional derivative along
`δ₂ = galPureB N 0 (fun k ↦ (k π) • galA N u k)` and the `L²` norm of `galP α N u`. -/
theorem gal_qDeriv_test_le
    {G : E × E → ℝ} (hG_cd : ContDiff ℝ 1 G) {C₁ : ℝ}
    (hG_dp : ∀ q p δp : E, |fderiv ℝ G (q, p) (0, δp)| ≤ C₁ * ‖p‖ * ‖δp‖)
    (q₀ q₁ : E) (α : ℝ) (N : ℕ) (u : GalV E N) :
    let δ₂ : GalV E N := galPureB N 0 (fun k ↦ ((k : ℝ) * Real.pi) • galA N u k)
    let D : ℝ := ∑ k ∈ Finset.Icc 1 N, ((k : ℝ) * Real.pi) ^ 2 * ‖galA N u k‖ ^ 2
    (1 / 4 : ℝ) * D ≤
      fderiv ℝ (galAction G q₀ q₁ α N) u δ₂ +
        (C₁ ^ 2 / 2) * ∫ t in (0 : ℝ)..1, ‖galP α N u t‖ ^ 2 ∧
      ‖δ₂‖ ^ 2 = D := by
  intro δ₂ D
  have hδ2_norm : ‖δ₂‖ ^ 2 = D := by
    rw [norm_sq_galPureB, norm_zero, sq, mul_zero, zero_add]
    exact Finset.sum_congr rfl fun k _ ↦ by
      rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  have hL2_p2 : ∫ t in (0 : ℝ)..1, ‖MeasureTheory.cosinePoly N (galB α N δ₂) t‖ ^ 2 =
      (1 / 2 : ℝ) * D := by
    rw [MeasureTheory.integral_norm_sq_cosinePoly, galB_galPureB_zero, norm_zero, sq, mul_zero,
      zero_add]
    congr 1; refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [galB_galPureB_of_mem α hk, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  refine ⟨?_, hδ2_norm⟩
  have hfd2 : fderiv ℝ (galAction G q₀ q₁ α N) u δ₂ =
      (1 / 2 : ℝ) * D -
        ∫ t in (0 : ℝ)..1, fderiv ℝ G (galQ q₀ q₁ N u t, galP α N u t)
          (0, MeasureTheory.cosinePoly N (galB α N δ₂) t) := by
    rw [fderiv_galAction_galPureB hG_cd, inner_zero_left, zero_add]
    congr 1; congr 1
    exact Finset.sum_congr rfl fun k _ ↦ by
      rw [real_inner_smul_left, real_inner_self_eq_norm_sq]; ring
  have hc1 : Continuous fun t : ℝ ↦
      (1 / 2 : ℝ) * ‖MeasureTheory.cosinePoly N (galB α N δ₂) t‖ ^ 2 :=
    continuous_const.mul ((MeasureTheory.continuous_cosinePoly N _).norm.pow 2)
  have hc2 : Continuous fun t : ℝ ↦ (C₁ ^ 2 / 2) * ‖galP α N u t‖ ^ 2 :=
    continuous_const.mul ((continuous_galP α N u).norm.pow 2)
  have hmono := intervalIntegral.integral_mono_on (μ := volume) zero_le_one
    (f := fun t ↦ fderiv ℝ G (galQ q₀ q₁ N u t, galP α N u t)
      (0, MeasureTheory.cosinePoly N (galB α N δ₂) t))
    (g := fun t ↦ (1 / 2 : ℝ) * ‖MeasureTheory.cosinePoly N (galB α N δ₂) t‖ ^ 2 +
      (C₁ ^ 2 / 2) * ‖galP α N u t‖ ^ 2)
    ((((hG_cd.continuous_fderiv one_ne_zero).comp
      ((continuous_galQ q₀ q₁ N u).prodMk (continuous_galP α N u))).clm_apply
      (continuous_const.prodMk (MeasureTheory.continuous_cosinePoly N _))).intervalIntegrable 0 1)
    ((hc1.add hc2).intervalIntegrable 0 1) fun t _ ↦ by
      have h1 := (le_abs_self _).trans
        (hG_dp (galQ q₀ q₁ N u t) (galP α N u t) (MeasureTheory.cosinePoly N (galB α N δ₂) t))
      have hsq : 0 ≤ (1 / 2 : ℝ) *
          (‖MeasureTheory.cosinePoly N (galB α N δ₂) t‖ - C₁ * ‖galP α N u t‖) ^ 2 := by
        positivity
      linarith
  rw [intervalIntegral.integral_add (f := fun t ↦ (1 / 2 : ℝ) *
    ‖MeasureTheory.cosinePoly N (galB α N δ₂) t‖ ^ 2)
    (g := fun t ↦ (C₁ ^ 2 / 2) * ‖galP α N u t‖ ^ 2)
    (hc1.intervalIntegrable 0 1) (hc2.intervalIntegrable 0 1),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, hL2_p2] at hmono
  linarith

private lemma gal_norm_sq_le (α : ℝ) (N : ℕ) (u : GalV E N) :
    ‖u‖ ^ 2 ≤
      5 * (∫ t in (0 : ℝ)..1, ‖galP α N u t‖ ^ 2) +
        (2 * α ^ 2 + 1 / Real.pi ^ 2) *
          ∑ k ∈ Finset.Icc 1 N, ((k : ℝ) * Real.pi) ^ 2 * ‖galA N u k‖ ^ 2 := by
  have hL2 : ∫ t in (0 : ℝ)..1, ‖galP α N u t‖ ^ 2 =
      ‖galB α N u 0‖ ^ 2 + (1 / 2 : ℝ) * ∑ k ∈ Finset.Icc 1 N, ‖galB α N u k‖ ^ 2 := by
    dsimp only [galP]; exact MeasureTheory.integral_norm_sq_cosinePoly N (galB α N u)
  have hu := PaperLib.SymplecticFloer.norm_sq_splitGalerkinV N u
  have hz : ∑ i : Fin N, ‖(WithLp.snd u) i‖ ^ 2 ≤
      (1 / Real.pi ^ 2) * ∑ k ∈ Finset.Icc 1 N, ((k : ℝ) * Real.pi) ^ 2 * ‖galA N u k‖ ^ 2 := by
    have hrew : ∑ i : Fin N, ‖(WithLp.snd u) i‖ ^ 2 = ∑ k ∈ Finset.Icc 1 N, ‖galA N u k‖ ^ 2 := by
      rw [← sum_fin_succ_eq_sum_Icc N]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [galA_of_mem (Finset.mem_Icc.mpr ⟨Nat.succ_pos i.val, i.isLt⟩)]
      simp
    rw [hrew, Finset.mul_sum]
    refine Finset.sum_le_sum fun k hk ↦ ?_
    have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hk).1
    have hpi0 : Real.pi ≠ 0 := Real.pi_ne_zero
    have hsimp : (1 / Real.pi ^ 2) * (((k : ℝ) * Real.pi) ^ 2 * ‖galA N u k‖ ^ 2) =
        (k : ℝ) ^ 2 * ‖galA N u k‖ ^ 2 := by field_simp
    rw [hsimp]
    exact le_mul_of_one_le_left (sq_nonneg _) (by nlinarith)
  have hy2 : ∑ i : Fin N, ‖(WithLp.snd (WithLp.fst u)) i‖ ^ 2 ≤
      2 * (∑ k ∈ Finset.Icc 1 N, ‖galB α N u k‖ ^ 2) +
        2 * α ^ 2 * ∑ k ∈ Finset.Icc 1 N, ((k : ℝ) * Real.pi) ^ 2 * ‖galA N u k‖ ^ 2 := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← sum_fin_succ_eq_sum_Icc N]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hk : i.val + 1 ∈ Finset.Icc 1 N := Finset.mem_Icc.mpr ⟨Nat.succ_pos i.val, i.isLt⟩
    have hsub : (WithLp.snd (WithLp.fst u)) i =
        galB α N u (i.val + 1) - (α * ((i.val + 1 : ℕ) : ℝ) * Real.pi) • galA N u (i.val + 1) := by
      rw [galB_of_mem α hk u, galA_of_mem hk u]; simp
    rw [hsub]
    have h1 := norm_sub_le (galB α N u (i.val + 1))
      ((α * ((i.val + 1 : ℕ) : ℝ) * Real.pi) • galA N u (i.val + 1))
    have htri : ‖galB α N u (i.val + 1) -
        (α * ((i.val + 1 : ℕ) : ℝ) * Real.pi) • galA N u (i.val + 1)‖ ^ 2 ≤
        2 * ‖galB α N u (i.val + 1)‖ ^ 2 +
          2 * ‖(α * ((i.val + 1 : ℕ) : ℝ) * Real.pi) • galA N u (i.val + 1)‖ ^ 2 := by
      nlinarith [norm_nonneg (galB α N u (i.val + 1) -
          (α * ((i.val + 1 : ℕ) : ℝ) * Real.pi) • galA N u (i.val + 1)),
        sq_nonneg (‖galB α N u (i.val + 1)‖ -
          ‖(α * ((i.val + 1 : ℕ) : ℝ) * Real.pi) • galA N u (i.val + 1)‖)]
    refine htri.trans_eq ?_
    rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]; ring
  have hsum_nonneg : 0 ≤ ∑ k ∈ Finset.Icc 1 N, ‖galB α N u k‖ ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  rw [hu, hL2, ← galB_zero α N u]
  nlinarith [sq_nonneg ‖galB α N u 0‖]

private lemma exists_forall_le_of_isBoundedUnder_le {f : ℕ → ℝ}
    (hf : Filter.IsBoundedUnder (· ≤ ·) atTop f) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ n, f n ≤ K := by
  obtain ⟨B, hB⟩ := hf
  rcases Filter.eventually_atTop.mp hB with ⟨N₀, hN₀⟩
  refine ⟨max 0 (max B (∑ i ∈ Finset.range N₀, |f i|)), le_max_left _ _, fun n ↦ ?_⟩
  by_cases hn : N₀ ≤ n
  · exact (hN₀ n hn).trans ((le_max_left _ _).trans (le_max_right _ _))
  · have hmem : n ∈ Finset.range N₀ := Finset.mem_range.mpr (by omega)
    have hle := Finset.single_le_sum (f := fun i ↦ |f i|) (fun _ _ ↦ abs_nonneg _) hmem
    exact ((le_abs_self (f n)).trans hle).trans ((le_max_right _ _).trans (le_max_right _ _))

/-- Existence of a critical point of the Galerkin action functional `galAction G q₀ q₁ α N` at
a minimax level in `[m, M]` independent of the truncation order `N`, established via the
finite-dimensional Rabinowitz saddle point theorem. -/
theorem exists_gal_critPt [FiniteDimensional ℝ E]
    {G : E × E → ℝ} (hG_cd : ContDiff ℝ 1 G)
    {cLo cHi C₀ C₁ : ℝ}
    (hcLo : 0 < cLo) (hcHi : 0 < cHi)
    (hG_upper : ∀ q p : E, G (q, p) ≤ cHi * ‖p‖ ^ 2)
    (hG_lower : ∀ q p : E, cLo * ‖p‖ ^ 2 - C₀ ≤ G (q, p))
    (hG_euler : ∀ q p : E, cLo * ‖p‖ ^ 2 - C₀ ≤ fderiv ℝ G (q, p) (0, p) - G (q, p))
    (hG_dp : ∀ q p δp : E, |fderiv ℝ G (q, p) (0, δp)| ≤ C₁ * ‖p‖ * ‖δp‖)
    {q₀ q₁ : E} (hq : q₀ ≠ q₁) (N : ℕ) :
    let α : ℝ := 1 / (2 * cHi)
    let m : ℝ := (1 / (4 * cHi)) * ‖q₁ - q₀‖ ^ 2
    let M : ℝ := ‖q₁ - q₀‖ ^ 2 / (2 * cLo) + C₀ + m + 1
    ∃ u : GalV E N,
      fderiv ℝ (galAction G q₀ q₁ α N) u = 0 ∧
      m ≤ galAction G q₀ q₁ α N u ∧ galAction G q₀ q₁ α N u ≤ M := by
  intro α m M
  have hα_pos : 0 < α := by positivity
  have hq_pos : 0 < ‖q₁ - q₀‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hq.symm)
  have hm_pos : 0 < m := by positivity
  have hY_fd : FiniteDimensional ℝ (GalY E N) :=
    PaperLib.SymplecticFloer.finiteDimensional_splitGalerkinY (E := E) N
  have hZ_fd : FiniteDimensional ℝ (GalZ E N) :=
    PaperLib.SymplecticFloer.finiteDimensional_splitGalerkinZ (E := E) N
  let yStar : GalY E N := WithLp.toLp 2 (α • (q₁ - q₀), 0)
  let R : ℝ := max (‖yStar‖ + 1) (max 1 (max (4 * ‖q₁ - q₀‖ / cLo) (4 * C₀ / cLo)))
  have hR_gt : ‖yStar‖ < R := lt_of_lt_of_le (lt_add_one _) (le_max_left _ _)
  have hR_ge1 : 1 ≤ R := le_trans (le_max_left _ _) (le_max_right _ _)
  have hR_q : 4 * ‖q₁ - q₀‖ / cLo ≤ R :=
    le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_right _ _)
  have hR_C : 4 * C₀ / cLo ≤ R :=
    le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_right _ _)
  have hlower : ∀ z : GalZ E N, m ≤ galAction G q₀ q₁ α N (WithLp.toLp 2 (yStar, z)) := by
    intro z; set u : GalV E N := WithLp.toLp 2 (yStar, z)
    have hb0 : galB α N u 0 = α • (q₁ - q₀) := by simp [galB_zero, u, yStar]
    have hbk : ∀ k ∈ Finset.Icc 1 N, galB α N u k = (α * (k : ℝ) * Real.pi) • galA N u k := by
      intro k hk; rw [galB_of_mem α hk, galA_of_mem hk]; simp [u, yStar]
    have hint_le : ∫ t in (0 : ℝ)..1, G (galQ q₀ q₁ N u t, galP α N u t) ≤
        cHi * (∫ t in (0 : ℝ)..1, ‖galP α N u t‖ ^ 2) := by
      rw [← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_mono_on (μ := volume) zero_le_one
        (f := fun t ↦ G (galQ q₀ q₁ N u t, galP α N u t))
        (g := fun t ↦ cHi * ‖galP α N u t‖ ^ 2)
        ((hG_cd.continuous.comp ((continuous_galQ q₀ q₁ N u).prodMk (continuous_galP α N u)))
          |>.intervalIntegrable 0 1)
        ((continuous_const.mul ((continuous_galP α N u).norm.pow 2)).intervalIntegrable 0 1)
        (fun t _ ↦ hG_upper _ _)
    have hL2 : ∫ t in (0 : ℝ)..1, ‖galP α N u t‖ ^ 2 =
        α ^ 2 * ‖q₁ - q₀‖ ^ 2 +
          (1 / 2 : ℝ) * α ^ 2 *
            ∑ k ∈ Finset.Icc 1 N, ((k : ℝ) * Real.pi) ^ 2 * ‖galA N u k‖ ^ 2 := by
      dsimp only [galP]
      rw [MeasureTheory.integral_norm_sq_cosinePoly, hb0, norm_smul, Real.norm_eq_abs,
        abs_of_pos hα_pos, mul_pow]
      congr 1; rw [mul_assoc (1 / 2 : ℝ)]; congr 1; rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [hbk k hk, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]; ring
    have hsum : ∑ k ∈ Finset.Icc 1 N, (k : ℝ) * Real.pi * ⟪galB α N u k, galA N u k⟫_ℝ =
        α * ∑ k ∈ Finset.Icc 1 N, ((k : ℝ) * Real.pi) ^ 2 * ‖galA N u k‖ ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [hbk k hk, real_inner_smul_left, real_inner_self_eq_norm_sq]; ring
    have hcoeff : α - cHi * α ^ 2 = 1 / (4 * cHi) := by
      have hc0 : cHi ≠ 0 := hcHi.ne'; dsimp [α]; field_simp; ring
    have hS_nonneg : 0 ≤ ∑ k ∈ Finset.Icc 1 N, ((k : ℝ) * Real.pi) ^ 2 * ‖galA N u k‖ ^ 2 :=
      Finset.sum_nonneg fun _ _ ↦ by positivity
    have h0 : ⟪galB α N u 0, q₁ - q₀⟫_ℝ = α * ‖q₁ - q₀‖ ^ 2 := by
      rw [hb0, real_inner_smul_left, real_inner_self_eq_norm_sq]
    have hact : (α - cHi * α ^ 2) * ‖q₁ - q₀‖ ^ 2 +
        (1 / 2 : ℝ) * (α - cHi * α ^ 2) *
          ∑ k ∈ Finset.Icc 1 N, ((k : ℝ) * Real.pi) ^ 2 * ‖galA N u k‖ ^ 2 ≤
        galAction G q₀ q₁ α N u := by
      unfold galAction; rw [h0, hsum]; nlinarith [hint_le, hL2]
    rw [hcoeff] at hact
    have hcoeff_pos : 0 < 1 / (4 * cHi) := by positivity
    nlinarith
  have hzeroZ : ∀ y : GalY E N,
      galAction G q₀ q₁ α N (WithLp.toLp 2 (y, 0)) ≤
        ‖y‖ * ‖q₁ - q₀‖ - (cLo / 2) * ‖y‖ ^ 2 + C₀ := by
    intro y; set u : GalV E N := WithLp.toLp 2 (y, 0)
    have ha0 : ∀ k ∈ Finset.Icc 1 N, galA N u k = 0 := fun k hk ↦ by
      rw [galA_of_mem hk]; simp [u]
    have hb0 : galB α N u 0 = WithLp.fst y := by simp [galB_zero, u]
    have hbk : ∀ k (hk : k ∈ Finset.Icc 1 N),
        galB α N u k =
          (WithLp.snd y) ⟨k - 1, by rcases Finset.mem_Icc.mp hk with ⟨h1, hN⟩; omega⟩ :=
      fun k hk ↦ by rw [galB_of_mem α hk]; simp [u]
    have hint_ge := intervalIntegral.integral_mono_on (μ := volume) zero_le_one
      (f := fun t ↦ cLo * ‖galP α N u t‖ ^ 2 - C₀)
      (g := fun t ↦ G (galQ q₀ q₁ N u t, galP α N u t))
      (((continuous_const.mul ((continuous_galP α N u).norm.pow 2)).sub
        continuous_const).intervalIntegrable 0 1)
      ((hG_cd.continuous.comp ((continuous_galQ q₀ q₁ N u).prodMk (continuous_galP α N u)))
        |>.intervalIntegrable 0 1)
      (fun t _ ↦ hG_lower _ _)
    rw [integral_mul_norm_sq_sub cLo C₀ (continuous_galP α N u)] at hint_ge
    have hL2_ge : (1 / 2 : ℝ) * ‖y‖ ^ 2 ≤ ∫ t in (0 : ℝ)..1, ‖galP α N u t‖ ^ 2 := by
      dsimp only [galP]
      rw [MeasureTheory.integral_norm_sq_cosinePoly, hb0, WithLp.prod_norm_sq_eq_of_L2,
        PiLp.norm_sq_eq_of_L2]
      have hsum_eq : ∑ k ∈ Finset.Icc 1 N, ‖galB α N u k‖ ^ 2 =
          ∑ i : Fin N, ‖(WithLp.snd y) i‖ ^ 2 := by
        rw [← sum_fin_succ_eq_sum_Icc N]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [hbk (i.val + 1) (Finset.mem_Icc.mpr ⟨Nat.succ_pos i.val, i.isLt⟩)]; simp
      rw [hsum_eq]; nlinarith [sq_nonneg ‖WithLp.fst y‖]
    have hinner : ⟪galB α N u 0, q₁ - q₀⟫_ℝ ≤ ‖y‖ * ‖q₁ - q₀‖ := by
      rw [hb0]
      have h2 : ‖WithLp.fst y‖ ≤ ‖y‖ := by
        have hsq : ‖WithLp.fst y‖ ^ 2 ≤ ‖y‖ ^ 2 := by
          rw [WithLp.prod_norm_sq_eq_of_L2]; linarith [sq_nonneg ‖WithLp.snd y‖]
        nlinarith [norm_nonneg (WithLp.fst y), norm_nonneg y]
      exact (real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right h2 (norm_nonneg _))
    have hsum0 : ∑ k ∈ Finset.Icc 1 N, (k : ℝ) * Real.pi * ⟪galB α N u k, galA N u k⟫_ℝ = 0 :=
      Finset.sum_eq_zero fun k hk ↦ by rw [ha0 k hk, inner_zero_right, mul_zero]
    unfold galAction; rw [hsum0]; nlinarith
  have hbdry : ∀ y : GalY E N, ‖y‖ = R → galAction G q₀ q₁ α N (WithLp.toLp 2 (y, 0)) ≤ 0 := by
    intro y hy; have h := hzeroZ y; rw [hy] at h
    have h1 : 4 * ‖q₁ - q₀‖ ≤ R * cLo := (div_le_iff₀ hcLo).mp hR_q
    have h2 : 4 * C₀ ≤ R * cLo := (div_le_iff₀ hcLo).mp hR_C
    have hRsq : R ≤ R ^ 2 := by nlinarith
    nlinarith
  have hupper : ∀ y : GalY E N, ‖y‖ ≤ R → galAction G q₀ q₁ α N (WithLp.toLp 2 (y, 0)) ≤ M := by
    intro y _; have h := hzeroZ y
    have hsq : 0 ≤ (cLo / 2) * (‖y‖ - ‖q₁ - q₀‖ / cLo) ^ 2 := by positivity
    have hc0 : cLo ≠ 0 := hcLo.ne'
    have hid : (cLo / 2) * (‖y‖ - ‖q₁ - q₀‖ / cLo) ^ 2 =
        (cLo / 2) * ‖y‖ ^ 2 - ‖y‖ * ‖q₁ - q₀‖ + ‖q₁ - q₀‖ ^ 2 / (2 * cLo) := by field_simp; ring
    dsimp [M]; linarith
  have hbdd : ∀ c ∈ Set.Icc m M, ∀ u : ℕ → GalV E N,
      TauCeti.IsPalaisSmaleSeqAt (galAction G q₀ q₁ α N) c u → ∃ C : ℝ, ∀ n, ‖u n‖ ≤ C := by
    intro c _ u hu
    obtain ⟨Kφ, _, hKφ⟩ := exists_forall_le_of_isBoundedUnder_le hu.1.isBoundedUnder_le
    obtain ⟨Kd, _, hKd⟩ := exists_forall_le_of_isBoundedUnder_le hu.2.isBoundedUnder_le
    let Xbnd : ℝ := (2 / cLo) * (Kφ + C₀ + Kd ^ 2 / cLo)
    let Dbnd : ℝ := 8 * (2 * Kd ^ 2 + (C₁ ^ 2 / 2) * Xbnd)
    refine ⟨1 + (5 * Xbnd + (2 * α ^ 2 + 1 / Real.pi ^ 2) * Dbnd), fun n ↦ ?_⟩
    set un := u n
    set X : ℝ := ∫ t in (0 : ℝ)..1, ‖galP α N un t‖ ^ 2
    set D : ℝ := ∑ k ∈ Finset.Icc 1 N, ((k : ℝ) * Real.pi) ^ 2 * ‖galA N un k‖ ^ 2
    have hX_le : X ≤ Xbnd := by
      have ⟨heul, hδ1⟩ := gal_euler_test_le hG_cd hG_euler q₀ q₁ α N un
      set δ₁ := galPureB N (galB α N un 0) (galB α N un)
      change cLo * X - C₀ ≤
        galAction G q₀ q₁ α N un - fderiv ℝ (galAction G q₀ q₁ α N) un δ₁ at heul
      change ‖δ₁‖ ^ 2 ≤ 2 * X at hδ1
      have hfd1 : -fderiv ℝ (galAction G q₀ q₁ α N) un δ₁ ≤ Kd * ‖δ₁‖ :=
        ((neg_le_abs _).trans_eq (Real.norm_eq_abs _).symm).trans
          ((ContinuousLinearMap.le_opNorm _ _).trans
            (mul_le_mul_of_nonneg_right (hKd n) (norm_nonneg _)))
      have hsq : 0 ≤ (cLo / 4) * (‖δ₁‖ - 2 * Kd / cLo) ^ 2 := by positivity
      have hc0 : cLo ≠ 0 := hcLo.ne'
      have hid : (cLo / 4) * (‖δ₁‖ - 2 * Kd / cLo) ^ 2 =
          (cLo / 4) * ‖δ₁‖ ^ 2 - Kd * ‖δ₁‖ + Kd ^ 2 / cLo := by field_simp; ring
      have hstep : (cLo / 2) * X ≤ Kφ + C₀ + Kd ^ 2 / cLo := by
        have hKφn : galAction G q₀ q₁ α N un ≤ Kφ := hKφ n
        nlinarith
      have hmul : (2 / cLo) * ((cLo / 2) * X) = X := by field_simp
      rw [← hmul]; exact mul_le_mul_of_nonneg_left hstep (by positivity)
    have hD_le : D ≤ Dbnd := by
      have ⟨hqd, hδ2⟩ := gal_qDeriv_test_le hG_cd hG_dp q₀ q₁ α N un
      set δ₂ := galPureB N 0 (fun k ↦ ((k : ℝ) * Real.pi) • galA N un k)
      change (1 / 4 : ℝ) * D ≤ fderiv ℝ (galAction G q₀ q₁ α N) un δ₂ + (C₁ ^ 2 / 2) * X at hqd
      change ‖δ₂‖ ^ 2 = D at hδ2
      have hfd2 : fderiv ℝ (galAction G q₀ q₁ α N) un δ₂ ≤ Kd * ‖δ₂‖ :=
        ((le_abs_self _).trans_eq (Real.norm_eq_abs _).symm).trans
          ((ContinuousLinearMap.le_opNorm _ _).trans
            (mul_le_mul_of_nonneg_right (hKd n) (norm_nonneg _)))
      have hsq : 0 ≤ (1 / 8 : ℝ) * (‖δ₂‖ - 4 * Kd) ^ 2 := by positivity
      have hC1_sq : 0 ≤ C₁ ^ 2 / 2 := by positivity
      dsimp [Dbnd]; nlinarith
    have hnorm_sq : ‖un‖ ^ 2 ≤ 5 * Xbnd + (2 * α ^ 2 + 1 / Real.pi ^ 2) * Dbnd := by
      have h : ‖un‖ ^ 2 ≤ 5 * X + (2 * α ^ 2 + 1 / Real.pi ^ 2) * D := gal_norm_sq_le α N un
      have hpos : 0 ≤ 2 * α ^ 2 + 1 / Real.pi ^ 2 := by positivity
      nlinarith
    nlinarith [norm_nonneg un, sq_nonneg (‖un‖ - 1)]
  exact CriticalPoint.exists_critPt_finiteDim_saddlePoint_of_bdd_ps
    (contDiff_one_galAction hG_cd q₀ q₁ α N) hR_gt hm_pos hlower hbdry hupper hbdd

end GalerkinSaddle

end RabinowitzFloer
